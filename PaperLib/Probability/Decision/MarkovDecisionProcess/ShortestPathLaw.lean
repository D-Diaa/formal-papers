module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.StochasticShortestPath
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic Shortest Path MDPs: Path-Space Trajectory Laws, Hitting Times, and L² Bounds

Path-space probabilistic foundations for finite-state, finite-action Stochastic Shortest Path (SSP)
Markov decision processes with absorbing zero-cost target `t : S`, bridging the matrix resolvent
theory of `PaperLib.Probability.Decision.MarkovDecisionProcess.StochasticShortestPath` to
discrete-time Markov chain path measures `ProbabilityTheory.Kernel.pathLaw`:

1. **State-action Markov chain and hitting times**: row-stochastic transition matrix
   `sspStateActionMatrix` on `S × A`, target hitting time `sspHittingTime`, undiscounted episodic
   return `sspEpisodeReturn`, explicit second-moment bound `sspEpisodeReturnSqBound`, and
   geometric hitting-time tail bounds `sspHittingTime_tail_le` and
   `sum_mul_sspHittingTime_tail_le`, yielding almost-sure finite termination
   `sspHittingTime_ae_lt_top` under every proper SSP policy.
2. **`L²` integrability and exact trajectory expectations**: strong `ae`-measurability
   `aestronglyMeasurable_sspEpisodeReturn`, square-integrability `memLp_two_sspEpisodeReturn`,
   integrability `integrable_sspEpisodeReturn`, uniform second-moment bound
   `integral_sspEpisodeReturn_sq_le`, and exact expectation identities
   `integral_sspEpisodeReturn_eq_sspPolicyQValue` and
   `sum_mul_integral_sspEpisodeReturn_eq_sspPolicyValue`.
3. **Initial-distribution trajectory law**: finite-mixture path measure `sspInitialPathLaw` for an
   initial state distribution `ν : S → ℝ` supported on `S \ {t}` and stationary policy `π`,
   probability-measure verification `isProbabilityMeasure_sspInitialPathLaw`, `L²` and `L¹`
   integrability (`memLp_two_sspEpisodeReturn_sspInitialPathLaw`,
   `integrable_sspEpisodeReturn_sspInitialPathLaw`), exact expected return
   `integral_sspInitialPathLaw_episodeReturn`, and uniform second-moment bound
   `integral_sspInitialPathLaw_episodeReturn_sq_le`.

## Main declarations

* `ProbabilityTheory.sspStateActionMatrix`,
  `ProbabilityTheory.isStochasticMatrix_sspStateActionMatrix`,
  `ProbabilityTheory.sspHittingTime`, `ProbabilityTheory.sspEpisodeReturn`,
  `ProbabilityTheory.sspEpisodeReturnSqBound`, `ProbabilityTheory.sspHittingTime_tail_le`,
  `ProbabilityTheory.sum_mul_sspHittingTime_tail_le`, `ProbabilityTheory.sspHittingTime_ae_lt_top`:
  state-action transition kernel, hitting times, and geometric tail decay.
* `ProbabilityTheory.aestronglyMeasurable_sspEpisodeReturn`,
  `ProbabilityTheory.memLp_two_sspEpisodeReturn`, `ProbabilityTheory.integrable_sspEpisodeReturn`,
  `ProbabilityTheory.integral_sspEpisodeReturn_sq_le`,
  `ProbabilityTheory.integral_sspEpisodeReturn_eq_sspPolicyQValue`,
  `ProbabilityTheory.sum_mul_integral_sspEpisodeReturn_eq_sspPolicyValue`: path-space `L²`
  integrability, second-moment bounds, and exact `Q_π`/`V_π` expectations.
* `ProbabilityTheory.sspInitialPathLaw`, `ProbabilityTheory.sspInitialPathLaw_def`,
  `ProbabilityTheory.isProbabilityMeasure_sspInitialPathLaw`,
  `ProbabilityTheory.memLp_two_sspEpisodeReturn_sspInitialPathLaw`,
  `ProbabilityTheory.integrable_sspEpisodeReturn_sspInitialPathLaw`,
  `ProbabilityTheory.integral_sspInitialPathLaw_episodeReturn`,
  `ProbabilityTheory.integral_sspInitialPathLaw_episodeReturn_sq_le`: initial-distribution
  trajectory law and moment identities.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. State-Action Markov Chain, Hitting Times, and Tail Bounds -/

section StateActionChainAndHittingTimes

variable {S A : Type*}

private lemma sum_eq_add_sum_subtype_ne {S : Type*} [Fintype S] [DecidableEq S]
    {M : Type*} [AddCommMonoid M] (t : S) (f : S → M) :
    ∑ s : S, f s = f t + ∑ u : {s : S // s ≠ t}, f u.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t)]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.univ.erase t)]
  refine Finset.sum_bij (fun u _ ↦ (⟨u.1, (Finset.mem_erase.mp u.2).1⟩ : {s : S // s ≠ t}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {s : S // s ≠ t} → S) h))
    (fun u _ ↦ ⟨⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_range_mul_div_eq {p N : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N * p), f (k / p) = p * ∑ q ∈ Finset.range N, f q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hcongr : ∀ r ∈ Finset.range p, f ((N * p + r) / p) = f N := fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_range_geom_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (N : ℕ) :
    ∑ q ∈ Finset.range N, ρ ^ q ≤ (1 - ρ)⁻¹ := by
  have hid : (1 - ρ) * ∑ q ∈ Finset.range N, ρ ^ q = 1 - ρ ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [← one_div, le_div_iff₀' (sub_pos.mpr hρ₁), hid]
  linarith [pow_nonneg hρ₀ N]

private lemma le_mul_div_add_one {p : ℕ} (hp : 0 < p) (n : ℕ) : n ≤ (n / p + 1) * p := by
  calc n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    _ = (n / p) * p + n % p := by rw [mul_comm]
    _ ≤ (n / p) * p + p := Nat.add_le_add_left (Nat.mod_lt n hp).le _
    _ = (n / p + 1) * p := by ring

private lemma summable_pow_div {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ ρ ^ (k / p)) := by
  refine summable_of_sum_range_le (c := (p : ℝ) * (1 - ρ)⁻¹) (fun _ ↦ pow_nonneg hρ₀ _) fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, ρ ^ (k / p)
      ≤ ∑ k ∈ Finset.range ((n / p + 1) * p), ρ ^ (k / p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_mul_div_add_one hp n))
          fun _ _ _ ↦ pow_nonneg hρ₀ _
    _ = p * ∑ q ∈ Finset.range (n / p + 1), ρ ^ q := sum_range_mul_div_eq _
    _ ≤ p * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left (sum_range_geom_le hρ₀ hρ₁ _) (Nat.cast_nonneg p)

private lemma tsum_succ_mul_pow_div_le {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p)) ∧
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤ (p : ℝ) ^ 2 / (1 - ρ) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hgeom : ∀ N, ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q ≤ ((1 - ρ) ^ 2)⁻¹ := fun N ↦ by
    have hid : (1 - ρ) * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q =
        ∑ q ∈ Finset.range N, ρ ^ q - (N : ℝ) * ρ ^ N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring
    have hmul : (1 - ρ) * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q ≤ (1 - ρ)⁻¹ := by
      rw [hid]
      linarith [sum_range_geom_le hρ₀ hρ₁ N, mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hρ₀ N)]
    calc ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q
        = (1 - ρ)⁻¹ * ((1 - ρ) * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1ρ.ne', one_mul]
      _ ≤ (1 - ρ)⁻¹ * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ρ.le)
      _ = ((1 - ρ) ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hblock : ∀ N, ∑ k ∈ Finset.range (N * p), ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤
      (p : ℝ) ^ 2 * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ?_
      have hle : ∀ r ∈ Finset.range p, (((N * p + r : ℕ) + 1 : ℕ) : ℝ) * ρ ^ ((N * p + r) / p) ≤
          ((N + 1 : ℕ) : ℝ) * (p : ℝ) * ρ ^ N := fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [add_comm (N * p) r, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ₀ N)
        exact_mod_cast (show r + N * p + 1 ≤ (N + 1) * p by nlinarith)
      calc ∑ r ∈ Finset.range p, (((N * p + r : ℕ) + 1 : ℕ) : ℝ) * ρ ^ ((N * p + r) / p)
          ≤ ∑ _r ∈ Finset.range p, ((N + 1 : ℕ) : ℝ) * (p : ℝ) * ρ ^ N := Finset.sum_le_sum hle
        _ = (p : ℝ) ^ 2 * (((N + 1 : ℕ) : ℝ) * ρ ^ N) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hbound : ∀ n,
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤
        (p : ℝ) ^ 2 / (1 - ρ) ^ 2 := fun n ↦ by
    calc ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p)
        ≤ ∑ k ∈ Finset.range ((n / p + 1) * p), ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_mul_div_add_one hp n))
            fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ₀ _)
      _ ≤ (p : ℝ) ^ 2 * ∑ q ∈ Finset.range (n / p + 1), ((q + 1 : ℕ) : ℝ) * ρ ^ q := hblock _
      _ ≤ (p : ℝ) ^ 2 * ((1 - ρ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (hgeom _) (sq_nonneg (p : ℝ))
      _ = (p : ℝ) ^ 2 / (1 - ρ) ^ 2 := by rw [div_eq_mul_inv]
  have hsum := summable_of_sum_range_le (c := (p : ℝ) ^ 2 / (1 - ρ) ^ 2)
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ₀ _)) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbound⟩

private lemma sum_sub_mul_sspPolicyValue [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ)
    (s : S) (a : A) :
    ∑ w : {s' : S // s' ≠ t}, P s a w.1 * sspPolicyValue P g avail t π w.1 =
      ∑ s' : S, P s a s' * sspPolicyValue P g avail t π s' := by
  have hsplit := sum_eq_add_sum_subtype_ne t (fun s' ↦ P s a s' * sspPolicyValue P g avail t π s')
  simp only [sspPolicyValue_target, mul_zero, zero_add] at hsplit
  exact hsplit.symm

/-- Row-stochastic Markov transition matrix on `S × A` induced by `(P, avail, t, a₀, π)`:
at terminal state `t` or unavailable actions `a ∉ avail s`, transitions deterministically to
`(t, a₀)`; otherwise transitions to `s'` via `P s a s'` and draws `a'` from `π s'` (or `a₀` at `t`).
-/
noncomputable def sspStateActionMatrix [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (a₀ : A) (π : S → A → ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦
    if sa.1 = t ∨ sa.2 ∉ avail sa.1 then
      if sa'.1 = t ∧ sa'.2 = a₀ then 1 else 0
    else
      P sa.1 sa.2 sa'.1 *
        (if sa'.1 = t then (if sa'.2 = a₀ then 1 else 0) else π sa'.1 sa'.2)

/-- Definitional unfolding of `ProbabilityTheory.sspStateActionMatrix`. -/
lemma sspStateActionMatrix_def [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (a₀ : A) (π : S → A → ℝ) :
    sspStateActionMatrix P avail t a₀ π = Matrix.of fun sa sa' ↦
      if sa.1 = t ∨ sa.2 ∉ avail sa.1 then
        if sa'.1 = t ∧ sa'.2 = a₀ then 1 else 0
      else
        P sa.1 sa.2 sa'.1 *
          (if sa'.1 = t then (if sa'.2 = a₀ then 1 else 0) else π sa'.1 sa'.2) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspStateActionMatrix`. -/
@[simp, grind =]
lemma sspStateActionMatrix_apply [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (a₀ : A) (π : S → A → ℝ)
    (sa sa' : S × A) :
    sspStateActionMatrix P avail t a₀ π sa sa' =
      if sa.1 = t ∨ sa.2 ∉ avail sa.1 then
        if sa'.1 = t ∧ sa'.2 = a₀ then 1 else 0
      else
        P sa.1 sa.2 sa'.1 *
          (if sa'.1 = t then (if sa'.2 = a₀ then 1 else 0) else π sa'.1 sa'.2) :=
  rfl

/-- `sspStateActionMatrix P avail t a₀ π` is row-stochastic on `S × A`. -/
theorem isStochasticMatrix_sspStateActionMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    (a₀ : A) {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) :
    IsStochasticMatrix (sspStateActionMatrix P avail t a₀ π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun sa sa' ↦ ?_, fun sa ↦ ?_⟩
  · by_cases hbad : sa.1 = t ∨ sa.2 ∉ avail sa.1
    · simp only [sspStateActionMatrix_apply, hbad, ↓reduceIte]; split_ifs <;> positivity
    · push Not at hbad
      have hnot : ¬ (sa.1 = t ∨ sa.2 ∉ avail sa.1) := by
        rintro (h | h)
        · exact hbad.1 h
        · exact h hbad.2
      rw [sspStateActionMatrix_apply, ite_eq_right hnot]
      by_cases hs' : sa'.1 = t
      · by_cases ha' : sa'.2 = a₀ <;> simp [hs', ha', hP.nonneg hbad.1 hbad.2 t]
      · simp only [hs', ↓reduceIte]
        exact mul_nonneg (hP.nonneg hbad.1 hbad.2 sa'.1) (hπ.nonneg_all hs' sa'.2)
  · by_cases hbad : sa.1 = t ∨ sa.2 ∉ avail sa.1
    · simp only [sspStateActionMatrix_apply, hbad, ↓reduceIte, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single t (fun s' _ hs' ↦ by simp [hs'])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    · push Not at hbad
      have hnot : ¬ (sa.1 = t ∨ sa.2 ∉ avail sa.1) := by
        rintro (h | h)
        · exact hbad.1 h
        · exact h hbad.2
      simp_rw [sspStateActionMatrix_apply, ite_eq_right hnot, Fintype.sum_prod_type]
      have ha'_sum : ∀ s' : S,
          ∑ a' : A, (if s' = t then (if a' = a₀ then (1 : ℝ) else 0) else π s' a') = 1 :=
        fun s' ↦ by
          by_cases hs' : s' = t
          · subst hs'; simp
          · simp_rw [ite_eq_right hs']; exact hπ.sum_univ_eq_one hs'
      calc ∑ s' : S, ∑ a' : A, P sa.1 sa.2 s' *
              (if s' = t then (if a' = a₀ then 1 else 0) else π s' a')
          = ∑ s' : S, P sa.1 sa.2 s' *
              ∑ a' : A, (if s' = t then (if a' = a₀ then 1 else 0) else π s' a') :=
            Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ s' : S, P sa.1 sa.2 s' * 1 :=
            Finset.sum_congr rfl fun s' _ ↦ by rw [ha'_sum s']
        _ = 1 := by simp [hP.sum_eq_one hbad.1 hbad.2]

private lemma kernelIsStochasticMatrix_sspStateActionMatrix [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    (a₀ : A) {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) :
    Kernel.IsStochasticMatrix (sspStateActionMatrix P avail t a₀ π) := by
  let _ := Fintype.ofFinite A
  have hst := isStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  exact ⟨hst.nonneg, fun sa ↦ ⟨Summable.of_finite, (tsum_fintype _).trans (hst.row_sum sa)⟩⟩

/-- First hitting time of target state `t` along a state-action trajectory `ω : ℕ → S × A`. -/
noncomputable def sspHittingTime (t : S) (ω : ℕ → S × A) : ℕ∞ :=
  hittingAfter (fun n ω ↦ (ω n).1) {t} 0 ω

/-- Definitional unfolding of `ProbabilityTheory.sspHittingTime`. -/
lemma sspHittingTime_def (t : S) (ω : ℕ → S × A) :
    sspHittingTime t ω = hittingAfter (fun n ω ↦ (ω n).1) {t} 0 ω :=
  rfl

/-- Total undiscounted episode cost accumulated strictly before hitting target state `t`. -/
noncomputable def sspEpisodeReturn (g : S → A → S → ℝ) (t : S) (ω : ℕ → S × A) : ℝ :=
  ∑' k : ℕ, if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0

/-- Definitional unfolding of `ProbabilityTheory.sspEpisodeReturn`. -/
lemma sspEpisodeReturn_def (g : S → A → S → ℝ) (t : S) (ω : ℕ → S × A) :
    sspEpisodeReturn g t ω =
      ∑' k : ℕ, if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0 :=
  rfl

/-- Explicit uniform second-moment upper bound `M^2 * (1 + 3 * p^2 / (1 - ρ)^2)` for
`sspEpisodeReturn` in terms of non-terminal cardinality `p`, stage cost bound `M`, and `ρ < 1`. -/
noncomputable def sspEpisodeReturnSqBound (p : ℕ) (M ρ : ℝ) : ℝ :=
  M ^ 2 * (1 + 3 * (p : ℝ) ^ 2 / (1 - ρ) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.sspEpisodeReturnSqBound`. -/
lemma sspEpisodeReturnSqBound_def (p : ℕ) (M ρ : ℝ) :
    sspEpisodeReturnSqBound p M ρ = M ^ 2 * (1 + 3 * (p : ℝ) ^ 2 / (1 - ρ) ^ 2) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.sspEpisodeReturnSqBound`. -/
@[simp, grind =]
lemma sspEpisodeReturnSqBound_apply (p : ℕ) (M ρ : ℝ) :
    sspEpisodeReturnSqBound p M ρ = M ^ 2 * (1 + 3 * (p : ℝ) ^ 2 / (1 - ρ) ^ 2) :=
  rfl

private lemma lt_sspHittingTime_iff (t : S) (ω : ℕ → S × A) (k : ℕ) :
    (k : ℕ∞) < sspHittingTime t ω ↔ ∀ i : Fin (k + 1), (ω i.1).1 ≠ t := by
  change (k : WithTop ℕ) < hittingAfter (fun n ω ↦ (ω n).1) {t} 0 ω ↔ _
  rw [← not_le, ← WithTop.coe_natCast k, hittingAfter_le_iff]
  simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_singleton_iff, not_exists, not_and]
  exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩

private lemma measurableSet_lt_sspHittingTime [Finite S] [Finite A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)] (t : S) (k : ℕ) :
    MeasurableSet {ω : ℕ → S × A | (k : ℕ∞) < sspHittingTime t ω} := by
  have heq : {ω : ℕ → S × A | (k : ℕ∞) < sspHittingTime t ω} =
      ⋂ i : Fin (k + 1), (fun ω : ℕ → S × A ↦ ω i.1) ⁻¹' {sa : S × A | sa.1 ≠ t} := by
    ext ω; simp [lt_sspHittingTime_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (Set.Finite.measurableSet (Set.toFinite _)).preimage (measurable_pi_apply i.1)

private lemma measurableSet_cylinder {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (w : Fin n → α) :
    MeasurableSet {ω : ℕ → α | ∀ i : Fin n, ω i.1 = w i} := by
  have hc : {ω : ℕ → α | ∀ i : Fin n, ω i.1 = w i} =
      ⋂ i : Fin n, (fun ω : ℕ → α ↦ ω i.1) ⁻¹' {w i} := by ext ω; simp
  rw [hc]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_singleton (w i)).preimage (measurable_pi_apply i.1)

private def finSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun w := (w 0, fun i ↦ w i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by ext <;> rfl

private lemma sum_cylinder_mul_eq_nonTerminalStepMatrix [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {K : Matrix (S × A) (S × A) ℝ} (hK : Kernel.IsStochasticMatrix K)
    (t : S) (sa₀ : S × A) (f : (S × A) → (S × A) → ℝ) (m : ℕ) :
    ∑ w : Fin (m + 2) → S × A,
      (if ∀ i : Fin (m + 1), (w i.castSucc).1 ≠ t then
        f (w ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) (w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
      else 0) *
        (Kernel.pathLaw K sa₀).real {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = w i} =
      ∑ sa₁ : S × A, ((Matrix.of fun x y : S × A ↦ if x.1 = t then 0 else K x y) ^ m) sa₀ sa₁ *
        (if sa₁.1 = t then 0 else ∑ sa₂ : S × A, K sa₁ sa₂ * f sa₁ sa₂) := by
  set Q : Matrix (S × A) (S × A) ℝ := Matrix.of fun x y ↦ if x.1 = t then 0 else K x y
  induction m generalizing sa₀ with
  | zero =>
    have heq : ∀ w : Fin (0 + 2) → S × A,
        (if ∀ i : Fin (0 + 1), (w i.castSucc).1 ≠ t then
          f (w ⟨0, Nat.lt_succ_of_lt (Nat.lt_succ_self 0)⟩)
            (w ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩)
        else 0) *
          (Kernel.pathLaw K sa₀).real {ω : ℕ → S × A | ∀ i : Fin (0 + 2), ω i.1 = w i} =
        if sa₀ = w 0 then (if sa₀.1 = t then 0 else K sa₀ (w 1) * f sa₀ (w 1)) else 0 := fun w ↦ by
      rw [Kernel.pathLaw_real_cylinder_eq_prod hK 1 sa₀ w]
      simp only [Nat.zero_add, Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Fin.zero_eta, Fin.mk_one]
      by_cases h0 : sa₀ = w 0
      · subst h0
        simp only [↓reduceIte, one_mul]
        by_cases h1 : ∀ i : Fin 1, (w i.castSucc).1 ≠ t
        · have hne : (w 0).1 ≠ t := h1 0
          rw [ite_eq_left h1, ite_eq_right hne]
          simp only [mul_comm]
        · have heq_t : (w 0).1 = t := by
            by_contra hne; exact h1 fun i ↦ Fin.fin_one_eq_zero i ▸ hne
          simp [h1, heq_t]
      · simp [h0]
    rw [Finset.sum_congr rfl fun w _ ↦ heq w,
      ← Equiv.sum_comp (finSuccEquiv (S × A) 1).symm, Fintype.sum_prod_type,
      Finset.sum_eq_single sa₀
        (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp only [finSuccEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero]
          exact ite_eq_right hx.symm)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single sa₀
        (fun sa₁ _ hsa₁ ↦ by
          have hq : (Q ^ 0) sa₀ sa₁ = 0 := by
            rw [pow_zero, Matrix.one_apply, ite_eq_right hsa₁.symm]
          rw [hq, zero_mul])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
    have hq0 : (Q ^ 0) sa₀ sa₀ = 1 := by rw [pow_zero, Matrix.one_apply, ite_eq_left rfl]
    rw [hq0, one_mul]
    have hcons0 : ∀ y : Fin 1 → S × A,
        (if sa₀ = (finSuccEquiv (S × A) 1).symm (sa₀, y) 0 then
          if sa₀.1 = t then 0
          else K sa₀ ((finSuccEquiv (S × A) 1).symm (sa₀, y) 1) *
            f sa₀ ((finSuccEquiv (S × A) 1).symm (sa₀, y) 1)
        else 0) =
        if sa₀.1 = t then 0 else K sa₀ (y 0) * f sa₀ (y 0) := fun y ↦ by
      have h0 : sa₀ = (finSuccEquiv (S × A) 1).symm (sa₀, y) 0 := rfl
      rw [ite_eq_left h0]; rfl
    rw [Finset.sum_congr rfl fun y _ ↦ hcons0 y]
    by_cases hts : sa₀.1 = t
    · simp only [hts, ↓reduceIte, Finset.sum_const_zero]
    · simp only [hts, ↓reduceIte]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (S × A))
        (fun sa₂ : S × A ↦ K sa₀ sa₂ * f sa₀ sa₂)
  | succ m ih =>
    let G : (S × A) → (Fin (m + 2) → S × A) → ℝ := fun sa₁ y ↦
      (if ∀ i : Fin (m + 1), (y i.castSucc).1 ≠ t then
        f (y ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) (y ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
      else 0) *
        (Kernel.pathLaw K sa₁).real {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = y i}
    have heq : ∀ w : Fin (m + 3) → S × A,
        (if ∀ i : Fin (m + 2), (w i.castSucc).1 ≠ t then
          f (w ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩)
            (w ⟨m + 2, Nat.lt_succ_self (m + 2)⟩)
        else 0) *
          (Kernel.pathLaw K sa₀).real {ω : ℕ → S × A | ∀ i : Fin (m + 3), ω i.1 = w i} =
        if sa₀ = w 0 then Q sa₀ (w 1) * G (w 1) (w ∘ Fin.succ) else 0 := fun w ↦ by
      have hcyl2 : (Kernel.pathLaw K (w 1)).real
          {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = w (Fin.succ i)} =
          (if w 1 = w 1 then 1 else 0) *
            ∏ i : Fin (m + 1), K (w (Fin.succ i).castSucc) (w (Fin.succ i).succ) :=
        Kernel.pathLaw_real_cylinder_eq_prod hK (m + 1) (w 1) (w ∘ Fin.succ)
      rw [Kernel.pathLaw_real_cylinder_eq_prod hK (m + 2) sa₀ w]
      by_cases h0 : sa₀ = w 0
      · subst h0
        simp only [↓reduceIte, one_mul, Q, Matrix.of_apply, G, Function.comp_apply]
        rw [hcyl2, Fin.prod_univ_succ]
        simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
        by_cases ht : (w 0).1 = t
        · have hnot : ¬ ∀ i : Fin (m + 2), (w i.castSucc).1 ≠ t :=
            fun h ↦ by simpa [ht] using h 0
          simp [ht, hnot]
        · have hall_iff : (∀ i : Fin (m + 2), (w i.castSucc).1 ≠ t) ↔
              ∀ i : Fin (m + 1), (w (Fin.succ i).castSucc).1 ≠ t :=
            (Fin.forall_fin_succ (P := fun i : Fin (m + 2) ↦ (w i.castSucc).1 ≠ t)).trans
              (and_comm.trans (and_iff_left ht))
          simp only [ht, ↓reduceIte, Fin.succ_castSucc, hall_iff, Fin.succ_mk]
          split_ifs <;> ring
      · simp [h0]
    rw [Finset.sum_congr rfl fun w _ ↦ heq w,
      ← Equiv.sum_comp (finSuccEquiv (S × A) (m + 2)).symm,
      Fintype.sum_prod_type, Finset.sum_eq_single sa₀
        (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp only [finSuccEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero]
          exact ite_eq_right hx.symm)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have hcomp : ∀ y : Fin (m + 2) → S × A,
        (if sa₀ = (finSuccEquiv (S × A) (m + 2)).symm (sa₀, y) 0 then
          Q sa₀ ((finSuccEquiv (S × A) (m + 2)).symm (sa₀, y) 1) *
            G ((finSuccEquiv (S × A) (m + 2)).symm (sa₀, y) 1)
              ((finSuccEquiv (S × A) (m + 2)).symm (sa₀, y) ∘ Fin.succ)
        else 0) = Q sa₀ (y 0) * G (y 0) y := fun y ↦ by
      have h0 : sa₀ = (finSuccEquiv (S × A) (m + 2)).symm (sa₀, y) 0 := rfl
      rw [ite_eq_left h0]
      dsimp only [finSuccEquiv, Equiv.coe_fn_symm_mk]
      have h1 : @Fin.cons (m + 2) (fun _ ↦ S × A) sa₀ y 1 = y 0 :=
        @Fin.cons_succ (m + 2) (fun _ ↦ S × A) sa₀ y 0
      have h2 : @Fin.cons (m + 2) (fun _ ↦ S × A) sa₀ y ∘ Fin.succ = y :=
        funext fun i ↦ @Fin.cons_succ (m + 2) (fun _ ↦ S × A) sa₀ y i
      rw [h1, h2]
    rw [Finset.sum_congr rfl fun y _ ↦ hcomp y]
    have hsplit_sa₁ : ∀ y : Fin (m + 2) → S × A,
        Q sa₀ (y 0) * G (y 0) y = ∑ sa₁ : S × A, Q sa₀ sa₁ * G sa₁ y := fun y ↦ by
      symm
      refine Finset.sum_eq_single (y 0) (fun sa₁ _ hsa₁ ↦ ?_)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
      have hcyl0 : (Kernel.pathLaw K sa₁).real
          {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = y i} = 0 := by
        rw [Kernel.pathLaw_real_cylinder_eq_prod hK (m + 1) sa₁ y]
        simp [hsa₁]
      simp [G, hcyl0]
    simp_rw [hsplit_sa₁]
    rw [Finset.sum_comm (f := fun (y : Fin (m + 2) → S × A) sa₁ ↦ Q sa₀ sa₁ * G sa₁ y)]
    have hih : ∀ sa₁ : S × A, (∑ y : Fin (m + 2) → S × A, Q sa₀ sa₁ * G sa₁ y) =
        Q sa₀ sa₁ * ∑ sa₂ : S × A, (Q ^ m) sa₁ sa₂ *
          (if sa₂.1 = t then 0 else ∑ sa₃ : S × A, K sa₂ sa₃ * f sa₂ sa₃) := fun sa₁ ↦ by
      rw [← Finset.mul_sum]
      exact congrArg (Q sa₀ sa₁ * ·) (ih sa₁)
    simp_rw [hih, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun sa₁ sa₂ ↦ Q sa₀ sa₁ * ((Q ^ m) sa₁ sa₂ *
      (if sa₂.1 = t then 0 else ∑ sa₃ : S × A, K sa₂ sa₃ * f sa₂ sa₃)))]
    refine Finset.sum_congr rfl fun sa₂ _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, pow_succ', Matrix.mul_apply]

private lemma sum_sspStateActionMatrix_mul [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    (a₀ : A) {π : S → A → ℝ} (hπ : IsSSPPolicy avail t π)
    {s : S} (hs : s ≠ t) {b : A} (hb : b ∈ avail s) (h : S × A → ℝ) :
    ∑ sa' : S × A, sspStateActionMatrix P avail t a₀ π (s, b) sa' *
        (if sa'.1 = t then 0 else h sa') =
      ∑ w : {z : S // z ≠ t}, P s b w.1 * ∑ a' ∈ avail w.1, π w.1 a' * h (w.1, a') := by
  rw [Fintype.sum_prod_type, sum_eq_add_sum_subtype_ne t]
  simp only [↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
  have hnot : ¬ (s = t ∨ b ∉ avail s) := by
    rintro (h | h)
    · exact hs h
    · exact h hb
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte, sspStateActionMatrix_apply, hnot]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  exact congrArg (P s b w.1 * ·) (Finset.sum_subset (Finset.subset_univ (avail w.1)) fun a' _ ha' ↦
    by simp [hπ.eq_zero_of_notMem w.2 ha']).symm

private lemma sum_nonTerminalStepMatrix_mul [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    (a₀ : A) {π : S → A → ℝ} (hπ : IsSSPPolicy avail t π)
    (m : ℕ) (u : {z : S // z ≠ t}) {b : A} (hb : b ∈ avail u.1) (h : S × A → ℝ) :
    ∑ sa₁ : S × A, ((Matrix.of fun x y : S × A ↦
        if x.1 = t then 0 else sspStateActionMatrix P avail t a₀ π x y) ^ m) (u.1, b) sa₁ *
        (if sa₁.1 = t then 0 else h sa₁) =
      if m = 0 then h (u.1, b)
      else ∑ w : {z : S // z ≠ t}, P u.1 b w.1 *
        ∑ v : {z : S // z ≠ t}, (sspNonTerminalMatrix P avail t π ^ (m - 1)) w v *
          ∑ a' ∈ avail v.1, π v.1 a' * h (v.1, a') := by
  set K := sspStateActionMatrix P avail t a₀ π
  set QK : Matrix (S × A) (S × A) ℝ := Matrix.of fun x y ↦ if x.1 = t then 0 else K x y
  induction m generalizing u b h with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (u.1, b)
      (fun x _ hx ↦ by simp [hx.symm])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
    simp [u.2]
  | succ m ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsplit : ∑ sa₂ : S × A, (QK ^ (m + 1)) (u.1, b) sa₂ * (if sa₂.1 = t then 0 else h sa₂) =
        ∑ sa₁ : S × A, (QK ^ m) (u.1, b) sa₁ *
          (if sa₁.1 = t then 0 else ∑ sa₂ : S × A, K sa₁ sa₂ *
            (if sa₂.1 = t then 0 else h sa₂)) := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun sa₂ sa₁ ↦
        (QK ^ m) (u.1, b) sa₁ * QK sa₁ sa₂ * (if sa₂.1 = t then 0 else h sa₂))]
      refine Finset.sum_congr rfl fun sa₁ _ ↦ ?_
      by_cases hsa₁ : sa₁.1 = t
      · simp [QK, hsa₁]
      · simp only [QK, Matrix.of_apply, hsa₁, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    rw [hsplit, ih u hb (fun sa₁ ↦ ∑ sa₂ : S × A, K sa₁ sa₂ * (if sa₂.1 = t then 0 else h sa₂))]
    rcases m with _ | m
    · simp only [↓reduceIte, pow_zero, Matrix.one_apply]
      rw [sum_sspStateActionMatrix_mul a₀ hπ u.2 hb]
      exact Finset.sum_congr rfl fun w _ ↦ by simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun w _ ↦ congrArg (P u.1 b w.1 * ·) ?_
      have hinner : ∀ v : {z : S // z ≠ t},
          (∑ a' ∈ avail v.1, π v.1 a' *
            ∑ sa₂ : S × A, K (v.1, a') sa₂ * (if sa₂.1 = t then 0 else h sa₂)) =
          ∑ z : {z : S // z ≠ t}, sspNonTerminalMatrix P avail t π v z *
            ∑ a'' ∈ avail z.1, π z.1 a'' * h (z.1, a'') := fun v ↦ by
        rw [Finset.sum_congr rfl fun a' ha' ↦
          congrArg (π v.1 a' * ·) (sum_sspStateActionMatrix_mul a₀ hπ v.2 ha' h),
          Finset.sum_congr rfl fun a' _ ↦
            Finset.mul_sum (Finset.univ : Finset {z : S // z ≠ t}) _ _,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_congr rfl fun a' _ ↦ (mul_assoc _ _ _).symm,
          ← Finset.sum_mul, ← sspNonTerminalMatrix_apply]
      rw [Finset.sum_congr rfl fun x _ ↦
          congrArg ((sspNonTerminalMatrix P avail t π ^ m) w x * ·) (hinner x),
        Finset.sum_congr rfl fun x _ ↦
          Finset.mul_sum (Finset.univ : Finset {z : S // z ≠ t}) _ _,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm,
        ← Finset.sum_mul, pow_succ, Matrix.mul_apply]

private lemma pathLaw_real_lt_sspHittingTime_succ [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) (m : ℕ) :
    (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)).real
        {ω : ℕ → S × A | ((m + 1 : ℕ) : ℕ∞) < sspHittingTime t ω} =
      ∑ w : {z : S // z ≠ t}, P s a w.1 *
        ∑ v : {z : S // z ≠ t}, (sspNonTerminalMatrix P avail t π ^ m) w v := by
  let _ := Fintype.ofFinite A
  set K := sspStateActionMatrix P avail t a₀ π
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  set F : Finset (Fin (m + 2) → S × A) :=
    Finset.univ.filter (fun w ↦ ∀ i : Fin (m + 2), (w i).1 ≠ t)
  have hset : {ω : ℕ → S × A | ((m + 1 : ℕ) : ℕ∞) < sspHittingTime t ω} =
      ⋃ w ∈ F, {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = w i} := by
    ext ω
    simp only [lt_sspHittingTime_iff, F, Set.mem_iUnion, exists_prop,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun i ↦ ω i.1, h, fun _ ↦ rfl⟩, fun ⟨w, hw, heq⟩ i ↦ (heq i) ▸ hw i⟩
  have hdisj : Set.PairwiseDisjoint (↑F)
      (fun w : Fin (m + 2) → S × A ↦ {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = w i}) :=
    fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (funext fun i ↦ (h₁ i).symm.trans (h₂ i))
  rw [hset, measureReal_biUnion_finset hdisj fun w _ ↦ measurableSet_cylinder (m + 2) w,
    Finset.sum_filter]
  have hcongr : ∀ w : Fin (m + 2) → S × A,
      (if ∀ i : Fin (m + 2), (w i).1 ≠ t then
        (Kernel.pathLaw K (s, a)).real {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = w i} else 0) =
      (if ∀ i : Fin (m + 1), (w i.castSucc).1 ≠ t then
        (if (w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).1 = t then 0 else 1) else 0) *
        (Kernel.pathLaw K (s, a)).real
          {ω : ℕ → S × A | ∀ i : Fin (m + 2), ω i.1 = w i} := fun w ↦ by
    by_cases h1 : ∀ i : Fin (m + 1), (w i.castSucc).1 ≠ t
    · by_cases h2 : (w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).1 = t
      · simp [h1, h2, show ¬ ∀ i : Fin (m + 2), (w i).1 ≠ t from
          fun h ↦ h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ h2]
      · simp [h1, h2, show ∀ i : Fin (m + 2), (w i).1 ≠ t from Fin.lastCases h2 h1]
    · simp [h1, show ¬ ∀ i : Fin (m + 2), (w i).1 ≠ t from fun h ↦ h1 fun j ↦ h j.castSucc]
  rw [Finset.sum_congr rfl fun w _ ↦ hcongr w,
    sum_cylinder_mul_eq_nonTerminalStepMatrix hK t (s, a)
      (fun _ sa' ↦ if sa'.1 = t then 0 else 1) m,
    sum_nonTerminalStepMatrix_mul a₀ hπ m ⟨s, hs⟩ ha]
  have hstep1 : ∀ {s' : S} (hs' : s' ≠ t) {b : A} (hb : b ∈ avail s'),
      (∑ sa₂ : S × A, K (s', b) sa₂ * (if sa₂.1 = t then 0 else 1)) =
        ∑ w : {z : S // z ≠ t}, P s' b w.1 := fun {s'} hs' {b} hb ↦ by
    rw [Fintype.sum_prod_type, sum_eq_add_sum_subtype_ne t]
    simp only [↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
    have hnot : ¬ (s' = t ∨ b ∉ avail s') := by rintro (h | h); exacts [hs' h, h hb]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, mul_one, K, sspStateActionMatrix_apply, hnot]
    rw [← Finset.mul_sum, hπ.sum_univ_eq_one w.2, mul_one]
  rcases m with _ | m
  · rw [ite_eq_left rfl, hstep1 hs ha]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_zero]
    simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg (P s a w.1 * ·) ?_
    have hcongr2 : ∀ v : {z : S // z ≠ t},
        (∑ a' ∈ avail v.1, π v.1 a' * ∑ sa₂ : S × A, K (v.1, a') sa₂ *
          (if sa₂.1 = t then 0 else 1)) =
        ∑ z : {z : S // z ≠ t}, sspNonTerminalMatrix P avail t π v z := fun v ↦ by
      rw [Finset.sum_congr rfl fun a' ha' ↦ congrArg (π v.1 a' * ·) (hstep1 v.2 ha'),
        Finset.sum_congr rfl fun a' _ ↦
          Finset.mul_sum (Finset.univ : Finset {z : S // z ≠ t}) _ _,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ (sspNonTerminalMatrix_apply P avail t π v z).symm
    rw [Finset.sum_congr rfl fun x _ ↦
        congrArg ((sspNonTerminalMatrix P avail t π ^ m) w x * ·) (hcongr2 x),
      Finset.sum_congr rfl fun x _ ↦
        Finset.mul_sum (Finset.univ : Finset {z : S // z ≠ t})
          (fun z ↦ sspNonTerminalMatrix P avail t π x z)
          ((sspNonTerminalMatrix P avail t π ^ m) w x),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply]

private lemma sspImproperProb_nonneg_of_ne [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {s : S} (hs : s ≠ t) :
    0 ≤ sspImproperProb P avail t π :=
  (Finset.sum_nonneg fun v _ ↦
    pow_sspNonTerminalMatrix_nonneg hP hπ _ ⟨s, hs⟩ v).trans
    (sum_pow_card_le_sspImproperProb P avail t π ⟨s, hs⟩)

/-- Hitting-time tail bound under `Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)` for
`s ≠ t` and `a ∈ avail s`:
`(pathLaw K (s, a)).real {ω | (k : ℕ∞) < sspHittingTime t ω} ≤ ρ ^ ((k - 1) / p)`. -/
theorem sspHittingTime_tail_le [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) (k : ℕ) :
    (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)).real
        {ω | (k : ℕ∞) < sspHittingTime t ω} ≤
      ρ ^ ((k - 1) / Fintype.card {z : S // z ≠ t}) := by
  let _ := Fintype.ofFinite A
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  rcases k with _ | m
  · simp [measureReal_le_one]
  · simp only [Nat.add_sub_cancel]
    rw [pathLaw_real_lt_sspHittingTime_succ a₀ hP hπ hs ha m]
    have hsub : ∑ w : {z : S // z ≠ t}, P s a w.1 ≤ 1 := by
      have hsplit := sum_eq_add_sum_subtype_ne t (P s a)
      linarith [hP.nonneg hs ha t, hP.sum_eq_one hs ha]
    have hρ₀ : 0 ≤ ρ := (sspImproperProb_nonneg_of_ne hP hπ hs).trans hρ
    calc ∑ w : {z : S // z ≠ t}, P s a w.1 *
            ∑ v : {z : S // z ≠ t}, (sspNonTerminalMatrix P avail t π ^ m) w v
        ≤ ∑ w : {z : S // z ≠ t}, P s a w.1 *
            ρ ^ (m / Fintype.card {z : S // z ≠ t}) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
            (sum_pow_sspNonTerminalMatrix_le_rpow hP hπ hρ w m) (hP.nonneg hs ha w.1)
      _ = (∑ w : {z : S // z ≠ t}, P s a w.1) * ρ ^ (m / Fintype.card {z : S // z ≠ t}) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ρ ^ (m / Fintype.card {z : S // z ≠ t}) :=
          mul_le_mul_of_nonneg_right hsub (pow_nonneg hρ₀ _)
      _ = ρ ^ (m / Fintype.card {z : S // z ≠ t}) := one_mul _

/-- Policy-averaged `k`-step survival probability at `s ≠ t` is at most `ρ ^ (k / p)`. -/
theorem sum_mul_sspHittingTime_tail_le [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ)
    {s : S} (hs : s ≠ t) (k : ℕ) :
    ∑ a ∈ avail s, π s a *
        (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)).real
          {ω | (k : ℕ∞) < sspHittingTime t ω} ≤
      ρ ^ (k / Fintype.card {z : S // z ≠ t}) := by
  let _ := Fintype.ofFinite A
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  rcases k with _ | m
  · have hle : ∀ a ∈ avail s,
        (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)).real
          {ω | (0 : ℕ∞) < sspHittingTime t ω} ≤ 1 := fun a _ ↦ by
      have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a); exact measureReal_le_one
    calc ∑ a ∈ avail s, π s a *
            (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)).real
              {ω | (0 : ℕ∞) < sspHittingTime t ω}
        ≤ ∑ a ∈ avail s, π s a * 1 :=
          Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hle a ha) (hπ.nonneg hs ha)
      _ = 1 := by simp [hπ.sum_eq_one hs]
      _ = ρ ^ (0 / Fintype.card {z : S // z ≠ t}) := by rw [Nat.zero_div, pow_zero]
  · rw [Finset.sum_congr rfl fun a ha ↦ by
      rw [pathLaw_real_lt_sspHittingTime_succ a₀ hP hπ hs ha m, Finset.mul_sum],
      Finset.sum_comm]
    have heq : (∑ w : {z : S // z ≠ t}, ∑ a ∈ avail s, π s a *
          (P s a w.1 * ∑ v : {z : S // z ≠ t}, (sspNonTerminalMatrix P avail t π ^ m) w v)) =
        ∑ v : {z : S // z ≠ t}, (sspNonTerminalMatrix P avail t π ^ (m + 1)) ⟨s, hs⟩ v := by
      have hmul_out : ∀ v : {z : S // z ≠ t},
          (sspNonTerminalMatrix P avail t π ^ (m + 1)) ⟨s, hs⟩ v =
            ∑ w : {z : S // z ≠ t}, sspNonTerminalMatrix P avail t π ⟨s, hs⟩ w *
              (sspNonTerminalMatrix P avail t π ^ m) w v := fun v ↦ by
        rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_congr rfl fun v _ ↦ hmul_out v,
        Finset.sum_comm (s := (Finset.univ : Finset {z : S // z ≠ t}))
          (t := (Finset.univ : Finset {z : S // z ≠ t}))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_congr rfl fun a _ ↦ (mul_assoc (π s a) (P s a w.1) _).symm,
        ← Finset.sum_mul, ← Finset.mul_sum, ← sspNonTerminalMatrix_apply P avail t π ⟨s, hs⟩ w]
    rw [heq]
    exact sum_pow_sspNonTerminalMatrix_le_rpow hP hπ hρ ⟨s, hs⟩ (m + 1)

/-- For a proper SSP policy, `sspHittingTime t ω < ⊤` almost surely under `Kernel.pathLaw`. -/
theorem sspHittingTime_ae_lt_top [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    ∀ᵐ ω ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a),
      sspHittingTime t ω < ⊤ := by
  let _ := Fintype.ofFinite A
  set μ := Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ.isSSPPolicy
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  set p := Fintype.card {z : S // z ≠ t}
  have hp : 0 < p := Fintype.card_pos_iff.mpr ⟨⟨s, hs⟩⟩
  rw [ae_iff]; simp only [not_lt, top_le_iff]
  have hzero : μ.real {ω : ℕ → S × A | sspHittingTime t ω = ⊤} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sspImproperProb_nonneg_of_ne hP hπ.isSSPPolicy hs) hπ.sspImproperProb_lt_one) ?_
    filter_upwards with q
    have hle : μ.real {ω : ℕ → S × A | sspHittingTime t ω = ⊤} ≤
        μ.real {ω : ℕ → S × A | ((q * p + 1 : ℕ) : ℕ∞) < sspHittingTime t ω} :=
      measureReal_mono fun ω (htop : sspHittingTime t ω = ⊤) ↦ by
        rw [Set.mem_ofPred_eq, htop]
        exact lt_top_iff_ne_top.mpr WithTop.coe_ne_top
    have htail := sspHittingTime_tail_le a₀ hP hπ.isSSPPolicy le_rfl hs ha (q * p + 1)
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel _ hp] at htail
    exact hle.trans htail
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hzero

private lemma ae_mem_avail_of_ne [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {s : S} (_hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    ∀ᵐ ω ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a),
      ∀ n : ℕ, (ω n).1 ≠ t → (ω n).2 ∈ avail (ω n).1 := by
  let _ := Fintype.ofFinite A
  set μ := Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  rw [ae_all_iff]
  intro n
  have hnull : ∀ sa' : S × A, sa'.1 ≠ t → sa'.2 ∉ avail sa'.1 →
      μ {ω : ℕ → S × A | ω n = sa'} = 0 := fun sa' hs' ha' ↦ by
    rw [Kernel.pathLaw_apply_coord hK n (s, a) sa']
    rcases n with _ | m
    · rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton sa')]
      simp [show (s, a) ≠ sa' from fun heq ↦ ha' (heq ▸ ha)]
    · rw [← Kernel.ofReal_matrixPow hK (m + 1) (s, a) sa',
        Kernel.matrixPow_succ_right hK m (s, a) sa']
      have hzero : ∀ z : S × A, sspStateActionMatrix P avail t a₀ π z sa' = 0 := fun z ↦ by
        by_cases h1 : z.1 = t ∨ z.2 ∉ avail z.1
        · simp [sspStateActionMatrix_apply, h1, hs']
        · simp [sspStateActionMatrix_apply, h1, hs', hπ.eq_zero_of_notMem hs' ha']
      simp_rw [hzero]; simp
  have hset : {ω : ℕ → S × A | ¬((ω n).1 ≠ t → (ω n).2 ∈ avail (ω n).1)} =
      ⋃ sa' ∈ (Finset.univ : Finset (S × A)).filter (fun z ↦ z.1 ≠ t ∧ z.2 ∉ avail z.1),
        {ω : ℕ → S × A | ω n = sa'} := by ext ω; simp
  rw [ae_iff, hset]
  exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun sa' hsa' ↦
    hnull sa' (Finset.mem_filter.mp hsa').2.1 (Finset.mem_filter.mp hsa').2.2

end StateActionChainAndHittingTimes

/-! ### 2. `L²` Integrability, Second-Moment Bounds, and Trajectory Expectations -/

section EpisodeReturnIntegrabilityAndExpectations

variable {S A : Type*}

private lemma measurable_episodeStep [Finite S] [Finite A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    (g : S → A → S → ℝ) (t : S) (k : ℕ) :
    Measurable (fun ω : ℕ → S × A ↦
      if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0) :=
  Measurable.ite (measurableSet_lt_sspHittingTime t k)
    ((measurable_of_countable (fun p : (S × A) × (S × A) ↦ g p.1.1 p.1.2 p.2.1)).comp
      ((measurable_pi_apply (X := fun _ : ℕ ↦ S × A) k).prodMk
        (measurable_pi_apply (X := fun _ : ℕ ↦ S × A) (k + 1))))
    measurable_const

private lemma exists_stageCost_bound [Finite S] [Finite A]
    (g : S → A → S → ℝ) (s : S) (a : A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s' a' s'', |g s' a' s''| ≤ M := by
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite A
  have _ : Nonempty (S × A × S) := ⟨(s, a, s)⟩
  let M : ℝ := (Finset.univ : Finset (S × A × S)).sup' Finset.univ_nonempty
    (fun x ↦ |g x.1 x.2.1 x.2.2|)
  have hM : ∀ s' a' s'', |g s' a' s''| ≤ M := fun s' a' s'' ↦
    Finset.le_sup' (fun x : S × A × S ↦ |g x.1 x.2.1 x.2.2|) (Finset.mem_univ (s', a', s''))
  exact ⟨M, (abs_nonneg _).trans (hM s a s), hM⟩

/-- Strong `ae`-measurability of `sspEpisodeReturn g t` under `Kernel.pathLaw` for a proper SSP
policy `π` starting from `(s, a)` with `s ≠ t` and `a ∈ avail s`. -/
theorem aestronglyMeasurable_sspEpisodeReturn [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    AEStronglyMeasurable (sspEpisodeReturn g t)
      (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) := by
  let f : ℕ → (ℕ → S × A) → ℝ := fun k ω ↦
    if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (Finset.stronglyMeasurable_sum (Finset.range N)
      fun k _ ↦ (measurable_episodeStep g t k).stronglyMeasurable).aestronglyMeasurable) ?_
  filter_upwards [sspHittingTime_ae_lt_top a₀ hP hπ hs ha] with ω hlt
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  have hzero : ∀ k : ℕ, n ≤ k → f k ω = 0 := fun k hk ↦ by
    have hnot : ¬ ((k : ℕ∞) < sspHittingTime t ω) := by
      rw [← hn]; exact not_lt.mpr (Nat.cast_le.mpr hk)
    exact ite_eq_right hnot
  have hsum_eq : sspEpisodeReturn g t ω = ∑ k ∈ Finset.range n, f k ω := by
    rw [sspEpisodeReturn_def]
    exact tsum_eq_sum fun k hk ↦ hzero k (not_lt.mp (Finset.mem_range.not.mp hk))
  rw [hsum_eq]
  refine tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ ?_
  symm
  rw [Finset.sum_apply]
  exact Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦
    hzero k (not_lt.mp (Finset.mem_range.not.mp hk))

private lemma summable_odd_mul_pow_div {p : ℕ} (hp : 0 < p) {ρ M : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ ((k - 1) / p)) ∧
      ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ ((k - 1) / p) ≤
        sspEpisodeReturnSqBound p M ρ := by
  obtain ⟨hsum1, htsum1⟩ := tsum_succ_mul_pow_div_le hp hρ₀ hρ₁
  have hterm : ∀ m : ℕ, ((2 * (m + 1) + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ (m / p) ≤
      3 * M ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ ^ (m / p)) := fun m ↦ by
    have h3 : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((2 * (m + 1) + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ (m / p)
        ≤ (3 * ((m + 1 : ℕ) : ℝ)) * M ^ 2 * ρ ^ (m / p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h3 (sq_nonneg M)) (pow_nonneg hρ₀ _)
      _ = 3 * M ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ ^ (m / p)) := by ring
  have hsum_all : Summable (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ ((k - 1) / p)) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ by simpa using hterm m)
      (hsum1.mul_left (3 * M ^ 2))
  refine ⟨hsum_all, ?_⟩
  rw [hsum_all.tsum_eq_zero_add]
  simp only [mul_zero, zero_add, Nat.cast_one, one_mul, zero_tsub,
    Nat.zero_div, pow_zero, mul_one, Nat.add_sub_cancel]
  have htail_le : (∑' m : ℕ, ((2 * (m + 1) + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ (m / p)) ≤
      3 * M ^ 2 * ((p : ℝ) ^ 2 / (1 - ρ) ^ 2) := by
    calc ∑' m : ℕ, ((2 * (m + 1) + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ (m / p)
        ≤ ∑' m : ℕ, 3 * M ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ ^ (m / p)) :=
          Summable.tsum_le_tsum hterm ((summable_nat_add_iff 1).mpr hsum_all)
            (hsum1.mul_left (3 * M ^ 2))
      _ = 3 * M ^ 2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ρ ^ (m / p) := tsum_mul_left
      _ ≤ 3 * M ^ 2 * ((p : ℝ) ^ 2 / (1 - ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left htsum1 (by positivity)
  rw [sspEpisodeReturnSqBound_apply,
    show M ^ 2 * (1 + 3 * (p : ℝ) ^ 2 / (1 - ρ) ^ 2) =
      M ^ 2 + 3 * M ^ 2 * ((p : ℝ) ^ 2 / (1 - ρ) ^ 2) by ring]
  linarith

private lemma lintegral_sspEpisodeReturn_sq_le [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ M : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ) (hρ_lt : ρ < 1)
    (hg : ∀ s' ≠ t, ∀ a' ∈ avail s', ∀ s'', |g s' a' s''| ≤ M)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    ∫⁻ ω, ENNReal.ofReal ((sspEpisodeReturn g t ω) ^ 2)
        ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a) ≤
      ENNReal.ofReal (sspEpisodeReturnSqBound (Fintype.card {z : S // z ≠ t}) M ρ) := by
  let _ := Fintype.ofFinite A
  set μ := Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  have hproper : IsProperSSPPolicy P avail t π := ⟨hπ, hρ.trans_lt hρ_lt⟩
  set p := Fintype.card {z : S // z ≠ t}
  have hp : 0 < p := Fintype.card_pos_iff.mpr ⟨⟨s, hs⟩⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg s hs a ha s)
  have hρ₀ : 0 ≤ ρ := (sspImproperProb_nonneg_of_ne hP hπ hs).trans hρ
  let c : ℕ → (ℕ → S × A) → ℝ≥0∞ := fun k ω ↦
    {ω' | (k : ℕ∞) < sspHittingTime t ω'}.indicator (fun _ ↦ ENNReal.ofReal M) ω
  have hc_meas : ∀ k, Measurable (c k) := fun k ↦
    measurable_const.indicator (measurableSet_lt_sspHittingTime t k)
  have hbound_ae : ∀ᵐ ω ∂μ, ENNReal.ofReal ((sspEpisodeReturn g t ω) ^ 2) ≤
      (∑' k : ℕ, c k ω) * (∑' j : ℕ, c j ω) := by
    filter_upwards [ae_mem_avail_of_ne a₀ hP hπ hs ha,
      sspHittingTime_ae_lt_top a₀ hP hproper hs ha] with ω hav hlt_top
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
    have habs : ENNReal.ofReal |sspEpisodeReturn g t ω| ≤ ∑' k : ℕ, c k ω := by
      rw [sspEpisodeReturn_def]
      have htsum_eq : (∑' k : ℕ,
          if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0) =
          ∑ k ∈ Finset.range n,
            if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0 :=
        tsum_eq_sum fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          have hnot : ¬ ((k : ℕ∞) < sspHittingTime t ω) := by
            rw [← hn]; exact not_lt.mpr (Nat.cast_le.mpr hk)
          exact ite_eq_right hnot
      rw [htsum_eq]
      calc ENNReal.ofReal |∑ k ∈ Finset.range n,
              if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0|
          ≤ ENNReal.ofReal (∑ k ∈ Finset.range n,
              |if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0|) :=
            ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ k ∈ Finset.range n, ENNReal.ofReal
              |if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0| :=
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
        _ ≤ ∑ k ∈ Finset.range n, c k ω := Finset.sum_le_sum fun k _ ↦ by
            by_cases hlt : (k : ℕ∞) < sspHittingTime t ω
            · simp only [c, hlt, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq]
              have hne_t : (ω k).1 ≠ t := notMem_of_lt_hittingAfter hlt (Nat.zero_le k)
              exact ENNReal.ofReal_le_ofReal (hg (ω k).1 hne_t (ω k).2 (hav k hne_t) (ω (k + 1)).1)
            · simp [c, hlt]
        _ ≤ ∑' k : ℕ, c k ω := sum_le_tsum _
    calc ENNReal.ofReal ((sspEpisodeReturn g t ω) ^ 2)
        = ENNReal.ofReal |sspEpisodeReturn g t ω| * ENNReal.ofReal |sspEpisodeReturn g t ω| := by
          rw [← sq_abs, sq, ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ (∑' k : ℕ, c k ω) * (∑' j : ℕ, c j ω) := mul_le_mul' habs habs
  have hpair : ∀ k j : ℕ, ∀ ω,
      c k ω * c j ω ≤
        (if j ≤ k then ENNReal.ofReal (M ^ 2) *
          {ω' | (k : ℕ∞) < sspHittingTime t ω'}.indicator (fun _ ↦ 1) ω else 0) +
        (if k < j then ENNReal.ofReal (M ^ 2) *
          {ω' | (j : ℕ∞) < sspHittingTime t ω'}.indicator (fun _ ↦ 1) ω else 0) := fun k j ω ↦ by
    rcases le_or_gt j k with hjk | hkj
    · simp only [hjk, ↓reduceIte, not_lt.mpr hjk, add_zero]
      by_cases hk : (k : ℕ∞) < sspHittingTime t ω
      · have hj : (j : ℕ∞) < sspHittingTime t ω := lt_of_le_of_lt (by exact_mod_cast hjk) hk
        simp [c, hk, hj, ← ENNReal.ofReal_mul hM, sq]
      · simp [c, hk]
    · simp only [not_le.mpr hkj, ↓reduceIte, hkj, zero_add]
      by_cases hj : (j : ℕ∞) < sspHittingTime t ω
      · have hk : (k : ℕ∞) < sspHittingTime t ω := lt_trans (by exact_mod_cast hkj) hj
        simp [c, hk, hj, ← ENNReal.ofReal_mul hM, sq]
      · simp [c, hj]
  let A : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (M ^ 2) * μ {ω | (k : ℕ∞) < sspHittingTime t ω}
  have hA_le : ∀ k : ℕ, A k ≤ ENNReal.ofReal (M ^ 2 * ρ ^ ((k - 1) / p)) := fun k ↦ by
    calc A k
        = ENNReal.ofReal (M ^ 2) *
            ENNReal.ofReal (μ.real {ω | (k : ℕ∞) < sspHittingTime t ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ = ENNReal.ofReal (M ^ 2 * μ.real {ω | (k : ℕ∞) < sspHittingTime t ω}) :=
          (ENNReal.ofReal_mul (sq_nonneg M)).symm
      _ ≤ ENNReal.ofReal (M ^ 2 * ρ ^ ((k - 1) / p)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (sspHittingTime_tail_le a₀ hP hπ hρ hs ha k) (sq_nonneg M))
  obtain ⟨hsum_odd, htsum_odd⟩ := summable_odd_mul_pow_div hp (M := M) hρ₀ hρ_lt
  calc ∫⁻ ω, ENNReal.ofReal ((sspEpisodeReturn g t ω) ^ 2) ∂μ
      ≤ ∫⁻ ω, ∑' k : ℕ, ∑' j : ℕ, c k ω * c j ω ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound_ae] with ω hω
        calc ENNReal.ofReal ((sspEpisodeReturn g t ω) ^ 2)
            ≤ (∑' k : ℕ, c k ω) * (∑' j : ℕ, c j ω) := hω
          _ = ∑' k : ℕ, c k ω * (∑' j : ℕ, c j ω) := ENNReal.tsum_mul_right.symm
          _ = ∑' k : ℕ, ∑' j : ℕ, c k ω * c j ω :=
              tsum_congr fun k ↦ ENNReal.tsum_mul_left.symm
    _ = ∑' k : ℕ, ∑' j : ℕ, ∫⁻ ω, c k ω * c j ω ∂μ := by
        rw [lintegral_tsum (f := fun k ω ↦ ∑' j : ℕ, c k ω * c j ω)
          fun k ↦ (Measurable.tsum fun j ↦ (hc_meas k).mul (hc_meas j)).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_tsum (f := fun j ω ↦ c k ω * c j ω)
          fun j ↦ ((hc_meas k).mul (hc_meas j)).aemeasurable
    _ ≤ ∑' k : ℕ, ∑' j : ℕ, ((if j ≤ k then A k else 0) + (if k < j then A j else 0)) := by
        refine tsum_le_tsum fun k ↦ tsum_le_tsum fun j ↦ ?_
        calc ∫⁻ ω, c k ω * c j ω ∂μ
            ≤ ∫⁻ ω, ((if j ≤ k then ENNReal.ofReal (M ^ 2) *
                  {ω' | (k : ℕ∞) < sspHittingTime t ω'}.indicator (fun _ ↦ 1) ω else 0) +
                (if k < j then ENNReal.ofReal (M ^ 2) *
                  {ω' | (j : ℕ∞) < sspHittingTime t ω'}.indicator (fun _ ↦ 1) ω else 0)) ∂μ :=
              lintegral_mono (hpair k j)
          _ = (if j ≤ k then A k else 0) + (if k < j then A j else 0) := by
              rw [lintegral_add_left]
              · congr 1 <;> split_ifs <;> simp [A, lintegral_const_mul _
                  (measurable_const.indicator (measurableSet_lt_sspHittingTime t _)),
                  lintegral_indicator (measurableSet_lt_sspHittingTime t _)]
              · split_ifs <;> [exact (measurable_const.indicator
                  (measurableSet_lt_sspHittingTime t k)).const_mul _; exact measurable_const]
    _ = (∑' k : ℕ, ∑' j : ℕ, if j ≤ k then A k else 0) +
          (∑' k : ℕ, ∑' j : ℕ, if k < j then A j else 0) := by
        simp_rw [tsum_add]
    _ = (∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * A k) + (∑' j : ℕ, (j : ℝ≥0∞) * A j) := by
        congr 1
        · refine tsum_congr fun k ↦ ?_
          rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj ↦ by
            rw [Finset.mem_range, Nat.lt_succ_iff] at hj; simp [hj]]
          rw [Finset.sum_congr rfl fun j hj ↦
            ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        · rw [tsum_comm]
          refine tsum_congr fun j ↦ ?_
          rw [tsum_eq_sum (s := Finset.range j) fun k hk ↦ by
            rw [Finset.mem_range] at hk; simp [hk]]
          rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) * A k := by
        rw [← tsum_add]
        refine tsum_congr fun k ↦ ?_
        push_cast; ring
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (((2 * k + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ ((k - 1) / p)) := by
        refine tsum_le_tsum fun k ↦ ?_
        calc ((2 * k + 1 : ℕ) : ℝ≥0∞) * A k
            ≤ ENNReal.ofReal ((2 * k + 1 : ℕ) : ℝ) *
                ENNReal.ofReal (M ^ 2 * ρ ^ ((k - 1) / p)) := by
              rw [ENNReal.ofReal_natCast]
              exact mul_le_mul_of_nonneg_left (hA_le k) (Nat.cast_nonneg _)
          _ = ENNReal.ofReal (((2 * k + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ ((k - 1) / p)) := by
              rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    _ = ENNReal.ofReal (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * M ^ 2 * ρ ^ ((k - 1) / p)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_odd).symm
    _ ≤ ENNReal.ofReal (sspEpisodeReturnSqBound p M ρ) := ENNReal.ofReal_le_ofReal htsum_odd

/-- Square-integrability (`MemLp _ 2`) of `sspEpisodeReturn g t` under
`Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)` for a proper SSP policy `π` when
`s ≠ t` and `a ∈ avail s`. -/
theorem memLp_two_sspEpisodeReturn [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    MemLp (sspEpisodeReturn g t) 2
      (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) := by
  obtain ⟨M, _, hM⟩ := exists_stageCost_bound g s a
  have haesm := aestronglyMeasurable_sspEpisodeReturn g a₀ hP hπ hs ha
  rw [memLp_two_iff_integrable_sq haesm]
  refine ⟨haesm.pow 2, ?_⟩
  have heq : ∀ ω, ‖(sspEpisodeReturn g t ω) ^ 2‖ₑ =
      ENNReal.ofReal ((sspEpisodeReturn g t ω) ^ 2) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [HasFiniteIntegral]
  rw [lintegral_congr heq]
  exact (lintegral_sspEpisodeReturn_sq_le g a₀ hP hπ.isSSPPolicy le_rfl
    hπ.sspImproperProb_lt_one (fun s' _ a' _ s'' ↦ hM s' a' s'') hs ha).trans_lt
    ENNReal.ofReal_lt_top

/-- First-moment integrability of `sspEpisodeReturn g t` under
`Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)` for a proper SSP policy `π` when
`s ≠ t` and `a ∈ avail s`. -/
theorem integrable_sspEpisodeReturn [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    Integrable (sspEpisodeReturn g t)
      (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) := by
  let _ := Fintype.ofFinite A
  have _ := Kernel.isProbabilityMeasure_pathLaw
    (kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ.isSSPPolicy) (s, a)
  exact (memLp_two_sspEpisodeReturn g a₀ hP hπ hs ha).integrable one_le_two

/-- Uniform `L²` bound on `sspEpisodeReturn g t` depending only on `p = |{z : S // z ≠ t}|`,
the stage-cost bound `M`, and the sub-unit `p`-step survival bound `ρ < 1`. -/
theorem integral_sspEpisodeReturn_sq_le [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ M : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ) (hρ_lt : ρ < 1)
    (hg : ∀ s' ≠ t, ∀ a' ∈ avail s', ∀ s'', |g s' a' s''| ≤ M)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    ∫ ω, (sspEpisodeReturn g t ω) ^ 2 ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a) ≤
      sspEpisodeReturnSqBound (Fintype.card {z : S // z ≠ t}) M ρ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ (sspEpisodeReturn g t ω) ^ 2)
      (Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) :=
    (aestronglyMeasurable_sspEpisodeReturn g a₀ hP ⟨hπ, hρ.trans_lt hρ_lt⟩ hs ha).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _) haesm]
  exact ENNReal.toReal_le_of_le_ofReal (by rw [sspEpisodeReturnSqBound_apply]; positivity)
    (lintegral_sspEpisodeReturn_sq_le g a₀ hP hπ hρ hρ_lt hg hs ha)

/-- Exact trajectory-space expectation identity: for any proper SSP policy `π` and non-terminal
state-action pair `(s, a)` with `a ∈ avail s`, `∫ ω, sspEpisodeReturn g t ω ∂pathLaw K (s, a)`
equals `sspPolicyQValue P g avail t π s a`. -/
theorem integral_sspEpisodeReturn_eq_sspPolicyQValue [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    ∫ ω, sspEpisodeReturn g t ω ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a) =
      sspPolicyQValue P g avail t π s a := by
  let _ := Fintype.ofFinite A
  set K := sspStateActionMatrix P avail t a₀ π
  set μ := Kernel.pathLaw K (s, a)
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ.isSSPPolicy
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  obtain ⟨M, hM₀, hM⟩ := exists_stageCost_bound g s a
  let f : ℕ → (ℕ → S × A) → ℝ := fun k ω ↦
    if (k : ℕ∞) < sspHittingTime t ω then g (ω k).1 (ω k).2 (ω (k + 1)).1 else 0
  set p := Fintype.card {z : S // z ≠ t}
  have hp : 0 < p := Fintype.card_pos_iff.mpr ⟨⟨s, hs⟩⟩
  set ρ := sspImproperProb P avail t π
  have hρ₀ : 0 ≤ ρ := sspImproperProb_nonneg_of_ne hP hπ.isSSPPolicy hs
  have hsum_norm : (∑' k : ℕ, ∫⁻ ω, ‖f k ω‖ₑ ∂μ) ≠ ⊤ := by
    have hle_term : ∀ k : ℕ, ∫⁻ ω, ‖f k ω‖ₑ ∂μ ≤ ENNReal.ofReal (M * ρ ^ ((k - 1) / p)) :=
      fun k ↦ by
        have hpt : ∀ ω, ‖f k ω‖ₑ ≤
            {ω | (k : ℕ∞) < sspHittingTime t ω}.indicator (fun _ ↦ ENNReal.ofReal M) ω :=
          fun ω ↦ by
            by_cases hlt : (k : ℕ∞) < sspHittingTime t ω
            · simp only [f, hlt, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq]
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (hM _ _ _)
            · simp [f, hlt]
        have hμ_top : μ {ω | (k : ℕ∞) < sspHittingTime t ω} ≠ ⊤ := measure_ne_top μ _
        calc ∫⁻ ω, ‖f k ω‖ₑ ∂μ
            ≤ ∫⁻ ω, {ω | (k : ℕ∞) < sspHittingTime t ω}.indicator
                (fun _ ↦ ENNReal.ofReal M) ω ∂μ := lintegral_mono hpt
          _ = ENNReal.ofReal (M * μ.real {ω | (k : ℕ∞) < sspHittingTime t ω}) := by
              rw [lintegral_indicator (measurableSet_lt_sspHittingTime t k), setLIntegral_const,
                ← ENNReal.ofReal_toReal hμ_top, ← ENNReal.ofReal_mul hM₀, measureReal_def]
          _ ≤ ENNReal.ofReal (M * ρ ^ ((k - 1) / p)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (sspHittingTime_tail_le a₀ hP hπ.isSSPPolicy le_rfl hs ha k) hM₀)
    have hsum_real : Summable (fun k : ℕ ↦ M * ρ ^ ((k - 1) / p)) := by
      rw [← summable_nat_add_iff 1]; simp only [Nat.add_sub_cancel]
      exact (summable_pow_div hp hρ₀ hπ.sspImproperProb_lt_one).mul_left M
    have hle_sum : (∑' k : ℕ, ∫⁻ ω, ‖f k ω‖ₑ ∂μ) ≤
        ENNReal.ofReal (∑' k : ℕ, M * ρ ^ ((k - 1) / p)) :=
      (tsum_le_tsum hle_term).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hM₀ (pow_nonneg hρ₀ _)) hsum_real).symm
    exact (lt_of_le_of_lt hle_sum ENNReal.ofReal_lt_top).ne
  have hint_tsum := integral_tsum (fun k ↦ (measurable_episodeStep g t k).aestronglyMeasurable)
    hsum_norm
  rw [show (fun ω ↦ ∑' k : ℕ, f k ω) = sspEpisodeReturn g t from
    funext fun ω ↦ (sspEpisodeReturn_def g t ω).symm] at hint_tsum
  have hint_k : ∀ k : ℕ, ∫ ω, f k ω ∂μ =
      if k = 0 then sspExpectedStageCost P g s a
      else ∑ w : {z : S // z ≠ t}, P s a w.1 *
        ∑ v : {z : S // z ≠ t}, (sspNonTerminalMatrix P avail t π ^ (k - 1)) w v *
          sspPolicyStageCost P g avail (t := t) π v := fun k ↦ by
    have hdecomp : ∀ ω, f k ω = ∑ w : Fin (k + 2) → S × A,
        {ω' | ∀ i : Fin (k + 2), ω' i.1 = w i}.indicator
          (fun _ ↦ if ∀ i : Fin (k + 1), (w i.castSucc).1 ≠ t then
            g (w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).1
              (w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).2
              (w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1
          else 0) ω := fun ω ↦ by
      symm
      rw [Finset.sum_eq_single (fun i : Fin (k + 2) ↦ ω i.1)
        (fun w _ hw ↦ Set.indicator_of_notMem (fun hmem ↦ hw (funext fun i ↦ (hmem i).symm)) _)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      dsimp only [f]
      simp [lt_sspHittingTime_iff]
    simp_rw [hdecomp]
    rw [integral_finsetSum _ fun w _ ↦
      (integrable_indicator_iff (measurableSet_cylinder (k + 2) w)).mpr
        (integrableOn_const (measure_ne_top μ _))]
    simp_rw [integral_indicator_const _ (measurableSet_cylinder (k + 2) _), smul_eq_mul,
      mul_comm (μ.real _)]
    rw [sum_cylinder_mul_eq_nonTerminalStepMatrix hK t (s, a) (fun sa sa' ↦ g sa.1 sa.2 sa'.1) k,
      sum_nonTerminalStepMatrix_mul a₀ hπ.isSSPPolicy k ⟨s, hs⟩ ha]
    have hstep_cost : ∀ {s' : S} (hs' : s' ≠ t) {b : A} (hb : b ∈ avail s'),
        (∑ sa₂ : S × A, K (s', b) sa₂ * g s' b sa₂.1) =
          sspExpectedStageCost P g s' b := fun {s'} hs' {b} hb ↦ by
      have hnot : ¬ (s' = t ∨ b ∉ avail s') := by
        rintro (h | h)
        · exact hs' h
        · exact h hb
      rw [Fintype.sum_prod_type, sspExpectedStageCost_apply]
      refine Finset.sum_congr rfl fun s'' _ ↦ ?_
      simp only [K, sspStateActionMatrix_apply, hnot, ↓reduceIte]
      by_cases hs'' : s'' = t
      · subst hs''; simp
      · simp only [hs'', ↓reduceIte]
        rw [Finset.sum_congr rfl fun x _ ↦ mul_assoc (P s' b s'') (π s'' x) (g s' b s''),
          ← Finset.mul_sum, ← Finset.sum_mul, hπ.isSSPPolicy.sum_univ_eq_one hs'', one_mul]
    rcases k with _ | k
    · simp only [↓reduceIte]; exact hstep_cost hs ha
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun w _ ↦ congrArg (P s a w.1 * ·) ?_
      refine Finset.sum_congr rfl fun v _ ↦ congrArg (_ * ·) ?_
      exact Finset.sum_congr rfl fun a' ha' ↦ congrArg (π v.1 a' * ·) (hstep_cost v.2 ha')
  rw [hint_tsum, tsum_congr hint_k, Summable.tsum_eq_zero_add]
  · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [sspPolicyQValue_of_ne P g avail t π hs a]
    congr 1
    rw [← sum_sub_mul_sspPolicyValue P g avail t π s a]
    have htsum_sub : ∀ w v : {z : S // z ≠ t},
        Summable (fun m : ℕ ↦
          (sspNonTerminalMatrix P avail t π ^ m) w v * sspPolicyStageCost P g avail (t := t) π v) :=
      fun w v ↦ (summable_pow_sspNonTerminalMatrix hP hπ w v).mul_right _
    have htsum_v : ∀ w : {z : S // z ≠ t},
        Summable (fun m : ℕ ↦ ∑ v : {z : S // z ≠ t},
          (sspNonTerminalMatrix P avail t π ^ m) w v * sspPolicyStageCost P g avail (t := t) π v) :=
      fun w ↦ summable_sum fun v _ ↦ htsum_sub w v
    rw [Summable.tsum_finsetSum fun w _ ↦ (htsum_v w).mul_left (P s a w.1)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum fun v _ ↦ htsum_sub w v,
      sspPolicyValue_of_ne P g avail t π w.2, Matrix.mulVec, dotProduct]
    exact congrArg (P s a w.1 * ·) (Finset.sum_congr rfl fun v _ ↦ by
      rw [tsum_mul_right, sspResolvent_apply])
  · rw [← summable_nat_add_iff 1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact summable_sum fun w _ ↦ (summable_sum fun v _ ↦
      (summable_pow_sspNonTerminalMatrix hP hπ w v).mul_right _).mul_left (P s a w.1)

/-- Policy-averaged episode return equals `sspPolicyValue` at every non-terminal state `s ≠ t`. -/
theorem sum_mul_integral_sspEpisodeReturn_eq_sspPolicyValue [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) :
    ∑ a ∈ avail s, π s a *
        (∫ ω, sspEpisodeReturn g t ω
          ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) =
      sspPolicyValue P g avail t π s := by
  rw [sspPolicyValue_eq_sum_sspPolicyQValue g hP hπ hs]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [integral_sspEpisodeReturn_eq_sspPolicyQValue g a₀ hP hπ hs ha]

end EpisodeReturnIntegrabilityAndExpectations

/-! ### 3. Initial-Distribution Trajectory Law and Moment Identities -/

section InitialDistributionPathLaw

variable {S A : Type*}

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (I : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ I, μ i) E = ∑ i ∈ I, μ i E := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.sum_insert hi, ih]

private lemma memLp_finset_sum_measure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ι : Type*} (I : Finset ι) (μ : ι → Measure α) {f : α → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ I, MemLp f p (μ i)) :
    MemLp f p (∑ i ∈ I, μ i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, memLp_iff, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i I)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Trajectory law on `ℕ → S × A` generated by drawing an initial state `s` from `ν : S → ℝ`
and initial available action `a ∈ avail s` from `π s`, then following the stationary policy `π`
under transition kernel `P` with target `t` and fallback action `a₀`. -/
noncomputable def sspInitialPathLaw [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (a₀ : A) (ν : S → ℝ) (π : S → A → ℝ) :
    Measure (ℕ → S × A) :=
  let _ := Fintype.ofFinite A
  ∑ s : S, ENNReal.ofReal (ν s) •
    ∑ a ∈ avail s, ENNReal.ofReal (π s a) •
      Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)

/-- Definitional unfolding of `ProbabilityTheory.sspInitialPathLaw`. -/
lemma sspInitialPathLaw_def [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A]
    [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (a₀ : A) (ν : S → ℝ) (π : S → A → ℝ) :
    sspInitialPathLaw P avail t a₀ ν π =
      let _ := Fintype.ofFinite A
      ∑ s : S, ENNReal.ofReal (ν s) •
        ∑ a ∈ avail s, ENNReal.ofReal (π s a) •
          Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a) :=
  rfl

private lemma isFiniteMeasure_sspInitialPathLaw [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π) (ν : S → ℝ) :
    IsFiniteMeasure (sspInitialPathLaw P avail t a₀ ν π) := by
  let _ := Fintype.ofFinite A
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  refine ⟨?_⟩
  rw [sspInitialPathLaw_def, finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun a _ ↦ ?_)
  have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- When `ν` is a probability distribution on `S` supported on `S \ {t}` (`ν t = 0`), `P` is an SSP
transition kernel, and `π` is a feasible SSP policy, `sspInitialPathLaw P avail t a₀ ν π` is a
probability measure on `ℕ → S × A`. -/
theorem isProbabilityMeasure_sspInitialPathLaw [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} (a₀ : A) {ν : S → ℝ} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    (hν₀ : ∀ s, 0 ≤ ν s) (hνt : ν t = 0) (hν1 : ∑ s, ν s = 1) :
    IsProbabilityMeasure (sspInitialPathLaw P avail t a₀ ν π) := by
  let _ := Fintype.ofFinite A
  have hK := kernelIsStochasticMatrix_sspStateActionMatrix a₀ hP hπ
  refine ⟨?_⟩
  rw [sspInitialPathLaw_def, finset_sum_measure_apply]
  have hterm : ∀ s : S,
      (ENNReal.ofReal (ν s) • ∑ a ∈ avail s, ENNReal.ofReal (π s a) •
        Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) Set.univ =
      ENNReal.ofReal (ν s) := fun s ↦ by
    by_cases hs : s = t
    · subst hs; simp [hνt]
    · rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
      have ha_term : ∀ a ∈ avail s,
          (ENNReal.ofReal (π s a) •
            Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) Set.univ =
          ENNReal.ofReal (π s a) := fun a _ ↦ by
        have _ := Kernel.isProbabilityMeasure_pathLaw hK (s, a)
        rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [Finset.sum_congr rfl ha_term,
        ← ENNReal.ofReal_sum_of_nonneg (fun a ha ↦ hπ.nonneg hs ha),
        hπ.sum_eq_one hs, ENNReal.ofReal_one, mul_one]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s,
    ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hν₀ s), hν1, ENNReal.ofReal_one]

/-- Square-integrability (`MemLp _ 2`) of `sspEpisodeReturn g t` under `sspInitialPathLaw` for any
proper SSP policy `π` and initial weight function `ν` vanishing at `t`. -/
theorem memLp_two_sspEpisodeReturn_sspInitialPathLaw [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    (ν : S → ℝ) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    (hνt : ν t = 0) :
    MemLp (sspEpisodeReturn g t) 2 (sspInitialPathLaw P avail t a₀ ν π) := by
  let _ := Fintype.ofFinite A
  rw [sspInitialPathLaw_def]
  refine memLp_finset_sum_measure Finset.univ _ fun s _ ↦ ?_
  by_cases hs : s = t
  · subst hs; simp only [hνt, ENNReal.ofReal_zero, zero_smul]
    rw [memLp_iff, eLpNorm_measure_zero]; exact ENNReal.zero_lt_top
  · refine (memLp_finset_sum_measure (avail s) _ fun a ha ↦ ?_).smul_measure ENNReal.ofReal_ne_top
    exact (memLp_two_sspEpisodeReturn g a₀ hP hπ hs ha).smul_measure ENNReal.ofReal_ne_top

/-- First-moment integrability of `sspEpisodeReturn g t` under `sspInitialPathLaw` for any proper
SSP policy `π` and initial weight function `ν` vanishing at `t`. -/
theorem integrable_sspEpisodeReturn_sspInitialPathLaw [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    (ν : S → ℝ) {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    (hνt : ν t = 0) :
    Integrable (sspEpisodeReturn g t) (sspInitialPathLaw P avail t a₀ ν π) := by
  have _ := isFiniteMeasure_sspInitialPathLaw a₀ hP hπ.isSSPPolicy ν
  exact (memLp_two_sspEpisodeReturn_sspInitialPathLaw g a₀ ν hP hπ hνt).integrable one_le_two

/-- Exact expected episode return under `sspInitialPathLaw P avail t a₀ ν π`:
`∫ ω, sspEpisodeReturn g t ω ∂(sspInitialPathLaw P avail t a₀ ν π) = ∑ s : S, ν s * V_π(s)`. -/
theorem integral_sspInitialPathLaw_episodeReturn [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {ν : S → ℝ} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    (hν₀ : ∀ s, 0 ≤ ν s) (hνt : ν t = 0) :
    ∫ ω, sspEpisodeReturn g t ω ∂(sspInitialPathLaw P avail t a₀ ν π) =
      ∑ s : S, ν s * sspPolicyValue P g avail t π s := by
  let _ := Fintype.ofFinite A
  rw [sspInitialPathLaw_def]
  have hint_s : ∀ s ∈ (Finset.univ : Finset S),
      Integrable (sspEpisodeReturn g t)
        (ENNReal.ofReal (ν s) • ∑ a ∈ avail s, ENNReal.ofReal (π s a) •
          Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) := fun s _ ↦ by
    by_cases hs : s = t
    · subst hs; simp [hνt]
    · refine (integrable_finsetSum_measure.mpr fun a ha ↦ ?_).smul_measure ENNReal.ofReal_ne_top
      exact (integrable_sspEpisodeReturn g a₀ hP hπ hs ha).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint_s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = t
  · subst hs; simp [hνt]
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hν₀ s)]
    congr 1
    have hint_a : ∀ a ∈ avail s,
        Integrable (sspEpisodeReturn g t)
          (ENNReal.ofReal (π s a) •
            Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)) := fun a ha ↦
      (integrable_sspEpisodeReturn g a₀ hP hπ hs ha).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure hint_a]
    have ha_eq : ∀ a ∈ avail s,
        (∫ ω, sspEpisodeReturn g t ω
          ∂(ENNReal.ofReal (π s a) •
            Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a))) =
        π s a * ∫ ω, sspEpisodeReturn g t ω
          ∂Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a) := fun a ha ↦ by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hπ.isSSPPolicy.nonneg hs ha)]
    rw [Finset.sum_congr rfl ha_eq]
    exact sum_mul_integral_sspEpisodeReturn_eq_sspPolicyValue g a₀ hP hπ hs

/-- Uniform second-moment upper bound for `sspEpisodeReturn g t` under `sspInitialPathLaw`:
when `∑ s, ν s ≤ 1`, `ν t = 0`, `ν ≥ 0`, `|g| ≤ M`, and `sspImproperProb P avail t π ≤ ρ < 1`,
`∫ ω, (sspEpisodeReturn g t ω) ^ 2 ∂(sspInitialPathLaw P avail t a₀ ν π) ≤
  sspEpisodeReturnSqBound (Fintype.card {z : S // z ≠ t}) M ρ`. -/
theorem integral_sspInitialPathLaw_episodeReturn_sq_le [Fintype S] [DecidableEq S]
    [Finite A] [DecidableEq A] [MeasurableSpace (S × A)] [MeasurableSingletonClass (S × A)]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} (a₀ : A)
    {ν : S → ℝ} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ M : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ) (hρ_lt : ρ < 1)
    (hg : ∀ s' ≠ t, ∀ a' ∈ avail s', ∀ s'', |g s' a' s''| ≤ M)
    (hν₀ : ∀ s, 0 ≤ ν s) (hνt : ν t = 0) (hν1 : ∑ s, ν s ≤ 1) :
    ∫ ω, (sspEpisodeReturn g t ω) ^ 2 ∂(sspInitialPathLaw P avail t a₀ ν π) ≤
      sspEpisodeReturnSqBound (Fintype.card {z : S // z ≠ t}) M ρ := by
  let _ := Fintype.ofFinite A
  have hproper : IsProperSSPPolicy P avail t π := ⟨hπ, hρ.trans_lt hρ_lt⟩
  set B := sspEpisodeReturnSqBound (Fintype.card {z : S // z ≠ t}) M ρ
  have hB₀ : 0 ≤ B := by simp only [B, sspEpisodeReturnSqBound_apply]; positivity
  set μ := fun s a ↦ Kernel.pathLaw (sspStateActionMatrix P avail t a₀ π) (s, a)
  rw [sspInitialPathLaw_def]
  have hint_a : ∀ {s : S} (_hs : s ≠ t), ∀ a ∈ avail s,
      Integrable (fun ω ↦ (sspEpisodeReturn g t ω) ^ 2) (ENNReal.ofReal (π s a) • μ s a) :=
    fun {s} hs a ha ↦
      (memLp_two_sspEpisodeReturn g a₀ hP hproper hs ha).integrable_sq.smul_measure
        ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure fun s _ ↦ by
    by_cases hs : s = t
    · subst hs; simp [hνt]
    · exact (integrable_finsetSum_measure.mpr (hint_a hs)).smul_measure ENNReal.ofReal_ne_top]
  calc ∑ s : S,
          ∫ ω, (sspEpisodeReturn g t ω) ^ 2 ∂(ENNReal.ofReal (ν s) • ∑ a ∈ avail s,
            ENNReal.ofReal (π s a) • μ s a)
      ≤ ∑ s : S, ν s * B := Finset.sum_le_sum fun s _ ↦ by
        by_cases hs : s = t
        · subst hs; simp [hνt]
        · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hν₀ s),
            integral_finsetSum_measure (hint_a hs)]
          refine mul_le_mul_of_nonneg_left ?_ (hν₀ s)
          calc ∑ a ∈ avail s, ∫ ω, (sspEpisodeReturn g t ω) ^ 2 ∂(ENNReal.ofReal (π s a) • μ s a)
              ≤ ∑ a ∈ avail s, π s a * B := Finset.sum_le_sum fun a ha ↦ by
                rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hπ.nonneg hs ha)]
                exact mul_le_mul_of_nonneg_left
                  (integral_sspEpisodeReturn_sq_le g a₀ hP hπ hρ hρ_lt hg hs ha) (hπ.nonneg hs ha)
            _ = (∑ a ∈ avail s, π s a) * B := (Finset.sum_mul _ _ _).symm
            _ = B := by rw [hπ.sum_eq_one hs, one_mul]
    _ = (∑ s : S, ν s) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hν1 hB₀
    _ = B := one_mul B

end InitialDistributionPathLaw

end ProbabilityTheory
