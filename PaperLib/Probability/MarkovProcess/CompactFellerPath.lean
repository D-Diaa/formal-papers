module

public import PaperLib.Probability.MarkovProcess.CompactFellerTransition
public import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.CylindricalBorel
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Càdlàg Path Modification for Compact Feller Semigroups

This module constructs, under standard Lean axioms, the canonical càdlàg path law
`compactFellerPathLaw` on `SkorokhodSpace K` associated with a positive conservative strongly
continuous contraction semigroup `S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)` on a compact
metric Borel space `K`, using Doob upcrossing inequalities for discounted resolvent submartingales
along dyadic grids.

## Main results

- `PaperLib.ProbabilityTheory.compactFellerPathLaw`: the canonical probability measure on
  `SkorokhodSpace K` starting at `x`.
- `PaperLib.ProbabilityTheory.compactFellerPathLaw_eval_zero`: almost sure initial condition
  `ω 0 = x`.
- `PaperLib.ProbabilityTheory.iterFeller`: iterated semigroup operator computing finite-dimensional
  product expectations along monotone time tuples.
- `PaperLib.ProbabilityTheory.integral_prod_compactFellerPathLaw`: finite-dimensional product
  expectation formula matching `iterFeller`.
- `PaperLib.ProbabilityTheory.integral_eval_compactFellerPathLaw`: one-dimensional marginal
  expectation matching `S t g x`.
-/

open scoped NNReal ENNReal Topology ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory

public section

namespace PaperLib.ProbabilityTheory

/-! ### Dyadic grid geometry and deterministic upcrossing limits -/

section DyadicUpcrossings

private def dyadicPt (n k : ℕ) : ℚ≥0 := (k : ℚ≥0) / ((2 : ℚ≥0) ^ n)

private lemma dyadicPt_strictMono (n : ℕ) : StrictMono (dyadicPt n) := fun _ _ h ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

private lemma dyadicPt_succ_double (n k : ℕ) : dyadicPt (n + 1) (2 * k) = dyadicPt n k := by
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm ((2 : ℚ≥0) ^ n) 2]
  exact mul_div_mul_left (k : ℚ≥0) ((2 : ℚ≥0) ^ n) (by norm_num)

private lemma dyadicPt_add_pow (m d k : ℕ) : dyadicPt (m + d) (k * 2 ^ d) = dyadicPt m k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, ← mul_assoc, mul_comm (k * 2 ^ d) 2, dyadicPt_succ_double, ih]

private def dyadicSet : Set ℚ≥0 := {q | ∃ n k : ℕ, q = dyadicPt n k}

private lemma exists_dyadic_btwn {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ n k : ℕ, u < (dyadicPt n k : ℝ) ∧ (dyadicPt n k : ℝ) < v := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (v - u))
  have h2n : 1 / (v - u) < (2 : ℝ) ^ n :=
    lt_of_lt_of_le hn (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨n, Nat.floor (u * (2 : ℝ) ^ n) + 1, ?_, ?_⟩
  · simp only [dyadicPt, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow, NNRat.cast_ofNat]
    rw [lt_div_iff₀ hpos]; exact_mod_cast Nat.lt_floor_add_one (u * (2 : ℝ) ^ n)
  · simp only [dyadicPt, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow, NNRat.cast_ofNat]
    rw [div_lt_iff₀ hpos]
    have hfl : (Nat.floor (u * (2 : ℝ) ^ n) : ℝ) ≤ u * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hu hpos.le)
    have h1 : 1 < (v - u) * (2 : ℝ) ^ n := by
      have := (div_lt_iff₀ (sub_pos.mpr huv)).mp h2n; linarith
    push_cast; linarith

private lemma neBot_dyadic_gt (t : ℝ≥0) :
    (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet).NeBot := by
  rw [Filter.inf_principal_neBot_iff]; intro s hs
  rcases Filter.mem_comap.mp hs with ⟨U, hU, hUsub⟩
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hεsub⟩
  obtain ⟨n, k, h1, h2⟩ := exists_dyadic_btwn (NNReal.coe_nonneg t) (lt_add_of_pos_right (t : ℝ) hε)
  refine ⟨dyadicPt n k, hUsub (hεsub ⟨?_, h1⟩), n, k, rfl⟩
  change |(dyadicPt n k : ℝ) - (t : ℝ)| < ε; rw [abs_of_pos (sub_pos.mpr h1)]; linarith

private lemma neBot_dyadic_lt {t : ℝ≥0} (ht : 0 < t) :
    (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[<] t) ⊓ 𝓟 dyadicSet).NeBot := by
  rw [Filter.inf_principal_neBot_iff]; intro s hs
  rcases Filter.mem_comap.mp hs with ⟨U, hU, hUsub⟩
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hεsub⟩
  obtain ⟨n, k, h1, h2⟩ := exists_dyadic_btwn (le_max_left 0 ((t : ℝ) - ε))
    (max_lt (show (0 : ℝ) < (t : ℝ) from ht) (sub_lt_self _ hε))
  refine ⟨dyadicPt n k, hUsub (hεsub ⟨?_, h2⟩), n, k, rfl⟩
  change |(dyadicPt n k : ℝ) - (t : ℝ)| < ε; rw [abs_of_neg (sub_neg.mpr h2)]
  have := lt_of_le_of_lt (le_max_right 0 ((t : ℝ) - ε)) h1; linarith

private lemma le_upcrossingsBefore_of_alternating {Ω : Type*} {a b : ℝ} (hab : a < b)
    (f : ℕ → Ω → ℝ) (N k : ℕ) (ω : Ω)
    (l u : Fin k → ℕ) (hl : ∀ r, l r < u r) (hu : ∀ r, u r < N)
    (hsep : ∀ r : ℕ, (hr : r + 1 < k) → u ⟨r, by omega⟩ < l ⟨r + 1, hr⟩)
    (hfa : ∀ r, f (l r) ω ≤ a) (hfb : ∀ r, b ≤ f (u r) ω) :
    k ≤ upcrossingsBefore a b f N ω := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' =>
    have hstep : ∀ (r : ℕ) (hr : r < k' + 1), upperCrossingTime a b f N (r + 1) ω ≤ u ⟨r, hr⟩ := by
      intro r; induction r with
      | zero =>
        intro hr
        have hlow : lowerCrossingTime a b f N 0 ω ≤ l ⟨0, hr⟩ := by
          rw [lowerCrossingTime_zero]
          exact hittingBtwn_le_of_mem (Nat.zero_le _) (le_of_lt ((hl _).trans (hu _))) (hfa _)
        rw [upperCrossingTime_succ_eq]
        exact hittingBtwn_le_of_mem (hlow.trans (le_of_lt (hl _))) (le_of_lt (hu _)) (hfb _)
      | succ r ih =>
        intro hr
        have hlow : lowerCrossingTime a b f N (r + 1) ω ≤ l ⟨r + 1, hr⟩ :=
          hittingBtwn_le_of_mem ((ih (by omega)).trans (le_of_lt (hsep r hr)))
            (le_of_lt ((hl _).trans (hu _))) (hfa _)
        rw [upperCrossingTime_succ_eq]
        exact hittingBtwn_le_of_mem (hlow.trans (le_of_lt (hl _))) (le_of_lt (hu _)) (hfb _)
    by_contra hlt; push Not at hlt
    have := upperCrossingTime_eq_of_upcrossingsBefore_lt hab hlt
    have := hstep k' (Nat.lt_succ_self k'); have := hu ⟨k', Nat.lt_succ_self k'⟩; omega

private noncomputable def dyadicUpcross {Ω : Type*} (T : ℕ) (a b : ℝ) (φ : ℚ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℕ :=
  upcrossingsBefore a b (fun k ω ↦ φ (dyadicPt n (min k ((T + 1) * 2 ^ n))) ω)
    ((T + 1) * 2 ^ n) ω

private lemma dyadicUpcross_mono {Ω : Type*} (T : ℕ) {a b : ℝ} (hab : a < b) (φ : ℚ≥0 → Ω → ℝ)
    (ω : Ω) : Monotone (fun n ↦ dyadicUpcross T a b φ n ω) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  set N := (T + 1) * 2 ^ n
  set f₁ : ℕ → Ω → ℝ := fun k ω ↦ φ (dyadicPt n (min k N)) ω
  set f₂ : ℕ → Ω → ℝ := fun k ω ↦ φ (dyadicPt (n + 1) (min k ((T + 1) * 2 ^ (n + 1)))) ω
  set U := upcrossingsBefore a b f₁ N ω
  by_cases hU : U = 0
  · change U ≤ _; rw [hU]; exact Nat.zero_le _
  have hN : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero hU) (upcrossingsBefore_le f₁ ω hab)
  have h2N : (T + 1) * 2 ^ (n + 1) = 2 * N := by simp only [N, pow_succ]; ring
  have hlt1 : ∀ r : Fin U, upperCrossingTime a b f₁ N (r.1 + 1) ω < N := fun r ↦
    upperCrossingTime_lt_of_le_upcrossingsBefore hN hab (Nat.succ_le_of_lt r.2)
  have hltL : ∀ r : Fin U, lowerCrossingTime a b f₁ N r.1 ω < N := fun r ↦
    lowerCrossingTime_lt_of_lt_upcrossingsBefore hN hab r.2
  refine le_upcrossingsBefore_of_alternating hab f₂ ((T + 1) * 2 ^ (n + 1)) U ω
    (fun r ↦ 2 * lowerCrossingTime a b f₁ N r.1 ω)
    (fun r ↦ 2 * upperCrossingTime a b f₁ N (r.1 + 1) ω)
    (fun r ↦ by have := lowerCrossingTime_lt_upperCrossingTime hab (ne_of_lt (hlt1 r)); omega)
    (fun r ↦ by have := hlt1 r; omega)
    (fun r hr ↦ by
      have := upperCrossingTime_lt_lowerCrossingTime hab (ne_of_lt (hltL ⟨r + 1, hr⟩))
      dsimp only; omega) ?_ ?_
  · intro r; have hlt := hltL r
    have hEq : f₂ (2 * lowerCrossingTime a b f₁ N r.1 ω) ω =
        f₁ (lowerCrossingTime a b f₁ N r.1 ω) ω := by
      simp only [f₂, f₁, min_eq_left (le_of_lt hlt), dyadicPt_succ_double,
        min_eq_left (show 2 * lowerCrossingTime a b f₁ N r.1 ω ≤ (T + 1) * 2 ^ (n + 1) by omega)]
    rw [hEq]; exact stoppedValue_lowerCrossingTime (ne_of_lt hlt)
  · intro r; have hlt := hlt1 r
    have hEq : f₂ (2 * upperCrossingTime a b f₁ N (r.1 + 1) ω) ω =
        f₁ (upperCrossingTime a b f₁ N (r.1 + 1) ω) ω := by
      simp only [f₂, f₁, min_eq_left (le_of_lt hlt), dyadicPt_succ_double,
        min_eq_left (show 2 * upperCrossingTime a b f₁ N (r.1 + 1) ω ≤
          (T + 1) * 2 ^ (n + 1) by omega)]
    rw [hEq]; exact stoppedValue_upperCrossingTime (ne_of_lt hlt)

private lemma exists_two_clusterPts_of_not_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ} {M : ℝ} (hbdd : ∀ᶠ i in l, f i ∈ Set.Icc (-M) M)
    (hnot : ∀ L : ℝ, ¬ Tendsto f l (𝓝 L)) :
    ∃ L₁ L₂ : ℝ, L₁ < L₂ ∧ MapClusterPt L₁ l f ∧ MapClusterPt L₂ l f := by
  have ⟨L₁, _, hL₁⟩ := isCompact_Icc.exists_mapClusterPt (Filter.tendsto_principal.mpr hbdd)
  have hnot1 := hnot L₁; rw [Metric.tendsto_nhds] at hnot1; push Not at hnot1
  rcases hnot1 with ⟨ε, hε, hfreq⟩
  have : (l ⊓ 𝓟 {i | ε ≤ dist (f i) L₁}).NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦
    let ⟨i, hi1, hi2⟩ := (hfreq.and_eventually hs).exists; ⟨i, hi2, hi1⟩
  have hball : ∀ᶠ i in l ⊓ 𝓟 {i | ε ≤ dist (f i) L₁}, f i ∈ (Metric.ball L₁ ε)ᶜ :=
    Filter.mem_inf_of_right (Filter.mem_principal.mpr fun _ hi ↦ by
      simpa [Metric.mem_ball, not_lt] using hi)
  have ⟨L₂, hL₂mem, hL₂cl⟩ :=
    (isCompact_Icc.inter_right (Metric.isOpen_ball (x := L₁) (ε :=
      ε)).isClosed_compl).exists_mapClusterPt
    (Filter.tendsto_principal.mpr ((hbdd.filter_mono inf_le_left).and hball))
  rcases lt_or_gt_of_ne (fun h : L₂ = L₁ ↦ hL₂mem.2 (h ▸ Metric.mem_ball_self hε)) with hlt | hgt
  · exact ⟨L₂, L₁, hlt, hL₂cl.mono inf_le_left, hL₁⟩
  · exact ⟨L₁, L₂, hgt, hL₁, hL₂cl.mono inf_le_left⟩

private lemma exists_dyadic_right_left_limits {Ω : Type*} {φ : ℚ≥0 → Ω → ℝ} {ω : Ω} {M : ℝ}
    (hbdd : ∀ q, |φ q ω| ≤ M)
    (hfin : ∀ (T : ℕ) (a b : ℚ), a < b →
      (⨆ n : ℕ, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ≥0∞)) < ∞) :
    (∀ t : ℝ≥0, ∃ L : ℝ, Tendsto (fun q ↦ φ q ω) (comap ((↑) : ℚ≥0 →
      ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) (𝓝 L)) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ L : ℝ, Tendsto (fun q ↦ φ q ω) (comap ((↑) : ℚ≥0 →
      ℝ≥0) (𝓝[<] t) ⊓ 𝓟 dyadicSet) (𝓝 L)) := by
  have hcontra : ∀ (T : ℕ) (a b : ℚ), a < b →
      (∀ k : ℕ, ∃ (r s : Fin k → ℚ≥0), (∀ i, r i ∈ dyadicSet) ∧ (∀ i, s i ∈ dyadicSet) ∧
        (∀ i, r i < s i) ∧ (∀ i, s i ≤ (T : ℚ≥0)) ∧
        (∀ i : ℕ, (hi : i + 1 < k) → s ⟨i, by omega⟩ < r ⟨i + 1, hi⟩) ∧
        (∀ i, φ (r i) ω ≤ a) ∧ (∀ i, (b : ℝ) ≤ φ (s i) ω)) → False := by
    intro T a b hab hch
    refine ne_of_lt (hfin T a b hab) (eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_))
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hc)
    rcases hch k with ⟨r, s, hrD, hsD, hrs, hsT, hsep, hfa, hfb⟩
    choose nr kr hkr using hrD
    choose ns ks hks using hsD
    set n := (Finset.univ.sup nr) ⊔ (Finset.univ.sup ns)
    let l : Fin k → ℕ := fun i ↦ kr i * 2 ^ (n - nr i)
    let u : Fin k → ℕ := fun i ↦ ks i * 2 ^ (n - ns i)
    have hrl : ∀ i, dyadicPt n (l i) = r i := fun i ↦ by
      have hle : nr i ≤ n := le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left
      rw [hkr i, ← dyadicPt_add_pow (nr i) (n - nr i) (kr i), Nat.add_sub_of_le hle]
    have hsu : ∀ i, dyadicPt n (u i) = s i := fun i ↦ by
      have hle : ns i ≤ n := le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right
      rw [hks i, ← dyadicPt_add_pow (ns i) (n - ns i) (ks i), Nat.add_sub_of_le hle]
    have huN : ∀ i, u i < (T + 1) * 2 ^ n := fun i ↦ by
      have hlt : dyadicPt n (u i) < dyadicPt n ((T + 1) * 2 ^ n) := by
        rw [hsu i]; simp only [dyadicPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_div_cancel_right₀ _ (by positivity)]
        exact lt_of_le_of_lt (hsT i) (by exact_mod_cast Nat.lt_succ_self T)
      exact (dyadicPt_strictMono n).lt_iff_lt.mp hlt
    have hle_k : k ≤ dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω :=
      le_upcrossingsBefore_of_alternating (Rat.cast_lt.mpr hab) _ ((T + 1) * 2 ^ n) k ω l u
        (fun i ↦ (dyadicPt_strictMono n).lt_iff_lt.mp (by rw [hrl, hsu]; exact hrs i)) huN
        (fun i hi ↦ (dyadicPt_strictMono n).lt_iff_lt.mp (by rw [hsu, hrl]; exact hsep i hi))
        (fun i ↦ by
          have hlN : l i < (T + 1) * 2 ^ n :=
            lt_trans ((dyadicPt_strictMono n).lt_iff_lt.mp (by rw [hrl, hsu]; exact hrs i)) (huN i)
          simp only [min_eq_left (le_of_lt hlN), hrl]; exact hfa i)
        (fun i ↦ by simp only [min_eq_left (le_of_lt (huN i)), hsu]; exact hfb i)
    exact lt_of_lt_of_le hk (le_trans (Nat.cast_le.mpr hle_k)
      (le_iSup (fun m ↦ (dyadicUpcross T (a : ℝ) (b : ℝ) φ m ω : ℝ≥0∞)) n))
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have := neBot_dyadic_gt t
    obtain ⟨L₁, L₂, hL12, hcl1, hcl2⟩ := exists_two_clusterPts_of_not_tendsto
      (Filter.Eventually.of_forall fun q ↦ abs_le.mp (hbdd q)) hnot
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hL12
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    set T : ℕ := Nat.floor (t : ℝ) + 1
    have htT : (t : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    refine hcontra T a b (Rat.cast_lt (K := ℝ).mp hb1) fun k ↦ ?_
    suffices ∃ (r s : Fin k → ℚ≥0), (∀ i, r i ∈ dyadicSet) ∧ (∀ i, s i ∈ dyadicSet) ∧
        (∀ i, (t : ℝ) < (r i : ℝ)) ∧ (∀ i, r i < s i) ∧ (∀ i, s i ≤ (T : ℚ≥0)) ∧
        (∀ i : ℕ, (hi : i + 1 < k) → s ⟨i, by omega⟩ < r ⟨i + 1, hi⟩) ∧
        (∀ i, φ (r i) ω ≤ a) ∧ (∀ i, (b : ℝ) ≤ φ (s i) ω) by
      rcases this with ⟨r, s, h1, h2, _, h3⟩; exact ⟨r, s, h1, h2, h3⟩
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      rcases ih with ⟨r, s, hrD, hsD, htr, hrs, hsT, hsep, hfa, hfb⟩
      set δ : ℝ := if hk : k = 0 then (T : ℝ) else (r ⟨0, Nat.pos_of_ne_zero hk⟩ : ℝ)
      have htδ : (t : ℝ) < δ := by by_cases hk : k = 0 <;> simp [δ, hk, htT, htr]
      have mkEv : ∀ b' : ℝ≥0, t < b' → ∀ᶠ q : ℚ≥0 in
          comap ((↑) : ℚ≥0 →
            ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet, (q : ℝ≥0) ∈ Set.Ioo t b' ∧ q ∈ dyadicSet :=
        fun b' hb' ↦ Filter.inter_mem
          (Filter.mem_inf_of_left (Filter.mem_comap.mpr ⟨_, Ioo_mem_nhdsGT hb', Set.Subset.rfl⟩))
          (Filter.mem_inf_of_right (Filter.mem_principal_self dyadicSet))
      obtain ⟨s₀, hbs₀, hs₀m, hs₀D⟩ :=
        ((mapClusterPt_iff_frequently.mp hcl2 _ (Ioi_mem_nhds hb2)).and_eventually
        (mkEv ⟨δ, le_trans (NNReal.coe_nonneg t) htδ.le⟩ htδ)).exists
      obtain ⟨r₀, har₀, hr₀m, hr₀D⟩ :=
        ((mapClusterPt_iff_frequently.mp hcl1 _ (Iio_mem_nhds ha1)).and_eventually
        (mkEv (s₀ : ℝ≥0) hs₀m.1)).exists
      have hs₀T : s₀ ≤ (T : ℚ≥0) := by
        have hs₀δ : (s₀ : ℝ) < δ := hs₀m.2
        by_cases hk : k = 0
        · simp only [δ, hk, ↓reduceDIte] at hs₀δ; exact_mod_cast hs₀δ.le
        · simp only [δ, hk, ↓reduceDIte] at hs₀δ
          exact le_trans (by exact_mod_cast hs₀δ.le)
            ((hrs ⟨0, Nat.pos_of_ne_zero hk⟩).le.trans (hsT _))
      refine ⟨Fin.cons r₀ r, Fin.cons s₀ s, fun i ↦ Fin.cases hr₀D hrD i,
        fun i ↦ Fin.cases hs₀D hsD i, fun i ↦ Fin.cases hr₀m.1 htr i,
        fun i ↦ Fin.cases (NNRat.cast_lt.mp hr₀m.2) hrs i, fun i ↦ Fin.cases hs₀T hsT i,
        fun i hi ↦ ?_, fun i ↦ Fin.cases har₀.le hfa i, fun i ↦ Fin.cases hbs₀.le hfb i⟩
      cases i with
      | zero =>
        have hk : k ≠ 0 := by omega
        have hs₀δ : (s₀ : ℝ) < δ := hs₀m.2
        simp only [δ, hk, ↓reduceDIte] at hs₀δ; exact_mod_cast hs₀δ
      | succ i' => exact hsep i' (by omega)
  · by_contra hnot; push Not at hnot
    have := neBot_dyadic_lt ht
    obtain ⟨L₁, L₂, hL12, hcl1, hcl2⟩ := exists_two_clusterPts_of_not_tendsto
      (Filter.Eventually.of_forall fun q ↦ abs_le.mp (hbdd q)) hnot
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hL12
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    set T : ℕ := Nat.ceil (t : ℝ)
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.le_ceil (t : ℝ)
    refine hcontra T a b (Rat.cast_lt (K := ℝ).mp hb1) fun k ↦ ?_
    suffices ∃ (r s : Fin k → ℚ≥0), (∀ i, r i ∈ dyadicSet) ∧ (∀ i, s i ∈ dyadicSet) ∧
        (∀ i, r i < s i) ∧ (∀ i, (s i : ℝ≥0) < t) ∧
        (∀ i : ℕ, (hi : i + 1 < k) → s ⟨i, by omega⟩ < r ⟨i + 1, hi⟩) ∧
        (∀ i, φ (r i) ω ≤ a) ∧ (∀ i, (b : ℝ) ≤ φ (s i) ω) by
      rcases this with ⟨r, s, hrD, hsD, hrs, hst, hsep, hfa, hfb⟩
      exact ⟨r, s, hrD, hsD, hrs, fun i ↦ by
        have h1 : ((s i : ℚ≥0) : ℝ) ≤ (T : ℝ) := (NNReal.coe_lt_coe.mpr (hst i)).le.trans htT
        exact_mod_cast h1, hsep, hfa, hfb⟩
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      rcases ih with ⟨r, s, hrD, hsD, hrs, hst, hsep, hfa, hfb⟩
      set δ : ℝ≥0 := if hk : k = 0 then 0 else (s ⟨k - 1, by omega⟩ : ℝ≥0)
      have hδt : δ < t := by by_cases hk : k = 0 <;> simp [δ, hk, ht, hst]
      have mkEv : ∀ a' : ℝ≥0, a' < t → ∀ᶠ q : ℚ≥0 in
          comap ((↑) : ℚ≥0 →
            ℝ≥0) (𝓝[<] t) ⊓ 𝓟 dyadicSet, (q : ℝ≥0) ∈ Set.Ioo a' t ∧ q ∈ dyadicSet :=
        fun a' ha' ↦ Filter.inter_mem
          (Filter.mem_inf_of_left (Filter.mem_comap.mpr ⟨_, Ioo_mem_nhdsLT ha', Set.Subset.rfl⟩))
          (Filter.mem_inf_of_right (Filter.mem_principal_self dyadicSet))
      obtain ⟨r₁, har₁, hr₁m, hr₁D⟩ :=
        ((mapClusterPt_iff_frequently.mp hcl1 _ (Iio_mem_nhds ha1)).and_eventually
          (mkEv δ hδt)).exists
      obtain ⟨s₁, hbs₁, hs₁m, hs₁D⟩ :=
        ((mapClusterPt_iff_frequently.mp hcl2 _ (Ioi_mem_nhds hb2)).and_eventually
          (mkEv (r₁ : ℝ≥0) hr₁m.2)).exists
      refine ⟨Fin.snoc r r₁, Fin.snoc s s₁,
        fun i ↦ Fin.lastCases (by simpa using hr₁D) (fun j ↦ by simpa using hrD j) i,
        fun i ↦ Fin.lastCases (by simpa using hs₁D) (fun j ↦ by simpa using hsD j) i,
        fun i ↦ Fin.lastCases (by simpa using NNRat.cast_lt.mp hs₁m.1)
          (fun j ↦ by simpa using hrs j) i,
        fun i ↦ Fin.lastCases (by simpa using hs₁m.2) (fun j ↦ by simpa using hst j) i,
        fun i hi ↦ ?_,
        fun i ↦ Fin.lastCases (by simpa using har₁.le) (fun j ↦ by simpa using hfa j) i,
        fun i ↦ Fin.lastCases (by simpa using hbs₁.le) (fun j ↦ by simpa using hfb j) i⟩
      by_cases hik : i + 1 < k
      · have h1 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨i, by omega⟩ : Fin k).castSucc := rfl
        have h2 : (⟨i + 1, hi⟩ : Fin (k + 1)) = (⟨i + 1, hik⟩ : Fin k).castSucc := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hsep i hik
      · have hk : k ≠ 0 := by omega
        have hδr₁ : δ < (r₁ : ℝ≥0) := hr₁m.1
        simp only [δ, hk, ↓reduceDIte] at hδr₁
        have h1 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc := by
          ext; simp only [Fin.val_castSucc]; omega
        have h2 : (⟨i + 1, hi⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp only [Fin.val_last]; omega
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]; exact NNRat.cast_lt.mp hδr₁

end DyadicUpcrossings

/-! ### Iterated semigroup operators -/

section IterFeller

variable {K : Type*} [MetricSpace K] [CompactSpace K]

/-- Iterated Feller semigroup action associated with a time tuple `t : Fin m → ℝ≥0` and continuous
observables `f : Fin m → C(K, ℝ)`. For monotone `t`, evaluating at `x` gives the expectation
`E_x[∏ i, f i (ω (t i))]`. -/
noncomputable def iterFeller
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) :
    ∀ {m : ℕ}, (Fin m → ℝ≥0) → (Fin m → C(K, ℝ)) → C(K, ℝ)
  | 0, _, _ => 1
  | _ + 1, t, f => S (t 0) (f 0 * iterFeller S (fun i ↦ t i.succ - t 0) (fun i ↦ f i.succ))

/-- Evaluating `iterFeller` on an empty tuple gives the constant function `1`. -/
@[simp]
theorem iterFeller_zero (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (t : Fin 0 → ℝ≥0) (f : Fin 0 → C(K, ℝ)) : iterFeller S t f = 1 := by rfl

/-- Recursive unfolding of `iterFeller` on a nonempty tuple. -/
@[simp]
theorem iterFeller_succ (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (f : Fin (m + 1) → C(K, ℝ)) :
    iterFeller S t f =
      S (t 0) (f 0 * iterFeller S (fun i ↦ t i.succ - t 0) (fun i ↦ f i.succ)) := by rfl

/-- For a positive semigroup and nonnegative observables, `iterFeller S t f` is nonnegative. -/
theorem iterFeller_nonneg
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x) :
    ∀ {m : ℕ} (t : Fin m → ℝ≥0) (f : Fin m → C(K, ℝ)),
      (∀ i x, 0 ≤ f i x) → ∀ x, 0 ≤ iterFeller S t f x
  | 0, _, _, _, _ => zero_le_one
  | _ + 1, t, _, hf, x =>
      hpos (t 0) _
        (fun y ↦ mul_nonneg (hf 0 y) (iterFeller_nonneg S hpos _ _ (fun i ↦ hf i.succ) y)) x

/-- Strong continuity of `t ↦ iterFeller S t f` in the uniform norm on `C(K, ℝ)`. -/
theorem tendsto_iterFeller
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) :
    ∀ {m : ℕ} {tSeq : ℕ → Fin m → ℝ≥0} {t : Fin m → ℝ≥0} (f : Fin m → C(K, ℝ)),
      Tendsto tSeq atTop (𝓝 t) →
      Tendsto (fun n ↦ iterFeller S (tSeq n) f) atTop (𝓝 (iterFeller S t f))
  | 0, _, _, _, _ => tendsto_const_nhds
  | m + 1, tSeq, t, f, ht => by
    dsimp only [iterFeller]
    have ht0 : Tendsto (fun n ↦ tSeq n 0) atTop (𝓝 (t 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp ht
    have hmul : Tendsto (fun n ↦ f 0 * iterFeller S (fun i : Fin m ↦ tSeq n i.succ - tSeq n 0)
        (fun i : Fin m ↦ f i.succ)) atTop
        (𝓝 (f 0 * iterFeller S (fun i : Fin m ↦ t i.succ - t 0) (fun i : Fin m ↦ f i.succ))) :=
      tendsto_const_nhds.mul (tendsto_iterFeller S (fun i : Fin m ↦ f i.succ)
        (tendsto_pi_nhds.mpr fun i : Fin m ↦
          ((continuous_apply i.succ).continuousAt.tendsto.comp ht).sub ht0))
    set h := f 0 * iterFeller S (fun i : Fin m ↦ t i.succ - t 0) (fun i : Fin m ↦ f i.succ)
    have hSt : Tendsto (fun n ↦ S (tSeq n 0) h) atTop (𝓝 (S (t 0) h)) := by
      have hc := (S.toStronglyContinuousSemigroup.continuous_realOperator_apply h).comp
        NNReal.continuous_coe
      simpa only [Function.comp_def, S.toStronglyContinuousSemigroup.realOperator_coe,
        S.toStronglyContinuousSemigroup_apply] using hc.continuousAt.tendsto.comp ht0
    rw [Metric.tendsto_nhds] at hmul hSt ⊢
    intro ε hε
    filter_upwards [hmul (ε / 2) (half_pos hε), hSt (ε / 2) (half_pos hε)] with n hn1 hn2
    rw [dist_eq_norm] at hn1 hn2 ⊢
    set hₙ := f 0 * iterFeller S (fun i : Fin m ↦ tSeq n i.succ - tSeq n 0) (fun i ↦ f i.succ)
    calc ‖S (tSeq n 0) hₙ - S (t 0) h‖
        = ‖S (tSeq n 0) (hₙ - h) + (S (tSeq n 0) h - S (t 0) h)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖S (tSeq n 0)‖ * ‖hₙ - h‖ + ‖S (tSeq n 0) h - S (t 0) h‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl)
      _ ≤ 1 * ‖hₙ - h‖ + ‖S (tSeq n 0) h - S (t 0) h‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (S.contracting (tSeq n 0)) (norm_nonneg _)) le_rfl
      _ < ε := by rw [one_mul]; linarith

/-- Continuity of `t ↦ iterFeller S t f` from `Fin m → ℝ≥0` into `C(K, ℝ)`. -/
theorem continuous_iterFeller (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    {m : ℕ} (f : Fin m → C(K, ℝ)) :
    Continuous (fun t : Fin m → ℝ≥0 ↦ iterFeller S t f) :=
  continuous_iff_seqContinuous.mpr fun _ _ ht ↦ tendsto_iterFeller S f ht

end IterFeller

/-! ### Resolvent submartingales and càdlàg modification -/

section PathModification

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma lintegral_ofReal_continuous_eq_ofReal_integral
    (μ : Measure K) [IsFiniteMeasure μ] (g : C(K, ℝ)) (hg : ∀ y, 0 ≤ g y) :
    ∫⁻ y, ENNReal.ofReal (g y) ∂μ = ENNReal.ofReal (∫ y, g y ∂μ) :=
  (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
    (Filter.Eventually.of_forall hg)).symm

private lemma submartingale_resolvent_grid
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (x : K) (g : C(K, ℝ)) (hg : ∀ y, 0 ≤ g y)
    {N : ℕ} (q : Fin (N + 1) → ℚ≥0) (hstrict : StrictMono q) :
    let Q := ratPathLaw (compactFellerKernel S hpos hcons) (compactFellerKernel_comp S hpos hcons) x
    let qExt : ℕ → ℚ≥0 := fun k ↦ q ⟨min k N, by omega⟩
    let 𝒢 : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℚ≥0 → K)) :=
      { seq := fun k ↦ ⨆ i ≤ k, MeasurableSpace.comap (fun ω : ℚ≥0 → K ↦ ω (qExt i)) inferInstance
        mono' := fun _ _ hij ↦ iSup₂_mono' fun r hr ↦ ⟨r, hr.trans hij, le_rfl⟩
        le' := fun _ ↦ iSup₂_le fun r _ ↦ (measurable_pi_apply (qExt r)).comap_le }
    Submartingale (fun k ω ↦ -(Real.exp (-((qExt k : ℚ≥0) : ℝ)) *
      S.resolvent 1 one_pos g (ω (qExt k)))) 𝒢 Q := by
  intro Q qExt 𝒢
  set κ := compactFellerKernel S hpos hcons
  set hcomp := compactFellerKernel_comp S hpos hcons
  set u := S.resolvent 1 one_pos g
  let c : ℕ → ℝ := fun j ↦ Real.exp (-((qExt j : ℚ≥0) : ℝ))
  let Y : ℕ → (ℚ≥0 → K) → ℝ := fun j ω ↦ c j * u (ω (qExt j))
  let X : ℕ → (ℚ≥0 → K) → ℝ := fun j ω ↦ -Y j ω
  have hadp : StronglyAdapted 𝒢 X := fun k ↦ by
    have hm : Measurable[𝒢 k] (fun ω : ℚ≥0 → K ↦ ω (qExt k)) :=
      Measurable.mono (comap_measurable _) (le_iSup₂ (f := fun i (_ : i ≤ k) ↦
        MeasurableSpace.comap (fun ω : ℚ≥0 → K ↦ ω (qExt i)) inferInstance) k le_rfl) le_rfl
    exact (((continuous_const.mul u.continuous).neg).measurable.comp hm).stronglyMeasurable
  have hint : ∀ k, Integrable (X k) Q := fun k ↦
    Integrable.of_bound ((hadp k).mono (𝒢.le k)).aestronglyMeasurable ‖u‖
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [X, Y, c, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-((qExt k : ℚ≥0) : ℝ)) * |u (ω (qExt k))|
            ≤ 1 * ‖u‖ := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNRat.cast_nonneg _)))
              (ContinuousMap.norm_coe_le_norm u _) (abs_nonneg _) zero_le_one
          _ = ‖u‖ := one_mul _)
  refine MeasureTheory.submartingale_of_setIntegral_le_succ hadp hint fun k A hA ↦ ?_
  by_cases hk : N ≤ k
  · have hEq : qExt (k + 1) = qExt k := by
      simp only [qExt, min_eq_right hk, min_eq_right (hk.trans (Nat.le_succ k))]
    rw [hEq]
  · push Not at hk
    let qPre : Fin (k + 2) → ℚ≥0 := fun i ↦ q ⟨i.1, by omega⟩
    have hqPre_s : StrictMono qPre := fun _ _ h ↦ hstrict h
    have hGk : 𝒢 k = MeasurableSpace.comap
        (fun ω : ℚ≥0 → K ↦ fun i : Fin (k + 1) ↦ ω (qPre i.castSucc)) inferInstance := by
      apply le_antisymm
      · refine iSup₂_le fun r hr ↦ ?_
        rw [show (fun ω : ℚ≥0 → K ↦ ω (qExt r)) = (fun z : Fin (k + 1) → K ↦ z ⟨r, by omega⟩) ∘
            (fun ω : ℚ≥0 → K ↦ fun i : Fin (k + 1) ↦ ω (qPre i.castSucc)) from
            funext fun ω ↦ by simp only [Function.comp_apply, qExt, qPre, Fin.val_castSucc,
              min_eq_left (by omega : r ≤ N)], ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
      · rw [show (inferInstance : MeasurableSpace (Fin (k + 1) → K)) =
            ⨆ i : Fin (k + 1), MeasurableSpace.comap (fun z : Fin (k + 1) → K ↦ z i) inferInstance
            from rfl, MeasurableSpace.comap_iSup]
        refine iSup_le fun i ↦ ?_
        rw [MeasurableSpace.comap_comp, show (fun z : Fin (k + 1) → K ↦ z i) ∘
            (fun ω : ℚ≥0 → K ↦ fun j : Fin (k + 1) ↦ ω (qPre j.castSucc)) =
            fun ω : ℚ≥0 → K ↦ ω (qExt i.1) from funext fun ω ↦ by
              simp only [Function.comp_apply, qExt, qPre, Fin.val_castSucc,
                min_eq_left (by omega : i.1 ≤ N)]]
        exact le_iSup₂ (f := fun r (_ : r ≤ k) ↦
          MeasurableSpace.comap (fun ω : ℚ≥0 → K ↦ ω (qExt r)) inferInstance)
          i.1 (Nat.lt_succ_iff.mp i.2)
    rw [hGk] at hA; rcases hA with ⟨E, hE, rfl⟩
    let π₀ : (ℚ≥0 → K) → Fin (k + 1) → K := fun ω i ↦ ω (qPre i.castSucc)
    let π : (ℚ≥0 → K) → Fin (k + 2) → K := fun ω i ↦ ω (qPre i)
    have hπ₀m : Measurable π₀ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hπm : Measurable π := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    set A' := π₀ ⁻¹' E
    have hA'm : MeasurableSet A' := hE.preimage hπ₀m
    have hqk : qExt k = qPre (Fin.last k).castSucc := by
      simp only [qExt, qPre, Fin.val_castSucc, Fin.val_last, min_eq_left (le_of_lt hk)]
    have hqk1 : qExt (k + 1) = qPre (Fin.last (k + 1)) := by
      simp only [qExt, qPre, Fin.val_last, min_eq_left (Nat.succ_le_of_lt hk)]
    have hpos_i : ∫⁻ ω in A', ENNReal.ofReal (Y (k + 1) ω) ∂Q ≤
        ∫⁻ ω in A', ENNReal.ofReal (Y k ω) ∂Q := by
      let G : (Fin (k + 1) → K) → K → ℝ≥0∞ := fun z w ↦
        E.indicator (fun _ ↦ ENNReal.ofReal (c (k + 1) * u w)) z
      have hGm : Measurable (Function.uncurry G) := by
        rw [show Function.uncurry G = (Prod.fst ⁻¹' E).indicator
            (fun p : (Fin (k + 1) → K) × K ↦ ENNReal.ofReal (c (k + 1) * u p.2)) from
          funext fun ⟨z, w⟩ ↦ by classical by_cases hz : z ∈ E <;> simp [G, hz]]
        exact (((continuous_const.mul u.continuous).measurable.comp
          measurable_snd).ennreal_ofReal).indicator (hE.preimage measurable_fst)
      have hinit_m : Measurable (Fin.init : (Fin (k + 2) → K) → Fin (k + 1) → K) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
      have hLHS : ∫⁻ ω in A', ENNReal.ofReal (Y (k + 1) ω) ∂Q =
          ∫⁻ y, G (Fin.init y) (y (Fin.last (k + 1)))
            ∂(finMarkovKernel κ (fun i ↦ (qPre i : ℝ≥0)) x) := by
        rw [← lintegral_indicator hA'm, ← ratPathLaw_map_strictMono κ hcomp x qPre hqPre_s,
          lintegral_map
            (f := fun y : Fin (k + 2) → K ↦ G (Fin.init y) (y (Fin.last (k + 1))))
            (hGm.comp (hinit_m.prodMk (measurable_pi_apply _))) hπm]
        refine lintegral_congr fun ω ↦ ?_
        classical
        by_cases hω : ω ∈ A'
        · have hm : Fin.init (π ω) ∈ E := hω
          simp [G, Y, Set.indicator_of_mem hω, Set.indicator_of_mem hm, π, hqk1]
        · have hm : Fin.init (π ω) ∉ E := hω
          simp [G, Set.indicator_of_notMem hω, Set.indicator_of_notMem hm]
      rw [hLHS, finMarkovKernel_snoc κ (fun i ↦ (qPre i : ℝ≥0))
        (fun _ _ h ↦ NNRat.cast_le.mpr (hqPre_s.monotone h)) x hGm]
      set Δ : ℝ≥0 := (qPre (Fin.last (k + 1)) : ℝ≥0) - (qPre (Fin.last k).castSucc : ℝ≥0)
      have hΔ : (qPre (Fin.last k).castSucc : ℝ≥0) ≤ (qPre (Fin.last (k + 1)) : ℝ≥0) :=
        NNRat.cast_le.mpr (hqPre_s.monotone (Fin.le_last _))
      refine (lintegral_mono
        (g := E.indicator fun z : Fin (k + 1) → K ↦ ENNReal.ofReal (c k * u (z (Fin.last k))))
        fun z ↦ ?_).trans_eq ?_
      · classical
        by_cases hz : z ∈ E
        · simp only [G, Set.indicator_of_mem hz]
          let cfun : C(K, ℝ) := c (k + 1) • u
          rw [show (fun w ↦ ENNReal.ofReal (c (k + 1) * u w)) = fun w ↦ ENNReal.ofReal (cfun w)
              from rfl, lintegral_ofReal_continuous_eq_ofReal_integral _ cfun
              (fun w ↦ mul_nonneg (Real.exp_nonneg _)
                (compactFeller_resolvent_one_nonneg S hpos g hg w)),
            compactFellerKernel_apply, integral_compactFellerTransition]
          refine ENNReal.ofReal_le_ofReal ?_
          change S Δ (c (k + 1) • u) (z (Fin.last k)) ≤ _
          rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
            show c (k + 1) = c k * Real.exp (-(Δ : ℝ)) by
              simp only [c, ← Real.exp_add]; congr 1
              have hcoe : (Δ : ℝ) = ((qExt (k + 1) : ℚ≥0) : ℝ) - ((qExt k : ℚ≥0) : ℝ) := by
                rw [hqk, hqk1]; exact NNReal.coe_sub hΔ
              linarith, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (compactFeller_resolvent_one_supermedian S hpos g hg Δ (z (Fin.last k)))
            (Real.exp_nonneg _)
        · simp [G, Set.indicator_of_notMem hz]
      · rw [show (Fin.init fun i ↦ (qPre i : ℝ≥0)) = fun i ↦ (qPre i.castSucc : ℝ≥0) from rfl,
          ← ratPathLaw_map_strictMono κ hcomp x (fun i : Fin (k + 1) ↦ qPre i.castSucc)
            (fun _ _ h ↦ hqPre_s (Fin.castSucc_lt_castSucc_iff.mpr h)),
          ← lintegral_indicator hA'm,
          lintegral_map
            (f := E.indicator fun z : Fin (k + 1) → K ↦ ENNReal.ofReal (c k * u (z (Fin.last k))))
            ((((continuous_const.mul u.continuous).measurable.comp
              (measurable_pi_apply _)).ennreal_ofReal).indicator hE) hπ₀m]
        refine lintegral_congr fun ω ↦ ?_
        classical
        by_cases hω : ω ∈ A'
        · have hm : π₀ ω ∈ E := hω
          simp [Y, Set.indicator_of_mem hω, Set.indicator_of_mem hm, π₀, hqk]
        · have hm : π₀ ω ∉ E := hω
          simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hm]
    have hYi : ∀ j, IntegrableOn (Y j) A' Q := fun j ↦ by
      rw [show Y j = -X j by funext ω; simp [X]]; exact (hint j).neg.integrableOn
    have hYnn : ∀ j, 0 ≤ᵐ[Q.restrict A'] Y j := fun j ↦ Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (Real.exp_nonneg _) (compactFeller_resolvent_one_nonneg S hpos g hg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hYi (k + 1)) (hYnn (k + 1)),
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hYi k) (hYnn k)] at hpos_i
    have := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hYnn k))).mp hpos_i
    change ∫ ω in A', -Y k ω ∂Q ≤ ∫ ω in A', -Y (k + 1) ω ∂Q
    rw [integral_neg, integral_neg]; linarith

omit [MeasurableSpace K] [BorelSpace K] in
private noncomputable def denseNonnegSeq : ℕ → C(K, ℝ) :=
  fun k ↦ ⟨fun x ↦ max (TopologicalSpace.denseSeq C(K, ℝ) k x) 0,
    (TopologicalSpace.denseSeq C(K, ℝ) k).continuous.max continuous_const⟩

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma continuousMap_pos_neg_decomp (f : C(K, ℝ)) :
    ∃ fp fm : C(K, ℝ), (∀ z, 0 ≤ fp z) ∧ (∀ z, 0 ≤ fm z) ∧ f = fp - fm :=
  ⟨⟨fun z ↦ max (f z) 0, f.continuous.max continuous_const⟩,
    ⟨fun z ↦ max (-f z) 0, f.continuous.neg.max continuous_const⟩,
    fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, by
      ext z; change f z = max (f z) 0 - max (-f z) 0
      rcases le_total 0 (f z) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]⟩

omit [MeasurableSpace K] [BorelSpace K] in
private lemma isClosedEmbedding_resolventSeq
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) :
    Topology.IsClosedEmbedding
      (fun (x : K) (k : ℕ) ↦ S.resolvent 1 one_pos (denseNonnegSeq (K := K) k) x) := by
  refine Continuous.isClosedEmbedding
    (continuous_pi fun _ ↦ (S.resolvent 1 one_pos _).continuous) fun x y hxy ↦ ?_
  have hnn : ∀ f : C(K, ℝ), (∀ z, 0 ≤ f z) →
      S.resolvent 1 one_pos f x = S.resolvent 1 one_pos f y := by
    intro f hf
    obtain ⟨seq, hsm, hst⟩ := mem_closure_iff_seq_limit.mp
      ((TopologicalSpace.denseRange_denseSeq C(K, ℝ)).closure_eq.symm ▸ Set.mem_univ f)
    choose idx hidx using hsm
    have hgt : Tendsto (fun n ↦ denseNonnegSeq (K := K) (idx n)) atTop (𝓝 f) := by
      rw [Metric.tendsto_nhds] at hst ⊢; intro ε hε
      filter_upwards [hst ε hε] with n hn
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro z
      have h1 : |(denseNonnegSeq (K := K) (idx n) - f) z| ≤ |(seq n - f) z| := by
        simp only [ContinuousMap.sub_apply, denseNonnegSeq, ContinuousMap.coe_mk, hidx n]
        have hfz := hf z
        rcases le_total 0 (seq n z) with hs | hs
        · rw [max_eq_left hs]
        · rw [max_eq_right hs, zero_sub, abs_neg, abs_of_nonneg hfz,
            abs_of_nonpos (by linarith : seq n z - f z ≤ 0)]; linarith
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (seq n - f) z)
        (by rwa [← dist_eq_norm]))
    exact tendsto_nhds_unique
      (((ContinuousMap.evalCLM ℝ x).continuous.comp
        (S.resolvent 1 one_pos).continuous).continuousAt.tendsto.comp hgt)
      ((((ContinuousMap.evalCLM ℝ y).continuous.comp
        (S.resolvent 1 one_pos).continuous).continuousAt.tendsto.comp hgt).congr
        fun n ↦ (congrFun hxy (idx n)).symm)
  have hall : ∀ f : C(K, ℝ), S.resolvent 1 one_pos f x = S.resolvent 1 one_pos f y := fun f ↦ by
    rcases continuousMap_pos_neg_decomp f with ⟨fp, fm, hfp, hfm, rfl⟩
    rw [map_sub, ContinuousMap.sub_apply, ContinuousMap.sub_apply, hnn fp hfp, hnn fm hfm]
  have hC : ∀ f : C(K, ℝ), f x = f y := fun f ↦ by
    obtain ⟨seq, hsm, hst⟩ := mem_closure_iff_seq_limit.mp
      (S.toStronglyContinuousSemigroup.dense_domain.closure_eq.symm ▸ Set.mem_univ f)
    exact tendsto_nhds_unique
      ((ContinuousMap.evalCLM ℝ x).continuous.continuousAt.tendsto.comp hst)
      (((ContinuousMap.evalCLM ℝ y).continuous.continuousAt.tendsto.comp hst).congr fun n ↦ by
        change seq n y = seq n x
        rw [show seq n = S.resolvent 1 one_pos _ from
          (S.resolventLeftInv 1 one_pos ⟨seq n, hsm n⟩).symm]
        exact (hall _).symm)
  have hd := hC ⟨fun z ↦ dist z x, continuous_id.dist continuous_const⟩
  change dist x x = dist y x at hd; rw [dist_self] at hd
  exact (dist_eq_zero.mp hd.symm).symm

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma isCadlag_of_dyadic_limits {ω : ℚ≥0 → K}
    (hR : ∀ t : ℝ≥0, ∃ z : K, Tendsto ω (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) (𝓝 z))
    (hL : ∀ t : ℝ≥0, 0 < t → ∃ z : K,
      Tendsto ω (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[<] t) ⊓ 𝓟 dyadicSet) (𝓝 z)) :
    let R : ℝ≥0 → K := fun t ↦ (hR t).choose
    IsCadlag R ∧ ∀ t : ℝ≥0, Tendsto ω (comap ((↑) : ℚ≥0 →
      ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) (𝓝 (R t)) := by
  intro R
  have hRt : ∀ t, Tendsto ω (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) (𝓝 (R t)) :=
    fun t ↦ (hR t).choose_spec
  refine ⟨⟨fun t ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_, fun t ↦ ?_⟩, hRt⟩
  · have hmem := (Metric.tendsto_nhds.mp (hRt t)) (ε / 2) (half_pos hε)
    rw [Filter.eventually_inf_principal] at hmem
    rcases Filter.mem_comap.mp hmem with ⟨U, hU, hUsub⟩
    rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨δ, hδ, hδsub⟩
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    have hts : t < s := Set.mem_Ioi.mp hs
    have hts_lt : (s : ℝ) < (t : ℝ) + δ := by
      have : |(s : ℝ) - (t : ℝ)| < δ := hdist
      rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hts))] at this; linarith
    have := neBot_dyadic_gt s
    have hle : dist (R s) (R t) ≤ ε / 2 :=
      le_of_tendsto ((hRt s).dist (tendsto_const_nhds (x := R t)))
        (Filter.eventually_inf_principal.mpr (Filter.mem_comap.mpr
          ⟨_, Ioo_mem_nhdsGT (show s < ⟨(t : ℝ) + δ, by positivity⟩ from hts_lt),
            fun (q : ℚ≥0) hq hqD ↦ by
              have hqt : t < (q : ℝ≥0) := hts.trans hq.1
              have hqd : dist (q : ℝ≥0) t < δ := by
                change |((q : ℝ≥0) : ℝ) - (t : ℝ)| < δ
                rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hqt))]
                exact sub_lt_iff_lt_add'.mpr hq.2
              exact le_of_lt (hUsub (hδsub ⟨hqd, hqt⟩) hqD)⟩))
    linarith
  · by_cases ht : t = 0
    · subst ht
      exact ⟨R 0, by
        rw [nhdsWithin, show Set.Iio (0 : ℝ≥0) = ∅ from
          Set.eq_empty_of_forall_notMem fun s hs ↦ not_lt_of_ge (NNReal.coe_nonneg s) hs,
          Filter.principal_empty, inf_bot_eq]
        exact tendsto_bot⟩
    · obtain ⟨z, hz⟩ := hL t (pos_iff_ne_zero.mpr ht)
      refine ⟨z, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      have hmem := (Metric.tendsto_nhds.mp hz) (ε / 2) (half_pos hε)
      rw [Filter.eventually_inf_principal] at hmem
      rcases Filter.mem_comap.mp hmem with ⟨U, hU, hUsub⟩
      rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨δ, hδ, hδsub⟩
      refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
      have := neBot_dyadic_gt s
      have hle : dist (R s) z ≤ ε / 2 :=
        le_of_tendsto ((hRt s).dist (tendsto_const_nhds (x := z)))
          (Filter.eventually_inf_principal.mpr (Filter.mem_comap.mpr
            ⟨_, Ioo_mem_nhdsGT hs.2, fun (q : ℚ≥0) hq hqD ↦ by
              have hqd : dist (q : ℝ≥0) t < δ := by
                change |((q : ℝ≥0) : ℝ) - (t : ℝ)| < δ
                rw [abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hq.2))]
                have hsdist : |(s : ℝ) - (t : ℝ)| < δ := hs.1
                rw [abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hs.2))] at hsdist
                have hsq : (s : ℝ) < ((q : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hq.1; linarith
              exact le_of_lt (hUsub (hδsub ⟨hqd, hq.2⟩) hqD)⟩))
      change dist (R s) z < ε; linarith

private noncomputable def goodDyadicEvent
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) : Set (ℚ≥0 → K) :=
  ⋂ (k : ℕ) (T : ℕ) (a : ℚ) (b : ℚ) (_ : a < b),
    {ω : ℚ≥0 → K | (⨆ n : ℕ, (dyadicUpcross T (a : ℝ) (b : ℝ)
      (fun q ω ↦ -(Real.exp (-(q : ℝ)) * S.resolvent 1 one_pos (denseNonnegSeq (K := K) k) (ω q)))
      n ω : ℝ≥0∞)) < ∞}

private lemma measurableSet_goodDyadicEvent
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) [Nonempty K] :
    MeasurableSet (goodDyadicEvent S) := by
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun T ↦
    MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun hab ↦
    measurableSet_lt (Measurable.iSup fun n ↦ ?_) measurable_const
  let q : Fin ((T + 1) * 2 ^ n + 1) → ℚ≥0 := fun i ↦ dyadicPt n i.1
  have hsub := submartingale_resolvent_grid S hpos hcons (Classical.arbitrary K)
    (denseNonnegSeq (K := K) k) (fun _ ↦ le_max_right _ _) q (fun _ _ h ↦ dyadicPt_strictMono n h)
  exact measurable_from_top.comp
    (hsub.stronglyAdapted.measurable_upcrossingsBefore (Rat.cast_lt.mpr hab) (N := (T + 1) * 2 ^ n))

private lemma ratPathLaw_goodDyadicEvent_compl
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (x : K) :
    ratPathLaw (compactFellerKernel S hpos hcons) (compactFellerKernel_comp S hpos hcons) x
      (goodDyadicEvent S)ᶜ = 0 := by
  set Q := ratPathLaw (compactFellerKernel S hpos hcons) (compactFellerKernel_comp S hpos hcons) x
  unfold goodDyadicEvent; simp only [Set.compl_iInter, measure_iUnion_null_iff]
  intro k T a b hab
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hab)
  set u := S.resolvent 1 one_pos (denseNonnegSeq (K := K) k)
  let φ : ℚ≥0 → (ℚ≥0 → K) → ℝ := fun q ω ↦ -(Real.exp (-(q : ℝ)) * u (ω q))
  have hmeas : ∀ n, Measurable (fun ω : ℚ≥0 → K ↦ (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ≥0∞)) :=
    fun n ↦ measurable_from_top.comp ((submartingale_resolvent_grid S hpos hcons x
      (denseNonnegSeq (K := K) k) (fun _ ↦ le_max_right _ _) (fun i : Fin ((T + 1) * 2 ^ n +
        1) ↦ dyadicPt n i.1)
      (fun _ _ h ↦ dyadicPt_strictMono n h)).stronglyAdapted.measurable_upcrossingsBefore
      (Rat.cast_lt.mpr hab) (N := (T + 1) * 2 ^ n))
  have hbound : ∀ n, ENNReal.ofReal ((b : ℝ) - (a : ℝ)) *
      ∫⁻ ω, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ≥0∞) ∂Q ≤
        ENNReal.ofReal (‖u‖ + |(a : ℝ)|) := by
    intro n
    have hsub := submartingale_resolvent_grid S hpos hcons x (denseNonnegSeq (K := K) k)
      (fun _ ↦ le_max_right _ _) (fun i : Fin ((T + 1) * 2 ^ n + 1) ↦ dyadicPt n i.1)
      (fun _ _ h ↦ dyadicPt_strictMono n h)
    have hdoob : ((b : ℝ) - (a : ℝ)) *
        ∫ ω, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ) ∂Q ≤
        ∫ ω, (φ (dyadicPt n ((T + 1) * 2 ^ n)) ω - (a : ℝ))⁺ ∂Q := by
      simpa only [dyadicUpcross, φ, u, Q, min_self] using
        hsub.mul_integral_upcrossingsBefore_le_integral_pos_part (a : ℝ) (b : ℝ) ((T + 1) * 2 ^ n)
    have hint_u : Integrable (fun ω : ℚ≥0 → K ↦ (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ)) Q := by
      simpa only [dyadicUpcross, φ, u, Q] using
        hsub.stronglyAdapted.integrable_upcrossingsBefore (μ := Q)
          (Rat.cast_lt.mpr hab) (N := (T + 1) * 2 ^ n)
    have hpos_le : ∫ ω, (φ (dyadicPt n ((T + 1) * 2 ^ n)) ω - (a : ℝ))⁺ ∂Q ≤ ‖u‖ + |(a : ℝ)| := by
      calc ∫ ω, (φ (dyadicPt n ((T + 1) * 2 ^ n)) ω - (a : ℝ))⁺ ∂Q
          ≤ ∫ _ : ℚ≥0 → K, (‖u‖ + |(a : ℝ)|) ∂Q :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ posPart_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun ω ↦ by
                have h1 : |φ (dyadicPt n ((T + 1) * 2 ^ n)) ω| ≤ ‖u‖ := by
                  simp only [φ, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
                  calc Real.exp (-((dyadicPt n ((T + 1) * 2 ^ n) : ℚ≥0) : ℝ)) * |u _|
                      ≤ 1 * ‖u‖ := mul_le_mul
                        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNRat.cast_nonneg _)))
                        (ContinuousMap.norm_coe_le_norm u _) (abs_nonneg _) zero_le_one
                    _ = ‖u‖ := one_mul _
                have := abs_le.mp h1; have := neg_abs_le (a : ℝ)
                exact max_le (by linarith) (by positivity))
        _ = ‖u‖ + |(a : ℝ)| := by simp
    have hl : ∫⁻ ω, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ≥0∞) ∂Q =
        ENNReal.ofReal (∫ ω, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ) ∂Q) := by
      simpa [ENNReal.ofReal_natCast] using (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).symm
    rw [hl, ← ENNReal.ofReal_mul hba.le]
    exact ENNReal.ofReal_le_ofReal (hdoob.trans hpos_le)
  have hlt_top : ∫⁻ ω, (⨆ n, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ≥0∞)) ∂Q < ∞ := by
    rw [lintegral_iSup hmeas
      (fun _ _ h ω ↦ Nat.cast_le.mpr (dyadicUpcross_mono T (Rat.cast_lt.mpr hab) φ ω h))]
    have hmul : ENNReal.ofReal ((b : ℝ) - (a : ℝ)) *
        (⨆ n, ∫⁻ ω, (dyadicUpcross T (a : ℝ) (b : ℝ) φ n ω : ℝ≥0∞) ∂Q) < ∞ := by
      rw [ENNReal.mul_iSup]; exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
    exact lt_top_iff_ne_top.mpr fun htop ↦
      ne_of_lt hmul (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hba).ne'])
  simpa [ae_iff, Set.compl_ofPred] using ae_lt_top (Measurable.iSup hmeas) hlt_top.ne

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_dyadic_limits_of_mem_good
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    {ω : ℚ≥0 → K} (hω : ω ∈ goodDyadicEvent S) :
    (∀ t : ℝ≥0, ∃ z : K, Tendsto ω (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) (𝓝 z)) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ z : K,
      Tendsto ω (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[<] t) ⊓ 𝓟 dyadicSet) (𝓝 z)) := by
  set Φ : K → (ℕ → ℝ) := fun x k ↦ S.resolvent 1 one_pos (denseNonnegSeq (K := K) k) x
  have hEmb := isClosedEmbedding_resolventSeq S
  have hcoord : ∀ k : ℕ,
      (∀ t : ℝ≥0, ∃ L : ℝ, Tendsto (fun q ↦ Φ (ω q) k)
        (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) (𝓝 L)) ∧
      (∀ t : ℝ≥0, 0 < t → ∃ L : ℝ, Tendsto (fun q ↦ Φ (ω q) k)
        (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[<] t) ⊓ 𝓟 dyadicSet) (𝓝 L)) := by
    intro k
    let u := S.resolvent 1 one_pos (denseNonnegSeq (K := K) k)
    let φ : ℚ≥0 → (ℚ≥0 → K) → ℝ := fun q ω ↦ -(Real.exp (-(q : ℝ)) * u (ω q))
    have hbdd : ∀ q, |φ q ω| ≤ ‖u‖ := fun q ↦ by
      simp only [φ, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(q : ℝ)) * |u (ω q)|
          ≤ 1 * ‖u‖ := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNRat.cast_nonneg _)))
            (ContinuousMap.norm_coe_le_norm u _) (abs_nonneg _) zero_le_one
        _ = ‖u‖ := one_mul _
    simp only [goodDyadicEvent, Set.mem_iInter, Set.mem_ofPred_eq] at hω
    obtain ⟨hR, hL⟩ := exists_dyadic_right_left_limits (φ :=
      φ) hbdd (fun T a b hab ↦ hω k T a b hab)
    have hrec : ∀ q, Φ (ω q) k = -(Real.exp (q : ℝ) * φ q ω) := fun q ↦ by
      simp only [Φ, φ, u, mul_neg, neg_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    have hscale : ∀ (t : ℝ≥0) (s : Set ℝ≥0),
        (∃ L : ℝ, Tendsto (fun q ↦ φ q ω) (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[s] t) ⊓ 𝓟 dyadicSet) (𝓝 L)) →
        ∃ L : ℝ, Tendsto (fun q ↦ Φ (ω q) k) (comap ((↑) : ℚ≥0 →
          ℝ≥0) (𝓝[s] t) ⊓ 𝓟 dyadicSet) (𝓝 L) := by
      rintro t s ⟨L, hLt⟩; refine ⟨-(Real.exp (t : ℝ) * L), ?_⟩; simp_rw [hrec]
      have hexp : Continuous (fun r : ℝ≥0 ↦ Real.exp (r : ℝ)) :=
        Real.continuous_exp.comp NNReal.continuous_coe
      exact (((hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_comap
        |>.mono_left inf_le_left).mul hLt).neg
    exact ⟨fun t ↦ hscale t _ (hR t), fun t ht ↦ hscale t _ (hL t ht)⟩
  have hlift : ∀ {l : Filter ℚ≥0} [l.NeBot],
      (∀ k, ∃ L : ℝ, Tendsto (fun q ↦ Φ (ω q) k) l (𝓝 L)) → ∃ z : K, Tendsto ω l (𝓝 z) := by
    intro l _ hlim; choose a ha using hlim
    have hpi : Tendsto (fun q ↦ Φ (ω q)) l (𝓝 a) := tendsto_pi_nhds.mpr ha
    rcases hEmb.isClosed_range.mem_of_tendsto hpi (Filter.Eventually.of_forall fun q ↦ ⟨ω q, rfl⟩)
      with ⟨z, hz⟩
    exact ⟨z, hEmb.isInducing.tendsto_nhds_iff.mpr (by simpa only [Function.comp_def,
      hz] using hpi)⟩
  exact ⟨fun t ↦ have := neBot_dyadic_gt t; hlift fun k ↦ (hcoord k).1 t,
    fun t ht ↦ have := neBot_dyadic_lt ht; hlift fun k ↦ (hcoord k).2 t ht⟩

private noncomputable def modifyPath
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) (x : K) (ω : ℚ≥0 → K) :
    SkorokhodSpace K :=
  @dite _ (ω ∈ goodDyadicEvent S) (Classical.propDecidable _)
    (fun h ↦
      let hlim := exists_dyadic_limits_of_mem_good S h
      ⟨fun t ↦ (hlim.1 t).choose, (isCadlag_of_dyadic_limits hlim.1 hlim.2).1⟩)
    (fun _ ↦ SkorokhodSpace.const x)

private noncomputable def dyadicApproxRight (t : ℝ≥0) (m i n : ℕ) : ℚ≥0 :=
  dyadicPt (n + m + 1) (Nat.floor ((t : ℝ) * (2 : ℝ) ^ (n + m + 1)) + 1 + i)

private lemma dyadicApproxRight_gt (t : ℝ≥0) (m i n : ℕ) :
    t < (dyadicApproxRight t m i n : ℝ≥0) := by
  change (t : ℝ) < (dyadicApproxRight t m i n : ℝ)
  simp only [dyadicApproxRight, dyadicPt, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow,
    NNRat.cast_ofNat]
  rw [lt_div_iff₀ (by positivity)]
  have := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ (n + m + 1))
  have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; push_cast; linarith

private lemma tendsto_dyadicApproxRight (t : ℝ≥0) (m i : ℕ) (hi : i < m + 1) :
    Tendsto (fun n ↦ dyadicApproxRight t m i n) atTop
      (comap ((↑) : ℚ≥0 → ℝ≥0) (𝓝[>] t) ⊓ 𝓟 dyadicSet) := by
  rw [tendsto_inf, tendsto_principal, tendsto_comap_iff, tendsto_nhdsWithin_iff]
  refine ⟨⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    Filter.Eventually.of_forall fun n ↦ dyadicApproxRight_gt t m i n⟩,
    Filter.Eventually.of_forall fun n ↦ ⟨_, _, rfl⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  change |(dyadicApproxRight t m i n : ℝ) - (t : ℝ)| < ε
  rw [abs_of_pos (sub_pos.mpr (show (t : ℝ) < (dyadicApproxRight t m i n : ℝ) from
    dyadicApproxRight_gt t m i n))]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + m + 1) := by positivity
  simp only [dyadicApproxRight, dyadicPt, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow,
    NNRat.cast_ofNat]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
  have hfl := Nat.floor_le (mul_nonneg (NNReal.coe_nonneg t) hpos.le)
  have h1 : (1 + (i : ℝ)) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast le_trans (by omega : 1 + i ≤ m + 1) (Nat.lt_two_pow_self (n := m + 1)).le
  have h2 : 1 < ε * (2 : ℝ) ^ n := by
    have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
      (show (n : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le))
    linarith
  have hpow : (2 : ℝ) ^ (n + m + 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (m + 1) := by rw [add_assoc, pow_add]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  push_cast; nlinarith

section PathLawAPI

variable (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
variable (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
variable (hcons : ∀ t : ℝ≥0, S t 1 = 1)

include hpos hcons in
private lemma measurable_modifyPath (x : K) : Measurable (modifyPath S x) := by
  classical
  have : Nonempty K := ⟨x⟩
  rw [SkorokhodSpace.measurable_iff_forall_eval]; intro t
  have hgood := measurableSet_goodDyadicEvent S hpos hcons
  refine measurable_of_tendsto_metrizable (f := fun n ω ↦
      if ω ∈ goodDyadicEvent S then ω (dyadicApproxRight t 0 0 n) else x)
    (fun _ ↦ Measurable.ite hgood (measurable_pi_apply _) measurable_const)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ goodDyadicEvent S
  · simp only [hω, ↓reduceIte, modifyPath, ↓reduceDIte, SkorokhodSpace.coe_mk]
    exact ((isCadlag_of_dyadic_limits (exists_dyadic_limits_of_mem_good S hω).1
      (exists_dyadic_limits_of_mem_good S hω).2).2 t).comp
      (tendsto_dyadicApproxRight t 0 0 Nat.zero_lt_one)
  · simp [hω, modifyPath, SkorokhodSpace.const_apply]

/-- The canonical càdlàg path law on `SkorokhodSpace K` starting at `x` for a positive
conservative contraction semigroup `S` on `C(K, ℝ)`. -/
noncomputable def compactFellerPathLaw (x : K) : Measure (SkorokhodSpace K) :=
  (ratPathLaw (compactFellerKernel S hpos hcons) (compactFellerKernel_comp S hpos hcons) x).map
    (modifyPath S x)

/-- For every starting point `x`, `compactFellerPathLaw S hpos hcons x` is a probability measure. -/
instance isProbabilityMeasure_compactFellerPathLaw (x : K) :
    IsProbabilityMeasure (compactFellerPathLaw S hpos hcons x) :=
  ⟨by rw [compactFellerPathLaw, Measure.map_apply (measurable_modifyPath S hpos hcons x)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma lintegral_prod_finMarkovKernel :
    ∀ {m : ℕ} (t : Fin m → ℝ≥0) (f : Fin m → C(K, ℝ)) (_ : ∀ i y, 0 ≤ f i y) (x : K),
      ∫⁻ y, ENNReal.ofReal (∏ i, f i (y i))
        ∂(finMarkovKernel (compactFellerKernel S hpos hcons) t x) =
        ENNReal.ofReal (iterFeller S t f x)
  | 0, _, _, _, x => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [finMarkovKernel_lintegral_zero (compactFellerKernel S hpos hcons) x
      (F := fun _ ↦ ENNReal.ofReal 1) measurable_const]; simp [iterFeller]
  | m + 1, t, f, hf, x => by
    rw [finMarkovKernel_lintegral_succ _ t x
      (F := fun y : Fin (m + 1) → K ↦ ENNReal.ofReal (∏ i, f i (y i)))
      ((Finset.measurable_prod _ fun i _ ↦
        (f i).continuous.measurable.comp (measurable_pi_apply i)).ennreal_ofReal)]
    have hinner : ∀ y₀ : K,
        ∫⁻ y', ENNReal.ofReal (∏ i : Fin (m + 1), f i ((Fin.cons y₀ y' : Fin (m + 1) → K) i))
          ∂(finMarkovKernel (compactFellerKernel S hpos hcons) (fun i ↦ t i.succ - t 0) y₀) =
        ENNReal.ofReal ((f 0 * iterFeller S (fun i ↦ t i.succ - t 0) (fun i ↦ f i.succ)) y₀) :=
      fun y₀ ↦ by
        rw [show (fun y' : Fin m → K ↦ ENNReal.ofReal (∏ i : Fin (m + 1),
              f i ((Fin.cons y₀ y' : Fin (m + 1) → K) i))) =
            fun y' ↦ ENNReal.ofReal (f 0 y₀) * ENNReal.ofReal (∏ i : Fin m, f i.succ (y' i)) from
            funext fun y' ↦ by
              rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
              exact ENNReal.ofReal_mul (hf 0 y₀),
          lintegral_const_mul _ (Finset.measurable_prod _ fun i _ ↦
            (f i.succ).continuous.measurable.comp (measurable_pi_apply i)).ennreal_ofReal,
          lintegral_prod_finMarkovKernel _ _ (fun i ↦ hf i.succ) y₀, ← ENNReal.ofReal_mul (hf 0 y₀)]
        rfl
    simp_rw [hinner]
    rw [lintegral_ofReal_continuous_eq_ofReal_integral _ _
      (fun y ↦ mul_nonneg (hf 0 y) (iterFeller_nonneg S hpos _ _ (fun i ↦ hf i.succ) y)),
      compactFellerKernel_apply, integral_compactFellerTransition]; rfl

omit [MeasurableSpace K] [BorelSpace K] in
private lemma abs_prod_le_prod_norm {m : ℕ} (f : Fin m → C(K, ℝ)) (y : Fin m → K) :
    ‖∏ i, f i (y i)‖ ≤ ∏ i, ‖f i‖ := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun i _ ↦ ContinuousMap.norm_coe_le_norm (f i) _)

/-- Finite-dimensional product expectations under `compactFellerPathLaw` along any monotone time
tuple equal the iterated semigroup operator `iterFeller`. -/
theorem integral_prod_compactFellerPathLaw (x : K)
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : Monotone t)
    (f : Fin m → C(K, ℝ)) (hf : ∀ i y, 0 ≤ f i y) :
    ∫ ω, ∏ i, f i (ω (t i)) ∂(compactFellerPathLaw S hpos hcons x) = iterFeller S t f x := by
  set Q := ratPathLaw (compactFellerKernel S hpos hcons) (compactFellerKernel_comp S hpos hcons) x
  have hm_p : Measurable (fun y : Fin m → K ↦ ∏ i, f i (y i)) :=
    Finset.measurable_prod _ fun i _ ↦ (f i).continuous.measurable.comp (measurable_pi_apply i)
  have hm_sk : Measurable (fun ω : SkorokhodSpace K ↦ ∏ i, f i (ω (t i))) :=
    hm_p.comp (measurable_pi_iff.mpr fun i ↦
      (SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) (t i))
  rw [compactFellerPathLaw, integral_map (measurable_modifyPath S hpos hcons x).aemeasurable
    hm_sk.aestronglyMeasurable]
  let q : ℕ → Fin m → ℚ≥0 := fun n i ↦ dyadicApproxRight (t i) m i.1 n
  have hq_s : ∀ n, StrictMono (q n) := fun n a b hab ↦ dyadicPt_strictMono _ (by
    have hfl := Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (ht hab.le))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + m + 1)))
    have : a.1 < b.1 := hab; omega)
  have hlim_int : Tendsto (fun n ↦ ∫ ω, ∏ i, f i (ω (q n i)) ∂Q) atTop
      (𝓝 (∫ ω, ∏ i, f i (modifyPath S x ω (t i)) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∏ i : Fin m, ‖f i‖)
      (fun n ↦ (hm_p.comp (measurable_pi_iff.mpr fun _ ↦
        measurable_pi_apply _)).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ Filter.Eventually.of_forall fun ω ↦
        abs_prod_le_prod_norm f _) ?_
    filter_upwards [ae_iff.mpr (ratPathLaw_goodDyadicEvent_compl S hpos hcons x)] with ω hω
    have hcont : Continuous (fun y : Fin m → K ↦ ∏ i, f i (y i)) := by fun_prop
    refine hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    simp only [modifyPath, hω, ↓reduceDIte, SkorokhodSpace.coe_mk]
    exact ((isCadlag_of_dyadic_limits (exists_dyadic_limits_of_mem_good S hω).1
      (exists_dyadic_limits_of_mem_good S hω).2).2 (t i)).comp
      (tendsto_dyadicApproxRight (t i) m i.1 (Nat.lt_succ_of_lt i.2))
  have heq_n : ∀ n, ∫ ω, ∏ i, f i (ω (q n i)) ∂Q = iterFeller S (fun i ↦ (q n i : ℝ≥0)) f x :=
    fun n ↦ by
    have hproj_n : Measurable (fun ω : ℚ≥0 → K ↦ fun i : Fin m ↦ ω (q n i)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hint_n : Integrable (fun ω : ℚ≥0 → K ↦ ∏ i, f i (ω (q n i))) Q :=
      Integrable.of_bound (hm_p.comp hproj_n).aestronglyMeasurable (∏ i, ‖f i‖)
        (Filter.Eventually.of_forall fun _ ↦ abs_prod_le_prod_norm f _)
    have hnn : ∀ ω : ℚ≥0 → K, 0 ≤ ∏ i, f i (ω (q n i)) :=
      fun _ ↦ Finset.prod_nonneg fun i _ ↦ hf i _
    have h1 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n
      (Filter.Eventually.of_forall hnn)
    rw [← lintegral_map (f := fun y : Fin m → K ↦ ENNReal.ofReal (∏ i, f i (y i)))
        hm_p.ennreal_ofReal hproj_n,
      ratPathLaw_map_strictMono (compactFellerKernel S hpos hcons)
        (compactFellerKernel_comp S hpos hcons) x (q n) (hq_s n),
      lintegral_prod_finMarkovKernel S hpos hcons (fun i ↦ (q n i : ℝ≥0)) f hf x] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
      (iterFeller_nonneg S hpos _ f hf x)).mp h1
  have ht_c : Tendsto (fun n i ↦ (q n i : ℝ≥0)) atTop (𝓝 t) := tendsto_pi_nhds.mpr fun i ↦
    (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp ((tendsto_inf.mp
      (tendsto_dyadicApproxRight (t i) m i.1 (Nat.lt_succ_of_lt i.2))).1))).1
  have hrhs : Tendsto (fun n ↦ iterFeller S (fun i ↦ (q n i : ℝ≥0)) f x) atTop
      (𝓝 (iterFeller S t f x)) :=
    (ContinuousMap.evalCLM ℝ x).continuous.continuousAt.tendsto.comp (tendsto_iterFeller S f ht_c)
  exact tendsto_nhds_unique hlim_int (by simpa only [heq_n] using hrhs)

/-- Lebesgue integral form of `integral_prod_compactFellerPathLaw` for nonnegative observables. -/
theorem lintegral_prod_compactFellerPathLaw (x : K)
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : Monotone t)
    (f : Fin m → C(K, ℝ)) (hf : ∀ i y, 0 ≤ f i y) :
    ∫⁻ ω, ENNReal.ofReal (∏ i, f i (ω (t i))) ∂(compactFellerPathLaw S hpos hcons x) =
      ENNReal.ofReal (iterFeller S t f x) := by
  have hm_sk : Measurable (fun ω : SkorokhodSpace K ↦ ∏ i, f i (ω (t i))) :=
    Finset.measurable_prod _ fun i _ ↦ (f i).continuous.measurable.comp
      ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) (t i))
  have hint : Integrable (fun ω : SkorokhodSpace K ↦ ∏ i, f i (ω (t i)))
      (compactFellerPathLaw S hpos hcons x) :=
    Integrable.of_bound hm_sk.aestronglyMeasurable (∏ i, ‖f i‖)
      (Filter.Eventually.of_forall fun ω ↦ abs_prod_le_prod_norm f _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun i _ ↦ hf i _),
    integral_prod_compactFellerPathLaw S hpos hcons x t ht f hf]

/-- One-dimensional marginal expectations under `compactFellerPathLaw` match the semigroup `S`. -/
theorem integral_eval_compactFellerPathLaw (t : ℝ≥0) (g : C(K, ℝ)) (x : K) :
    ∫ ω : SkorokhodSpace K, g (ω t) ∂(compactFellerPathLaw S hpos hcons x) = S t g x := by
  rcases continuousMap_pos_neg_decomp g with ⟨gp, gm, hgp, hgm, rfl⟩
  have hone : ∀ (h : C(K, ℝ)), (∀ y, 0 ≤ h y) →
      ∫ ω : SkorokhodSpace K, h (ω t) ∂(compactFellerPathLaw S hpos hcons x) = S t h x :=
    fun h hh ↦ by
      simpa [iterFeller] using integral_prod_compactFellerPathLaw S hpos hcons x (m := 1) ![t]
        (fun a b _ ↦ by fin_cases a; fin_cases b; exact le_rfl) ![h]
        (fun i y ↦ by fin_cases i; exact hh y)
  have hint : ∀ h : C(K, ℝ), Integrable (fun ω : SkorokhodSpace K ↦ h (ω t))
      (compactFellerPathLaw S hpos hcons x) := fun h ↦
    Integrable.of_bound (h.continuous.measurable.comp
      ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) t)).aestronglyMeasurable ‖h‖
      (Filter.Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm h _)
  change ∫ ω : SkorokhodSpace K, (gp (ω t) - gm (ω t)) ∂_ = S t (gp - gm) x
  rw [integral_sub (hint gp) (hint gm), hone gp hgp, hone gm hgm, map_sub, ContinuousMap.sub_apply]

/-- Almost every sample path under `compactFellerPathLaw S hpos hcons x` starts at `x`. -/
theorem compactFellerPathLaw_eval_zero (x : K) :
    compactFellerPathLaw S hpos hcons x {ω : SkorokhodSpace K | ω 0 = x} = 1 := by
  let d : C(K, ℝ) := ⟨fun y ↦ dist y x, continuous_id.dist continuous_const⟩
  have h0 : ∫ ω : SkorokhodSpace K, d (ω 0) ∂(compactFellerPathLaw S hpos hcons x) = 0 := by
    rw [integral_eval_compactFellerPathLaw S hpos hcons 0 d x,
      ← S.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup.map_zero_apply]
    exact dist_self x
  have hint : Integrable (fun ω : SkorokhodSpace K ↦ d (ω 0))
      (compactFellerPathLaw S hpos hcons x) :=
    Integrable.of_bound (d.continuous.measurable.comp
      ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) 0)).aestronglyMeasurable ‖d‖
      (Filter.Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm d _)
  exact (prob_compl_eq_zero_iff (isClosed_singleton.measurableSet.preimage
    ((SkorokhodSpace.measurable_iff_forall_eval.mp measurable_id) 0))).mp
    (ae_iff.mp (((integral_eq_zero_iff_of_nonneg (fun _ ↦ dist_nonneg) hint).mp h0).mono
      fun _ h ↦ dist_eq_zero.mp h))

end PathLawAPI

end PathModification

end PaperLib.ProbabilityTheory
