/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.PSI
public import PaperLib.Combinatorics.RandomBipartite.Basic
public import PaperLib.Combinatorics.RandomBipartite.Threshold
public import PaperLib.Combinatorics.RandomBipartite.SubcriticalOrientability

import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel

/-!
# Cuckoo-Hashing Bucketed OPRF-Based Private Set Intersection

Formalizes cuckoo-hashed bucketed Private Set Intersection (PSI) from an independent-key batched
OPRF, bridging `PaperLib.Combinatorics.RandomBipartite` with the FIPR (2005) Naor–Reingold OPRF
and Naor–Pinkas (2001) DDH-OT stack of `PaperLib.InformationTheory.Cryptography.ObliviousPRF`:

1. **Cuckoo placement and orientability** (`IsCuckooPlacement`,
   `exists_cuckooPlacement_iff_hasLeftPerfectMatching`, `exists_cuckoo_placement_fail_prob_le`,
   `tendsto_cuckoo_placement_fail_prob_zero`,
   `exists_cuckoo_placement_fail_prob_le_three_nine_tenths`): equivalence with left-perfect
   matchings, `O(1 / n)` subcritical failure bounds (`k ≥ 3`, `0 ≤ α < c*_k`), vanishing limit, and
   the `k = 3, α = 9 / 10` corollary.
2. **Option encoding, buckets, and deterministic complexity** (`optionToBitString`, `cuckooBucket`,
   `cuckooBinTags`, `cuckooFlatTags`, `cuckooBinIndex`, `cuckooTableQuery`, `sum_card_cuckooBucket`,
   `sum_card_cuckooBinTags_le`, `card_cuckooFlatTags_le`): computable dummy-query encoding, `n`
   OPRF evaluations, and `|T_flat| ≤ ∑ b, |T_bin b| ≤ k * |X|`.
3. **Bucketed cuckoo OPRF-PSI** (`cuckooOPRFPSIProtocol`, `rfCuckooPSIProtocol`,
   `cuckooBin_subset_output`, `cuckooFlat_subset_output`, `rfCuckooBin_collision_prob_le`,
   `rfCuckooFlat_collision_prob_le`, `nrUnitCuckooPSI_error_prob_le`): zero false negatives for
   per-bin and flat lookup, sharpened per-bin RF bound `≤ (k * |X|) / q`, and flat bound
   `≤ (m * k * |X|) / q`.
4. **Zero-histogram-leakage RF-hybrid privacy and `n`-key hybrid** (`cuckooReceiverSim`,
   `cuckooOPRFPSI_senderView_eq_sim`, `rfCuckooPSI_receiverView_eq_sim`,
   `advantage_multiKeyNR_le_sum`, `advantage_multiKeyNR_family_le_sum`,
   `semiHonestAdvantage_rfCuckooPSI_le`, `semiHonestAdvantage_cuckooOPRFPSI_le`): computable
   simulator (0 `Classical.choose`), exact 0-error RF view privacy (`{0}`, `{1}`), all-4-coalition
   `idealJoint` security realizing `psiFunctionality`.
5. **Plain-model DDH-OT composition** (`cuckooOPRFPSISeqOPRFProtocol`,
   `cuckooOPRFPSIGroupOTProtocol`, `cuckooOPRFPSIDDHOTProtocol`,
   `semiHonestAdvantage_cuckooOPRFPSIDDHOT_le`, `semiHonestAdvantage_cuckooOPRFPSIDDHOT_family_le`):
   `n * ((L + 1) * B)` DDH-OT rounds with fixed-group and `PrimeOrderGroupFamily` DDH reductions.

## Scope and modeling boundaries

* **Flat union `T_flat` vs. unpadded per-bin `T_bin` tradeoff.** `cuckooOPRFPSIProtocol` sends
  `(T_flat, X.card)`, achieving exact zero-error RF receiver simulation with **zero bin-histogram
  leakage** (for injective `y` and valid `π`, exactly `k * X.card - (X ∩ Y).card` non-intersection
  tags are independent of receiver queries) with flat collision bound `≤ (m * k * X.card) / q`.
  Per-bin lookup `cuckooBinReceiverOut` achieves sharpened bound `≤ (k * X.card) / q` (independent
  of `m` via injectivity of `π`) and `O(|cuckooBucket X h b|)` lookup, but unpadded `T_bin` would
  leak per-bin bucket loads unless padded.
* **Placement parameter and injectivity.** Parameterizing by public hash family `h` and receiver
  placement parameter `π` (unused by the sender and the `{0}`-coalition simulator) keeps the
  protocol computable without exponential search; correctness requires `IsCuckooPlacement h y π`,
  and exact zero-leakage receiver simulation additionally requires `Function.Injective y`.
* **Semi-honest model.** Static semi-honest two-party security across all 4 coalitions with
  concrete bounds for arbitrary distinguishers.

## References

* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
* V. Kolesnikov, R. Kumaresan, M. Rosulek, and N. Trieu, *Efficient Batched Oblivious PRF with
  Applications to Private Set Intersection*, ACM CCS '16, ACM, 2016, pp. 818–829.
* B. Pinkas, T. Schneider, and M. Zohner, *Scalable Private Set Intersection Based on OT
  Extension*, ACM Transactions on Privacy and Security 21(2), 2018, pp. 1–35.
* R. Pagh and F. F. Rodler, *Cuckoo hashing*, Journal of Algorithms 51(2), 2004, pp. 122–144.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability Cslib.ProbComp
open PaperLib.InformationTheory.Cryptography.ObliviousTransfer
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem fin2_eq_empty_of_ne_cuckoo {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (h0 : I ≠ {0}) (hu : I ≠ Finset.univ) : I = ∅ := by
  by_cases h0m : (0 : Fin 2) ∈ I <;> by_cases h1m : (1 : Fin 2) ∈ I
  · exact absurd (Finset.eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption) hu
  · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h0
  · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h1
  · ext i; fin_cases i <;> simp [h0m, h1m]
private theorem advantage_map_le_of_eq_of_not_bad_cuckoo {α β : Type} (p : PMF α) (f g : α → β)
    (bad : α → Bool) (D : β → ProbComp Bool) (h : ∀ a, bad a = false → f a = g a) :
    Game.advantage ((p.map f).bind fun r => ProbComp.eval (D r))
        ((p.map g).bind fun r => ProbComp.eval (D r)) ≤
      Game.succProbability (p.bind fun a => PMF.pure (bad a)) := by
  let q : PMF Bool := p.bind fun a => PMF.pure (bad a)
  have hdir (f₁ f₂ : α → β) (h₁₂ : ∀ a, bad a = false → f₁ a = f₂ a) :
      (((p.map f₁).bind fun r => ProbComp.eval (D r)) true).toReal ≤
        (((p.map f₂).bind fun r => ProbComp.eval (D r)) true).toReal + (q true).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, q, ← tsum_add]
    refine tsum_le_tsum fun a => ?_; cases hb : bad a
    · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, h₁₂ a hb,
        le_refl]
    · simp only [PMF.pure_apply, ↓reduceIte, mul_one]
      exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans le_add_self
  have h1 := hdir f g h; have h2 := hdir g f fun a ha => (h a ha).symm
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  change |(((p.map f).bind fun r => ProbComp.eval (D r)) true).toReal -
      (((p.map g).bind fun r => ProbComp.eval (D r)) true).toReal| ≤ (q true).toReal
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private theorem uniform_pair_fun_eq_at_distinct {ι X : Type} [Fintype ι] [Fintype X]
    [DecidableEq ι] [DecidableEq X] {q : ℕ} [NeZero q] {p₁ p₂ : ι × X} (hp : p₁ ≠ p₂) :
    ((PMF.uniformOfFintype (ι → X → ZMod q)).bind fun R =>
        PMF.pure (decide (R p₁.1 p₁.2 = R p₂.1 p₂.2))) true = (q : ℝ≥0∞)⁻¹ := by
  let e : (ι → X → ZMod q) ≃ (ι × X → ZMod q) :=
    ⟨fun R p => R p.1 p.2, fun f i x => f (i, x), fun _ => rfl, fun _ => rfl⟩
  let emb : Bool ↪ ι × X := ⟨fun t => if t then p₂ else p₁, fun t₁ t₂ h => by
    cases t₁ <;> cases t₂ <;> simp_all [hp.symm]⟩
  have hmap : ((PMF.uniformOfFintype (ι → X → ZMod q)).bind fun R =>
        PMF.pure (decide (R p₁.1 p₁.2 = R p₂.1 p₂.2))) =
      (((PMF.uniformOfFintype (ι → X → ZMod q)).map e).map (fun f t => f (emb t))).bind fun r =>
        PMF.pure (decide (r false = r true)) := by rw [PMF.bind_map, PMF.bind_map]; rfl
  rw [hmap, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_pi_map_comp_embedding emb]
  let e2 : (Bool → ZMod q) ≃ ZMod q × ZMod q :=
    ⟨fun r => (r false, r true), fun p t => if t then p.2 else p.1,
      fun r => by funext t; cases t <;> rfl, fun _ => rfl⟩
  have he : ((PMF.uniformOfFintype (Bool → ZMod q)).bind fun r =>
        PMF.pure (decide (r false = r true))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun u =>
        (PMF.uniformOfFintype (ZMod q)).bind fun v => PMF.pure (decide (u = v)) := by
    rw [← PMF.uniformOfFintype_bind_bind_equiv e2.symm
      (fun r => PMF.pure (decide (r false = r true)))]; rfl
  rw [he]; simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hinner (u : ZMod q) :
      (∑' v : ZMod q, (q : ℝ≥0∞)⁻¹ * (PMF.pure (decide (u = v)) true)) = (q : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single u (fun v hv => by simp [PMF.pure_apply, Ne.symm hv])]; simp [PMF.pure_apply]
  simp_rw [hinner]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne q)) (ENNReal.natCast_ne_top q), one_mul]
private theorem rf_pair_union_bound {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι]
    [DecidableEq X] {q : ℕ} [NeZero q] (S : Finset ((ι × X) × (ι × X)))
    (hne : ∀ p ∈ S, p.1 ≠ p.2) (P : (ι → X → ZMod q) → Bool)
    (hcov : ∀ R, P R = true → ∃ p ∈ S, R p.1.1 p.1.2 = R p.2.1 p.2.2) :
    Game.succProbability ((PMF.uniformOfFintype (ι → X → ZMod q)).bind fun R => PMF.pure (P R)) ≤
      (S.card : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmass : ((PMF.uniformOfFintype (ι → X → ZMod q)).bind fun R => PMF.pure (P R)) true ≤
      (((S.card : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [PMF.bind_apply]
    let term (R : ι → X → ZMod q) (p : (ι × X) × (ι × X)) : ℝ≥0∞ :=
      (PMF.uniformOfFintype (ι → X → ZMod q) R) *
        (PMF.pure (decide (R p.1.1 p.1.2 = R p.2.1 p.2.2)) true)
    have hpt (R : ι → X → ZMod q) :
        (PMF.uniformOfFintype (ι → X → ZMod q) R) * (PMF.pure (P R) true) ≤ ∑ p ∈ S, term R p := by
      cases hP : P R
      · simp [PMF.pure_apply]
      · rcases hcov R hP with ⟨p, hpS, heq⟩
        exact (show _ = term R p by simp [term, PMF.pure_apply, heq]).le.trans
          (Finset.single_le_sum (f := term R) (fun _ _ => zero_le) hpS)
    refine (tsum_le_tsum hpt).trans ?_; rw [tsum_fintype, Finset.sum_comm]
    have hterm (p : (ι × X) × (ι × X)) (hp : p ∈ S) : (∑ R, term R p) = (q : ℝ≥0∞)⁻¹ := by
      have heq := uniform_pair_fun_eq_at_distinct (q := q) (hne p hp)
      rwa [PMF.bind_apply, tsum_fintype] at heq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_div hq0,
      div_eq_mul_inv, ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmass).trans_eq (ENNReal.toNNReal_coe _)

/-! ### Section 1: Cuckoo Placement and Random-Bipartite Orientability -/

/-- Valid `k`-ary cuckoo placement: injective `π : Fin m → Fin n` with `π i ∈ (h (y i)).val`. -/
@[expose] def IsCuckooPlacement {α : Type*} {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (y : Fin m → α) (π : Fin m → Fin n) : Prop :=
  Function.Injective π ∧ ∀ i : Fin m, π i ∈ (h (y i)).val
/-- Existence of a cuckoo placement equals existence of a left-perfect matching in `toGraph`. -/
theorem exists_cuckooPlacement_iff_hasLeftPerfectMatching {α : Type*} {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (y : Fin m → α) :
    (∃ π : Fin m → Fin n, IsCuckooPlacement h y π) ↔
      (SimpleGraph.KLeftRegularConfig.toGraph (fun i : Fin m => h (y i))).HasLeftPerfectMatching :=
  (SimpleGraph.KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_exists_injective
    (fun i => h (y i))).symm
/-- **Subcritical `O(1 / n)` cuckoo placement failure bound**: for `k ≥ 3`,
`0 ≤ α < SimpleGraph.cuckooThreshold k`, and `m n ≤ α * n` eventually, placement failure occurs
with probability eventually at most `A' / n`. -/
theorem exists_cuckoo_placement_fail_prob_le {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hα_lt : α < SimpleGraph.cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
      (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} ≤ A' / (n : ℝ) := by
  obtain ⟨η, hη, A', hA', hev⟩ :=
    SimpleGraph.KLeftRegularConfig.exists_subcritical_expansion_fail_prob_le hk hα_nonneg hα_lt hm
  refine ⟨A', hA', hev.mono fun n hn hkn => (MeasureTheory.measureReal_mono ?_).trans (hn hkn)⟩
  intro ω hno; change ¬ ω.toGraph.HasLeftPerfectMatching at hno
  rw [SimpleGraph.KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall] at hno
  push Not at hno; obtain ⟨S, hS⟩ := hno
  have hS_lt : ((S.biUnion fun u => (ω u).val).card : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hS_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  exact ⟨S, by nlinarith⟩
/-- **Asymptotic vanishing of subcritical cuckoo placement failure probability** as `n → ∞`. -/
theorem tendsto_cuckoo_placement_fail_prob_zero {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hα_lt : α < SimpleGraph.cuckooThreshold k)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ => if hkn : k ≤ n then
      (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} else 0) Filter.atTop (nhds 0) := by
  obtain ⟨A', _, hev⟩ := exists_cuckoo_placement_fail_prob_le hk hα_nonneg hα_lt hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun n => by
      split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl])
    ((hev.and (Filter.eventually_ge_atTop k)).mono fun n ⟨hn, hkn⟩ => by
      simp only [hkn, ↓reduceDIte]; exact hn hkn)
/-- Concrete `k = 3`, `α = 9 / 10` cuckoo placement failure bound. -/
theorem exists_cuckoo_placement_fail_prob_le_three_nine_tenths
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ (9 / 10 : ℝ) * (n : ℝ)) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ᶠ n in Filter.atTop, ∀ (hkn : 3 ≤ n),
      (ProbabilityTheory.kLeftRegularMeasure (m n) n 3 hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} ≤ A' / (n : ℝ) :=
  exists_cuckoo_placement_fail_prob_le (le_refl 3) (by norm_num)
    SimpleGraph.nine_tenths_lt_cuckooThreshold_three hm
/-- Concrete `k = 3`, `α = 9 / 10` asymptotic vanishing of cuckoo placement failure probability. -/
theorem tendsto_cuckoo_placement_fail_prob_zero_three_nine_tenths
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ (9 / 10 : ℝ) * (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ => if hkn : 3 ≤ n then
      (ProbabilityTheory.kLeftRegularMeasure (m n) n 3 hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} else 0) Filter.atTop (nhds 0) :=
  tendsto_cuckoo_placement_fail_prob_zero (le_refl 3) (by norm_num)
    SimpleGraph.nine_tenths_lt_cuckooThreshold_three hm

/-! ### Section 2: Option Encoding, Buckets, Cuckoo Table, and Deterministic Complexity -/

/-- Computable injective encoding of `Option (BitString L)` as `BitString (L + 1)`:
`none` (dummy bin query) maps to `false :: 0^L` and `some x` maps to `true :: x`. -/
@[expose] def optionToBitString {L : ℕ} : Option (BitString L) → BitString (L + 1)
  | none => Fin.cons false (fun _ => false)
  | some x => Fin.cons true x
/-- `optionToBitString` is injective. -/
theorem optionToBitString_injective {L : ℕ} : Function.Injective (@optionToBitString L) := by
  intro a b hab; cases a <;> cases b
  · rfl
  · have h0 := congrFun hab 0; simp [optionToBitString] at h0
  · have h0 := congrFun hab 0; simp [optionToBitString] at h0
  · congr 1; funext i; simpa [optionToBitString] using congrFun hab i.succ
/-- Sender's `b`-th hash bucket: elements `x ∈ X` whose `k`-subset `h x` contains `b`. -/
@[expose] def cuckooBucket {α : Type*} {n k : ℕ}
    (X : Finset α) (h : α → SimpleGraph.KSubset n k) (b : Fin n) : Finset α :=
  X.filter fun x => b ∈ (h x).val
/-- Exact double-counting identity: the sum of all `n` bucket sizes equals `k * X.card`. -/
theorem sum_card_cuckooBucket {α : Type*} {n k : ℕ}
    (X : Finset α) (h : α → SimpleGraph.KSubset n k) :
    ∑ b : Fin n, (cuckooBucket X h b).card = k * X.card := by
  simp_rw [cuckooBucket, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner (x : α) : ∑ b : Fin n, (if b ∈ (h x).val then 1 else 0) = k := by
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun b : Fin n => b ∈ (h x).val) = (h x).val := by ext b; simp
    rw [hfilt, (h x).card_eq]
  simp_rw [hinner]; rw [Finset.sum_const, smul_eq_mul, mul_comm]
/-- Per-bin sender tag set for bin `b`: images of `some x` for `x ∈ cuckooBucket X h b`. -/
@[expose] def cuckooBinTags {α G : Type*} [DecidableEq G] {n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (f : Fin n → Option α → G) (X : Finset α)
    (b : Fin n) : Finset G :=
  (cuckooBucket X h b).image fun x => f b (some x)
/-- Flat union sender tag set across all `n` bins. -/
@[expose] def cuckooFlatTags {α G : Type*} [DecidableEq G] {n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (f : Fin n → Option α → G) (X : Finset α) : Finset G :=
  Finset.univ.biUnion (cuckooBinTags h f X)
/-- Per-bin tag count is at most bucket cardinality. -/
theorem card_cuckooBinTags_le {α G : Type*} [DecidableEq G] {n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (f : Fin n → Option α → G) (X : Finset α) (b : Fin n) :
    (cuckooBinTags h f X b).card ≤ (cuckooBucket X h b).card := Finset.card_image_le
/-- Sum of per-bin tag counts is at most `k * X.card`. -/
theorem sum_card_cuckooBinTags_le {α G : Type*} [DecidableEq G] {n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (f : Fin n → Option α → G) (X : Finset α) :
    ∑ b : Fin n, (cuckooBinTags h f X b).card ≤ k * X.card :=
  (Finset.sum_le_sum fun b _ => card_cuckooBinTags_le h f X b).trans_eq (sum_card_cuckooBucket X h)
/-- Flat tag count is at most the sum of per-bin tag counts. -/
theorem card_cuckooFlatTags_le_sum {α G : Type*} [DecidableEq G] {n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (f : Fin n → Option α → G) (X : Finset α) :
    (cuckooFlatTags h f X).card ≤ ∑ b : Fin n, (cuckooBinTags h f X b).card :=
  Finset.card_biUnion_le
/-- Deterministic communication bound: `cuckooFlatTags` contains at most `k * X.card` tags. -/
theorem card_cuckooFlatTags_le {α G : Type*} [DecidableEq G] {n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (f : Fin n → Option α → G) (X : Finset α) :
    (cuckooFlatTags h f X).card ≤ k * X.card :=
  (card_cuckooFlatTags_le_sum h f X).trans (sum_card_cuckooBinTags_le h f X)
/-- Computable preimage lookup: returns the first index `i : Fin m` with `π i = b`, or `none`. -/
@[expose] def cuckooBinIndex {m n : ℕ} (π : Fin m → Fin n) (b : Fin n) : Option (Fin m) :=
  (List.finRange m).find? fun i => decide (π i = b)
/-- Receiver's `n`-bin OPRF query vector: `some (y i)` in bin `b = π i` and `none` in empty bins. -/
@[expose] def cuckooTableQuery {α : Type*} {m n : ℕ}
    (π : Fin m → Fin n) (y : Fin m → α) (b : Fin n) : Option α :=
  (cuckooBinIndex π b).map y
/-- For injective `π`, `cuckooBinIndex π (π i) = some i`. -/
theorem cuckooBinIndex_apply_eq_some {m n : ℕ} {π : Fin m → Fin n}
    (hπ : Function.Injective π) (i : Fin m) : cuckooBinIndex π (π i) = some i := by
  unfold cuckooBinIndex
  have hsome : ((List.finRange m).find? fun j => decide (π j = π i)).isSome :=
    List.find?_isSome.mpr ⟨i, List.mem_finRange i, by simp⟩
  cases hf : (List.finRange m).find? fun j => decide (π j = π i) with
  | none => simp [hf] at hsome
  | some j => exact congrArg some (hπ (of_decide_eq_true
      (List.find?_some (p := fun j : Fin m => decide (π j = π i)) hf)))
/-- For injective `π`, `cuckooBinIndex π b = some i ↔ π i = b`. -/
theorem cuckooBinIndex_eq_some_iff {m n : ℕ} {π : Fin m → Fin n}
    (hπ : Function.Injective π) (b : Fin n) (i : Fin m) :
    cuckooBinIndex π b = some i ↔ π i = b :=
  ⟨fun h => of_decide_eq_true (List.find?_some (p := fun j : Fin m => decide (π j = b)) h),
   fun h => h ▸ cuckooBinIndex_apply_eq_some hπ i⟩
/-- `cuckooBinIndex π b = none` iff `b` is not in the range of `π`. -/
theorem cuckooBinIndex_eq_none_iff {m n : ℕ} (π : Fin m → Fin n) (b : Fin n) :
    cuckooBinIndex π b = none ↔ ∀ i : Fin m, π i ≠ b := by
  simp only [cuckooBinIndex, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq]
/-- For injective `π`, `cuckooTableQuery π y (π i) = some (y i)`. -/
theorem cuckooTableQuery_apply {α : Type*} {m n : ℕ} {π : Fin m → Fin n}
    (hπ : Function.Injective π) (y : Fin m → α) (i : Fin m) :
    cuckooTableQuery π y (π i) = some (y i) := by
  simp [cuckooTableQuery, cuckooBinIndex_apply_eq_some hπ i]
/-- For injective `π`, `cuckooTableQuery π y b = some a ↔ ∃ i, π i = b ∧ y i = a`. -/
theorem cuckooTableQuery_eq_some_iff {α : Type*} {m n : ℕ} {π : Fin m → Fin n}
    (hπ : Function.Injective π) (y : Fin m → α) (b : Fin n) (a : α) :
    cuckooTableQuery π y b = some a ↔ ∃ i : Fin m, π i = b ∧ y i = a := by
  unfold cuckooTableQuery
  cases hb : cuckooBinIndex π b with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
    intro i hi; exact absurd hi ((cuckooBinIndex_eq_none_iff π b).mp hb i)
  | some i =>
    have hi : π i = b := (cuckooBinIndex_eq_some_iff hπ b i).mp hb
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => ⟨i, hi, h⟩, fun ⟨j, hj, hya⟩ => by rw [← hπ (hj.trans hi.symm)]; exact hya⟩
/-- Receiver output using flat union tag lookup `evals (π i) ∈ msg.1`. -/
@[expose] def cuckooFlatReceiverOut {α G : Type*} [DecidableEq α] [DecidableEq G] {m n : ℕ}
    (π : Fin m → Fin n) (y : Fin m → α) (evals : Fin n → G) (msg : Finset G × ℕ) :
    Finset α × ℕ :=
  ((Finset.univ.filter fun i : Fin m => evals (π i) ∈ msg.1).image y, msg.2)
/-- Receiver output using per-bin tag lookup `evals (π i) ∈ Tbin (π i)`. -/
@[expose] def cuckooBinReceiverOut {α G : Type*} [DecidableEq α] [DecidableEq G] {m n : ℕ}
    (π : Fin m → Fin n) (y : Fin m → α) (evals : Fin n → G) (Tbin : Fin n → Finset G)
    (mX : ℕ) : Finset α × ℕ :=
  ((Finset.univ.filter fun i : Fin m => evals (π i) ∈ Tbin (π i)).image y, mX)

/-! ### Section 3: Bucketed Cuckoo OPRF-PSI Protocol and Collision Bounds -/

/-- Coins of bucketed cuckoo OPRF-PSI: sender (`0`) samples `n` keys `Fin n → K`, receiver `()`. -/
@[expose, reducible] def cuckooOPRFPSICoins (n : ℕ) (K : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin n → K | ⟨1, _⟩ => Unit
/-- Pack `n` sender keys `ks : Fin n → K` into a 2-party coin tuple. -/
@[expose] def cuckooOPRFPSICoinsOf {n : ℕ} {K : Type} (ks : Fin n → K) :
    (i : Fin 2) → cuckooOPRFPSICoins n K i
  | ⟨0, _⟩ => ks | ⟨1, _⟩ => ()
/-- Schedule of bucketed cuckoo OPRF-PSI: one `n`-instance independent-key OPRF call plus one
`(Finset G × ℕ)` sender-to-receiver message. -/
abbrev cuckooOPRFPSISchedule (n : ℕ) (K Q G : Type) : Schedule 2 (multiKeyOPRFSpec n K Q G) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 0 1 (Finset G × ℕ)]
/-- Static oracle-round count of `cuckooOPRFPSISchedule n K Q G` is `1`. -/
@[simp] theorem oracleRounds_cuckooOPRFPSISchedule (n : ℕ) (K Q G : Type) :
    (cuckooOPRFPSISchedule n K Q G).oracleRounds = 1 := rfl
/-- `AllReflOracleRounds` holds for `cuckooOPRFPSISchedule n K Q G`. -/
theorem allReflOracleRounds_cuckooOPRFPSISchedule (n : ℕ) (K Q G : Type) :
    AllReflOracleRounds (cuckooOPRFPSISchedule n K Q G) := fun r hr _ _ hEq _ => by
  simp only [cuckooOPRFPSISchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> cases hEq; rfl
/-- Full 2-party outputs of bucketed cuckoo OPRF-PSI under per-bin `f : Fin n → Option X → G`. -/
@[expose] def cuckooOPRFPSIOutputs {X G : Type} [DecidableEq X] [DecidableEq G] {m n k : ℕ}
    (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (f : Fin n → Option X → G)
    (x : (i : Fin 2) → PSIIn X m i) : (i : Fin 2) → PSIOut X i
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => cuckooFlatReceiverOut π (x 1) (fun b => f b (cuckooTableQuery π (x 1) b))
      (cuckooFlatTags h f (x 0), (x 0).card)
/-- Received transcript of party `i` along `cuckooOPRFPSISchedule n K Q G`. -/
@[expose] def cuckooOPRFPSIReceived {n : ℕ} {K Q G : Type} (evals : Fin n → G)
    (msg : Finset G × ℕ) (i : Fin 2) : (cuckooOPRFPSISchedule n K Q G).Received i :=
  (Round.deliverOracle (spec := multiKeyOPRFSpec n K Q G) (op := ())
      (Function.Embedding.refl _)
      (Fin.cases (motive := (multiKeyOPRFSpec n K Q G).Answer ()) () (fun _ => evals)) i,
    (Round.deliverMessage (spec := multiKeyOPRFSpec n K Q G) (sender := 0) (receiver := 1) msg i,
      ()))
private theorem cuckooOPRFPSIReceived_zero_eq {n : ℕ} {K Q G : Type}
    (evals₁ evals₂ : Fin n → G) (msg₁ msg₂ : Finset G × ℕ) :
    cuckooOPRFPSIReceived (K := K) (Q := Q) evals₁ msg₁ 0 =
      cuckooOPRFPSIReceived (K := K) (Q := Q) evals₂ msg₂ 0 :=
  Prod.ext (Round.received_oracle_ext fun s hs => by fin_cases s <;> first | rfl | simp at hs)
    (Prod.ext (funext fun h => by simp at h) rfl)
/-- Generic bucketed cuckoo OPRF-PSI protocol in `multiKeyOPRFSpec n K Q G`. -/
@[expose] def cuckooOPRFPSIProtocolOf {K X Q G : Type} [DecidableEq X] [DecidableEq G]
    {m n k : ℕ} (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (encode : Option X → Q) (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G) :
    Protocol 2 (multiKeyOPRFSpec n K Q G) (cuckooOPRFPSISchedule n K Q G)
      (PSIIn X m) (cuckooOPRFPSICoins n K) (PSIOut X) where
  sampleCoins := fun i => match i with | ⟨0, _⟩ => sampleKeys | ⟨1, _⟩ => pure ()
  steps :=
    Steps.oracle (spec := multiKeyOPRFSpec n K Q G) (op := ())
      (parties := Function.Embedding.refl (Fin 2))
      (fun s => match s with
        | ⟨0, _⟩ => fun st => st.2
        | ⟨1, _⟩ => fun st b => encode (cuckooTableQuery π st.1 b))
      (Steps.message (sender := (0 : Fin 2)) (receiver := (1 : Fin 2)) (Msg := Finset G × ℕ)
        (fun st => (cuckooFlatTags h (fun b ox => F (st.1.2 b) (encode ox)) st.1.1, st.1.1.card))
        (Steps.done fun i => match i with
          | ⟨0, _⟩ => fun _ => ()
          | ⟨1, _⟩ => fun st => cuckooFlatReceiverOut π st.1.1.1 (st.1.2 1 rfl) (st.2 rfl)))
/-- Exact execution law of `cuckooOPRFPSIProtocolOf` in `multiKeyOPRFWorld F`. -/
theorem evalWith_cuckooOPRFPSIProtocolOf {K X Q G : Type} [Finite K] [DecidableEq X]
    [DecidableEq G] {m n k : ℕ} (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (encode : Option X → Q) (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G)
    (x : (i : Fin 2) → PSIIn X m i) :
    (cuckooOPRFPSIProtocolOf h π encode sampleKeys F).evalWith (multiKeyOPRFWorld F) x =
      (ProbComp.eval sampleKeys).map fun ks =>
        let f : Fin n → Option X → G := fun b ox => F (ks b) (encode ox)
        (fun i => ⟨x i, cuckooOPRFPSICoinsOf ks i,
            cuckooOPRFPSIReceived (fun b => f b (cuckooTableQuery π (x 1) b))
              (cuckooFlatTags h f (x 0), (x 0).card) i⟩,
          cuckooOPRFPSIOutputs h π f x) := by
  have hfin : ∀ i : Fin 2, Finite (cuckooOPRFPSICoins n K i) := fun i => by
    fin_cases i <;> infer_instance
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval
        (OracleComp.pi (cuckooOPRFPSIProtocolOf h π encode sampleKeys F).sampleCoins) =
      (ProbComp.eval sampleKeys).map cuckooOPRFPSICoinsOf := by
    ext c
    have hc : c = cuckooOPRFPSICoinsOf (c 0) := by
      funext i; fin_cases i <;> [rfl; (cases c 1; rfl)]
    rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
    change (ProbComp.eval sampleKeys) (c 0) * (ProbComp.eval (pure () : ProbComp Unit)) (c 1) = _
    have hc1 : c 1 = () := by cases c 1; rfl
    rw [ProbComp.eval_pure, hc1, PMF.pure_apply, ite_eq_left rfl, mul_one, tsum_eq_single (c 0)]
    · rw [ite_eq_left hc]
    · intro ks hks; exact ite_eq_right fun heq => hks (congrFun heq 0).symm
  rw [hpi, PMF.bind_map, PMF.map]; congr 1; funext ks
  have hsteps : (cuckooOPRFPSIProtocolOf h π encode sampleKeys F).steps.evalWith
        (multiKeyOPRFWorld F) (fun i => (x i, cuckooOPRFPSICoinsOf ks i)) =
      PMF.pure (cuckooOPRFPSIReceived (fun b => F (ks b) (encode (cuckooTableQuery π (x 1) b)))
        (cuckooFlatTags h (fun b ox => F (ks b) (encode ox)) (x 0), (x 0).card)) := by
    dsimp only [cuckooOPRFPSIProtocolOf]; rw [Steps.evalWith_oracle]
    simp only [multiKeyOPRFWorld, multiKeyOPRFFunctionality, Functionality.ofDeterministic,
      ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i =>
      Prod.ext (Round.received_oracle_ext fun s _ => by fin_cases s <;> rfl) rfl)
  dsimp only [Function.comp_def]; rw [hsteps, PMF.pure_map]
  exact congrArg PMF.pure (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
/-- Bucketed cuckoo OPRF-PSI protocol instantiated with `n` independent `NRUnitKey q (L + 1)`
OPRFs and `optionToBitString`. -/
@[expose] noncomputable def cuckooOPRFPSIProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G] {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) :=
  cuckooOPRFPSIProtocolOf h π (@optionToBitString L)
    (ProbComp.uniform (Fin n → NRUnitKey q (L + 1))) (nrUnitEval g)
/-- Random-function (RF) ideal-OPRF version of bucketed cuckoo OPRF-PSI with `n` independent
uniform random functions `Fin n → BitString (L + 1) → ZMod q`. -/
@[expose] noncomputable def rfCuckooPSIProtocol {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (q L : ℕ) [NeZero q] [Module (ZMod q) G] {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) :=
  cuckooOPRFPSIProtocolOf h π (@optionToBitString L)
    (ProbComp.uniform (Fin n → BitString (L + 1) → ZMod q)) (fun R a => R a • g)
/-- Per-bin cross-collision event: some `y i ∉ X` collides in bin `π i` with `x ∈ bucket (π i)`. -/
@[expose] def HasCuckooBinCollision {α G : Type*} {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (f : Fin n → Option α → G) (X : Finset α) (y : Fin m → α) : Prop :=
  ∃ i : Fin m, y i ∉ X ∧ ∃ x ∈ cuckooBucket X h (π i),
    f (π i) (some (y i)) = f (π i) (some x)
/-- Decidability of `HasCuckooBinCollision`. -/
instance instDecidableHasCuckooBinCollision {α G : Type*} [DecidableEq α] [DecidableEq G]
    {m n k : ℕ} (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (f : Fin n → Option α → G) (X : Finset α) (y : Fin m → α) :
    Decidable (HasCuckooBinCollision h π f X y) := by unfold HasCuckooBinCollision; infer_instance
/-- Flat cross-collision event: some `y i ∉ X` collides with some `(b, x)` in `cuckooFlatTags`. -/
@[expose] def HasCuckooFlatCollision {α G : Type*} {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (f : Fin n → Option α → G) (X : Finset α) (y : Fin m → α) : Prop :=
  ∃ i : Fin m, y i ∉ X ∧ ∃ b : Fin n, ∃ x ∈ cuckooBucket X h b,
    f (π i) (some (y i)) = f b (some x)
/-- Decidability of `HasCuckooFlatCollision`. -/
instance instDecidableHasCuckooFlatCollision {α G : Type*} [DecidableEq α] [DecidableEq G]
    {m n k : ℕ} (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (f : Fin n → Option α → G) (X : Finset α) (y : Fin m → α) :
    Decidable (HasCuckooFlatCollision h π f X y) := by unfold HasCuckooFlatCollision; infer_instance
/-- Randomized-test wrapper for `HasCuckooFlatCollision`. -/
@[expose] noncomputable def cuckooFlatCollisionTest {G : Type} [DecidableEq G] {L m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (X : Finset (BitString L)) (y : Fin m → BitString L)
    (fs : Fin n → BitString (L + 1) → G) : PMF Bool :=
  PMF.pure (decide (HasCuckooFlatCollision h π (fun b ox => fs b (optionToBitString ox)) X y))
/-- **Unconditional zero false negatives (per-bin lookup)**: for any valid placement
`IsCuckooPlacement h y π`, every `a ∈ X ∩ Y` is recovered by `cuckooBinReceiverOut`. -/
theorem cuckooBin_subset_output {α G : Type*} [DecidableEq α] [DecidableEq G] {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (f : Fin n → Option α → G)
    (X : Finset α) (y : Fin m → α) (hπ : IsCuckooPlacement h y π) :
    X ∩ Finset.univ.image y ⊆
      (cuckooBinReceiverOut π y (fun b => f b (cuckooTableQuery π y b))
        (cuckooBinTags h f X) X.card).1 := by
  intro a ha; rcases Finset.mem_inter.mp ha with ⟨haX, haY⟩
  rcases Finset.mem_image.mp haY with ⟨i, _, rfl⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
  dsimp only; rw [cuckooTableQuery_apply hπ.1 y i]
  exact Finset.mem_image.mpr ⟨y i, Finset.mem_filter.mpr ⟨haX, hπ.2 i⟩, rfl⟩
/-- **Unconditional zero false negatives (flat union lookup)**: for any valid placement
`IsCuckooPlacement h y π`, every `a ∈ X ∩ Y` is recovered by `cuckooFlatReceiverOut`. -/
theorem cuckooFlat_subset_output {α G : Type*} [DecidableEq α] [DecidableEq G] {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (f : Fin n → Option α → G)
    (X : Finset α) (y : Fin m → α) (hπ : IsCuckooPlacement h y π) :
    X ∩ Finset.univ.image y ⊆
      (cuckooFlatReceiverOut π y (fun b => f b (cuckooTableQuery π y b))
        (cuckooFlatTags h f X, X.card)).1 := by
  intro a ha; rcases Finset.mem_image.mp (cuckooBin_subset_output h π f X y hπ ha) with ⟨i, hi, rfl⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    Finset.mem_biUnion.mpr ⟨π i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩, rfl⟩
/-- Exact per-bin lookup correctness outside `HasCuckooBinCollision`. -/
theorem cuckooBin_output_eq_of_no_collision {α G : Type*} [DecidableEq α] [DecidableEq G]
    {m n k : ℕ} (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (f : Fin n → Option α → G)
    (X : Finset α) (y : Fin m → α) (hπ : IsCuckooPlacement h y π)
    (hnc : ¬ HasCuckooBinCollision h π f X y) :
    cuckooBinReceiverOut π y (fun b => f b (cuckooTableQuery π y b))
      (cuckooBinTags h f X) X.card = (X ∩ Finset.univ.image y, X.card) := by
  refine Prod.ext (Finset.Subset.antisymm ?_ (cuckooBin_subset_output h π f X y hπ)) rfl
  intro a ha; rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
  have hmem := (Finset.mem_filter.mp hi).2; dsimp only at hmem
  rw [cuckooTableQuery_apply hπ.1 y i] at hmem
  rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
  refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  by_contra hnot; exact hnc ⟨i, hnot, x, hx, heq.symm⟩
/-- Exact flat union lookup correctness outside `HasCuckooFlatCollision`. -/
theorem cuckooFlat_output_eq_of_no_collision {α G : Type*} [DecidableEq α] [DecidableEq G]
    {m n k : ℕ} (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (f : Fin n → Option α → G)
    (X : Finset α) (y : Fin m → α) (hπ : IsCuckooPlacement h y π)
    (hnc : ¬ HasCuckooFlatCollision h π f X y) :
    cuckooFlatReceiverOut π y (fun b => f b (cuckooTableQuery π y b))
      (cuckooFlatTags h f X, X.card) = (X ∩ Finset.univ.image y, X.card) := by
  refine Prod.ext (Finset.Subset.antisymm ?_ (cuckooFlat_subset_output h π f X y hπ)) rfl
  intro a ha; rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
  have hmem := (Finset.mem_filter.mp hi).2; dsimp only at hmem
  rw [cuckooTableQuery_apply hπ.1 y i] at hmem
  rcases Finset.mem_biUnion.mp hmem with ⟨b, _, hb⟩
  rcases Finset.mem_image.mp hb with ⟨x, hx, heq⟩
  refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  by_contra hnot; exact hnc ⟨i, hnot, b, x, hx, heq.symm⟩
/-- Full 2-party output equality `cuckooOPRFPSIOutputs h π f x = psiAnswer x` outside flat
cross-collisions. -/
theorem cuckooOPRFPSIOutputs_eq_psiAnswer_of_no_collision {X G : Type} [DecidableEq X]
    [DecidableEq G] {m n k : ℕ} (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (f : Fin n → Option X → G) (x : (i : Fin 2) → PSIIn X m i)
    (hπ : IsCuckooPlacement h (x 1) π) (hnc : ¬ HasCuckooFlatCollision h π f (x 0) (x 1)) :
    cuckooOPRFPSIOutputs h π f x = psiAnswer x := by
  funext i; fin_cases i
  · rfl
  · exact cuckooFlat_output_eq_of_no_collision h π f (x 0) (x 1) hπ hnc
/-- **Sharpened per-bin RF false-positive bound `≤ (k * X.card) / q`**: by injectivity of `π`,
each bucket `cuckooBucket X h b` is probed by at most one receiver item, eliminating the factor
`m` from the naive `m * X.card / q` OPRF-PSI collision bound. -/
theorem rfCuckooBin_collision_prob_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {q L m n k : ℕ} [NeZero q] [Module (ZMod q) G] {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (X : Finset (BitString L)) (y : Fin m → BitString L) (hπ : Function.Injective π) :
    Game.succProbability ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind
        fun R => PMF.pure (decide (HasCuckooBinCollision h π
          (fun b ox => R b (optionToBitString ox) • g) X y))) ≤
      ((k * X.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  let S : Finset ((Fin n × BitString (L + 1)) × (Fin n × BitString (L + 1))) :=
    (Finset.univ.filter fun i : Fin m => y i ∉ X).biUnion fun i =>
      (cuckooBucket X h (π i)).image fun x =>
        ((π i, optionToBitString (some (y i))), (π i, optionToBitString (some x)))
  have hne : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp heq => by
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hi).2 (Option.some.inj
      (optionToBitString_injective (Prod.mk.inj heq).2) ▸ (Finset.mem_filter.mp hx).1)
  have hcov : ∀ R : Fin n → BitString (L + 1) → ZMod q,
      decide (HasCuckooBinCollision h π (fun b ox => R b (optionToBitString ox) • g) X y) = true →
      ∃ p ∈ S, R p.1.1 p.1.2 = R p.2.1 p.2.2 := fun R hR => by
    rcases of_decide_eq_true hR with ⟨i, hinot, x, hx, heq⟩
    exact ⟨_, Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinot⟩,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩, hinj heq⟩
  have hcard : S.card ≤ k * X.card :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans <|
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans <| by
        rw [← Finset.sum_image (f := fun b => (cuckooBucket X h b).card) (fun _ _ _ _ h => hπ h),
          ← sum_card_cuckooBucket X h]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact (rf_pair_union_bound S hne _ hcov).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hcard) zero_le)
/-- **Flat union RF false-positive bound `≤ (m * k * X.card) / q`**. -/
theorem rfCuckooFlat_collision_prob_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {q L m n k : ℕ} [NeZero q] [Module (ZMod q) G] {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (X : Finset (BitString L)) (y : Fin m → BitString L) :
    Game.succProbability ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind
        fun R => cuckooFlatCollisionTest h π X y (fun b a => R b a • g)) ≤
      ((m * k * X.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  let S : Finset ((Fin n × BitString (L + 1)) × (Fin n × BitString (L + 1))) :=
    (Finset.univ.filter fun i : Fin m => y i ∉ X).biUnion fun i =>
      Finset.univ.biUnion fun b : Fin n => (cuckooBucket X h b).image fun x =>
        ((π i, optionToBitString (some (y i))), (b, optionToBitString (some x)))
  have hne : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp heq => by
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hp₁⟩
    rcases Finset.mem_biUnion.mp hp₁ with ⟨_, _, hp₂⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hi).2 (Option.some.inj
      (optionToBitString_injective (Prod.mk.inj heq).2) ▸ (Finset.mem_filter.mp hx).1)
  have hcov : ∀ R : Fin n → BitString (L + 1) → ZMod q,
      decide (HasCuckooFlatCollision h π (fun b ox => R b (optionToBitString ox) • g) X y) = true →
      ∃ p ∈ S, R p.1.1 p.1.2 = R p.2.1 p.2.2 := fun R hR => by
    rcases of_decide_eq_true hR with ⟨i, hinot, b, x, hx, heq⟩
    exact ⟨_, Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinot⟩,
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩⟩, hinj heq⟩
  have hcard : S.card ≤ m * k * X.card :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
        (sum_card_cuckooBucket X h)).trans <|
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
  exact (rf_pair_union_bound S hne _ hcov).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hcard) zero_le)

/-! ### Section 4: `n`-Key Hybrid Reduction and Zero-Histogram-Leakage RF-Hybrid Privacy -/

section MultiKeyHybrid

variable {G : Type} [AddCommGroup G] (g : G) (q L' n : ℕ) [NeZero q] [Module (ZMod q) G]

/-- `t`-th hybrid game replacing the first `t` keys of `Fin n → NRUnitKey q L'` with independent
uniform random functions `BitString L' → ZMod q`. -/
@[expose] noncomputable def multiKeyNRHybridGame (t : ℕ)
    (test : (Fin n → BitString L' → G) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (Fin n → NRUnitKey q L')).bind fun ks =>
    (PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
      test fun b => if b.1 < t then (fun a => Rs b a • g) else nrUnitEval g (ks b)
/-- Single-key `PMF`-valued hop test isolating coordinate `t` in the `n`-key hybrid. -/
@[expose] noncomputable def multiKeyNRHopTest (t : ℕ)
    (test : (Fin n → BitString L' → G) → PMF Bool) (f : BitString L' → G) : PMF Bool :=
  if ht : t < n then
    (PMF.uniformOfFintype (Fin n → NRUnitKey q L')).bind fun ks =>
      (PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
        test fun b =>
          if b.1 < t then (fun a => Rs b a • g) else if b = ⟨t, ht⟩ then f else nrUnitEval g (ks b)
  else PMF.pure false
private theorem multiKeyNRHybridGame_zero (test : (Fin n → BitString L' → G) → PMF Bool) :
    multiKeyNRHybridGame g q L' n 0 test =
      (PMF.uniformOfFintype (Fin n → NRUnitKey q L')).bind fun ks =>
        test fun b => nrUnitEval g (ks b) := by
  unfold multiKeyNRHybridGame; congr 1; funext ks
  simp only [Nat.not_lt_zero, ↓reduceIte, PMF.bind_const]
private theorem multiKeyNRHybridGame_self (test : (Fin n → BitString L' → G) → PMF Bool) :
    multiKeyNRHybridGame g q L' n n test =
      (PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
        test fun b a => Rs b a • g := by
  unfold multiKeyNRHybridGame; simp only [Fin.is_lt, ↓reduceIte, PMF.bind_const]
private theorem uniform_update_swap {α : Type} [Fintype α] [Nonempty α]
    {m : ℕ} (idx : Fin m) {β : Type} (F : (Fin m → α) → PMF β) :
    ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype (Fin m → α)).bind fun f => F (Function.update f idx a)) =
      (PMF.uniformOfFintype (Fin m → α)).bind F := by
  let e : (Fin m → α) × α ≃ (Fin m → α) × α :=
    ⟨fun p => (Function.update p.1 idx p.2, p.1 idx),
     fun p => (Function.update p.1 idx p.2, p.1 idx),
     fun ⟨f, a⟩ => Prod.ext (by funext b; by_cases hb : b = idx <;> simp [hb]) (by simp),
     fun ⟨f, a⟩ => Prod.ext (by funext b; by_cases hb : b = idx <;> simp [hb]) (by simp)⟩
  rw [PMF.bind_comm]
  change ((PMF.uniformOfFintype (Fin m → α)).bind fun f =>
      (PMF.uniformOfFintype α).bind fun a => (fun p : (Fin m → α) × α => F p.1) (e (f, a))) = _
  rw [PMF.uniformOfFintype_bind_bind_equiv e (fun p : (Fin m → α) × α => F p.1),
    ← PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl ((Fin m → α) × α))
      (fun p : (Fin m → α) × α => F p.1)]
  simp only [Equiv.refl_apply, PMF.bind_const]
private theorem multiKeyNRHop_real_eq {t : ℕ} (ht : t < n)
    (test : (Fin n → BitString L' → G) → PMF Bool) :
    ((PMF.uniformOfFintype (NRUnitKey q L')).bind fun k =>
      multiKeyNRHopTest g q L' n t test (nrUnitEval g k)) =
      multiKeyNRHybridGame g q L' n t test := by
  have heq (k : NRUnitKey q L') (ks : Fin n → NRUnitKey q L')
      (Rs : Fin n → BitString L' → ZMod q) :
      (fun b : Fin n => if b.1 < t then (fun a => Rs b a • g) else if b = ⟨t, ht⟩ then
          nrUnitEval g k else nrUnitEval g (ks b)) =
      (fun b : Fin n => if b.1 < t then (fun a => Rs b a • g)
        else nrUnitEval g (Function.update ks ⟨t, ht⟩ k b)) := by
    funext b; by_cases hbt : b.1 < t
    · simp [hbt]
    · by_cases hbe : b = ⟨t, ht⟩
      · subst hbe; simp
      · simp [hbt, hbe]
  unfold multiKeyNRHopTest multiKeyNRHybridGame; simp only [ht, ↓reduceDIte]; simp_rw [heq]
  exact uniform_update_swap ⟨t, ht⟩ (fun ks : Fin n → NRUnitKey q L' =>
    (PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
      test fun b => if b.1 < t then (fun a => Rs b a • g) else nrUnitEval g (ks b))
private theorem multiKeyNRHop_ideal_eq {t : ℕ} (ht : t < n)
    (test : (Fin n → BitString L' → G) → PMF Bool) :
    ((PMF.uniformOfFintype (BitString L' → ZMod q)).bind fun R =>
      multiKeyNRHopTest g q L' n t test (fun a => R a • g)) =
      multiKeyNRHybridGame g q L' n (t + 1) test := by
  have heq (R : BitString L' → ZMod q) (ks : Fin n → NRUnitKey q L')
      (Rs : Fin n → BitString L' → ZMod q) :
      (fun b : Fin n => if b.1 < t then (fun a => Rs b a • g) else if b = ⟨t, ht⟩ then
          (fun a => R a • g) else nrUnitEval g (ks b)) =
      (fun b : Fin n => if b.1 < t + 1 then (fun a => Function.update Rs ⟨t, ht⟩ R b a • g)
        else nrUnitEval g (ks b)) := by
    funext b; by_cases hbt : b.1 < t
    · have hne : b ≠ ⟨t, ht⟩ := fun h => by subst h; exact lt_irrefl t hbt
      simp [hbt, Nat.lt_succ_of_lt hbt, hne]
    · by_cases hbe : b = ⟨t, ht⟩
      · subst hbe; simp
      · have hnot1 : ¬ b.1 < t + 1 := fun hlt1 => hbe (Fin.ext (show b.1 = t by omega))
        simp [hbt, hbe, hnot1]
  unfold multiKeyNRHopTest multiKeyNRHybridGame; simp only [ht, ↓reduceDIte]; simp_rw [heq]
  rw [PMF.bind_comm]; congr 1; funext ks
  exact uniform_update_swap ⟨t, ht⟩ (fun Rs : Fin n → BitString L' → ZMod q =>
    test fun b => if b.1 < t + 1 then (fun a => Rs b a • g) else nrUnitEval g (ks b))
/-- **`n`-key hybrid reduction**: the distinguishing advantage between `n` independent `NRUnitKey`
instances and `n` independent random functions is at most the sum of `n` single-key advantages. -/
theorem advantage_multiKeyNR_le_sum (test : (Fin n → BitString L' → G) → PMF Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin n → NRUnitKey q L')).bind fun ks =>
        test fun b => nrUnitEval g (ks b))
      ((PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
        test fun b a => Rs b a • g) ≤
    ∑ t ∈ Finset.range n,
      Game.advantage
        ((PMF.uniformOfFintype (NRUnitKey q L')).bind fun k =>
          multiKeyNRHopTest g q L' n t test (nrUnitEval g k))
        ((PMF.uniformOfFintype (BitString L' → ZMod q)).bind fun R =>
          multiKeyNRHopTest g q L' n t test (fun a => R a • g)) := by
  rw [← multiKeyNRHybridGame_zero g q L' n test, ← multiKeyNRHybridGame_self g q L' n test]
  refine (Game.advantage_hybrid_le_sum
    (fun t => multiKeyNRHybridGame g q L' n t test) n).trans_eq ?_
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < n := Finset.mem_range.mp ht
  rw [multiKeyNRHop_real_eq g q L' n ht' test, multiKeyNRHop_ideal_eq g q L' n ht' test]

end MultiKeyHybrid

/-- **`PrimeOrderGroupFamily` fixed-group `n`-key hybrid reduction** to `nrUnitFnRealGame`. -/
theorem advantage_multiKeyNR_family_le_sum (F : PrimeOrderGroupFamily) (d : F.Desc) (L' n : ℕ)
    (test : (Fin n → BitString L' → F.Carrier d) → PMF Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin n → NRUnitKey (F.order d) L')).bind fun ks =>
        test fun b => nrUnitEval (F.generator d) (ks b))
      ((PMF.uniformOfFintype (Fin n → BitString L' → ZMod (F.order d))).bind fun Rs =>
        test fun b a => Rs b a • F.generator d) ≤
    ∑ t ∈ Finset.range n,
      Game.advantage
        (nrUnitFnRealGame F d L' (multiKeyNRHopTest (F.generator d) (F.order d) L' n t test))
        (nrFnIdealGame F d L' (multiKeyNRHopTest (F.generator d) (F.order d) L' n t test)) :=
  advantage_multiKeyNR_le_sum (F.generator d) (F.order d) L' n test

section CuckooHybridPrivacy

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- **Computable lazy-sampling receiver simulator** for bucketed cuckoo OPRF-PSI (zero
`Classical.choose`, zero bin-histogram leakage): draws `n` per-bin evaluations and
`k * out.2 - out.1.card` independent non-intersection tags. -/
@[expose] noncomputable def cuckooReceiverSim {X Q : Type} [DecidableEq X] (k m n : ℕ) (K : Type)
    (π : Fin m → Fin n) (y : Fin m → X) (out : Finset X × ℕ) :
    ProbComp (PartyView (PSIIn X m) (cuckooOPRFPSICoins n K)
      (cuckooOPRFPSISchedule n K Q G) 1) := do
  let v ← ProbComp.uniform (Fin n → ZMod q)
  let u ← ProbComp.uniform (Fin (k * out.2 - out.1.card) → ZMod q)
  let evals : Fin n → G := fun b => v b • g
  let Tinter : Finset G :=
    (Finset.univ.filter fun i : Fin m => y i ∈ out.1).image fun i => evals (π i)
  let Trest : Finset G := Finset.univ.image fun j => u j • g
  pure ⟨y, (), cuckooOPRFPSIReceived evals (Tinter ∪ Trest, out.2) 1⟩
/-- All-coalition simulator for `cuckooOPRFPSIProtocolOf`. -/
@[expose] noncomputable def cuckooOPRFPSISimOf {K X Q : Type} [DecidableEq X] {m n k : ℕ}
    (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (encode : Option X → Q)
    (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G) (I : Finset (Fin 2)) :
    CoalitionSimulator (cuckooOPRFPSISchedule n K Q G) (PSIIn X m)
      (cuckooOPRFPSICoins n K) (PSIOut X) I :=
  if h1 : I = {1} then
    h1 ▸ fun xI yI => do
      let v ← cuckooReceiverSim g q k m n K π (xI ⟨1, by simp⟩) (yI ⟨1, by simp⟩)
      return singletonView v
  else if h0 : I = {0} then
    h0 ▸ fun xI _ => do
      let ks ← sampleKeys
      return singletonView ⟨xI ⟨0, by simp⟩, ks, cuckooOPRFPSIReceived (fun _ => 0) (∅, 0) 0⟩
  else if hu : I = Finset.univ then
    hu ▸ fun xI _ => do
      let ks ← sampleKeys
      let Xset := xI ⟨0, Finset.mem_univ _⟩; let y := xI ⟨1, Finset.mem_univ _⟩
      let f : Fin n → Option X → G := fun b ox => F (ks b) (encode ox)
      return fun i => ⟨xI i, cuckooOPRFPSICoinsOf ks i.1,
        cuckooOPRFPSIReceived (fun b => f b (cuckooTableQuery π y b))
          (cuckooFlatTags h f Xset, Xset.card) i.1⟩
  else
    (by
      by_cases h0m : (0 : Fin 2) ∈ I <;> by_cases h1m : (1 : Fin 2) ∈ I
      · exact absurd (Finset.eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption) hu
      · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h0
      · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h1
      · ext i; fin_cases i <;> simp [h0m, h1m] : I = ∅) ▸ fun _ _ => pure fun i => nomatch i.2
/-- All-coalition simulator for `cuckooOPRFPSIProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSISim (L : ℕ) {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2)) :=
  cuckooOPRFPSISimOf g q h π (@optionToBitString L)
    (ProbComp.uniform (Fin n → NRUnitKey q (L + 1))) (nrUnitEval g) I
/-- All-coalition simulator for `rfCuckooPSIProtocol`. -/
@[expose] noncomputable def rfCuckooPSISim (L : ℕ) {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2)) :=
  cuckooOPRFPSISimOf g q h π (@optionToBitString L)
    (ProbComp.uniform (Fin n → BitString (L + 1) → ZMod q)) (fun R a => R a • g) I
/-- **Exact zero-error marginal sender view privacy** for `cuckooOPRFPSIProtocolOf` (unconditional,
no placement or injectivity assumptions required). -/
theorem cuckooOPRFPSI_senderView_eq_sim {K X Q : Type} [Finite K] [DecidableEq X] {m n k : ℕ}
    (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (encode : Option X → Q)
    (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G) (x : (i : Fin 2) → PSIIn X m i) :
    ((cuckooOPRFPSIProtocolOf h π encode sampleKeys F).evalWith (multiKeyOPRFWorld F) x).map
        (fun r => ({0} : Finset (Fin 2)).restrict r.1) =
      ProbComp.eval (cuckooOPRFPSISimOf g q h π encode sampleKeys F {0}
        (({0} : Finset (Fin 2)).restrict x) (({0} : Finset (Fin 2)).restrict (psiAnswer x))) := by
  rw [evalWith_cuckooOPRFPSIProtocolOf, PMF.map_comp]
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  simp only [cuckooOPRFPSISimOf, hne, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map]; congr 1; funext ks; dsimp only [Function.comp_def]
  refine congrArg PMF.pure ?_; rw [restrict_singleton]
  exact congrArg singletonView (PartyView.ext rfl rfl (cuckooOPRFPSIReceived_zero_eq _ _ _ _))
/-- Exact non-intersection tag cardinality identity: for injective `y` and valid cuckoo placement
`IsCuckooPlacement h y π`, sender pairs `{(b, some x) | x ∈ X, b ∈ h x}` outside receiver queries
`{(b, cuckooTableQuery π y b) | b : Fin n}` have cardinality `k * X.card - (X ∩ Y).card`. -/
theorem card_cuckooNonInterPairs {α : Type*} [DecidableEq α] {m n k : ℕ}
    (h : α → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (X : Finset α) (y : Fin m → α)
    (hπ : IsCuckooPlacement h y π) (hy : Function.Injective y) :
    ((Finset.univ.biUnion fun b : Fin n => (cuckooBucket X h b).image fun x => (b, some x)) \
        (Finset.univ.image fun b : Fin n => (b, cuckooTableQuery π y b))).card =
      k * X.card - (X ∩ Finset.univ.image y).card := by
  let Psend : Finset (Fin n × Option α) :=
    Finset.univ.biUnion fun b : Fin n => (cuckooBucket X h b).image fun x => (b, some x)
  let Qrec : Finset (Fin n × Option α) :=
    Finset.univ.image fun b : Fin n => (b, cuckooTableQuery π y b)
  have hcardP : Psend.card = k * X.card := by
    rw [Finset.card_biUnion fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun p h₁ h₂ => by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm]
    simp_rw [Finset.card_image_of_injective _ fun _ _ heq => Option.some.inj (Prod.mk.inj heq).2]
    exact sum_card_cuckooBucket X h
  have hinter : Psend ∩ Qrec =
      (Finset.univ.filter fun i : Fin m => y i ∈ X ∩ Finset.univ.image y).image
        fun i => (π i, some (y i)) := by
    ext ⟨b, ox⟩
    simp only [Psend, Qrec, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, x, hx, h1⟩, ⟨b'', h2⟩⟩ => by
        obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, hq⟩ := h2
        rcases (cuckooTableQuery_eq_some_iff hπ.1 y b'' x).mp hq with ⟨i, rfl, rfl⟩
        exact ⟨i, ⟨(Finset.mem_filter.mp hx).1, i, rfl⟩, rfl, rfl⟩,
      fun ⟨i, ⟨hiX, _⟩, h1, h2⟩ => h1 ▸ h2 ▸
        ⟨⟨π i, y i, Finset.mem_filter.mpr ⟨hiX, hπ.2 i⟩, rfl, rfl⟩,
          ⟨π i, rfl, cuckooTableQuery_apply hπ.1 y i⟩⟩⟩
  have hcardInter : (Psend ∩ Qrec).card = (X ∩ Finset.univ.image y).card := by
    rw [hinter, Finset.card_image_of_injective _ fun _ _ heq => hπ.1 (Prod.mk.inj heq).1]
    have himg : (Finset.univ.filter fun i : Fin m => y i ∈ X ∩ Finset.univ.image y).image y =
        X ∩ Finset.univ.image y := by
      ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      exact ⟨fun ⟨i, h1, h3⟩ => by subst h3; exact h1,
        fun ⟨haX, i, hia⟩ => ⟨i, ⟨hia.symm ▸ haX, i, rfl⟩, hia⟩⟩
    rw [← Finset.card_image_of_injective _ hy, himg]
  have hadd := Finset.card_sdiff_add_card_inter Psend Qrec; rw [hcardP, hcardInter] at hadd
  change (Psend \ Qrec).card = _; omega
/-- **Exact zero-error RF-world marginal receiver view privacy (zero histogram leakage)**:
under `n` independent uniform random functions `R : Fin n → Q → ZMod q` with injective `encode`,
valid placement `IsCuckooPlacement h (x 1) π`, and injective `x 1`, the receiver's view has the
exact same `PMF` as `cuckooReceiverSim`. -/
theorem rfCuckooPSI_receiverView_eq_sim {X Q : Type} [Fintype Q] [DecidableEq X] [DecidableEq Q]
    {m n k : ℕ} (K : Type) (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (encode : Option X → Q) (henc : Function.Injective encode)
    (x : (i : Fin 2) → PSIIn X m i) (hπ : IsCuckooPlacement h (x 1) π)
    (hy : Function.Injective (x 1)) :
    (PMF.uniformOfFintype (Fin n → Q → ZMod q)).map (fun R =>
        let f : Fin n → Option X → G := fun b ox => R b (encode ox) • g
        (⟨x 1, (), cuckooOPRFPSIReceived (K := K) (Q := Q)
          (fun b => f b (cuckooTableQuery π (x 1) b))
          (cuckooFlatTags h f (x 0), (x 0).card) 1⟩ :
          PartyView (PSIIn X m) (cuckooOPRFPSICoins n K) (cuckooOPRFPSISchedule n K Q G) 1)) =
      ProbComp.eval (cuckooReceiverSim g q k m n K π (x 1) (psiAnswer x 1)) := by
  let Xset : Finset X := x 0; let y : Fin m → X := x 1; let Z := Xset ∩ Finset.univ.image y
  let Psend : Finset (Fin n × Option X) :=
    Finset.univ.biUnion fun b : Fin n => (cuckooBucket Xset h b).image fun a => (b, some a)
  let Qrec : Finset (Fin n × Option X) :=
    Finset.univ.image fun b : Fin n => (b, cuckooTableQuery π y b)
  let D : Finset (Fin n × Option X) := Psend \ Qrec
  have hcardD : Fintype.card D = k * Xset.card - Z.card := by
    rw [Fintype.card_coe]; exact card_cuckooNonInterPairs h π Xset y hπ hy
  let eD : Fin (k * Xset.card - Z.card) ≃ D := (Fintype.equivFinOfCardEq hcardD).symm
  let eQD : Fin n ⊕ D ↪ Fin n × Q :=
    ⟨Sum.elim (fun b => (b, encode (cuckooTableQuery π y b))) (fun d => (d.1.1, encode d.1.2)),
      fun p₁ p₂ heq => by
        rcases p₁ with b₁ | d₁ <;> rcases p₂ with b₂ | d₂ <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at heq
        · exact congrArg Sum.inl heq.1
        · exact absurd ((Prod.ext heq.1.symm (henc heq.2).symm :
            d₂.1 = (b₁, cuckooTableQuery π y b₁)) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b₁))
            (Finset.mem_sdiff.mp d₂.2).2
        · exact absurd ((Prod.ext heq.1 (henc heq.2) :
            d₁.1 = (b₂, cuckooTableQuery π y b₂)) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b₂))
            (Finset.mem_sdiff.mp d₁.2).2
        · exact congrArg Sum.inr (Subtype.ext (Prod.ext heq.1 (henc heq.2)))⟩
  let build (v : Fin n → ZMod q) (rD : D → ZMod q) :
      PartyView (PSIIn X m) (cuckooOPRFPSICoins n K) (cuckooOPRFPSISchedule n K Q G) 1 :=
    ⟨y, (), cuckooOPRFPSIReceived (fun b => v b • g)
      (((Finset.univ.filter fun i : Fin m => y i ∈ Z).image fun i => v (π i) • g) ∪
        Finset.univ.image (fun d : D => rD d • g), Xset.card) 1⟩
  have hLHS : (PMF.uniformOfFintype (Fin n → Q → ZMod q)).map (fun R =>
        let f : Fin n → Option X → G := fun b ox => R b (encode ox) • g
        (⟨y, (), cuckooOPRFPSIReceived (K := K) (Q := Q)
          (fun b => f b (cuckooTableQuery π y b)) (cuckooFlatTags h f Xset, Xset.card) 1⟩ :
          PartyView (PSIIn X m) (cuckooOPRFPSICoins n K) (cuckooOPRFPSISchedule n K Q G) 1)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun v =>
        (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build v rD := by
    have himg (R : Fin n → Q → ZMod q) :
        cuckooFlatTags h (fun b ox => R b (encode ox) • g) Xset =
          ((Finset.univ.filter fun i : Fin m => y i ∈ Z).image
            fun i => R (π i) (encode (cuckooTableQuery π y (π i))) • g) ∪
          (Finset.univ.image fun d : D => R d.1.1 (encode d.1.2) • g) := by
      have hflat : cuckooFlatTags h (fun b ox => R b (encode ox) • g) Xset =
          Psend.image fun p => R p.1 (encode p.2) • g := by
        ext w; simp only [cuckooFlatTags, cuckooBinTags, Psend, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image]
        exact ⟨fun ⟨b, a, ha, hw⟩ => ⟨(b, some a), ⟨b, a, ha, rfl⟩, hw⟩,
          fun ⟨_, ⟨b, a, ha, hp⟩, hw⟩ => ⟨b, a, ha, by subst hp; exact hw⟩⟩
      rw [hflat, ← Finset.sdiff_union_inter Psend Qrec, Finset.union_comm, Finset.image_union]
      congr 1
      · ext w; simp only [Finset.mem_image, Finset.mem_inter, Psend, Qrec, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, _⟩, ⟨⟨_, a, ha, heq1⟩, ⟨b'', heq2⟩⟩, hw⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1; obtain ⟨rfl, hq⟩ := Prod.mk.inj heq2
            rcases (cuckooTableQuery_eq_some_iff hπ.1 y b'' a).mp hq with ⟨i, rfl, rfl⟩
            exact ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).1,
              Finset.mem_image_of_mem y (Finset.mem_univ i)⟩,
              by rw [cuckooTableQuery_apply hπ.1 y i]; exact hw⟩,
          fun ⟨i, hiZ, hw⟩ => ⟨(π i, some (y i)), ⟨⟨π i, y i, Finset.mem_filter.mpr
              ⟨(Finset.mem_inter.mp hiZ).1, hπ.2 i⟩, rfl⟩,
              ⟨π i, Prod.ext rfl (cuckooTableQuery_apply hπ.1 y i)⟩⟩,
            by rw [cuckooTableQuery_apply hπ.1 y i] at hw; exact hw⟩⟩
      · ext w; simp only [D, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨p, hp, hw⟩ => ⟨p, hp, hw⟩, fun ⟨p, hp, hw⟩ => ⟨p, hp, hw⟩⟩
    let eUnc : (Fin n → Q → ZMod q) ≃ (Fin n × Q → ZMod q) :=
      ⟨fun R p => R p.1 p.2, fun F b a => F (b, a), fun _ => rfl, fun _ => rfl⟩
    calc (PMF.uniformOfFintype (Fin n → Q → ZMod q)).map (fun R => _)
        = ((PMF.uniformOfFintype (Fin n → Q → ZMod q)).map eUnc).map (fun F =>
            build (fun b => F (eQD (.inl b))) (fun d => F (eQD (.inr d)))) := by
          rw [PMF.map_comp]; congr 1; funext R
          exact PartyView.ext rfl rfl (congrArg (fun T => cuckooOPRFPSIReceived (K := K) (Q := Q)
            (fun b => R b (encode (cuckooTableQuery π y b)) • g) (T, Xset.card) 1) (himg R))
      _ = ((PMF.uniformOfFintype (Fin n × Q → ZMod q)).map (fun F s => F (eQD s))).map (fun f =>
            build (fun b => f (.inl b)) (fun d => f (.inr d))) := by
          rw [PMF.uniformOfFintype_map_equiv eUnc, PMF.map_comp]; rfl
      _ = (PMF.uniformOfFintype (Fin n ⊕ D → ZMod q)).map (fun f =>
            build (fun b => f (.inl b)) (fun d => f (.inr d))) := by
          rw [PMF.uniformOfFintype_pi_map_comp_embedding eQD]
      _ = (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun v =>
            (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build v rD := by
          rw [PMF.map, ← PMF.uniformOfFintype_bind_bind_equiv
            (Equiv.sumArrowEquivProdArrow (Fin n) D (ZMod q)).symm]; rfl
  have hRHS : ProbComp.eval (cuckooReceiverSim g q k m n K π y (psiAnswer x 1)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun v =>
        (PMF.uniformOfFintype (D → ZMod q)).map fun rD => build v rD := by
    have hans : psiAnswer x 1 = (Z, Xset.card) := rfl; rw [hans]
    simp only [cuckooReceiverSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hsim (v : Fin n → ZMod q) (u : Fin (k * Xset.card - Z.card) → ZMod q) :
        (⟨y, (), cuckooOPRFPSIReceived (K := K) (Q := Q) (fun b => v b • g)
          (((Finset.univ.filter fun i : Fin m => y i ∈ Z).image fun i => v (π i) • g) ∪
            Finset.univ.image (fun j => u j • g), Xset.card) 1⟩ :
          PartyView (PSIIn X m) (cuckooOPRFPSICoins n K) (cuckooOPRFPSISchedule n K Q G) 1) =
        build v (fun d => u (eD.symm d)) := by
      refine PartyView.ext rfl rfl (congrArg (fun msg => cuckooOPRFPSIReceived _ msg 1)
        (Prod.ext (congrArg (fun s : Finset G => _ ∪ s) ?_) rfl))
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => ⟨eD j, by rw [Equiv.symm_apply_apply]; exact hj⟩,
        fun ⟨d, hd⟩ => ⟨eD.symm d, hd⟩⟩
    have hu_eq (v : Fin n → ZMod q) :
        ((PMF.uniformOfFintype (Fin (k * Xset.card - Z.card) → ZMod q)).bind fun u =>
            PMF.pure (build v (fun d => u (eD.symm d)))) =
          (PMF.uniformOfFintype (D → ZMod q)).map (build v) := by
      rw [← PMF.uniformOfFintype_pi_map_comp_embedding eD.symm.toEmbedding, PMF.map_comp, PMF.map]
      rfl
    refine (congrArg _ (funext fun v => congrArg _ (funext fun u =>
      congrArg PMF.pure (hsim v u)))).trans ?_; simp_rw [hu_eq]
  exact hLHS.trans hRHS.symm
private theorem idealJoint_cuckooOPRFPSISimOf_ne_receiver {K X Q : Type} [DecidableEq X]
    {m n k : ℕ} (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (encode : Option X → Q)
    (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (i : Fin 2) → PSIIn X m i) :
    ProbComp.eval (idealJoint psiFunctionality I
        (cuckooOPRFPSISimOf g q h π encode sampleKeys F I) x) =
      (ProbComp.eval sampleKeys).map fun ks =>
        let f : Fin n → Option X → G := fun b ox => F (ks b) (encode ox)
        (I.restrict fun i => ⟨x i, cuckooOPRFPSICoinsOf ks i,
          cuckooOPRFPSIReceived (fun b => f b (cuckooTableQuery π (x 1) b))
            (cuckooFlatTags h f (x 0), (x 0).card) i⟩, psiAnswer x) := by
  rw [eval_idealJoint]
  simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind]
  by_cases h0 : I = {0}
  · subst h0
    simp only [cuckooOPRFPSISimOf, h1, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    congr 1; funext ks; refine congrArg PMF.pure (Prod.ext ?_ rfl); rw [restrict_singleton]
    exact congrArg singletonView
      (PartyView.ext rfl rfl (cuckooOPRFPSIReceived_zero_eq _ _ _ _).symm)
  · by_cases hu : I = Finset.univ
    · subst hu
      simp only [cuckooOPRFPSISimOf, h1, h0, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]; rfl
    · have hemp : I = ∅ := fin2_eq_empty_of_ne_cuckoo h1 h0 hu; subst hemp
      simp only [cuckooOPRFPSISimOf, h1, h0, hu, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map]
      symm; rw [PMF.map]; refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval sampleKeys) _)
      congr 1; funext ks; exact congrArg PMF.pure (Prod.ext (funext fun i => nomatch i.2) rfl)
private theorem idealJoint_cuckooOPRFPSISimOf_receiver {K X Q : Type} [Fintype Q] [DecidableEq X]
    [DecidableEq Q] {m n k : ℕ} (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (encode : Option X → Q) (henc : Function.Injective encode)
    (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G) (x : (i : Fin 2) → PSIIn X m i)
    (hπ : IsCuckooPlacement h (x 1) π) (hy : Function.Injective (x 1)) :
    ProbComp.eval (idealJoint psiFunctionality {1}
        (cuckooOPRFPSISimOf g q h π encode sampleKeys F {1}) x) =
      (PMF.uniformOfFintype (Fin n → Q → ZMod q)).map fun R =>
        let f : Fin n → Option X → G := fun b ox => R b (encode ox) • g
        (singletonView (⟨x 1, (), cuckooOPRFPSIReceived (K := K) (Q := Q)
          (fun b => f b (cuckooTableQuery π (x 1) b))
          (cuckooFlatTags h f (x 0), (x 0).card) 1⟩ :
          PartyView (PSIIn X m) (cuckooOPRFPSICoins n K) (cuckooOPRFPSISchedule n K Q G) 1),
         psiAnswer x) := by
  rw [eval_idealJoint]
  simp only [psiFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind,
    cuckooOPRFPSISimOf, ↓reduceDIte, ProbComp.eval_bind]
  have h1 : (({1} : Finset (Fin 2)).restrict x ⟨1, by simp⟩) = x 1 := rfl
  have h2 : (({1} : Finset (Fin 2)).restrict (psiAnswer x) ⟨1, by simp⟩) = psiAnswer x 1 := rfl
  have hbind : (ProbComp.eval (cuckooReceiverSim g q (Q := Q) k m n K π (x 1) (psiAnswer x 1))).bind
        (fun a => PMF.pure (singletonView a)) =
      (ProbComp.eval (cuckooReceiverSim g q (Q := Q) k m n K π (x 1) (psiAnswer x 1))).map
        singletonView := rfl
  rw [h1, h2, hbind, ← rfCuckooPSI_receiverView_eq_sim g q K h π encode henc x hπ hy,
    PMF.map_comp, PMF.map_comp]; rfl
private theorem advantage_cuckooOPRFPSIProtocolOf_ne_receiver_le {K X Q : Type} [Finite K]
    [DecidableEq X] {m n k : ℕ} (h : X → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (encode : Option X → Q) (sampleKeys : ProbComp (Fin n → K)) (F : K → Q → G)
    {I : Finset (Fin 2)} (h1 : I ≠ {1}) (x : (i : Fin 2) → PSIIn X m i)
    (hπ : IsCuckooPlacement h (x 1) π)
    (D : ProtocolDistinguisher (cuckooOPRFPSIProtocolOf h π encode sampleKeys F) I) :
    semiHonestAdvantage (cuckooOPRFPSIProtocolOf h π encode sampleKeys F) (multiKeyOPRFWorld F)
        psiFunctionality I (cuckooOPRFPSISimOf g q h π encode sampleKeys F I) x D ≤
      Game.succProbability ((ProbComp.eval sampleKeys).bind fun ks =>
        PMF.pure (decide (HasCuckooFlatCollision h π (fun b ox => F (ks b) (encode ox))
          (x 0) (x 1)))) := by
  unfold semiHonestAdvantage Protocol.realJoint
  rw [ProbComp.eval_bind, idealJoint_cuckooOPRFPSISimOf_ne_receiver g q h π encode sampleKeys F h1,
    evalWith_cuckooOPRFPSIProtocolOf, PMF.map_comp]
  refine advantage_map_le_of_eq_of_not_bad_cuckoo (ProbComp.eval sampleKeys) _ _
    (fun ks => decide (HasCuckooFlatCollision h π (fun b ox => F (ks b) (encode ox)) (x 0) (x 1)))
    D fun ks hnb => Prod.ext rfl (cuckooOPRFPSIOutputs_eq_psiAnswer_of_no_collision h π _ x hπ
      (of_decide_eq_false hnb)).symm
private theorem advantage_cuckooOPRFPSISimOf_receiver_rf_le {K : Type} {L m n k : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (sampleKeys : ProbComp (Fin n → K)) (F : K → BitString (L + 1) → G)
    (x : (i : Fin 2) → PSIIn (BitString L) m i) (hπ : IsCuckooPlacement h (x 1) π)
    (hy : Function.Injective (x 1))
    (D : ProtocolDistinguisher
      (cuckooOPRFPSIProtocolOf h π (@optionToBitString L) sampleKeys F) {1}) :
    Game.advantage
      ((ProbComp.eval (idealJoint psiFunctionality {1}
        (cuckooOPRFPSISimOf g q h π (@optionToBitString L) sampleKeys F {1}) x)).bind
        fun r => ProbComp.eval (D r))
      ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind fun R =>
        let f : Fin n → Option (BitString L) → G := fun b ox => R b (optionToBitString ox) • g
        ProbComp.eval (D (singletonView (⟨x 1, (), cuckooOPRFPSIReceived (K := K)
            (Q := BitString (L + 1)) (fun b => f b (cuckooTableQuery π (x 1) b))
            (cuckooFlatTags h f (x 0), (x 0).card) 1⟩ :
            PartyView (PSIIn (BitString L) m) (cuckooOPRFPSICoins n K)
              (cuckooOPRFPSISchedule n K (BitString (L + 1)) G) 1),
          cuckooOPRFPSIOutputs h π f x))) ≤ ((m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  rw [idealJoint_cuckooOPRFPSISimOf_receiver g q h π (@optionToBitString L)
    optionToBitString_injective sampleKeys F x hπ hy]
  let mkView (R : Fin n → BitString (L + 1) → ZMod q) :=
    let f : Fin n → Option (BitString L) → G := fun b ox => R b (optionToBitString ox) • g
    singletonView (⟨x 1, (), cuckooOPRFPSIReceived (K := K) (Q := BitString (L + 1))
      (fun b => f b (cuckooTableQuery π (x 1) b)) (cuckooFlatTags h f (x 0), (x 0).card) 1⟩ :
      PartyView (PSIIn (BitString L) m) (cuckooOPRFPSICoins n K)
        (cuckooOPRFPSISchedule n K (BitString (L + 1)) G) 1)
  have hr : ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind fun R =>
        ProbComp.eval (D (mkView R, cuckooOPRFPSIOutputs h π
          (fun b ox => R b (optionToBitString ox) • g) x))) =
      ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).map fun R =>
        (mkView R, cuckooOPRFPSIOutputs h π (fun b ox => R b (optionToBitString ox) • g) x)).bind
        fun r => ProbComp.eval (D r) := by rw [PMF.bind_map]; rfl
  change Game.advantage (((PMF.uniformOfFintype _).map fun R => (mkView R, psiAnswer x)).bind
    fun r => ProbComp.eval (D r)) _ ≤ _; rw [hr]
  exact (advantage_map_le_of_eq_of_not_bad_cuckoo (PMF.uniformOfFintype _)
    (fun R => (mkView R, psiAnswer x))
    (fun R => (mkView R, cuckooOPRFPSIOutputs h π (fun b ox => R b (optionToBitString ox) • g) x))
    (fun R => decide (HasCuckooFlatCollision h π (fun b ox => R b (optionToBitString ox) • g)
      (x 0) (x 1))) D fun R hnb => Prod.ext rfl (cuckooOPRFPSIOutputs_eq_psiAnswer_of_no_collision
        h π _ x hπ (of_decide_eq_false hnb)).symm).trans
    (rfCuckooFlat_collision_prob_le hinj h π (x 0) (x 1))
/-- **RF-world full `idealJoint` semi-honest privacy of `rfCuckooPSIProtocol`** (all 4 coalitions):
advantage is at most `(m * k * (x 0).card) / q`. -/
theorem semiHonestAdvantage_rfCuckooPSI_le {L m n k : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (hπ : IsCuckooPlacement h (x 1) π) (hy : I = {1} → Function.Injective (x 1))
    (D : ProtocolDistinguisher (rfCuckooPSIProtocol g q L h π) I) :
    semiHonestAdvantage (rfCuckooPSIProtocol g q L h π) (multiKeyOPRFWorld (fun R a => R a • g))
        psiFunctionality I (rfCuckooPSISim g q L h π I) x D ≤
      ((m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  by_cases h1 : I = {1}
  · subst h1; unfold semiHonestAdvantage Protocol.realJoint rfCuckooPSIProtocol rfCuckooPSISim
    rw [ProbComp.eval_bind, evalWith_cuckooOPRFPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp,
      PMF.bind_map]
    simpa only [Function.comp_def, Prod.map_apply, id_eq, restrict_singleton] using
      advantage_cuckooOPRFPSISimOf_receiver_rf_le g q hinj h π
        (ProbComp.uniform (Fin n → BitString (L + 1) → ZMod q)) (fun R a => R a • g) x hπ
        (hy rfl) D
  · refine (advantage_cuckooOPRFPSIProtocolOf_ne_receiver_le g q h π (@optionToBitString L)
      (ProbComp.uniform (Fin n → BitString (L + 1) → ZMod q)) (fun R a => R a • g) h1 x hπ
      D).trans ?_
    rw [ProbComp.eval_uniform]; exact rfCuckooFlat_collision_prob_le hinj h π (x 0) (x 1)
/-- `PMF`-valued `n`-key function test induced by `(I, D)` against `cuckooOPRFPSIProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIPRFTest {L m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIProtocol g q L h π) I)
    (fs : Fin n → BitString (L + 1) → G) : PMF Bool :=
  let f : Fin n → Option (BitString L) → G := fun b ox => fs b (optionToBitString ox)
  if h1 : I = {1} then
    ProbComp.eval (D (h1 ▸ singletonView ⟨x 1, (),
        cuckooOPRFPSIReceived (fun b => f b (cuckooTableQuery π (x 1) b))
          (cuckooFlatTags h f (x 0), (x 0).card) 1⟩, cuckooOPRFPSIOutputs h π f x))
  else PMF.pure (decide (HasCuckooFlatCollision h π f (x 0) (x 1)))
/-- **OPRF-hybrid semi-honest privacy of `cuckooOPRFPSIProtocol` (all 4 coalitions)**: bounded by
the sum of `n` single-key `NRUnitKey`-vs-RF hop advantages plus `(m * k * (x 0).card) / q`. -/
theorem semiHonestAdvantage_cuckooOPRFPSI_le {L m n k : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (hπ : IsCuckooPlacement h (x 1) π) (hy : I = {1} → Function.Injective (x 1))
    (D : ProtocolDistinguisher (cuckooOPRFPSIProtocol g q L h π) I) :
    semiHonestAdvantage (cuckooOPRFPSIProtocol g q L h π) (multiKeyOPRFWorld (nrUnitEval g))
        psiFunctionality I (cuckooOPRFPSISim g q L h π I) x D ≤
      (∑ t ∈ Finset.range n, Game.advantage
          ((PMF.uniformOfFintype (NRUnitKey q (L + 1))).bind fun key =>
            multiKeyNRHopTest g q (L + 1) n t (cuckooOPRFPSIPRFTest g q h π I x D)
              (nrUnitEval g key))
          ((PMF.uniformOfFintype (BitString (L + 1) → ZMod q)).bind fun R =>
            multiKeyNRHopTest g q (L + 1) n t (cuckooOPRFPSIPRFTest g q h π I x D)
              (fun a => R a • g))) + ((m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hhyb := advantage_multiKeyNR_le_sum g q (L + 1) n (cuckooOPRFPSIPRFTest g q h π I x D)
  by_cases h1 : I = {1}
  · subst h1; unfold semiHonestAdvantage Protocol.realJoint cuckooOPRFPSIProtocol cuckooOPRFPSISim
    rw [ProbComp.eval_bind, evalWith_cuckooOPRFPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp,
      PMF.bind_map]
    let mid : Game := (PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind fun R =>
      cuckooOPRFPSIPRFTest g q h π {1} x D (fun b a => R b a • g)
    have hreal : ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind
          ((fun r => ProbComp.eval (D r)) ∘ Prod.map ({1} : Finset (Fin 2)).restrict id ∘ fun ks =>
            let f : Fin n → Option (BitString L) → G :=
              fun b ox => nrUnitEval g (ks b) (optionToBitString ox)
            (fun i => ⟨x i, cuckooOPRFPSICoinsOf ks i,
              cuckooOPRFPSIReceived (fun b => f b (cuckooTableQuery π (x 1) b))
                (cuckooFlatTags h f (x 0), (x 0).card) i⟩, cuckooOPRFPSIOutputs h π f x))) =
        (PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
          cuckooOPRFPSIPRFTest g q h π {1} x D (fun b => nrUnitEval g (ks b)) :=
      congrArg _ (funext fun ks => by
        simp [Function.comp_def, Prod.map_apply, cuckooOPRFPSIPRFTest, restrict_singleton])
    have hmid_le : Game.advantage ((ProbComp.eval (idealJoint psiFunctionality {1}
          (cuckooOPRFPSISimOf g q h π (@optionToBitString L)
            (ProbComp.uniform (Fin n → NRUnitKey q (L + 1))) (nrUnitEval g) {1}) x)).bind
          fun r => ProbComp.eval (D r)) mid ≤ ((m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
      simpa only [mid, cuckooOPRFPSIPRFTest, ↓reduceDIte] using
        advantage_cuckooOPRFPSISimOf_receiver_rf_le g q hinj h π
          (ProbComp.uniform (Fin n → NRUnitKey q (L + 1))) (nrUnitEval g) x hπ (hy rfl) D
    refine (Game.advantage_triangle _ mid _).trans ?_
    rw [hreal, Game.advantage_comm mid]; exact (add_le_add hmid_le hhyb).trans_eq (add_comm _ _)
  · have hcc := advantage_cuckooOPRFPSIProtocolOf_ne_receiver_le g q h π (@optionToBitString L)
      (ProbComp.uniform (Fin n → NRUnitKey q (L + 1))) (nrUnitEval g) h1 x hπ D
    rw [ProbComp.eval_uniform] at hcc
    have hreal : ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
          PMF.pure (decide (HasCuckooFlatCollision h π
            (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) (x 0) (x 1)))) =
        (PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
          cuckooOPRFPSIPRFTest g q h π I x D (fun b => nrUnitEval g (ks b)) :=
      congrArg _ (funext fun ks => by simp [cuckooOPRFPSIPRFTest, h1])
    have hideal : ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind fun R =>
          cuckooOPRFPSIPRFTest g q h π I x D (fun b a => R b a • g)) =
        (PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod q)).bind fun R =>
          cuckooFlatCollisionTest h π (x 0) (x 1) (fun b a => R b a • g) :=
      congrArg _ (funext fun R => by simp [cuckooOPRFPSIPRFTest, h1, cuckooFlatCollisionTest])
    rw [hreal] at hcc
    refine hcc.trans ((Game.succProbability_le_add_of_advantage_le hhyb).trans ?_)
    rw [hideal]
    exact (add_le_add (rfCuckooFlat_collision_prob_le hinj h π (x 0) (x 1)) le_rfl).trans_eq
      (add_comm _ _)
/-- **OPRF-PSI correctness error bound under `NRUnitKey`** for bucketed cuckoo OPRF-PSI: receiver
output error probability is at most the `n`-key PRF advantage on `cuckooFlatCollisionTest` plus
`(m * k * (x 0).card) / q`. -/
theorem nrUnitCuckooPSI_error_prob_le {L m n k : ℕ}
    (hinj : Function.Injective fun c : ZMod q => c • g)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (x : (i : Fin 2) → PSIIn (BitString L) m i) (hπ : IsCuckooPlacement h (x 1) π) :
    Game.succProbability (((cuckooOPRFPSIProtocol g q L h π).evalWith
          (multiKeyOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      (∑ t ∈ Finset.range n, Game.advantage
          ((PMF.uniformOfFintype (NRUnitKey q (L + 1))).bind fun key =>
            multiKeyNRHopTest g q (L + 1) n t (cuckooFlatCollisionTest h π (x 0) (x 1))
              (nrUnitEval g key))
          ((PMF.uniformOfFintype (BitString (L + 1) → ZMod q)).bind fun R =>
            multiKeyNRHopTest g q (L + 1) n t (cuckooFlatCollisionTest h π (x 0) (x 1))
              (fun a => R a • g))) + ((m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hle_cc : Game.succProbability (((cuckooOPRFPSIProtocol g q L h π).evalWith
        (multiKeyOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      Game.succProbability ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
        cuckooFlatCollisionTest h π (x 0) (x 1) (fun b => nrUnitEval g (ks b))) := by
    unfold cuckooOPRFPSIProtocol
    rw [evalWith_cuckooOPRFPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.map]
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [PMF.bind_apply, cuckooFlatCollisionTest]
    refine tsum_le_tsum fun ks => mul_le_mul_right ?_ _
    by_cases hcc : HasCuckooFlatCollision h π
        (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) (x 0) (x 1)
    · simp only [hcc, decide_true, PMF.pure_apply, ↓reduceIte]; exact PMF.coe_le_one _ _
    · have hout := cuckooFlat_output_eq_of_no_collision h π
        (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) (x 0) (x 1) hπ hcc
      have heq : (cuckooOPRFPSIOutputs h π
          (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) x 1) = psiAnswer x 1 := hout
      simp [heq, PMF.pure_apply]
  have hhyb := advantage_multiKeyNR_le_sum g q (L + 1) n (cuckooFlatCollisionTest h π (x 0) (x 1))
  refine hle_cc.trans ((Game.succProbability_le_add_of_advantage_le hhyb).trans ?_)
  exact (add_le_add (rfCuckooFlat_collision_prob_le hinj h π (x 0) (x 1)) le_rfl).trans_eq
    (add_comm _ _)

end CuckooHybridPrivacy

/-! ### Section 5: Plain-Model DDH-OT Composition (Fixed-Group and `PrimeOrderGroupFamily`) -/

section ComposedCuckooPSI

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B : ℕ)
  [NeZero q] [Module (ZMod q) G]

/-- `oprfSpec`-hybrid bucketed cuckoo OPRF-PSI composing with `seqMultiKeyOPRF n` (`n` single-query
OPRF calls). -/
@[expose] noncomputable def cuckooOPRFPSISeqOPRFProtocol {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) :=
  (cuckooOPRFPSIProtocol g q L h π).compose
    (fun _ => seqMultiKeyOPRF n (NRUnitKey q (L + 1)) (BitString (L + 1)) G)
/-- Composed all-coalition simulator for `cuckooOPRFPSISeqOPRFProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSISeqOPRFSim {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2)) :=
  composeSim (cuckooOPRFPSIProtocol g q L h π) (cuckooOPRFPSISim g q L h π I)
    (fun _ => seqMultiKeyOPRFSim n (NRUnitKey q (L + 1)) (BitString (L + 1)) G)
/-- Static oracle-round count of `cuckooOPRFPSISeqOPRFProtocol` is exactly `n` OPRF evaluations. -/
theorem oracleRounds_cuckooOPRFPSISeqOPRFSchedule (G : Type) (q L n : ℕ) :
    (Schedule.compose (fun _ => seqOPRFSchedule n (NRUnitKey q (L + 1)) (BitString (L + 1)) G)
      (cuckooOPRFPSISchedule n (NRUnitKey q (L + 1)) (BitString (L + 1)) G)).oracleRounds = n := by
  rw [oracleRounds_compose_const (c := n) _ _ (fun _ => oracleRounds_seqOPRFSchedule ..),
    oracleRounds_cuckooOPRFPSISchedule, mul_one]
/-- Schedule of `cuckooOPRFPSIGroupOTProtocol`: `n * ((L + 1) * B)` calls to `otSpec G`. -/
abbrev cuckooOPRFPSIGroupOTSchedule (G : Type) (q L B n : ℕ) : Schedule 2 (otSpec G) :=
  Schedule.compose (fun _ => fiprOPRFGroupOTSchedule G q (L + 1) B)
    (Schedule.compose (fun _ => seqOPRFSchedule n (NRUnitKey q (L + 1)) (BitString (L + 1)) G)
      (cuckooOPRFPSISchedule n (NRUnitKey q (L + 1)) (BitString (L + 1)) G))
/-- Static oracle-round count of `cuckooOPRFPSIGroupOTSchedule G q L B n` is `n * ((L + 1) * B)`. -/
theorem oracleRounds_cuckooOPRFPSIGroupOTSchedule (G : Type) (q L B n : ℕ) :
    (cuckooOPRFPSIGroupOTSchedule G q L B n).oracleRounds = n * ((L + 1) * B) := by
  unfold cuckooOPRFPSIGroupOTSchedule
  rw [oracleRounds_compose_const (c := (L + 1) * B) _ _
        (fun _ => oracleRounds_fiprOPRFGroupOTSchedule G q (L + 1) B),
      oracleRounds_compose_const (c := n) _ _ (fun _ => oracleRounds_seqOPRFSchedule ..),
      oracleRounds_cuckooOPRFPSISchedule, mul_one, mul_comm]
/-- `AllReflOracleRounds` holds for `cuckooOPRFPSIGroupOTSchedule G q L B n`. -/
theorem allReflOracleRounds_cuckooOPRFPSIGroupOTSchedule (G : Type) (q L B n : ℕ) :
    AllReflOracleRounds (cuckooOPRFPSIGroupOTSchedule G q L B n) :=
  allReflOracleRounds_compose
    (allReflOracleRounds_compose (allReflOracleRounds_cuckooOPRFPSISchedule n _ _ _)
      fun _ => allReflOracleRounds_replicate_refl
        (spec := oprfSpec (NRUnitKey q (L + 1)) (BitString (L + 1)) G) n ()
        (Function.Embedding.refl (Fin 2)) fun _ => rfl)
    fun _ => allReflOracleRounds_fiprOPRFGroupOTSchedule G q (L + 1) B
/-- `otSpec G`-hybrid bucketed cuckoo OPRF-PSI composing `n` FIPR OPRF instances. -/
@[expose] noncomputable def cuckooOPRFPSIGroupOTProtocol {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) :=
  (cuckooOPRFPSISeqOPRFProtocol g q L h π).compose (fun _ => fiprOPRFGroupOTProtocol g q (L + 1) B)
/-- Composed all-coalition simulator for `cuckooOPRFPSIGroupOTProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIGroupOTSim {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2)) :=
  composeSim (cuckooOPRFPSISeqOPRFProtocol g q L h π) (cuckooOPRFPSISeqOPRFSim g q L h π I)
    (fun _ => fiprOPRFGroupOTSim g q (L + 1) B)
/-- Lift a distinguisher against `cuckooOPRFPSIGroupOTProtocol` back to `cuckooOPRFPSIProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIGroupOTToMultiKeyDistinguisher {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIGroupOTProtocol g q L B h π) I) :
    ProtocolDistinguisher (cuckooOPRFPSIProtocol g q L h π) I :=
  composeDistinguisher (cuckooOPRFPSIProtocol g q L h π)
    (fun _ => seqMultiKeyOPRFSim n (NRUnitKey q (L + 1)) (BitString (L + 1)) G) I x
    (composeDistinguisher (cuckooOPRFPSISeqOPRFProtocol g q L h π)
      (fun _ => fiprOPRFGroupOTSim g q (L + 1) B) I x D)
/-- Exact preservation of semi-honest advantage from `cuckooOPRFPSIGroupOTProtocol` to
`cuckooOPRFPSIProtocol`. -/
theorem semiHonestAdvantage_cuckooOPRFPSIGroupOT_eq {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIGroupOTProtocol g q L B h π) I) :
    semiHonestAdvantage (cuckooOPRFPSIGroupOTProtocol g q L B h π) (otWorld G)
        psiFunctionality I (cuckooOPRFPSIGroupOTSim g q L B h π I) x D =
      semiHonestAdvantage (cuckooOPRFPSIProtocol g q L h π) (multiKeyOPRFWorld (nrUnitEval g))
        psiFunctionality I (cuckooOPRFPSISim g q L h π I) x
        (cuckooOPRFPSIGroupOTToMultiKeyDistinguisher g q L B h π I x D) :=
  (semiHonestAdvantage_compose (W₁ := oprfWorld (nrUnitEval g))
    (fun _ => perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq) psiFunctionality I _ x D).trans
    (semiHonestAdvantage_compose (W₁ := multiKeyOPRFWorld (nrUnitEval g))
      (fun _ => perfectSemiHonestPrivate_seqMultiKeyOPRF n (nrUnitEval g))
      psiFunctionality I _ x _)
/-- Plain-model fixed-group bucketed cuckoo OPRF-PSI over Naor–Pinkas `ddhOTProtocol g q`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTProtocol {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) :=
  (cuckooOPRFPSIGroupOTProtocol g q L B h π).compose (fun _ => ddhOTProtocol g q)
/-- Composed all-coalition simulator for `cuckooOPRFPSIDDHOTProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTSim {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2)) :=
  composeSim (cuckooOPRFPSIGroupOTProtocol g q L B h π) (cuckooOPRFPSIGroupOTSim g q L B h π I)
    (fun _ => ddhOTSimAll g q)
/-- Lift a distinguisher against `cuckooOPRFPSIDDHOTProtocol` back to `cuckooOPRFPSIProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTToMultiKeyDistinguisher {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIDDHOTProtocol g q L B h π) I) :
    ProtocolDistinguisher (cuckooOPRFPSIProtocol g q L h π) I :=
  cuckooOPRFPSIGroupOTToMultiKeyDistinguisher g q L B h π I x
    (composeDistinguisher (cuckooOPRFPSIGroupOTProtocol g q L B h π)
      (fun _ => ddhOTSimAll g q) I x D)
/-- **Plain-model fixed-group semi-honest security of `cuckooOPRFPSIDDHOTProtocol`** across all
four coalitions `I : Finset (Fin 2)` (`n * ((L + 1) * B)` DDH-OT rounds). -/
theorem semiHonestAdvantage_cuckooOPRFPSIDDHOT_le {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hinj : Function.Injective fun c : ZMod q => c • g)
    (hgen : ∀ y : G, ∃ c : ZMod q, c • g = y) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i) (hπ : IsCuckooPlacement h (x 1) π)
    (hy : I = {1} → Function.Injective (x 1))
    (D : ProtocolDistinguisher (cuckooOPRFPSIDDHOTProtocol g q L B h π) I) :
    let test := cuckooOPRFPSIPRFTest g q h π I x
      (cuckooOPRFPSIDDHOTToMultiKeyDistinguisher g q L B h π I x D)
    semiHonestAdvantage (cuckooOPRFPSIDDHOTProtocol g q L B h π) noOracleWorld psiFunctionality I
        (cuckooOPRFPSIDDHOTSim g q L B h π I) x D ≤
      (∑ t ∈ Finset.range n, Game.advantage
          ((PMF.uniformOfFintype (NRUnitKey q (L + 1))).bind fun key =>
            multiKeyNRHopTest g q (L + 1) n t test (nrUnitEval g key))
          ((PMF.uniformOfFintype (BitString (L + 1) → ZMod q)).bind fun R =>
            multiKeyNRHopTest g q (L + 1) n t test (fun a => R a • g))) +
      ((m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) +
      if I = {1} then ∑ j ∈ Finset.range (n * ((L + 1) * B)), ddhAdvantage q g
        (roundEnvToFixedDDHDistinguisher g q
          (fixedDDHOTRoundEnvProg g q (cuckooOPRFPSIGroupOTProtocol g q L B h π) I x D j))
      else 0 := by
  intro test
  have hcomp := semiHonestAdvantage_compose_ddhOT_refl_le g q hgen
    (cuckooOPRFPSIGroupOTProtocol g q L B h π) psiFunctionality
    (cuckooOPRFPSIGroupOTSim g q L B h π)
    (allReflOracleRounds_cuckooOPRFPSIGroupOTSchedule G q L B n) I x D
  rw [oracleRounds_cuckooOPRFPSIGroupOTSchedule,
    semiHonestAdvantage_cuckooOPRFPSIGroupOT_eq g q L B h π hg hq] at hcomp
  exact hcomp.trans (add_le_add (semiHonestAdvantage_cuckooOPRFPSI_le g q hinj h π I x hπ hy _)
    le_rfl)

end ComposedCuckooPSI

/-- **`PrimeOrderGroupFamily` fixed-group plain-model DDH security of
`cuckooOPRFPSIDDHOTProtocol`** across all four coalitions: reduces the `n`-key PRF advantage to
`n * (L + 1)` single-key Naor–Reingold DDH tuple hops via `advantage_nrUnitFn_le_sum`. -/
theorem semiHonestAdvantage_cuckooOPRFPSIDDHOT_family_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (L B : ℕ) {m n k : ℕ} (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (hB : F.order d ≤ 2 ^ B) (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (hπ : IsCuckooPlacement h (x 1) π) (hy : I = {1} → Function.Injective (x 1))
    (D : ProtocolDistinguisher
      (cuckooOPRFPSIDDHOTProtocol (F.generator d) (F.order d) L B h π) I) :
    let hop (t : ℕ) := multiKeyNRHopTest (F.generator d) (F.order d) (L + 1) n t
      (cuckooOPRFPSIPRFTest (F.generator d) (F.order d) h π I x
        (cuckooOPRFPSIDDHOTToMultiKeyDistinguisher (F.generator d) (F.order d) L B h π I x D))
    semiHonestAdvantage (cuckooOPRFPSIDDHOTProtocol (F.generator d) (F.order d) L B h π)
        noOracleWorld psiFunctionality I
        (cuckooOPRFPSIDDHOTSim (F.generator d) (F.order d) L B h π I) x D ≤
      (∑ t ∈ Finset.range n, ∑ j ∈ Finset.range (L + 1), Game.advantage
        ((F.ddhRealTupleLaw d).bind (nrFnHopDDHDistinguisher F d (L + 1) j (hop t)))
        ((F.ddhRandomTupleLaw d).bind (nrFnHopDDHDistinguisher F d (L + 1) j (hop t)))) +
      ((2 * n * (L + 1) + m * k * (x 0).card : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) +
      if I = {1} then ∑ j ∈ Finset.range (n * ((L + 1) * B)),
        ddhAdvantage (F.order d) (F.generator d) (roundEnvToFixedDDHDistinguisher
          (F.generator d) (F.order d) (fixedDDHOTRoundEnvProg (F.generator d) (F.order d)
            (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π) I x D j))
      else 0 := by
  intro hop
  refine (semiHonestAdvantage_cuckooOPRFPSIDDHOT_le (F.generator d) (F.order d) L B h π
    (F.generator_ne_zero d) hB (F.smul_generator_injective d) (F.smul_generator_surjective d)
    I x hπ hy D).trans (add_le_add ?_ le_rfl)
  have hsum : (∑ t ∈ Finset.range n,
        Game.advantage (nrUnitFnRealGame F d (L + 1) (hop t)) (nrFnIdealGame F d (L + 1) (hop t))) ≤
      (∑ t ∈ Finset.range n, ∑ j ∈ Finset.range (L + 1), Game.advantage
        ((F.ddhRealTupleLaw d).bind (nrFnHopDDHDistinguisher F d (L + 1) j (hop t)))
        ((F.ddhRandomTupleLaw d).bind (nrFnHopDDHDistinguisher F d (L + 1) j (hop t)))) +
      (n : ℝ≥0) * (2 * ((L + 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0)) := by
    refine (Finset.sum_le_sum fun t _ => advantage_nrUnitFn_le_sum F d (L + 1) (hop t)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (add_le_add hsum le_rfl).trans_eq ?_; rw [add_assoc]; congr 1; push_cast; ring

/-! ### Section 6: Unconditional End-to-End Non-Vacuity Witness -/

/-- Unconditional non-vacuity witness for `k = 2, m = 2, n = 3` via
`SimpleGraph.witnessLeftMatchingConfig` and `hasLeftPerfectMatching_witnessLeftMatchingConfig`
over `G = ZMod 5`, `q = 5`, `g = 1`, `L = 2`, `B = 3`. -/
example :
    ∃ (h : BitString 2 → SimpleGraph.KSubset 3 2) (x : (i : Fin 2) → PSIIn (BitString 2) 2 i)
      (π : Fin 2 → Fin 3),
      (fun i => h (x 1 i)) = SimpleGraph.witnessLeftMatchingConfig ∧
      IsCuckooPlacement h (x 1) π ∧ Function.Injective (x 1) ∧
      (x 0 ∩ Finset.univ.image (x 1)).card = 1 ∧ (x 0).card = 2 ∧
      (cuckooOPRFPSIGroupOTSchedule (ZMod 5) 5 2 3 3).oracleRounds = 3 * ((2 + 1) * 3) ∧
      (∀ (f : Fin 3 → Option (BitString 2) → ZMod 5),
        (cuckooFlatTags h f (x 0)).card ≤ 2 * (x 0).card ∧
        x 0 ∩ Finset.univ.image (x 1) ⊆ (cuckooBinReceiverOut π (x 1)
          (fun b => f b (cuckooTableQuery π (x 1) b)) (cuckooBinTags h f (x 0)) (x 0).card).1 ∧
        x 0 ∩ Finset.univ.image (x 1) ⊆ (cuckooFlatReceiverOut π (x 1)
          (fun b => f b (cuckooTableQuery π (x 1) b)) (cuckooFlatTags h f (x 0), (x 0).card)).1) ∧
      Game.succProbability ((PMF.uniformOfFintype (Fin 3 → BitString 3 → ZMod 5)).bind fun R =>
          PMF.pure (decide (HasCuckooBinCollision h π
            (fun b ox => R b (optionToBitString ox) • (1 : ZMod 5)) (x 0) (x 1)))) ≤
        ((2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0) ∧
      Game.succProbability ((PMF.uniformOfFintype (Fin 3 → BitString 3 → ZMod 5)).bind fun R =>
          cuckooFlatCollisionTest h π (x 0) (x 1) (fun b a => R b a • (1 : ZMod 5))) ≤
        ((2 * 2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0) ∧
      ((cuckooOPRFPSIProtocol (1 : ZMod 5) 5 2 h π).evalWith
          (multiKeyOPRFWorld (nrUnitEval (1 : ZMod 5))) x).map
          (fun r => ({0} : Finset (Fin 2)).restrict r.1) =
        ProbComp.eval (cuckooOPRFPSISim (1 : ZMod 5) 5 2 h π {0}
          (({0} : Finset (Fin 2)).restrict x) (({0} : Finset (Fin 2)).restrict (psiAnswer x))) ∧
      (PMF.uniformOfFintype (Fin 3 → BitString 3 → ZMod 5)).map (fun R =>
          let f := fun b ox => R b (optionToBitString ox) • (1 : ZMod 5)
          (⟨x 1, (), cuckooOPRFPSIReceived (K := NRUnitKey 5 3) (Q := BitString 3)
            (fun b => f b (cuckooTableQuery π (x 1) b)) (cuckooFlatTags h f (x 0), (x 0).card) 1⟩ :
            PartyView (PSIIn (BitString 2) 2) (cuckooOPRFPSICoins 3 (NRUnitKey 5 3))
              (cuckooOPRFPSISchedule 3 (NRUnitKey 5 3) (BitString 3) (ZMod 5)) 1)) =
        ProbComp.eval (cuckooReceiverSim (1 : ZMod 5) 5 2 2 3 (NRUnitKey 5 3) π (x 1)
          (psiAnswer x 1)) ∧
      ∀ (I : Finset (Fin 2))
        (D : ProtocolDistinguisher (cuckooOPRFPSIDDHOTProtocol (1 : ZMod 5) 5 2 3 h π) I),
        let T := cuckooOPRFPSIPRFTest (1 : ZMod 5) 5 h π I x
          (cuckooOPRFPSIDDHOTToMultiKeyDistinguisher (1 : ZMod 5) 5 2 3 h π I x D)
        semiHonestAdvantage (cuckooOPRFPSIDDHOTProtocol (1 : ZMod 5) 5 2 3 h π) noOracleWorld
            psiFunctionality I (cuckooOPRFPSIDDHOTSim (1 : ZMod 5) 5 2 3 h π I) x D ≤
          (∑ t ∈ Finset.range 3, Game.advantage
            ((PMF.uniformOfFintype (NRUnitKey 5 3)).bind fun k =>
              multiKeyNRHopTest (1 : ZMod 5) 5 3 3 t T (nrUnitEval (1 : ZMod 5) k))
            ((PMF.uniformOfFintype (BitString 3 → ZMod 5)).bind fun R =>
              multiKeyNRHopTest (1 : ZMod 5) 5 3 3 t T (fun a => R a • (1 : ZMod 5)))) +
          ((2 * 2 * (x 0).card : ℕ) : ℝ≥0) / (5 : ℝ≥0) +
          if I = {1} then ∑ j ∈ Finset.range (3 * ((2 + 1) * 3)), ddhAdvantage 5 (1 : ZMod 5)
            (roundEnvToFixedDDHDistinguisher (1 : ZMod 5) 5
              (fixedDDHOTRoundEnvProg (1 : ZMod 5) 5
                (cuckooOPRFPSIGroupOTProtocol (1 : ZMod 5) 5 2 3 h π) I x D j)) else 0 := by
  let y : Fin 2 → BitString 2 := fun i => if i = 0 then (fun _ => false) else (fun _ => true)
  let h : BitString 2 → SimpleGraph.KSubset 3 2 := fun a =>
    if a 0 then SimpleGraph.witnessLeftMatchingConfig 1 else SimpleGraph.witnessLeftMatchingConfig 0
  let x : (i : Fin 2) → PSIIn (BitString 2) 2 i
    | ⟨0, _⟩ => {y 0, fun j => decide (j.1 = 0)} | ⟨1, _⟩ => y
  have hcfg : (fun i => h (x 1 i)) = SimpleGraph.witnessLeftMatchingConfig := by
    funext i; fin_cases i <;> simp [x, y, h]
  obtain ⟨π, hπ⟩ : ∃ π : Fin 2 → Fin 3, IsCuckooPlacement h (x 1) π := by
    rw [exists_cuckooPlacement_iff_hasLeftPerfectMatching, hcfg]
    exact SimpleGraph.hasLeftPerfectMatching_witnessLeftMatchingConfig
  have hy : Function.Injective (x 1) := fun i₁ i₂ heq => by
    fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (have h0 := congrFun heq 0; simp [x, y] at h0)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have hg : (1 : ZMod 5) ≠ 0 := one_ne_zero
  have hinj := smul_injective_of_prime (q := 5) hg
  refine ⟨h, x, π, hcfg, hπ, hy, ?_,
    Finset.card_pair (fun heq => by have h0 := congrFun heq 0; simp [y] at h0),
    oracleRounds_cuckooOPRFPSIGroupOTSchedule (ZMod 5) 5 2 3 3,
    fun f => ⟨card_cuckooFlatTags_le h f (x 0), cuckooBin_subset_output h π f (x 0) (x 1) hπ,
      cuckooFlat_subset_output h π f (x 0) (x 1) hπ⟩,
    rfCuckooBin_collision_prob_le hinj h π (x 0) (x 1) hπ.1,
    rfCuckooFlat_collision_prob_le hinj h π (x 0) (x 1),
    cuckooOPRFPSI_senderView_eq_sim (1 : ZMod 5) 5 h π (@optionToBitString 2) _ _ x,
    rfCuckooPSI_receiverView_eq_sim (1 : ZMod 5) 5 (NRUnitKey 5 3) h π (@optionToBitString 2)
      optionToBitString_injective x hπ hy,
    fun I D => semiHonestAdvantage_cuckooOPRFPSIDDHOT_le (1 : ZMod 5) 5 2 3 h π hg (by decide)
      hinj (fun u => ⟨u, by simp⟩) I x hπ (fun _ => hy) D⟩
  have hinter : x 0 ∩ Finset.univ.image (x 1) = {y 0} := by
    ext a; simp only [x, y, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, i, hi⟩ => h1.elim id fun ha => by
      subst ha; fin_cases i <;> [have h0 := congrFun hi 0; have h1 := congrFun hi 1] <;> simp at *,
      fun ha => by subst ha; exact ⟨Or.inl rfl, 0, rfl⟩⟩
  rw [hinter, Finset.card_singleton]

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
