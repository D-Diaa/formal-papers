module

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
public import Mathlib.Data.Finset.Card

import CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Dolev–Reischuk Message Lower Bound (`Ω(t²)`) for Byzantine Agreement and Broadcast

This module formalizes the `Ω(t²)` point-to-point message complexity lower bound of
Dolev and Reischuk (*J. ACM*, 1985) for deterministic synchronous Byzantine agreement and
authenticated Byzantine broadcast in the presence of up to `t` Byzantine faults, using only
omission / silent-trace faults (no cryptographic or silence-on-false assumptions).

## Main definitions

(All declarations below live in `PaperLib.InformationTheory.Cryptography.DistributedConsensus`.)

* `silentTrace`: solo execution state of a process in a `Protocol` when every other process
  delivers a designated `silent` message.
* `silentDecision`: round-`R` decision under `silentTrace`.
* `honestMessagesSent`: total non-`silent` point-to-point messages emitted by honest processes
  in `Protocol` over `R` rounds.
* `silentTraceAuth`: solo execution state of a non-dealer process in an `AuthProtocol` when
  every other process delivers `[]`.
* `silentDecisionAuth`: round-`R` decision under `silentTraceAuth`.
* `honestAuthNonemptySends`: count of honest `(round, sender, recipient)` triples sending at
  least one `SignedChain`.
* `honestAuthMessagesSent`: total `SignedChain` transmissions by honest processes
  (`AuthProtocol.correctMessagesSent`).

## Main results

* `dolevReischuk_authBroadcast_message_lb_nontrivial`: for any `[Nontrivial V]` and
  `AuthProtocol P V S dealer` solving authenticated broadcast against `t` faults on `n ≥ t + 2`
  processes, some unforgeable adversary of size `≤ t` forces at least
  `((t + 1) / 2) * (t / 2 + 1)` non-empty honest transmissions (and signed chains).
* `dolevReischuk_authBroadcast_message_lb` and `dolevReischuk_authBroadcast_sq_lb`: Boolean
  specializations (Dolev–Reischuk 1985, Theorem 1).
* `dolevReischuk_byzantineAgreement_message_lb` and `dolevReischuk_byzantineAgreement_sq_lb`:
  Dolev–Reischuk 1985, Theorem 2 for unauthenticated `Protocol P S M` solving Byzantine
  agreement on `n ≥ t + 2` processes.
* `dolevReischuk_vs_dolevStrong_tight`: pairs the `Ω(t²)` lower bound with
  `DolevStrong.dolevStrong_correctMessagesSent_le` (`O(n²)`).

## References

* D. Dolev and R. Reischuk, *Bounds on information exchange for Byzantine agreement*, Journal of
  the ACM 32(1) (1985), 191–204, doi:10.1145/2455.214112, OpenAlex:W2077963568.
* D. Dolev and H. R. Strong, *Authenticated algorithms for Byzantine agreement*, SIAM Journal on
  Computing 12(4) (1983), 656–666, doi:10.1137/0212045, OpenAlex:W2034791526.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.DistributedConsensus

open Cslib.Distributed.Byzantine

/-! ### Arithmetic helpers -/

/-- Exact identity relating the Dolev–Reischuk product `((t + 1) / 2) * (t / 2 + 1)` to
`(t + 1) ^ 2 / 4`. -/
theorem dolevReischuk_bound_eq_sq_div_four (t : ℕ) :
    ((t + 1) / 2) * (t / 2 + 1) = (t + 1) ^ 2 / 4 := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    have hsq : (k + k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, h2, hsq]
    omega
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have hsq : (2 * k + 1 + 1) ^ 2 = 4 * ((k + 1) * (k + 1)) := by ring
    rw [h1, h2, hsq]
    omega

private lemma exists_subset_majority_bool {P : Type*}
    (U : Finset P) (f : P → Bool) {t : ℕ} (hU : t + 1 ≤ U.card) :
    ∃ (v_bad : Bool) (A : Finset P),
      A ⊆ U ∧ A.card = (t + 1) / 2 ∧ ∀ a ∈ A, f a = v_bad := by
  classical
  let Utrue := U.filter fun a => f a = true
  let Ufalse := U.filter fun a => f a = false
  have hpart : Utrue.card + Ufalse.card = U.card := by
    simpa [Utrue, Ufalse] using
      Finset.card_filter_add_card_filter_not (s := U) (p := fun a => f a = true)
  by_cases h : (t + 1) / 2 ≤ Utrue.card
  · obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq h
    refine ⟨true, A, hAU.trans (Finset.filter_subset _ _), hcard, ?_⟩
    intro a ha
    exact (Finset.mem_filter.1 (hAU ha)).2
  · have hfalse : (t + 1) / 2 ≤ Ufalse.card := by omega
    obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq hfalse
    refine ⟨false, A, hAU.trans (Finset.filter_subset _ _), hcard, ?_⟩
    intro a ha
    exact (Finset.mem_filter.1 (hAU ha)).2

/-! ### Silent traces and message counting -/

section SilentAndCounting

variable {P S M : Type*} [DecidableEq P]

/-- Solo execution state of process `a` in `π` on input `input` when every other process `src ≠ a`
delivers `silent` in every round. Self-messages (`src = a`) are still delivered faithfully. -/
@[expose] def silentTrace (π : Protocol P S M) (silent : M) (a : P) (input : Bool) : ℕ → S
  | 0 => π.init a input
  | r + 1 => π.update r a (silentTrace π silent a input r)
      (fun src => if src = a then π.send r a (silentTrace π silent a input r) a else silent)

/-- Decision of process `a` after `R` rounds under `silentTrace`. -/
@[expose] def silentDecision (π : Protocol P S M) (silent : M) (a : P) (input : Bool)
    (R : ℕ) : Bool :=
  π.output a (silentTrace π silent a input R)

/-- Total non-`silent` point-to-point messages sent by honest processes `j ∉ F` over the first `R`
rounds of a `Protocol` execution. -/
@[expose] noncomputable def honestMessagesSent [Fintype P] (π : Protocol P S M) (silent : M)
    (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) (R : ℕ) : ℕ :=
  open Classical in
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ,
    if π.send r j (π.state F adv x r j) i = silent then 0 else 1

/-- Solo execution state of a non-dealer process `a` in `AuthProtocol` when every other process
`src ≠ a` delivers `[]` (no signed chains) in every round. -/
@[expose] def silentTraceAuth {V : Type*} {dealer : P}
    (π : AuthProtocol P V S dealer) (a : P) : ℕ → S
  | 0 => π.initOther a
  | r + 1 => π.update r a (silentTraceAuth π a r)
      (fun src => if src = a then π.send r a (silentTraceAuth π a r) a else [])

/-- Decision of non-dealer process `a` after `R` rounds under `silentTraceAuth`. -/
@[expose] def silentDecisionAuth {V : Type*} {dealer : P}
    (π : AuthProtocol P V S dealer) (a : P) (R : ℕ) : V :=
  π.output a (silentTraceAuth π a R)

/-- Total `(round, sender, recipient)` triples with `round < R` and honest `sender ∉ F` in which
at least one signed chain is emitted (`send ... ≠ []`). -/
@[expose] def honestAuthNonemptySends {V : Type*} {dealer : P} [Fintype P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ,
    if (π.send r j (π.state F adv input r j) i).isEmpty then 0 else 1

/-- Total signed chains emitted by honest processes over the first `R` rounds, matching
`AuthProtocol.correctMessagesSent`. -/
abbrev honestAuthMessagesSent {V : Type*} {dealer : P} [Fintype P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) : ℕ :=
  π.correctMessagesSent F adv input R

/-- Every non-empty list emission contributes at most its length to `correctMessagesSent`. -/
theorem honestAuthNonemptySends_le_correctMessagesSent {V : Type*} {dealer : P} [Fintype P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    honestAuthNonemptySends π F adv input R ≤ π.correctMessagesSent F adv input R := by
  unfold honestAuthNonemptySends AuthProtocol.correctMessagesSent
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun i _ => ?_
  cases h : π.send r j (π.state F adv input r j) i <;> simp

end SilentAndCounting

/-! ### Dolev–Reischuk Theorem 1: Authenticated Broadcast `Ω(t²)` Lower Bound -/

section AuthBroadcastLB

variable {P V S : Type*} [Fintype P] [DecidableEq P] {dealer : P}

omit [Fintype P] in
private lemma state_erase_eq_silentTraceAuth (π : AuthProtocol P V S dealer)
    (U : Finset P) (hU : ∀ p, p ∈ U) {j : P} (hj : j ≠ dealer) (input₀ : V) :
    ∀ r, π.state (U.erase j) (fun _ _ _ => []) input₀ r j = silentTraceAuth π j r
  | 0 => by simp [AuthProtocol.state, silentTraceAuth, hj]
  | r + 1 => by
    simp only [AuthProtocol.state, silentTraceAuth]
    congr 1
    · exact state_erase_eq_silentTraceAuth π U hU hj input₀ r
    · funext src
      by_cases hsrc : src = j
      · rw [hsrc]
        simp [AuthProtocol.selectMsg, state_erase_eq_silentTraceAuth π U hU hj input₀ r]
      · simp [AuthProtocol.selectMsg, hsrc, hU src]

omit [Fintype P] in
private lemma silentTraceAuth_signers_eq (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    [Nonempty V] (U : Finset P) (hU : ∀ p, p ∈ U) {j : P} (hj : j ≠ dealer) :
    ∀ (r : ℕ) (dst : P) (c : SignedChain P V),
      c ∈ π.send r j (silentTraceAuth π j r) dst → ∀ k ∈ c.signers, k = j := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro dst c hc k hk
    by_contra hkj
    let v₀ : V := Classical.arbitrary V
    have hc' : c ∈ π.send r j (π.state (U.erase j) (fun _ _ _ => []) v₀ r j) dst := by
      rwa [state_erase_eq_silentTraceAuth π U hU hj v₀ r]
    obtain ⟨r', hr', src, c₀, hc₀, -, hk₀⟩ :=
      hws (U.erase j) (fun _ _ _ => []) v₀ r j dst c hc' k hk hkj
    by_cases hsrc : src = j
    · rw [hsrc] at hc₀
      have hc₀' : c₀ ∈ π.send r' j (silentTraceAuth π j r') j := by
        simpa [AuthProtocol.receivedAt, AuthProtocol.selectMsg,
          state_erase_eq_silentTraceAuth π U hU hj v₀ r'] using hc₀
      exact hkj (ih r' hr' j c₀ hc₀' k hk₀)
    · simp [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hsrc, hU src] at hc₀

omit [Fintype P] in
private lemma e1_receivedAt_provenance (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    [Nonempty V] (U : Finset P) (hU : ∀ p, p ∈ U)
    {A : Finset P} (hAd : dealer ∉ A) (v_in : V) :
    let adv₁ : ℕ → P → P → List (SignedChain P V) :=
      fun r p i => π.send r p (silentTraceAuth π p r) i
    ∀ (r : ℕ) (src dst : P) (c : SignedChain P V),
      c ∈ π.receivedAt A adv₁ v_in r src dst → ∀ k ∈ c.signers,
        (k ∈ A ∧ ∃ r' ≤ r, ∃ dst' : P,
          ∃ c' ∈ π.send r' k (silentTraceAuth π k r') dst',
            c'.value = c.value ∧ k ∈ c'.signers) ∨
        (k ∉ A ∧ ∃ r' ≤ r, ∃ dst' : P,
          ∃ c' ∈ π.send r' k (π.state A adv₁ v_in r' k) dst',
            c'.value = c.value ∧ k ∈ c'.signers) := by
  intro adv₁ r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro src dst c hrec k hk
    unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hrec
    split_ifs at hrec with hsrc
    · have hsd : src ≠ dealer := fun heq => hAd (heq ▸ hsrc)
      have hkj := silentTraceAuth_signers_eq π hws U hU hsd r dst c hrec k hk
      subst hkj
      exact Or.inl ⟨hsrc, r, le_rfl, dst, c, hrec, rfl, hk⟩
    · by_cases hksrc : k = src
      · subst hksrc
        exact Or.inr ⟨hsrc, r, le_rfl, dst, c, hrec, rfl, hk⟩
      · obtain ⟨r₁, hr₁, src₁, c₀, hc₀, hval, hk₀⟩ :=
          hws A adv₁ v_in r src dst c hrec k hk hksrc
        rcases ih r₁ hr₁ src₁ src c₀ hc₀ k hk₀ with
          ⟨hkA, r', hr'1, dst', c', hc', hval', hk'⟩ |
          ⟨hkA, r', hr'1, dst', c', hc', hval', hk'⟩
        · exact Or.inl ⟨hkA, r', hr'1.trans hr₁.le, dst', c', hc', hval'.trans hval, hk'⟩
        · exact Or.inr ⟨hkA, r', hr'1.trans hr₁.le, dst', c', hc', hval'.trans hval, hk'⟩

/-- **Dolev–Reischuk Message Lower Bound (Authenticated Broadcast, Nontrivial Value Domain)**:
for any `AuthProtocol` over `[Nontrivial V]` solving authenticated broadcast against `t` faults in
`R` rounds on `n ≥ t + 2` processes, there exist a faulty set `F` (`F.card ≤ t`), an
unforgeable omission/silent-trace adversary `adv`, and a dealer input `v` such that honest
processes perform at least `((t + 1) / 2) * (t / 2 + 1)` non-empty send events (and therefore
emit at least as many `SignedChain`s). -/
theorem dolevReischuk_authBroadcast_message_lb_nontrivial [Nontrivial V]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ honestAuthNonemptySends π F adv v R ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ π.correctMessagesSent F adv v R := by
  obtain ⟨v₀, v₁, hv_ne⟩ := exists_pair_ne V
  have : Nonempty V := ⟨v₀⟩
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨∅, fun _ _ _ => [], v₀, by simp, fun r j hj => by simp at hj, by simp, by simp⟩
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  let U : Finset P := Finset.univ.erase dealer
  have hU_card : t + 1 ≤ U.card := by
    have hcard : U.card = Fintype.card P - 1 := by
      simp [U, Finset.card_erase_of_mem (Finset.mem_univ dealer)]
    omega
  let testFn : P → Bool := open Classical in fun a => decide (silentDecisionAuth π a R = v₀)
  obtain ⟨b_bad, A, hAU, hA_card, hA_prop⟩ := exists_subset_majority_bool U testFn hU_card
  have hAd : dealer ∉ A := fun h => (Finset.mem_erase.1 (hAU h)).1 rfl
  have hA_pos : 1 ≤ A.card := by omega
  have hA_le : A.card ≤ t := by omega
  let v_in : V := if b_bad then v₁ else v₀
  let adv₁ : ℕ → P → P → List (SignedChain P V) :=
    fun r p i => π.send r p (silentTraceAuth π p r) i
  have hunf₁ : π.Unforgeable A v_in adv₁ := by
    intro r j hj i c hc k hk hkA
    have hjd : j ≠ dealer := fun heq => hAd (heq ▸ hj)
    have hkj := silentTraceAuth_signers_eq π hsol.wellSigned Finset.univ Finset.mem_univ
      hjd r i c hc k hk
    exact absurd (hkj ▸ hj) hkA
  suffices hne_sends : ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ honestAuthNonemptySends π F adv v R by
    obtain ⟨F, adv, v, hF, hunf, hne⟩ := hne_sends
    exact ⟨F, adv, v, hF, hunf, hne,
      hne.trans (honestAuthNonemptySends_le_correctMessagesSent π F adv v R)⟩
  by_contra hlt
  push Not at hlt
  have hmsg_lt : honestAuthNonemptySends π A adv₁ v_in R < A.card * (t - A.card + 1) := by
    have h1 := hlt A adv₁ v_in hA_le hunf₁
    have hprod : ((t + 1) / 2) * (t / 2 + 1) = A.card * (t - A.card + 1) := by
      rw [hA_card]
      congr 1
      omega
    exact hprod ▸ h1
  let H : Finset P := Finset.univ \ A
  let S_of : P → Finset P := fun a =>
    H.filter fun j => ∃ r ∈ Finset.range R, ¬ (π.send r j (π.state A adv₁ v_in r j) a).isEmpty
  have hsum_S : ∑ a ∈ A, (S_of a).card ≤ honestAuthNonemptySends π A adv₁ v_in R := by
    have hstep : ∀ a ∈ A, (S_of a).card ≤
        ∑ j ∈ H, ∑ r ∈ Finset.range R,
          if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 := by
      intro a _
      calc (S_of a).card
          = ∑ _j ∈ S_of a, 1 := by simp
        _ ≤ ∑ j ∈ H, ∑ r ∈ Finset.range R,
              if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · obtain ⟨r, hrR, hrne⟩ := hj
              have hle : 1 ≤ ∑ r ∈ Finset.range R,
                  if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 := by
                calc 1 = if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 := by
                      simp [hrne]
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun r =>
                        if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1)
                      (fun _ _ => Nat.zero_le _) hrR
              exact hle
            · exact Nat.zero_le _
    calc ∑ a ∈ A, (S_of a).card
        ≤ ∑ a ∈ A, ∑ j ∈ H, ∑ r ∈ Finset.range R,
            if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 :=
          Finset.sum_le_sum hstep
      _ = ∑ j ∈ H, ∑ r ∈ Finset.range R, ∑ a ∈ A,
            if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ a ∈ A,
            if (π.send r j (π.state A adv₁ v_in r j) a).isEmpty then 0 else 1 :=
          Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ i ∈ Finset.univ,
            if (π.send r j (π.state A adv₁ v_in r j) i).isEmpty then 0 else 1 := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ =>
            Nat.zero_le _
      _ = honestAuthNonemptySends π A adv₁ v_in R := rfl
  have hsum_lt : ∑ a ∈ A, (S_of a).card < ∑ _a ∈ A, (t - A.card + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
    exact lt_of_le_of_lt hsum_S hmsg_lt
  obtain ⟨a_star, ha_star, ha_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have ha_star_d : a_star ≠ dealer := fun heq => hAd (heq ▸ ha_star)
  have hS_card : (S_of a_star).card ≤ t - A.card := by omega
  let F₂ : Finset P := insert dealer ((A.erase a_star) ∪ S_of a_star)
  have hF₂_card : F₂.card ≤ t := by
    calc F₂.card
        ≤ ((A.erase a_star) ∪ S_of a_star).card + 1 := Finset.card_insert_le _ _
      _ ≤ (A.erase a_star).card + (S_of a_star).card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (A.card - 1) + (t - A.card) + 1 := by
          rw [Finset.card_erase_of_mem ha_star]
          omega
      _ = t := by omega
  have ha_star_not_F₂ : a_star ∉ F₂ := by
    intro hmem
    rcases Finset.mem_insert.1 hmem with h1 | h1
    · exact ha_star_d h1
    · rcases Finset.mem_union.1 h1 with h2 | h2
      · exact (Finset.mem_erase.1 h2).1 rfl
      · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 ha_star
  let adv₂ : ℕ → P → P → List (SignedChain P V) := fun r j i =>
    if r < R then
      if i = a_star then []
      else if j ∈ A.erase a_star then adv₁ r j i
      else π.send r j (π.state A adv₁ v_in r j) i
    else []
  have hsim : ∀ r ≤ R,
      π.state F₂ adv₂ v_in r a_star = silentTraceAuth π a_star r ∧
      ∀ i ∉ F₂, i ≠ a_star → π.state F₂ adv₂ v_in r i = π.state A adv₁ v_in r i := by
    intro r hrR
    induction r with
    | zero =>
      refine ⟨?_, fun i hiF hi_a => ?_⟩
      · simp [AuthProtocol.state, silentTraceAuth, ha_star_d]
      · have hi_d : i ≠ dealer := fun heq => hiF (heq ▸ Finset.mem_insert_self _ _)
        simp [AuthProtocol.state, hi_d]
    | succ r ih =>
      obtain ⟨ih_a, ih_rest⟩ := ih (Nat.le_of_succ_le hrR)
      have hr_lt : r < R := hrR
      refine ⟨?_, fun i hiF hi_a => ?_⟩
      · simp only [AuthProtocol.state, silentTraceAuth]
        rw [ih_a]
        congr 1
        funext src
        unfold AuthProtocol.selectMsg
        by_cases hsrc_a : src = a_star
        · subst hsrc_a
          simp [ha_star_not_F₂, ih_a]
        · by_cases hsrc_F : src ∈ F₂
          · simp [hsrc_F, adv₂, hr_lt, hsrc_a]
          · have hsrc_not_A : src ∉ A := fun hsrcA =>
              hsrc_F (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, hsrcA⟩)))
            have hsrc_not_S : src ∉ S_of a_star := fun h =>
              hsrc_F (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
            have hsend_nil : π.send r src (π.state A adv₁ v_in r src) a_star = [] := by
              by_contra hne
              apply hsrc_not_S
              refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hsrc_not_A⟩,
                r, Finset.mem_range.2 hr_lt, ?_⟩
              simp [hne]
            simp [hsrc_F, hsrc_a, ih_rest src hsrc_F hsrc_a, hsend_nil]
      · have hi_not_A : i ∉ A := by
          intro hiA
          exact hiF (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hi_a, hiA⟩)))
        simp only [AuthProtocol.state]
        congr 1
        · exact ih_rest i hiF hi_a
        · funext src
          unfold AuthProtocol.selectMsg
          by_cases hsrc_a : src = a_star
          · subst hsrc_a
            simp [ha_star_not_F₂, ha_star, ih_a, adv₁]
          · by_cases hsrc_F : src ∈ F₂
            · by_cases hsrc_erase : src ∈ A.erase a_star
              · have hsrc_A : src ∈ A := (Finset.mem_erase.1 hsrc_erase).2
                simp only [hsrc_F, hsrc_A, ↓reduceIte, adv₂, hr_lt, hi_a, hsrc_erase]
              · have hsrc_not_A : src ∉ A := fun h =>
                  hsrc_erase (Finset.mem_erase.2 ⟨hsrc_a, h⟩)
                simp only [hsrc_F, hsrc_not_A, ↓reduceIte, adv₂, hr_lt, hi_a, hsrc_erase]
            · have hsrc_not_A : src ∉ A := fun h =>
                hsrc_F (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, h⟩)))
              simp [hsrc_F, hsrc_not_A, ih_rest src hsrc_F hsrc_a]
  have hunf₂ : π.Unforgeable F₂ v_in adv₂ := by
    intro r j hjF i c hc k hk hkF
    dsimp only [adv₂] at hc
    split_ifs at hc with hrR hia hjer
    · simp at hc
    · have hjA : j ∈ A := (Finset.mem_erase.1 hjer).2
      have hjd : j ≠ dealer := fun heq => hAd (heq ▸ hjA)
      have hkj := silentTraceAuth_signers_eq π hsol.wellSigned Finset.univ Finset.mem_univ
        hjd r i c hc k hk
      exact absurd (hkj ▸ hjF) hkF
    · have hj_not_A : j ∉ A := fun hjA => by
        by_cases hja : j = a_star
        · exact ha_star_not_F₂ (hja ▸ hjF)
        · exact hjer (Finset.mem_erase.2 ⟨hja, hjA⟩)
      have hkj : k ≠ j := fun heq => hkF (heq ▸ hjF)
      obtain ⟨r₁, hr₁, src, c₀, hc₀, hval₀, hk₀⟩ :=
        hsol.wellSigned A adv₁ v_in r j i c hc k hk hkj
      rcases e1_receivedAt_provenance π hsol.wellSigned Finset.univ Finset.mem_univ
          hAd v_in r₁ src j c₀ hc₀ k hk₀ with
        ⟨hkA, r', hr'1, dst', c', hc', hval', hk'⟩ |
        ⟨hkA, r', hr'1, dst', c', hc', hval', hk'⟩
      · have hka : k = a_star := by
          by_contra hne
          exact hkF (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hkA⟩)))
        subst hka
        have hr'R : r' ≤ R := by omega
        refine ⟨r', by omega, dst', c', ?_, hval'.trans hval₀, hk'⟩
        simpa only [(hsim r' hr'R).1] using hc'
      · have hka : k ≠ a_star := fun heq => hkA (heq ▸ ha_star)
        have hr'R : r' ≤ R := by omega
        refine ⟨r', by omega, dst', c', ?_, hval'.trans hval₀, hk'⟩
        simpa only [(hsim r' hr'R).2 k hkF hka] using hc'
    · simp at hc
  have hcompl_ne : (Finset.univ \ insert a_star F₂).Nonempty := by
    have hins : (insert a_star F₂).card ≤ t + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hF₂_card 1)
    have hlt_n : (insert a_star F₂).card < (Finset.univ : Finset P).card := by
      rw [Finset.card_univ]
      omega
    exact Finset.card_pos.1 (by finset_card)
  obtain ⟨h, hh⟩ := hcompl_ne
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh
  obtain ⟨-, hha, hhF₂⟩ := hh
  have hhA : h ∉ A := fun hhA' =>
    hhF₂ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hha, hhA'⟩)))
  have hval_h : π.decision A adv₁ v_in R h = v_in :=
    hsol.validity A hA_le hAd adv₁ v_in hunf₁ h hhA
  have hagree : π.decision F₂ adv₂ v_in R h = π.decision F₂ adv₂ v_in R a_star :=
    hsol.agreement F₂ hF₂_card adv₂ v_in hunf₂ h hhF₂ a_star ha_star_not_F₂
  have hdec_h : π.decision F₂ adv₂ v_in R h = v_in := by
    unfold AuthProtocol.decision
    rw [(hsim R le_rfl).2 h hhF₂ hha]
    exact hval_h
  have hdec_a : π.decision F₂ adv₂ v_in R a_star = silentDecisionAuth π a_star R := by
    unfold AuthProtocol.decision silentDecisionAuth
    rw [(hsim R le_rfl).1]
  have h_eq : v_in = silentDecisionAuth π a_star R := hdec_h.symm.trans (hagree.trans hdec_a)
  have ha_test : testFn a_star = b_bad := hA_prop a_star ha_star
  cases hb : b_bad
  · dsimp only [v_in] at h_eq
    rw [hb] at h_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at h_eq
    dsimp only [testFn] at ha_test
    rw [hb] at ha_test
    simp only [decide_eq_false_iff_not] at ha_test
    exact ha_test h_eq.symm
  · dsimp only [v_in] at h_eq
    rw [hb] at h_eq
    simp only [↓reduceIte] at h_eq
    dsimp only [testFn] at ha_test
    rw [hb] at ha_test
    simp only [decide_eq_true_eq] at ha_test
    exact hv_ne (h_eq.trans ha_test).symm

/-- **Dolev–Reischuk Theorem 1 (Authenticated Broadcast `Ω(t²)` Message Lower Bound)**
([Dolev and Reischuk 1985][DolevReischuk1985], Theorem 1): for any `AuthProtocol P Bool S dealer`
solving Boolean authenticated broadcast against up to `t` faults in `R` rounds on `n ≥ t + 2`
processes, there exist a faulty coalition `F` (`F.card ≤ t`), an unforgeable omission/silent-trace
adversary `adv`, and a dealer input `v : Bool` forcing at least `((t + 1) / 2) * (t / 2 + 1)`
signed chains from honest processes. -/
theorem dolevReischuk_authBroadcast_message_lb (π : AuthProtocol P Bool S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P Bool)) (v : Bool),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ honestAuthMessagesSent π F adv v R := by
  obtain ⟨F, adv, v, hF, hunf, _, hmsg⟩ :=
    dolevReischuk_authBroadcast_message_lb_nontrivial π hsol ht
  exact ⟨F, adv, v, hF, hunf, hmsg⟩

/-- Quadratic `(t + 1) ^ 2 / 4` form of `dolevReischuk_authBroadcast_message_lb`. -/
theorem dolevReischuk_authBroadcast_sq_lb (π : AuthProtocol P Bool S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P Bool)) (v : Bool),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ honestAuthMessagesSent π F adv v R := by
  obtain ⟨F, adv, v, hF, hunf, hmsg⟩ := dolevReischuk_authBroadcast_message_lb π hsol ht
  exact ⟨F, adv, v, hF, hunf, (dolevReischuk_bound_eq_sq_div_four t).symm ▸ hmsg⟩

end AuthBroadcastLB

/-! ### Dolev–Reischuk Theorem 2: Byzantine Agreement `Ω(t²)` Lower Bound -/

section ByzantineAgreementLB

variable {P S M : Type*} [Fintype P] [DecidableEq P]

/-- **Dolev–Reischuk Theorem 2 (Byzantine Agreement `Ω(t²)` Message Lower Bound)**
([Dolev and Reischuk 1985][DolevReischuk1985], Theorem 2): for any `Protocol P S M` solving
Byzantine agreement against up to `t` faults in `R` rounds on `n ≥ t + 2` processes, and any
designated `silent : M` message, there exist a faulty coalition `F` (`F.card ≤ t`), an
omission/silent-trace adversary `adv`, and an input profile `x` forcing honest processes to emit
at least `((t + 1) / 2) * (t / 2 + 1)` non-`silent` point-to-point messages. -/
theorem dolevReischuk_byzantineAgreement_message_lb (π : Protocol P S M) (silent : M) {t R : ℕ}
    (hsol : π.SolvesByzantineAgreement t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool),
      F.card ≤ t ∧ ((t + 1) / 2) * (t / 2 + 1) ≤ honestMessagesSent π silent F adv x R := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨∅, fun _ _ _ => silent, fun _ => false, by simp, by simp⟩
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have hU_card : t + 1 ≤ (Finset.univ : Finset P).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨v_bad, A, _, hA_card, hA_prop⟩ := exists_subset_majority_bool
    (Finset.univ : Finset P) (fun a => silentDecision π silent a false R) hU_card
  have hA_pos : 1 ≤ A.card := by omega
  have hA_le : A.card ≤ t := by omega
  let adv₁ : ℕ → P → P → M := fun r p i => π.send r p (silentTrace π silent p false r) i
  let x₁ : P → Bool := fun _ => !v_bad
  by_contra hlt
  push Not at hlt
  have hmsg_lt : honestMessagesSent π silent A adv₁ x₁ R < A.card * (t - A.card + 1) := by
    have h1 := hlt A adv₁ x₁ hA_le
    have hprod : ((t + 1) / 2) * (t / 2 + 1) = A.card * (t - A.card + 1) := by
      rw [hA_card]
      congr 1
      omega
    exact hprod ▸ h1
  let H : Finset P := Finset.univ \ A
  open Classical in
  let S_of : P → Finset P := fun a =>
    H.filter fun j => ∃ r ∈ Finset.range R, π.send r j (π.state A adv₁ x₁ r j) a ≠ silent
  have hsum_S : ∑ a ∈ A, (S_of a).card ≤ honestMessagesSent π silent A adv₁ x₁ R := by
    open Classical in
    have hstep : ∀ a ∈ A, (S_of a).card ≤
        ∑ j ∈ H, ∑ r ∈ Finset.range R,
          if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1 := by
      intro a _
      calc (S_of a).card
          = ∑ _j ∈ S_of a, 1 := by simp
        _ ≤ ∑ j ∈ H, ∑ r ∈ Finset.range R,
              if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1 := by
            dsimp only [S_of]
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · obtain ⟨r, hrR, hrne⟩ := hj
              calc 1 = if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1 := by
                      simp [hrne]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun r => if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1)
                    (fun _ _ => Nat.zero_le _) hrR
            · exact Nat.zero_le _
    calc ∑ a ∈ A, (S_of a).card
        ≤ ∑ a ∈ A, ∑ j ∈ H, ∑ r ∈ Finset.range R,
            if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1 :=
          Finset.sum_le_sum hstep
      _ = ∑ j ∈ H, ∑ r ∈ Finset.range R, ∑ a ∈ A,
            if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ a ∈ A,
            if π.send r j (π.state A adv₁ x₁ r j) a = silent then 0 else 1 :=
          Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ i ∈ Finset.univ,
            if π.send r j (π.state A adv₁ x₁ r j) i = silent then 0 else 1 := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ =>
            Nat.zero_le _
      _ = honestMessagesSent π silent A adv₁ x₁ R := by
          simp only [honestMessagesSent, H]
  have hsum_lt : ∑ a ∈ A, (S_of a).card < ∑ _a ∈ A, (t - A.card + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
    exact lt_of_le_of_lt hsum_S hmsg_lt
  obtain ⟨a_star, ha_star, ha_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hS_card : (S_of a_star).card ≤ t - A.card := by omega
  let F₂ : Finset P := (A.erase a_star) ∪ S_of a_star
  have hF₂_card : F₂.card ≤ t := by
    calc F₂.card
        ≤ (A.erase a_star).card + (S_of a_star).card := Finset.card_union_le _ _
      _ ≤ (A.card - 1) + (t - A.card) := by
          rw [Finset.card_erase_of_mem ha_star]
          omega
      _ ≤ t := by omega
  have ha_star_not_F₂ : a_star ∉ F₂ := by
    intro hmem
    rcases Finset.mem_union.1 hmem with h1 | h1
    · exact (Finset.mem_erase.1 h1).1 rfl
    · dsimp only [S_of] at h1
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 ha_star
  let x₂ : P → Bool := fun i => if i = a_star then false else !v_bad
  let adv₂ : ℕ → P → P → M := fun r j i =>
    if i = a_star then silent
    else if j ∈ A.erase a_star then adv₁ r j i
    else π.send r j (π.state A adv₁ x₁ r j) i
  have hsim : ∀ r ≤ R,
      π.state F₂ adv₂ x₂ r a_star = silentTrace π silent a_star false r ∧
      ∀ i ∉ F₂, i ≠ a_star → π.state F₂ adv₂ x₂ r i = π.state A adv₁ x₁ r i := by
    intro r hrR
    induction r with
    | zero =>
      refine ⟨by simp [Protocol.state, silentTrace, x₂], fun i _ hi_a => ?_⟩
      simp [Protocol.state, x₂, x₁, hi_a]
    | succ r ih =>
      obtain ⟨ih_a, ih_rest⟩ := ih (Nat.le_of_succ_le hrR)
      have hr_lt : r < R := hrR
      refine ⟨?_, fun i hiF hi_a => ?_⟩
      · simp only [Protocol.state, silentTrace]
        rw [ih_a]
        congr 1
        funext src
        by_cases hsrc_a : src = a_star
        · subst hsrc_a
          simp [ha_star_not_F₂, ih_a]
        · by_cases hsrc_F : src ∈ F₂
          · simp [hsrc_F, adv₂, hsrc_a]
          · have hsrc_not_A : src ∉ A := fun h =>
              hsrc_F (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, h⟩))
            have hsrc_not_S : src ∉ S_of a_star := fun h =>
              hsrc_F (Finset.mem_union_right _ h)
            have hsend_silent : π.send r src (π.state A adv₁ x₁ r src) a_star = silent := by
              by_contra hne
              apply hsrc_not_S
              refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hsrc_not_A⟩,
                r, Finset.mem_range.2 hr_lt, hne⟩
            simp [hsrc_F, hsrc_a, ih_rest src hsrc_F hsrc_a, hsend_silent]
      · simp only [Protocol.state]
        congr 1
        · exact ih_rest i hiF hi_a
        · funext src
          by_cases hsrc_a : src = a_star
          · subst hsrc_a
            simp [ha_star_not_F₂, ha_star, ih_a, adv₁]
          · by_cases hsrc_F : src ∈ F₂
            · by_cases hsrc_erase : src ∈ A.erase a_star
              · have hsrc_A : src ∈ A := (Finset.mem_erase.1 hsrc_erase).2
                simp only [hsrc_F, hsrc_A, ↓reduceIte, adv₂, hi_a, hsrc_erase]
              · have hsrc_not_A : src ∉ A := fun h =>
                  hsrc_erase (Finset.mem_erase.2 ⟨hsrc_a, h⟩)
                simp only [hsrc_F, hsrc_not_A, ↓reduceIte, adv₂, hi_a, hsrc_erase]
            · have hsrc_not_A : src ∉ A := fun h =>
                hsrc_F (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, h⟩))
              simp [hsrc_F, hsrc_not_A, ih_rest src hsrc_F hsrc_a]
  have hcompl_ne : (Finset.univ \ insert a_star F₂).Nonempty := by
    have hins : (insert a_star F₂).card ≤ t + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hF₂_card 1)
    have hlt_n : (insert a_star F₂).card < (Finset.univ : Finset P).card := by
      rw [Finset.card_univ]
      omega
    exact Finset.card_pos.1 (by finset_card)
  obtain ⟨h, hh⟩ := hcompl_ne
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh
  obtain ⟨-, hha, hhF₂⟩ := hh
  have hhA : h ∉ A := fun hhA' =>
    hhF₂ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hha, hhA'⟩))
  have hval_h : π.decision A adv₁ x₁ R h = !v_bad :=
    hsol.validity A hA_le adv₁ x₁ (!v_bad) (fun _ _ => rfl) h hhA
  have hagree : π.decision F₂ adv₂ x₂ R h = π.decision F₂ adv₂ x₂ R a_star :=
    hsol.agreement F₂ hF₂_card adv₂ x₂ h hhF₂ a_star ha_star_not_F₂
  have hdec_h : π.decision F₂ adv₂ x₂ R h = !v_bad := by
    unfold Protocol.decision
    rw [(hsim R le_rfl).2 h hhF₂ hha]
    exact hval_h
  have hdec_a : π.decision F₂ adv₂ x₂ R a_star = silentDecision π silent a_star false R := by
    unfold Protocol.decision silentDecision
    rw [(hsim R le_rfl).1]
  have h_eq : (!v_bad) = v_bad :=
    hdec_h.symm.trans (hagree.trans (hdec_a.trans (hA_prop a_star ha_star)))
  cases v_bad <;> simp at h_eq

/-- Quadratic `(t + 1) ^ 2 / 4` form of `dolevReischuk_byzantineAgreement_message_lb`. -/
theorem dolevReischuk_byzantineAgreement_sq_lb (π : Protocol P S M) (silent : M) {t R : ℕ}
    (hsol : π.SolvesByzantineAgreement t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool),
      F.card ≤ t ∧ (t + 1) ^ 2 / 4 ≤ honestMessagesSent π silent F adv x R := by
  obtain ⟨F, adv, x, hF, hmsg⟩ := dolevReischuk_byzantineAgreement_message_lb π silent hsol ht
  exact ⟨F, adv, x, hF, (dolevReischuk_bound_eq_sq_div_four t).symm ▸ hmsg⟩

end ByzantineAgreementLB

/-! ### Tightness vs. Dolev–Strong and Non-Vacuity Witnesses -/

section TightnessAndWitnesses

/-- **Dolev–Reischuk vs. Dolev–Strong tightness**: for `R ≥ t + 1` and `n ≥ t + 2`, the
Dolev–Strong authenticated broadcast protocol simultaneously satisfies the `Ω(t²)` lower bound
`((t + 1) / 2) * (t / 2 + 1)` and the `O(n²)` upper bound `2 * (n - F.card) * (n - 1)` on the
same execution `(F, adv, v)`. -/
theorem dolevReischuk_vs_dolevStrong_tight {P : Type*} [Fintype P] [LinearOrder P]
    (dealer : P) (v₀ : Bool) {t R : ℕ} (hR : t + 1 ≤ R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P Bool)) (v : Bool),
      F.card ≤ t ∧ (dolevStrong P Bool dealer v₀ t).Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤
          (dolevStrong P Bool dealer v₀ t).correctMessagesSent F adv v R ∧
        (dolevStrong P Bool dealer v₀ t).correctMessagesSent F adv v R ≤
          2 * (Fintype.card P - F.card) * (Fintype.card P - 1) := by
  have hsol := dolevStrong_solvesAuthenticatedBroadcast (P := P) (V := Bool) dealer v₀ t hR
  obtain ⟨F, adv, v, hF, hunf, hlb⟩ := dolevReischuk_authBroadcast_message_lb _ hsol ht
  exact ⟨F, adv, v, hF, hunf, hlb, dolevStrong_correctMessagesSent_le dealer v₀ t F adv v R⟩

/-- Non-vacuity witness (`n = 6, t = 4, R = 5`): forces at least `((4 + 1) / 2) * (4 / 2 + 1) = 6`
honest signed-chain messages (and `(4 + 1) ^ 2 / 4 = 6`) in `dolevStrong`. -/
example :
    ∃ (F : Finset (Fin 6)) (adv : ℕ → Fin 6 → Fin 6 → List (SignedChain (Fin 6) Bool))
      (v : Bool), F.card ≤ 4 ∧
      (dolevStrong (Fin 6) Bool 0 false 4).Unforgeable F v adv ∧
      6 ≤ (dolevStrong (Fin 6) Bool 0 false 4).correctMessagesSent F adv v 5 ∧
      (dolevStrong (Fin 6) Bool 0 false 4).correctMessagesSent F adv v 5 ≤
        2 * (6 - F.card) * 5 := by
  have ht : 4 + 2 ≤ Fintype.card (Fin 6) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 6) 0 false (t := 4) (R := 5)
    (by omega) ht

/-- Non-vacuity witness (`n = 4, t = 2, R = 3`): explicit `dolevStrong` tightness instantiation
(`2 ≤ correctMessagesSent ≤ 2 * (4 - F.card) * 3`). -/
example :
    ∃ (F : Finset (Fin 4)) (adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool))
      (v : Bool), F.card ≤ 2 ∧
      (dolevStrong (Fin 4) Bool 0 false 2).Unforgeable F v adv ∧
      2 ≤ (dolevStrong (Fin 4) Bool 0 false 2).correctMessagesSent F adv v 3 ∧
      (dolevStrong (Fin 4) Bool 0 false 2).correctMessagesSent F adv v 3 ≤
        2 * (4 - F.card) * 3 := by
  have ht : 2 + 2 ≤ Fintype.card (Fin 4) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 4) 0 false (t := 2) (R := 3)
    (by omega) ht

/-- Non-vacuity witness for Theorem 2 (`Protocol`, `n = 13, t = 4, R = 5`) via `om`: forces at
least `6` non-`silent` honest messages against `t = 4` faults (`3 * 4 < 13`, `4 + 2 ≤ 13`). -/
example (silent : List (Fin 13) → Bool) :
    ∃ (F : Finset (Fin 13)) (adv : ℕ → Fin 13 → Fin 13 → List (Fin 13) → Bool)
      (x : Fin 13 → Bool), F.card ≤ 4 ∧
      6 ≤ honestMessagesSent (om (Fin 13) 4) silent F adv x 5 := by
  have hsol : (om (Fin 13) 4).SolvesByzantineAgreement 4 5 :=
    solvesByzantineAgreement_om (P := Fin 13) (t := 4) (R := 5) (by simp) (by omega)
  have ht : 4 + 2 ≤ Fintype.card (Fin 13) := by simp
  simpa using dolevReischuk_byzantineAgreement_message_lb (om (Fin 13) 4) silent hsol ht

end TightnessAndWitnesses

end PaperLib.InformationTheory.Cryptography.DistributedConsensus
