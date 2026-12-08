module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.MPC.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cleve's `Ω(1/r)` Coin-Flipping Bias Lower Bound and Fairness Impossibility

This module formalizes Cleve's STOC '86 lower bound on the bias of two-party `r`-message
coin-flipping protocols against fail-stop aborting adversaries, together with the resulting
impossibility of fair two-party coin flipping and a direct instantiation for two-party protocols
in `Cslib.Crypto.Protocols.MPC.Protocol`, proved under standard Lean axioms.

## Model

A `TwoPartyCoinFlip r` models a two-party protocol executing `r` sequential single-message rounds
over independent finite private coin distributions `coins₀ : PMF Coins₀` and
`coins₁ : PMF Coins₁`. In round `t : Fin r`, party `sender t : Fin 2` sends a single message to
the other party. Both parties maintain deterministic fallback (backup) output bits
`out₀, out₁ : Fin (r + 1) → Coins₀ × Coins₁ → Bool` satisfying:

- initial independence (`out₀ 0` depends only on `Coins₀`, `out₁ 0` only on `Coins₁`),
- sender constancy (`out₀` does not change when party `0` sends; `out₁` does not change when
  party `1` sends), and
- honest agreement (`out₀ (Fin.last r) = out₁ (Fin.last r)` on the support of `jointCoins`).

Fail-stop adversaries `AbortStrategy r` either abort before the first message
(`abortInitial corrupt`) or, at a chosen round `t : Fin r`, act as `sender t` and compare their
own pre-round backup bit to a `trigger : Bool`, aborting just before sending message `t` if they
match and just after sending message `t` otherwise (`condAbort t trigger`).

## Main definitions

- `PaperLib.InformationTheory.Cryptography.CoinFlipping.TwoPartyCoinFlip`: abstract `r`-message
  two-party coin-flipping protocol with independent private coins and causal backup outputs.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.AbortStrategy`: explicit fail-stop abort
  strategies (`abortInitial` and `condAbort`).
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.signBit`: signed `±1` encoding of `Bool`.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.TwoPartyCoinFlip.honestProb`,
  `TwoPartyCoinFlip.abortProb`, `TwoPartyCoinFlip.honestBias`: honest output probability,
  post-abort output probability, and absolute bias.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.PrefixBackup`: prefix-view fallback outputs
  for a two-party `MPC.Protocol 2 noOracleSpec`.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.twoPartyCoinFlipOfMpcProtocol`: bridge
  from `MPC.Protocol 2 noOracleSpec` (with no self-messages, agreement, and `PrefixBackup`) to
  `TwoPartyCoinFlip sc.length`.

## Main results

- `PaperLib.InformationTheory.Cryptography.CoinFlipping.expect_signBit_zero_mul`: initial
  signed-bit correlation factors as `𝔼[x₀ * y₀] = 𝔼[x₀] * 𝔼[y₀]`.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.expect_signBit_step_eq`: each round's
  correlation increment equals
  `2 * (abortProb (.condAbort t false) - abortProb (.condAbort t true))`.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.cleve_telescope_eq`,
  `PaperLib.InformationTheory.Cryptography.CoinFlipping.cleve_telescope_bound`: Cleve's
  telescoping correlation identity and quantitative bias bound.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.cleve_exists_biasing_abort`: for every
  `r : ℕ` (including `r = 0`) and every `P : TwoPartyCoinFlip r`, some `strat : AbortStrategy r`
  achieves `(1 - |2 * P.honestProb - 1|) / (4 * r + 2) ≤ P.honestBias strat`.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.cleve_balanced_bias`,
  `PaperLib.InformationTheory.Cryptography.CoinFlipping.cleve_balanced_bias_div_eight`:
  for balanced coin flips (`honestProb = 1 / 2`), bias is at least `1 / (4 * r + 2)` (and at least
  `1 / (8 * r)` when `1 ≤ r`).
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.cleve_zero_round_trivial`: every
  `0`-message protocol is deterministic (`honestProb = 0 ∨ honestProb = 1`).
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.not_exists_fair_twoParty_coinFlip`,
  `not_exists_perfectly_fair_twoParty_coinFlip`: impossibility of beating Cleve's bias bound (and
  of zero-bias fairness) for any `p ∈ (0, 1)`.
- `PaperLib.InformationTheory.Cryptography.CoinFlipping.mpc_cleve_exists_biasing_abort`,
  `PaperLib.InformationTheory.Cryptography.CoinFlipping.not_exists_fair_mpc_twoParty_coinFlip`:
  Cleve's lower bound and fairness impossibility directly for `MPC.Protocol 2 noOracleSpec`.

## References

- R. Cleve, *Limits on the security of coin flips when half the processors are faulty*,
  STOC '86, pp. 364–369, doi:10.1145/12130.12168, OpenAlex:W2039275540.
- M. Blum, *Coin flipping by telephone a protocol for solving impossible problems*,
  ACM SIGACT News 15(1) (1983), pp. 23–27, doi:10.1145/1008908.1008911, OpenAlex:W340987026.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.CoinFlipping

open Cslib Cslib.Crypto.Protocols.MPC
open scoped ENNReal

universe u v

/-! ### Signed bit encoding and finite-PMF helpers -/

/-- Signed `±1` encoding of a Boolean bit: `true ↦ 1`, `false ↦ -1`. -/
def signBit (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] theorem signBit_true : signBit true = 1 := by simp [signBit]

@[simp] theorem signBit_false : signBit false = -1 := by simp [signBit]

theorem signBit_eq_two_mul_ite_sub_one (b : Bool) :
    signBit b = 2 * (if b then (1 : ℝ) else 0) - 1 := by
  cases b <;> norm_num [signBit]

@[simp] theorem signBit_mul_self (b : Bool) : signBit b * signBit b = 1 := by
  cases b <;> norm_num [signBit]

@[simp] theorem abs_signBit (b : Bool) : |signBit b| = 1 := by
  cases b <;> norm_num [signBit]

private theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hsum : ∑ a : α, p a = 1 := by simpa using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hsum]
  simp

private theorem jointCoins_apply_aux {α : Type u} {β : Type v}
    (p : PMF α) (q : PMF β) (c : α × β) :
    (p.bind fun a => q.map (a, ·)) c = p c.1 * q c.2 := by
  rcases c with ⟨a, b⟩
  exact Cslib.Probability.PMF.bind_pair_apply p (fun _ => q) a b

private theorem fin_sum_telescope {r : ℕ} (g : Fin (r + 1) → ℝ) :
    ∑ t : Fin r, (g t.succ - g t.castSucc) = g (Fin.last r) - g 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun k : Fin (n + 1) => g k.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [h]
    have hlast : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hsucc]
    ring

/-! ### Abstract two-party `r`-message coin-flipping protocols -/

/-- An abstract two-party `r`-message coin-flipping protocol with independent finite private coin
spaces and deterministic causal backup outputs. -/
structure TwoPartyCoinFlip (r : ℕ) where
  /-- Private coin space of party `0` (Alice). -/
  Coins₀ : Type u
  /-- Private coin space of party `1` (Bob). -/
  Coins₁ : Type v
  /-- Finiteness of party `0`'s coin space. -/
  [fintypeCoins₀ : Fintype Coins₀]
  /-- Finiteness of party `1`'s coin space. -/
  [fintypeCoins₁ : Fintype Coins₁]
  /-- Independent private coin distribution of party `0`. -/
  coins₀ : PMF Coins₀
  /-- Independent private coin distribution of party `1`. -/
  coins₁ : PMF Coins₁
  /-- Party sending message `t : Fin r`. -/
  sender : Fin r → Fin 2
  /-- Party `0`'s fallback output bit after `t` messages have been delivered. -/
  out₀ : Fin (r + 1) → Coins₀ × Coins₁ → Bool
  /-- Party `1`'s fallback output bit after `t` messages have been delivered. -/
  out₁ : Fin (r + 1) → Coins₀ × Coins₁ → Bool
  /-- Before any messages are exchanged, party `0`'s fallback bit depends only on `Coins₀`. -/
  out₀_zero_indep : ∃ f : Coins₀ → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀
  /-- Before any messages are exchanged, party `1`'s fallback bit depends only on `Coins₁`. -/
  out₁_zero_indep : ∃ g : Coins₁ → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁
  /-- Party `0` receives nothing in a round where party `0` sends, so its fallback bit stays fixed.
  -/
  out₀_step_const : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c
  /-- Party `1` receives nothing in a round where party `1` sends, so its fallback bit stays fixed.
  -/
  out₁_step_const : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c
  /-- Honest agreement on the final output bit over the support of the joint coin distribution. -/
  agreement : ∀ c ∈ (coins₀.bind fun c₀ => coins₁.map (c₀, ·)).support,
    out₀ (Fin.last r) c = out₁ (Fin.last r) c

attribute [instance] TwoPartyCoinFlip.fintypeCoins₀ TwoPartyCoinFlip.fintypeCoins₁

/-- Explicit fail-stop abort strategies for an `r`-message two-party coin-flipping protocol. -/
inductive AbortStrategy (r : ℕ) : Type
  /-- The `corrupt` party aborts before round `0`; the honest party outputs its initial backup bit.
  -/
  | abortInitial (corrupt : Fin 2)
  /-- At round `t`, the corrupt `sender t` computes its own pre-round backup bit. If it equals
  `trigger`, it aborts before sending message `t`; otherwise it sends message `t` and aborts
  immediately afterward. -/
  | condAbort (t : Fin r) (trigger : Bool)
  deriving DecidableEq

instance (r : ℕ) : Nonempty (AbortStrategy r) := ⟨.abortInitial 0⟩

namespace TwoPartyCoinFlip

variable {r : ℕ}

/-- Independent joint private coin distribution `coins₀ ⊗ coins₁`. -/
noncomputable def jointCoins (P : TwoPartyCoinFlip.{u, v} r) : PMF (P.Coins₀ × P.Coins₁) :=
  P.coins₀.bind fun c₀ => P.coins₁.map (c₀, ·)

@[simp] theorem jointCoins_apply (P : TwoPartyCoinFlip.{u, v} r) (c : P.Coins₀ × P.Coins₁) :
    P.jointCoins c = P.coins₀ c.1 * P.coins₁ c.2 :=
  jointCoins_apply_aux P.coins₀ P.coins₁ c

theorem mem_support_jointCoins_iff (P : TwoPartyCoinFlip.{u, v} r) (c : P.Coins₀ × P.Coins₁) :
    c ∈ P.jointCoins.support ↔ c.1 ∈ P.coins₀.support ∧ c.2 ∈ P.coins₁.support := by
  simp [PMF.mem_support_iff]

/-- Expectation of a real-valued function under `P.jointCoins`. -/
noncomputable def expect (P : TwoPartyCoinFlip.{u, v} r) (f : P.Coins₀ × P.Coins₁ → ℝ) : ℝ :=
  ∑ c, (P.jointCoins c).toReal * f c

theorem expect_const (P : TwoPartyCoinFlip.{u, v} r) (a : ℝ) :
    P.expect (fun _ => a) = a := by
  simp only [expect, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

theorem expect_sub (P : TwoPartyCoinFlip.{u, v} r) (f g : P.Coins₀ × P.Coins₁ → ℝ) :
    P.expect (fun c => f c - g c) = P.expect f - P.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul (P : TwoPartyCoinFlip.{u, v} r) (a : ℝ)
    (f : P.Coins₀ × P.Coins₁ → ℝ) :
    P.expect (fun c => a * f c) = a * P.expect f := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

theorem expect_congr_support (P : TwoPartyCoinFlip.{u, v} r) {f g : P.Coins₀ × P.Coins₁ → ℝ}
    (h : ∀ c ∈ P.jointCoins.support, f c = g c) :
    P.expect f = P.expect g := by
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ P.jointCoins.support
  · rw [h c hc]
  · rw [PMF.mem_support_iff, not_not] at hc
    simp [hc]

theorem abs_expect_signBit_le_one (P : TwoPartyCoinFlip.{u, v} r)
    (b : P.Coins₀ × P.Coins₁ → Bool) :
    |P.expect (fun c => signBit (b c))| ≤ 1 := by
  calc |P.expect (fun c => signBit (b c))|
      ≤ ∑ c, |(P.jointCoins c).toReal * signBit (b c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, (P.jointCoins c).toReal := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_signBit, mul_one]
    _ = 1 := sum_pmf_toReal_eq_one P.jointCoins

theorem expect_prod_indep (P : TwoPartyCoinFlip.{u, v} r)
    (f : P.Coins₀ → ℝ) (g : P.Coins₁ → ℝ) :
    P.expect (fun c => f c.1 * g c.2) =
      P.expect (fun c => f c.1) * P.expect (fun c => g c.2) := by
  have h1 : P.expect (fun c => f c.1) = ∑ c₀, (P.coins₀ c₀).toReal * f c₀ := by
    simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    calc ∑ c₁, (P.coins₀ c₀).toReal * (P.coins₁ c₁).toReal * f c₀
        = (P.coins₀ c₀).toReal * f c₀ * ∑ c₁, (P.coins₁ c₁).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ => by ring
      _ = (P.coins₀ c₀).toReal * f c₀ := by rw [sum_pmf_toReal_eq_one, mul_one]
  have h2 : P.expect (fun c => g c.2) = ∑ c₁, (P.coins₁ c₁).toReal * g c₁ := by
    simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    calc ∑ c₀, (P.coins₀ c₀).toReal * (P.coins₁ c₁).toReal * g c₁
        = (P.coins₁ c₁).toReal * g c₁ * ∑ c₀, (P.coins₀ c₀).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₀ _ => by ring
      _ = (P.coins₁ c₁).toReal * g c₁ := by rw [sum_pmf_toReal_eq_one, mul_one]
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ => by ring

/-- Probability that party `0` (equivalently party `1`, by `agreement`) outputs `true` in an
honest execution of `P`. -/
noncomputable def honestProb (P : TwoPartyCoinFlip.{u, v} r) : ℝ :=
  ∑ c, (P.jointCoins c).toReal * (if P.out₀ (Fin.last r) c then 1 else 0)

theorem honestProb_eq_out₁ (P : TwoPartyCoinFlip.{u, v} r) :
    P.honestProb = ∑ c, (P.jointCoins c).toReal * (if P.out₁ (Fin.last r) c then 1 else 0) :=
  P.expect_congr_support fun c hc => by rw [P.agreement c hc]

theorem honestProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) : 0 ≤ P.honestProb := by
  refine Finset.sum_nonneg fun c _ => mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs <;> norm_num

theorem honestProb_le_one (P : TwoPartyCoinFlip.{u, v} r) : P.honestProb ≤ 1 := by
  calc P.honestProb
      ≤ ∑ c, (P.jointCoins c).toReal * 1 := by
        refine Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one]; exact sum_pmf_toReal_eq_one P.jointCoins

/-- Output bit produced by the honest party when the corrupt party plays `strat` on coin profile
`c`. -/
def abortOut (P : TwoPartyCoinFlip.{u, v} r) : AbortStrategy r → P.Coins₀ × P.Coins₁ → Bool
  | .abortInitial 0, c => P.out₁ 0 c
  | .abortInitial 1, c => P.out₀ 0 c
  | .condAbort t trigger, c =>
    if P.sender t = 0 then
      if P.out₀ t.castSucc c = trigger then P.out₁ t.castSucc c else P.out₁ t.succ c
    else
      if P.out₁ t.castSucc c = trigger then P.out₀ t.castSucc c else P.out₀ t.succ c

/-- Probability that the honest party outputs `true` under fail-stop strategy `strat`. -/
noncomputable def abortProb (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) : ℝ :=
  ∑ c, (P.jointCoins c).toReal * (if P.abortOut strat c then 1 else 0)

theorem abortProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    0 ≤ P.abortProb strat := by
  refine Finset.sum_nonneg fun c _ => mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs <;> norm_num

theorem abortProb_le_one (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.abortProb strat ≤ 1 := by
  calc P.abortProb strat
      ≤ ∑ c, (P.jointCoins c).toReal * 1 := by
        refine Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one]; exact sum_pmf_toReal_eq_one P.jointCoins

/-- Absolute bias induced on the honest party's output probability by strategy `strat`. -/
noncomputable def honestBias (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) : ℝ :=
  |P.abortProb strat - P.honestProb|

theorem honestBias_nonneg (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    0 ≤ P.honestBias strat :=
  abs_nonneg _

theorem expect_signBit_out₀_zero (P : TwoPartyCoinFlip.{u, v} r) :
    P.expect (fun c => signBit (P.out₀ 0 c)) = 2 * P.abortProb (.abortInitial 1) - 1 := by
  have h : (fun c => signBit (P.out₀ 0 c)) =
      fun c => 2 * (if P.abortOut (.abortInitial 1) c then (1 : ℝ) else 0) - 1 := by
    funext c
    exact signBit_eq_two_mul_ite_sub_one (P.out₀ 0 c)
  rw [h, expect_sub, expect_const_mul, expect_const]
  rfl

theorem expect_signBit_out₁_zero (P : TwoPartyCoinFlip.{u, v} r) :
    P.expect (fun c => signBit (P.out₁ 0 c)) = 2 * P.abortProb (.abortInitial 0) - 1 := by
  have h : (fun c => signBit (P.out₁ 0 c)) =
      fun c => 2 * (if P.abortOut (.abortInitial 0) c then (1 : ℝ) else 0) - 1 := by
    funext c
    exact signBit_eq_two_mul_ite_sub_one (P.out₁ 0 c)
  rw [h, expect_sub, expect_const_mul, expect_const]
  rfl

end TwoPartyCoinFlip

/-! ### Cleve's telescoping identity and `Ω(1/r)` bias lower bound -/

/-- By independence of the parties' initial private coins, the initial signed-bit correlation
factors as the product of the two initial signed-bit expectations. -/
theorem expect_signBit_zero_mul {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    P.expect (fun c => signBit (P.out₀ 0 c) * signBit (P.out₁ 0 c)) =
      P.expect (fun c => signBit (P.out₀ 0 c)) * P.expect (fun c => signBit (P.out₁ 0 c)) := by
  rcases P.out₀_zero_indep with ⟨f, hf⟩
  rcases P.out₁_zero_indep with ⟨g, hg⟩
  have h0 : ∀ c : P.Coins₀ × P.Coins₁, P.out₀ 0 c = f c.1 := fun ⟨c₀, c₁⟩ => hf c₀ c₁
  have h1 : ∀ c : P.Coins₀ × P.Coins₁, P.out₁ 0 c = g c.2 := fun ⟨c₀, c₁⟩ => hg c₀ c₁
  simp_rw [h0, h1]
  exact P.expect_prod_indep (fun c₀ => signBit (f c₀)) (fun c₁ => signBit (g c₁))

private theorem signBit_step_pointwise (a b₀ b₁ : Bool) :
    signBit a * signBit b₁ - signBit a * signBit b₀ =
      2 * ((if (if a = false then b₀ else b₁) then (1 : ℝ) else 0) -
           (if (if a = true then b₀ else b₁) then (1 : ℝ) else 0)) := by
  cases a <;> cases b₀ <;> cases b₁ <;> norm_num [signBit]

/-- Each round's correlation increment equals twice the difference between the post-abort output
probabilities of `condAbort t false` and `condAbort t true`. -/
theorem expect_signBit_step_eq {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) (t : Fin r) :
    P.expect (fun c =>
      signBit (P.out₀ t.succ c) * signBit (P.out₁ t.succ c) -
        signBit (P.out₀ t.castSucc c) * signBit (P.out₁ t.castSucc c)) =
      2 * (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) := by
  have hpt : ∀ c : P.Coins₀ × P.Coins₁,
      signBit (P.out₀ t.succ c) * signBit (P.out₁ t.succ c) -
        signBit (P.out₀ t.castSucc c) * signBit (P.out₁ t.castSucc c) =
      2 * ((if P.abortOut (.condAbort t false) c then (1 : ℝ) else 0) -
           (if P.abortOut (.condAbort t true) c then (1 : ℝ) else 0)) := by
    intro c
    by_cases hs : P.sender t = 0
    · rw [P.out₀_step_const t hs c]
      simp only [TwoPartyCoinFlip.abortOut, hs, ↓reduceIte]
      exact signBit_step_pointwise (P.out₀ t.castSucc c) (P.out₁ t.castSucc c) (P.out₁ t.succ c)
    · have hs1 : P.sender t = 1 := by omega
      rw [P.out₁_step_const t hs1 c]
      simp only [TwoPartyCoinFlip.abortOut, hs, ↓reduceIte]
      have hcomm :
          signBit (P.out₀ t.succ c) * signBit (P.out₁ t.castSucc c) -
            signBit (P.out₀ t.castSucc c) * signBit (P.out₁ t.castSucc c) =
          signBit (P.out₁ t.castSucc c) * signBit (P.out₀ t.succ c) -
            signBit (P.out₁ t.castSucc c) * signBit (P.out₀ t.castSucc c) := by ring
      rw [hcomm]
      exact signBit_step_pointwise (P.out₁ t.castSucc c) (P.out₀ t.castSucc c) (P.out₀ t.succ c)
  simp_rw [hpt]
  rw [P.expect_const_mul, P.expect_sub]
  rfl

/-- Telescoping identity for the signed-bit correlation across all `r` message rounds:
by honest agreement at `Fin.last r`, the final correlation is `1`. -/
theorem cleve_telescope_eq {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    1 - P.expect (fun c => signBit (P.out₀ 0 c) * signBit (P.out₁ 0 c)) =
      ∑ t : Fin r, P.expect (fun c =>
        signBit (P.out₀ t.succ c) * signBit (P.out₁ t.succ c) -
          signBit (P.out₀ t.castSucc c) * signBit (P.out₁ t.castSucc c)) := by
  have hlast : P.expect (fun c =>
      signBit (P.out₀ (Fin.last r) c) * signBit (P.out₁ (Fin.last r) c)) = 1 := by
    rw [P.expect_congr_support (g := fun _ => 1) fun c hc => by
      rw [P.agreement c hc, signBit_mul_self], P.expect_const]
  rw [← hlast]
  symm
  have hsub : ∀ t : Fin r,
      P.expect (fun c =>
        signBit (P.out₀ t.succ c) * signBit (P.out₁ t.succ c) -
          signBit (P.out₀ t.castSucc c) * signBit (P.out₁ t.castSucc c)) =
      P.expect (fun c => signBit (P.out₀ t.succ c) * signBit (P.out₁ t.succ c)) -
        P.expect (fun c => signBit (P.out₀ t.castSucc c) * signBit (P.out₁ t.castSucc c)) :=
    fun t => P.expect_sub _ _
  simp_rw [hsub]
  exact fin_sum_telescope fun k => P.expect (fun c => signBit (P.out₀ k c) * signBit (P.out₁ k c))

/-- Cleve's telescoping identity written directly in terms of the initial expectations and
conditional-abort probabilities. -/
theorem cleve_telescope_abort_eq {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    1 - P.expect (fun c => signBit (P.out₀ 0 c)) * P.expect (fun c => signBit (P.out₁ 0 c)) =
      2 * ∑ t : Fin r, (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) := by
  rw [← expect_signBit_zero_mul, cleve_telescope_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => expect_signBit_step_eq P t

/-- Cleve's quantitative telescoping bound: the non-triviality `1 - |2 * honestProb - 1|` is
bounded above by twice the initial-abort bias plus twice the sum of the conditional-abort biases
across all `r` rounds. -/
theorem cleve_telescope_bound {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    1 - |2 * P.honestProb - 1| ≤
      2 * P.honestBias (.abortInitial 1) +
        2 * ∑ t : Fin r,
          (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true)) := by
  have hinit :
      P.expect (fun c => signBit (P.out₀ 0 c)) * P.expect (fun c => signBit (P.out₁ 0 c)) ≤
        |2 * P.honestProb - 1| + 2 * P.honestBias (.abortInitial 1) := by
    have hmul :
        P.expect (fun c => signBit (P.out₀ 0 c)) * P.expect (fun c => signBit (P.out₁ 0 c)) ≤
          |P.expect (fun c => signBit (P.out₀ 0 c))| := by
      calc P.expect (fun c => signBit (P.out₀ 0 c)) * P.expect (fun c => signBit (P.out₁ 0 c))
          ≤ |P.expect (fun c => signBit (P.out₀ 0 c)) *
              P.expect (fun c => signBit (P.out₁ 0 c))| := le_abs_self _
        _ = |P.expect (fun c => signBit (P.out₀ 0 c))| *
              |P.expect (fun c => signBit (P.out₁ 0 c))| := abs_mul _ _
        _ ≤ |P.expect (fun c => signBit (P.out₀ 0 c))| * 1 :=
            mul_le_mul_of_nonneg_left (P.abs_expect_signBit_le_one _) (abs_nonneg _)
        _ = |P.expect (fun c => signBit (P.out₀ 0 c))| := mul_one _
    have htri : |P.expect (fun c => signBit (P.out₀ 0 c))| ≤
        |2 * P.honestProb - 1| + 2 * P.honestBias (.abortInitial 1) := by
      rw [P.expect_signBit_out₀_zero, TwoPartyCoinFlip.honestBias]
      have hsplit : 2 * P.abortProb (.abortInitial 1) - 1 =
          (2 * P.honestProb - 1) + 2 * (P.abortProb (.abortInitial 1) - P.honestProb) := by ring
      rw [hsplit]
      calc |(2 * P.honestProb - 1) + 2 * (P.abortProb (.abortInitial 1) - P.honestProb)|
          ≤ |2 * P.honestProb - 1| + |2 * (P.abortProb (.abortInitial 1) - P.honestProb)| :=
            abs_add_le _ _
        _ = |2 * P.honestProb - 1| + 2 * |P.abortProb (.abortInitial 1) - P.honestProb| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsteps :
      ∑ t : Fin r, (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) ≤
        ∑ t : Fin r, (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [TwoPartyCoinFlip.honestBias]
    have h1 := le_abs_self (P.abortProb (.condAbort t false) - P.honestProb)
    have h2 := neg_le_abs (P.abortProb (.condAbort t true) - P.honestProb)
    linarith
  have htel := cleve_telescope_abort_eq P
  linarith

/-- **Cleve's Coin-Flipping Bias Lower Bound (STOC '86)**: for EVERY `r : ℕ` (including `r = 0`)
and EVERY `r`-message two-party coin-flipping protocol `P`, there exists an explicit fail-stop
abort strategy `strat : AbortStrategy r` that biases the honest party's output probability by at
least `(1 - |2 * P.honestProb - 1|) / (4 * r + 2)`. -/
theorem cleve_exists_biasing_abort {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    ∃ strat : AbortStrategy r,
      (1 - |2 * P.honestProb - 1|) / (4 * r + 2 : ℝ) ≤ P.honestBias strat := by
  by_contra h
  push Not at h
  set δ : ℝ := (1 - |2 * P.honestProb - 1|) / (4 * r + 2 : ℝ)
  have hinit : P.honestBias (.abortInitial 1) < δ := h (.abortInitial 1)
  have hsum :
      ∑ t : Fin r, (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true)) ≤
        2 * (r : ℝ) * δ := by
    calc ∑ t : Fin r, (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true))
        ≤ ∑ _t : Fin r, (δ + δ) :=
          Finset.sum_le_sum fun t _ => add_le_add (le_of_lt (h _)) (le_of_lt (h _))
      _ = 2 * (r : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdenom : (0 : ℝ) < 4 * r + 2 := by positivity
  have hmul : (4 * r + 2 : ℝ) * δ = 1 - |2 * P.honestProb - 1| := by
    simp only [δ]
    field_simp
  have hbound := cleve_telescope_bound P
  linarith

/-- For a balanced (`honestProb = 1 / 2`) `r`-message two-party coin flip, some fail-stop abort
strategy achieves bias at least `1 / (4 * r + 2)`. -/
theorem cleve_balanced_bias {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r)
    (hp : P.honestProb = 1 / 2) :
    ∃ strat : AbortStrategy r, 1 / (4 * r + 2 : ℝ) ≤ P.honestBias strat := by
  simpa [hp] using cleve_exists_biasing_abort P

/-- Asymptotic `1 / (8 * r)` form of Cleve's lower bound for balanced protocols with `1 ≤ r`
messages. -/
theorem cleve_balanced_bias_div_eight {r : ℕ} (hr : 1 ≤ r) (P : TwoPartyCoinFlip.{u, v} r)
    (hp : P.honestProb = 1 / 2) :
    ∃ strat : AbortStrategy r, 1 / (8 * r : ℝ) ≤ P.honestBias strat := by
  rcases cleve_balanced_bias P hp with ⟨strat, hstrat⟩
  refine ⟨strat, le_trans ?_ hstrat⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 4 * r + 2 := by linarith
  have hle : (4 * r + 2 : ℝ) ≤ 8 * r := by linarith
  exact one_div_le_one_div_of_le hpos hle

/-- Zero-round coin flipping with agreement is trivial: the honest output probability must be
`0` or `1`. -/
theorem cleve_zero_round_trivial (P : TwoPartyCoinFlip.{u, v} 0) :
    P.honestProb = 0 ∨ P.honestProb = 1 := by
  have hbias1 : P.honestBias (.abortInitial 1) = 0 := by
    have heq : P.abortProb (.abortInitial 1) = P.honestProb := by
      simp only [TwoPartyCoinFlip.abortProb, TwoPartyCoinFlip.abortOut, TwoPartyCoinFlip.honestProb,
        Fin.last_zero]
      rfl
    rw [TwoPartyCoinFlip.honestBias, heq, sub_self, abs_zero]
  have hbound := cleve_telescope_bound P
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hbias1, mul_zero, add_zero] at hbound
  have h0 := P.honestProb_nonneg
  have h1 := P.honestProb_le_one
  rcases le_or_gt (2 * P.honestProb - 1) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hbound
    left; linarith
  · rw [abs_of_pos hpos] at hbound
    right; linarith

/-- Abstract impossibility of beating Cleve's bias bound for any non-trivial target probability
`p ∈ (0, 1)`. -/
theorem not_exists_fair_twoParty_coinFlip (r : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ P : TwoPartyCoinFlip.{u, v} r,
        P.honestProb = p ∧
          ∀ strat : AbortStrategy r, P.honestBias strat < (1 - |2 * p - 1|) / (4 * r + 2 : ℝ) := by
  rintro ⟨P, rfl, hfair⟩
  rcases cleve_exists_biasing_abort P with ⟨strat, hstrat⟩
  have _ : 0 < P.honestProb ∧ P.honestProb < 1 := ⟨hp0, hp1⟩
  linarith [hfair strat]

/-- In particular, no `r`-message two-party coin-flipping protocol with `honestProb = p ∈ (0, 1)`
can be perfectly fair (`honestBias = 0` against all fail-stop abort strategies). -/
theorem not_exists_perfectly_fair_twoParty_coinFlip (r : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ P : TwoPartyCoinFlip.{u, v} r,
        P.honestProb = p ∧ ∀ strat : AbortStrategy r, P.honestBias strat = 0 := by
  intro ⟨P, hp, hzero⟩
  refine not_exists_fair_twoParty_coinFlip.{u, v} r hp0 hp1 ⟨P, hp, fun strat => ?_⟩
  rw [hzero strat]
  have habs : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  positivity

/-! ### Bridge to `Cslib.Crypto.Protocols.MPC.Protocol 2 noOracleSpec` -/

/-- Sender of a round in a plain point-to-point schedule (`noOracleSpec`). -/
def roundSender {m : ℕ} : Round m noOracleSpec → Fin m
  | .message sender _ _ => sender
  | .oracle op _ => op.elim

/-- Receiver of a round in a plain point-to-point schedule (`noOracleSpec`). -/
def roundReceiver {m : ℕ} : Round m noOracleSpec → Fin m
  | .message _ receiver _ => receiver
  | .oracle op _ => op.elim

/-- Restrict a received transcript along `sc` to its first `k` rounds `sc.take k`. -/
def takeReceived {m : ℕ} {spec : MultiOracleSpec} :
    (sc : Schedule m spec) → (k : ℕ) → {i : Fin m} →
    Schedule.Received sc i → Schedule.Received (sc.take k) i
  | _, 0, _, _ => ()
  | [], _ + 1, _, _ => ()
  | _ :: sc, k + 1, _, (rh, rt) => (rh, takeReceived sc k rt)

/-- Drop the `(k + 1)`-st received slot from a prefix transcript along `sc.take (k + 1)`. -/
def restrictReceived {m : ℕ} {spec : MultiOracleSpec} :
    (sc : Schedule m spec) → (k : ℕ) → {i : Fin m} →
    Schedule.Received (sc.take (k + 1)) i → Schedule.Received (sc.take k) i
  | _, 0, _, _ => ()
  | [], _ + 1, _, _ => ()
  | _ :: sc, k + 1, _, (rh, rt) => (rh, restrictReceived sc k rt)

@[simp] theorem restrictReceived_takeReceived {m : ℕ} {spec : MultiOracleSpec} :
    ∀ (sc : Schedule m spec) (k : ℕ) {i : Fin m} (r : Schedule.Received sc i),
      restrictReceived sc k (takeReceived sc (k + 1) r) = takeReceived sc k r
  | _, 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: sc, k + 1, _, (_, rt) =>
    congrArg (_, ·) (restrictReceived_takeReceived sc k rt)

/-- On a round `t` where party `i` is not the receiver, forgetting the round-`t` received record
is injective (by `Round.received_message_eq_of_ne`). -/
theorem restrictReceived_injective_of_ne_receiver {m : ℕ} :
    ∀ (sc : Schedule m noOracleSpec) (t : Fin sc.length) {i : Fin m}
      (_hne : i ≠ roundReceiver (sc.get t))
      {r₁ r₂ : Schedule.Received (sc.take (t.val + 1)) i},
      restrictReceived sc t.val r₁ = restrictReceived sc t.val r₂ → r₁ = r₂
  | [], t, _, _, _, _, _ => t.elim0
  | .oracle op _ :: _, _, _, _, _, _, _ => op.elim
  | .message _ _ _ :: _, ⟨0, _⟩, _, hne, (h₁, ()), (h₂, ()), _ =>
    Prod.ext (Round.received_message_eq_of_ne hne h₁ h₂) rfl
  | _ :: sc, ⟨k + 1, hk⟩, _, hne, (h₁, t₁), (h₂, t₂), heq => by
    dsimp only [restrictReceived] at heq
    rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
    exact Prod.ext hfst
      (restrictReceived_injective_of_ne_receiver sc ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hne hsnd)

/-- Party `i`'s prefix view after the first `k` rounds of `sc`. -/
def prefixView {m : ℕ} {spec : MultiOracleSpec} {In Coins : Fin m → Type}
    {sc : Schedule m spec} {i : Fin m} (k : ℕ)
    (v : PartyView In Coins sc i) : PartyView In Coins (sc.take k) i :=
  ⟨v.input, v.coins, takeReceived sc k v.received⟩

/-- Drop round `k` from a prefix view along `sc.take (k + 1)`. -/
def restrictPrefixView {m : ℕ} {spec : MultiOracleSpec} {In Coins : Fin m → Type}
    (sc : Schedule m spec) (k : ℕ) {i : Fin m}
    (v : PartyView In Coins (sc.take (k + 1)) i) : PartyView In Coins (sc.take k) i :=
  ⟨v.input, v.coins, restrictReceived sc k v.received⟩

@[simp] theorem restrictPrefixView_prefixView {m : ℕ} {spec : MultiOracleSpec}
    {In Coins : Fin m → Type} (sc : Schedule m spec) (k : ℕ) {i : Fin m}
    (v : PartyView In Coins sc i) :
    restrictPrefixView sc k (prefixView (k + 1) v) = prefixView k v := by
  simp [restrictPrefixView, prefixView]

/-- On a round `t` where party `i` is not the receiver, two prefix views of length `t + 1` with
the same length-`t` restriction are equal (by `Round.received_message_eq_of_ne`). -/
theorem prefixView_eq_of_ne_receiver {m : ℕ} {In Coins : Fin m → Type}
    (sc : Schedule m noOracleSpec) (t : Fin sc.length) {i : Fin m}
    (hne : i ≠ roundReceiver (sc.get t))
    {v₁ v₂ : PartyView In Coins (sc.take (t.val + 1)) i}
    (h : restrictPrefixView sc t.val v₁ = restrictPrefixView sc t.val v₂) :
    v₁ = v₂ := by
  rcases v₁ with ⟨x₁, c₁, r₁⟩
  rcases v₂ with ⟨x₂, c₂, r₂⟩
  simp only [restrictPrefixView, PartyView.mk.injEq] at h
  exact PartyView.ext h.1 h.2.1 (restrictReceived_injective_of_ne_receiver sc t hne h.2.2)

/-- Deterministic transcript execution of `Steps` over `noOracleSpec` from initial local states. -/
def execStepsNoOracle {m : ℕ} {State Out : Fin m → Type} {sc : Schedule m noOracleSpec}
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    (i : Fin m) → sc.Received i :=
  match steps with
  | .done _ => fun _ => ()
  | .message (sender := sender) send next =>
    let rHead : (i : Fin m) → _ := Round.deliverMessage (send (st sender))
    let rTail := execStepsNoOracle next (fun i => (st i, rHead i))
    fun i => (rHead i, rTail i)
  | .oracle (op := op) _ _ => op.elim

theorem steps_evalWith_noOracle {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (steps : Steps State Out sc)
    (st : (i : Fin m) → State i) :
    steps.evalWith noOracleWorld st = PMF.pure (execStepsNoOracle steps st) := by
  induction steps with
  | done _ => simp [execStepsNoOracle]
  | message send next ih => simp [execStepsNoOracle, ih]
  | @oracle _ _ op _ _ _ _ _ => exact op.elim

/-- Prefix-view backup (fallback) output rules for a two-party inputless Boolean protocol over
`noOracleSpec`. -/
structure PrefixBackup {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) where
  /-- Fallback bit computed by party `i` from its view after `t` messages. -/
  eval : (i : Fin 2) → (t : Fin (sc.length + 1)) →
    PartyView (fun _ => Unit) Coins (sc.take t.val) i → Bool
  /-- In a round where party `i` is not the receiver, its fallback bit depends only on its
  length-`t` prefix view. -/
  step_const_of_ne_receiver :
    ∀ (i : Fin 2) (t : Fin sc.length)
      (v : PartyView (fun _ => Unit) Coins (sc.take (t.val + 1)) i),
      i ≠ roundReceiver (sc.get t) →
      eval i t.succ v = eval i t.castSucc (restrictPrefixView sc t.val v)
  /-- At completion (`t = sc.length`), the fallback bit matches `proto.outputOfView`. -/
  final_eq :
    ∀ (i : Fin 2) (v : PartyView (fun _ => Unit) Coins sc i),
      eval i (Fin.last sc.length) (prefixView sc.length v) = proto.outputOfView i v

private def pairToFin2 {Coins : Fin 2 → Type} (c : Coins 0 × Coins 1) : (i : Fin 2) → Coins i :=
  Fin.cons c.1 (Fin.cons c.2 fun i => i.elim0)

private theorem eval_pi_two {Coins : Fin 2 → Type} (samp : (i : Fin 2) → ProbComp (Coins i)) :
    ProbComp.eval (OracleComp.pi samp) =
      ((ProbComp.eval (samp 0)).bind fun c₀ =>
        (ProbComp.eval (samp 1)).map (c₀, ·)).map pairToFin2 := by
  rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind]
  congr 1; funext c₀
  rw [ProbComp.eval_map, OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp]
  congr 1; funext c₁
  rw [ProbComp.eval_map, OracleComp.pi_zero, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
  rfl

private def mpcViews {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (c : Coins 0 × Coins 1) (i : Fin 2) : PartyView (fun _ => Unit) Coins sc i :=
  ⟨(), pairToFin2 c i, execStepsNoOracle proto.steps (fun j => ((), pairToFin2 c j)) i⟩

private theorem protocol_evalWith_noOracle_two {sc : Schedule 2 noOracleSpec}
    {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) :
    proto.evalWith noOracleWorld (fun _ => ()) =
      ((ProbComp.eval (proto.sampleCoins 0)).bind fun c₀ =>
        (ProbComp.eval (proto.sampleCoins 1)).map (c₀, ·)).map
        (fun c => (mpcViews proto c, fun i => proto.outputOfView i (mpcViews proto c i))) := by
  rw [Protocol.evalWith_eq, eval_pi_two, PMF.bind_map]
  simp_rw [steps_evalWith_noOracle, PMF.pure_map]
  rfl

/-- Convert a two-party inputless Boolean `MPC.Protocol 2 noOracleSpec` (with no self-messages,
honest agreement on the execution support, and causal `PrefixBackup` rules) into a
`TwoPartyCoinFlip sc.length`. -/
noncomputable def twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Fintype (Coins 0)] [Fintype (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1) :
    TwoPartyCoinFlip sc.length where
  Coins₀ := Coins 0
  Coins₁ := Coins 1
  coins₀ := ProbComp.eval (proto.sampleCoins 0)
  coins₁ := ProbComp.eval (proto.sampleCoins 1)
  sender t := roundSender (sc.get t)
  out₀ t c := backup.eval 0 t (prefixView t.val (mpcViews proto c 0))
  out₁ t c := backup.eval 1 t (prefixView t.val (mpcViews proto c 1))
  out₀_zero_indep := ⟨fun c₀ => backup.eval 0 0 ⟨(), c₀, ()⟩, fun _ _ => rfl⟩
  out₁_zero_indep :=
    ⟨fun c₁ => backup.eval 1 0 ⟨(), c₁, ()⟩, fun _ _ => by
      simp [prefixView, takeReceived, mpcViews, pairToFin2]⟩
  out₀_step_const t hs c := by
    have hne : (0 : Fin 2) ≠ roundReceiver (sc.get t) := by rw [← hs]; exact hneq t
    simpa [restrictPrefixView_prefixView] using
      backup.step_const_of_ne_receiver 0 t (prefixView (t.val + 1) (mpcViews proto c 0)) hne
  out₁_step_const t hs c := by
    have hne : (1 : Fin 2) ≠ roundReceiver (sc.get t) := by rw [← hs]; exact hneq t
    simpa [restrictPrefixView_prefixView] using
      backup.step_const_of_ne_receiver 1 t (prefixView (t.val + 1) (mpcViews proto c 1)) hne
  agreement c hc := by
    simp only [Fin.val_last, backup.final_eq]
    have hmem :
        (mpcViews proto c, fun i => proto.outputOfView i (mpcViews proto c i)) ∈
          (proto.evalWith noOracleWorld (fun _ => ())).support := by
      rw [protocol_evalWith_noOracle_two, PMF.mem_support_map_iff]
      exact ⟨c, hc, rfl⟩
    exact hagree _ hmem

/-- The `honestProb` of `twoPartyCoinFlipOfMpcProtocol` equals the real probability that party
`0` outputs `true` under `proto.evalWith noOracleWorld (fun _ => ())`. -/
theorem honestProb_twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Fintype (Coins 0)] [Fintype (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1) :
    (twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree).honestProb =
      (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 0) true).toReal := by
  let P := twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree
  change P.honestProb = _
  rw [protocol_evalWith_noOracle_two, PMF.map_comp, PMF.map_apply]
  dsimp only [Function.comp_def]
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  rw [ENNReal.toReal_sum (fun c _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hout : P.out₀ (Fin.last sc.length) c = proto.outputOfView 0 (mpcViews proto c 0) := by
    simpa only [P, twoPartyCoinFlipOfMpcProtocol, Fin.val_last] using
      backup.final_eq 0 (mpcViews proto c 0)
  rw [hout]
  by_cases hb : proto.outputOfView 0 (mpcViews proto c 0) = true
  · simp [hb, P, twoPartyCoinFlipOfMpcProtocol, TwoPartyCoinFlip.jointCoins]
    rfl
  · have hbf : proto.outputOfView 0 (mpcViews proto c 0) = false := Bool.eq_false_iff.mpr hb
    simp [hbf]

/-- **Cleve's Bias Lower Bound for `MPC.Protocol 2 noOracleSpec`**: every two-party inputless
Boolean protocol with causal prefix backups and honest agreement admits a fail-stop abort strategy
with bias at least `(1 - |2 * p - 1|) / (4 * sc.length + 2)`, where `p` is the honest probability
of outputting `true`. -/
theorem mpc_cleve_exists_biasing_abort
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Fintype (Coins 0)] [Fintype (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1) :
    let P := twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree
    let p := (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 0) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (1 - |2 * p - 1|) / (4 * sc.length + 2 : ℝ) ≤ P.honestBias strat := by
  dsimp only
  rw [← honestProb_twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree]
  exact cleve_exists_biasing_abort _

/-- **Impossibility of Fair Coin Flipping for `MPC.Protocol 2 noOracleSpec`**: for any schedule
`sc` without self-messages and any non-trivial target probability `p ∈ (0, 1)`, no two-party
inputless Boolean `MPC.Protocol 2 noOracleSpec` with causal prefix backups achieves honest output
probability `p` and bias strictly below `(1 - |2 * p - 1|) / (4 * sc.length + 2)`. -/
theorem not_exists_fair_mpc_twoParty_coinFlip
    (sc : Schedule 2 noOracleSpec)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ (Coins : Fin 2 → Type) (_ : Fintype (Coins 0)) (_ : Fintype (Coins 1))
        (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
        (backup : PrefixBackup proto)
        (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
          res.2 0 = res.2 1),
        (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 0) true).toReal = p ∧
        ∀ strat : AbortStrategy sc.length,
          (twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree).honestBias strat <
            (1 - |2 * p - 1|) / (4 * sc.length + 2 : ℝ) := by
  rintro ⟨Coins, hF0, hF1, proto, backup, hagree, hp, hfair⟩
  refine not_exists_fair_twoParty_coinFlip sc.length hp0 hp1
    ⟨twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree, ?_, hfair⟩
  rw [honestProb_twoPartyCoinFlipOfMpcProtocol, hp]

/-! ### Non-vacuity and sharpness examples: Blum's 2-message coin flip -/

private noncomputable def blumCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := Cslib.Probability.PMF.uniformOfFintype Bool
  coins₁ := Cslib.Probability.PMF.uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun c => c.1, fun c => c.1, fun c => xor c.1 c.2]
  out₁ := ![fun c => c.2, fun c => xor c.1 c.2, fun c => xor c.1 c.2]
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl
  agreement _ _ := rfl

/-- Blum's 2-message (`r = 2`) coin flip is balanced (`honestProb = 1 / 2`) and achieves explicit
fail-stop bias `1 / 4 ≥ 1 / 10 = 1 / (4 * 2 + 2)` when party `1` conditionally aborts before
round `1`. -/
example :
    blumCoinFlip.honestProb = 1 / 2 ∧
      blumCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 ∧
      (1 : ℝ) / (4 * 2 + 2) ≤ blumCoinFlip.honestBias (.condAbort 1 false) := by
  have hjoint : ∀ c : blumCoinFlip.Coins₀ × blumCoinFlip.Coins₁,
      (blumCoinFlip.jointCoins c).toReal = 1 / 4 := by
    have hu : ∀ b : Bool, (Cslib.Probability.PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
      intro b; simp
    intro c
    rw [TwoPartyCoinFlip.jointCoins_apply, ENNReal.toReal_mul]
    change (Cslib.Probability.PMF.uniformOfFintype Bool c.1).toReal *
      (Cslib.Probability.PMF.uniformOfFintype Bool c.2).toReal = 1 / 4
    rw [hu c.1, hu c.2]
    norm_num
  have hprob : blumCoinFlip.honestProb = 1 / 2 := by
    unfold TwoPartyCoinFlip.honestProb
    simp_rw [hjoint]
    change ∑ c : Bool × Bool, (1 / 4 : ℝ) * (if xor c.1 c.2 then 1 else 0) = 1 / 2
    simp [Fintype.sum_prod_type]
    norm_num
  have habort : blumCoinFlip.abortProb (.condAbort 1 false) = 3 / 4 := by
    unfold TwoPartyCoinFlip.abortProb
    simp_rw [hjoint]
    change ∑ c : Bool × Bool, (1 / 4 : ℝ) *
      (if (if xor c.1 c.2 = false then c.1 else xor c.1 c.2) then 1 else 0) = 3 / 4
    simp [Fintype.sum_prod_type]
    norm_num
  have hbias : blumCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestBias, habort, hprob]
    norm_num
  exact ⟨hprob, hbias, by rw [hbias]; norm_num⟩

private abbrev blumSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 Bool, .message 1 0 Bool]

private noncomputable def blumMpcProtocol :
    Protocol 2 noOracleSpec blumSchedule (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps :=
    .message (fun st => st.2)
      (.message (fun st => st.1.2)
        (.done fun i st =>
          match i with
          | 0 => xor st.1.1.2 (st.2 rfl)
          | 1 => xor (st.1.2 rfl) st.1.1.2))

private def blumPrefixBackup : PrefixBackup blumMpcProtocol where
  eval i t v :=
    match i, t, v with
    | 0, ⟨0, _⟩, v => v.coins
    | 0, ⟨1, _⟩, v => v.coins
    | 0, ⟨2, _⟩, v => xor v.coins (v.received.2.1 rfl)
    | 1, ⟨0, _⟩, v => v.coins
    | 1, ⟨1, _⟩, v => xor (v.received.1 rfl) v.coins
    | 1, ⟨2, _⟩, v => xor (v.received.1 rfl) v.coins
  step_const_of_ne_receiver i t v hne := by
    fin_cases i <;> fin_cases t
    · rfl
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · dsimp only [Fin.isValue, Fin.succ_one_eq_two, Fin.castSucc_one]
      rfl
  final_eq i v := by
    fin_cases i <;> rfl

/-- Concrete `MPC.Protocol 2 noOracleSpec` non-vacuity and sharpness witness via Blum's 2-message
protocol: honest agreement holds on the full execution support, honest output probability is
`1 / 2`, and the induced `TwoPartyCoinFlip 2` has bias `1 / 4 ≥ 1 / 10`. -/
example :
    ∃ (hneq : ∀ t : Fin blumSchedule.length,
        roundSender (blumSchedule.get t) ≠ roundReceiver (blumSchedule.get t))
      (hagree : ∀ res ∈ (blumMpcProtocol.evalWith noOracleWorld (fun _ => ())).support,
        res.2 0 = res.2 1),
      (twoPartyCoinFlipOfMpcProtocol blumMpcProtocol blumPrefixBackup hneq hagree).honestProb =
          1 / 2 ∧
        (twoPartyCoinFlipOfMpcProtocol blumMpcProtocol blumPrefixBackup hneq hagree).honestBias
            (.condAbort 1 false) = 1 / 4 := by
  have hneq : ∀ t : Fin blumSchedule.length,
      roundSender (blumSchedule.get t) ≠ roundReceiver (blumSchedule.get t) := by
    intro t; fin_cases t <;> decide
  have hagree : ∀ res ∈ (blumMpcProtocol.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1 := by
    intro res hres
    rw [protocol_evalWith_noOracle_two, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨⟨c₀, c₁⟩, _, rfl⟩
    rfl
  let P := twoPartyCoinFlipOfMpcProtocol blumMpcProtocol blumPrefixBackup hneq hagree
  have hjoint : ∀ c : P.Coins₀ × P.Coins₁, (P.jointCoins c).toReal = 1 / 4 := by
    have hu : ∀ b : Bool, (Cslib.Probability.PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
      intro b; simp
    intro c
    rw [TwoPartyCoinFlip.jointCoins_apply, ENNReal.toReal_mul]
    change (ProbComp.eval (ProbComp.uniform Bool) c.1).toReal *
      (ProbComp.eval (ProbComp.uniform Bool) c.2).toReal = 1 / 4
    rw [ProbComp.eval_uniform, hu c.1, hu c.2]
    norm_num
  have hprob : P.honestProb = 1 / 2 := by
    unfold TwoPartyCoinFlip.honestProb
    simp_rw [hjoint]
    change ∑ c : Bool × Bool, (1 / 4 : ℝ) * (if xor c.1 c.2 then 1 else 0) = 1 / 2
    simp [Fintype.sum_prod_type]
    norm_num
  have habort : P.abortProb (.condAbort 1 false) = 3 / 4 := by
    unfold TwoPartyCoinFlip.abortProb
    simp_rw [hjoint]
    change ∑ c : Bool × Bool, (1 / 4 : ℝ) *
      (if (if xor c.1 c.2 = false then c.1 else xor c.1 c.2) then 1 else 0) = 3 / 4
    simp [Fintype.sum_prod_type]
    norm_num
  refine ⟨hneq, hagree, hprob, ?_⟩
  change |P.abortProb (.condAbort 1 false) - P.honestProb| = 1 / 4
  rw [habort, hprob]
  norm_num

end PaperLib.InformationTheory.Cryptography.CoinFlipping
