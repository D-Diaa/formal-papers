/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.CuckooPSI
public import PaperLib.InformationTheory.Cryptography.ObliviousPRF.NRUnitCollision

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Setup-Averaged Security and Asymptotic Correctness of Cuckoo OPRF-PSI

Extends the bucketed cuckoo OPRF-PSI of `PaperLib.InformationTheory.Cryptography.ObliviousPRF`
(`cuckooOPRFPSIProtocol`, `n` independent unit-exponent Naor–Reingold keys) with:

1. **Setup-averaged `n`-key hybrid** (`multiKeyNRHopProg`, `advantage_bind_multiKeyNR_le_sum`):
   `ProbComp` realization of the single-key hop and a reduction of the setup-averaged `n`-key
   advantage to `n * L'` DDH-family advantages plus `2 * n * L' * E[1 / q]`.
2. **Fair-coin DDH-OT cuckoo PSI** (`cuckooOPRFPSIDDHOTProbProtocol`,
   `advantage_cuckooOPRFPSIDDHOTProb_le`): concrete `setupSemiHonestAdvantage` bound across all
   four coalitions over `PrimeOrderGroupFamily` with fair-coin Naor–Pinkas DDH-OT.
3. **Unconditional statistical correctness** (`nrUnitEval_eq_prob_le`,
   `nrUnitCuckooBin_collision_prob_le`, `nrUnitCuckooFlat_collision_prob_le`,
   `nrUnitCuckooPSI_error_prob_le_stat`, `nrUnitCuckooBinPSI_error_prob_le_stat`,
   `negligible_cuckooPSI_error_of_DDH`, `advantage_cuckooOPRFPSIDDHOTProb_ne_receiver_le`,
   `negligible_cuckooOPRFPSIDDHOTProb_ne_receiver_of_DDH`): per-bin `≤ 2 * k * |X| / q` and flat
   `≤ 2 * m * k * |X| / q` false-positive bounds with no PRF-advantage term, negligible under
   `F.DDH setup` alone, and plain-model non-receiver (`I ≠ {1}`) security from `F.DDH setup` alone.
4. **End-to-end vanishing total error** (`tendsto_cuckooPSI_total_error_bound_zero`,
   `tendsto_cuckooPSI_total_error_zero`, `tendsto_cuckooPSI_total_error_zero_three_nine_tenths`):
   placement failure plus conditioned correctness error tends to `0` for `k ≥ 3` and
   `0 ≤ α < SimpleGraph.cuckooThreshold k`.
5. **Non-vacuity witnesses** on `schnorrGroups` at `(p, q, g) = (23, 11, 2)`.

## Scope and modeling boundaries

* The PRF terms in `advantage_cuckooOPRFPSIDDHOTProb_le` are setup-averaged DDH-family advantages
  of explicit (unencoded) distinguishers; no PPT certificate is derived.
* In the end-to-end statements the hash family is a fixed parameter with a valid placement, while
  the placement-failure probability is measured on the random `k`-left-regular configuration; their
  sum is the usual union bound on the total failure probability.

## References

* M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious Pseudorandom
  Functions*, TCC 2005, LNCS 3378, Springer, 2005, pp. 303–324.
* M. Naor and O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*,
  Journal of the ACM 51(2), 2004, pp. 231–262.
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

/-! ### Generic averaging helpers -/

private theorem fin2_eq_empty_of_ne_asym {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (h0 : I ≠ {0}) (hu : I ≠ Finset.univ) : I = ∅ := by
  by_cases h0m : (0 : Fin 2) ∈ I <;> by_cases h1m : (1 : Fin 2) ∈ I
  · exact absurd (Finset.eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption) hu
  · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h0
  · exact absurd (by ext i; fin_cases i <;> simp [h0m, h1m]) h1
  · ext i; fin_cases i <;> simp [h0m, h1m]

private theorem pmf_bind_congr_support_asym {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  exact tsum_congr fun a => if ha : p a = 0 then by simp [ha]
    else by rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem advantage_map_le_of_eq_of_not_bad_asym {α β : Type} (p : PMF α) (f g : α → β)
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

private theorem advantage_bind_le_of_pointwise_asym {α : Type} (μ : PMF α) (f g : α → Game)
    (b : α → ℝ≥0∞) (hfin : ∑' a, μ a * b a ≠ ⊤)
    (hpt : ∀ a ∈ μ.support, f a true ≤ g a true + b a ∧ g a true ≤ f a true + b a) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ (∑' a, μ a * b a).toNNReal := by
  have hdir (u v : α → Game) (huv : ∀ a ∈ μ.support, u a true ≤ v a true + b a) :
      ((μ.bind u) true).toReal ≤ ((μ.bind v) true).toReal + (∑' a, μ a * b a).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) hfin]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hfin⟩) ?_
    simp only [PMF.bind_apply, ← tsum_add]
    exact tsum_le_tsum fun a => if ha : μ a = 0 then by simp [ha]
      else (mul_le_mul_of_nonneg_left (huv a ((PMF.mem_support_iff μ a).mpr ha)) zero_le).trans_eq
        (by ring)
  have h1 := hdir f g fun a ha => (hpt a ha).1; have h2 := hdir g f fun a ha => (hpt a ha).2
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  change |((μ.bind f) true).toReal - ((μ.bind g) true).toReal| ≤ (∑' a, μ a * b a).toReal
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem advantage_bind_le_mul_expected_inv_order_asym (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (c : ℕ) (f g : F.Desc → Game)
    (h : ∀ d ∈ setup.support, Game.advantage (f d) (g d) ≤ (c : ℝ≥0) / (F.order d : ℝ≥0)) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      (c : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hfin : ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq
      (by simp [PMF.tsum_coe]))
  have hsum : (∑' d, setup d * ((c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) =
      (c : ℝ≥0∞) * ∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun d => by ring
  refine (advantage_bind_le_of_pointwise_asym setup f g
    (fun d => (c : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)
    (hsum ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) fun d hd => ?_).trans_eq ?_
  · have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simpa only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hq0] using
      Game.apply_true_le_of_advantage_le (h d hd)
  · rw [hsum, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast]

private theorem advantage_bind_le_succProbability_asym {α : Type} (μ : PMF α) (f g h : α → Game)
    (hpt : ∀ a ∈ μ.support, Game.advantage (f a) (g a) ≤ Game.succProbability (h a)) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ Game.succProbability (μ.bind h) := by
  have hsum : (∑' a, μ a * h a true) = (μ.bind h) true := (PMF.bind_apply μ h true).symm
  refine (advantage_bind_le_of_pointwise_asym μ f g (fun a => h a true)
    (hsum ▸ PMF.apply_ne_top _ _) fun a ha => ?_).trans_eq (by rw [hsum])
  simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using
    Game.apply_true_le_of_advantage_le (hpt a ha)

/-! ### Section 1: `ProbComp` multi-key hybrid programs and the setup-averaged hybrid -/

section MultiKeyProg

variable {G : Type} [AddCommGroup G] (g : G) (q L' n : ℕ) [NeZero q] [Module (ZMod q) G]

/-- `ProbComp` program realizing `multiKeyNRHopTest` for a `ProbComp`-valued `n`-key test. -/
@[expose] noncomputable def multiKeyNRHopProg (t : ℕ)
    (test : (Fin n → BitString L' → G) → ProbComp Bool) (f : BitString L' → G) : ProbComp Bool :=
  if ht : t < n then do
    let ks ← ProbComp.uniform (Fin n → NRUnitKey q L')
    let Rs ← ProbComp.uniform (Fin n → BitString L' → ZMod q)
    test fun b =>
      if b.1 < t then (fun a => Rs b a • g) else if b = ⟨t, ht⟩ then f else nrUnitEval g (ks b)
  else pure false

/-- Exact law of `multiKeyNRHopProg`. -/
theorem eval_multiKeyNRHopProg (t : ℕ) (test : (Fin n → BitString L' → G) → ProbComp Bool)
    (f : BitString L' → G) :
    ProbComp.eval (multiKeyNRHopProg g q L' n t test f) =
      multiKeyNRHopTest g q L' n t (fun fs => ProbComp.eval (test fs)) f := by
  unfold multiKeyNRHopProg multiKeyNRHopTest
  split_ifs <;> simp [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

private theorem uniform_update_swap_asym {α : Type} [Fintype α] [Nonempty α]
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

private theorem multiKeyNRHybridGame_zero_asym (test : (Fin n → BitString L' → G) → PMF Bool) :
    multiKeyNRHybridGame g q L' n 0 test =
      (PMF.uniformOfFintype (Fin n → NRUnitKey q L')).bind fun ks =>
        test fun b => nrUnitEval g (ks b) := by
  unfold multiKeyNRHybridGame; congr 1; funext ks
  simp only [Nat.not_lt_zero, ↓reduceIte, PMF.bind_const]

private theorem multiKeyNRHybridGame_self_asym (test : (Fin n → BitString L' → G) → PMF Bool) :
    multiKeyNRHybridGame g q L' n n test =
      (PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
        test fun b a => Rs b a • g := by
  unfold multiKeyNRHybridGame; simp only [Fin.is_lt, ↓reduceIte, PMF.bind_const]

private theorem multiKeyNRHop_real_eq_asym {t : ℕ} (ht : t < n)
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
  exact uniform_update_swap_asym ⟨t, ht⟩ (fun ks : Fin n → NRUnitKey q L' =>
    (PMF.uniformOfFintype (Fin n → BitString L' → ZMod q)).bind fun Rs =>
      test fun b => if b.1 < t then (fun a => Rs b a • g) else nrUnitEval g (ks b))

private theorem multiKeyNRHop_ideal_eq_asym {t : ℕ} (ht : t < n)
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
  exact uniform_update_swap_asym ⟨t, ht⟩ (fun Rs : Fin n → BitString L' → ZMod q =>
    test fun b => if b.1 < t + 1 then (fun a => Rs b a • g) else nrUnitEval g (ks b))

end MultiKeyProg

/-- **Setup-averaged `n`-key Naor–Reingold hybrid reduction to DDH**: for any `ProbComp`-valued
`n`-key test family, the setup-averaged advantage between `n` independent `NRUnitKey` instances and
`n` independent random functions is at most `n * L'` DDH-family advantages plus
`2 * n * L'` times the expected inverse group order. -/
theorem advantage_bind_multiKeyNR_le_sum (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (nSec L' n : ℕ)
    (test : (nSec : ℕ) → (d : F.Desc) → (Fin n → BitString L' → F.Carrier d) → ProbComp Bool) :
    Game.advantage
        ((setup nSec).bind fun d =>
          (PMF.uniformOfFintype (Fin n → NRUnitKey (F.order d) L')).bind fun ks =>
            ProbComp.eval (test nSec d fun b => nrUnitEval (F.generator d) (ks b)))
        ((setup nSec).bind fun d =>
          (PMF.uniformOfFintype (Fin n → BitString L' → ZMod (F.order d))).bind fun Rs =>
            ProbComp.eval (test nSec d fun b a => Rs b a • F.generator d)) ≤
      (∑ t ∈ Finset.range n, ∑ j ∈ Finset.range L', ddhFamilyAdvantage F setup
        (nrFnHopDDHFamilyDistinguisher F (fun _ => L') j fun n' d =>
          multiKeyNRHopProg (F.generator d) (F.order d) L' n t (test n' d)) nSec) +
      ((2 * n * L' : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let T (d : F.Desc) (fs : Fin n → BitString L' → F.Carrier d) : PMF Bool :=
    ProbComp.eval (test nSec d fs)
  let H (t : ℕ) : Game := (setup nSec).bind fun d =>
    multiKeyNRHybridGame (F.generator d) (F.order d) L' n t (T d)
  have h0 : H 0 = (setup nSec).bind fun d =>
      (PMF.uniformOfFintype (Fin n → NRUnitKey (F.order d) L')).bind fun ks =>
        ProbComp.eval (test nSec d fun b => nrUnitEval (F.generator d) (ks b)) :=
    congrArg (PMF.bind (setup nSec)) (funext fun d => multiKeyNRHybridGame_zero_asym _ _ _ _ (T d))
  have hn : H n = (setup nSec).bind fun d =>
      (PMF.uniformOfFintype (Fin n → BitString L' → ZMod (F.order d))).bind fun Rs =>
        ProbComp.eval (test nSec d fun b a => Rs b a • F.generator d) :=
    congrArg (PMF.bind (setup nSec)) (funext fun d => multiKeyNRHybridGame_self_asym _ _ _ _ (T d))
  rw [← h0, ← hn]
  refine (Game.advantage_hybrid_le_sum H n).trans ?_
  have hstep (t : ℕ) (ht : t < n) : Game.advantage (H t) (H (t + 1)) ≤
      (∑ j ∈ Finset.range L', ddhFamilyAdvantage F setup
        (nrFnHopDDHFamilyDistinguisher F (fun _ => L') j fun n' d =>
          multiKeyNRHopProg (F.generator d) (F.order d) L' n t (test n' d)) nSec) +
      ((2 * L' : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have hreal : H t = (setup nSec).bind fun d => nrUnitFnRealGame F d L' (fun fn =>
        ProbComp.eval (multiKeyNRHopProg (F.generator d) (F.order d) L' n t (test nSec d) fn)) := by
      refine congrArg (PMF.bind (setup nSec)) (funext fun d => ?_)
      rw [← multiKeyNRHop_real_eq_asym _ _ _ _ ht (T d)]
      unfold nrUnitFnRealGame; simp only [eval_multiKeyNRHopProg, T]
    have hideal : H (t + 1) = (setup nSec).bind fun d => nrFnIdealGame F d L' (fun fn =>
        ProbComp.eval (multiKeyNRHopProg (F.generator d) (F.order d) L' n t (test nSec d) fn)) := by
      refine congrArg (PMF.bind (setup nSec)) (funext fun d => ?_)
      rw [← multiKeyNRHop_ideal_eq_asym _ _ _ _ ht (T d)]
      unfold nrFnIdealGame; simp only [eval_multiKeyNRHopProg, T]
    rw [hreal, hideal]
    exact advantage_bind_nrUnitFn_le_sum F setup nSec L' fun n' d =>
      multiKeyNRHopProg (F.generator d) (F.order d) L' n t (test n' d)
  refine (Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1; push_cast; ring


/-! ### Section 2: Setup-averaged fair-coin DDH-OT cuckoo OPRF-PSI -/

section CuckooPrivacyCopies

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]

private theorem cuckooOPRFPSIReceived_zero_eq_asym {n : ℕ} {K Q G : Type}
    (evals₁ evals₂ : Fin n → G) (msg₁ msg₂ : Finset G × ℕ) :
    cuckooOPRFPSIReceived (K := K) (Q := Q) evals₁ msg₁ 0 =
      cuckooOPRFPSIReceived (K := K) (Q := Q) evals₂ msg₂ 0 :=
  Prod.ext (Round.received_oracle_ext fun s hs => by fin_cases s <;> first | rfl | simp at hs)
    (Prod.ext (funext fun h => by simp at h) rfl)
private theorem idealJoint_cuckooOPRFPSISimOf_ne_receiver_asym {K X Q : Type} [DecidableEq X]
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
      (PartyView.ext rfl rfl (cuckooOPRFPSIReceived_zero_eq_asym _ _ _ _).symm)
  · by_cases hu : I = Finset.univ
    · subst hu
      simp only [cuckooOPRFPSISimOf, h1, h0, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]; rfl
    · have hemp : I = ∅ := fin2_eq_empty_of_ne_asym h1 h0 hu; subst hemp
      simp only [cuckooOPRFPSISimOf, h1, h0, hu, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map]
      symm; rw [PMF.map]; refine Eq.trans ?_ (PMF.bind_const (ProbComp.eval sampleKeys) _)
      congr 1; funext ks; exact congrArg PMF.pure (Prod.ext (funext fun i => nomatch i.2) rfl)
private theorem idealJoint_cuckooOPRFPSISimOf_receiver_asym {K X Q : Type} [Fintype Q]
    [DecidableEq X] [DecidableEq Q] {m n k : ℕ} (h : X → SimpleGraph.KSubset n k)
    (π : Fin m → Fin n)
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
private theorem advantage_cuckooOPRFPSIProtocolOf_ne_receiver_le_asym {K X Q : Type} [Finite K]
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
  rw [ProbComp.eval_bind,
    idealJoint_cuckooOPRFPSISimOf_ne_receiver_asym g q h π encode sampleKeys F h1,
    evalWith_cuckooOPRFPSIProtocolOf, PMF.map_comp]
  refine advantage_map_le_of_eq_of_not_bad_asym (ProbComp.eval sampleKeys) _ _
    (fun ks => decide (HasCuckooFlatCollision h π (fun b ox => F (ks b) (encode ox)) (x 0) (x 1)))
    D fun ks hnb => Prod.ext rfl (cuckooOPRFPSIOutputs_eq_psiAnswer_of_no_collision h π _ x hπ
      (of_decide_eq_false hnb)).symm
private theorem advantage_cuckooOPRFPSISimOf_receiver_rf_le_asym {K : Type} {L m n k : ℕ}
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
  rw [idealJoint_cuckooOPRFPSISimOf_receiver_asym g q h π (@optionToBitString L)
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
  exact (advantage_map_le_of_eq_of_not_bad_asym (PMF.uniformOfFintype _)
    (fun R => (mkView R, psiAnswer x))
    (fun R => (mkView R, cuckooOPRFPSIOutputs h π (fun b ox => R b (optionToBitString ox) • g) x))
    (fun R => decide (HasCuckooFlatCollision h π (fun b ox => R b (optionToBitString ox) • g)
      (x 0) (x 1))) D fun R hnb => Prod.ext rfl (cuckooOPRFPSIOutputs_eq_psiAnswer_of_no_collision
        h π _ x hπ (of_decide_eq_false hnb)).symm).trans
    (rfCuckooFlat_collision_prob_le hinj h π (x 0) (x 1))
/-- `ProbComp` program realizing `cuckooOPRFPSIPRFTest`. -/
@[expose] noncomputable def cuckooOPRFPSIPRFTestProg {L m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIProtocol g q L h π) I)
    (fs : Fin n → BitString (L + 1) → G) : ProbComp Bool :=
  let f : Fin n → Option (BitString L) → G := fun b ox => fs b (optionToBitString ox)
  if h1 : I = {1} then
    D (h1 ▸ singletonView ⟨x 1, (),
        cuckooOPRFPSIReceived (fun b => f b (cuckooTableQuery π (x 1) b))
          (cuckooFlatTags h f (x 0), (x 0).card) 1⟩, cuckooOPRFPSIOutputs h π f x)
  else pure (decide (HasCuckooFlatCollision h π f (x 0) (x 1)))

/-- Exact law of `cuckooOPRFPSIPRFTestProg`. -/
theorem eval_cuckooOPRFPSIPRFTestProg {L m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIProtocol g q L h π) I)
    (fs : Fin n → BitString (L + 1) → G) :
    ProbComp.eval (cuckooOPRFPSIPRFTestProg g q h π I x D fs) =
      cuckooOPRFPSIPRFTest g q h π I x D fs := by
  unfold cuckooOPRFPSIPRFTestProg cuckooOPRFPSIPRFTest
  split_ifs <;> rfl

end CuckooPrivacyCopies

section ProbDDHCuckooPSI

variable (F : PrimeOrderGroupFamily)

/-- Plain-model fair-coin `PrimeOrderGroupFamily` bucketed cuckoo OPRF-PSI over
`F.ddhOTProbProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (L B : ℕ)
    {m n k : ℕ} (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) :=
  (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed all-coalition simulator for `cuckooOPRFPSIDDHOTProbProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTProbSim (nSec : ℕ) (d : F.Desc) (L B : ℕ)
    {m n k : ℕ} (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (I : Finset (Fin 2)) :=
  composeSim (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
    (cuckooOPRFPSIGroupOTSim (F.generator d) (F.order d) L B h π I)
    (fun _ => ddhOTProbSimAll F nSec d)

/-- Lift a distinguisher against `cuckooOPRFPSIDDHOTProbProtocol` back to
`cuckooOPRFPSIProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher (nSec : ℕ)
    (d : F.Desc) (L B : ℕ) {m n k : ℕ} (h : BitString L → SimpleGraph.KSubset n k)
    (π : Fin m → Fin n) (I : Finset (Fin 2)) (x : (i : Fin 2) → PSIIn (BitString L) m i)
    (D : ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π) I) :
    ProtocolDistinguisher (cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π) I :=
  cuckooOPRFPSIGroupOTToMultiKeyDistinguisher (F.generator d) (F.order d) L B h π I x
    (composeDistinguisher (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
      (fun _ => ddhOTProbSimAll F nSec d) I x D)

/-- `(t, j)`-th `F.DDHDistinguisher` for `cuckooOPRFPSIDDHOTProbProtocol`: depth-`j`
Naor–Reingold prefix hop inside the `t`-th key hop of the `n`-key hybrid. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTProbPRFHopDistinguisher (L B : ℕ) {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) m i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π) I)
    (t j : ℕ) : F.DDHDistinguisher :=
  nrFnHopDDHFamilyDistinguisher F (fun _ => L + 1) j fun nSec d =>
    multiKeyNRHopProg (F.generator d) (F.order d) (L + 1) n t
      (cuckooOPRFPSIPRFTestProg (F.generator d) (F.order d) h π I (x nSec d)
        (cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher F nSec d L B h π I (x nSec d)
          (D nSec d)))

/-- Programmatic `j`-th DDH-OT round environment for `cuckooOPRFPSIDDHOTProbProtocol`. -/
@[expose] noncomputable def cuckooOPRFPSIDDHOTProbOTRoundEnv (L B : ℕ) {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) (I : Finset (Fin 2))
    (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) m i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π) I)
    (j nSec : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
    (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol nSec d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j

private theorem setupDep_cuckooOPRFPSIGroupOT_eq_asym (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    {m n k : ℕ} (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (I : Finset (Fin 2)) (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) m i)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π) I) :
    setupSemiHonestAdvantageDep (setup nSec)
      (fun d => cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
      (fun d => otWorld (F.Carrier d)) (fun _ => psiFunctionality) I
      (fun d => cuckooOPRFPSIGroupOTSim (F.generator d) (F.order d) L B h π I) (x nSec)
      (fun d => composeDistinguisher
        (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
        (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d)) =
      Game.advantage
        ((setup nSec).bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
          (cuckooOPRFPSISim (F.generator d) (F.order d) L h π I) (x nSec d))).bind
          fun r => ProbComp.eval (cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher F nSec d L B h π I
            (x nSec d) (D nSec d) r))
        ((setup nSec).bind fun d =>
          ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π).realJoint
            (multiKeyOPRFWorld (nrUnitEval (F.generator d))) I (x nSec d)).bind
          fun r => ProbComp.eval (cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher F nSec d L B h π I
            (x nSec d) (D nSec d) r)) := by
  let Dgot (d : F.Desc) :=
    composeDistinguisher (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
      (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d)
  let Dseq (d : F.Desc) :=
    composeDistinguisher (cuckooOPRFPSISeqOPRFProtocol (F.generator d) (F.order d) L h π)
      (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) (L + 1) B) I (x nSec d) (Dgot d)
  unfold setupSemiHonestAdvantageDep; congr 1
  · refine pmf_bind_congr_support_asym _ fun d _ => ?_
    have h1 := eval_idealJoint_composeSim_bind
      (cuckooOPRFPSISeqOPRFProtocol (F.generator d) (F.order d) L h π) psiFunctionality I
      (cuckooOPRFPSISeqOPRFSim (F.generator d) (F.order d) L h π I)
      (fun _ => fiprOPRFGroupOTSim (F.generator d) (F.order d) (L + 1) B) (x nSec d) (Dgot d)
    have h2 := eval_idealJoint_composeSim_bind
      (cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π)
      psiFunctionality I (cuckooOPRFPSISim (F.generator d) (F.order d) L h π I)
      (fun _ => seqMultiKeyOPRFSim n (NRUnitKey (F.order d) (L + 1)) (BitString (L + 1))
        (F.Carrier d)) (x nSec d) (Dseq d)
    dsimp only [cuckooOPRFPSIGroupOTSim, cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher,
      cuckooOPRFPSIGroupOTToMultiKeyDistinguisher, Dseq, Dgot]
    simpa only [ProbComp.eval_bind] using h1.trans h2
  · refine pmf_bind_congr_support_asym _ fun d hd => (Protocol.bind_realJoint_compose
      (P := cuckooOPRFPSISeqOPRFProtocol (F.generator d) (F.order d) L h π)
      (W₁ := oprfWorld (nrUnitEval (F.generator d))) (W₂ := otWorld (F.Carrier d))
      (fun _ => perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd))
      I (x nSec d) (Dgot d)).trans (Protocol.bind_realJoint_compose
        (P := cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π)
        (W₁ := multiKeyOPRFWorld (nrUnitEval (F.generator d)))
        (W₂ := oprfWorld (nrUnitEval (F.generator d)))
        (fun _ => perfectSemiHonestPrivate_seqMultiKeyOPRF n (nrUnitEval (F.generator d)))
        I (x nSec d) (Dseq d))

/-- **Concrete setup-averaged plain-model security of `cuckooOPRFPSIDDHOTProbProtocol`** across
all four coalitions: `n * (L + 1)` DDH-family Naor–Reingold hops, `(2 * n * (L + 1) + m * k * maxX)`
times the expected inverse group order, and `n * ((L + 1) * B)` fair-coin DDH-OT rounds. -/
theorem advantage_cuckooOPRFPSIDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec L B maxX : ℕ)
    {m n k : ℕ} (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (I : Finset (Fin 2)) (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) m i)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (hX : ∀ d ∈ (setup nSec).support, (x nSec d 0).card ≤ maxX)
    (hπ : ∀ d ∈ (setup nSec).support, IsCuckooPlacement h (x nSec d 1) π)
    (hy : I = {1} → ∀ d ∈ (setup nSec).support, Function.Injective (x nSec d 1))
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => cuckooOPRFPSIDDHOTProbSim F nSec d L B h π I) (x nSec) (D nSec) ≤
      (∑ t ∈ Finset.range n, ∑ j ∈ Finset.range (L + 1), ddhFamilyAdvantage F setup
        (cuckooOPRFPSIDDHOTProbPRFHopDistinguisher F L B h π I x D t j) nSec) +
      ((2 * n * (L + 1) + m * k * maxX : ℕ) : ℝ≥0) *
        (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      if I = {1} then
        (∑ j ∈ Finset.range (n * ((L + 1) * B)), ddhFamilyAdvantage F setup
          (F.roundEnvToDDHDistinguisher (cuckooOPRFPSIDDHOTProbOTRoundEnv F L B h π I x D j))
            nSec) + ((n * ((L + 1) * B) : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then ((n * ((L + 1) * B) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hcomp := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (n * ((L + 1) * B))
    (fun d => cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
    (fun _ => psiFunctionality)
    (fun d => cuckooOPRFPSIGroupOTSim (F.generator d) (F.order d) L B h π)
    (fun d => le_of_eq (oracleRounds_cuckooOPRFPSIGroupOTSchedule (F.Carrier d) (F.order d) L B n))
    (fun d => allReflOracleRounds_cuckooOPRFPSIGroupOTSchedule (F.Carrier d) (F.order d) L B n)
    I x D
  refine hcomp.trans (add_le_add ?_ le_rfl)
  let E : ℝ≥0 := (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  let Dgot (d : F.Desc) :=
    composeDistinguisher (cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
      (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d)
  let Dmk (d : F.Desc) :=
    cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher F nSec d L B h π I (x nSec d) (D nSec d)
  let T (d : F.Desc) := cuckooOPRFPSIPRFTest (F.generator d) (F.order d) h π I (x nSec d) (Dmk d)
  let gNR : Game := (setup nSec).bind fun d =>
    (PMF.uniformOfFintype (Fin n → NRUnitKey (F.order d) (L + 1))).bind fun ks =>
      T d fun b => nrUnitEval (F.generator d) (ks b)
  let gRF : Game := (setup nSec).bind fun d =>
    (PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod (F.order d))).bind fun Rs =>
      T d fun b a => Rs b a • F.generator d
  have hprf : Game.advantage gNR gRF ≤
      (∑ t ∈ Finset.range n, ∑ j ∈ Finset.range (L + 1), ddhFamilyAdvantage F setup
        (cuckooOPRFPSIDDHOTProbPRFHopDistinguisher F L B h π I x D t j) nSec) +
      ((2 * n * (L + 1) : ℕ) : ℝ≥0) * E := by
    have := advantage_bind_multiKeyNR_le_sum F setup nSec (L + 1) n fun n' d =>
      cuckooOPRFPSIPRFTestProg (F.generator d) (F.order d) h π I (x n' d)
        (cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher F n' d L B h π I (x n' d) (D n' d))
    simp only [eval_cuckooOPRFPSIPRFTestProg] at this; exact this
  have houter_eq : setupSemiHonestAdvantageDep (setup nSec)
      (fun d => cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
      (fun d => otWorld (F.Carrier d)) (fun _ => psiFunctionality) I
      (fun d => cuckooOPRFPSIGroupOTSim (F.generator d) (F.order d) L B h π I) (x nSec) Dgot =
      Game.advantage
        ((setup nSec).bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
          (cuckooOPRFPSISim (F.generator d) (F.order d) L h π I) (x nSec d))).bind
          fun r => ProbComp.eval (Dmk d r))
        ((setup nSec).bind fun d =>
          ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π).realJoint
            (multiKeyOPRFWorld (nrUnitEval (F.generator d))) I (x nSec d)).bind
          fun r => ProbComp.eval (Dmk d r)) := by
    exact setupDep_cuckooOPRFPSIGroupOT_eq_asym F setup nSec L B h π I x hB D
  rw [houter_eq]
  by_cases h1 : I = {1}
  · subst h1
    have hreal_eq : ((setup nSec).bind fun d =>
          ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π).realJoint
            (multiKeyOPRFWorld (nrUnitEval (F.generator d))) {1} (x nSec d)).bind
            fun r => ProbComp.eval (Dmk d r)) = gNR := by
      refine congrArg (PMF.bind (setup nSec)) (funext fun d => ?_)
      unfold Protocol.realJoint cuckooOPRFPSIProtocol
      rw [evalWith_cuckooOPRFPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.bind_map]
      congr 1; funext ks
      simp [Function.comp_def, Prod.map_apply, T, cuckooOPRFPSIPRFTest, restrict_singleton]
    have hmid_le : Game.advantage ((setup nSec).bind fun d => (ProbComp.eval
          (idealJoint psiFunctionality {1} (cuckooOPRFPSISim (F.generator d) (F.order d) L h π {1})
            (x nSec d))).bind fun r => ProbComp.eval (Dmk d r)) gRF ≤
        ((m * k * maxX : ℕ) : ℝ≥0) * E := by
      refine advantage_bind_le_mul_expected_inv_order_asym F (setup nSec) (m * k * maxX) _ _
        fun d hd => ?_
      have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
      have hmul : ((m * k * (x nSec d 0).card : ℕ) : ℝ≥0) ≤ ((m * k * maxX : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.mul_le_mul_left (m * k) (hX d hd)
      refine le_trans ?_ (div_le_div_of_nonneg_right hmul zero_le)
      simpa only [T, cuckooOPRFPSIPRFTest, ↓reduceDIte, cuckooOPRFPSISim] using
        advantage_cuckooOPRFPSISimOf_receiver_rf_le_asym (F.generator d) (F.order d)
          (smul_injective_of_prime (F.generator_ne_zero d)) h π
          (ProbComp.uniform (Fin n → NRUnitKey (F.order d) (L + 1)))
          (nrUnitEval (F.generator d)) (x nSec d) (hπ d hd) (hy rfl d hd) (Dmk d)
    rw [hreal_eq]; refine (Game.advantage_triangle _ gRF _).trans ?_
    rw [Game.advantage_comm gRF]; refine (add_le_add hmid_le hprf).trans_eq ?_; push_cast; ring
  · have hle_cc : Game.advantage
        ((setup nSec).bind fun d => (ProbComp.eval (idealJoint psiFunctionality I
          (cuckooOPRFPSISim (F.generator d) (F.order d) L h π I) (x nSec d))).bind
          fun r => ProbComp.eval (Dmk d r))
        ((setup nSec).bind fun d =>
          ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π).realJoint
            (multiKeyOPRFWorld (nrUnitEval (F.generator d))) I (x nSec d)).bind
          fun r => ProbComp.eval (Dmk d r)) ≤ Game.succProbability gNR :=
      advantage_bind_le_succProbability_asym (setup nSec) _ _ _ fun d hd => by
        have hstep := advantage_cuckooOPRFPSIProtocolOf_ne_receiver_le_asym (F.generator d)
          (F.order d) h π (@optionToBitString L)
          (ProbComp.uniform (Fin n → NRUnitKey (F.order d) (L + 1))) (nrUnitEval (F.generator d))
          h1 (x nSec d) (hπ d hd) (Dmk d)
        unfold semiHonestAdvantage at hstep
        rw [ProbComp.eval_bind, ProbComp.eval_uniform] at hstep
        refine hstep.trans_eq (congrArg Game.succProbability ?_)
        congr 1; funext ks; simp [T, cuckooOPRFPSIPRFTest, h1]
    have hrf_le : Game.succProbability gRF ≤ ((m * k * maxX : ℕ) : ℝ≥0) * E := by
      have hbind := advantage_bind_le_mul_expected_inv_order_asym F (setup nSec) (m * k * maxX)
        (fun d => (PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod (F.order d))).bind
          fun Rs => T d fun b a => Rs b a • F.generator d)
        (fun _ => PMF.pure false) fun d hd => by
        rw [Game.advantage_pure_false]; have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
        have heq_cc : ((PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod (F.order d))).bind
            fun Rs => T d fun b a => Rs b a • F.generator d) =
            (PMF.uniformOfFintype (Fin n → BitString (L + 1) → ZMod (F.order d))).bind fun R =>
              cuckooFlatCollisionTest h π (x nSec d 0) (x nSec d 1)
                (fun b a => R b a • F.generator d) := by
          congr 1; funext R; simp [T, cuckooOPRFPSIPRFTest, h1, cuckooFlatCollisionTest]
        rw [heq_cc]
        exact (rfCuckooFlat_collision_prob_le (smul_injective_of_prime (F.generator_ne_zero d))
          h π (x nSec d 0) (x nSec d 1)).trans (div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_left (m * k) (hX d hd)) zero_le)
      simpa only [PMF.bind_const, Game.advantage_pure_false] using hbind
    refine hle_cc.trans ((Game.succProbability_le_add_of_advantage_le hprf).trans ?_)
    refine (add_le_add hrf_le le_rfl).trans_eq ?_; push_cast; ring

end ProbDDHCuckooPSI


/-! ### Section 3: Unconditional statistical correctness of `NRUnitKey` cuckoo OPRF-PSI -/

private theorem uniform_bind_decide_le_sum_asym {α ι : Type} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] (S : Finset ι) (E : ι → α → Prop)
    [∀ j, DecidablePred (E j)] (hcov : ∀ a, P a → ∃ j ∈ S, E j a) :
    ((PMF.uniformOfFintype α).bind fun a => PMF.pure (decide (P a))) true ≤
      ∑ j ∈ S, ((PMF.uniformOfFintype α).bind fun a => PMF.pure (decide (E j a))) true := by
  simp only [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hP : P a
  · obtain ⟨j, hj, hE⟩ := hcov a hP
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j =>
      PMF.uniformOfFintype α a * PMF.pure (decide (E j a)) true) (fun _ _ => zero_le) hj)
    simp [hP, hE]
  · simp [hP]

private theorem bind_apply_le_of_forall_asym {α β : Type} (μ : PMF α) (p : α → PMF β) (b : β)
    (ε : ℝ≥0∞) (h : ∀ a, p a b ≤ ε) : (μ.bind p) b ≤ ε := by
  rw [PMF.bind_apply]
  calc ∑' a, μ a * p a b ≤ ∑' a, μ a * ε :=
        tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem uniform_pi_bind_decide_le_asym {K : Type} [Fintype K] [Nonempty K] {n : ℕ}
    (b : Fin n) (E : (Fin n → K) → Prop) [DecidablePred E] (ε : ℝ≥0∞)
    (h : ∀ f : Fin n → K, ((PMF.uniformOfFintype K).bind fun a =>
      PMF.pure (decide (E (Function.update f b a)))) true ≤ ε) :
    ((PMF.uniformOfFintype (Fin n → K)).bind fun ks => PMF.pure (decide (E ks))) true ≤ ε := by
  rw [← uniform_update_swap_asym b (fun ks => PMF.pure (decide (E ks))), PMF.bind_comm]
  exact bind_apply_le_of_forall_asym _ _ _ _ h

private theorem uniform_bind_decide_apply_true_asym {α : Type} [Fintype α] [Nonempty α]
    (E : α → Prop) [DecidablePred E] :
    ((PMF.uniformOfFintype α).bind fun k => PMF.pure (decide (E k))) true =
      (Fintype.card {k // E k} : ℝ≥0∞) / Fintype.card α := by
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype]
  rw [← Finset.mul_sum, Fintype.card_subtype, ENNReal.div_eq_inv_mul]
  congr 1
  simp [Finset.sum_boole]

private theorem two_div_bound_asym {q : ℕ} (S : ℕ) (c : ℕ) (hS : S ≤ c)
    (hq0 : (q : ℝ≥0) ≠ 0) :
    (S : ℝ≥0∞) * (2 / (q : ℝ≥0∞)) ≤ ((((2 * c : ℕ) : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div hq0, ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul]
  have : (S : ℝ≥0∞) ≤ c := by exact_mod_cast hS
  calc (S : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * 2) ≤ (c : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * 2) := by gcongr
    _ = (q : ℝ≥0∞)⁻¹ * ((2 * c : ℕ) : ℝ≥0∞) := by push_cast; ring

section StatCorrectness

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} [Fact q.Prime] [Module (ZMod q) G]

/-- **Point-hitting probability of `nrUnitEval`**: for prime `q`, nonzero `g`, any input `u` and
any target `c`, a uniform key `k : NRUnitKey q L` gives `nrUnitEval g k u = c` with probability at
most `1 / q` (the outer exponent `k.1` is uniform and the unit product is invertible). -/
theorem nrUnitEval_eq_prob_le {L : ℕ} {g : G} (hg : g ≠ 0) (u : BitString L) (c : G) :
    ((PMF.uniformOfFintype (NRUnitKey q L)).bind fun k =>
      PMF.pure (decide (nrUnitEval g k u = c))) true ≤ 1 / (q : ℝ≥0∞) := by
  rw [uniform_bind_decide_apply_true_asym]
  have hinj : Function.Injective
      (fun k : {k : NRUnitKey q L // nrUnitEval g k u = c} => k.1.2) := by
    rintro ⟨⟨a, v⟩, ha⟩ ⟨⟨b, w⟩, hb⟩ hvw
    simp only at hvw; subst hvw
    have hexp : nrUnitExp (a, v) u = nrUnitExp (b, v) u :=
      smul_injective_of_prime hg (ha.trans hb.symm)
    have hP : (∏ i : Fin L, if u i then (v i : ZMod q) else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> simp [Units.ne_zero]
    have hab : a = b := mul_right_cancel₀ hP hexp
    subst hab; rfl
  have hle := Fintype.card_le_of_injective _ hinj
  have hU : (Fintype.card (Fin L → (ZMod q)ˣ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  calc (Fintype.card {k : NRUnitKey q L // nrUnitEval g k u = c} : ℝ≥0∞) /
        ((q : ℝ≥0∞) * Fintype.card (Fin L → (ZMod q)ˣ))
      ≤ (Fintype.card (Fin L → (ZMod q)ˣ) : ℝ≥0∞) /
          ((q : ℝ≥0∞) * Fintype.card (Fin L → (ZMod q)ˣ)) := by gcongr
    _ = 1 / (q : ℝ≥0∞) := by
      simpa using ENNReal.mul_div_mul_right 1 (q : ℝ≥0∞) hU (ENNReal.natCast_ne_top _)

/-- **Statistical per-bin false-positive bound `≤ 2 * k * |X| / q`** for `n` independent
`NRUnitKey` instances (no PRF-advantage term): by injectivity of `π`, receiver items probe at most
`k * |X|` same-key sender pairs, each colliding with probability exactly `2 / q`. -/
theorem nrUnitCuckooBin_collision_prob_le {L m n k : ℕ} {g : G} (hg : g ≠ 0)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (X : Finset (BitString L)) (y : Fin m → BitString L) (hπ : Function.Injective π) :
    Game.succProbability ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
        PMF.pure (decide (HasCuckooBinCollision h π
          (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) X y))) ≤
      ((2 * k * X.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  let S : Finset (Σ _ : Fin m, BitString L) := Finset.univ.sigma fun i => cuckooBucket X h (π i)
  let E (p : Σ _ : Fin m, BitString L) (ks : Fin n → NRUnitKey q (L + 1)) : Prop :=
    y p.1 ∉ X ∧ nrUnitEval g (ks (π p.1)) (optionToBitString (some (y p.1))) =
      nrUnitEval g (ks (π p.1)) (optionToBitString (some p.2))
  have hcov : ∀ ks, HasCuckooBinCollision h π
      (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) X y → ∃ p ∈ S, E p ks := by
    rintro ks ⟨i, hyi, x, hx, heq⟩
    exact ⟨⟨i, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hx⟩, hyi, heq⟩
  have hterm (p : Σ _ : Fin m, BitString L) (hp : p ∈ S) :
      ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
        PMF.pure (decide (E p ks))) true ≤ 2 / (q : ℝ≥0∞) := by
    refine uniform_pi_bind_decide_le_asym (π p.1) (E p) _ fun f => ?_
    have hxX : p.2 ∈ X := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
    by_cases hyi : y p.1 ∈ X
    · simp [E, hyi]
    · have hne : optionToBitString (some (y p.1)) ≠ optionToBitString (some p.2) :=
        fun heq => hyi (Option.some_injective _ (optionToBitString_injective heq) ▸ hxX)
      simpa [E, hyi] using (nrUnitEval_collision_prob_eq (q := q) hg hne).le
  have hmass : ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
      PMF.pure (decide (HasCuckooBinCollision h π
        (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) X y))) true ≤
      ((((2 * (k * X.card) : ℕ) : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    refine (uniform_bind_decide_le_sum_asym _ S E hcov).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine two_div_bound_asym _ _ ?_ hq0
    rw [Finset.card_sigma, ← sum_card_cuckooBucket X h]
    calc ∑ i : Fin m, (cuckooBucket X h (π i)).card
        = ∑ b ∈ Finset.univ.image π, (cuckooBucket X h b).card :=
          (Finset.sum_image (f := fun b => (cuckooBucket X h b).card)
            fun i _ j _ hij => hπ hij).symm
      _ ≤ ∑ b : Fin n, (cuckooBucket X h b).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [mul_assoc]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmass).trans_eq (ENNReal.toNNReal_coe _)

/-- **Statistical flat-union false-positive bound `≤ 2 * m * k * |X| / q`** for `n` independent
`NRUnitKey` instances (no PRF-advantage term): same-key pairs collide with probability `2 / q` and
cross-key pairs with probability at most `1 / q`. -/
theorem nrUnitCuckooFlat_collision_prob_le {L m n k : ℕ} {g : G} (hg : g ≠ 0)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (X : Finset (BitString L)) (y : Fin m → BitString L) :
    Game.succProbability ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
        cuckooFlatCollisionTest h π X y (fun b => nrUnitEval g (ks b))) ≤
      ((2 * m * k * X.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hq1 : (1 : ℝ≥0∞) / q ≤ 2 / q := ENNReal.div_le_div_right (by norm_num) _
  let S : Finset (Fin m × Σ _ : Fin n, BitString L) :=
    Finset.univ ×ˢ (Finset.univ.sigma fun b => cuckooBucket X h b)
  let E (p : Fin m × Σ _ : Fin n, BitString L) (ks : Fin n → NRUnitKey q (L + 1)) : Prop :=
    y p.1 ∉ X ∧ nrUnitEval g (ks (π p.1)) (optionToBitString (some (y p.1))) =
      nrUnitEval g (ks p.2.1) (optionToBitString (some p.2.2))
  have hcov : ∀ ks, HasCuckooFlatCollision h π
      (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) X y → ∃ p ∈ S, E p ks := by
    rintro ks ⟨i, hyi, b, x, hx, heq⟩
    exact ⟨(i, ⟨b, x⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hx⟩⟩, hyi, heq⟩
  have hterm (p : Fin m × Σ _ : Fin n, BitString L) (hp : p ∈ S) :
      ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
        PMF.pure (decide (E p ks))) true ≤ 2 / (q : ℝ≥0∞) := by
    refine uniform_pi_bind_decide_le_asym (π p.1) (E p) _ fun f => ?_
    have hxX : p.2.2 ∈ X :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_product.mp hp).2).2).1
    by_cases hyi : y p.1 ∈ X
    · simp [E, hyi]
    · by_cases hb : p.2.1 = π p.1
      · have hne : optionToBitString (some (y p.1)) ≠ optionToBitString (some p.2.2) :=
          fun heq => hyi (Option.some_injective _ (optionToBitString_injective heq) ▸ hxX)
        simpa [E, hyi, hb] using (nrUnitEval_collision_prob_eq (q := q) hg hne).le
      · simpa [E, hyi, Function.update_of_ne hb] using
          (nrUnitEval_eq_prob_le (q := q) hg (optionToBitString (some (y p.1)))
            (nrUnitEval g (f p.2.1) (optionToBitString (some p.2.2)))).trans hq1
  have hmass : ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
      cuckooFlatCollisionTest h π X y (fun b => nrUnitEval g (ks b))) true ≤
      ((((2 * (m * (k * X.card)) : ℕ) : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    refine (uniform_bind_decide_le_sum_asym _ S E hcov).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine two_div_bound_asym _ _ (le_of_eq ?_) hq0
    rw [Finset.card_product, Finset.card_sigma, sum_card_cuckooBucket X h, Finset.card_univ,
      Fintype.card_fin]
  have h2 : 2 * m * k * X.card = 2 * (m * (k * X.card)) := by ring
  rw [h2]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmass).trans_eq (ENNReal.toNNReal_coe _)

/-- **Unconditional statistical correctness of `cuckooOPRFPSIProtocol`**: for any valid placement,
the receiver's output differs from `psiAnswer` with probability at most `2 * m * k * |x 0| / q`,
with no PRF-advantage term (strengthening `nrUnitCuckooPSI_error_prob_le`). -/
theorem nrUnitCuckooPSI_error_prob_le_stat {L m n k : ℕ} {g : G} (hg : g ≠ 0)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (x : (i : Fin 2) → PSIIn (BitString L) m i) (hπ : IsCuckooPlacement h (x 1) π) :
    Game.succProbability (((cuckooOPRFPSIProtocol g q L h π).evalWith
          (multiKeyOPRFWorld (nrUnitEval g)) x).map fun r => decide (r.2 1 ≠ psiAnswer x 1)) ≤
      ((2 * m * k * (x 0).card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  refine le_trans (Game.succProbability_mono ?_)
    (nrUnitCuckooFlat_collision_prob_le hg h π (x 0) (x 1))
  unfold cuckooOPRFPSIProtocol
  rw [evalWith_cuckooOPRFPSIProtocolOf, ProbComp.eval_uniform, PMF.map_comp, PMF.map]
  simp only [PMF.bind_apply, cuckooFlatCollisionTest]
  refine tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hcc : HasCuckooFlatCollision h π
      (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) (x 0) (x 1)
  · simp only [hcc, decide_true, PMF.pure_apply, ↓reduceIte]; exact PMF.coe_le_one _ _
  · have hout := cuckooFlat_output_eq_of_no_collision h π
      (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) (x 0) (x 1) hπ hcc
    have heq : (cuckooOPRFPSIOutputs h π
        (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) x 1) = psiAnswer x 1 := hout
    simp [heq, PMF.pure_apply]

/-- **Unconditional statistical per-bin lookup correctness**: for any valid placement, per-bin
lookup `cuckooBinReceiverOut` differs from `(X ∩ Y, |X|)` with probability at most
`2 * k * |X| / q`, independently of `m`. -/
theorem nrUnitCuckooBinPSI_error_prob_le_stat {L m n k : ℕ} {g : G} (hg : g ≠ 0)
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n)
    (X : Finset (BitString L)) (y : Fin m → BitString L) (hπ : IsCuckooPlacement h y π) :
    Game.succProbability ((PMF.uniformOfFintype (Fin n → NRUnitKey q (L + 1))).bind fun ks =>
        let f : Fin n → Option (BitString L) → G :=
          fun b ox => nrUnitEval g (ks b) (optionToBitString ox)
        PMF.pure (decide (cuckooBinReceiverOut π y (fun b => f b (cuckooTableQuery π y b))
          (cuckooBinTags h f X) X.card ≠ (X ∩ Finset.univ.image y, X.card)))) ≤
      ((2 * k * X.card : ℕ) : ℝ≥0) / (q : ℝ≥0) := by
  refine le_trans (Game.succProbability_mono ?_)
    (nrUnitCuckooBin_collision_prob_le hg h π X y hπ.1)
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hcc : HasCuckooBinCollision h π
      (fun b ox => nrUnitEval g (ks b) (optionToBitString ox)) X y
  · simp only [hcc, decide_true, PMF.pure_apply, ↓reduceIte]; split_ifs <;> simp
  · simp [cuckooBin_output_eq_of_no_collision h π _ X y hπ hcc]

end StatCorrectness


/-! ### Section 4: Asymptotic correctness from `F.DDH setup` and end-to-end vanishing error -/

/-- **Setup-averaged statistical correctness of `cuckooOPRFPSIProtocol`**: for a valid placement
and `|x 0| ≤ maxX` on the setup support, the setup-averaged error is at most
`2 * m * k * maxX` times the expected inverse group order. -/
theorem cuckooPSI_error_le_mul_expected_inv_order (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) {L m n k : ℕ} (maxX : ℕ) (h : BitString L → SimpleGraph.KSubset n k)
    (π : Fin m → Fin n) (x : (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) m i)
    (hX : ∀ d ∈ setup.support, (x d 0).card ≤ maxX)
    (hπ : ∀ d ∈ setup.support, IsCuckooPlacement h (x d 1) π) :
    Game.succProbability (setup.bind fun d =>
      ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) L h π).evalWith
        (multiKeyOPRFWorld (nrUnitEval (F.generator d))) (x d)).map fun r =>
          decide (r.2 1 ≠ psiAnswer (x d) 1)) ≤
      ((2 * m * k * maxX : ℕ) : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine succProbability_bind_le_mul_expected_inv_order F setup (2 * m * k * maxX) _
    fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (nrUnitCuckooPSI_error_prob_le_stat (F.generator_ne_zero d) h π (x d) (hπ d hd)).trans ?_
  gcongr
  exact hX d hd

/-- **Cuckoo OPRF-PSI correctness from `F.DDH setup` alone**: for polynomially bounded `m`, `k`,
`maxX`, valid placements and `|x 0| ≤ maxX` on the setup support, the setup-averaged probability
that the receiver output differs from `psiAnswer` is negligible (no PRF-advantage term). -/
theorem negligible_cuckooPSI_error_of_DDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {L m n k maxX : ℕ → ℕ}
    (hm : PolynomiallyBounded m) (hk : PolynomiallyBounded k) (hmaxX : PolynomiallyBounded maxX)
    (h : (s : ℕ) → BitString (L s) → SimpleGraph.KSubset (n s) (k s))
    (π : (s : ℕ) → Fin (m s) → Fin (n s))
    (x : (s : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L s)) (m s) i)
    (hX : ∀ s, ∀ d ∈ (setup s).support, (x s d 0).card ≤ maxX s)
    (hπ : ∀ s, ∀ d ∈ (setup s).support, IsCuckooPlacement (h s) (x s d 1) (π s)) :
    Negligible fun s => Game.succProbability ((setup s).bind fun d =>
      ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) (L s) (h s) (π s)).evalWith
        (multiKeyOPRFWorld (nrUnitEval (F.generator d))) (x s d)).map fun r =>
          decide (r.2 1 ≠ psiAnswer (x s d) 1)) := by
  have hpoly : PolynomiallyBounded fun s => 2 * m s * k s * maxX s :=
    (((PolynomiallyBounded.const 2).mul hm).mul hk).mul hmaxX
  exact negligible_of_le (hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hpoly)
    fun s => cuckooPSI_error_le_mul_expected_inv_order F (setup s) (maxX s) (h s) (π s) (x s)
      (hX s) (hπ s)

/-- **Statistical setup-averaged security of `cuckooOPRFPSIDDHOTProbProtocol` for the non-receiver
coalitions** `I ≠ {1}`: no PRF-hop or DDH-OT term, only `2 * m * k * maxX` times the expected
inverse group order plus `n * ((L + 1) * B) * 2 / 2 ^ nSec` for `I = {0}`. -/
theorem advantage_cuckooOPRFPSIDDHOTProb_ne_receiver_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec L B maxX : ℕ) {m n k : ℕ}
    (h : BitString L → SimpleGraph.KSubset n k) (π : Fin m → Fin n) {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (x : (nSec : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString L) m i)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (hX : ∀ d ∈ (setup nSec).support, (x nSec d 0).card ≤ maxX)
    (hπ : ∀ d ∈ (setup nSec).support, IsCuckooPlacement h (x nSec d 1) π)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π) I) :
    setupSemiHonestAdvantage (setup nSec) (fun d => cuckooOPRFPSIDDHOTProbProtocol F nSec d L B h π)
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => cuckooOPRFPSIDDHOTProbSim F nSec d L B h π I) (x nSec) (D nSec) ≤
      ((2 * m * k * maxX : ℕ) : ℝ≥0) * (∑' d, setup nSec d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      if I = {0} then ((n * ((L + 1) * B) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hcomp := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (n * ((L + 1) * B))
    (fun d => cuckooOPRFPSIGroupOTProtocol (F.generator d) (F.order d) L B h π)
    (fun _ => psiFunctionality)
    (fun d => cuckooOPRFPSIGroupOTSim (F.generator d) (F.order d) L B h π)
    (fun d => le_of_eq (oracleRounds_cuckooOPRFPSIGroupOTSchedule (F.Carrier d) (F.order d) L B n))
    (fun d => allReflOracleRounds_cuckooOPRFPSIGroupOTSchedule (F.Carrier d) (F.order d) L B n)
    I x D
  simp only [h1, ↓reduceIte] at hcomp
  refine hcomp.trans (add_le_add ?_ le_rfl)
  rw [setupDep_cuckooOPRFPSIGroupOT_eq_asym F setup nSec L B h π I x hB D]
  refine (advantage_bind_le_succProbability_asym (setup nSec) _ _
    (fun d => (PMF.uniformOfFintype (Fin n → NRUnitKey (F.order d) (L + 1))).bind fun ks =>
      PMF.pure (decide (HasCuckooFlatCollision h π
        (fun b ox => nrUnitEval (F.generator d) (ks b) (optionToBitString ox))
        (x nSec d 0) (x nSec d 1)))) fun d hd => ?_).trans ?_
  · have hstep := advantage_cuckooOPRFPSIProtocolOf_ne_receiver_le_asym (F.generator d)
      (F.order d) h π (@optionToBitString L)
      (ProbComp.uniform (Fin n → NRUnitKey (F.order d) (L + 1))) (nrUnitEval (F.generator d))
      h1 (x nSec d) (hπ d hd)
      (cuckooOPRFPSIDDHOTProbToMultiKeyDistinguisher F nSec d L B h π I (x nSec d) (D nSec d))
    unfold semiHonestAdvantage at hstep
    rw [ProbComp.eval_bind, ProbComp.eval_uniform] at hstep
    exact hstep
  · refine succProbability_bind_le_mul_expected_inv_order F (setup nSec) (2 * m * k * maxX) _
      fun d hd => ?_
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    exact (nrUnitCuckooFlat_collision_prob_le (F.generator_ne_zero d) h π (x nSec d 0)
      (x nSec d 1)).trans (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.mul_le_mul_left (2 * m * k) (hX d hd)) zero_le)

/-- **Asymptotic plain-model security of `cuckooOPRFPSIDDHOTProbProtocol` for the non-receiver
coalitions from `F.DDH setup` alone**: for `I ≠ {1}` and polynomially bounded `L`, `B`, `m`, `n`,
`k`, `maxX`, with `F.order d ≤ 2 ^ B s`, `|x 0| ≤ maxX s` and valid placements on the setup
support, the setup advantage is negligible, with no PRF-hop or DDH-OT hypotheses. -/
theorem negligible_cuckooOPRFPSIDDHOTProb_ne_receiver_of_DDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {L B m n k maxX : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hB_poly : PolynomiallyBounded B) (hm : PolynomiallyBounded m)
    (hn : PolynomiallyBounded n) (hk : PolynomiallyBounded k) (hmaxX : PolynomiallyBounded maxX)
    (h : (s : ℕ) → BitString (L s) → SimpleGraph.KSubset (n s) (k s))
    (π : (s : ℕ) → Fin (m s) → Fin (n s)) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : (s : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L s)) (m s) i)
    (hB : ∀ s, ∀ d ∈ (setup s).support, F.order d ≤ 2 ^ B s)
    (hX : ∀ s, ∀ d ∈ (setup s).support, (x s d 0).card ≤ maxX s)
    (hπ : ∀ s, ∀ d ∈ (setup s).support, IsCuckooPlacement (h s) (x s d 1) (π s))
    (D : (s : ℕ) → (d : F.Desc) →
      ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F s d (L s) (B s) (h s) (π s)) I) :
    Negligible fun s =>
      setupSemiHonestAdvantage (setup s)
        (fun d => cuckooOPRFPSIDDHOTProbProtocol F s d (L s) (B s) (h s) (π s))
        (fun _ => noOracleWorld) (fun _ => psiFunctionality) I
        (fun d => cuckooOPRFPSIDDHOTProbSim F s d (L s) (B s) (h s) (π s) I) (x s) (D s) := by
  have hrounds : PolynomiallyBounded fun s => n s * ((L s + 1) * B s) :=
    hn.mul ((hL.add (PolynomiallyBounded.const 1)).mul hB_poly)
  have hdy : Negligible fun s => ((n s * ((L s + 1) * B s) : ℕ) : ℝ≥0) * (2 / 2 ^ s) := by
    refine negligible_of_le (hrounds.mul (.const 2)).negligible_div_two_pow fun s => le_of_eq ?_
    push_cast; ring
  have hpoly : PolynomiallyBounded fun s => 2 * m s * k s * maxX s :=
    (((PolynomiallyBounded.const 2).mul hm).mul hk).mul hmaxX
  have hinv := hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hpoly
  have hot : Negligible fun s =>
      if I = {0} then ((n s * ((L s + 1) * B s) : ℕ) : ℝ≥0) * (2 / 2 ^ s) else 0 := by
    by_cases h0 : I = {0}
    · simp only [h0, ↓reduceIte]; exact hdy
    · simp only [h0, ↓reduceIte]; exact negligible_zero
  refine negligible_of_le (hinv.add hot) fun s => ?_
  exact advantage_cuckooOPRFPSIDDHOTProb_ne_receiver_le F setup s (L s) (B s) (maxX s) (h s)
    (π s) h1 (fun _ => x s) (hB s) (hX s) (hπ s) (fun _ => D s)

private theorem polynomiallyBounded_of_eventually_le_mul_asym {m : ℕ → ℕ} {α : ℝ}
    (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) : PolynomiallyBounded m := by
  refine ⟨2, ?_⟩
  filter_upwards [hm, Filter.eventually_ge_atTop ⌈α⌉₊] with n hn hαn
  have hα : α ≤ (n : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast hαn)
  have h1 : (m n : ℝ) ≤ (n : ℝ) ^ 2 :=
    hn.trans ((mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)).trans_eq (sq _).symm)
  exact_mod_cast h1

private theorem Negligible.tendsto_coe_asym {ε : ℕ → ℝ≥0} (hε : Negligible ε) :
    Filter.Tendsto (fun n => (ε n : ℝ)) Filter.atTop (nhds 0) := by
  have h0 := hε 0
  simp only [pow_zero, one_mul] at h0
  exact NNReal.tendsto_coe.mpr h0

/-- **End-to-end vanishing error bound for cuckoo OPRF-PSI**: for `k ≥ 3`,
`0 ≤ α < SimpleGraph.cuckooThreshold k`, `m n ≤ α * n` eventually, polynomially bounded `maxX`
and `F.DDH setup` with security parameter tied to `n`, the sum of the cuckoo placement-failure
probability and the setup-averaged conditioned correctness-error bound
`2 * m n * k * maxX n * E[1 / F.order d]` tends to `0`. -/
theorem tendsto_cuckooPSI_total_error_bound_zero {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {k : ℕ} (hk : 3 ≤ k) {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα_lt : α < SimpleGraph.cuckooThreshold k) {m maxX : ℕ → ℕ}
    (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) (hmaxX : PolynomiallyBounded maxX) :
    Filter.Tendsto (fun n : ℕ => (if hkn : k ≤ n then
      (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} else 0) +
      ((((2 * m n * k * maxX n : ℕ) : ℝ≥0) *
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0) : ℝ))
      Filter.atTop (nhds 0) := by
  have hpoly : PolynomiallyBounded fun n => 2 * m n * k * maxX n :=
    (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_of_eventually_le_mul_asym hm)).mul
      (PolynomiallyBounded.const k)).mul hmaxX
  simpa using (tendsto_cuckoo_placement_fail_prob_zero hk hα_nonneg hα_lt hm).add
    (Negligible.tendsto_coe_asym
      (hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hpoly))

/-- **End-to-end vanishing total error of cuckoo OPRF-PSI**: under the hypotheses of
`tendsto_cuckooPSI_total_error_bound_zero`, for any hash family, receiver placement and inputs with
`IsCuckooPlacement` and `|x 0| ≤ maxX n` on the setup support, the cuckoo placement-failure
probability plus the actual setup-averaged receiver error of `cuckooOPRFPSIProtocol` tends to
`0`. -/
theorem tendsto_cuckooPSI_total_error_zero {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {k : ℕ} (hk : 3 ≤ k) {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα_lt : α < SimpleGraph.cuckooThreshold k) {L m maxX : ℕ → ℕ}
    (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ)) (hmaxX : PolynomiallyBounded maxX)
    (h : (n : ℕ) → BitString (L n) → SimpleGraph.KSubset n k) (π : (n : ℕ) → Fin (m n) → Fin n)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (m n) i)
    (hX : ∀ n, ∀ d ∈ (setup n).support, (x n d 0).card ≤ maxX n)
    (hπ : ∀ n, ∀ d ∈ (setup n).support, IsCuckooPlacement (h n) (x n d 1) (π n)) :
    Filter.Tendsto (fun n : ℕ => (if hkn : k ≤ n then
      (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} else 0) +
      (Game.succProbability ((setup n).bind fun d =>
        ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) (L n) (h n) (π n)).evalWith
          (multiKeyOPRFWorld (nrUnitEval (F.generator d))) (x n d)).map fun r =>
            decide (r.2 1 ≠ psiAnswer (x n d) 1)) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_cuckooPSI_total_error_bound_zero hDDH hk hα_nonneg hα_lt hm hmaxX) (fun n => ?_)
    (fun n => ?_)
  · refine add_nonneg ?_ (NNReal.coe_nonneg _)
    split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]
  · exact add_le_add le_rfl (NNReal.coe_le_coe.mpr
      (cuckooPSI_error_le_mul_expected_inv_order F (setup n) (maxX n) (h n) (π n) (x n)
        (hX n) (hπ n)))

/-- Concrete `k = 3`, `α = 9 / 10` end-to-end vanishing total error of cuckoo OPRF-PSI. -/
theorem tendsto_cuckooPSI_total_error_zero_three_nine_tenths {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {L m maxX : ℕ → ℕ}
    (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ (9 / 10 : ℝ) * (n : ℝ))
    (hmaxX : PolynomiallyBounded maxX)
    (h : (n : ℕ) → BitString (L n) → SimpleGraph.KSubset n 3) (π : (n : ℕ) → Fin (m n) → Fin n)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString (L n)) (m n) i)
    (hX : ∀ n, ∀ d ∈ (setup n).support, (x n d 0).card ≤ maxX n)
    (hπ : ∀ n, ∀ d ∈ (setup n).support, IsCuckooPlacement (h n) (x n d 1) (π n)) :
    Filter.Tendsto (fun n : ℕ => (if hkn : 3 ≤ n then
      (ProbabilityTheory.kLeftRegularMeasure (m n) n 3 hkn).real
        {ω | ¬ ω.toGraph.HasLeftPerfectMatching} else 0) +
      (Game.succProbability ((setup n).bind fun d =>
        ((cuckooOPRFPSIProtocol (F.generator d) (F.order d) (L n) (h n) (π n)).evalWith
          (multiKeyOPRFWorld (nrUnitEval (F.generator d))) (x n d)).map fun r =>
            decide (r.2 1 ≠ psiAnswer (x n d) 1)) : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_cuckooPSI_total_error_zero hDDH (le_refl 3) (by norm_num)
    SimpleGraph.nine_tenths_lt_cuckooThreshold_three hm hmaxX h π x hX hπ


/-! ### Section 5: Unconditional non-vacuity witnesses on `schnorrGroups` -/

/-- Unconditional `schnorrGroups` witness at `(p, q, g) = (23, 11, 2)` with `k = 2`, `m = 2`,
`n = 3`, `L = 2`: valid placement, non-trivial statistical per-bin bound `2 * 2 * 2 / 11 < 1`
(`|X₂| = 2`), and flat-collision and receiver-error bounds `2 * 2 * 2 * 1 / 11 < 1` (`|x 0| = 1`).
The flat bound `2 * 2 * 2 * 2 / 11` at `|X| = 2` exceeds `1`, so it is not stated there. -/
example :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc) (h : BitString 2 → SimpleGraph.KSubset 3 2)
      (π : Fin 2 → Fin 3) (X₂ : Finset (BitString 2)) (x : (i : Fin 2) → PSIIn (BitString 2) 2 i),
      F = schnorrGroups ∧ F.order d₀ = 11 ∧ IsCuckooPlacement h (x 1) π ∧
      Function.Injective (x 1) ∧ X₂.card = 2 ∧ (X₂ ∩ Finset.univ.image (x 1)).card = 1 ∧
      (x 0).card = 1 ∧ (x 0 ∩ Finset.univ.image (x 1)).card = 1 ∧
      Game.succProbability ((PMF.uniformOfFintype (Fin 3 → NRUnitKey (F.order d₀) 3)).bind
        fun ks => PMF.pure (decide (HasCuckooBinCollision h π
          (fun b ox => nrUnitEval (F.generator d₀) (ks b) (optionToBitString ox)) X₂ (x 1)))) ≤
        ((2 * 2 * X₂.card : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ∧
      ((2 * 2 * X₂.card : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) < 1 ∧
      Game.succProbability ((PMF.uniformOfFintype (Fin 3 → NRUnitKey (F.order d₀) 3)).bind
        fun ks => cuckooFlatCollisionTest h π (x 0) (x 1)
          (fun b => nrUnitEval (F.generator d₀) (ks b))) ≤
        ((2 * 2 * 2 * (x 0).card : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ∧
      Game.succProbability (((cuckooOPRFPSIProtocol (F.generator d₀) (F.order d₀) 2 h π).evalWith
          (multiKeyOPRFWorld (nrUnitEval (F.generator d₀))) x).map fun r =>
            decide (r.2 1 ≠ psiAnswer x 1)) ≤
        ((2 * 2 * 2 * (x 0).card : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ∧
      ((2 * 2 * 2 * (x 0).card : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) < 1 := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  let y : Fin 2 → BitString 2 := fun i => if i = 0 then (fun _ => false) else (fun _ => true)
  let h : BitString 2 → SimpleGraph.KSubset 3 2 := fun a =>
    if a 0 then SimpleGraph.witnessLeftMatchingConfig 1 else SimpleGraph.witnessLeftMatchingConfig 0
  let X₂ : Finset (BitString 2) := {y 0, fun j => decide (j.1 = 0)}
  let x : (i : Fin 2) → PSIIn (BitString 2) 2 i
    | ⟨0, _⟩ => {y 0} | ⟨1, _⟩ => y
  have hcfg : (fun i => h (x 1 i)) = SimpleGraph.witnessLeftMatchingConfig := by
    funext i; fin_cases i <;> simp [x, y, h]
  obtain ⟨π, hπ⟩ : ∃ π : Fin 2 → Fin 3, IsCuckooPlacement h (x 1) π := by
    rw [exists_cuckooPlacement_iff_hasLeftPerfectMatching, hcfg]
    exact SimpleGraph.hasLeftPerfectMatching_witnessLeftMatchingConfig
  have hy : Function.Injective (x 1) := fun i₁ i₂ heq => by
    fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (have h0 := congrFun heq 0; simp [x, y] at h0)
  have hord : schnorrGroups.order d₀ = 11 := rfl
  have : Fact (schnorrGroups.order d₀).Prime := ⟨schnorrGroups.prime_order d₀⟩
  have hg := schnorrGroups.generator_ne_zero d₀
  have hX₂ : X₂.card = 2 := Finset.card_pair (fun heq => by
    have h0 := congrFun heq 0; simp [y] at h0)
  have hinter₂ : X₂ ∩ Finset.univ.image (x 1) = {y 0} := by
    ext a; simp only [X₂, x, y, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, i, hi⟩ => h1.elim id fun ha => by
      subst ha; fin_cases i <;> [have h0 := congrFun hi 0; have h1 := congrFun hi 1] <;> simp at *,
      fun ha => by subst ha; exact ⟨Or.inl rfl, 0, rfl⟩⟩
  have hinter₁ : x 0 ∩ Finset.univ.image (x 1) = {y 0} := by
    ext a; simp only [x, Finset.mem_inter, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, _⟩ => h1, fun ha => ⟨ha, 0, ha.symm⟩⟩
  refine ⟨schnorrGroups, d₀, h, π, X₂, x, rfl, hord, hπ, hy, hX₂, by rw [hinter₂]; rfl, rfl,
    by rw [hinter₁]; rfl, nrUnitCuckooBin_collision_prob_le hg h π X₂ (x 1) hπ.1, ?_,
    nrUnitCuckooFlat_collision_prob_le hg h π (x 0) (x 1),
    nrUnitCuckooPSI_error_prob_le_stat hg h π x hπ, ?_⟩
  · rw [hX₂, hord, div_lt_one (by norm_num)]; norm_num
  · rw [show (x 0).card = 1 from rfl, hord, div_lt_one (by norm_num)]; norm_num

/-- Unconditional `schnorrGroups` witness at `(p, q, g) = (23, 11, 2)` instantiating
`advantage_cuckooOPRFPSIDDHOTProb_le` and the statistical
`advantage_cuckooOPRFPSIDDHOTProb_ne_receiver_le` for the sender coalition `I = {0}` with `k = 2`,
`m = 2`, `n = 3`, `L = 2`, `B = 4`, `maxX = 2`. -/
example (nSec : ℕ) :
    ∃ (F : PrimeOrderGroupFamily) (d₀ : F.Desc) (h : BitString 2 → SimpleGraph.KSubset 3 2)
      (π : Fin 2 → Fin 3) (x : (i : Fin 2) → PSIIn (BitString 2) 2 i),
      F = schnorrGroups ∧ F.order d₀ = 11 ∧ IsCuckooPlacement h (x 1) π ∧ (x 0).card = 2 ∧
      ∀ D : (n : ℕ) → (d : F.Desc) →
          ProtocolDistinguisher (cuckooOPRFPSIDDHOTProbProtocol F n d 2 4 h π) {0},
        setupSemiHonestAdvantage (PMF.pure d₀)
            (fun d => cuckooOPRFPSIDDHOTProbProtocol F nSec d 2 4 h π)
            (fun _ => noOracleWorld) (fun _ => psiFunctionality) {0}
            (fun d => cuckooOPRFPSIDDHOTProbSim F nSec d 2 4 h π {0}) (fun _ => x) (D nSec) ≤
          (∑ t ∈ Finset.range 3, ∑ j ∈ Finset.range (2 + 1), ddhFamilyAdvantage F
            (fun _ => PMF.pure d₀)
            (cuckooOPRFPSIDDHOTProbPRFHopDistinguisher F 2 4 h π {0} (fun _ _ => x) D t j)
            nSec) +
          ((2 * 3 * (2 + 1) + 2 * 2 * 2 : ℕ) : ℝ≥0) *
            (∑' d, (PMF.pure d₀) d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          ((3 * ((2 + 1) * 4) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) ∧
        setupSemiHonestAdvantage (PMF.pure d₀)
            (fun d => cuckooOPRFPSIDDHOTProbProtocol F nSec d 2 4 h π)
            (fun _ => noOracleWorld) (fun _ => psiFunctionality) {0}
            (fun d => cuckooOPRFPSIDDHOTProbSim F nSec d 2 4 h π {0}) (fun _ => x) (D nSec) ≤
          ((2 * 2 * 2 * 2 : ℕ) : ℝ≥0) *
            (∑' d, (PMF.pure d₀) d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          ((3 * ((2 + 1) * 4) : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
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
  have hX : (x 0).card = 2 := Finset.card_pair (fun heq => by
    have h0 := congrFun heq 0; simp [y] at h0)
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  refine ⟨schnorrGroups, d₀, h, π, x, rfl, rfl, hπ, hX, fun D => ?_⟩
  have hB : ∀ d ∈ (PMF.pure d₀).support, schnorrGroups.order d ≤ 2 ^ 4 := fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ (by decide : schnorrGroups.order d₀ ≤ 2 ^ 4)
  have hbd := advantage_cuckooOPRFPSIDDHOTProb_le schnorrGroups (fun _ => PMF.pure d₀) nSec 2 4 2
    h π {0} (fun _ _ => x) hB (fun _ _ => hX.le) (fun _ _ => hπ) (fun h1 => absurd h1 h01) D
  have hbd' := advantage_cuckooOPRFPSIDDHOTProb_ne_receiver_le schnorrGroups
    (fun _ => PMF.pure d₀) nSec 2 4 2 h π h01 (fun _ _ => x) hB (fun _ _ => hX.le)
    (fun _ _ => hπ) D
  rw [ite_eq_right_of_eq_false _ _ (eq_false h01), ite_eq_left_of_eq_true _ _ (eq_self _)] at hbd
  rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at hbd'
  exact ⟨hbd, hbd'⟩

end PaperLib.InformationTheory.Cryptography.ObliviousPRF
