/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.StreamingInteractiveProof
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Defs.Filter

import PaperLib.Computability.Complexity.ComputationalIndistinguishability
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Space-Bounded Streaming Zero-Knowledge and White-Box Oracles

This module formalizes space-bounded streaming zero-knowledge for streaming interactive proofs
(SIPs) and finite white-box maximum-probability oracles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Streaming distinguishers (`StreamingViewDistinguisher`, `streamingViewBias`,
   `viewDistinguishBias`)**: chronological view distinguishers (`init → coins → preMsgs → input →
   postMsgs → output`), coin-fixing derandomization (`exists_coin_fixing_ge_viewDistinguishBias`,
   `exists_deterministic_distinguisher_ge_bias`), triangle inequalities, and perfect
   indistinguishability under pushforward `PMF` equality or bijection.
2. **Space-bounded streaming simulators (`StreamingSimulator`, `IsSpaceBoundedZeroKnowledgeSIP`,
   `IsSpaceBoundedZeroKnowledgeSIPFamily`)**: chronological streaming simulators with explicit
   state space $S_S$, single-pass input transition `stepInput : S_S → X → S_S`, bit-space bound
   $|S_S| \le 2^{s_{\mathrm{sim}}}$, monotonicity, coin-fixing and canonical `Fin` reductions,
   universe-polymorphic application, asymptotic $o(1)$-bias protocol families, and a space
   separation theorem (`not_isSpaceBoundedZeroKnowledgeSIP_echo`) showing that a $0$-bit simulator
   cannot simulate an input-echoing prover against a $1$-bit distinguisher with bias $< 1/2$.
3. **White-box maximum-probability oracle (`whiteboxMaxProb`)**: supremum over finite nonempty
   input tokens of transition probabilities to a target state, $[0, 1]$ bounds, and maximizer
   existence.

## Main declarations

- `PaperLib.Computability.StreamingViewDistinguisher`,
  `PaperLib.Computability.StreamingViewDistinguisher.runPre`,
  `PaperLib.Computability.StreamingViewDistinguisher.runPost`,
  `PaperLib.Computability.StreamingViewDistinguisher.run`,
  `PaperLib.Computability.StreamingViewDistinguisher.fixCoins`,
  `PaperLib.Computability.StreamingViewDistinguisher.mapState`,
  `PaperLib.Computability.streamingViewBias`, `PaperLib.Computability.viewDistinguishBias`,
  `PaperLib.Computability.exists_coin_fixing_ge_viewDistinguishBias`,
  `PaperLib.Computability.exists_deterministic_distinguisher_ge_bias`.
- `PaperLib.Computability.StreamingSimulator`, `PaperLib.Computability.StreamingSimulator.run`,
  `PaperLib.Computability.StreamingSimulator.mapState`,
  `PaperLib.Computability.IsSpaceBoundedZeroKnowledgeSIP`,
  `PaperLib.Computability.isSpaceBoundedZeroKnowledgeSIP_of_deterministic`,
  `PaperLib.Computability.IsSpaceBoundedZeroKnowledgeSIP.apply`,
  `PaperLib.Computability.isSpaceBoundedZeroKnowledgeSIP_of_fin`,
  `PaperLib.Computability.not_isSpaceBoundedZeroKnowledgeSIP_echo`,
  `PaperLib.Computability.IsSpaceBoundedZeroKnowledgeSIPFamily`.
- `PaperLib.Computability.whiteboxMaxProb`, `PaperLib.Computability.whiteboxMaxProb_nonneg`,
  `PaperLib.Computability.whiteboxMaxProb_le_one`,
  `PaperLib.Computability.uniformProb_le_whiteboxMaxProb`,
  `PaperLib.Computability.exists_eq_whiteboxMaxProb`.
-/

public section

universe u_v u_s u_rs u_d u_rd

open Computability CommunicationComplexity

namespace PaperLib.Computability

/-! ### Streaming View Distinguishers and Bias -/

section Distinguishers

/-- A chronological streaming distinguisher on `StreamingView X R_V Msg k₁ k₂` with state space
$S_D$ and private randomness $R_D$, reading `init r_D → coins → preMsgs → input → postMsgs →
output` in exact view order. -/
@[ext] structure StreamingViewDistinguisher (X R_V Msg S_D R_D : Type*) (k₁ k₂ : ℕ) where
  /-- Initial state from distinguisher randomness $r_D \in R_D$. -/
  init : R_D → S_D
  /-- State update upon reading the verifier's coins $r \in R_V$. -/
  stepCoins : S_D → R_V → S_D
  /-- State update upon reading the $i$-th pre-stream prover message. -/
  stepPre : Fin k₁ → S_D → Msg → S_D
  /-- State update upon reading the stream input $x \in X$. -/
  stepInput : S_D → X → S_D
  /-- State update upon reading the $j$-th post-stream prover message. -/
  stepPost : Fin k₂ → S_D → Msg → S_D
  /-- Terminal Boolean decision bit. -/
  output : S_D → Bool

variable {X R_P R_V Msg VMsg S Z S_D S_D' R_D R_D' R_S Ω₁ Ω₂ Ω₃ : Type*} {k₁ k₂ : ℕ}

namespace StreamingViewDistinguisher

variable (D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂)

/-- Execute the pre-stream pass (`init → coins → preMsgs`) of a streaming distinguisher. -/
def runPre (r_D : R_D) (r : R_V) (pre : Fin k₁ → Msg) : S_D :=
  Fin.foldl k₁ (fun s i ↦ D.stepPre i s (pre i)) (D.stepCoins (D.init r_D) r)

/-- Evaluation formula for `StreamingViewDistinguisher.runPre`. -/
@[simp, grind =] lemma runPre_apply (r_D : R_D) (r : R_V) (pre : Fin k₁ → Msg) :
    D.runPre r_D r pre =
      Fin.foldl k₁ (fun s i ↦ D.stepPre i s (pre i)) (D.stepCoins (D.init r_D) r) := by rfl

/-- Execute the post-stream pass (`input → postMsgs → output`) of a streaming distinguisher. -/
def runPost (s : S_D) (x : X) (post : Fin k₂ → Msg) : Bool :=
  D.output (Fin.foldl k₂ (fun st j ↦ D.stepPost j st (post j)) (D.stepInput s x))

/-- Evaluation formula for `StreamingViewDistinguisher.runPost`. -/
@[simp, grind =] lemma runPost_apply (s : S_D) (x : X) (post : Fin k₂ → Msg) : D.runPost s x post =
    D.output (Fin.foldl k₂ (fun st j ↦ D.stepPost j st (post j)) (D.stepInput s x)) := by rfl

/-- Full chronological execution of a streaming distinguisher on a `StreamingView`. -/
def run (r_D : R_D) (v : StreamingView X R_V Msg k₁ k₂) : Bool :=
  D.runPost (D.runPre r_D v.coins v.preMsgs) v.input v.postMsgs

/-- Evaluation formula for `StreamingViewDistinguisher.run`. -/
@[simp, grind =] lemma run_apply (r_D : R_D) (v : StreamingView X R_V Msg k₁ k₂) :
    D.run r_D v = D.runPost (D.runPre r_D v.coins v.preMsgs) v.input v.postMsgs := by rfl

/-- Fix the distinguisher's randomness to $r_D \in R_D$, yielding a deterministic distinguisher over
`Unit` with the exact same state space $S_D$. -/
def fixCoins (r_D : R_D) : StreamingViewDistinguisher X R_V Msg S_D Unit k₁ k₂ where
  init _ := D.init r_D
  stepCoins := D.stepCoins
  stepPre := D.stepPre
  stepInput := D.stepInput
  stepPost := D.stepPost
  output := D.output

/-- Running `D.fixCoins r_D` agrees with `D.run r_D`. -/
@[grind =] lemma fixCoins_run (r_D : R_D) (u : Unit) (v : StreamingView X R_V Msg k₁ k₂) :
    (D.fixCoins r_D).run u v = D.run r_D v := by rfl

/-- Transport a streaming distinguisher along state equivalence $e_S : S_D \simeq S_D'$ and
coin equivalence $e_R : R_D \simeq R_D'$. -/
def mapState (eS : S_D ≃ S_D') (eR : R_D ≃ R_D') :
    StreamingViewDistinguisher X R_V Msg S_D' R_D' k₁ k₂ where
  init r' := eS (D.init (eR.symm r'))
  stepCoins s' r := eS (D.stepCoins (eS.symm s') r)
  stepPre i s' m := eS (D.stepPre i (eS.symm s') m)
  stepInput s' x := eS (D.stepInput (eS.symm s') x)
  stepPost j s' m := eS (D.stepPost j (eS.symm s') m)
  output s' := D.output (eS.symm s')

private lemma foldl_map_equiv {n : ℕ} {α β : Type*} (e : α ≃ β) (f : α → Fin n → α) (a : α) :
    Fin.foldl n (fun b i ↦ e (f (e.symm b) i)) (e a) = e (Fin.foldl n f a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [Fin.foldl_succ, Equiv.symm_apply_apply]
    exact ih (fun x i ↦ f x i.succ) (f a 0)

/-- Executing `D.mapState eS eR` agrees with `D.run` under `eR.symm`. -/
lemma mapState_run (eS : S_D ≃ S_D') (eR : R_D ≃ R_D') (r' : R_D')
    (v : StreamingView X R_V Msg k₁ k₂) : (D.mapState eS eR).run r' v = D.run (eR.symm r') v := by
  simp only [run_apply, runPost_apply, runPre_apply, mapState]
  rw [Equiv.symm_apply_apply,
    foldl_map_equiv eS (fun s i ↦ D.stepPre i s (v.preMsgs i)), Equiv.symm_apply_apply,
    foldl_map_equiv eS (fun st j ↦ D.stepPost j st (v.postMsgs j)), Equiv.symm_apply_apply]

end StreamingViewDistinguisher

private lemma uniformProb_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (e : α ≃ β) (he : ∀ a, Q (e a) ↔ P a) : uniformProb P = uniformProb Q := by
  rw [uniformProb_def, uniformProb_def, Fintype.card_congr e]
  congr 1; norm_cast
  refine Finset.card_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (he a).mpr ha
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, Equiv.apply_symm_apply e b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (he (e.symm b)).mp (by simpa only [Equiv.apply_symm_apply] using hb)

private lemma uniformProb_prod_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → β → γ → Prop) [∀ a b c, Decidable (P a b c)] :
    uniformProb (fun p : α × β × γ ↦ P p.1 p.2.1 p.2.2) =
      uniformProb (fun p : (α × β) × γ ↦ P p.1.1 p.1.2 p.2) :=
  uniformProb_congr_equiv (Equiv.prodAssoc α β γ).symm fun _ ↦ Iff.rfl

private lemma uniformProb_prod_unit {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    uniformProb (fun p : α × β × Unit ↦ P (p.1, p.2.1)) = uniformProb P :=
  uniformProb_congr_equiv ((Equiv.prodAssoc α β Unit).symm.trans (Equiv.prodPUnit (α × β)))
    fun _ ↦ Iff.rfl

private lemma uniformProb_mapState_eq {Ω S_D S_D' R_D R_D' : Type*}
    [Fintype Ω] [Fintype R_D] [Fintype R_D'] (f : Ω → StreamingView X R_V Msg k₁ k₂)
    (D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂)
    (eS : S_D ≃ S_D') (eR : R_D ≃ R_D') :
    uniformProb (fun p : Ω × R_D' ↦ (D.mapState eS eR).run p.2 (f p.1) = true) =
      uniformProb (fun p : Ω × R_D ↦ D.run p.2 (f p.1) = true) :=
  uniformProb_congr_equiv (Equiv.prodCongr (Equiv.refl Ω) eR.symm)
    fun p ↦ by rw [StreamingViewDistinguisher.mapState_run]; rfl

private lemma uniformExpect_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformExpect (fun a ↦ uniformExpect (fun b ↦ f a b)) =
      uniformExpect (fun b ↦ uniformExpect (fun a ↦ f a b)) := by
  rw [uniformExpect_def, uniformExpect_def]; simp_rw [uniformExpect_def]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm]

private lemma uniformProb_prod_pmf_map [Fintype Ω₁] [Fintype Ω₂] [Fintype R_D]
    [Nonempty Ω₁] [Nonempty Ω₂]
    (v₁ : Ω₁ → StreamingView X R_V Msg k₁ k₂) (v₂ : Ω₂ → StreamingView X R_V Msg k₁ k₂)
    (D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂)
    (hpmf : (PMF.uniformFintype Ω₁).map v₁ = (PMF.uniformFintype Ω₂).map v₂) :
    uniformProb (fun p : Ω₁ × R_D ↦ D.run p.2 (v₁ p.1) = true) =
      uniformProb (fun p : Ω₂ × R_D ↦ D.run p.2 (v₂ p.1) = true) := by
  by_cases hRD : Nonempty R_D
  · rw [uniformProb_eq_uniformExpect_indicator, uniformProb_eq_uniformExpect_indicator,
      uniformExpect_prod, uniformExpect_prod]
    rw [uniformExpect_swap (fun (ω : Ω₁) (r : R_D) ↦ if D.run r (v₁ ω) = true then (1 : ℝ) else 0),
      uniformExpect_swap (fun (ω : Ω₂) (r : R_D) ↦ if D.run r (v₂ ω) = true then (1 : ℝ) else 0)]
    congr 1; ext r
    rw [← uniformProb_eq_uniformExpect_indicator, ← uniformProb_eq_uniformExpect_indicator,
      uniformProb_def, uniformProb_def]
    have h1 := toReal_map_uniformFintype_true (α := Ω₁) (fun ω ↦ D.run r (v₁ ω))
    have h2 := toReal_map_uniformFintype_true (α := Ω₂) (fun ω ↦ D.run r (v₂ ω))
    have hmap : ((PMF.uniformFintype Ω₁).map fun ω ↦ D.run r (v₁ ω)) =
        ((PMF.uniformFintype Ω₂).map fun ω ↦ D.run r (v₂ ω)) := by
      change ((PMF.uniformFintype Ω₁).map (D.run r ∘ v₁)) =
        ((PMF.uniformFintype Ω₂).map (D.run r ∘ v₂))
      rw [← PMF.map_comp, ← PMF.map_comp, hpmf]
    rw [hmap] at h1; exact h1.symm.trans h2
  · rw [not_nonempty_iff] at hRD
    rw [uniformProb_def, uniformProb_def]; simp [Fintype.card_eq_zero]

section StreamBias

variable [Fintype Ω₁] [Fintype Ω₂] [Fintype R_D]
  (v₁ : Ω₁ → StreamingView X R_V Msg k₁ k₂) (v₂ : Ω₂ → StreamingView X R_V Msg k₁ k₂)
  (D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂)

/-- Distinguishing bias of $D$ between finite uniform view samplers $v_1$ and $v_2$. -/
@[expose] noncomputable def streamingViewBias : ℝ :=
  |uniformProb (fun p : Ω₁ × R_D ↦ D.run p.2 (v₁ p.1) = true) -
   uniformProb (fun p : Ω₂ × R_D ↦ D.run p.2 (v₂ p.1) = true)|

/-- `streamingViewBias` is always nonnegative. -/
lemma streamingViewBias_nonneg : 0 ≤ streamingViewBias v₁ v₂ D := abs_nonneg _

/-- `streamingViewBias` is always at most $1$. -/
lemma streamingViewBias_le_one : streamingViewBias v₁ v₂ D ≤ 1 := by
  rw [streamingViewBias, abs_le]
  have h10 := uniformProb_nonneg (fun p : Ω₁ × R_D ↦ D.run p.2 (v₁ p.1) = true)
  have h11 := uniformProb_le_one (fun p : Ω₁ × R_D ↦ D.run p.2 (v₁ p.1) = true)
  have h20 := uniformProb_nonneg (fun p : Ω₂ × R_D ↦ D.run p.2 (v₂ p.1) = true)
  have h21 := uniformProb_le_one (fun p : Ω₂ × R_D ↦ D.run p.2 (v₂ p.1) = true)
  constructor <;> linarith

/-- `streamingViewBias` between identical view samplers vanishes. -/
@[simp] lemma streamingViewBias_self : streamingViewBias v₁ v₁ D = 0 := by
  simp [streamingViewBias]

/-- `streamingViewBias` is symmetric in its two view samplers. -/
lemma streamingViewBias_comm : streamingViewBias v₁ v₂ D = streamingViewBias v₂ v₁ D :=
  abs_sub_comm _ _

/-- Triangle inequality for `streamingViewBias` across three view samplers. -/
theorem streamingViewBias_triangle [Fintype Ω₃] (v₃ : Ω₃ → StreamingView X R_V Msg k₁ k₂) :
    streamingViewBias v₁ v₃ D ≤ streamingViewBias v₁ v₂ D + streamingViewBias v₂ v₃ D :=
  abs_sub_le _ _ _

/-- Identically distributed views (equal `PMF` pushforwards of `PMF.uniformFintype`) have zero
distinguishing bias for every streaming distinguisher. -/
theorem streamingViewBias_eq_zero_of_map_eq [Nonempty Ω₁] [Nonempty Ω₂]
    (hpmf : (PMF.uniformFintype Ω₁).map v₁ = (PMF.uniformFintype Ω₂).map v₂) :
    streamingViewBias v₁ v₂ D = 0 := by
  rw [streamingViewBias, uniformProb_prod_pmf_map v₁ v₂ D hpmf, sub_self, abs_zero]

/-- Bijectively equivalent view samplers have zero distinguishing bias for every streaming
distinguisher. -/
theorem streamingViewBias_eq_zero_of_equiv (e : Ω₁ ≃ Ω₂) (he : ∀ ω, v₂ (e ω) = v₁ ω) :
    streamingViewBias v₁ v₂ D = 0 := by
  rw [streamingViewBias,
    uniformProb_congr_equiv (Q := fun p : Ω₂ × R_D ↦ D.run p.2 (v₂ p.1) = true)
      (Equiv.prodCongr e (Equiv.refl R_D)) (fun p ↦ by rw [Equiv.prodCongr_apply]; simp [he]),
    sub_self, abs_zero]

end StreamBias

end Distinguishers

section ViewBias

variable {X R_P R_V Msg VMsg S Z S_D S_D' R_D R_D' R_S Ω₁ : Type*} {k₁ k₂ : ℕ}
  [Fintype R_P] [Fintype R_V] [Fintype R_S] [Fintype R_D]
  (P : StreamingProver X R_P Msg VMsg k₁ k₂) (V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂)
  (x : X) (sim : R_V → R_S → StreamingView X R_V Msg k₁ k₂)
  (D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂)

/-- Distinguishing bias between the real interaction view of `(P, V)` on input $x$ and a
simulator `sim : R_V → R_S → StreamingView X R_V Msg k₁ k₂`. -/
@[expose] noncomputable def viewDistinguishBias : ℝ :=
  |uniformProb (fun p : R_V × R_P × R_D ↦ D.run p.2.2 (realView P V x p.2.1 p.1) = true) -
   uniformProb (fun p : R_V × R_S × R_D ↦ D.run p.2.2 (sim p.1 p.2.1) = true)|

/-- `viewDistinguishBias` coincides with `streamingViewBias` between `realView` and `sim`. -/
lemma viewDistinguishBias_eq_streamingViewBias : viewDistinguishBias P V x sim D =
    streamingViewBias (fun p : R_V × R_P ↦ realView P V x p.2 p.1)
      (fun p : R_V × R_S ↦ sim p.1 p.2) D := by
  rw [viewDistinguishBias, streamingViewBias,
    uniformProb_prod_assoc (fun r t r' ↦ D.run r' (realView P V x t r) = true),
    uniformProb_prod_assoc (fun r u r' ↦ D.run r' (sim r u) = true)]

/-- `viewDistinguishBias` is always nonnegative. -/
lemma viewDistinguishBias_nonneg : 0 ≤ viewDistinguishBias P V x sim D := abs_nonneg _

/-- `viewDistinguishBias` is always at most $1$. -/
lemma viewDistinguishBias_le_one : viewDistinguishBias P V x sim D ≤ 1 := by
  rw [viewDistinguishBias_eq_streamingViewBias]; exact streamingViewBias_le_one _ _ _

/-- Hybrid triangle inequality comparing two simulators via `streamingViewBias`. -/
theorem viewDistinguishBias_le_add_streamingViewBias [Fintype Ω₁]
    (sim₁ : R_V → R_S → StreamingView X R_V Msg k₁ k₂)
    (sim₂ : R_V → Ω₁ → StreamingView X R_V Msg k₁ k₂) :
    viewDistinguishBias P V x sim₂ D ≤ viewDistinguishBias P V x sim₁ D +
      streamingViewBias (fun p : R_V × R_S ↦ sim₁ p.1 p.2)
        (fun p : R_V × Ω₁ ↦ sim₂ p.1 p.2) D := by
  rw [viewDistinguishBias_eq_streamingViewBias, viewDistinguishBias_eq_streamingViewBias]
  exact streamingViewBias_triangle _ _ _ _

/-- Triangle inequality comparing two protocols via a common simulator. -/
theorem viewDistinguishBias_triangle {R_P₁ R_P₂ S₁ S₂ Z₁ Z₂ : Type*}
    [Fintype R_P₁] [Fintype R_P₂]
    (P₁ : StreamingProver X R_P₁ Msg VMsg k₁ k₂)
    (V₁ : StreamingVerifier X R_V Msg VMsg S₁ Z₁ k₁ k₂)
    (P₂ : StreamingProver X R_P₂ Msg VMsg k₁ k₂)
    (V₂ : StreamingVerifier X R_V Msg VMsg S₂ Z₂ k₁ k₂) :
    streamingViewBias (fun p : R_V × R_P₁ ↦ realView P₁ V₁ x p.2 p.1)
        (fun p : R_V × R_P₂ ↦ realView P₂ V₂ x p.2 p.1) D ≤
      viewDistinguishBias P₁ V₁ x sim D + viewDistinguishBias P₂ V₂ x sim D := by
  rw [viewDistinguishBias_eq_streamingViewBias, viewDistinguishBias_eq_streamingViewBias,
    streamingViewBias_comm (fun p : R_V × R_P₂ ↦ realView P₂ V₂ x p.2 p.1)]
  exact streamingViewBias_triangle _ _ _ _

/-- Perfect zero-knowledge bias vanishes when real and simulated views are identically
distributed as pushforwards of `PMF.uniformFintype`. -/
theorem viewDistinguishBias_eq_zero_of_map_eq [Nonempty R_P] [Nonempty R_V] [Nonempty R_S]
    (hpmf : (PMF.uniformFintype (R_V × R_P)).map (fun p ↦ realView P V x p.2 p.1) =
      (PMF.uniformFintype (R_V × R_S)).map (fun p ↦ sim p.1 p.2)) :
    viewDistinguishBias P V x sim D = 0 := by
  rw [viewDistinguishBias_eq_streamingViewBias]
  exact streamingViewBias_eq_zero_of_map_eq _ _ D hpmf

/-- Perfect zero-knowledge bias vanishes under a bijection matching real and simulated views. -/
theorem viewDistinguishBias_eq_zero_of_equiv (e : R_V × R_P ≃ R_V × R_S)
    (he : ∀ p : R_V × R_P, sim (e p).1 (e p).2 = realView P V x p.2 p.1) :
    viewDistinguishBias P V x sim D = 0 := by
  rw [viewDistinguishBias_eq_streamingViewBias]
  exact streamingViewBias_eq_zero_of_equiv _ _ D e he

/-- Distinguishing bias is invariant under state and coin equivalence transport on $D$. -/
@[simp] lemma viewDistinguishBias_mapState [Fintype R_D'] (eS : S_D ≃ S_D') (eR : R_D ≃ R_D') :
    viewDistinguishBias P V x sim (D.mapState eS eR) = viewDistinguishBias P V x sim D := by
  rw [viewDistinguishBias, viewDistinguishBias,
    uniformProb_prod_assoc (fun r t r' ↦ (D.mapState eS eR).run r' (realView P V x t r) = true),
    uniformProb_prod_assoc (fun r u r' ↦ (D.mapState eS eR).run r' (sim r u) = true),
    uniformProb_prod_assoc (fun r t r' ↦ D.run r' (realView P V x t r) = true),
    uniformProb_prod_assoc (fun r u r' ↦ D.run r' (sim r u) = true),
    uniformProb_mapState_eq (fun p : R_V × R_P ↦ realView P V x p.2 p.1) D eS eR,
    uniformProb_mapState_eq (fun p : R_V × R_S ↦ sim p.1 p.2) D eS eR]

private lemma uniformProb_swap_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α → β → γ → Prop) [∀ a b c, Decidable (P a b c)] :
    uniformProb (fun p : α × β × γ ↦ P p.1 p.2.1 p.2.2) =
      uniformExpect (fun c : γ ↦ uniformProb (fun q : α × β ↦ P q.1 q.2 c)) := by
  rw [uniformProb_prod_assoc P, uniformProb_eq_uniformExpect_indicator, uniformExpect_prod,
    uniformExpect_swap]
  congr 1; ext c; exact (uniformProb_eq_uniformExpect_indicator _).symm

/-- **Averaging / derandomization lemma**: every randomized streaming distinguisher over nonempty
finite randomness `R_D` has a fixed coin assignment $r_D \in R_D$ achieving at least the same
distinguishing bias with the exact same state space $S_D$. -/
theorem exists_coin_fixing_ge_viewDistinguishBias [Nonempty R_D] : ∃ r_D : R_D,
    viewDistinguishBias P V x sim D ≤ viewDistinguishBias P V x sim (D.fixCoins r_D) := by
  let pReal : R_D → ℝ := fun r_D ↦
    uniformProb (fun q : R_V × R_P ↦ D.run r_D (realView P V x q.2 q.1) = true)
  let pSim : R_D → ℝ := fun r_D ↦
    uniformProb (fun q : R_V × R_S ↦ D.run r_D (sim q.1 q.2) = true)
  have h1 := uniformProb_swap_last (fun r t r_D ↦ D.run r_D (realView P V x t r) = true)
  have h2 := uniformProb_swap_last (fun r u r_D ↦ D.run r_D (sim r u) = true)
  have htri : |uniformExpect pReal - uniformExpect pSim| ≤
      uniformExpect (fun r_D : R_D ↦ |pReal r_D - pSim r_D|) := by
    rw [← uniformExpect_sub, uniformExpect_def, uniformExpect_def, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  obtain ⟨r_D, hr_D⟩ := exists_ge_uniformExpect (fun r_D : R_D ↦ |pReal r_D - pSim r_D|)
  refine ⟨r_D, ?_⟩
  rw [viewDistinguishBias, h1, h2]
  refine htri.trans (hr_D.trans_eq ?_)
  rw [viewDistinguishBias]; simp only [StreamingViewDistinguisher.fixCoins_run]
  rw [uniformProb_prod_unit (fun q : R_V × R_P ↦ D.run r_D (realView P V x q.2 q.1) = true),
    uniformProb_prod_unit (fun q : R_V × R_S ↦ D.run r_D (sim q.1 q.2) = true)]

/-- If a randomized streaming distinguisher achieves bias at least $\varepsilon$, then there exists
a deterministic streaming distinguisher of the same state space $S_D$ achieving bias at least
$\varepsilon$. -/
theorem exists_deterministic_distinguisher_ge_bias [Nonempty R_D]
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {V : StreamingVerifier X R_V Msg VMsg S Z k₁ k₂}
    {x : X} {sim : R_V → R_S → StreamingView X R_V Msg k₁ k₂}
    {D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂} {ε : ℝ}
    (h : ε ≤ viewDistinguishBias P V x sim D) :
    ∃ D' : StreamingViewDistinguisher X R_V Msg S_D Unit k₁ k₂,
      ε ≤ viewDistinguishBias P V x sim D' :=
  let ⟨r_D, hr_D⟩ := exists_coin_fixing_ge_viewDistinguishBias P V x sim D
  ⟨D.fixCoins r_D, h.trans hr_D⟩

end ViewBias

/-! ### Space-Bounded Streaming Simulators and Streaming Zero-Knowledge -/

/-- A chronological space-bounded streaming simulator with internal memory space $S_S$ and private
randomness $R_S$. On input $x \in X$ and coins `(r, r_S)`, it generates pre-stream prover messages
`genPreMsgs r r_S` before seeing $x$, passes $x$ once through its memory state via
`stepInput (init r r_S) x`, and computes post-stream prover messages purely from the resulting
state $s \in S_S$, `r`, and `r_S`. -/
@[ext] structure StreamingSimulator (X R_V Msg S_S R_S : Type*) (k₁ k₂ : ℕ) where
  /-- Initial simulator memory state from verifier coins $r \in R_V$ and simulator coins $r_S$. -/
  init : R_V → R_S → S_S
  /-- Pre-stream prover messages produced before reading the stream input $x$. -/
  genPreMsgs : R_V → R_S → Fin k₁ → Msg
  /-- Single-pass state transition upon reading the stream input $x \in X$. -/
  stepInput : S_S → X → S_S
  /-- Post-stream prover messages produced from the post-stream simulator state and coins. -/
  genPostMsgs : S_S → R_V → R_S → Fin k₂ → Msg

namespace StreamingSimulator

variable {X R_V Msg S_S S_S' R_S : Type*} {k₁ k₂ : ℕ}
  (sim : StreamingSimulator X R_V Msg S_S R_S k₁ k₂)

/-- Execute a `StreamingSimulator` on input $x$, verifier coins $r$, and simulator coins $r_S$
to produce a `StreamingView`. -/
def run (x : X) (r : R_V) (r_S : R_S) : StreamingView X R_V Msg k₁ k₂ where
  coins := r
  preMsgs := sim.genPreMsgs r r_S
  input := x
  postMsgs := sim.genPostMsgs (sim.stepInput (sim.init r r_S) x) r r_S

/-- Verifier coins recorded in `StreamingSimulator.run`. -/
@[simp, grind =] lemma run_coins (x : X) (r : R_V) (r_S : R_S) : (sim.run x r r_S).coins = r := by
  rfl

/-- Pre-stream messages recorded in `StreamingSimulator.run`. -/
@[simp, grind =] lemma run_preMsgs (x : X) (r : R_V) (r_S : R_S) :
    (sim.run x r r_S).preMsgs = sim.genPreMsgs r r_S := by rfl

/-- Stream input recorded in `StreamingSimulator.run`. -/
@[simp, grind =] lemma run_input (x : X) (r : R_V) (r_S : R_S) : (sim.run x r r_S).input = x := by
  rfl

/-- Post-stream messages recorded in `StreamingSimulator.run`. -/
@[simp, grind =] lemma run_postMsgs (x : X) (r : R_V) (r_S : R_S) : (sim.run x r r_S).postMsgs =
    sim.genPostMsgs (sim.stepInput (sim.init r r_S) x) r r_S := by rfl

/-- Transport a `StreamingSimulator` along a state-space equivalence $e : S_S \simeq S_S'$. -/
def mapState (e : S_S ≃ S_S') : StreamingSimulator X R_V Msg S_S' R_S k₁ k₂ where
  init r r_S := e (sim.init r r_S)
  genPreMsgs := sim.genPreMsgs
  stepInput s' x := e (sim.stepInput (e.symm s') x)
  genPostMsgs s' r r_S := sim.genPostMsgs (e.symm s') r r_S

/-- Output views of `StreamingSimulator.mapState` coincide with those of `sim`. -/
@[simp] lemma mapState_run (e : S_S ≃ S_S') (x : X) (r : R_V) (r_S : R_S) :
    (sim.mapState e).run x r r_S = sim.run x r r_S := by
  ext <;> simp [mapState, Equiv.symm_apply_apply]

end StreamingSimulator

section SpaceBoundedZeroKnowledge

variable {X R_P Msg VMsg : Type*} {k₁ k₂ : ℕ} [Fintype R_P]

private lemma viewDistinguishBias_mapState_verifier
    {R_V S₁ S₂ Z S_D R_D R_S : Type*}
    [Fintype R_V] [Fintype R_S] [Fintype R_D]
    (P : StreamingProver X R_P Msg VMsg k₁ k₂) (V : StreamingVerifier X R_V Msg VMsg S₁ Z k₁ k₂)
    (eV : S₁ ≃ S₂) (x : X) (sim : R_V → R_S → StreamingView X R_V Msg k₁ k₂)
    (D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂) :
    viewDistinguishBias P (V.mapState eV) x sim D = viewDistinguishBias P V x sim D := by
  simp only [viewDistinguishBias, realView_mapState]

/-- Explicit simulator-space-bounded streaming zero-knowledge: for every malicious verifier $V'$
with state space $S_V$ satisfying `HasSpaceBound S_V s`, there exists a chronological
`StreamingSimulator` whose memory state space $S_S$ satisfies `HasSpaceBound S_S s_sim`, such
that for every $x \in L$, every space-$s'$ streaming distinguisher achieves bias at most
$\varepsilon$. -/
def IsSpaceBoundedZeroKnowledgeSIP (L : Set X) (P : StreamingProver X R_P Msg VMsg k₁ k₂)
    (R_V : Type*) [Fintype R_V] (s s_sim s' : ℕ) (ε : ℝ) : Prop :=
  ∀ {S_V : Type u_v} [Fintype S_V], HasSpaceBound S_V s →
    ∀ V' : StreamingVerifier X R_V Msg VMsg S_V Bool k₁ k₂,
      ∃ (S_S : Type u_s) (_ : Fintype S_S) (R_S : Type u_rs) (_ : Fintype R_S) (_ : Nonempty R_S)
        (sim : StreamingSimulator X R_V Msg S_S R_S k₁ k₂), HasSpaceBound S_S s_sim ∧ ∀ x ∈ L,
          ∀ {S_D : Type u_d} [Fintype S_D] {R_D : Type u_rd} [Fintype R_D] [Nonempty R_D],
            HasSpaceBound S_D s' → ∀ D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂,
              viewDistinguishBias P V' x (sim.run x) D ≤ ε

/-- Characterization of `IsSpaceBoundedZeroKnowledgeSIP`. -/
@[grind =] lemma isSpaceBoundedZeroKnowledgeSIP_iff {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s' : ℕ} {ε : ℝ} :
    IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε ↔
      ∀ {S_V : Type u_v} [Fintype S_V], HasSpaceBound S_V s →
        ∀ V' : StreamingVerifier X R_V Msg VMsg S_V Bool k₁ k₂,
          ∃ (S_S : Type u_s) (_ : Fintype S_S) (R_S : Type u_rs) (_ : Fintype R_S)
            (_ : Nonempty R_S) (sim : StreamingSimulator X R_V Msg S_S R_S k₁ k₂),
            HasSpaceBound S_S s_sim ∧ ∀ x ∈ L,
              ∀ {S_D : Type u_d} [Fintype S_D] {R_D : Type u_rd} [Fintype R_D] [Nonempty R_D],
                HasSpaceBound S_D s' → ∀ D : StreamingViewDistinguisher X R_V Msg S_D R_D k₁ k₂,
                  viewDistinguishBias P V' x (sim.run x) D ≤ ε := by rfl

/-- Monotonicity of `IsSpaceBoundedZeroKnowledgeSIP` in verifier space, simulator space,
distinguisher space, and bias bound. -/
lemma IsSpaceBoundedZeroKnowledgeSIP.mono {L : Set X} {P : StreamingProver X R_P Msg VMsg k₁ k₂}
    {R_V : Type*} [Fintype R_V] {s₁ s₂ s_sim₁ s_sim₂ s₁' s₂' : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s₁ s_sim₁ s₁' ε₁)
    (hs : s₂ ≤ s₁) (hsim_le : s_sim₁ ≤ s_sim₂) (hs' : s₂' ≤ s₁') (hε : ε₁ ≤ ε₂) :
    IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s₂ s_sim₂ s₂' ε₂ := by
  intro S_V _ hSV V'
  obtain ⟨S_S, hFS, R_S, hFR, hNR, sim, hSS, hsim⟩ := h (hSV.mono hs) V'
  exact ⟨S_S, hFS, R_S, hFR, hNR, sim, hSS.mono hsim_le,
    fun x hx S_D _ R_D _ _ hSD D ↦ (hsim x hx (hSD.mono hs') D).trans hε⟩

/-- Monotonicity of `IsSpaceBoundedZeroKnowledgeSIP` in the distinguisher space bound $s'$. -/
lemma IsSpaceBoundedZeroKnowledgeSIP.mono_distinguisher {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s₁' s₂' : ℕ} {ε : ℝ}
    (h : IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s₁' ε)
    (hs' : s₂' ≤ s₁') :
    IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s₂' ε :=
  IsSpaceBoundedZeroKnowledgeSIP.mono h le_rfl le_rfl hs' le_rfl

/-- Monotonicity of `IsSpaceBoundedZeroKnowledgeSIP` in the bias bound $\varepsilon$. -/
lemma IsSpaceBoundedZeroKnowledgeSIP.mono_bias {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s' : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε₁)
    (hε : ε₁ ≤ ε₂) :
    IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε₂ :=
  IsSpaceBoundedZeroKnowledgeSIP.mono h le_rfl le_rfl le_rfl hε

/-- Any valid space-bounded zero-knowledge bias bound satisfies $0 \le \varepsilon$ (using trivial
$1$-state verifier and distinguisher spaces). -/
lemma IsSpaceBoundedZeroKnowledgeSIP.nonneg {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s' : ℕ} {ε : ℝ}
    (h : IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε)
    (hL : L.Nonempty) (hVMsg : Nonempty VMsg) : 0 ≤ ε := by
  let V₀ : StreamingVerifier X R_V Msg VMsg (PUnit.{u_v + 1}) Bool k₁ k₂ :=
    { init := fun _ ↦ PUnit.unit, preChallenge := fun _ _ ↦ Classical.arbitrary VMsg
      preUpdate := fun _ _ _ ↦ PUnit.unit, streamUpdate := fun _ _ ↦ PUnit.unit
      postChallenge := fun _ _ ↦ Classical.arbitrary VMsg
      postUpdate := fun _ _ _ ↦ PUnit.unit, decide := fun _ ↦ true }
  have hSV : HasSpaceBound (PUnit.{u_v + 1}) s := by
    rw [hasSpaceBound_iff, Fintype.card_punit]; exact Nat.one_le_two_pow
  obtain ⟨_, _, _, _, _, sim, _, hsim⟩ := h hSV V₀
  obtain ⟨x, hx⟩ := hL
  let D₀ : StreamingViewDistinguisher X R_V Msg (PUnit.{u_d + 1}) (PUnit.{u_rd + 1}) k₁ k₂ :=
    { init := fun _ ↦ PUnit.unit, stepCoins := fun _ _ ↦ PUnit.unit
      stepPre := fun _ _ _ ↦ PUnit.unit, stepInput := fun _ _ ↦ PUnit.unit
      stepPost := fun _ _ _ ↦ PUnit.unit, output := fun _ ↦ false }
  have hSD : HasSpaceBound (PUnit.{u_d + 1}) s' := by
    rw [hasSpaceBound_iff, Fintype.card_punit]; exact Nat.one_le_two_pow
  exact (viewDistinguishBias_nonneg P V₀ x (sim.run x) D₀).trans (hsim x hx hSD D₀)

/-- To prove `IsSpaceBoundedZeroKnowledgeSIP`, it suffices to bound deterministic distinguishers
(`Unit`) for every malicious verifier. -/
theorem isSpaceBoundedZeroKnowledgeSIP_of_deterministic {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s' : ℕ} {ε : ℝ}
    (h : ∀ {S_V : Type u_v} [Fintype S_V], HasSpaceBound S_V s →
      ∀ V' : StreamingVerifier X R_V Msg VMsg S_V Bool k₁ k₂,
        ∃ (S_S : Type u_s) (_ : Fintype S_S) (R_S : Type u_rs) (_ : Fintype R_S) (_ : Nonempty R_S)
          (sim : StreamingSimulator X R_V Msg S_S R_S k₁ k₂), HasSpaceBound S_S s_sim ∧ ∀ x ∈ L,
            ∀ {S_D : Type u_d} [Fintype S_D], HasSpaceBound S_D s' →
              ∀ D : StreamingViewDistinguisher X R_V Msg S_D Unit k₁ k₂,
                viewDistinguishBias P V' x (sim.run x) D ≤ ε) :
    IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε := by
  intro S_V _ hSV V'
  obtain ⟨S_S, hFS, R_S, hFR, hNR, sim, hSS, hsim⟩ := h hSV V'
  refine ⟨S_S, hFS, R_S, hFR, hNR, sim, hSS, fun x hx S_D _ R_D _ _ hSD D ↦ ?_⟩
  obtain ⟨r_D, hr_D⟩ := exists_coin_fixing_ge_viewDistinguishBias P V' x (sim.run x) D
  exact hr_D.trans (hsim x hx hSD (D.fixCoins r_D))

/-- Universe-polymorphic application of `IsSpaceBoundedZeroKnowledgeSIP` to a verifier and
distinguishers in arbitrary universe levels. -/
theorem IsSpaceBoundedZeroKnowledgeSIP.apply {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s' : ℕ} {ε : ℝ}
    (h : IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε)
    {S_V' : Type*} [Fintype S_V'] (hSV : HasSpaceBound S_V' s)
    (V' : StreamingVerifier X R_V Msg VMsg S_V' Bool k₁ k₂) :
    ∃ (S_S : Type u_s) (_ : Fintype S_S) (R_S : Type u_rs) (_ : Fintype R_S) (_ : Nonempty R_S)
      (sim : StreamingSimulator X R_V Msg S_S R_S k₁ k₂), HasSpaceBound S_S s_sim ∧ ∀ x ∈ L,
        ∀ {S_D' : Type*} [Fintype S_D'] {R_D' : Type*} [Fintype R_D'] [Nonempty R_D'],
          HasSpaceBound S_D' s' → ∀ D : StreamingViewDistinguisher X R_V Msg S_D' R_D' k₁ k₂,
            viewDistinguishBias P V' x (sim.run x) D ≤ ε := by
  let eV : S_V' ≃ ULift.{u_v} (Fin (Fintype.card S_V')) :=
    (Fintype.equivFin S_V').trans Equiv.ulift.symm
  obtain ⟨S_S, hFS, R_S, hFR, hNR, sim, hSS, hsim⟩ := h (hasSpaceBound_of_equiv eV hSV)
    (V'.mapState eV)
  refine ⟨S_S, hFS, R_S, hFR, hNR, sim, hSS, fun x hx S_D' _ R_D' _ _ hSD D ↦ ?_⟩
  let eSD : S_D' ≃ ULift.{u_d} (Fin (Fintype.card S_D')) :=
    (Fintype.equivFin S_D').trans Equiv.ulift.symm
  let eRD : R_D' ≃ ULift.{u_rd} (Fin (Fintype.card R_D')) :=
    (Fintype.equivFin R_D').trans Equiv.ulift.symm
  have hle := hsim x hx (hasSpaceBound_of_equiv eSD hSD) (D.mapState eSD eRD)
  rwa [viewDistinguishBias_mapState_verifier, viewDistinguishBias_mapState] at hle

/-- Construct `IsSpaceBoundedZeroKnowledgeSIP` by checking only canonical `Fin` state spaces and
deterministic distinguishers (`Unit`). -/
theorem isSpaceBoundedZeroKnowledgeSIP_of_fin {L : Set X}
    {P : StreamingProver X R_P Msg VMsg k₁ k₂} {R_V : Type*} [Fintype R_V]
    {s s_sim s' : ℕ} {ε : ℝ}
    (h : ∀ {n : ℕ}, n ≤ 2 ^ s → ∀ V' : StreamingVerifier X R_V Msg VMsg (Fin n) Bool k₁ k₂,
      ∃ (m k : ℕ) (sim : StreamingSimulator X R_V Msg (Fin m) (Fin (k + 1)) k₁ k₂),
        m ≤ 2 ^ s_sim ∧ ∀ x ∈ L, ∀ {d : ℕ}, d ≤ 2 ^ s' →
          ∀ D : StreamingViewDistinguisher X R_V Msg (Fin d) Unit k₁ k₂,
            viewDistinguishBias P V' x (sim.run x) D ≤ ε) :
    IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ε := by
  refine isSpaceBoundedZeroKnowledgeSIP_of_deterministic fun {S_V} _ hSV V' ↦ ?_
  let eV : S_V ≃ Fin (Fintype.card S_V) := Fintype.equivFin S_V
  obtain ⟨m, k, sim, hm, hsim⟩ := h (hasSpaceBound_iff.mp hSV) (V'.mapState eV)
  let sim' : StreamingSimulator X R_V Msg (ULift.{u_s} (Fin m))
      (ULift.{u_rs} (Fin (k + 1))) k₁ k₂ :=
    { init := fun r u ↦ ULift.up (sim.init r u.down)
      genPreMsgs := fun r u ↦ sim.genPreMsgs r u.down
      stepInput := fun st x ↦ ULift.up (sim.stepInput st.down x)
      genPostMsgs := fun st r u ↦ sim.genPostMsgs st.down r u.down }
  have hSS : HasSpaceBound (ULift.{u_s} (Fin m)) s_sim := by
    rw [hasSpaceBound_iff, Fintype.card_ulift, Fintype.card_fin]; exact hm
  refine ⟨ULift.{u_s} (Fin m), inferInstance, ULift.{u_rs} (Fin (k + 1)), inferInstance,
    ⟨ULift.up ⟨0, Nat.succ_pos k⟩⟩, sim', hSS, fun x hx {S_D} _ hSD D ↦ ?_⟩
  let eD : S_D ≃ Fin (Fintype.card S_D) := Fintype.equivFin S_D
  have hle := hsim x hx (hasSpaceBound_iff.mp hSD) (D.mapState eD (Equiv.refl Unit))
  rw [viewDistinguishBias_mapState_verifier, viewDistinguishBias_mapState] at hle
  have hrun : ∀ (r : R_V) (u : ULift.{u_rs} (Fin (k + 1))),
      sim'.run x r u = sim.run x r u.down := by
    intro r u; rfl
  have heq :
      uniformProb (fun p : R_V × ULift.{u_rs} (Fin (k + 1)) × Unit ↦
        D.run p.2.2 (sim'.run x p.1 p.2.1) = true) =
        uniformProb (fun p : R_V × Fin (k + 1) × Unit ↦
          D.run p.2.2 (sim.run x p.1 p.2.1) = true) :=
    uniformProb_congr_equiv
      (Equiv.prodCongr (Equiv.refl R_V) (Equiv.prodCongr Equiv.ulift (Equiv.refl Unit)))
      fun p ↦ by simp [hrun]
  rw [viewDistinguishBias, heq, ← viewDistinguishBias]; exact hle

/-- **Non-vacuity separation**: an input-echoing $(0, 1)$-round prover over `Bool` cannot be
simulated by any $0$-bit-space streaming simulator ($|S_S| \le 1$) with distinguishing bias
strictly less than $1 / 2$ against $1$-bit-space streaming distinguishers. -/
theorem not_isSpaceBoundedZeroKnowledgeSIP_echo {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd}
      (Set.univ : Set Bool)
      ({ preMsg := fun i ↦ i.elim0, postMsg := fun _ x _ _ _ ↦ x } :
        StreamingProver Bool Unit Bool Unit 0 1)
      Unit 0 0 1 ε := by
  intro hzk
  let P : StreamingProver Bool Unit Bool Unit 0 1 :=
    { preMsg := fun i ↦ i.elim0, postMsg := fun _ x _ _ _ ↦ x }
  let V₀ : StreamingVerifier Bool Unit Bool Unit Unit Bool 0 1 :=
    { init := fun _ ↦ (), preChallenge := fun i ↦ i.elim0
      preUpdate := fun i ↦ i.elim0, streamUpdate := fun _ _ ↦ ()
      postChallenge := fun _ _ ↦ (), postUpdate := fun _ _ _ ↦ (), decide := fun _ ↦ true }
  let D₀ : StreamingViewDistinguisher Bool Unit Bool Bool Unit 0 1 :=
    { init := fun _ ↦ false, stepCoins := fun s _ ↦ s
      stepPre := fun i ↦ i.elim0, stepInput := fun _ x ↦ x
      stepPost := fun _ s m ↦ decide (s = m), output := fun s ↦ s }
  obtain ⟨S_S, _, R_S, _, _, sim, hSS, hsim⟩ := hzk.apply (hasSpaceBound_unit 0) V₀
  have hSub : Subsingleton S_S := Fintype.card_le_one_iff_subsingleton.mp (hasSpaceBound_iff.mp hSS)
  have hreal : ∀ x : Bool,
      uniformProb (fun p : Unit × Unit × Unit ↦ D₀.run p.2.2 (realView P V₀ x p.2.1 p.1) = true) =
        1 := by
    intro x
    have hfilt : Finset.univ.filter (fun p : Unit × Unit × Unit ↦
        D₀.run p.2.2 (realView P V₀ x p.2.1 p.1) = true) = Finset.univ := by
      ext p; simp [D₀, P, realView_def, runPostMsgs_one, Fin.foldl_succ, Fin.foldl_zero]
    rw [uniformProb_def, hfilt, Finset.card_univ, div_self (by positivity)]
  have hrun_sim : ∀ (x : Bool) (r_S : R_S),
      D₀.run () (sim.run x () r_S) =
        decide (x = sim.genPostMsgs (sim.stepInput (sim.init () r_S) false) () r_S 0) := by
    intro x r_S
    have hst : sim.stepInput (sim.init () r_S) x = sim.stepInput (sim.init () r_S) false :=
      Subsingleton.elim _ _
    simp [D₀, StreamingSimulator.run, hst, Fin.foldl_succ, Fin.foldl_zero]
  let pT := uniformProb (fun p : Unit × R_S × Unit ↦ D₀.run p.2.2 (sim.run true p.1 p.2.1) = true)
  let pF := uniformProb (fun p : Unit × R_S × Unit ↦ D₀.run p.2.2 (sim.run false p.1 p.2.1) = true)
  have hsum : pT + pF = 1 := by
    have hcomp : ∀ p : Unit × R_S × Unit,
        (D₀.run p.2.2 (sim.run false p.1 p.2.1) = true) ↔
          ¬ (D₀.run p.2.2 (sim.run true p.1 p.2.1) = true) := by
      intro ⟨u₁, r_S, u₂⟩
      cases u₁; cases u₂
      rw [hrun_sim false r_S, hrun_sim true r_S]
      cases sim.genPostMsgs (sim.stepInput (sim.init () r_S) false) () r_S 0 <;> decide
    have hcard :
        (Finset.univ.filter (fun p : Unit × R_S × Unit ↦
          D₀.run p.2.2 (sim.run true p.1 p.2.1) = true)).card +
        (Finset.univ.filter (fun p : Unit × R_S × Unit ↦
          D₀.run p.2.2 (sim.run false p.1 p.2.1) = true)).card =
          Fintype.card (Unit × R_S × Unit) := by
      have heq_filt : Finset.univ.filter (fun p : Unit × R_S × Unit ↦
          D₀.run p.2.2 (sim.run false p.1 p.2.1) = true) =
          Finset.univ.filter (fun p : Unit × R_S × Unit ↦
            ¬ (D₀.run p.2.2 (sim.run true p.1 p.2.1) = true)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcomp p
      rw [heq_filt, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hpos : (0 : ℝ) < (Fintype.card (Unit × R_S × Unit) : ℝ) := by positivity
    simp only [pT, pF, uniformProb_def]
    rw [← add_div, ← Nat.cast_add, hcard, div_self hpos.ne']
  have hT := hsim true (Set.mem_univ true) (hasSpaceBound_bool le_rfl) D₀
  have hF := hsim false (Set.mem_univ false) (hasSpaceBound_bool le_rfl) D₀
  rw [viewDistinguishBias, hreal true] at hT
  rw [viewDistinguishBias, hreal false] at hF
  have hT' : 1 - pT ≤ ε := (le_abs_self (1 - pT)).trans hT
  have hF' : 1 - pF ≤ ε := (le_abs_self (1 - pF)).trans hF
  linarith

end SpaceBoundedZeroKnowledge

section SpaceBoundedZeroKnowledgeFamily

variable {X R_P Msg VMsg : ℕ → Type*} {k₁ k₂ : ℕ → ℕ} [∀ n, Fintype (R_P n)]
  {L : (n : ℕ) → Set (X n)}
  {P : (n : ℕ) → StreamingProver (X n) (R_P n) (Msg n) (VMsg n) (k₁ n) (k₂ n)}

/-- Asymptotic $o(1)$-bias space-bounded streaming zero-knowledge for a family of languages and
streaming interactive protocols indexed by $n \in \mathbb{N}$ with simulator space bound
`s_sim`. -/
def IsSpaceBoundedZeroKnowledgeSIPFamily (L : (n : ℕ) → Set (X n))
    (P : (n : ℕ) → StreamingProver (X n) (R_P n) (Msg n) (VMsg n) (k₁ n) (k₂ n))
    (R_V : ℕ → Type*) [∀ n, Fintype (R_V n)] (s s_sim s' : ℕ → ℕ) : Prop :=
  ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ n : ℕ, IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd}
      (L n) (P n) (R_V n) (s n) (s_sim n) (s' n) (ε n)

/-- Characterization of `IsSpaceBoundedZeroKnowledgeSIPFamily`. -/
@[grind =] lemma isSpaceBoundedZeroKnowledgeSIPFamily_iff
    {R_V : ℕ → Type*} [∀ n, Fintype (R_V n)] {s s_sim s' : ℕ → ℕ} :
    IsSpaceBoundedZeroKnowledgeSIPFamily.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' ↔
      ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd}
          (L n) (P n) (R_V n) (s n) (s_sim n) (s' n) (ε n) := by rfl

/-- Any family of protocols with bias `ε n → 0` satisfies
`IsSpaceBoundedZeroKnowledgeSIPFamily`. -/
lemma IsSpaceBoundedZeroKnowledgeSIPFamily.of_bound {R_V : ℕ → Type*} [∀ n, Fintype (R_V n)]
    {s s_sim s' : ℕ → ℕ} {ε : ℕ → ℝ} (hlim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hzk : ∀ n, IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd}
      (L n) (P n) (R_V n) (s n) (s_sim n) (s' n) (ε n)) :
    IsSpaceBoundedZeroKnowledgeSIPFamily.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' :=
  ⟨ε, hlim, hzk⟩

/-- Every family of perfect ($0$-bias) space-bounded zero-knowledge SIPs satisfies
`IsSpaceBoundedZeroKnowledgeSIPFamily`. -/
lemma IsSpaceBoundedZeroKnowledgeSIPFamily.of_zero {R_V : ℕ → Type*} [∀ n, Fintype (R_V n)]
    {s s_sim s' : ℕ → ℕ}
    (hzk : ∀ n, IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd}
      (L n) (P n) (R_V n) (s n) (s_sim n) (s' n) 0) :
    IsSpaceBoundedZeroKnowledgeSIPFamily.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s s_sim s' :=
  IsSpaceBoundedZeroKnowledgeSIPFamily.of_bound tendsto_const_nhds hzk

/-- Monotonicity of `IsSpaceBoundedZeroKnowledgeSIPFamily`. -/
lemma IsSpaceBoundedZeroKnowledgeSIPFamily.mono {R_V : ℕ → Type*} [∀ n, Fintype (R_V n)]
    {s₁ s₂ s_sim₁ s_sim₂ s₁' s₂' : ℕ → ℕ}
    (h : IsSpaceBoundedZeroKnowledgeSIPFamily.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s₁ s_sim₁ s₁')
    (hs : ∀ n, s₂ n ≤ s₁ n) (hsim : ∀ n, s_sim₁ n ≤ s_sim₂ n) (hs' : ∀ n, s₂' n ≤ s₁' n) :
    IsSpaceBoundedZeroKnowledgeSIPFamily.{u_v, u_s, u_rs, u_d, u_rd} L P R_V s₂ s_sim₂ s₂' :=
  let ⟨ε, hlim, hzk⟩ := h
  ⟨ε, hlim, fun n ↦ IsSpaceBoundedZeroKnowledgeSIP.mono (hzk n) (hs n) (hsim n) (hs' n) le_rfl⟩

end SpaceBoundedZeroKnowledgeFamily

/-! ### White-Box Maximum-Probability Oracle -/

section WhiteboxOracle

variable {S Y R Z : Type*} [Fintype Y] [Nonempty Y] [Fintype R] [DecidableEq Z]

/-- White-box maximum transition probability oracle: given a randomized transition
$\mathrm{step} : S \to Y \to R \to Z$, state $b \in S$, and target value $z \in Z$, computes
$$\max_{y \in Y} \Pr_{r \in R}[\mathrm{step}(b, y, r) = z].$$ -/
noncomputable def whiteboxMaxProb (step : S → Y → R → Z) (b : S) (z : Z) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ uniformProb (fun r : R ↦ step b y r = z))

/-- Every token $y \in Y$ has transition probability bounded above by `whiteboxMaxProb`. -/
lemma uniformProb_le_whiteboxMaxProb (step : S → Y → R → Z) (b : S) (z : Z) (y : Y) :
    uniformProb (fun r : R ↦ step b y r = z) ≤ whiteboxMaxProb step b z :=
  Finset.le_sup' (fun y : Y ↦ uniformProb (fun r : R ↦ step b y r = z)) (Finset.mem_univ y)

/-- `whiteboxMaxProb` is always nonnegative. -/
lemma whiteboxMaxProb_nonneg (step : S → Y → R → Z) (b : S) (z : Z) :
    0 ≤ whiteboxMaxProb step b z := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (uniformProb_nonneg _).trans (uniformProb_le_whiteboxMaxProb step b z y)

/-- `whiteboxMaxProb` is always at most $1$. -/
lemma whiteboxMaxProb_le_one (step : S → Y → R → Z) (b : S) (z : Z) :
    whiteboxMaxProb step b z ≤ 1 := Finset.sup'_le _ _ fun _ _ ↦ uniformProb_le_one _

/-- There exists an input token $y \in Y$ attaining `whiteboxMaxProb`. -/
theorem exists_eq_whiteboxMaxProb (step : S → Y → R → Z) (b : S) (z : Z) :
    ∃ y : Y, whiteboxMaxProb step b z = uniformProb (fun r : R ↦ step b y r = z) := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y : Y ↦ uniformProb (fun r : R ↦ step b y r = z))
  exact ⟨y, hy⟩

/-- Characterization of upper bounds on `whiteboxMaxProb`. -/
lemma whiteboxMaxProb_le_iff {step : S → Y → R → Z} {b : S} {z : Z} {t : ℝ} :
    whiteboxMaxProb step b z ≤ t ↔ ∀ y : Y, uniformProb (fun r : R ↦ step b y r = z) ≤ t := by
  rw [whiteboxMaxProb, Finset.sup'_le_iff]
  exact ⟨fun h y ↦ h y (Finset.mem_univ y), fun h y _ ↦ h y⟩

/-- Characterization of lower bounds on `whiteboxMaxProb`. -/
lemma le_whiteboxMaxProb_iff {step : S → Y → R → Z} {b : S} {z : Z} {t : ℝ} :
    t ≤ whiteboxMaxProb step b z ↔ ∃ y : Y, t ≤ uniformProb (fun r : R ↦ step b y r = z) := by
  rw [whiteboxMaxProb, Finset.le_sup'_iff]
  exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Finset.mem_univ y, hy⟩⟩

end WhiteboxOracle

/-! ### Private Non-Vacuity Witnesses -/

section ConcreteWitnesses

private theorem exists_nontrivial_zk_sip_witness :
    ∃ (L : Set (Fin 2 → Bool)) (P : StreamingProver (Fin 2 → Bool) Bool Bool Bool 1 1)
      (V : StreamingVerifier (Fin 2 → Bool) Bool Bool Bool (Bool × Bool × Bool) Bool 1 1),
      L.Nonempty ∧ Lᶜ.Nonempty ∧
      (∃ r₁ r₂, runPreMsgs P V r₁ false ≠ runPreMsgs P V r₂ false) ∧ IsSIP L P V ∧
      (∀ s s_sim s' : ℕ,
        IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P Bool s s_sim s' 0) ∧
      (∀ s s_sim s' : ℕ → ℕ,
        IsSpaceBoundedZeroKnowledgeSIPFamily.{u_v, u_s, u_rs, u_d, u_rd}
          (fun _ ↦ L) (fun _ ↦ P) (fun _ ↦ Bool) s s_sim s') := by
  let L : Set (Fin 2 → Bool) := {x | x 0 = x 1}
  let P : StreamingProver (Fin 2 → Bool) Bool Bool Bool 1 1 :=
    { preMsg := fun _ r_P _ ↦ r_P
      postMsg := fun _ x r_P preChals _ ↦
        if x 0 = x 1 then Bool.xor r_P (preChals 0) else false }
  let V : StreamingVerifier (Fin 2 → Bool) Bool Bool Bool (Bool × Bool × Bool) Bool 1 1 :=
    { init := fun r_V ↦ (r_V, false, false), preChallenge := fun _ s ↦ s.1
      preUpdate := fun _ s m ↦ (s.1, m, s.2.2)
      streamUpdate := fun s x ↦ (s.1, s.2.1, decide (x 0 = x 1))
      postChallenge := fun _ s ↦ s.1
      postUpdate := fun _ s m ↦ (s.1, s.2.1, s.2.2 && decide (m = Bool.xor s.2.1 s.1))
      decide := fun s ↦ s.2.2 }
  have hpre_ne : ∃ r₁ r₂, runPreMsgs P V r₁ false ≠ runPreMsgs P V r₂ false := by
    refine ⟨true, false, fun h ↦ ?_⟩
    have h0 := congrFun h 0; simp only [runPrePrefix_one_msgs, P] at h0; cases h0
  have hSIP : IsSIP L P V := by
    rw [isSIP_iff, isSIPWith_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx P' ↦ ?_⟩
    · have hfilt : Finset.univ.filter (fun p : Bool × Bool ↦
          runProtocol P V x p.1 p.2 = true) = Finset.univ := by
        ext ⟨r_P, r_V⟩
        rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, iff_true]
        rw [runProtocol_apply, runPostState_one, runPreState_one, runPrePrefix_one_chals]
        have hx' : x 0 = x 1 := hx; simp [V, P, hx']
      rw [uniformProb_def, hfilt, Finset.card_univ, div_self (by norm_num)]; norm_num
    · have hfilt : Finset.univ.filter (fun r_V : Bool ↦
          runProtocol P' V x () r_V = true) = ∅ := by
        ext r_V; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        rw [runProtocol_apply, runPostState_one, runPreState_one]
        have hfalse : decide (x 0 = x 1) = false := decide_eq_false hx; simp [V, hfalse]
      rw [uniformProb_def, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]; norm_num
  have hSBZK : ∀ s s_sim s' : ℕ,
      IsSpaceBoundedZeroKnowledgeSIP.{u_v, u_s, u_rs, u_d, u_rd} L P Bool s s_sim s' 0 := by
    intro s s_sim s' S_V _ _ V'
    let sim : StreamingSimulator (Fin 2 → Bool) Bool Bool (PUnit.{u_s + 1})
        (ULift.{u_rs} Bool) 1 1 :=
      { init := fun _ _ ↦ PUnit.unit, genPreMsgs := fun _ u _ ↦ u.down
        stepInput := fun st _ ↦ st
        genPostMsgs := fun _ r u _ ↦ Bool.xor u.down (V'.preChallenge 0 (V'.init r)) }
    have hSS : HasSpaceBound (PUnit.{u_s + 1}) s_sim := by
      rw [hasSpaceBound_iff, Fintype.card_punit]; exact Nat.one_le_two_pow
    refine ⟨PUnit.{u_s + 1}, inferInstance, ULift.{u_rs} Bool, inferInstance,
      ⟨⟨false⟩⟩, sim, hSS, fun x hx S_D _ R_D _ _ _ D ↦ ?_⟩
    let e : Bool × Bool ≃ Bool × ULift.{u_rs} Bool :=
      Equiv.prodCongr (Equiv.refl Bool) Equiv.ulift.symm
    have he : ∀ p : Bool × Bool, sim.run x (e p).1 (e p).2 = realView P V' x p.2 p.1 := by
      intro ⟨r, u⟩; have hx' : x 0 = x 1 := hx
      ext <;> simp [sim, realView_def, runPrePrefix_one_msgs, runPostMsgs_one,
        runPrePrefix_one_chals, P, e, hx']
    rw [viewDistinguishBias_eq_zero_of_equiv P V' x (sim.run x) D e he]
  exact ⟨L, P, V, ⟨fun _ ↦ true, rfl⟩, ⟨![true, false], by decide⟩, hpre_ne, hSIP,
    hSBZK,
    fun s s_sim s' ↦ IsSpaceBoundedZeroKnowledgeSIPFamily.of_zero fun n ↦
      hSBZK (s n) (s_sim n) (s' n)⟩

private theorem exists_whiteboxMaxProb_witness :
    ∃ step : Bool → Bool → Bool → Bool,
      whiteboxMaxProb step true true = 1 ∧ whiteboxMaxProb step false true = 1 / 2 := by
  let step : Bool → Bool → Bool → Bool := fun b y r ↦ if y then (b || r) else (b && r)
  refine ⟨step, ?_, ?_⟩
  · have h_true : uniformProb (fun r : Bool ↦ step true true r = true) = 1 := by
      have hfilt : Finset.univ.filter (fun r : Bool ↦ step true true r = true) = Finset.univ := by
        ext r; cases r <;> simp [step]
      rw [uniformProb_def, hfilt, Finset.card_univ, Fintype.card_bool]; norm_num
    exact le_antisymm (whiteboxMaxProb_le_one step true true)
      (h_true ▸ uniformProb_le_whiteboxMaxProb step true true true)
  · have h_false : uniformProb (fun r : Bool ↦ step false false r = true) = 0 := by
      have hfilt : Finset.univ.filter (fun r : Bool ↦ step false false r = true) = ∅ := by
        ext r; simp [step]
      rw [uniformProb_def, hfilt, Finset.card_empty]; norm_num
    have h_true : uniformProb (fun r : Bool ↦ step false true r = true) = 1 / 2 := by
      have hfilt : (Finset.univ.filter (fun r : Bool ↦ step false true r = true)).card = 1 := by
        decide
      rw [uniformProb_def, hfilt, Fintype.card_bool]; norm_num
    apply le_antisymm
    · rw [whiteboxMaxProb_le_iff]; intro y; cases y
      · linarith [h_false]
      · exact h_true.le
    · rw [le_whiteboxMaxProb_iff]; exact ⟨true, h_true.ge⟩

end ConcreteWitnesses

end PaperLib.Computability
