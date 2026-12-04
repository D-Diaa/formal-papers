module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Computability.CommunicationComplexity.RandomizedOneWay

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# One-Way Communication Problems for Indexing, Reconstruction, and Pair Recovery

Foundational one-way communication complexity problems, protocol transport combinators,
Alice coin-fixing reductions, and message-fiber decomposition identities over finite alphabets:

1. **Protocol transport combinators and Alice coin-fixing**: equivalence transport of message
   spaces (`PaperLib.CommunicationComplexity.OneWayProtocol.equivMsg`,
   `PaperLib.CommunicationComplexity.RandOneWayProtocol.equivMsg`) preserving protocol execution,
   and fixing Alice's random coins while preserving Bob's private coins
   (`PaperLib.CommunicationComplexity.RandOneWayProtocol.fixAliceRand`), with Fubini and averaging
   principles.
2. **Average-case success probabilities and expected scores**: uniform success probabilities and
   expected agreement scores for `SEARCH-INDEX` (`searchIndexSuccessProb`), `DECISION-INDEX`
   (`decisionIndexSuccessProb`), and `RECONSTRUCT` (`reconstructExpectedScore`), together with
   range bounds and Yao-type deterministic coin-fixing theorems.
3. **Out-of-set recovery probabilities for `PAIR` and `PAIR(x)`**: `pairOutOfSetProb` and
   `pairWithAuxOutOfSetProb` measuring pair-recovery success outside a message-indexed coordinate
   subset, together with complement union bounds reducing unconditional out-of-set recovery to
   conditioning on high-probability events.
4. **Deterministic-Alice message-fiber decomposition**: message fibers `msgFiber`, partition and
   expectation decomposition identities, most-frequent coordinate symbols `mostFrequentSymbol`,
   convex-combination bounds against arbitrary probability mass functions, and Alice coin-fixing
   reductions for `pairOutOfSetProb` and `pairWithAuxOutOfSetProb`.

All declarations in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CommunicationComplexity.OneWayProtocol.equivMsg`,
  `PaperLib.CommunicationComplexity.RandOneWayProtocol.equivMsg`,
  `PaperLib.CommunicationComplexity.RandOneWayProtocol.fixAliceRand`.
- `PaperLib.CommunicationComplexity.searchIndexSuccessProb`,
  `PaperLib.CommunicationComplexity.decisionIndexSuccessProb`,
  `PaperLib.CommunicationComplexity.reconstructExpectedScore`.
- `PaperLib.CommunicationComplexity.pairOutOfSetProb`,
  `PaperLib.CommunicationComplexity.pairWithAuxOutOfSetProb`.
- `PaperLib.CommunicationComplexity.msgFiber`,
  `PaperLib.CommunicationComplexity.mostFrequentSymbol`.

## Main results

- `PaperLib.CommunicationComplexity.RandOneWayProtocol.uniformPayoff_eq_uniformExpect_fixAliceRand`,
  `PaperLib.CommunicationComplexity.RandOneWayProtocol.exists_deterministic_alice_ge_uniformExpect`,
  `PaperLib.CommunicationComplexity.RandOneWayProtocol.exists_deterministic_alice_ge_uniformProb`.
- `PaperLib.CommunicationComplexity.exists_deterministic_ge_searchIndexSuccessProb`,
  `PaperLib.CommunicationComplexity.exists_deterministic_ge_decisionIndexSuccessProb`,
  `PaperLib.CommunicationComplexity.exists_deterministic_ge_reconstructExpectedScore`.
- `PaperLib.CommunicationComplexity.pairSuccess_notMem_le_compl_add_pairOutOfSetProb`,
  `PaperLib.CommunicationComplexity.pairWithAuxSuccess_notMem_le_compl_add_pairWithAuxOutOfSetProb`.
- `PaperLib.CommunicationComplexity.card_univ_eq_sum_card_msgFiber`,
  `PaperLib.CommunicationComplexity.sum_eq_sum_msgFiber`,
  `PaperLib.CommunicationComplexity.uniformExpect_eq_sum_msgFiber`,
  `PaperLib.CommunicationComplexity.card_filter_eq_le_mostFrequentSymbol`,
  `PaperLib.CommunicationComplexity.sum_pmf_mul_card_filter_eq_le_mostFrequentSymbol`,
  `PaperLib.CommunicationComplexity.exists_deterministic_alice_ge_pairOutOfSetProb`,
  `PaperLib.CommunicationComplexity.exists_deterministic_alice_ge_pairWithAuxOutOfSetProb`,
  `PaperLib.CommunicationComplexity.pairWithAuxOutOfSetProb_le_uniformExpect_mostFrequentSymbol`,
  `PaperLib.CommunicationComplexity.pairOutOfSetProb_le_uniformExpect_mostFrequentSymbol`.

## References

- I. Kremer, N. Nisan, and D. Ron, *On randomized one-round communication complexity*,
  Comput. Complexity **8** (1999), no. 1, 21–49. `doi:10.1007/s000370050018`, `Zbl 0942.68059`.
- A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020. `ISBN 978-1-108-49798-5`, `Zbl 1436.68005`.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011. `ISBN 978-0-521-19681-9`, `Zbl 1256.94002`.
-/

public section

open CommunicationComplexity

namespace PaperLib.CommunicationComplexity

private lemma uniformProb_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → Prop) (Q : Ω₂ → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q (e x)) :
    uniformProb P = uniformProb Q := by
  rw [uniformProb_def, uniformProb_def, Fintype.card_congr e]
  congr 1
  exact_mod_cast Finset.card_equiv e (fun x ↦ by simp [hPQ])

private lemma uniformExpect_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) (hfg : ∀ x, f x = g (e x)) :
    uniformExpect f = uniformExpect g := by
  rw [uniformExpect_def, uniformExpect_def, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e f g hfg

private lemma uniformProb_prod_snd {R Ω : Type*} [Fintype R] [Nonempty R] [Fintype Ω]
    (Q : Ω → Prop) [DecidablePred Q] :
    uniformProb (fun p : R × Ω ↦ Q p.2) = uniformProb Q := by
  rw [uniformProb_def, uniformProb_def, Fintype.card_prod, Nat.cast_mul]
  have hfilt : Finset.univ.filter (fun p : R × Ω ↦ Q p.2) =
      Finset.univ ×ˢ Finset.univ.filter Q := by
    ext ⟨r, x⟩
    simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ hR]

/-! ### Protocol Transport Combinators and Alice Coin-Fixing -/

section ProtocolTransport

variable {X Y Z M₁ M₂ M R R_A R_B : Type*}

/-- Transport a deterministic one-way protocol across an equivalence `e : M₁ ≃ M₂` of message
spaces by post-composing Alice's encoder with `e` and pre-composing Bob's decoder with
`e.symm`. -/
@[expose] def OneWayProtocol.equivMsg (π : OneWayProtocol X Y Z M₁) (e : M₁ ≃ M₂) :
    OneWayProtocol X Y Z M₂ where
  enc x := e (π.enc x)
  dec p := π.dec (e.symm p.1, p.2)

/-- Definitional equality unfolding `OneWayProtocol.equivMsg`. -/
lemma OneWayProtocol.equivMsg_def (π : OneWayProtocol X Y Z M₁) (e : M₁ ≃ M₂) :
    OneWayProtocol.equivMsg π e = ⟨fun x ↦ e (π.enc x), fun p ↦ π.dec (e.symm p.1, p.2)⟩ := by
  rfl

/-- Alice's encoding map in `OneWayProtocol.equivMsg`. -/
@[simp, grind =] lemma OneWayProtocol.equivMsg_enc (π : OneWayProtocol X Y Z M₁)
    (e : M₁ ≃ M₂) (x : X) : (OneWayProtocol.equivMsg π e).enc x = e (π.enc x) := by rfl

/-- Bob's decoding map in `OneWayProtocol.equivMsg`. -/
@[simp, grind =] lemma OneWayProtocol.equivMsg_dec (π : OneWayProtocol X Y Z M₁)
    (e : M₁ ≃ M₂) (p : M₂ × Y) :
    (OneWayProtocol.equivMsg π e).dec p = π.dec (e.symm p.1, p.2) := by rfl

/-- Transporting a deterministic one-way protocol along a message equivalence preserves outputs
pointwise on all inputs. -/
@[grind =] lemma OneWayProtocol.equivMsg_run (π : OneWayProtocol X Y Z M₁)
    (e : M₁ ≃ M₂) (x : X) (y : Y) : (OneWayProtocol.equivMsg π e).run x y = π.run x y := by
  simp [OneWayProtocol.run_eq]

/-- A transported deterministic one-way protocol computes a function `f` iff the original
protocol computes `f`. -/
@[grind =] lemma OneWayProtocol.computes_equivMsg_iff {π : OneWayProtocol X Y Z M₁}
    {e : M₁ ≃ M₂} {f : X × Y → Z} :
    (OneWayProtocol.equivMsg π e).Computes f ↔ π.Computes f := by
  simp [OneWayProtocol.computes_iff]

/-- Transport a randomized one-way protocol across an equivalence `e : M₁ ≃ M₂` of message
spaces while preserving shared randomness `R`. -/
@[expose] def RandOneWayProtocol.equivMsg (π : RandOneWayProtocol X Y M₁ Z R) (e : M₁ ≃ M₂) :
    RandOneWayProtocol X Y M₂ Z R where
  alice r x := e (π.alice r x)
  bob r m y := π.bob r (e.symm m) y

/-- Definitional equality unfolding `RandOneWayProtocol.equivMsg`. -/
lemma RandOneWayProtocol.equivMsg_def (π : RandOneWayProtocol X Y M₁ Z R) (e : M₁ ≃ M₂) :
    RandOneWayProtocol.equivMsg π e =
      ⟨fun r x ↦ e (π.alice r x), fun r m y ↦ π.bob r (e.symm m) y⟩ := by rfl

/-- Alice's map in `RandOneWayProtocol.equivMsg`. -/
@[simp, grind =] lemma RandOneWayProtocol.equivMsg_alice (π : RandOneWayProtocol X Y M₁ Z R)
    (e : M₁ ≃ M₂) (r : R) (x : X) :
    (RandOneWayProtocol.equivMsg π e).alice r x = e (π.alice r x) := by rfl

/-- Bob's map in `RandOneWayProtocol.equivMsg`. -/
@[simp, grind =] lemma RandOneWayProtocol.equivMsg_bob (π : RandOneWayProtocol X Y M₁ Z R)
    (e : M₁ ≃ M₂) (r : R) (m : M₂) (y : Y) :
    (RandOneWayProtocol.equivMsg π e).bob r m y = π.bob r (e.symm m) y := by rfl

/-- Transporting a randomized one-way protocol along a message equivalence preserves outputs on
every randomness outcome and input pair. -/
@[grind =] lemma RandOneWayProtocol.equivMsg_run (π : RandOneWayProtocol X Y M₁ Z R)
    (e : M₁ ≃ M₂) (r : R) (x : X) (y : Y) :
    (RandOneWayProtocol.equivMsg π e).run r x y = π.run r x y := by
  simp [RandOneWayProtocol.run_apply]

/-- Fix Alice's random coins `r_A : R_A` in a randomized one-way protocol over product randomness
`R_A × R_B`, yielding a protocol over Bob's remaining randomness `R_B`. -/
@[expose] def RandOneWayProtocol.fixAliceRand (π : RandOneWayProtocol X Y M Z (R_A × R_B))
    (r_A : R_A) : RandOneWayProtocol X Y M Z R_B where
  alice r_B x := π.alice (r_A, r_B) x
  bob r_B m y := π.bob (r_A, r_B) m y

/-- Definitional equality unfolding `RandOneWayProtocol.fixAliceRand`. -/
lemma RandOneWayProtocol.fixAliceRand_def (π : RandOneWayProtocol X Y M Z (R_A × R_B))
    (r_A : R_A) :
    RandOneWayProtocol.fixAliceRand π r_A =
      ⟨fun r_B x ↦ π.alice (r_A, r_B) x, fun r_B m y ↦ π.bob (r_A, r_B) m y⟩ := by rfl

/-- Alice's map in `RandOneWayProtocol.fixAliceRand`. -/
@[simp, grind =] lemma RandOneWayProtocol.fixAliceRand_alice
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (r_A : R_A) (r_B : R_B) (x : X) :
    (RandOneWayProtocol.fixAliceRand π r_A).alice r_B x = π.alice (r_A, r_B) x := by rfl

/-- Bob's map in `RandOneWayProtocol.fixAliceRand`. -/
@[simp, grind =] lemma RandOneWayProtocol.fixAliceRand_bob
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (r_A : R_A) (r_B : R_B) (m : M) (y : Y) :
    (RandOneWayProtocol.fixAliceRand π r_A).bob r_B m y = π.bob (r_A, r_B) m y := by rfl

/-- Running `π.fixAliceRand r_A` on Bob's coins `r_B` reproduces `π.run (r_A, r_B)`. -/
@[grind =] lemma RandOneWayProtocol.fixAliceRand_run
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (r_A : R_A) (r_B : R_B) (x : X) (y : Y) :
    (RandOneWayProtocol.fixAliceRand π r_A).run r_B x y = π.run (r_A, r_B) x y := by
  simp [RandOneWayProtocol.run_apply]

/-- Fubini decomposition of `uniformPayoff` over product randomness `R_A × R_B` into an outer
average over Alice's coins `r_A` and an inner payoff of `RandOneWayProtocol.fixAliceRand π r_A`. -/
theorem RandOneWayProtocol.uniformPayoff_eq_uniformExpect_fixAliceRand
    [Fintype R_A] [Fintype R_B] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (payoff : X → Y → Z → ℝ) :
    π.uniformPayoff payoff =
      uniformExpect (fun r_A : R_A ↦
        (RandOneWayProtocol.fixAliceRand π r_A).uniformPayoff payoff) := by
  rw [RandOneWayProtocol.uniformPayoff_def]
  have heq :
      uniformExpect (fun p : (R_A × R_B) × X × Y ↦ payoff p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) =
        uniformExpect (fun q : R_A × (R_B × X × Y) ↦
          payoff q.2.2.1 q.2.2.2
            ((RandOneWayProtocol.fixAliceRand π q.1).run q.2.1 q.2.2.1 q.2.2.2)) :=
    uniformExpect_equiv (Equiv.prodAssoc R_A R_B (X × Y)) _ _
      (fun ⟨⟨_, _⟩, _, _⟩ ↦ by simp)
  rw [heq, uniformExpect_prod]
  simp_rw [RandOneWayProtocol.uniformPayoff_def]

/-- **Alice Coin-Fixing (Upper Expectation)**: for any randomized one-way protocol over
`R_A × R_B` with `R_A` nonempty, there exists `r_A : R_A` such that
`RandOneWayProtocol.fixAliceRand π r_A` achieves at least the uniform payoff of `π`. -/
theorem RandOneWayProtocol.exists_deterministic_alice_ge_uniformExpect
    [Fintype R_A] [Nonempty R_A] [Fintype R_B] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (payoff : X → Y → Z → ℝ) :
    ∃ r_A : R_A,
      π.uniformPayoff payoff ≤ (RandOneWayProtocol.fixAliceRand π r_A).uniformPayoff payoff := by
  rw [RandOneWayProtocol.uniformPayoff_eq_uniformExpect_fixAliceRand π payoff]
  exact exists_ge_uniformExpect
    (fun r_A : R_A ↦ (RandOneWayProtocol.fixAliceRand π r_A).uniformPayoff payoff)

/-- **Alice Coin-Fixing (Lower Expectation)**: for any randomized one-way protocol over
`R_A × R_B` with `R_A` nonempty, there exists `r_A : R_A` such that
`RandOneWayProtocol.fixAliceRand π r_A` achieves at most the uniform payoff of `π`. -/
theorem RandOneWayProtocol.exists_deterministic_alice_le_uniformExpect
    [Fintype R_A] [Nonempty R_A] [Fintype R_B] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (payoff : X → Y → Z → ℝ) :
    ∃ r_A : R_A,
      (RandOneWayProtocol.fixAliceRand π r_A).uniformPayoff payoff ≤ π.uniformPayoff payoff := by
  rw [RandOneWayProtocol.uniformPayoff_eq_uniformExpect_fixAliceRand π payoff]
  exact exists_le_uniformExpect
    (fun r_A : R_A ↦ (RandOneWayProtocol.fixAliceRand π r_A).uniformPayoff payoff)

/-- **Alice Coin-Fixing (Upper Probability)**: for any randomized one-way protocol over
`R_A × R_B` with `R_A` nonempty and any decidable event `G`, there exists `r_A : R_A` such that
`RandOneWayProtocol.fixAliceRand π r_A` achieves at least the uniform success probability of `π`. -/
theorem RandOneWayProtocol.exists_deterministic_alice_ge_uniformProb
    [Fintype R_A] [Nonempty R_A] [Fintype R_B] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (G : X → Y → Z → Prop)
    [∀ x y z, Decidable (G x y z)] :
    ∃ r_A : R_A,
      uniformProb (fun p : (R_A × R_B) × X × Y ↦ G p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) ≤
        uniformProb (fun q : R_B × X × Y ↦
          G q.2.1 q.2.2 ((RandOneWayProtocol.fixAliceRand π r_A).run q.1 q.2.1 q.2.2)) := by
  obtain ⟨r_A, hr⟩ := RandOneWayProtocol.exists_deterministic_alice_ge_uniformExpect π
    (fun x y z ↦ if G x y z then (1 : ℝ) else 0)
  rw [RandOneWayProtocol.uniformPayoff_def, RandOneWayProtocol.uniformPayoff_def] at hr
  refine ⟨r_A, ?_⟩
  rw [uniformProb_eq_uniformExpect_indicator, uniformProb_eq_uniformExpect_indicator]
  exact hr

/-- **Alice Coin-Fixing (Lower Probability)**: for any randomized one-way protocol over
`R_A × R_B` with `R_A` nonempty and any decidable event `G`, there exists `r_A : R_A` such that
`RandOneWayProtocol.fixAliceRand π r_A` achieves at most the uniform success probability of `π`. -/
theorem RandOneWayProtocol.exists_deterministic_alice_le_uniformProb
    [Fintype R_A] [Nonempty R_A] [Fintype R_B] [Fintype X] [Fintype Y]
    (π : RandOneWayProtocol X Y M Z (R_A × R_B)) (G : X → Y → Z → Prop)
    [∀ x y z, Decidable (G x y z)] :
    ∃ r_A : R_A,
      uniformProb (fun q : R_B × X × Y ↦
          G q.2.1 q.2.2 ((RandOneWayProtocol.fixAliceRand π r_A).run q.1 q.2.1 q.2.2)) ≤
        uniformProb (fun p : (R_A × R_B) × X × Y ↦ G p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) := by
  obtain ⟨r_A, hr⟩ := RandOneWayProtocol.exists_deterministic_alice_le_uniformExpect π
    (fun x y z ↦ if G x y z then (1 : ℝ) else 0)
  rw [RandOneWayProtocol.uniformPayoff_def, RandOneWayProtocol.uniformPayoff_def] at hr
  refine ⟨r_A, ?_⟩
  rw [uniformProb_eq_uniformExpect_indicator, uniformProb_eq_uniformExpect_indicator]
  exact hr

end ProtocolTransport

/-! ### Average-Case Success Probabilities and Expected Reconstruction Scores -/

section IndexAndReconstruct

variable {n v : ℕ} {Alph M M₁ M₂ R : Type*}

/-- Uniform success probability of a randomized one-way protocol solving `SEARCH-INDEX` over
`(Fin n → Alph) × Fin n` with shared randomness `R`. -/
noncomputable def searchIndexSuccessProb [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Alph R) : ℝ :=
  uniformProb (fun p : R × (Fin n → Alph) × Fin n ↦
    searchIndexSuccess p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2))

/-- Definitional equality unfolding `searchIndexSuccessProb`. -/
lemma searchIndexSuccessProb_def [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Alph R) :
    searchIndexSuccessProb π =
      uniformProb (fun p : R × (Fin n → Alph) × Fin n ↦
        searchIndexSuccess p.2.1 p.2.2 (π.run p.1 p.2.1 p.2.2)) := by rfl

/-- `searchIndexSuccessProb` is nonnegative. -/
lemma searchIndexSuccessProb_nonneg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Alph R) :
    0 ≤ searchIndexSuccessProb π :=
  uniformProb_nonneg _

/-- `searchIndexSuccessProb` is at most $1$. -/
lemma searchIndexSuccessProb_le_one [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Alph R) :
    searchIndexSuccessProb π ≤ 1 :=
  uniformProb_le_one _

/-- Message-space equivalence preserves `searchIndexSuccessProb`. -/
@[simp] lemma searchIndexSuccessProb_equivMsg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M₁ Alph R) (e : M₁ ≃ M₂) :
    searchIndexSuccessProb (RandOneWayProtocol.equivMsg π e) = searchIndexSuccessProb π := by
  simp [searchIndexSuccessProb_def]

/-- Lifting a deterministic protocol over a nonempty randomness space preserves its
`SEARCH-INDEX` success probability. -/
@[simp] lemma searchIndexSuccessProb_toRand [Fintype Alph] [Fintype R] [Nonempty R]
    [DecidableEq Alph] (P : OneWayProtocol (Fin n → Alph) (Fin n) Alph M) :
    searchIndexSuccessProb (P.toRand R) =
      uniformProb (fun p : (Fin n → Alph) × Fin n ↦
        searchIndexSuccess p.1 p.2 (P.run p.1 p.2)) := by
  rw [searchIndexSuccessProb_def]
  simp_rw [OneWayProtocol.toRand_run]
  exact uniformProb_prod_snd
    (fun p : (Fin n → Alph) × Fin n ↦ searchIndexSuccess p.1 p.2 (P.run p.1 p.2))

/-- **Yao Coin-Fixing for `SEARCH-INDEX`**: for any randomized one-way protocol over nonempty
finite randomness `R`, some fixed coin outcome `r : R` achieves deterministic success probability
at least `searchIndexSuccessProb π`. -/
theorem exists_deterministic_ge_searchIndexSuccessProb
    [Fintype Alph] [Fintype R] [Nonempty R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Alph R) :
    ∃ r : R, searchIndexSuccessProb π ≤
      uniformProb (fun p : (Fin n → Alph) × Fin n ↦
        searchIndexSuccess p.1 p.2 ((π.fixRand r).run p.1 p.2)) := by
  rw [searchIndexSuccessProb_def]
  exact π.exists_deterministic_ge_uniformProb searchIndexSuccess

/-- Uniform success probability of a randomized one-way protocol solving `DECISION-INDEX` for
symbol `a : Alph` over `(Fin n → Alph) × Fin n`. -/
noncomputable def decisionIndexSuccessProb [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (a : Alph) (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Bool R) : ℝ :=
  uniformProb (fun p : R × (Fin n → Alph) × Fin n ↦
    π.run p.1 p.2.1 p.2.2 = decisionIndexTarget a p.2.1 p.2.2)

/-- Definitional equality unfolding `decisionIndexSuccessProb`. -/
lemma decisionIndexSuccessProb_def [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (a : Alph) (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Bool R) :
    decisionIndexSuccessProb a π =
      uniformProb (fun p : R × (Fin n → Alph) × Fin n ↦
        π.run p.1 p.2.1 p.2.2 = decisionIndexTarget a p.2.1 p.2.2) := by rfl

/-- `decisionIndexSuccessProb` is nonnegative. -/
lemma decisionIndexSuccessProb_nonneg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (a : Alph) (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Bool R) :
    0 ≤ decisionIndexSuccessProb a π :=
  uniformProb_nonneg _

/-- `decisionIndexSuccessProb` is at most $1$. -/
lemma decisionIndexSuccessProb_le_one [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (a : Alph) (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Bool R) :
    decisionIndexSuccessProb a π ≤ 1 :=
  uniformProb_le_one _

/-- Message-space equivalence preserves `decisionIndexSuccessProb`. -/
@[simp] lemma decisionIndexSuccessProb_equivMsg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (a : Alph) (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M₁ Bool R) (e : M₁ ≃ M₂) :
    decisionIndexSuccessProb a (RandOneWayProtocol.equivMsg π e) =
      decisionIndexSuccessProb a π := by
  simp [decisionIndexSuccessProb_def]

/-- Lifting a deterministic protocol over a nonempty randomness space preserves its
`DECISION-INDEX` success probability. -/
@[simp] lemma decisionIndexSuccessProb_toRand [Fintype Alph] [Fintype R] [Nonempty R]
    [DecidableEq Alph] (a : Alph) (P : OneWayProtocol (Fin n → Alph) (Fin n) Bool M) :
    decisionIndexSuccessProb a (P.toRand R) =
      uniformProb (fun p : (Fin n → Alph) × Fin n ↦
        P.run p.1 p.2 = decisionIndexTarget a p.1 p.2) := by
  rw [decisionIndexSuccessProb_def]
  simp_rw [OneWayProtocol.toRand_run]
  exact uniformProb_prod_snd
    (fun p : (Fin n → Alph) × Fin n ↦ P.run p.1 p.2 = decisionIndexTarget a p.1 p.2)

/-- **Yao Coin-Fixing for `DECISION-INDEX`**: for any randomized one-way protocol over nonempty
finite randomness `R`, some fixed coin outcome `r : R` achieves deterministic success probability
at least `decisionIndexSuccessProb a π`. -/
theorem exists_deterministic_ge_decisionIndexSuccessProb
    [Fintype Alph] [Fintype R] [Nonempty R] [DecidableEq Alph]
    (a : Alph) (π : RandOneWayProtocol (Fin n → Alph) (Fin n) M Bool R) :
    ∃ r : R, decisionIndexSuccessProb a π ≤
      uniformProb (fun p : (Fin n → Alph) × Fin n ↦
        (π.fixRand r).run p.1 p.2 = decisionIndexTarget a p.1 p.2) := by
  rw [decisionIndexSuccessProb_def]
  exact π.exists_deterministic_ge_uniformProb (fun x j out ↦ out = decisionIndexTarget a x j)

/-- Expected reconstruction score of a randomized one-way protocol solving `RECONSTRUCT` on
`Fin v → Alph`. -/
noncomputable def reconstructExpectedScore [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Fin v → Alph) R) : ℝ :=
  uniformExpect (fun p : R × (Fin v → Alph) ↦
    (reconstructScore p.2 (π.run p.1 p.2 ()) : ℝ))

/-- Definitional equality unfolding `reconstructExpectedScore`. -/
lemma reconstructExpectedScore_def [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Fin v → Alph) R) :
    reconstructExpectedScore π =
      uniformExpect (fun p : R × (Fin v → Alph) ↦
        (reconstructScore p.2 (π.run p.1 p.2 ()) : ℝ)) := by rfl

/-- `reconstructExpectedScore` is nonnegative. -/
lemma reconstructExpectedScore_nonneg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Fin v → Alph) R) :
    0 ≤ reconstructExpectedScore π := by
  rw [reconstructExpectedScore_def]
  exact uniformExpect_nonneg fun _ ↦ Nat.cast_nonneg _

/-- `reconstructExpectedScore` is at most the vector length `v`. -/
lemma reconstructExpectedScore_le [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Fin v → Alph) R) :
    reconstructExpectedScore π ≤ v := by
  by_cases hne : Nonempty (R × (Fin v → Alph))
  · rw [reconstructExpectedScore_def]
    exact (uniformExpect_mono fun p ↦ Nat.cast_le.mpr (reconstructScore_le _ _)).trans_eq
      (uniformExpect_const (v : ℝ))
  · have h0 : Fintype.card (R × (Fin v → Alph)) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun p ↦ hne ⟨p⟩⟩
    rw [reconstructExpectedScore_def, uniformExpect_def, h0, Nat.cast_zero, div_zero]
    exact Nat.cast_nonneg v

/-- Message-space equivalence preserves `reconstructExpectedScore`. -/
@[simp] lemma reconstructExpectedScore_equivMsg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M₁ (Fin v → Alph) R) (e : M₁ ≃ M₂) :
    reconstructExpectedScore (RandOneWayProtocol.equivMsg π e) = reconstructExpectedScore π := by
  simp [reconstructExpectedScore_def]

/-- Lifting a deterministic protocol over a nonempty randomness space preserves its expected
`RECONSTRUCT` score. -/
@[simp] lemma reconstructExpectedScore_toRand [Fintype Alph] [Fintype R] [Nonempty R]
    [DecidableEq Alph] (P : OneWayProtocol (Fin v → Alph) Unit (Fin v → Alph) M) :
    reconstructExpectedScore (P.toRand R) =
      uniformExpect (fun z : Fin v → Alph ↦ (reconstructScore z (P.run z ()) : ℝ)) := by
  rw [reconstructExpectedScore_def]
  simp_rw [OneWayProtocol.toRand_run]
  rw [uniformExpect_def, uniformExpect_def, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ hR]

/-- **Yao Coin-Fixing for `RECONSTRUCT`**: for any randomized one-way protocol over nonempty
finite randomness `R`, some fixed coin outcome `r : R` achieves deterministic expected
reconstruction score at least `reconstructExpectedScore π`. -/
theorem exists_deterministic_ge_reconstructExpectedScore
    [Fintype Alph] [Fintype R] [Nonempty R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Fin v → Alph) R) :
    ∃ r : R, reconstructExpectedScore π ≤
      uniformExpect (fun z : Fin v → Alph ↦
        (reconstructScore z ((π.fixRand r).run z ()) : ℝ)) := by
  let payoff : (Fin v → Alph) → Unit → (Fin v → Alph) → ℝ :=
    fun z _ b ↦ (reconstructScore z b : ℝ)
  have hpay : reconstructExpectedScore π = π.uniformPayoff payoff := by
    rw [reconstructExpectedScore_def, RandOneWayProtocol.uniformPayoff_def]
    refine uniformExpect_equiv
      ⟨fun p ↦ (p.1, p.2, ()), fun q ↦ (q.1, q.2.1), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, ()⟩ ↦ rfl⟩
      _ _ (fun ⟨_, _⟩ ↦ rfl)
  obtain ⟨r, hr⟩ := π.exists_deterministic_ge_uniformPayoff payoff
  refine ⟨r, hpay.trans_le (hr.trans_eq ?_)⟩
  refine uniformExpect_equiv
    ⟨fun p ↦ p.1, fun z ↦ (z, ()), fun ⟨_, ()⟩ ↦ rfl, fun _ ↦ rfl⟩
    _ _ (fun ⟨_, ()⟩ ↦ rfl)

end IndexAndReconstruct

/-! ### Out-of-Set Recovery Probabilities for `PAIR` and `PAIR(x)` -/

section PairOutOfSet

variable {v : ℕ} {Alph X M M₁ M₂ R : Type*}

/-- Uniform probability that a randomized one-way protocol for `PAIR` succeeds on an input
`z : Fin v → Alph` satisfying event `E z` while outputting a coordinate outside
`C (π.alice r z)`. -/
noncomputable def pairOutOfSetProb [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) : ℝ :=
  uniformProb (fun p : R × (Fin v → Alph) ↦
    E p.2 ∧ pairSuccess p.2 (π.run p.1 p.2 ()) ∧ (π.run p.1 p.2 ()).2 ∉ C (π.alice p.1 p.2))

/-- Definitional equality unfolding `pairOutOfSetProb`. -/
lemma pairOutOfSetProb_def [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairOutOfSetProb π E C =
      uniformProb (fun p : R × (Fin v → Alph) ↦
        E p.2 ∧ pairSuccess p.2 (π.run p.1 p.2 ()) ∧
          (π.run p.1 p.2 ()).2 ∉ C (π.alice p.1 p.2)) := by rfl

/-- `pairOutOfSetProb` is nonnegative. -/
lemma pairOutOfSetProb_nonneg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    0 ≤ pairOutOfSetProb π E C :=
  uniformProb_nonneg _

/-- `pairOutOfSetProb` is at most $1$. -/
lemma pairOutOfSetProb_le_one [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairOutOfSetProb π E C ≤ 1 :=
  uniformProb_le_one _

/-- Monotonicity of `pairOutOfSetProb` under weakening the conditioning event `E` and shrinking
the excluded coordinate sets `C`. -/
lemma pairOutOfSetProb_mono [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    {E₁ E₂ : (Fin v → Alph) → Prop} [DecidablePred E₁] [DecidablePred E₂]
    {C₁ C₂ : M → Finset (Fin v)} (hE : ∀ z, E₁ z → E₂ z) (hC : ∀ m, C₂ m ⊆ C₁ m) :
    pairOutOfSetProb π E₁ C₁ ≤ pairOutOfSetProb π E₂ C₂ := by
  rw [pairOutOfSetProb_def, pairOutOfSetProb_def]
  exact uniformProb_mono fun p ⟨h1, h2, h3⟩ ↦ ⟨hE p.2 h1, h2, fun hmem ↦ h3 (hC _ hmem)⟩

/-- Message-space equivalence preserves `pairOutOfSetProb` when transporting `C` along `e.symm`. -/
@[simp] lemma pairOutOfSetProb_equivMsg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M₁ (Alph × Fin v) R) (e : M₁ ≃ M₂)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M₁ → Finset (Fin v)) :
    pairOutOfSetProb (RandOneWayProtocol.equivMsg π e) E (fun m' ↦ C (e.symm m')) =
      pairOutOfSetProb π E C := by
  simp [pairOutOfSetProb_def]

/-- Uniform probability that a randomized one-way protocol for `PAIR(x)` with Bob auxiliary
input `x : X` succeeds on an input `z : Fin v → Alph` satisfying `E z` while outputting a
coordinate outside `C (π.alice r z)`. -/
noncomputable def pairWithAuxOutOfSetProb [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) : ℝ :=
  uniformProb (fun p : R × (Fin v → Alph) ↦
    E p.2 ∧ pairSuccess p.2 (π.run p.1 p.2 x) ∧ (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2))

/-- Definitional equality unfolding `pairWithAuxOutOfSetProb`. -/
lemma pairWithAuxOutOfSetProb_def [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairWithAuxOutOfSetProb π x E C =
      uniformProb (fun p : R × (Fin v → Alph) ↦
        E p.2 ∧ pairSuccess p.2 (π.run p.1 p.2 x) ∧
          (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2)) := by rfl

/-- `pairWithAuxOutOfSetProb` is nonnegative. -/
lemma pairWithAuxOutOfSetProb_nonneg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    0 ≤ pairWithAuxOutOfSetProb π x E C :=
  uniformProb_nonneg _

/-- `pairWithAuxOutOfSetProb` is at most $1$. -/
lemma pairWithAuxOutOfSetProb_le_one [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairWithAuxOutOfSetProb π x E C ≤ 1 :=
  uniformProb_le_one _

/-- Monotonicity of `pairWithAuxOutOfSetProb` under weakening `E` and shrinking `C`. -/
lemma pairWithAuxOutOfSetProb_mono [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R) (x : X)
    {E₁ E₂ : (Fin v → Alph) → Prop} [DecidablePred E₁] [DecidablePred E₂]
    {C₁ C₂ : M → Finset (Fin v)} (hE : ∀ z, E₁ z → E₂ z) (hC : ∀ m, C₂ m ⊆ C₁ m) :
    pairWithAuxOutOfSetProb π x E₁ C₁ ≤ pairWithAuxOutOfSetProb π x E₂ C₂ := by
  rw [pairWithAuxOutOfSetProb_def, pairWithAuxOutOfSetProb_def]
  exact uniformProb_mono fun p ⟨h1, h2, h3⟩ ↦ ⟨hE p.2 h1, h2, fun hmem ↦ h3 (hC _ hmem)⟩

/-- Message-space equivalence preserves `pairWithAuxOutOfSetProb` when transporting `C` along
`e.symm`. -/
@[simp] lemma pairWithAuxOutOfSetProb_equivMsg [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M₁ (Alph × Fin v) R) (e : M₁ ≃ M₂)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M₁ → Finset (Fin v)) :
    pairWithAuxOutOfSetProb (RandOneWayProtocol.equivMsg π e) x E (fun m' ↦ C (e.symm m')) =
      pairWithAuxOutOfSetProb π x E C := by
  simp [pairWithAuxOutOfSetProb_def]

/-- `pairOutOfSetProb` coincides definitionally with `pairWithAuxOutOfSetProb` at auxiliary input
`()`. -/
lemma pairOutOfSetProb_eq_pairWithAuxOutOfSetProb [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairOutOfSetProb π E C = pairWithAuxOutOfSetProb π () E C := by rfl

private lemma uniformProb_not_snd_le_compl {v : ℕ} {Alph R : Type*}
    [Fintype Alph] [Fintype R] (E : (Fin v → Alph) → Prop) [DecidablePred E] :
    uniformProb (fun p : R × (Fin v → Alph) ↦ ¬ E p.2) ≤
      uniformProb (fun z : Fin v → Alph ↦ ¬ E z) := by
  by_cases hR : Nonempty R
  · exact le_of_eq (uniformProb_prod_snd (fun z : Fin v → Alph ↦ ¬ E z))
  · have h0 : Fintype.card (R × (Fin v → Alph)) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨r, _⟩ ↦ hR ⟨r⟩⟩
    rw [uniformProb_def (fun p : R × (Fin v → Alph) ↦ ¬ E p.2), h0, Nat.cast_zero, div_zero]
    exact uniformProb_nonneg _

/-- **Complement Conditioning Bound for `PAIR(x)`**: the unconditional out-of-set recovery
probability of a `PAIR(x)` protocol is at most $\Pr_z[\neg E(z)] +
  \mathrm{pairWithAuxOutOfSetProb}(\pi, x, E, C)$. -/
theorem pairWithAuxSuccess_notMem_le_compl_add_pairWithAuxOutOfSetProb
    [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    uniformProb (fun p : R × (Fin v → Alph) ↦
      pairSuccess p.2 (π.run p.1 p.2 x) ∧ (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2)) ≤
      uniformProb (fun z : Fin v → Alph ↦ ¬ E z) + pairWithAuxOutOfSetProb π x E C := by
  have hmono :
      uniformProb (fun p : R × (Fin v → Alph) ↦
        pairSuccess p.2 (π.run p.1 p.2 x) ∧ (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2)) ≤
        uniformProb (fun p : R × (Fin v → Alph) ↦
          (¬ E p.2) ∨ (E p.2 ∧ pairSuccess p.2 (π.run p.1 p.2 x) ∧
            (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2))) := by
    refine uniformProb_mono fun p hp ↦ ?_
    by_cases hE : E p.2
    · exact Or.inr ⟨hE, hp⟩
    · exact Or.inl hE
  refine hmono.trans ((uniformProb_union_le _ _).trans ?_)
  rw [← pairWithAuxOutOfSetProb_def π x E C]
  gcongr
  exact uniformProb_not_snd_le_compl E

/-- **`1 - Pr[E]` Conditioning Bound for `PAIR(x)`**: when $\Pr_z[E(z)] \ge 1 - \delta$ and
`pairWithAuxOutOfSetProb π x E C ≤ ε`, unconditional out-of-set recovery probability is at most
`(1 - uniformProb E) + pairWithAuxOutOfSetProb π x E C`. -/
theorem pairWithAuxSuccess_notMem_le_one_sub_add_pairWithAuxOutOfSetProb
    [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    uniformProb (fun p : R × (Fin v → Alph) ↦
      pairSuccess p.2 (π.run p.1 p.2 x) ∧ (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2)) ≤
      (1 - uniformProb E) + pairWithAuxOutOfSetProb π x E C := by
  refine (pairWithAuxSuccess_notMem_le_compl_add_pairWithAuxOutOfSetProb π x E C).trans ?_
  gcongr
  by_cases hne : Nonempty (Fin v → Alph)
  · exact (uniformProb_compl (Ω := Fin v → Alph) E).le
  · have h0 : Fintype.card (Fin v → Alph) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun z ↦ hne ⟨z⟩⟩
    rw [uniformProb_def, uniformProb_def, h0]
    norm_num

/-- **Complement Conditioning Bound for `PAIR`**: the unconditional out-of-set recovery
probability of a `PAIR` protocol is at most $\Pr_z[\neg E(z)] +
  \mathrm{pairOutOfSetProb}(\pi, E, C)$. -/
theorem pairSuccess_notMem_le_compl_add_pairOutOfSetProb
    [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    uniformProb (fun p : R × (Fin v → Alph) ↦
      pairSuccess p.2 (π.run p.1 p.2 ()) ∧ (π.run p.1 p.2 ()).2 ∉ C (π.alice p.1 p.2)) ≤
      uniformProb (fun z : Fin v → Alph ↦ ¬ E z) + pairOutOfSetProb π E C :=
  pairWithAuxSuccess_notMem_le_compl_add_pairWithAuxOutOfSetProb π () E C

/-- **`1 - Pr[E]` Conditioning Bound for `PAIR`**: unconditional out-of-set recovery probability
of a `PAIR` protocol is at most `(1 - uniformProb E) + pairOutOfSetProb π E C`. -/
theorem pairSuccess_notMem_le_one_sub_add_pairOutOfSetProb
    [Fintype Alph] [Fintype R] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    uniformProb (fun p : R × (Fin v → Alph) ↦
      pairSuccess p.2 (π.run p.1 p.2 ()) ∧ (π.run p.1 p.2 ()).2 ∉ C (π.alice p.1 p.2)) ≤
      (1 - uniformProb E) + pairOutOfSetProb π E C :=
  pairWithAuxSuccess_notMem_le_one_sub_add_pairWithAuxOutOfSetProb π () E C

end PairOutOfSet

/-! ### Deterministic-Alice Message-Fiber Decomposition and Most-Frequent Symbol Bounds -/

section MessageFiberDecomposition

variable {v : ℕ} {X Alph M R_A R_B : Type*}

/-- Message fiber `{z | enc z = a}` of an encoding function `enc : X → M` over a finite domain. -/
def msgFiber [Fintype X] [DecidableEq M] (enc : X → M) (a : M) : Finset X :=
  Finset.univ.filter (fun z ↦ enc z = a)

/-- Definitional equality unfolding `msgFiber`. -/
lemma msgFiber_def [Fintype X] [DecidableEq M] (enc : X → M) (a : M) :
    msgFiber enc a = Finset.univ.filter (fun z ↦ enc z = a) := by rfl

/-- Membership characterization for `msgFiber`. -/
@[simp, grind =] lemma mem_msgFiber [Fintype X] [DecidableEq M]
    {enc : X → M} {a : M} {z : X} : z ∈ msgFiber enc a ↔ enc z = a := by
  simp [msgFiber_def]

/-- Distinct message fibers of `enc : X → M` are pairwise disjoint. -/
lemma pairwiseDisjoint_msgFiber [Fintype X] [DecidableEq M] (enc : X → M) :
    Set.PairwiseDisjoint (Set.univ : Set M) (msgFiber enc) := by
  intro a _ b _ hab
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro z hza hzb
  exact hab ((mem_msgFiber.mp hza).symm.trans (mem_msgFiber.mp hzb))

/-- The message fibers of `enc : X → M` partition `Finset.univ` over a finite message space. -/
@[simp] lemma biUnion_msgFiber [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]
    (enc : X → M) : (Finset.univ : Finset M).biUnion (msgFiber enc) = Finset.univ := by
  ext z
  simp

/-- Cardinality partition identity: $|X| = \sum_{a \in M} |\mathrm{msgFiber}(\mathrm{enc}, a)|$. -/
theorem card_univ_eq_sum_card_msgFiber [Fintype X] [Fintype M] [DecidableEq M]
    (enc : X → M) : Fintype.card X = ∑ a : M, (msgFiber enc a).card := by
  classical
  rw [← Finset.card_univ, ← biUnion_msgFiber enc, Finset.card_biUnion]
  intro a _ b _ hab
  exact pairwiseDisjoint_msgFiber enc trivial trivial hab

/-- Sum partition identity over message fibers of `enc : X → M`. -/
theorem sum_eq_sum_msgFiber {R : Type*} [Fintype X] [Fintype M] [DecidableEq M]
    [AddCommMonoid R] (enc : X → M) (f : X → R) :
    ∑ z : X, f z = ∑ a : M, ∑ z ∈ msgFiber enc a, f z := by
  classical
  conv_lhs => rw [← biUnion_msgFiber enc]
  rw [Finset.sum_biUnion]
  intro a _ b _ hab
  exact pairwiseDisjoint_msgFiber enc trivial trivial hab

/-- Uniform expectation decomposed as a sum over message fibers of `enc : X → M`. -/
theorem uniformExpect_eq_sum_msgFiber [Fintype X] [Fintype M] [DecidableEq M]
    (enc : X → M) (f : X → ℝ) :
    uniformExpect f = (∑ a : M, ∑ z ∈ msgFiber enc a, f z) / (Fintype.card X : ℝ) := by
  rw [uniformExpect_def, sum_eq_sum_msgFiber enc f]

/-- Law of total expectation over message fibers weighted by fiber cardinalities. -/
theorem uniformExpect_eq_sum_card_msgFiber_mul [Fintype X] [Fintype M] [DecidableEq M]
    (enc : X → M) (f : X → ℝ) :
    uniformExpect f =
      (∑ a : M, ((msgFiber enc a).card : ℝ) *
        ((∑ z ∈ msgFiber enc a, f z) / ((msgFiber enc a).card : ℝ))) /
        (Fintype.card X : ℝ) := by
  rw [uniformExpect_eq_sum_msgFiber enc f]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : (msgFiber enc a).card = 0
  · have hemp : msgFiber enc a = ∅ := Finset.card_eq_zero.mp ha
    rw [hemp]
    simp
  · have hne : ((msgFiber enc a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    exact (mul_div_cancel₀ _ hne).symm

/-- Uniform probability decomposed by filtering each message fiber of `enc : X → M`. -/
theorem uniformProb_eq_sum_msgFiber [Fintype X] [Fintype M] [DecidableEq M]
    (enc : X → M) (P : X → Prop) [DecidablePred P] :
    uniformProb P =
      (∑ a : M, (((msgFiber enc a).filter P).card : ℝ)) / (Fintype.card X : ℝ) := by
  rw [uniformProb_eq_uniformExpect_indicator, uniformExpect_eq_sum_msgFiber enc]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finset.sum_boole]

/-- For a subset `P : Finset (Fin v → Alph)` and coordinate `i : Fin v`, a symbol in `Alph`
maximizing the number of vectors `z ∈ P` with `z i = α`. -/
noncomputable def mostFrequentSymbol [Fintype Alph] [Nonempty Alph] [DecidableEq Alph]
    (P : Finset (Fin v → Alph)) (i : Fin v) : Alph :=
  (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Alph))
    (fun α ↦ (P.filter (fun z ↦ z i = α)).card)).choose

/-- Definitional equality unfolding `mostFrequentSymbol`. -/
lemma mostFrequentSymbol_def [Fintype Alph] [Nonempty Alph] [DecidableEq Alph]
    (P : Finset (Fin v → Alph)) (i : Fin v) :
    mostFrequentSymbol P i =
      (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Alph))
        (fun α ↦ (P.filter (fun z ↦ z i = α)).card)).choose := by rfl

/-- The count of elements in `P` with `i`-th coordinate equal to `mostFrequentSymbol P i` attains
the maximum over `Alph`. -/
lemma card_filter_eq_mostFrequentSymbol [Fintype Alph] [Nonempty Alph] [DecidableEq Alph]
    (P : Finset (Fin v → Alph)) (i : Fin v) :
    (P.filter (fun z ↦ z i = mostFrequentSymbol P i)).card =
      (Finset.univ : Finset Alph).sup' Finset.univ_nonempty
        (fun α ↦ (P.filter (fun z ↦ z i = α)).card) :=
  (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Alph))
    (fun α ↦ (P.filter (fun z ↦ z i = α)).card)).choose_spec.2.symm

/-- For every symbol `α : Alph`, the number of vectors in `P` with `z i = α` is at most the count
for `mostFrequentSymbol P i`. -/
theorem card_filter_eq_le_mostFrequentSymbol [Fintype Alph] [Nonempty Alph] [DecidableEq Alph]
    (P : Finset (Fin v → Alph)) (i : Fin v) (α : Alph) :
    (P.filter (fun z ↦ z i = α)).card ≤
      (P.filter (fun z ↦ z i = mostFrequentSymbol P i)).card := by
  rw [card_filter_eq_mostFrequentSymbol]
  exact Finset.le_sup' (fun α ↦ (P.filter (fun z ↦ z i = α)).card) (Finset.mem_univ α)

/-- For any probability mass function `μ : PMF Alph`, the `μ`-weighted average of coordinate-fiber
counts `|{z ∈ P | z i = α}|` is at most `|{z ∈ P | z i = mostFrequentSymbol P i}|`. -/
theorem sum_pmf_mul_card_filter_eq_le_mostFrequentSymbol
    [Fintype Alph] [Nonempty Alph] [DecidableEq Alph]
    (P : Finset (Fin v → Alph)) (i : Fin v) (μ : PMF Alph) :
    ∑ α : Alph, (μ α).toReal * ((P.filter (fun z ↦ z i = α)).card : ℝ) ≤
      ((P.filter (fun z ↦ z i = mostFrequentSymbol P i)).card : ℝ) := by
  have hterm : ∀ α : Alph,
      (μ α).toReal * ((P.filter (fun z ↦ z i = α)).card : ℝ) ≤
        (μ α).toReal * ((P.filter (fun z ↦ z i = mostFrequentSymbol P i)).card : ℝ) :=
    fun α ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_filter_eq_le_mostFrequentSymbol P i α)) ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun α _ ↦ hterm α).trans ?_
  rw [← Finset.sum_mul]
  have hne_top : ∀ α ∈ (Finset.univ : Finset Alph), μ α ≠ ⊤ :=
    fun α _ ↦ μ.apply_ne_top α
  have hsum_top : ∑ α : Alph, μ α = 1 :=
    (tsum_fintype (fun α ↦ μ α)).symm.trans μ.tsum_coe
  have hsum_real : ∑ α : Alph, (μ α).toReal = 1 := by
    rw [← ENNReal.toReal_sum hne_top, hsum_top, ENNReal.toReal_one]
  rw [hsum_real, one_mul]

/-- Fubini identity decomposing `pairWithAuxOutOfSetProb` over product randomness `R_A × R_B`
into an average over Alice's coins `r_A` of
`pairWithAuxOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) x E C`. -/
theorem pairWithAuxOutOfSetProb_eq_uniformExpect_fixAliceRand
    [Fintype Alph] [Fintype R_A] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) (R_A × R_B))
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairWithAuxOutOfSetProb π x E C =
      uniformExpect (fun r_A : R_A ↦
        pairWithAuxOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) x E C) := by
  rw [pairWithAuxOutOfSetProb_def, uniformProb_eq_uniformExpect_indicator]
  have heq :
      uniformExpect (fun p : (R_A × R_B) × (Fin v → Alph) ↦
        if E p.2 ∧ pairSuccess p.2 (π.run p.1 p.2 x) ∧
          (π.run p.1 p.2 x).2 ∉ C (π.alice p.1 p.2) then (1 : ℝ) else 0) =
        uniformExpect (fun q : R_A × (R_B × (Fin v → Alph)) ↦
          if E q.2.2 ∧
              pairSuccess q.2.2 ((RandOneWayProtocol.fixAliceRand π q.1).run q.2.1 q.2.2 x) ∧
              ((RandOneWayProtocol.fixAliceRand π q.1).run q.2.1 q.2.2 x).2 ∉
                C ((RandOneWayProtocol.fixAliceRand π q.1).alice q.2.1 q.2.2) then
            (1 : ℝ)
          else 0) := by
    refine uniformExpect_equiv (Equiv.prodAssoc R_A R_B (Fin v → Alph)) _ _
      (fun ⟨⟨r_A, r_B⟩, z⟩ ↦ ?_)
    split_ifs <;> simp_all
  rw [heq, uniformExpect_prod]
  refine congr_arg uniformExpect (funext fun r_A ↦ ?_)
  rw [pairWithAuxOutOfSetProb_def, uniformProb_eq_uniformExpect_indicator]

/-- **Deterministic-Alice Coin-Fixing for `PAIR(x)` (Upper)**: for any protocol over `R_A × R_B`
with `R_A` nonempty, some fixed `r_A : R_A` gives `pairWithAuxOutOfSetProb` at least that of
`π`. -/
theorem exists_deterministic_alice_ge_pairWithAuxOutOfSetProb
    [Fintype Alph] [Fintype R_A] [Nonempty R_A] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) (R_A × R_B))
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    ∃ r_A : R_A, pairWithAuxOutOfSetProb π x E C ≤
      pairWithAuxOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) x E C := by
  rw [pairWithAuxOutOfSetProb_eq_uniformExpect_fixAliceRand]
  exact exists_ge_uniformExpect
    (fun r_A : R_A ↦ pairWithAuxOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) x E C)

/-- **Deterministic-Alice Coin-Fixing for `PAIR(x)` (Lower)**: for any protocol over `R_A × R_B`
with `R_A` nonempty, some fixed `r_A : R_A` gives `pairWithAuxOutOfSetProb` at most that of
`π`. -/
theorem exists_deterministic_alice_le_pairWithAuxOutOfSetProb
    [Fintype Alph] [Fintype R_A] [Nonempty R_A] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) (R_A × R_B))
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    ∃ r_A : R_A, pairWithAuxOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) x E C ≤
      pairWithAuxOutOfSetProb π x E C := by
  rw [pairWithAuxOutOfSetProb_eq_uniformExpect_fixAliceRand]
  exact exists_le_uniformExpect
    (fun r_A : R_A ↦ pairWithAuxOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) x E C)

/-- Fubini identity decomposing `pairOutOfSetProb` over product randomness `R_A × R_B` into an
average over Alice's coins `r_A` of
`pairOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) E C`. -/
theorem pairOutOfSetProb_eq_uniformExpect_fixAliceRand
    [Fintype Alph] [Fintype R_A] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) (R_A × R_B))
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairOutOfSetProb π E C =
      uniformExpect (fun r_A : R_A ↦
        pairOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) E C) :=
  pairWithAuxOutOfSetProb_eq_uniformExpect_fixAliceRand π () E C

/-- **Deterministic-Alice Coin-Fixing for `PAIR` (Upper)**: for any protocol over `R_A × R_B`
with `R_A` nonempty, some fixed `r_A : R_A` gives `pairOutOfSetProb` at least that of `π`. -/
theorem exists_deterministic_alice_ge_pairOutOfSetProb
    [Fintype Alph] [Fintype R_A] [Nonempty R_A] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) (R_A × R_B))
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    ∃ r_A : R_A,
      pairOutOfSetProb π E C ≤ pairOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) E C :=
  exists_deterministic_alice_ge_pairWithAuxOutOfSetProb π () E C

/-- **Deterministic-Alice Coin-Fixing for `PAIR` (Lower)**: for any protocol over `R_A × R_B`
with `R_A` nonempty, some fixed `r_A : R_A` gives `pairOutOfSetProb` at most that of `π`. -/
theorem exists_deterministic_alice_le_pairOutOfSetProb
    [Fintype Alph] [Fintype R_A] [Nonempty R_A] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) (R_A × R_B))
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    ∃ r_A : R_A,
      pairOutOfSetProb (RandOneWayProtocol.fixAliceRand π r_A) E C ≤ pairOutOfSetProb π E C :=
  exists_deterministic_alice_le_pairWithAuxOutOfSetProb π () E C

/-- Exact message-fiber decomposition of `pairWithAuxOutOfSetProb` when Alice uses a
deterministic encoder `enc : (Fin v → Alph) → M`. -/
theorem pairWithAuxOutOfSetProb_eq_sum_msgFiber
    [Fintype Alph] [Fintype M] [DecidableEq M] [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R_B)
    (enc : (Fin v → Alph) → M) (hAlice : ∀ r_B z, π.alice r_B z = enc z)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairWithAuxOutOfSetProb π x E C =
      uniformExpect (fun r_B : R_B ↦
        (∑ a : M,
          if (π.bob r_B a x).2 ∈ C a then (0 : ℝ)
          else (((msgFiber enc a).filter
            (fun z ↦ E z ∧ z (π.bob r_B a x).2 = (π.bob r_B a x).1)).card : ℝ)) /
          (Fintype.card (Fin v → Alph) : ℝ)) := by
  classical
  rw [pairWithAuxOutOfSetProb_def, uniformProb_eq_uniformExpect_indicator, uniformExpect_prod]
  refine congr_arg uniformExpect (funext fun r_B ↦ ?_)
  rw [uniformExpect_eq_sum_msgFiber enc]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum :
      ∑ z ∈ msgFiber enc a,
        (if E z ∧ pairSuccess z (π.run r_B z x) ∧
          (π.run r_B z x).2 ∉ C (π.alice r_B z) then (1 : ℝ) else 0) =
        ∑ z ∈ msgFiber enc a,
          (if E z ∧ z (π.bob r_B a x).2 = (π.bob r_B a x).1 ∧
            (π.bob r_B a x).2 ∉ C a then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have haz : enc z = a := mem_msgFiber.mp hz
    simp only [RandOneWayProtocol.run_apply, hAlice r_B z, haz, pairSuccess_iff, eq_comm]
  rw [hsum]
  by_cases hmem : (π.bob r_B a x).2 ∈ C a
  · simp [hmem]
  · simp [hmem, Finset.sum_boole]

/-- Upper bound on `pairWithAuxOutOfSetProb` for a deterministic-Alice protocol in terms of the
most frequent coordinate symbols across message fibers. -/
theorem pairWithAuxOutOfSetProb_le_uniformExpect_mostFrequentSymbol
    [Fintype Alph] [Nonempty Alph] [Fintype M] [DecidableEq M]
    [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) X M (Alph × Fin v) R_B)
    (enc : (Fin v → Alph) → M) (hAlice : ∀ r_B z, π.alice r_B z = enc z)
    (x : X) (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairWithAuxOutOfSetProb π x E C ≤
      uniformExpect (fun r_B : R_B ↦
        (∑ a : M,
          if (π.bob r_B a x).2 ∈ C a then (0 : ℝ)
          else (((msgFiber enc a).filter (fun z ↦
            z (π.bob r_B a x).2 =
              mostFrequentSymbol (msgFiber enc a) (π.bob r_B a x).2)).card : ℝ)) /
          (Fintype.card (Fin v → Alph) : ℝ)) := by
  rw [pairWithAuxOutOfSetProb_eq_sum_msgFiber π enc hAlice x E C]
  refine uniformExpect_mono fun r_B ↦ div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact le_rfl
  · refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_)
      (card_filter_eq_le_mostFrequentSymbol (msgFiber enc a) (π.bob r_B a x).2
        (π.bob r_B a x).1))
    exact Finset.monotone_filter_right (msgFiber enc a) fun z _ hz ↦ hz.2

/-- Upper bound on `pairOutOfSetProb` for a deterministic-Alice protocol in terms of the most
frequent coordinate symbols across message fibers. -/
theorem pairOutOfSetProb_le_uniformExpect_mostFrequentSymbol
    [Fintype Alph] [Nonempty Alph] [Fintype M] [DecidableEq M]
    [Fintype R_B] [DecidableEq Alph]
    (π : RandOneWayProtocol (Fin v → Alph) Unit M (Alph × Fin v) R_B)
    (enc : (Fin v → Alph) → M) (hAlice : ∀ r_B z, π.alice r_B z = enc z)
    (E : (Fin v → Alph) → Prop) [DecidablePred E] (C : M → Finset (Fin v)) :
    pairOutOfSetProb π E C ≤
      uniformExpect (fun r_B : R_B ↦
        (∑ a : M,
          if (π.bob r_B a ()).2 ∈ C a then (0 : ℝ)
          else (((msgFiber enc a).filter (fun z ↦
            z (π.bob r_B a ()).2 =
              mostFrequentSymbol (msgFiber enc a) (π.bob r_B a ()).2)).card : ℝ)) /
          (Fintype.card (Fin v → Alph) : ℝ)) :=
  pairWithAuxOutOfSetProb_le_uniformExpect_mostFrequentSymbol π enc hAlice () E C

end MessageFiberDecomposition

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def finTwoBoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun z := (z 0, z 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv z := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl

private lemma uniformExpect_finTwoBool (f : (Fin 2 → Bool) → ℝ) :
    uniformExpect f =
      (f (fun i ↦ if i = 0 then true else true) +
       f (fun i ↦ if i = 0 then true else false) +
       f (fun i ↦ if i = 0 then false else true) +
       f (fun i ↦ if i = 0 then false else false)) / 4 := by
  rw [uniformExpect_equiv finTwoBoolEquiv f (fun p ↦ f (finTwoBoolEquiv.symm p))
    (fun z ↦ by simp)]
  rw [uniformExpect_def, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoBoolEquiv, Equiv.coe_fn_symm_mk]
  norm_num
  ring

private lemma uniformExpect_bool_finTwoBool (f : Bool × (Fin 2 → Bool) → ℝ) :
    uniformExpect f =
      (uniformExpect (fun z ↦ f (true, z)) + uniformExpect (fun z ↦ f (false, z))) / 2 := by
  rw [uniformExpect_prod, uniformExpect_def, Fintype.card_bool, Fintype.sum_bool]
  norm_num

private lemma uniformExpect_bool_finTwoBool_finTwo (f : Bool × (Fin 2 → Bool) × Fin 2 → ℝ) :
    uniformExpect f =
      (uniformExpect (fun z ↦ f (true, z, 0)) + uniformExpect (fun z ↦ f (true, z, 1)) +
       uniformExpect (fun z ↦ f (false, z, 0)) + uniformExpect (fun z ↦ f (false, z, 1))) / 4 := by
  rw [uniformExpect_prod, uniformExpect_def, Fintype.card_bool, Fintype.sum_bool]
  simp_rw [uniformExpect_prod, uniformExpect_def, Fintype.card_fin, Fin.sum_univ_two,
    ← Finset.sum_div, Finset.sum_add_distrib]
  norm_num
  ring

/-- Non-vacuity witness: there exist nontrivial randomized one-way protocols, conditioning event
`E`, and excluded coordinate sets `C` realizing exact nontrivial values $3/4$, $3/4$, $3/2$,
$1/8$, and $1/4$ for `searchIndexSuccessProb`, `decisionIndexSuccessProb`,
`reconstructExpectedScore`, `pairOutOfSetProb`, and `pairWithAuxOutOfSetProb`. -/
private theorem exists_index_reconstruct_pair_witness :
    ∃ (π_search : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Bool Bool Bool)
      (π_dec : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Bool Bool Bool)
      (π_rec : RandOneWayProtocol (Fin 2 → Bool) Unit Bool (Fin 2 → Bool) Bool)
      (π_pair : RandOneWayProtocol (Fin 2 → Bool) Unit Bool (Bool × Fin 2) Bool)
      (π_pairAux : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Bool (Bool × Fin 2) Bool)
      (C : Bool → Finset (Fin 2)),
      (∃ r₁ r₂ x j, π_search.run r₁ x j ≠ π_search.run r₂ x j) ∧
      searchIndexSuccessProb π_search = 3 / 4 ∧
      decisionIndexSuccessProb true π_dec = 3 / 4 ∧
      reconstructExpectedScore π_rec = 3 / 2 ∧
      pairOutOfSetProb π_pair (fun z ↦ z 0 = true) C = 1 / 8 ∧
      pairWithAuxOutOfSetProb π_pairAux 1 (fun z ↦ z 0 = true) C = 1 / 4 := by
  let π_search : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Bool Bool Bool :=
    ⟨fun _ x ↦ x 0, fun r m j ↦ if j = 0 then m else r⟩
  let π_dec : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Bool Bool Bool :=
    ⟨fun _ x ↦ x 0, fun r m j ↦ if j = 0 then m else r⟩
  let π_rec : RandOneWayProtocol (Fin 2 → Bool) Unit Bool (Fin 2 → Bool) Bool :=
    ⟨fun _ z ↦ z 0, fun r m _ i ↦ if i = 0 then m else r⟩
  let π_pair : RandOneWayProtocol (Fin 2 → Bool) Unit Bool (Bool × Fin 2) Bool :=
    ⟨fun _ z ↦ z 0, fun r m _ ↦ if r then (true, 1) else (m, 0)⟩
  let π_pairAux : RandOneWayProtocol (Fin 2 → Bool) (Fin 2) Bool (Bool × Fin 2) Bool :=
    ⟨fun _ z ↦ z 0, fun r m x ↦ if x = 0 then (m, 0) else (r, 1)⟩
  let C : Bool → Finset (Fin 2) := fun _ ↦ {0}
  refine ⟨π_search, π_dec, π_rec, π_pair, π_pairAux, C,
    ⟨true, false, fun _ ↦ false, 1, by simp [π_search]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [searchIndexSuccessProb_def, uniformProb_eq_uniformExpect_indicator,
      uniformExpect_bool_finTwoBool_finTwo]
    simp_rw [uniformExpect_finTwoBool]
    simp [π_search]
    norm_num
  · rw [decisionIndexSuccessProb_def, uniformProb_eq_uniformExpect_indicator,
      uniformExpect_bool_finTwoBool_finTwo]
    simp_rw [uniformExpect_finTwoBool]
    simp [π_dec]
    norm_num
  · rw [reconstructExpectedScore_def, uniformExpect_bool_finTwoBool]
    simp_rw [uniformExpect_finTwoBool, reconstructScore_def, Finset.card_filter, Fin.sum_univ_two]
    simp [π_rec]
    norm_num
  · rw [pairOutOfSetProb_def, uniformProb_eq_uniformExpect_indicator,
      uniformExpect_bool_finTwoBool]
    simp_rw [uniformExpect_finTwoBool]
    simp [π_pair, C]
    norm_num
  · rw [pairWithAuxOutOfSetProb_def, uniformProb_eq_uniformExpect_indicator,
      uniformExpect_bool_finTwoBool]
    simp_rw [uniformExpect_finTwoBool]
    simp [π_pairAux, C]

end NonVacuityWitnesses

end PaperLib.CommunicationComplexity
