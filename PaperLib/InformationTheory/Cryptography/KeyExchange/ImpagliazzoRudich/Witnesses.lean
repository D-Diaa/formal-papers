module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BarakMahmoody
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.MerklePuzzles
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.OneRoundAttack

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses for Impagliazzo–Rudich / Barak–Mahmoody

This module constructs an explicit 1-round (2-turn) seminormal ROM key-agreement protocol
`concreteOneRoundROKA` over `Query = Fin 4`, `Digest = Fin 2`, `Msg = Fin 4`, `Key = Fin 2`:

- Turn 0 (Alice): samples uniform `x : Fin 4`, queries `d ← H(x)`, sends `x` and stores `d`.
- Turn 1 (Bob): reads `x` from the transcript, queries `d ← H(x)`, and stores `d`.
- Both parties output their stored bit `d : Fin 2`.

We prove:
1. `concreteOneRoundROKA.IsSeminormal`, `totalBudget = 2`, `agreementProb = 1`, and
   `concreteOneRoundROKA.toKeyExchange.Correct`.
2. Non-trivial concrete attack bounds strictly beating the `1 / 2` random-guessing baseline for
   `heavyQueryEve_expected_queries_le`, `heavyQueryEve_oneRound_success_ge`,
   `bmHeavyQueryEve_expected_queries_le`, `barakMahmoody_success_ge_six`, and
   `barakMahmoody_attack`.

Combined with `merklePuzzles_concrete_16_4` in `MerklePuzzles.lean`, this witnesses non-vacuity
of every main theorem in the formalization.

## References

- R. Impagliazzo and S. Rudich, *Limits on the provable consequences of one-way permutations*,
  STOC 1989, pp. 44–61, doi:10.1145/73007.73012, OpenAlex:W2004881597.
- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

/-! ### Concrete 1-Round Seminormal ROM Key-Agreement Protocol -/

/-- Alice's turn-0 step for `concreteOneRoundROKA`: sample `x : Fin 4`, query `H(x)`, output
`(msg := x, state := H(x))`. -/
@[expose] def concreteOneRoundAliceStep :
    ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.sample (OracleComp.query 3) >>= fun x =>
    ProbOracleComp.query x >>= fun d => pure (x, d)

/-- Bob's turn-1 step for `concreteOneRoundROKA`: query `H(pref.headD 0)` and store the digest. -/
@[expose] def concreteOneRoundBobStep (pref : List (Fin 4)) :
    ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.query (pref.headD 0) >>= fun d => pure (0, d)

/-- Concrete 1-round (2-turn) seminormal ROM key-agreement protocol over `Fin 4 → Fin 2`. -/
abbrev concreteOneRoundROKA : ROMKeyAgreement (Fin 4) (Fin 2) (Fin 4) (Fin 2) where
  rounds := 2
  speaker r := r.1 == 1
  StateA := Fin 2
  StateB := Fin 2
  initA := 0
  initB := 0
  aliceStep _ _ _ := concreteOneRoundAliceStep
  bobStep _ _ pref := concreteOneRoundBobStep pref
  aliceKey s _ := s
  bobKey s _ := s
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ := by
    have h0 : (ProbOracleComp.sample (spec := ROSpec (Fin 4) (Fin 2))
        (OracleComp.query 3)).IsQueryBounded 0 :=
      ProbOracleComp.IsQueryBounded.sample (OracleComp.query 3)
    have h1 : ∀ x : Fin 4, (ProbOracleComp.query (spec := ROSpec (Fin 4) (Fin 2)) x >>=
        fun d => pure (x, d)).IsQueryBounded 1 := fun x => by
      simpa using (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) x).bind
        fun d => OracleComp.IsCostBounded.pure (x, d) 0
    simpa [concreteOneRoundAliceStep] using h0.bind h1
  bobStep_bounded _ _ pref _ := by
    simpa [concreteOneRoundBobStep] using
      (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) (pref.headD 0)).bind
        fun d => OracleComp.IsCostBounded.pure ((0 : Fin 4), d) 0

/-- `concreteOneRoundROKA` is in seminormal form (`stepBound r ≤ 1` on every turn). -/
theorem concreteOneRoundROKA_isSeminormal : concreteOneRoundROKA.IsSeminormal :=
  fun _ => le_rfl

/-- Exact query budgets of `concreteOneRoundROKA`: `aliceBudget = 1`, `bobBudget = 1`,
`totalBudget = 2`. -/
theorem concreteOneRoundROKA_budgets :
    concreteOneRoundROKA.aliceBudget = 1 ∧
    concreteOneRoundROKA.bobBudget = 1 ∧
    concreteOneRoundROKA.totalBudget = 2 := by
  decide

/-! ### Exact Agreement Proof (`agreementProb = 1` and `toKeyExchange.Correct`) -/

/-- Support characterization of `roRunLog H concreteOneRoundAliceStep`: state equals `H msg`. -/
private theorem concreteOneRoundAliceStep_support (H : Fin 4 → Fin 2)
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈ (roRunLog H concreteOneRoundAliceStep).support) :
    s = H m := by
  unfold concreteOneRoundAliceStep at hmem
  rw [roRunLog_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨x, tr1⟩, _, h2⟩
  rw [PMF.mem_support_map_iff] at h2
  rcases h2 with ⟨⟨⟨m', s'⟩, tr2⟩, hq, heq⟩
  rw [roRunLog_bind, roRunLog_query, PMF.pure_bind] at hq
  dsimp only at hq
  rw [roRunLog_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hq
  rcases Prod.mk.inj heq with ⟨hms, _⟩
  rcases Prod.mk.inj hq with ⟨hq1, _⟩
  rcases Prod.mk.inj hms with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hq1 with ⟨rfl, rfl⟩
  rfl

/-- Support characterization of `roRunLog H (concreteOneRoundBobStep pref)`: state equals
`H (pref.headD 0)`. -/
private theorem concreteOneRoundBobStep_support (H : Fin 4 → Fin 2) (pref : List (Fin 4))
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈ (roRunLog H (concreteOneRoundBobStep pref)).support) :
    s = H (pref.headD 0) := by
  unfold concreteOneRoundBobStep at hmem
  rw [roRunLog_bind, roRunLog_query, PMF.pure_bind] at hmem
  dsimp only at hmem
  rw [roRunLog_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
  rcases Prod.mk.inj hmem with ⟨h1, _⟩
  rcases Prod.mk.inj h1 with ⟨_, rfl⟩
  rfl

/-- Every supported full execution of `concreteOneRoundROKA` agrees on the key `H (T 0)`. -/
theorem concreteOneRoundROKA_exec_support_agree (H : Fin 4 → Fin 2)
    {T : Fin 2 → Fin 4} {vA : AliceRun concreteOneRoundROKA 2 le_rfl}
    {vB : BobRun concreteOneRoundROKA 2 le_rfl}
    (hmem : (T, vA, vB) ∈ (execPrefix concreteOneRoundROKA 2 le_rfl H).support) :
    concreteOneRoundROKA.aliceKey vA.lastState (List.ofFn T) =
      concreteOneRoundROKA.bobKey vB.lastState (List.ofFn T) := by
  rw [execPrefix, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨T1, vA1, vB1⟩, h1, h2⟩
  simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceDIte, PMF.mem_support_map_iff] at h2
  rcases h2 with ⟨⟨⟨m1, sB1⟩, tr1⟩, hbob, heq1⟩
  have hsB : sB1 = H ((List.ofFn T1).headD 0) := concreteOneRoundBobStep_support H _ hbob
  rw [execPrefix, PMF.mem_support_bind_iff] at h1
  rcases h1 with ⟨⟨T0, vA0, vB0⟩, _, h0⟩
  simp only [show (0 == 1) = false from rfl, ↓reduceDIte, PMF.mem_support_map_iff] at h0
  rcases h0 with ⟨⟨⟨m0, sA0⟩, tr0⟩, halice, heq0⟩
  have hsA : sA0 = H m0 := concreteOneRoundAliceStep_support H halice
  rcases Prod.mk.inj heq1 with ⟨rfl, hv1⟩
  rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj heq0 with ⟨rfl, hv0⟩
  rcases Prod.mk.inj hv0 with ⟨rfl, _⟩
  dsimp only [concreteOneRoundROKA] at hsB ⊢
  simp [AliceRun.lastState, AliceRun.snoc, BobRun.lastState, BobRun.snoc, hsA, hsB, Fin.snoc]

/-- Exact full-execution agreement probability for `concreteOneRoundROKA` equals `1`. -/
theorem concreteOneRoundROKA_prAgree_eq_one :
    let μ := fullPrefixLaw concreteOneRoundROKA concreteOneRoundROKA.rounds le_rfl
    (∑ x, (μ x).toReal *
      (if concreteOneRoundROKA.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          concreteOneRoundROKA.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0)) = 1 := by
  intro μ
  have hsum1 : (∑ x, (μ x).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans hsum1
  by_cases hmem : x ∈ μ.support
  · unfold μ fullPrefixLaw at hmem
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨H, _, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨y, hy, rfl⟩
    have hEq := concreteOneRoundROKA_exec_support_agree H hy
    dsimp only at hEq ⊢
    simp [hEq]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]

/-- `concreteOneRoundROKA.toKeyExchange` satisfies `Cslib.Crypto.KeyExchange.Correct`. -/
theorem concreteOneRoundROKA_correct : concreteOneRoundROKA.toKeyExchange.Correct := by
  intro _ out hout
  simp only [toKeyExchange, jointFullLaw, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨⟨T, vA, vB⟩, ⟨H, _, hrun⟩, rfl⟩
  exact concreteOneRoundROKA_exec_support_agree H hrun

/-! ### Non-Vacuous Concrete Attack Instantiations (Beating `1 / 2` Guessing Baseline) -/

/-- Concrete witness for `heavyQueryEve` on `concreteOneRoundROKA` (`δ = 1 / 8`):
expected Eve queries `≤ 16` and key-recovery probability `≥ 3 / 4` (strictly beating `1 / 2`). -/
theorem concreteOneRoundROKA_heavyQuery_witness :
    let μ := fullPrefixLaw concreteOneRoundROKA concreteOneRoundROKA.rounds le_rfl
    (∑ x, (μ x).toReal *
      ((roCacheDom (heavyQueryEve concreteOneRoundROKA (1 / 8) x.1 x.2.1)).card : ℝ)) ≤ 16 ∧
    (∑ x, (μ x).toReal *
      alicePosteriorKeyProb concreteOneRoundROKA
        (heavyQueryEve concreteOneRoundROKA (1 / 8) x.1 x.2.1) x.2.1
        (concreteOneRoundROKA.bobKey x.2.2.2.lastState (List.ofFn x.2.1))) ≥ 3 / 4 := by
  intro μ
  have hbud : (concreteOneRoundROKA.totalBudget : ℝ) = 2 := by
    exact_mod_cast concreteOneRoundROKA_budgets.2.2
  have hq := heavyQueryEve_expected_queries_le concreteOneRoundROKA (1 / 8) (by norm_num)
  have hs :=
    heavyQueryEve_oneRound_success_ge concreteOneRoundROKA rfl rfl rfl (1 / 8) (by norm_num)
  have hagree := concreteOneRoundROKA_prAgree_eq_one
  dsimp only at hq hs hagree
  rw [hbud] at hq hs
  refine ⟨by linarith, by linarith⟩

/-- Concrete witness for `bmHeavyQueryEve` and `barakMahmoody_success_ge_six` on
`concreteOneRoundROKA` (`δ = 1 / 48`): expected Eve queries `≤ 192` and key-recovery probability
`≥ 3 / 4` (strictly beating `1 / 2`). -/
theorem concreteOneRoundROKA_bm_witness :
    let μ := fullPrefixLaw concreteOneRoundROKA concreteOneRoundROKA.rounds le_rfl
    (∑ x, (μ x).toReal *
      ((roCacheDom (bmHeavyQueryEve concreteOneRoundROKA (1 / 48) x.1 x.2.1).1).card : ℝ)) ≤ 192 ∧
    (∑ x, (μ x).toReal *
      alicePosteriorKeyProb concreteOneRoundROKA
        (bmHeavyQueryEve concreteOneRoundROKA (1 / 48) x.1 x.2.1).1 x.2.1
        (concreteOneRoundROKA.bobKey x.2.2.2.lastState (List.ofFn x.2.1))) ≥ 3 / 4 := by
  intro μ
  have hbud : (concreteOneRoundROKA.totalBudget : ℝ) = 2 := by
    exact_mod_cast concreteOneRoundROKA_budgets.2.2
  have hq := bmHeavyQueryEve_expected_queries_le concreteOneRoundROKA (1 / 48) (by norm_num)
  have hs := barakMahmoody_success_ge_six concreteOneRoundROKA concreteOneRoundROKA_isSeminormal
    (1 / 48) (by norm_num) (by rw [hbud]; norm_num)
  have hagree := concreteOneRoundROKA_prAgree_eq_one
  dsimp only at hq hs hagree
  rw [hbud] at hq hs
  refine ⟨by linarith, by linarith⟩

/-- Concrete witness for Barak–Mahmoody '09 Theorem 1.1 (`barakMahmoody_attack`) on
`concreteOneRoundROKA` (`ε = 1 / 4`): strictly `IsQueryBounded 3072` eavesdropper achieving
key-recovery probability `≥ 3 / 4` (strictly beating `1 / 2`). -/
theorem concreteOneRoundROKA_bm_attack_witness :
    let δ := (1 / 4 : ℝ) / (12 * (concreteOneRoundROKA.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (concreteOneRoundROKA.totalBudget : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2)
    let μ := fullPrefixLaw concreteOneRoundROKA concreteOneRoundROKA.rounds le_rfl
    Q_max = 3072 ∧
    (∀ T, (bmTruncatedOracleComp concreteOneRoundROKA δ T Q_max).IsQueryBounded Q_max) ∧
    (∑ x, (μ x).toReal *
      (((roRunLog x.1 (bmTruncatedOracleComp concreteOneRoundROKA δ x.2.1 Q_max)).map Prod.fst)
        (bmHeavyQueryEve concreteOneRoundROKA δ x.1 x.2.1).1).toReal *
        alicePosteriorKeyProb concreteOneRoundROKA
          (bmHeavyQueryEve concreteOneRoundROKA δ x.1 x.2.1).1 x.2.1
          (concreteOneRoundROKA.bobKey x.2.2.2.lastState (List.ofFn x.2.1))) ≥ 3 / 4 := by
  intro δ Q_max μ
  have hbud : (concreteOneRoundROKA.totalBudget : ℝ) = 2 := by
    exact_mod_cast concreteOneRoundROKA_budgets.2.2
  have hQ : Q_max = 3072 := by
    simp only [Q_max, hbud]
    norm_num
  have ⟨hb, hrec⟩ := barakMahmoody_attack concreteOneRoundROKA concreteOneRoundROKA_isSeminormal
    (by rw [concreteOneRoundROKA_budgets.2.2]; omega) (1 / 4) (by norm_num) (by norm_num)
  have hagree := concreteOneRoundROKA_prAgree_eq_one
  refine ⟨hQ, hb, ?_⟩
  dsimp only [δ, Q_max, μ] at hrec hagree ⊢
  linarith

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
