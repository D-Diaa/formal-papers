module

public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.BMState

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Strict `IsQueryBounded` Realization of `bmHeavyQueryEve`

This module defines `bmTruncatedOracleComp P δ T Q_max`, an explicit
`ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest)` that:

1. Satisfies strict worst-case query complexity `ProbOracleComp.IsQueryBounded Q_max`
   (`bmTruncatedOracleComp_isQueryBounded`).
2. Reproduces the exact untruncated cache `(bmHeavyQueryEve P δ H T).1` with probability `1`
   whenever `|(bmHeavyQueryEve P δ H T).1| ≤ Q_max` (`bmTruncatedOracleComp_eq_of_card_le`).

## References

- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

variable {Query Digest Msg Key : Type}

/-! ### Budget-Capped Stop-on-Red `ProbOracleComp` -/

/-- Execute one stop-on-red phase as a `ProbOracleComp` making at most `budget` oracle queries. -/
@[expose] def eveStopPhaseOracleComp [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest →
      ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × Bool × ℕ)
  | 0, E => pure (E, stop E, 0)
  | budget + 1, E =>
      if stop E then pure (E, true, budget + 1)
      else match pick E with
        | none => pure (E, false, budget + 1)
        | some x =>
            if E x = none then
              ProbOracleComp.query x >>= fun d =>
                eveStopPhaseOracleComp stop pick budget (Function.update E x (some d))
            else pure (E, false, budget + 1)

/-- Multi-round truncated oracle computation implementing `bmPrefixState` within budget `Q_max`. -/
@[expose] noncomputable def bmTruncatedPrefixComp (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    (k : ℕ) → k ≤ P.rounds →
      ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × Bool × ℕ)
  | 0, _ => pure (roEmptyCache Query Digest, false, Q_max)
  | k + 1, hk =>
      bmTruncatedPrefixComp P δ T Q_max k (Nat.le_of_succ_le hk) >>= fun (E, ab, rem) =>
        if ab then pure (E, true, rem)
        else eveStopPhaseOracleComp (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
          (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) rem E

/-- Final truncated oracle computation for Barak–Mahmoody's eavesdropper. -/
@[expose] noncomputable def bmTruncatedOracleComp (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest) :=
  bmTruncatedPrefixComp P δ T Q_max P.rounds le_rfl >>= fun res => pure res.1

/-! ### Strict Query-Bound Certification -/

/-- `eveStopPhaseOracleComp` followed by a remaining-budget-bounded continuation is
`budget`-bounded. -/
private theorem eveStopPhaseOracleComp_bind_bounded [DecidableEq Query] {α : Type}
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (budget : ℕ) (E : ROCache Query Digest)
    (cont : ROCache Query Digest × Bool × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' ab' rem, (cont (E', ab', rem)).IsQueryBounded rem) :
    (eveStopPhaseOracleComp stop pick budget E >>= cont).IsQueryBounded budget := by
  induction budget generalizing E with
  | zero =>
    simp only [eveStopPhaseOracleComp, pure_bind]
    exact hcont E (stop E) 0
  | succ budget ih =>
    simp only [eveStopPhaseOracleComp]
    by_cases hs : stop E = true
    · simp only [hs, ↓reduceIte, pure_bind]; exact hcont E true (budget + 1)
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
      cases pick E with
      | none => simp only [pure_bind]; exact hcont E false (budget + 1)
      | some x =>
        by_cases hx : E x = none
        · simp only [hx, ↓reduceIte, bind_assoc]
          have hq := (ProbOracleComp.IsQueryBounded.query (spec := ROSpec Query Digest) x).bind
            fun d => ih (Function.update E x (some d))
          simpa [Nat.add_comm] using hq
        · simp only [hx, ↓reduceIte, pure_bind]; exact hcont E false (budget + 1)

/-- `bmTruncatedPrefixComp` followed by a remaining-budget-bounded continuation is
`Q_max`-bounded. -/
private theorem bmTruncatedPrefixComp_bind_bounded (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB] {α : Type}
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) (k : ℕ) (hk : k ≤ P.rounds)
    (cont : ROCache Query Digest × Bool × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' ab' rem, (cont (E', ab', rem)).IsQueryBounded rem) :
    (bmTruncatedPrefixComp P δ T Q_max k hk >>= cont).IsQueryBounded Q_max := by
  induction k generalizing cont with
  | zero =>
    simp only [bmTruncatedPrefixComp, pure_bind]
    exact hcont (roEmptyCache Query Digest) false Q_max
  | succ k ih =>
    simp only [bmTruncatedPrefixComp, bind_assoc]
    refine ih (Nat.le_of_succ_le hk) _ fun E' ab' rem => ?_
    cases ab' with
    | true => simp only [↓reduceIte, pure_bind]; exact hcont E' true rem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact eveStopPhaseOracleComp_bind_bounded _ _ rem E' cont hcont

/-- Strict `ProbOracleComp.IsQueryBounded Q_max` certification for `bmTruncatedOracleComp`. -/
theorem bmTruncatedOracleComp_isQueryBounded (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    (bmTruncatedOracleComp P δ T Q_max).IsQueryBounded Q_max :=
  bmTruncatedPrefixComp_bind_bounded P δ T Q_max P.rounds le_rfl _ fun _ _ _ =>
    OracleComp.IsCostBounded.pure _ _

/-! ### Exact Agreement Whenever Cache Fits in Budget -/

/-- Cache domain subset monotonicity for `eveStopPhaseLoop`. -/
theorem eveStopPhaseLoop_dom_subset [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    roCacheDom E0 ⊆ roCacheDom (eveStopPhaseLoop stop pick H fuel E0).1 := by
  intro x hx
  simp only [roCacheDom, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.isSome_iff_exists] at hx ⊢
  rcases hx with ⟨d, hd⟩
  exact ⟨d, eveStopPhaseLoop_extends stop pick H fuel E0 x d hd⟩

/-- Zero-budget case: if `eveStopPhaseLoop` does not grow the cache, it returns `(E0, stop E0)`. -/
private theorem eveStopPhaseLoop_eq_self_of_card_le [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest)
    (hle : (roCacheDom (eveStopPhaseLoop stop pick H fuel E0).1).card ≤ (roCacheDom E0).card) :
    eveStopPhaseLoop stop pick H fuel E0 = (E0, stop E0) := by
  have hdom_eq : roCacheDom E0 = roCacheDom (eveStopPhaseLoop stop pick H fuel E0).1 :=
    Finset.eq_of_subset_of_card_le (eveStopPhaseLoop_dom_subset stop pick H fuel E0) hle
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [eveStopPhaseLoop] at hdom_eq ⊢
    by_cases hs : stop E0 = true
    · simp [hs]
    · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hdom_eq ⊢
      cases hp : pick E0 with
      | none => rfl
      | some x =>
        rw [hp] at hdom_eq
        by_cases hx : E0 x = none
        · exfalso
          simp only [hx, ↓reduceIte] at hdom_eq
          have hx_in : x ∈ roCacheDom (eveStopPhaseLoop stop pick H fuel
              (Function.update E0 x (some (H x)))).1 :=
            eveStopPhaseLoop_dom_subset stop pick H fuel _ (by simp [roCacheDom])
          rw [← hdom_eq] at hx_in; simp [roCacheDom, hx] at hx_in
        · simp [hx]

/-- Zero-fuel case of `eveStopPhaseOracleComp_eval_eq`: a full cache terminates immediately. -/
private theorem eveStopPhaseOracleComp_eval_zero_fuel [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (budget : ℕ) (E0 : ROCache Query Digest)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ 0) :
    (roRunLog H (eveStopPhaseOracleComp stop pick (budget + 1) E0)).map Prod.fst =
      PMF.pure ((eveStopPhaseLoop stop pick H 0 E0).1,
        (eveStopPhaseLoop stop pick H 0 E0).2,
        budget + 1 - ((roCacheDom (eveStopPhaseLoop stop pick H 0 E0).1).card -
          (roCacheDom E0).card)) := by
  have hcard : (roCacheDom E0).card = Fintype.card Query :=
    le_antisymm (Finset.card_le_univ _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfuel))
  have hall : ∀ x, E0 x ≠ none := fun x => by
    have hx : x ∈ roCacheDom E0 := (Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ x
    simpa [roCacheDom, Option.isSome_iff_ne_none] using hx
  simp only [eveStopPhaseOracleComp, eveStopPhaseLoop]
  by_cases hs : stop E0 = true
  · simp [hs, roRunLog_pure]
  · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    cases pick E0 with
    | none => simp [roRunLog_pure]
    | some x => simp [hall x, roRunLog_pure]

/-- Running `eveStopPhaseOracleComp` against `H` matches `eveStopPhaseLoop` when budget suffices. -/
private theorem eveStopPhaseOracleComp_eval_eq [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel budget : ℕ) (E0 : ROCache Query Digest)
    (hfit : (roCacheDom (eveStopPhaseLoop stop pick H fuel E0).1).card - (roCacheDom E0).card ≤
      budget)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel) :
    (roRunLog H (eveStopPhaseOracleComp stop pick budget E0)).map Prod.fst =
      PMF.pure ((eveStopPhaseLoop stop pick H fuel E0).1,
        (eveStopPhaseLoop stop pick H fuel E0).2,
        budget - ((roCacheDom (eveStopPhaseLoop stop pick H fuel E0).1).card -
          (roCacheDom E0).card)) := by
  induction budget generalizing fuel E0 with
  | zero =>
    have hEq := eveStopPhaseLoop_eq_self_of_card_le stop pick H fuel E0
      (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hfit))
    simp [eveStopPhaseOracleComp, hEq, roRunLog_pure]
  | succ budget ih =>
    cases fuel with
    | zero => exact eveStopPhaseOracleComp_eval_zero_fuel stop pick H budget E0 hfuel
    | succ fuel =>
      simp only [eveStopPhaseOracleComp, eveStopPhaseLoop]
      by_cases hs : stop E0 = true
      · simp [hs, roRunLog_pure]
      · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        cases hp : pick E0 with
        | none => simp [roRunLog_pure]
        | some x =>
          by_cases hx : E0 x = none
          · simp only [hx, ↓reduceIte]
            let E1 := Function.update E0 x (some (H x))
            have hloop : eveStopPhaseLoop stop pick H (fuel + 1) E0 =
                eveStopPhaseLoop stop pick H fuel E1 := by
              simp [eveStopPhaseLoop, hsf, hp, hx, E1]
            rw [hloop] at hfit
            have hcard1 : (roCacheDom E1).card = (roCacheDom E0).card + 1 := by
              rw [roCacheDom_update_some, Finset.card_insert_of_notMem (by simp [roCacheDom, hx])]
            have hsub : (roCacheDom E1).card ≤
                (roCacheDom (eveStopPhaseLoop stop pick H fuel E1).1).card :=
              Finset.card_le_card (eveStopPhaseLoop_dom_subset stop pick H fuel E1)
            have hrun : (roRunLog H (ProbOracleComp.query x >>= fun d =>
                eveStopPhaseOracleComp stop pick budget (Function.update E0 x (some d)))).map
                  Prod.fst =
                (roRunLog H (eveStopPhaseOracleComp stop pick budget E1)).map Prod.fst := by
              rw [roRunLog_bind, roRunLog_query, PMF.map_bind, PMF.pure_bind]
              simp [PMF.map_comp, Function.comp_def, E1]
            rw [hrun, ih fuel E1 (by omega) (by omega)]
            congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
            dsimp only [E1] at hcard1 hsub ⊢; omega
          · simp [hx, roRunLog_pure]

/-- Prefix induction step for `bmTruncatedOracleComp_eq_of_card_le`. -/
private theorem bmTruncatedPrefixComp_eval_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ)
    (k : ℕ) (hk : k ≤ P.rounds)
    (hfit : (roCacheDom (bmPrefixState P δ H T k hk).1).card ≤ Q_max) :
    (roRunLog H (bmTruncatedPrefixComp P δ T Q_max k hk)).map Prod.fst =
      PMF.pure ((bmPrefixState P δ H T k hk).1, (bmPrefixState P δ H T k hk).2,
        Q_max - (roCacheDom (bmPrefixState P δ H T k hk).1).card) := by
  induction k with
  | zero =>
    simp [bmTruncatedPrefixComp, bmPrefixState, roRunLog_pure, roCacheDom, roEmptyCache]
  | succ k ih =>
    have hcard_prev : (roCacheDom (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1).card ≤
        (roCacheDom (bmPrefixState P δ H T (k + 1) hk).1).card :=
      Finset.card_le_card (bmPrefixState_dom_mono P δ H T (Nat.le_succ k) hk)
    simp only [bmTruncatedPrefixComp]
    rw [roRunLog_bind, PMF.map_bind]
    have hstep : ((roRunLog H (bmTruncatedPrefixComp P δ T Q_max k (Nat.le_of_succ_le hk))).bind
        fun p => ((roRunLog H (if p.1.2.1 then pure (p.1.1, true, p.1.2.2)
          else eveStopPhaseOracleComp (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
            (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) p.1.2.2 p.1.1)).map
          fun q => (q.1, p.2 ++ q.2)).map Prod.fst) =
        ((roRunLog H (bmTruncatedPrefixComp P δ T Q_max k (Nat.le_of_succ_le hk))).map
          Prod.fst).bind fun p =>
            (roRunLog H (if p.2.1 then pure (p.1, true, p.2.2)
              else eveStopPhaseOracleComp (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
                (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) p.2.2 p.1)).map Prod.fst := by
      rw [PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun _ => by simp [PMF.map_comp, Function.comp_def])
    rw [hstep, ih (Nat.le_of_succ_le hk) (hcard_prev.trans hfit), PMF.pure_bind]
    dsimp only
    by_cases hab : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = true
    · simp only [bmPrefixState, hab, ↓reduceIte, roRunLog_pure, PMF.pure_map]
    · have hbf : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false :=
        Bool.eq_false_iff.mpr hab
      simp only [bmPrefixState, hbf, Bool.false_eq_true, ↓reduceIte] at hfit hcard_prev ⊢
      rw [eveStopPhaseOracleComp_eval_eq _ _ H (Fintype.card Query) _ _ (by omega)
        (Nat.sub_le _ _)]
      congr 1; refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only; omega

/-- When the total cache size fits within `Q_max`, `bmTruncatedOracleComp` outputs the exact
untruncated cache `(bmHeavyQueryEve P δ H T).1` with probability `1`. -/
theorem bmTruncatedOracleComp_eq_of_card_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ)
    (hfit : (roCacheDom (bmHeavyQueryEve P δ H T).1).card ≤ Q_max) :
    (roRunLog H (bmTruncatedOracleComp P δ T Q_max)).map Prod.fst =
      PMF.pure (bmHeavyQueryEve P δ H T).1 := by
  unfold bmTruncatedOracleComp
  unfold bmHeavyQueryEve at hfit ⊢
  rw [roRunLog_bind, PMF.map_bind]
  have hmap : ((roRunLog H (bmTruncatedPrefixComp P δ T Q_max P.rounds le_rfl)).bind fun p =>
        ((roRunLog H (pure p.1.1)).map fun q => (q.1, p.2 ++ q.2)).map Prod.fst) =
      ((roRunLog H (bmTruncatedPrefixComp P δ T Q_max P.rounds le_rfl)).map Prod.fst).map
        Prod.fst := by
    rw [PMF.map_comp, PMF.map]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    simp [roRunLog_pure, PMF.pure_map, Function.comp_def]
  rw [hmap, bmTruncatedPrefixComp_eval_eq P δ H T Q_max P.rounds le_rfl hfit, PMF.pure_map]

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
