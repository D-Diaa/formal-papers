module

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import PaperLib.Computability.QueryComplexity.FractionalBlockSensitivity

import Cslib.Probability.PMF
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Randomized Oracle Distinguishing Bounds via Fractional Block Sensitivity

This module proves instance-wise distinguishing-advantage upper bounds for query-bounded adaptive
randomized oracle programs (`Cslib.ProbOracleComp`) querying a deterministic Boolean oracle under
standard Lean axioms.

Given a query-bounded randomized program
`program : Cslib.ProbOracleComp (fun _ : Query => Bool) Bool` making at most `m` external queries,
a finite set `S : Finset Query` of target queries, a Boolean function `F : (S → Bool) → Bool`
depending on those queries, and a reference oracle `O_Y : Query → Bool` at which `F` has positive
fractional block sensitivity `ρ_F`, there exists an alternative oracle `O_N : Query → Bool`
(obtained by flipping `O_Y` on a light sensitive block `H ⊆ S`) that flips the value of `F` while
changing `program`'s acceptance probability by at most `min 1 (m / ρ_F)`.

## Main definitions

* `PaperLib.QueryComplexity.deterministicOraclePMF`: memoryless `PMF` handler for a deterministic
  Boolean oracle `O : Query → Bool`.
* `PaperLib.QueryComplexity.deterministicAcceptProb`: real-valued acceptance probability of a
  `Cslib.ProbOracleComp` Boolean program against a deterministic Boolean oracle.
* `PaperLib.QueryComplexity.deterministicQueryHitProb`,
  `PaperLib.QueryComplexity.deterministicQueryProb`: probability that an adaptive randomized
  execution against a deterministic Boolean oracle queries a set `H` (respectively, a single query
  `q`).
* `PaperLib.QueryComplexity.flipOracleOn`: flip a Boolean oracle on a finite query set
  `H : Finset Query`.

## Main results

* `PaperLib.QueryComplexity.deterministicQueryProb_eq_withTranscript`: `deterministicQueryProb`
  equals the `toOuterMeasure` event probability on `Cslib.OracleComp.withTranscript` logs.
* `PaperLib.QueryComplexity.sum_deterministicQueryProb_le`: an `m`-query program's individual query
  probabilities over any finite set `S` sum to at most `m`.
* `PaperLib.QueryComplexity.abs_deterministicAcceptProb_sub_le_queryHitProb`,
  `PaperLib.QueryComplexity.abs_deterministicAcceptProb_sub_le_sum_queryProb`: coupling /
  identical-until-bad bound on acceptance-probability difference when two deterministic oracles
  agree outside `H`.
* `PaperLib.QueryComplexity.exists_flippedOracle_abs_acceptProb_sub_le`: existence of a root-value-
  flipping alternative oracle `O_N` with distinguishing advantage at most `min 1 (m / ρ_F)`.

## References

* R. Kulkarni and A. Tal, *On fractional block sensitivity*, Chicago Journal of Theoretical
  Computer Science **2016** (2016), Article 8, 1–16, `doi:10.4086/cjtcs.2016.008`.
* H. Buhrman and R. de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theoretical Computer Science **288** (2002), no. 1, 21–43,
  `doi:10.1016/S0304-3975(01)00144-X`.

## Tags

query complexity, adaptive oracle algorithms, fractional block sensitivity, distinguishing
advantage, coupling
-/

public section

namespace PaperLib

namespace QueryComplexity

open scoped BigOperators ENNReal

section DeterministicOracleSemantics

variable {Query : Type}

/-- Memoryless `PMF` handler associated with a deterministic Boolean oracle `O : Query → Bool`. -/
@[expose]
noncomputable def deterministicOraclePMF (O : Query → Bool) (q : Query) : PMF Bool :=
  PMF.pure (O q)

/-- Flip a deterministic Boolean oracle `O : Query → Bool` on all queries belonging to
`H : Finset Query`. -/
noncomputable def flipOracleOn (H : Finset Query) (O : Query → Bool) (q : Query) : Bool :=
  @ite Bool (q ∈ H) (Classical.propDecidable (q ∈ H)) (!O q) (O q)

/-- At `q ∈ H`, `flipOracleOn H O` negates `O q`. -/
theorem flipOracleOn_apply_of_mem {H : Finset Query} {O : Query → Bool} {q : Query}
    (hq : q ∈ H) : flipOracleOn H O q = !O q := by
  simp only [flipOracleOn, hq, ↓reduceIte]

/-- Outside `H`, `flipOracleOn H O` agrees with `O`. -/
theorem flipOracleOn_apply_of_notMem {H : Finset Query} {O : Query → Bool} {q : Query}
    (hq : q ∉ H) : flipOracleOn H O q = O q := by
  simp only [flipOracleOn, hq, ↓reduceIte]

/-- Acceptance probability (in `ℝ`) of a Boolean `Cslib.ProbOracleComp` program run against a
deterministic Boolean oracle `O : Query → Bool`. -/
noncomputable def deterministicAcceptProb
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) : ℝ :=
  (Cslib.OracleComp.evalWith
    (Cslib.OracleComp.sumHandler Cslib.ProbComp.unifOracle (deterministicOraclePMF O))
    program true).toReal

private theorem deterministicAcceptProb_eq_acceptProbWith
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) :
    deterministicAcceptProb program O =
      (Cslib.ProbOracleComp.acceptProbWith
        (fun q : Query ↦ StateT.lift (deterministicOraclePMF O q)) program ()).toReal := by
  rw [deterministicAcceptProb, ← Cslib.ProbOracleComp.acceptProbWith_lift (s := ())]

/-- `deterministicAcceptProb` is nonnegative. -/
theorem deterministicAcceptProb_nonneg
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) :
    0 ≤ deterministicAcceptProb program O :=
  ENNReal.toReal_nonneg

/-- `deterministicAcceptProb` is at most `1`. -/
theorem deterministicAcceptProb_le_one
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) :
    deterministicAcceptProb program O ≤ 1 :=
  Cslib.Probability.PMF.toReal_apply_le_one _ true

/-- The absolute acceptance-probability difference between any two deterministic Boolean oracles is
at most `1`. -/
theorem abs_deterministicAcceptProb_sub_le_one
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O₁ O₂ : Query → Bool) :
    |deterministicAcceptProb program O₁ - deterministicAcceptProb program O₂| ≤ 1 := by
  rw [abs_le]
  have h10 := deterministicAcceptProb_nonneg program O₁
  have h11 := deterministicAcceptProb_le_one program O₁
  have h20 := deterministicAcceptProb_nonneg program O₂
  have h21 := deterministicAcceptProb_le_one program O₂
  constructor <;> linarith

/-- Evaluation rule for `deterministicAcceptProb` on `pure b`. -/
@[simp]
theorem deterministicAcceptProb_pure (b : Bool) (O : Query → Bool) :
    deterministicAcceptProb (pure b) O = if b then 1 else 0 := by
  simp only [deterministicAcceptProb, Cslib.OracleComp.evalWith_pure, PMF.pure_apply]
  cases b <;> simp

/-- Evaluation rule for `deterministicAcceptProb` on an external query `query q >>= cont`: against
a deterministic oracle `O`, the continuation `cont (O q)` is taken deterministically. -/
theorem deterministicAcceptProb_query_bind (q : Query)
    (cont : Bool → Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) :
    deterministicAcceptProb (Cslib.ProbOracleComp.query q >>= cont) O =
      deterministicAcceptProb (cont (O q)) O := by
  rw [deterministicAcceptProb_eq_acceptProbWith, deterministicAcceptProb_eq_acceptProbWith,
    Cslib.ProbOracleComp.acceptProbWith_query_bind]
  have htsum :
      (∑' x : Bool × Unit,
        StateT.lift (deterministicOraclePMF O q) () x *
          Cslib.ProbOracleComp.acceptProbWith
            (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')) (cont x.1) x.2) =
      Cslib.ProbOracleComp.acceptProbWith
        (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')) (cont (O q)) () := by
    have hlift : StateT.lift (deterministicOraclePMF O q) () = PMF.pure (O q, ()) := by
      simp [StateT.lift, deterministicOraclePMF]
    rw [hlift, tsum_eq_single (O q, ())]
    · simp
    · intro x hx
      simp [PMF.pure_apply, hx]
  rw [htsum]

/-- Evaluation rule for `deterministicAcceptProb` on a private uniform coin draw
`sample (ProbComp.unifFin n) >>= cont`. -/
theorem deterministicAcceptProb_sample_unifFin_bind (n : ℕ)
    (cont : Fin (n + 1) → Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) :
    deterministicAcceptProb (Cslib.ProbOracleComp.sample (Cslib.ProbComp.unifFin n) >>= cont) O =
      ∑ i : Fin (n + 1), ((n + 1 : ℝ))⁻¹ * deterministicAcceptProb (cont i) O := by
  rw [deterministicAcceptProb_eq_acceptProbWith, Cslib.ProbOracleComp.acceptProbWith_sample_bind,
    Cslib.ProbComp.eval_unifFin, tsum_fintype]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (Cslib.ProbOracleComp.acceptProbWith_le_one _ _ _)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← deterministicAcceptProb_eq_acceptProbWith]
  norm_cast

/-- Probability (in `ℝ`) that `program`, run against deterministic Boolean oracle `O` with logged
external transcript, queries at least one element of `H : Set Query`. -/
noncomputable def deterministicQueryHitProb
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (H : Set Query) : ℝ :=
  ((Cslib.ProbOracleComp.runWith
      (Cslib.OracleComp.withTranscript
        (fun q : Query ↦ StateT.lift (deterministicOraclePMF O q)))
      program ((), [])).toOuterMeasure
    {ω | ∃ entry ∈ ω.2.2, entry.1 ∈ H}).toReal

/-- Probability (in `ℝ`) that `program`, run against deterministic Boolean oracle `O`, queries a
specific query `q : Query`. -/
noncomputable def deterministicQueryProb
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (q : Query) : ℝ :=
  deterministicQueryHitProb program O {q}

/-- `deterministicQueryProb` is the exact `toOuterMeasure` probability that `q` appears in the
external query log produced by `Cslib.OracleComp.withTranscript`. -/
theorem deterministicQueryProb_eq_withTranscript
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (q : Query) :
    deterministicQueryProb program O q =
      ((Cslib.ProbOracleComp.runWith
          (Cslib.OracleComp.withTranscript
            (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')))
          program ((), [])).toOuterMeasure
        {ω | ∃ entry ∈ ω.2.2, entry.1 = q}).toReal := by
  simp only [deterministicQueryProb, deterministicQueryHitProb, Set.mem_singleton_iff]

/-- `deterministicQueryHitProb` is nonnegative. -/
theorem deterministicQueryHitProb_nonneg
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (H : Set Query) :
    0 ≤ deterministicQueryHitProb program O H :=
  ENNReal.toReal_nonneg

/-- `deterministicQueryHitProb` is at most `1`. -/
theorem deterministicQueryHitProb_le_one
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (H : Set Query) :
    deterministicQueryHitProb program O H ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- `deterministicQueryProb` is nonnegative. -/
theorem deterministicQueryProb_nonneg
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool) (q : Query) :
    0 ≤ deterministicQueryProb program O q :=
  ENNReal.toReal_nonneg

/-- Evaluation of `deterministicQueryHitProb` on `pure b` is `0`. -/
@[simp]
theorem deterministicQueryHitProb_pure (b : Bool) (O : Query → Bool) (H : Set Query) :
    deterministicQueryHitProb (pure b) O H = 0 := by
  simp [deterministicQueryHitProb, Cslib.ProbOracleComp.runWith_pure]

/-- Evaluation of `deterministicQueryHitProb` on a private uniform coin draw averages over the
`n + 1` coin outcomes. -/
theorem deterministicQueryHitProb_sample_unifFin_bind (n : ℕ)
    (cont : Fin (n + 1) → Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (H : Set Query) :
    deterministicQueryHitProb
        (Cslib.ProbOracleComp.sample (Cslib.ProbComp.unifFin n) >>= cont) O H =
      ∑ i : Fin (n + 1), ((n + 1 : ℝ))⁻¹ * deterministicQueryHitProb (cont i) O H := by
  simp only [deterministicQueryHitProb, Cslib.ProbOracleComp.runWith_sample_bind,
    Cslib.ProbComp.eval_unifFin, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_cast

/-- Evaluation of `deterministicQueryHitProb` on `query q >>= cont`: equals `1` if `q ∈ H`, and
otherwise equals `deterministicQueryHitProb (cont (O q)) O H`. -/
theorem deterministicQueryHitProb_query_bind (q : Query)
    (cont : Bool → Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (H : Set Query) :
    deterministicQueryHitProb (Cslib.ProbOracleComp.query q >>= cont) O H =
      @ite ℝ (q ∈ H) (Classical.propDecidable (q ∈ H)) 1
        (deterministicQueryHitProb (cont (O q)) O H) := by
  rw [deterministicQueryHitProb, Cslib.ProbOracleComp.runWith_bind,
    Cslib.ProbOracleComp.runWith_query]
  have hfirst :
      Cslib.OracleComp.withTranscript
        (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')) q ((), []) =
      PMF.pure (O q, ((), [⟨q, O q⟩])) := by
    simp [Cslib.OracleComp.withTranscript, StateT.lift, deterministicOraclePMF]
  rw [hfirst, PMF.pure_bind]
  change ((Cslib.ProbOracleComp.runWith
      (Cslib.OracleComp.withTranscript
        (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')))
      (cont (O q)) ((), [⟨q, O q⟩])).toOuterMeasure
    {ω | ∃ entry ∈ ω.2.2, entry.1 ∈ H}).toReal = _
  rw [Cslib.ProbOracleComp.run_interpret_withTranscript_append, PMF.toOuterMeasure_map_apply]
  split_ifs with hq
  · have huniv :
        ((fun x : Bool × Unit × Cslib.OracleComp.Transcript (fun _ : Query ↦ Bool) ↦
            (x.1, x.2.1, x.2.2 ++ [⟨q, O q⟩])) ⁻¹'
          {ω | ∃ entry ∈ ω.2.2, entry.1 ∈ H}) = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
        Set.mem_univ, iff_true]
      exact ⟨⟨q, O q⟩, Or.inr rfl, hq⟩
    rw [huniv]
    have hmu1 :
        (Cslib.ProbOracleComp.runWith
          (Cslib.OracleComp.withTranscript
            (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')))
          (cont (O q)) ((), [])).toOuterMeasure Set.univ = 1 := by
      have h := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
        (Cslib.ProbOracleComp.runWith
          (Cslib.OracleComp.withTranscript
            (fun q' : Query ↦ StateT.lift (deterministicOraclePMF O q')))
          (cont (O q)) ((), [])) Set.univ
      simpa using h
    rw [hmu1, ENNReal.toReal_one]
  · have hpre :
        ((fun x : Bool × Unit × Cslib.OracleComp.Transcript (fun _ : Query ↦ Bool) ↦
            (x.1, x.2.1, x.2.2 ++ [⟨q, O q⟩])) ⁻¹'
          {ω | ∃ entry ∈ ω.2.2, entry.1 ∈ H}) =
        {ω | ∃ entry ∈ ω.2.2, entry.1 ∈ H} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
      refine ⟨fun ⟨e, he, heH⟩ ↦ ?_, fun ⟨e, he, heH⟩ ↦ ⟨e, Or.inl he, heH⟩⟩
      rcases he with he | rfl
      · exact ⟨e, he, heH⟩
      · exact (hq heH).elim
    rw [hpre]
    rfl

/-- Union bound for `deterministicQueryHitProb` over a finite set `H : Finset Query`. -/
theorem deterministicQueryHitProb_coe_le_sum
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool) (O : Query → Bool)
    (H : Finset Query) :
    deterministicQueryHitProb program O (H : Set Query) ≤
      ∑ q ∈ H, deterministicQueryProb program O q := by
  classical
  induction program using Cslib.ProbOracleComp.induction with
  | pure b =>
    simp [deterministicQueryProb]
  | sample_bind n cont ih =>
    rw [deterministicQueryHitProb_sample_unifFin_bind]
    have hsum :
        ∑ q ∈ H, deterministicQueryProb
          (Cslib.ProbOracleComp.sample (Cslib.ProbComp.unifFin n) >>= cont) O q =
        ∑ i : Fin (n + 1), ((n + 1 : ℝ))⁻¹ * ∑ q ∈ H, deterministicQueryProb (cont i) O q := by
      simp only [deterministicQueryProb, deterministicQueryHitProb_sample_unifFin_bind]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum H _ _).symm
    rw [hsum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (by positivity)
  | query_bind q cont ih =>
    rw [deterministicQueryHitProb_query_bind]
    split_ifs with hq
    · have hqH : q ∈ H := Finset.mem_coe.mp hq
      have hterm : (1 : ℝ) ≤
        deterministicQueryProb (Cslib.ProbOracleComp.query q >>= cont) O q := by
        rw [deterministicQueryProb, deterministicQueryHitProb_query_bind]
        split_ifs with h1
        · exact le_rfl
        · exact (h1 (Set.mem_singleton q)).elim
      exact hterm.trans (Finset.single_le_sum
        (fun q' _ ↦ deterministicQueryProb_nonneg _ O q') hqH)
    · refine (ih (O q)).trans (Finset.sum_le_sum fun q' hq' ↦ ?_)
      have hne : q ≠ q' := fun h ↦ hq (Finset.mem_coe.mpr (h ▸ hq'))
      dsimp only [deterministicQueryProb]
      rw [deterministicQueryHitProb_query_bind]
      split_ifs with h1
      · exact (hne (Set.mem_singleton_iff.mp h1)).elim
      · exact le_rfl

/-- **Expected distinct-query bound**: if `program` makes at most `m` external queries along every
execution path (`program.IsQueryBounded m`), then for any finite set `S : Finset Query`, the sum
of query probabilities over `S` is at most `m`. -/
theorem sum_deterministicQueryProb_le
    {program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool} {m : ℕ}
    (hm : program.IsQueryBounded m) (O : Query → Bool) (S : Finset Query) :
    ∑ q ∈ S, deterministicQueryProb program O q ≤ (m : ℝ) := by
  classical
  induction hm with
  | pure b m =>
    simp [deterministicQueryProb]
  | liftBind call cont m _ ih =>
    cases call with
    | inl k =>
      rw [← Cslib.ProbOracleComp.sample_unifFin]
      simp only [Sum.elim_inl, Nat.add_zero]
      have hsum :
          ∑ q ∈ S, deterministicQueryProb
            (Cslib.ProbOracleComp.sample (Cslib.ProbComp.unifFin k) >>= cont) O q =
          ∑ i : Fin (k + 1), ((k + 1 : ℝ))⁻¹ * ∑ q ∈ S, deterministicQueryProb (cont i) O q := by
        simp only [deterministicQueryProb, deterministicQueryHitProb_sample_unifFin_bind]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum S _ _).symm
      rw [hsum]
      calc
        ∑ i : Fin (k + 1), ((k + 1 : ℝ))⁻¹ * ∑ q ∈ S, deterministicQueryProb (cont i) O q
            ≤ ∑ _i : Fin (k + 1), ((k + 1 : ℝ))⁻¹ * (m : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (by positivity)
        _ = (m : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
              field_simp
    | inr q =>
      have hcall : (Cslib.OracleComp.query (Sum.inr q) >>= cont) =
          (Cslib.ProbOracleComp.query q >>= cont) := rfl
      rw [hcall]
      simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one]
      have hstep :
          ∑ q' ∈ S, deterministicQueryProb (Cslib.ProbOracleComp.query q >>= cont) O q' ≤
            (∑ q' ∈ S, if q = q' then (1 : ℝ) else 0) +
              ∑ q' ∈ S, deterministicQueryProb (cont (O q)) O q' := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q' _ ↦ ?_
        rw [deterministicQueryProb, deterministicQueryHitProb_query_bind]
        split_ifs with h1 h2 h2
        · linarith [deterministicQueryProb_nonneg (cont (O q)) O q']
        · exact (h2 (Set.mem_singleton_iff.mp h1)).elim
        · exact (h1 (Set.mem_singleton_iff.mpr h2)).elim
        · exact (zero_add _).symm.le
      have hite : (∑ q' ∈ S, if q = q' then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> norm_num
      have hih := ih (O q)
      linarith

/-- **Coupling / identical-until-bad bound**: if two deterministic Boolean oracles `O₁` and `O₂`
agree outside `H : Set Query`, then the difference in acceptance probabilities of `program` under
`O₁` and `O₂` is bounded by the probability that `program` queries `H` under `O₁`. -/
theorem abs_deterministicAcceptProb_sub_le_queryHitProb
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool)
    {O₁ O₂ : Query → Bool} {H : Set Query} (hagree : ∀ q, q ∉ H → O₂ q = O₁ q) :
    |deterministicAcceptProb program O₁ - deterministicAcceptProb program O₂| ≤
      deterministicQueryHitProb program O₁ H := by
  classical
  induction program using Cslib.ProbOracleComp.induction with
  | pure b =>
    simp
  | sample_bind n cont ih =>
    rw [deterministicAcceptProb_sample_unifFin_bind, deterministicAcceptProb_sample_unifFin_bind,
      deterministicQueryHitProb_sample_unifFin_bind, ← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin (n + 1), (((n + 1 : ℝ))⁻¹ * deterministicAcceptProb (cont i) O₁ -
          ((n + 1 : ℝ))⁻¹ * deterministicAcceptProb (cont i) O₂)|
          ≤ ∑ i : Fin (n + 1), |((n + 1 : ℝ))⁻¹ * (deterministicAcceptProb (cont i) O₁ -
              deterministicAcceptProb (cont i) O₂)| := by
            simpa only [mul_sub] using
              Finset.abs_sum_le_sum_abs
                (fun i : Fin (n + 1) ↦ ((n + 1 : ℝ))⁻¹ *
                  (deterministicAcceptProb (cont i) O₁ - deterministicAcceptProb (cont i) O₂))
                Finset.univ
      _ = ∑ i : Fin (n + 1), ((n + 1 : ℝ))⁻¹ *
            |deterministicAcceptProb (cont i) O₁ - deterministicAcceptProb (cont i) O₂| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ i : Fin (n + 1), ((n + 1 : ℝ))⁻¹ * deterministicQueryHitProb (cont i) O₁ H :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (by positivity)
  | query_bind q cont ih =>
    rw [deterministicQueryHitProb_query_bind]
    split_ifs with hq
    · exact abs_deterministicAcceptProb_sub_le_one (Cslib.ProbOracleComp.query q >>= cont) O₁ O₂
    · rw [deterministicAcceptProb_query_bind, deterministicAcceptProb_query_bind, hagree q hq]
      exact ih (O₁ q)

/-- Combining coupling with the finite union bound over `H : Finset Query`: when `O₁` and `O₂`
agree outside `H`, `|acceptProb O₁ - acceptProb O₂| ≤ ∑ q ∈ H, queryProb O₁ q`. -/
theorem abs_deterministicAcceptProb_sub_le_sum_queryProb
    (program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool)
    {O₁ O₂ : Query → Bool} {H : Finset Query} (hagree : ∀ q, q ∉ H → O₂ q = O₁ q) :
    |deterministicAcceptProb program O₁ - deterministicAcceptProb program O₂| ≤
      ∑ q ∈ H, deterministicQueryProb program O₁ q :=
  (abs_deterministicAcceptProb_sub_le_queryHitProb program
    (H := (H : Set Query)) (fun q hq ↦ hagree q (by simpa using hq))).trans
    (deterministicQueryHitProb_coe_le_sum program O₁ H)

/-- **Adaptive oracle distinguishing lower bound via fractional block sensitivity**: let
`program` make at most `m` external queries, let `S : Finset Query` be a finite target query set,
let `F : (S → Bool) → Bool` be a Boolean function on `S`, and let `O_Y : Query → Bool` be a
reference oracle such that `0 < fractionalBlockSensitivityAt F (fun q : S ↦ O_Y q.1)`. Then there
exists an alternative oracle `O_N : Query → Bool` agreeing with `O_Y` outside `S` such that
`F (fun q : S ↦ O_N q.1) ≠ F (fun q : S ↦ O_Y q.1)` and
`|deterministicAcceptProb program O_Y - deterministicAcceptProb program O_N| ≤
  min 1 (m / fractionalBlockSensitivityAt F (fun q : S ↦ O_Y q.1))`. -/
theorem exists_flippedOracle_abs_acceptProb_sub_le
    {program : Cslib.ProbOracleComp (fun _ : Query ↦ Bool) Bool} {m : ℕ}
    (hm : program.IsQueryBounded m) (S : Finset Query)
    (F : (S → Bool) → Bool) (O_Y : Query → Bool)
    (hρ : 0 < fractionalBlockSensitivityAt F (fun q : S ↦ O_Y q.1)) :
    ∃ O_N : Query → Bool,
      (∀ q, q ∉ S → O_N q = O_Y q) ∧
      F (fun q : S ↦ O_N q.1) ≠ F (fun q : S ↦ O_Y q.1) ∧
      |deterministicAcceptProb program O_Y - deterministicAcceptProb program O_N| ≤
        min 1 ((m : ℝ) / fractionalBlockSensitivityAt F (fun q : S ↦ O_Y q.1)) := by
  classical
  let α : S → Bool := fun q ↦ O_Y q.1
  set ρ := fractionalBlockSensitivityAt F α
  obtain ⟨B₀, hB₀⟩ := fractionalBlockSensitivityAt_pos_iff.mp hρ
  let a : S → ℝ := fun q ↦ deterministicQueryProb program O_Y q.1
  have ha_nonneg : ∀ q : S, 0 ≤ a q := fun q ↦ deterministicQueryProb_nonneg program O_Y q.1
  have ha_sum_le : ∑ q : S, a q ≤ (m : ℝ) := by
    rw [Finset.sum_coe_sort S (fun q ↦ deterministicQueryProb program O_Y q)]
    exact sum_deterministicQueryProb_le hm O_Y S
  set Γ := ∑ q : S, a q
  have hΓ_nonneg : 0 ≤ Γ := Finset.sum_nonneg fun q _ ↦ ha_nonneg q
  have hlight : ∃ H : Finset S, H ∈ sensitiveCoordSets F α ∧ ∑ q ∈ H, a q ≤ (m : ℝ) / ρ := by
    by_cases hΓ : 0 < Γ
    · let p : S → ℝ := fun q ↦ a q / Γ
      have hp_nonneg : ∀ q : S, 0 ≤ p q := fun q ↦ div_nonneg (ha_nonneg q) hΓ.le
      have hp_sum : ∑ q : S, p q = 1 := by
        simp only [p, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hΓ.ne'
      obtain ⟨H, hH_mem, hH_mass⟩ := exists_sensitiveCoordSet_sum_le_inv hρ hp_nonneg hp_sum
      refine ⟨H, hH_mem, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hH_mass hΓ.le
      have hrewrite : Γ * (∑ q ∈ H, p q) = ∑ q ∈ H, a q := by
        simp only [p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ mul_div_cancel₀ _ hΓ.ne'
      rw [hrewrite, ← div_eq_mul_inv] at hmul
      exact hmul.trans (div_le_div_of_nonneg_right ha_sum_le hρ.le)
    · have hΓ0 : Γ = 0 := le_antisymm (le_of_not_gt hΓ) hΓ_nonneg
      have ha0 : ∀ q : S, a q = 0 := fun q ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ ha_nonneg q').mp hΓ0 q (Finset.mem_univ q)
      refine ⟨B₀, hB₀, ?_⟩
      simp only [ha0, Finset.sum_const_zero]
      positivity
  obtain ⟨H, hH_mem, hH_sum⟩ := hlight
  let H_raw : Finset Query := H.map (Function.Embedding.subtype (· ∈ S))
  let O_N : Query → Bool := flipOracleOn H_raw O_Y
  have hmem_raw : ∀ q : S, q.1 ∈ H_raw ↔ q ∈ H := by
    intro q
    simp [H_raw]
  have hflip_α : (fun q : S ↦ O_N q.1) = flipCoords H α := by
    ext q
    by_cases hq : q ∈ H
    · rw [flipCoords_apply_of_mem hq]
      exact flipOracleOn_apply_of_mem ((hmem_raw q).mpr hq)
    · rw [flipCoords_apply_of_notMem hq]
      exact flipOracleOn_apply_of_notMem (fun h ↦ hq ((hmem_raw q).mp h))
  refine ⟨O_N, ?_, ?_, le_min (abs_deterministicAcceptProb_sub_le_one program O_Y O_N) ?_⟩
  · intro q hqS
    refine flipOracleOn_apply_of_notMem fun h ↦ hqS ?_
    obtain ⟨q', _, rfl⟩ := Finset.mem_map.mp h
    exact q'.2
  · rw [hflip_α, (mem_sensitiveCoordSets.mp hH_mem).eval_flipCoords]
    change (!F α) ≠ F α
    cases F α <;> decide
  · have hcouple := abs_deterministicAcceptProb_sub_le_sum_queryProb program
      (O₁ := O_Y) (O₂ := O_N) (H := H_raw) (fun q hq ↦ flipOracleOn_apply_of_notMem hq)
    have hsum_eq : ∑ q ∈ H_raw, deterministicQueryProb program O_Y q = ∑ q ∈ H, a q := by
      simp [H_raw, a]
    exact hcouple.trans ((le_of_eq hsum_eq).trans hH_sum)

end DeterministicOracleSemantics

end QueryComplexity

end PaperLib
