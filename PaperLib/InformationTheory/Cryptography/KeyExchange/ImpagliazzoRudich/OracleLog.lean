module

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Positivity

/-!
# Random-Oracle Caches, Logged `ProbOracleComp` Executions, and Exact Factorization

This submodule provides the foundational random-oracle machinery for our Impagliazzo–Rudich (1989)
and Barak–Mahmoody (2009) formalization:

- `ROSpec`, `ROCache`, `roUniformOracle`, `roCacheDom`, `roAgreesCache`, `roLogQueries`,
  `roAgreesLog`, and `HasIntersection`.
- Exact agreement probabilities under `Cslib.RandomOracle.complete` and the disjoint-log product
  factorization `roAgreesLog_prod_factorization`.
- Chronological query logging (`roRunLog`), oracle-free intrinsic weights (`roIntrinsicWeight`),
  exact decomposition (`roRunLog_apply_eq_intrinsicWeight`), query-count bounds via
  `Cslib.ProbOracleComp.IsQueryBounded.length_transcript_le`, and eager/lazy equivalence via
  `Cslib.RandomOracle.uniform_interpret_prob_eq_lazy`.
- Finite bounded query logs (`BoundedLog`).

## References

- R. Impagliazzo and S. Rudich, *Limits on the provable consequences of one-way permutations*,
  STOC 1989, pp. 44–61, doi:10.1145/73007.73012, OpenAlex:W2004881597.
- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

/-! ### Random-oracle caches, logs, and intersection predicate -/

/-- Oracle specification for a random oracle `Query → Digest`. -/
abbrev ROSpec (Query Digest : Type) : OracleSpec Query :=
  fun _ => Digest

/-- Partial oracle table recording query-answer pairs known to an eavesdropper. -/
abbrev ROCache (Query Digest : Type) : Type :=
  Cslib.RandomOracle.Cache (ROSpec Query Digest)

/-- Per-coordinate uniform digest distribution for a random oracle. -/
@[expose] noncomputable def roUniformDist (Query Digest : Type) [Fintype Digest] [Nonempty Digest] :
    Query → PMF Digest :=
  Function.const Query (PMF.uniformOfFintype Digest)

/-- Uniform distribution over all functions `Query → Digest`. -/
@[expose] noncomputable def roUniformOracle (Query Digest : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    PMF (Query → Digest) :=
  PMF.uniformOfFintype (Query → Digest)

/-- Domain of a partial oracle cache `E`: queries whose answer is fixed in `E`. -/
@[expose] def roCacheDom {Query Digest : Type} [Fintype Query]
    (E : ROCache Query Digest) : Finset Query :=
  Finset.univ.filter fun x => (E x).isSome

/-- Oracle `H` agrees with partial table `E` on every fixed coordinate. -/
@[expose] def roAgreesCache {Query Digest : Type}
    (H : Query → Digest) (E : ROCache Query Digest) : Prop :=
  ∀ x d, E x = some d → H x = d

/-- Set of distinct queries recorded in a chronological query-answer log. -/
@[expose] def roLogQueries {Query Digest : Type} [DecidableEq Query]
    (L : List (Query × Digest)) : Finset Query :=
  (L.map Prod.fst).toFinset

/-- Oracle `H` agrees with every entry `(q, d)` in the query-answer log `L`. -/
@[expose] def roAgreesLog {Query Digest : Type}
    (H : Query → Digest) (L : List (Query × Digest)) : Prop :=
  ∀ entry ∈ L, H entry.1 = entry.2

/-- Alice and Bob share an intersection query that Eve has not learned. -/
@[expose] def HasIntersection {Query : Type} (Q_A Q_B Q_E : Finset Query) : Prop :=
  ∃ x, x ∈ Q_A ∧ x ∈ Q_B ∧ x ∉ Q_E

/-- Absence of an unseen intersection query is equivalent to `Q_A ∩ Q_B ⊆ Q_E`. -/
theorem not_hasIntersection_iff_inter_subset {Query : Type} [DecidableEq Query]
    (Q_A Q_B Q_E : Finset Query) :
    ¬ HasIntersection Q_A Q_B Q_E ↔ Q_A ∩ Q_B ⊆ Q_E := by
  simp only [HasIntersection, Finset.subset_iff, Finset.mem_inter, not_exists, not_and, not_not]
  exact ⟨fun h x ⟨ha, hb⟩ => h x ha hb, fun h x ha hb => h ⟨ha, hb⟩⟩

/-- Cardinality decomposition of `Q_A ∪ Q_B ∪ Q_E` when `Q_A ∩ Q_B ⊆ Q_E`. -/
theorem roCard_union_union_eq_of_inter_subset {Query : Type} [DecidableEq Query]
    {Q_A Q_B Q_E : Finset Query} (h : Q_A ∩ Q_B ⊆ Q_E) :
    (Q_A ∪ Q_B ∪ Q_E).card = Q_E.card + (Q_A \ Q_E).card + (Q_B \ Q_E).card := by
  have h1 : Q_A ∪ Q_B ∪ Q_E = Q_E ∪ (Q_A \ Q_E) ∪ (Q_B \ Q_E) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hd1 : Disjoint Q_E (Q_A \ Q_E) := Finset.disjoint_sdiff
  have hd2 : Disjoint (Q_E ∪ (Q_A \ Q_E)) (Q_B \ Q_E) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_sdiff.mp hx2 with ⟨hB, hnotE⟩
    rcases Finset.mem_union.mp hx1 with hE | hAs
    · exact hnotE hE
    · exact hnotE (h (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hAs).1, hB⟩))
  rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- Completing the empty cache yields the uniform random oracle `Query → Digest`. -/
theorem roComplete_empty_eq_uniform (Query Digest : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] :
    Cslib.RandomOracle.complete (roUniformDist Query Digest) (fun _ => none) =
      roUniformOracle Query Digest := by
  rw [Cslib.RandomOracle.complete_empty, roUniformOracle]
  exact Cslib.Probability.PMF.pi_uniformOfFintype

/-- Pointwise mass of `RandomOracle.complete` on a table `H` agreeing with `E`. -/
theorem roComplete_apply_eq {Query Digest : Type} [Fintype Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (H : Query → Digest) :
    open scoped Classical in
    Cslib.RandomOracle.complete (roUniformDist Query Digest) E H =
      if roAgreesCache H E then
        ((Fintype.card Digest : ℝ≥0∞) ^ (Fintype.card Query - (roCacheDom E).card))⁻¹
      else 0 := by
  classical
  rw [Cslib.RandomOracle.complete, Cslib.Probability.PMF.pi_apply]
  by_cases hA : roAgreesCache H E
  · simp only [hA, ↓reduceIte]
    have hsplit : (∏ q : Query, (E q).elim (roUniformDist Query Digest q) PMF.pure (H q)) =
        (∏ q ∈ roCacheDom E, (1 : ℝ≥0∞)) *
          ∏ q ∈ Finset.univ \ roCacheDom E, (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
      rw [← Finset.prod_sdiff (Finset.subset_univ (roCacheDom E)), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun q hq => ?_
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hq).2
        simp [hd, hA q d hd]
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hnone : E q = none := by
          simpa [roCacheDom] using (Finset.mem_sdiff.mp hq).2
        simp [hnone, roUniformDist, PMF.uniformOfFintype_apply]
    rw [hsplit, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ENNReal.inv_pow]
  · simp only [hA, ↓reduceIte]
    simp only [roAgreesCache, not_forall] at hA
    obtain ⟨q, d, hEq, hne⟩ := hA
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    simp [hEq, PMF.pure_apply, hne]

/-- Count of functions `H : Query → Digest` agreeing with a witness `val` on `S`. -/
private theorem card_agree_set {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [DecidableEq Digest] (S : Finset Query) (val : Query → Digest) :
    (Finset.univ.filter fun H : Query → Digest => ∀ x ∈ S, H x = val x).card =
      (Fintype.card Digest) ^ (Fintype.card Query - S.card) := by
  let rest := {x : Query // x ∉ S}
  have hcard : Fintype.card rest = Fintype.card Query - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← hcard, ← Fintype.card_fun]
  refine Finset.card_bij (fun H _ x => H x.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro H₁ h₁ H₂ h₂ hEq
    funext x
    by_cases hx : x ∈ S
    · exact ((Finset.mem_filter.mp h₁).2 x hx).trans ((Finset.mem_filter.mp h₂).2 x hx).symm
    · exact congrFun hEq ⟨x, hx⟩
  · intro f _
    refine ⟨fun x => if hx : x ∈ S then val x else f ⟨x, hx⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [hx]⟩
    · funext ⟨x, hx⟩
      simp [hx]

/-- Equivalence between agreeing on `S` and `E` versus agreeing on `S ∪ dom(E)`. -/
private theorem agrees_set_and_cache_iff {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    (E : ROCache Query Digest) (S : Finset Query) (H₀ H : Query → Digest)
    (hE : roAgreesCache H₀ E) :
    ((∀ x ∈ S, H x = H₀ x) ∧ roAgreesCache H E) ↔
      ∀ x ∈ S ∪ roCacheDom E, H x = H₀ x := by
  constructor
  · intro ⟨hS, hHE⟩ x hx
    rcases Finset.mem_union.mp hx with hxS | hxE
    · exact hS x hxS
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hxE).2
      exact (hHE x d hd).trans (hE x d hd).symm
  · intro hall
    refine ⟨fun x hx => hall x (Finset.mem_union_left _ hx), fun x d hd => ?_⟩
    have hxE : x ∈ roCacheDom E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hd]⟩
    exact (hall x (Finset.mem_union_right _ hxE)).trans (hE x d hd)

/-- Probability under `complete E` that `H` agrees with witness `H₀` on `S`. -/
theorem roComplete_agree_set_prob {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (S : Finset Query) (H₀ : Query → Digest)
    (hE : roAgreesCache H₀ E) :
    ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
      {H | ∀ x ∈ S, H x = H₀ x}).toReal =
        ((Fintype.card Digest : ℝ) ^ (S \ roCacheDom E).card)⁻¹ := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine (Finset.sum_congr rfl (g := fun H =>
      if ∀ x ∈ S ∪ roCacheDom E, H x = H₀ x then
        ((Fintype.card Digest : ℝ) ^ (Fintype.card Query - (roCacheDom E).card))⁻¹ else 0)
      fun H _ => ?_).trans ?_
  · rw [roComplete_apply_eq E H]
    simp only [Set.mem_ofPred_eq]
    have hiff := agrees_set_and_cache_iff E S H₀ H hE
    by_cases h1 : ∀ x ∈ S, H x = H₀ x
    · by_cases h2 : roAgreesCache H E
      · have h3 := hiff.mp ⟨h1, h2⟩
        simp only [eq_true h1, h2, eq_true h3, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_natCast]
      · have h3 : ¬ ∀ x ∈ S ∪ roCacheDom E, H x = H₀ x := fun h => h2 (hiff.mpr h).2
        simp only [eq_true h1, h2, eq_false h3, ↓reduceIte, ENNReal.toReal_zero]
    · have h3 : ¬ ∀ x ∈ S ∪ roCacheDom E, H x = H₀ x := fun h => h1 (hiff.mpr h).1
      simp only [eq_false h1, eq_false h3, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_agree_set (S ∪ roCacheDom E) H₀]
  have hpos : (0 : ℝ) < (Fintype.card Digest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (S ∪ roCacheDom E).card = (roCacheDom E).card + (S \ roCacheDom E).card := by
    rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hle : (S ∪ roCacheDom E).card ≤ Fintype.card Query := Finset.card_le_univ _
  have hexp : Fintype.card Query - (roCacheDom E).card =
      (Fintype.card Query - (S ∪ roCacheDom E).card) + (S \ roCacheDom E).card := by omega
  rw [hexp, pow_add, mul_inv, ← mul_assoc, Nat.cast_pow,
    mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]

/-- Probability under the uniform random oracle that `H` agrees with partial cache `E`. -/
theorem roAgreesCache_prob_toReal {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] (E : ROCache Query Digest) :
    ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal =
      ((Fintype.card Digest : ℝ) ^ (roCacheDom E).card)⁻¹ := by
  let d0 : Digest := Classical.choice inferInstance
  let H0 : Query → Digest := fun x => (E x).getD d0
  have hset : {H : Query → Digest | roAgreesCache H E} =
      {H | ∀ x ∈ roCacheDom E, H x = H0 x} := by
    ext H
    simp only [Set.mem_ofPred_eq, roAgreesCache, roCacheDom, Finset.mem_filter, Finset.mem_univ,
      true_and, H0]
    constructor
    · intro h x hx
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
      simp [hd, h x d hd]
    · intro h x d hd
      have := h x (by simp [hd])
      simpa [hd] using this
  rw [← roComplete_empty_eq_uniform, hset]
  have h := roComplete_agree_set_prob (fun _ => none) (roCacheDom E) H0 (fun _ _ h => by cases h)
  simpa [roCacheDom] using h

/-- Construct a joint witness oracle from consistent Alice and Bob witnesses when their query
intersection lies inside `dom(E)`. -/
private theorem exists_joint_witness {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    (E : ROCache Query Digest) (L_A L_B : List (Query × Digest))
    (hdisj : roLogQueries L_A ∩ roLogQueries L_B ⊆ roCacheDom E)
    (hA : ∃ H_A, roAgreesLog H_A L_A ∧ roAgreesCache H_A E)
    (hB : ∃ H_B, roAgreesLog H_B L_B ∧ roAgreesCache H_B E) :
    ∃ H0 : Query → Digest, roAgreesLog H0 L_A ∧ roAgreesLog H0 L_B ∧ roAgreesCache H0 E := by
  obtain ⟨H_A, hLA, hEA⟩ := hA
  obtain ⟨H_B, hLB, hEB⟩ := hB
  refine ⟨fun x => if x ∈ roLogQueries L_A then H_A x else H_B x, ?_, ?_, ?_⟩
  · intro e he
    have hx : e.1 ∈ roLogQueries L_A := List.mem_toFinset.mpr (List.mem_map_of_mem he)
    simp [hx, hLA e he]
  · intro e he
    by_cases hx : e.1 ∈ roLogQueries L_A
    · have hxB : e.1 ∈ roLogQueries L_B := List.mem_toFinset.mpr (List.mem_map_of_mem he)
      have hxE : e.1 ∈ roCacheDom E := hdisj (Finset.mem_inter.mpr ⟨hx, hxB⟩)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hxE).2
      simp [hx, hEA e.1 d hd, (hEB e.1 d hd).symm.trans (hLB e he)]
    · simp [hx, hLB e he]
  · intro x d hx
    by_cases h : x ∈ roLogQueries L_A <;> simp [h, hEA x d hx, hEB x d hx]

/-- When a witness `H0` agrees with a log `L`, agreeing with `L` equals agreeing with `H0` on
`roLogQueries L`. -/
private theorem agreesLog_eq_agrees_on_queries {Query Digest : Type} [DecidableEq Query]
    (H0 : Query → Digest) (L : List (Query × Digest)) (hL : roAgreesLog H0 L) :
    {H : Query → Digest | roAgreesLog H L} = {H | ∀ x ∈ roLogQueries L, H x = H0 x} := by
  ext H
  simp only [Set.mem_ofPred_eq, roAgreesLog, roLogQueries, List.mem_toFinset, List.mem_map]
  exact ⟨fun h x ⟨e, he, hxe⟩ => hxe ▸ (h e he).trans (hL e he).symm,
    fun h e he => (h e.1 ⟨e, he, rfl⟩).trans (hL e he)⟩

/-- Exact random-oracle factorization for two query logs whose intersection lies inside `dom(E)`. -/
theorem roAgreesLog_prod_factorization {Query Digest : Type} [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (L_A L_B : List (Query × Digest))
    (hdisj : roLogQueries L_A ∩ roLogQueries L_B ⊆ roCacheDom E) :
    ((roUniformOracle Query Digest).toOuterMeasure
        {H | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧ roAgreesCache H E}).toReal =
      ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal *
        ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
          {H | roAgreesLog H L_A}).toReal *
        ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
          {H | roAgreesLog H L_B}).toReal := by
  by_cases hA : ∃ H_A, roAgreesLog H_A L_A ∧ roAgreesCache H_A E
  · by_cases hB : ∃ H_B, roAgreesLog H_B L_B ∧ roAgreesCache H_B E
    · obtain ⟨H0, hH0_A, hH0_B, hH0_E⟩ := exists_joint_witness E L_A L_B hdisj hA hB
      have hEqA := agreesLog_eq_agrees_on_queries H0 L_A hH0_A
      have hEqB := agreesLog_eq_agrees_on_queries H0 L_B hH0_B
      have hEqAll : {H : Query → Digest | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧
            roAgreesCache H E} =
          {H | ∀ x ∈ roLogQueries L_A ∪ roLogQueries L_B ∪ roCacheDom E, H x = H0 x} := by
        ext H
        have hU := agrees_set_and_cache_iff E (roLogQueries L_A ∪ roLogQueries L_B) H0 H hH0_E
        have hAB : (roAgreesLog H L_A ∧ roAgreesLog H L_B) ↔
            ∀ x ∈ roLogQueries L_A ∪ roLogQueries L_B, H x = H0 x := by
          simp only [Set.ext_iff, Set.mem_ofPred_eq] at hEqA hEqB
          rw [hEqA H, hEqB H]
          simp [Finset.mem_union, or_imp, forall_and]
        simpa only [Set.mem_ofPred_eq, and_assoc] using (and_congr_left' hAB).trans hU
      rw [hEqAll, hEqA, hEqB, ← roComplete_empty_eq_uniform,
        roComplete_agree_set_prob (fun _ => none) _ H0 (fun _ _ h => by cases h),
        roComplete_empty_eq_uniform, roAgreesCache_prob_toReal E,
        roComplete_agree_set_prob E _ H0 hH0_E, roComplete_agree_set_prob E _ H0 hH0_E]
      have hempty : roCacheDom (fun _ : Query => (none : Option Digest)) = ∅ := by
        ext x; simp [roCacheDom]
      rw [hempty, Finset.sdiff_empty, roCard_union_union_eq_of_inter_subset hdisj,
        pow_add, pow_add, mul_inv, mul_inv]
    · have h0L : (roUniformOracle Query Digest).toOuterMeasure
          {H | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧ roAgreesCache H E} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro H _ hH; exact hB ⟨H, hH.2.1, hH.2.2⟩
      have h0B : (Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
          {H | roAgreesLog H L_B} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro H hsupp hH
        exact hB ⟨H, hH, fun x d hd =>
          Cslib.RandomOracle.complete_agrees (roUniformDist Query Digest) E H hsupp x d hd⟩
      simp [h0L, h0B]
  · have h0L : (roUniformOracle Query Digest).toOuterMeasure
        {H | roAgreesLog H L_A ∧ roAgreesLog H L_B ∧ roAgreesCache H E} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro H _ hH; exact hA ⟨H, hH.1, hH.2.2⟩
    have h0A : (Cslib.RandomOracle.complete (roUniformDist Query Digest) E).toOuterMeasure
        {H | roAgreesLog H L_A} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro H hsupp hH
      exact hA ⟨H, hH, fun x d hd =>
        Cslib.RandomOracle.complete_agrees (roUniformDist Query Digest) E H hsupp x d hd⟩
    simp [h0L, h0A]

/-! ### Logged `ProbOracleComp` execution and oracle-free intrinsic weights -/

/-- Chronological logging handler against a fixed oracle `H`. -/
@[expose] noncomputable def roLogHandler {Query Digest : Type} (H : Query → Digest) :
    (q : Query) → StateT (List (Query × Digest)) PMF Digest :=
  fun q log => PMF.pure (H q, log ++ [(q, H q)])

/-- Execute a `ProbOracleComp` against `H`, returning its output and chronological query log. -/
@[expose] noncomputable def roRunLog {Query Digest α : Type} (H : Query → Digest)
    (prog : ProbOracleComp (ROSpec Query Digest) α) : PMF (α × List (Query × Digest)) :=
  ProbOracleComp.runWith (roLogHandler H) prog []

/-- Prepending an existing log prefix commutes with `roLogHandler`. -/
private theorem roRunLog_append {Query Digest α : Type} (H : Query → Digest)
    (prog : ProbOracleComp (ROSpec Query Digest) α) (pref : List (Query × Digest)) :
    ProbOracleComp.runWith (roLogHandler H) prog pref =
      (roRunLog H prog).map fun p => (p.1, pref ++ p.2) := by
  have h := ProbOracleComp.runWith_map_state (roLogHandler H) (roLogHandler H) (pref ++ ·)
    (fun q s => by simp [roLogHandler, List.append_assoc]) prog []
  simpa only [roRunLog, List.append_nil] using h.symm

/-- Intrinsic (oracle-free) coin-probability weight for `prog` to yield output `a` on query log
`tr` when oracle queries are answered sequentially from `tr`. -/
@[expose] noncomputable def roIntrinsicWeight {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α] :
    ProbOracleComp (ROSpec Query Digest) α → α → List (Query × Digest) → ℝ≥0∞
  | .pure b, a, tr => if a = b ∧ tr = [] then 1 else 0
  | .liftBind (.inl n) cont, a, tr =>
      (n + 1 : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), roIntrinsicWeight (cont i) a tr
  | .liftBind (.inr q) cont, a, tr =>
      match tr with
      | (q', d) :: rest => if q' = q then roIntrinsicWeight (cont d) a rest else 0
      | [] => 0

/-- Simplification of `roIntrinsicWeight` on `pure`. -/
private theorem roIntrinsicWeight_pure {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (b a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight (Query := Query) (Digest := Digest) (pure b) a tr =
      if a = b ∧ tr = [] then 1 else 0 := rfl

/-- Simplification of `roIntrinsicWeight` on a private uniform draw. -/
private theorem roIntrinsicWeight_sample_bind {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α)
    (a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) a tr =
      (n + 1 : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), roIntrinsicWeight (cont i) a tr := by
  rw [ProbOracleComp.sample_unifFin]
  rfl

/-- Simplification of `roIntrinsicWeight` on an external oracle query. -/
private theorem roIntrinsicWeight_query_bind {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (q : Query) (cont : Digest → ProbOracleComp (ROSpec Query Digest) α)
    (a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight (ProbOracleComp.query q >>= cont) a tr =
      match tr with
      | (q', d) :: rest => if q' = q then roIntrinsicWeight (cont d) a rest else 0
      | [] => 0 := by
  have h : (ProbOracleComp.query q >>= cont) =
      (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp (ROSpec Query Digest) α) := by
    simp [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind]
  rw [h]
  cases tr <;> rfl

/-- Query-step case of `roRunLog_apply_eq_intrinsicWeight`. -/
private theorem roRunLog_query_bind_apply {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (H : Query → Digest) (q : Query) (cont : Digest → ProbOracleComp (ROSpec Query Digest) α)
    (a : α)
    (ih : ∀ d tr,
      open scoped Classical in
      roRunLog H (cont d) (a, tr) =
        if roAgreesLog H tr then roIntrinsicWeight (cont d) a tr else 0)
    (tr : List (Query × Digest)) :
    open scoped Classical in
    roRunLog H (ProbOracleComp.query q >>= cont) (a, tr) =
      if roAgreesLog H tr then
        roIntrinsicWeight (ProbOracleComp.query q >>= cont) a tr
      else 0 := by
  classical
  have hstep : roRunLog H (ProbOracleComp.query q >>= cont) =
      (roRunLog H (cont (H q))).map fun p => (p.1, (q, H q) :: p.2) := by
    rw [roRunLog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, roLogHandler,
      PMF.pure_bind, List.nil_append, roRunLog_append]
    rfl
  rw [hstep, PMF.map_apply, roIntrinsicWeight_query_bind]
  cases tr with
  | nil => simp
  | cons hd rest =>
    rcases hd with ⟨q', d⟩
    by_cases hq : q' = q
    · subst hq
      by_cases hdH : H q' = d
      · subst hdH
        have htsum : (∑' p : α × List (Query × Digest),
            if (a, (q', H q') :: rest) = (p.1, (q', H q') :: p.2) then
              roRunLog H (cont (H q')) p else 0) = roRunLog H (cont (H q')) (a, rest) := by
          rw [tsum_eq_single (a, rest)]
          · simp
          · rintro ⟨a', r'⟩ hne
            simp only [Prod.mk.injEq, List.cons.injEq, true_and, ite_eq_right_iff]
            intro ⟨h1, h2⟩
            exact absurd (Prod.ext h1.symm h2.symm) hne
        have hag : roAgreesLog H ((q', H q') :: rest) ↔ roAgreesLog H rest := by
          simp [roAgreesLog]
        convert htsum.trans (ih (H q') rest) using 0
        simp [hag]
      · have hag : ¬ roAgreesLog H ((q', d) :: rest) := fun h =>
          hdH (h (q', d) (List.mem_cons_self ..))
        rw [tsum_eq_zero_iff.mpr (fun p => by simp [Ne.symm hdH])]
        simp [hag]
    · rw [tsum_eq_zero_iff.mpr (fun p => by simp [hq])]
      simp [hq]

/-- Exact factorization of `roRunLog H prog` into the oracle-consistency indicator and the
oracle-independent `roIntrinsicWeight`. -/
theorem roRunLog_apply_eq_intrinsicWeight {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (H : Query → Digest) (prog : ProbOracleComp (ROSpec Query Digest) α)
    (a : α) (tr : List (Query × Digest)) :
    open scoped Classical in
    roRunLog H prog (a, tr) =
      if roAgreesLog H tr then roIntrinsicWeight prog a tr else 0 := by
  classical
  induction prog using ProbOracleComp.induction generalizing tr with
  | pure b =>
    rw [roRunLog, ProbOracleComp.runWith_pure, PMF.pure_apply, roIntrinsicWeight_pure]
    by_cases h : a = b ∧ tr = []
    · rcases h with ⟨rfl, rfl⟩; simp [roAgreesLog]
    · simp only [Prod.mk.injEq, h, ↓reduceIte]
      split_ifs <;> rfl
  | sample_bind n cont ih =>
    rw [roRunLog, ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin, PMF.bind_apply,
      tsum_fintype, roIntrinsicWeight_sample_bind]
    simp_rw [show ∀ i, ProbOracleComp.runWith (roLogHandler H) (cont i) [] = roRunLog H (cont i)
      from fun _ => rfl, ih, PMF.uniformOfFintype_apply, Fintype.card_fin]
    by_cases hag : roAgreesLog H tr
    · simp only [hag, ↓reduceIte, Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    · simp [hag]
  | query_bind q cont ih =>
    exact roRunLog_query_bind_apply H q cont a ih tr

/-- Intrinsic weights are bounded by `1`. -/
theorem roIntrinsicWeight_le_one {Query Digest α : Type}
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq α]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (a : α) (tr : List (Query × Digest)) :
    roIntrinsicWeight prog a tr ≤ 1 := by
  induction prog using ProbOracleComp.induction generalizing tr with
  | pure b =>
    rw [roIntrinsicWeight_pure]
    split_ifs
    · exact le_rfl
    · exact zero_le
  | sample_bind n cont ih =>
    rw [roIntrinsicWeight_sample_bind]
    calc (n + 1 : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), roIntrinsicWeight (cont i) a tr
        ≤ (n + 1 : ℝ≥0∞)⁻¹ * ∑ _i : Fin (n + 1), (1 : ℝ≥0∞) := by
          gcongr with i _; exact ih i tr
      _ = (n + 1 : ℝ≥0∞)⁻¹ * (n + 1 : ℝ≥0∞) := by simp
      _ = 1 := ENNReal.inv_mul_cancel (by positivity) (by simp)
  | query_bind q cont ih =>
    rw [roIntrinsicWeight_query_bind]
    cases tr with
    | nil => exact zero_le
    | cons hd rest =>
      rcases hd with ⟨q', d⟩
      dsimp only
      split_ifs
      · exact ih d rest
      · exact zero_le

/-- Every supported run of a `k`-query-bounded program logs at most `k` queries. -/
theorem roRunLog_length_le_of_isQueryBounded {Query Digest α : Type}
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α} {k : ℕ}
    (hb : prog.IsQueryBounded k) {a : α} {tr : List (Query × Digest)}
    (hmem : (a, tr) ∈ (roRunLog H prog).support) : tr.length ≤ k := by
  let eager : (q : Query) → StateT PUnit PMF Digest := fun q _ => PMF.pure (H q, PUnit.unit)
  have hrel : (ProbOracleComp.runWith (OracleComp.withTranscript eager) prog (PUnit.unit, [])).map
      (fun x => (x.1, x.2.2.reverse.map fun e => (e.1, e.2))) = roRunLog H prog := by
    have hmap := ProbOracleComp.runWith_map_state (OracleComp.withTranscript eager) (roLogHandler H)
      (fun s => s.2.reverse.map fun e => (e.1, e.2))
      (fun q s => by simp [OracleComp.withTranscript, eager, roLogHandler]) prog (PUnit.unit, [])
    simpa [roRunLog] using hmap
  rw [← hrel, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨a', u', raw⟩, hraw, heq⟩ := hmem
  have htr : tr = raw.reverse.map fun e => (e.1, e.2) := (Prod.mk.inj heq).2.symm
  rw [htr, List.length_map, List.length_reverse]
  exact hb.length_transcript_le eager hraw

/-- Forgetting the query log and averaging over a uniform random oracle matches `RandomOracle`
lazy evaluation (`uniform_interpret_prob_eq_lazy`). -/
theorem roRunLog_uniform_eq_lazy {Query Digest α : Type}
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (roUniformOracle Query Digest).bind (fun H => (roRunLog H prog).map Prod.fst) =
      (ProbOracleComp.runWith
        (Cslib.RandomOracle.answer (roUniformDist Query Digest)) prog (fun _ => none)).map
          Prod.fst := by
  have hf (H : Query → Digest) : (roRunLog H prog).map Prod.fst =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (H q))) prog := by
    have hmap := ProbOracleComp.runWith_map_state (roLogHandler H)
      (fun q (s : PUnit) => (PMF.pure (H q)).map (·, s)) (fun _ => PUnit.unit)
      (fun q _ => by simp [roLogHandler]) prog []
    have h1 := congrArg (PMF.map Prod.fst) hmap
    simp only [PMF.map_comp, Function.comp_def] at h1
    change (roRunLog H prog).map Prod.fst = _ at h1
    rw [h1, ProbOracleComp.runWith_memoryless, PMF.map_comp, OracleComp.evalWith_eq_interpret]
    exact PMF.map_id _
  simp_rw [hf]
  unfold roUniformOracle roUniformDist Function.const
  simpa only [PMF.monad_bind_eq_bind] using
    Cslib.RandomOracle.uniform_interpret_prob_eq_lazy (Response := ROSpec Query Digest) prog

/-! ### Bounded query-answer logs (finite carriers) -/

/-- Query-answer log of length at most `b`. -/
structure BoundedLog (Query Digest : Type) (b : ℕ) where
  /-- Chronological query-answer entries. -/
  entries : List (Query × Digest)
  /-- Length bound on the log. -/
  length_le : entries.length ≤ b
  deriving DecidableEq

/-- Equivalence between `BoundedLog Query Digest b` and `(k : Fin (b + 1)) × (Fin k → Q × D)`. -/
@[expose] def boundedLogEquiv (Query Digest : Type) (b : ℕ) :
    BoundedLog Query Digest b ≃ (k : Fin (b + 1)) × (Fin k.1 → Query × Digest) where
  toFun L := ⟨⟨L.entries.length, Nat.lt_succ_of_le L.length_le⟩, fun i => L.entries.get i⟩
  invFun p := ⟨List.ofFn p.2, by rw [List.length_ofFn]; exact Nat.le_of_lt_succ p.1.2⟩
  left_inv L := by
    cases L with
    | mk entries hle =>
      simp only [BoundedLog.mk.injEq]
      exact List.ofFn_get entries
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, f⟩
    have hlen : (List.ofFn f).length = k := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_
    exact Function.hfunext (congrArg Fin hlen) fun i j hij => by
      have hij' : i.1 = j.1 := (Fin.heq_ext_iff hlen).mp hij
      have hget : (List.ofFn f).get i = f j := by
        rw [List.get_eq_getElem, List.getElem_ofFn]
        exact congrArg f (Fin.ext hij')
      exact heq_of_eq hget

instance instFintypeBoundedLog (Query Digest : Type) (b : ℕ) [Fintype Query] [Fintype Digest] :
    Fintype (BoundedLog Query Digest b) :=
  Fintype.ofEquiv _ (boundedLogEquiv Query Digest b).symm

/-- Empty bounded log. -/
@[expose] def BoundedLog.nil {Query Digest : Type} {b : ℕ} : BoundedLog Query Digest b :=
  ⟨[], Nat.zero_le b⟩

end PaperLib.InformationTheory.Cryptography.KeyExchange
