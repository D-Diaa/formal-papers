module

public import PaperLib.Computability.QueryComplexity.Learning.LanguageGeneration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Membership-Decision Generation, Critical-Index Density, and Noisy Closure Dimension

Foundational constructions and theorems in language generation in the limit and noisy sample
complexity, proved under standard Lean axioms:

- the Kleinberg--Mullainathan membership-decision element-based and set-based generators
  (Kleinberg and Mullainathan 2024);
- the Kleinberg--Mullainathan critical-index set-based lower-density generator under pairwise
  finite-difference lower-density bounds (Kleinberg and Mullainathan 2024);
- the Kleinberg--Wei $\lfloor\sqrt{n}\rfloor$-fallback set-based and element-based generators
  achieving generation in the limit under arbitrary omissions and element-based upper density $1/2$
  under noiseless enumerations (Kleinberg and Wei 2025); and
- the Raman--Raman--Tewari noisy version space, noisy closure, maximum finite intersection
  cardinality, noisy closure dimension bound, and parity-family sharpness results
  (Raman, Raman, and Tewari 2025).

## Main definitions

- `PaperLib.LanguageIdentification.isQueryConsistent`,
  `PaperLib.LanguageIdentification.firstQueryFresh`,
  `PaperLib.LanguageIdentification.isQueryEndorsed`,
  `PaperLib.LanguageIdentification.kmSelectedIndex`,
  `PaperLib.LanguageIdentification.kmMembershipElementGenerator`,
  `PaperLib.LanguageIdentification.kmMembershipSetGenerator`: Kleinberg--Mullainathan
  membership-decision generator machinery.
- `PaperLib.LanguageIdentification.kmConsistentIndices`,
  `PaperLib.LanguageIdentification.HasPairwiseFiniteDiffLowerDensity`,
  `PaperLib.LanguageIdentification.kmCriticalIndices`,
  `PaperLib.LanguageIdentification.kmCriticalSetGenerator`: critical-index consistent sets,
  pairwise finite-difference lower-density condition, and critical-index set generator.
- `PaperLib.LanguageIdentification.sqrtFallBackStableIndices`,
  `PaperLib.LanguageIdentification.sqrtFallBackSetGenerator`,
  `PaperLib.LanguageIdentification.sqrtFallBackElementGenerator`: Kleinberg--Wei
  $\lfloor\sqrt{n}\rfloor$-fallback stable index sets and generators.
- `PaperLib.LanguageIdentification.noisyVersionSpace`,
  `PaperLib.LanguageIdentification.noisyClosure`,
  `PaperLib.LanguageIdentification.maxFiniteIntersectionCard`,
  `PaperLib.LanguageIdentification.noisyClosureDimSet`,
  `PaperLib.LanguageIdentification.noisyClosureDim`: noisy version space, noisy closure,
  maximum finite intersection cardinality, and noisy closure dimension.

## Main results

- `PaperLib.LanguageIdentification.generatesInLimitElement_kmMembershipElementGenerator`,
  `PaperLib.LanguageIdentification.generatesInLimitSet_kmMembershipSetGenerator`: generation in
  the limit from any language family with a Boolean membership decision map.
- `PaperLib.LanguageIdentification.achievesSetLowerDensity_kmCriticalSetGenerator`,
  `PaperLib.LanguageIdentification.achievesSetLowerDensity_one_kmCriticalSetGenerator_ici`:
  achievement of set-based lower density $c$ under `HasPairwiseFiniteDiffLowerDensity c ℒ`.
- `PaperLib.LanguageIdentification.generatesInLimitSetUnder_arbitraryOmission_sqrtFallBack`,
  `PaperLib.LanguageIdentification.generatesInLimitElementUnder_arbitraryOmission_sqrtFallBack`,
  `PaperLib.LanguageIdentification.achievesElementUpperDensity_sqrtFallBackElementGenerator`:
  generation in the limit under arbitrary omissions and noiseless element-based upper density
  $1 / 2$.
- `PaperLib.LanguageIdentification.noisyClosureDim_le`,
  `PaperLib.LanguageIdentification.infinite_noisyClosure_of_noisyClosureDim_lt`,
  `PaperLib.LanguageIdentification.noisyClosureDim_mono`: noisy closure dimension upper bound
  $\mathrm{NC}_n(\mathcal{L}) \le n \cdot |\iota| + d^\star(\mathcal{L})$, infinity of the noisy
  closure above the dimension threshold, and monotonicity in the noise budget.
- `PaperLib.LanguageIdentification.noisyClosureDim_fin_two_even_odd`,
  `PaperLib.LanguageIdentification.infinite_noisyClosure_fin_two_even_odd`: exact tightness of the
  noisy closure dimension bound on the two-language parity family.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.
* [R. I. Soare, *Recursively Enumerable Sets and Degrees*][soare1987] (1987), Springer-Verlag,
  Berlin, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7, MR882921.
* [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989] (1989), Studies in Logic and the Foundations of Mathematics 125,
  doi:10.2307/2274492, ISBN 9780444872951.
* E. M. Gold, *Language identification in the limit*, Information and Control **10** (1967), no. 5,
  447–474.
* D. Angluin, *Inductive inference of formal languages from positive data*, Information and Control
  **45** (1980), no. 2, 117–135.
* J. Kleinberg and S. Mullainathan, *Language Generation in the Limit*, Advances in Neural
  Information Processing Systems **37** (2024).
* J. Kleinberg and F. Wei, *Density Measures for Language Generation* (2025).
* A. Raman, V. Raman, and A. Tewari, *Generation from Noisy Examples* (2025).

## Tags

language generation in the limit, membership query, lower density, upper density,
noisy closure dimension
-/

public section

namespace PaperLib.LanguageIdentification

section MembershipDecisionGenerator

open Finset

variable {U ι : Type*}

/-- Boolean test checking whether index `i` accepts all observed elements in `hist` under the
Boolean query map `O : ι → U → Bool`. -/
def isQueryConsistent (O : ι → U → Bool) (hist : List U) (i : ι) : Bool :=
  hist.all (fun u ↦ O i u)

/-- Definitional equation for `isQueryConsistent`. -/
lemma isQueryConsistent_def (O : ι → U → Bool) (hist : List U) (i : ι) :
    isQueryConsistent O hist i = hist.all (fun u ↦ O i u) := by rfl

/-- Every index is query-consistent with the empty history `[]`. -/
@[simp, grind =] lemma isQueryConsistent_nil (O : ι → U → Bool) (i : ι) :
    isQueryConsistent O [] i = true := by rfl

/-- Step equation for `isQueryConsistent` on cons lists `u :: hist`. -/
@[simp, grind =] lemma isQueryConsistent_cons (O : ι → U → Bool) (u : U) (hist : List U)
    (i : ι) :
    isQueryConsistent O (u :: hist) i = (O i u && isQueryConsistent O hist i) := by rfl

/-- Concatenation law for `isQueryConsistent` on `hist₁ ++ hist₂`. -/
@[simp, grind =] lemma isQueryConsistent_append (O : ι → U → Bool) (hist₁ hist₂ : List U)
    (i : ι) :
    isQueryConsistent O (hist₁ ++ hist₂) i =
      (isQueryConsistent O hist₁ i && isQueryConsistent O hist₂ i) := by
  simp [isQueryConsistent, List.all_append]

/-- An index `i` is query-consistent with `hist` under `O` if and only if `O i u = true` for every
`u ∈ hist`. -/
theorem isQueryConsistent_eq_true_iff {O : ι → U → Bool} {hist : List U} {i : ι} :
    isQueryConsistent O hist i = true ↔ ∀ u ∈ hist, O i u = true :=
  List.all_eq_true

/-- Under a Boolean query map `O` deciding membership for `ℒ`, index `i` is query-consistent with
the ordered prefix `seqPrefix x (n + 1)` if and only if `enumPrefixSet x (n + 1) ⊆ ℒ i`. -/
theorem isQueryConsistent_seqPrefix_iff {O : ι → U → Bool} {ℒ : ι → Set U}
    [DecidesMembership O ℒ] (x : ℕ → U) (n : ℕ) (i : ι) :
    isQueryConsistent O (seqPrefix x (n + 1)) i = true ↔ enumPrefixSet x (n + 1) ⊆ ℒ i :=
  isQueryConsistent_eq_true_iff.trans ⟨fun h u hu ↦
    (DecidesMembership.decide_eq_true_iff i u).mp (h u (mem_enumPrefixSet_iff_mem_seqPrefix.mp hu)),
    fun h u hu ↦ (DecidesMembership.decide_eq_true_iff i u).mpr
      (h (mem_enumPrefixSet_iff_mem_seqPrefix.mpr hu))⟩

/-- Least natural number outside `hist ∪ prev` accepted by `O i ·`, or the least natural number
outside `hist ∪ prev` when none is accepted. -/
noncomputable def firstQueryFresh (O : ι → ℕ → Bool) (hist prev : List ℕ) (i : ι) : ℕ := by
  classical exact (if ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}).Nonempty then
    sInf {w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}
  else sInf {w : ℕ | w ∉ hist ∧ w ∉ prev})

/-- Definitional equation for `firstQueryFresh` under an explicit decidability instance. -/
lemma firstQueryFresh_def (O : ι → ℕ → Bool) (hist prev : List ℕ) (i : ι)
    [Decidable ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}.Nonempty)] :
    firstQueryFresh O hist prev i =
      if ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}.Nonempty) then
        sInf {w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}
      else sInf {w : ℕ | w ∉ hist ∧ w ∉ prev} := by
  dsimp [firstQueryFresh]; congr

/-- When `{w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}` is non-empty, `firstQueryFresh` selects
its least element. -/
theorem firstQueryFresh_eq_sInf_of_nonempty {O : ι → ℕ → Bool} {hist prev : List ℕ} {i : ι}
    (hne : ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}).Nonempty) :
    firstQueryFresh O hist prev i = sInf {w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev} := by
  simp only [firstQueryFresh, hne, ↓reduceIte]

/-- When no natural number outside `hist ∪ prev` is accepted by `O i ·`, `firstQueryFresh` falls
back to the least natural number outside `hist ∪ prev`. -/
theorem firstQueryFresh_eq_sInf_of_not_nonempty {O : ι → ℕ → Bool} {hist prev : List ℕ} {i : ι}
    (hemp : ¬ ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}).Nonempty) :
    firstQueryFresh O hist prev i = sInf {w : ℕ | w ∉ hist ∧ w ∉ prev} := by
  simp only [firstQueryFresh, hemp, ↓reduceIte]

/-- The candidate chosen by `firstQueryFresh` always avoids the observed history `hist`. -/
@[simp] theorem firstQueryFresh_notMem_hist (O : ι → ℕ → Bool) (hist prev : List ℕ) (i : ι) :
    firstQueryFresh O hist prev i ∉ hist := by
  by_cases hne : ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}).Nonempty
  · exact firstQueryFresh_eq_sInf_of_nonempty hne ▸ (Nat.sInf_mem hne).2.1
  · exact firstQueryFresh_eq_sInf_of_not_nonempty hne ▸
      (Nat.sInf_mem (infinite_not_mem_lists hist prev).nonempty).1

/-- The candidate chosen by `firstQueryFresh` always avoids the prior outputs `prev`. -/
@[simp] theorem firstQueryFresh_notMem_prev (O : ι → ℕ → Bool) (hist prev : List ℕ) (i : ι) :
    firstQueryFresh O hist prev i ∉ prev := by
  by_cases hne : ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}).Nonempty
  · exact firstQueryFresh_eq_sInf_of_nonempty hne ▸ (Nat.sInf_mem hne).2.2
  · exact firstQueryFresh_eq_sInf_of_not_nonempty hne ▸
      (Nat.sInf_mem (infinite_not_mem_lists hist prev).nonempty).2

/-- When `{w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}` is non-empty, `firstQueryFresh` is
accepted by `O i ·`. -/
theorem firstQueryFresh_accept_of_nonempty {O : ι → ℕ → Bool} {hist prev : List ℕ} {i : ι}
    (hne : ({w : ℕ | O i w = true ∧ w ∉ hist ∧ w ∉ prev}).Nonempty) :
    O i (firstQueryFresh O hist prev i) = true :=
  firstQueryFresh_eq_sInf_of_nonempty hne ▸ (Nat.sInf_mem hne).1

/-- Any element `w ∉ hist ∪ prev` accepted by `O i ·` bounds `firstQueryFresh O hist prev i` from
above. -/
theorem firstQueryFresh_le_of_accept {O : ι → ℕ → Bool} {hist prev : List ℕ} {i : ι} {w : ℕ}
    (hO : O i w = true) (hhist : w ∉ hist) (hprev : w ∉ prev) :
    firstQueryFresh O hist prev i ≤ w :=
  firstQueryFresh_eq_sInf_of_nonempty ⟨w, hO, hhist, hprev⟩ ▸ Nat.sInf_le ⟨hO, hhist, hprev⟩

/-- Boolean test checking whether `i : ℕ` is query-consistent with `hist` and endorsed by every
query-consistent index `j ≤ i` on `firstQueryFresh`. -/
noncomputable def isQueryEndorsed (O : ℕ → ℕ → Bool) (hist prev : List ℕ) (i : ℕ) : Bool :=
  isQueryConsistent O hist i && (List.range (i + 1)).all (fun j ↦ !isQueryConsistent O hist j ||
    O j (firstQueryFresh O hist prev i))

/-- Definitional equation for `isQueryEndorsed`. -/
lemma isQueryEndorsed_def (O : ℕ → ℕ → Bool) (hist prev : List ℕ) (i : ℕ) :
    isQueryEndorsed O hist prev i = (isQueryConsistent O hist i &&
      (List.range (i + 1)).all (fun j ↦ !isQueryConsistent O hist j ||
        O j (firstQueryFresh O hist prev i))) := by rfl

/-- An index `i : ℕ` is query-endorsed at `(hist, prev)` if and only if `i` is query-consistent
with `hist` and every query-consistent index `j ≤ i` accepts `firstQueryFresh O hist prev i`. -/
theorem isQueryEndorsed_eq_true_iff {O : ℕ → ℕ → Bool} {hist prev : List ℕ} {i : ℕ} :
    isQueryEndorsed O hist prev i = true ↔ isQueryConsistent O hist i = true ∧
      ∀ j ≤ i, isQueryConsistent O hist j = true →
        O j (firstQueryFresh O hist prev i) = true := by
  simp only [isQueryEndorsed, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.or_eq_true, Bool.not_eq_true']
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  cases isQueryConsistent O hist j <;> simp

/-- A query-endorsed index is query-consistent with `hist`. -/
theorem isQueryConsistent_of_isQueryEndorsed {O : ℕ → ℕ → Bool} {hist prev : List ℕ} {i : ℕ}
    (h : isQueryEndorsed O hist prev i = true) : isQueryConsistent O hist i = true :=
  (isQueryEndorsed_eq_true_iff.mp h).1

/-- Any query-consistent index `j ≤ i` accepts the fresh candidate chosen by an endorsed index
`i`. -/
theorem isQueryEndorsed_accept_of_le {O : ℕ → ℕ → Bool} {hist prev : List ℕ} {i j : ℕ}
    (h : isQueryEndorsed O hist prev i = true) (hji : j ≤ i)
    (hj : isQueryConsistent O hist j = true) : O j (firstQueryFresh O hist prev i) = true :=
  (isQueryEndorsed_eq_true_iff.mp h).2 j hji hj

/-- Largest query-endorsed index strictly below `hist.length`, defaulting to `0`. -/
noncomputable def kmSelectedIndex (O : ℕ → ℕ → Bool) (hist prev : List ℕ) : ℕ :=
  ((List.range hist.length).filter (fun i ↦ isQueryEndorsed O hist prev i)).getLastD 0

/-- Definitional equation for `kmSelectedIndex`. -/
lemma kmSelectedIndex_def (O : ℕ → ℕ → Bool) :
    kmSelectedIndex O = fun hist prev ↦
      ((List.range hist.length).filter (fun i ↦ isQueryEndorsed O hist prev i)).getLastD 0 := by
  rfl

/-- Evaluation of `kmSelectedIndex O hist prev`. -/
lemma kmSelectedIndex_apply (O : ℕ → ℕ → Bool) (hist prev : List ℕ) :
    kmSelectedIndex O hist prev =
      ((List.range hist.length).filter (fun i ↦ isQueryEndorsed O hist prev i)).getLastD 0 := by
  rfl

/-- On the empty history `[]`, `kmSelectedIndex O [] prev` defaults to `0`. -/
@[simp, grind =] lemma kmSelectedIndex_nil (O : ℕ → ℕ → Bool) (prev : List ℕ) :
    kmSelectedIndex O [] prev = 0 := by rfl

private lemma kmSelectedIndex_eq_getLast {O : ℕ → ℕ → Bool} {hist prev : List ℕ}
    (hne : (List.range hist.length).filter (fun k ↦ isQueryEndorsed O hist prev k) ≠ []) :
    kmSelectedIndex O hist prev =
      ((List.range hist.length).filter (fun k ↦ isQueryEndorsed O hist prev k)).getLast hne := by
  rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hL⟩
  simp only [kmSelectedIndex_apply, hL, List.getLastD_cons, List.getLast_eq_getLastD]

/-- Whenever some index `i < hist.length` is query-endorsed, `kmSelectedIndex O hist prev` is
itself query-endorsed. -/
theorem isQueryEndorsed_kmSelectedIndex_of_exists {O : ℕ → ℕ → Bool} {hist prev : List ℕ}
    (hex : ∃ i < hist.length, isQueryEndorsed O hist prev i = true) :
    isQueryEndorsed O hist prev (kmSelectedIndex O hist prev) = true := by
  rcases hex with ⟨i, hi_len, hi_end⟩
  set L := (List.range hist.length).filter (fun k ↦ isQueryEndorsed O hist prev k)
  have hi_mem : i ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hi_len, hi_end⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hi_mem
  exact (kmSelectedIndex_eq_getLast hne) ▸ (List.mem_filter.mp (List.getLast_mem hne)).2

/-- Every query-endorsed index `i < hist.length` is bounded above by `kmSelectedIndex O hist prev`.
-/
theorem le_kmSelectedIndex_of_isQueryEndorsed {O : ℕ → ℕ → Bool} {hist prev : List ℕ} {i : ℕ}
    (hi : i < hist.length) (h : isQueryEndorsed O hist prev i = true) :
    i ≤ kmSelectedIndex O hist prev := by
  set L := (List.range hist.length).filter (fun k ↦ isQueryEndorsed O hist prev k)
  have hi_mem : i ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hi, h⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hi_mem
  rw [kmSelectedIndex_eq_getLast hne, List.getLast_eq_getElem hne]
  have hpw : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  rcases List.mem_iff_getElem.mp hi_mem with ⟨k, hk, rfl⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with h_eq | h_lt
  · simp [h_eq]
  · exact le_of_lt (List.pairwise_iff_getElem.mp hpw k (L.length - 1) hk (by omega) h_lt)

/-- Whenever `hist` is non-empty, `kmSelectedIndex O hist prev` is strictly less than
`hist.length`. -/
theorem kmSelectedIndex_lt_length {O : ℕ → ℕ → Bool} {hist prev : List ℕ}
    (hlen : 0 < hist.length) : kmSelectedIndex O hist prev < hist.length := by
  set L := (List.range hist.length).filter (fun k ↦ isQueryEndorsed O hist prev k) with hL_def
  by_cases hne : L = []
  · simp only [kmSelectedIndex_apply, ← hL_def, hne, List.getLastD_nil]
    exact hlen
  · exact (kmSelectedIndex_eq_getLast hne) ▸
      List.mem_range.mp (List.mem_filter.mp (List.getLast_mem hne)).1

/-- Kleinberg--Mullainathan element-based generator over `ℕ` driven by a Boolean membership query
map `O : ℕ → ℕ → Bool`. -/
noncomputable def kmMembershipElementGenerator (O : ℕ → ℕ → Bool) : ElementGenerator ℕ :=
  ⟨fun hist prev ↦ firstQueryFresh O hist prev (kmSelectedIndex O hist prev)⟩

/-- Definitional equation for `kmMembershipElementGenerator`. -/
lemma kmMembershipElementGenerator_def (O : ℕ → ℕ → Bool) :
    kmMembershipElementGenerator O =
      ⟨fun hist prev ↦ firstQueryFresh O hist prev (kmSelectedIndex O hist prev)⟩ := by rfl

/-- Evaluation of `(kmMembershipElementGenerator O).step` on `(hist, prev)`. -/
@[simp, grind =] lemma kmMembershipElementGenerator_step (O : ℕ → ℕ → Bool)
    (hist prev : List ℕ) : (kmMembershipElementGenerator O).step hist prev =
      firstQueryFresh O hist prev (kmSelectedIndex O hist prev) := by rfl

/-- For any Boolean query map `O : ℕ → ℕ → Bool`, `kmMembershipElementGenerator O` is
unconditionally a non-repeating element-based generator. -/
instance instIsNonRepeatingKmMembershipElementGenerator (O : ℕ → ℕ → Bool) :
    (kmMembershipElementGenerator O).IsNonRepeating :=
  ElementGenerator.isNonRepeating_iff.mpr fun x n ↦ by
    let hist := seqPrefix x (n + 1)
    let prev := (kmMembershipElementGenerator O).outputHistory x n
    have hhist := firstQueryFresh_notMem_hist O hist prev (kmSelectedIndex O hist prev)
    have hprev := firstQueryFresh_notMem_prev O hist prev (kmSelectedIndex O hist prev)
    rw [← mem_enumPrefixSet_iff_mem_seqPrefix] at hhist
    rw [ElementGenerator.mem_outputHistory, not_exists] at hprev
    rw [ElementGenerator.outputAt_apply, kmMembershipElementGenerator_step]
    exact ⟨hhist, fun m hm h_eq ↦ hprev m ⟨hm, h_eq.symm⟩⟩

/-- Singleton set-based generator over `ℕ` induced by `kmMembershipElementGenerator O`. -/
noncomputable def kmMembershipSetGenerator (O : ℕ → ℕ → Bool) : SetGenerator ℕ :=
  (kmMembershipElementGenerator O).toSetGenerator

/-- Definitional equation for `kmMembershipSetGenerator`. -/
lemma kmMembershipSetGenerator_def (O : ℕ → ℕ → Bool) :
    kmMembershipSetGenerator O = (kmMembershipElementGenerator O).toSetGenerator := by rfl

/-- Evaluation of `(kmMembershipSetGenerator O).generate` on `hist`. -/
@[simp, grind =] lemma kmMembershipSetGenerator_generate (O : ℕ → ℕ → Bool) (hist : List ℕ) :
    (kmMembershipSetGenerator O).generate hist =
      (kmMembershipElementGenerator O).toSetGenerator.generate hist := by rfl

/-- For any Boolean query map `O : ℕ → ℕ → Bool`, `kmMembershipSetGenerator O` is unconditionally an
unseen-output set-based generator. -/
instance instIsUnseenKmMembershipSetGenerator (O : ℕ → ℕ → Bool) :
    (kmMembershipSetGenerator O).IsUnseen :=
  ElementGenerator.instIsUnseenToSetGenerator (kmMembershipElementGenerator O)

/-- For any Boolean query map `O` deciding membership for `ℒ : ℕ → Set ℕ`,
`kmMembershipElementGenerator O` generates in the limit from `ℒ` under noiseless enumerations. -/
theorem generatesInLimitElement_kmMembershipElementGenerator {O : ℕ → ℕ → Bool}
    {ℒ : ℕ → Set ℕ} [DecidesMembership O ℒ] :
    GeneratesInLimitElement (kmMembershipElementGenerator O) ℒ := by
  classical
  refine generatesInLimitElementUnder_iff.mpr ⟨inferInstance, fun i_star x hx ↦ ?_⟩
  -- Step 1: Collect wrong indices `j ≤ i_star` (`ℒ i_star ⊈ ℒ j`) and wait until each is refuted.
  let bad : Finset ℕ := (range (i_star + 1)).filter (fun j ↦ ¬ (ℒ i_star ⊆ ℒ j))
  have hbad : ∀ j ∈ bad, ∃ k : ℕ, x k ∉ ℒ j := fun j hj ↦
    let ⟨w, hw_star, hw_not_j⟩ := Set.not_subset.mp (mem_filter.mp hj).2
    let ⟨k, hk⟩ := hx.2.symm ▸ hw_star; ⟨k, hk ▸ hw_not_j⟩
  choose idx hidx using hbad
  let N₁ := bad.attach.sup (fun p : {j // j ∈ bad} ↦ idx p.1 p.2)
  refine ⟨max N₁ i_star, fun n hn ↦ ?_⟩
  set hist := seqPrefix x (n + 1)
  set prev := (kmMembershipElementGenerator O).outputHistory x n
  -- Step 2: Verify `i_star` is query-consistent and query-endorsed once `n ≥ max N₁ i_star`.
  have hcons_star : isQueryConsistent O hist i_star = true :=
    (isQueryConsistent_seqPrefix_iff (ℒ := ℒ) x n i_star).mpr
      (hx.2 ▸ enumPrefixSet_subset_range x _)
  have hfresh_mem : firstQueryFresh O hist prev i_star ∈ ℒ i_star := by
    have hinf : {w : ℕ | O i_star w = true}.Infinite := hx.isLanguage.mono fun w hw ↦
      (DecidesMembership.decide_eq_true_iff (O := O) (ℒ := ℒ) i_star w).mpr hw
    rcases (hinf.sdiff (hist ++ prev).toFinset.finite_toSet).nonempty with ⟨w, hwO, hw_not⟩
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_append, not_or] at hw_not
    exact (DecidesMembership.decide_eq_true_iff (O := O) (ℒ := ℒ) i_star _).mp
      (firstQueryFresh_accept_of_nonempty ⟨w, hwO, hw_not.1, hw_not.2⟩)
  have hend_star : isQueryEndorsed O hist prev i_star = true :=
    isQueryEndorsed_eq_true_iff.mpr ⟨hcons_star, fun j hj hcons_j ↦
      (DecidesMembership.decide_eq_true_iff (O := O) (ℒ := ℒ) j _).mpr <| by
        by_contra hnot_mem
        have hj_bad : j ∈ bad := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),
          fun hsub ↦ hnot_mem (hsub hfresh_mem)⟩
        have hle := Finset.le_sup (f := fun p : {j // j ∈ bad} ↦ idx p.1 p.2)
          (mem_attach _ ⟨j, hj_bad⟩)
        dsimp at hle
        have hN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
        exact hidx j hj_bad (((isQueryConsistent_seqPrefix_iff (ℒ := ℒ) x n j).mp hcons_j)
          (mem_enumPrefixSet.mpr ⟨idx j hj_bad, by omega, rfl⟩))⟩
  -- Step 3: `kmSelectedIndex` is endorsed and ≥ `i_star`, so its fresh choice lies in `ℒ i_star`.
  have hi_len : i_star < hist.length :=
    (length_seqPrefix x (n + 1)).symm ▸ Nat.lt_succ_of_le ((le_max_right _ _).trans hn)
  have hend_sel := isQueryEndorsed_kmSelectedIndex_of_exists ⟨i_star, hi_len, hend_star⟩
  have hle_sel := le_kmSelectedIndex_of_isQueryEndorsed hi_len hend_star
  rw [ElementGenerator.outputAt_apply, kmMembershipElementGenerator_step]
  exact (DecidesMembership.decide_eq_true_iff (O := O) (ℒ := ℒ) i_star _).mp
    (isQueryEndorsed_accept_of_le hend_sel hle_sel hcons_star)

/-- For any Boolean query map `O` deciding membership for `ℒ : ℕ → Set ℕ`,
`kmMembershipSetGenerator O` generates in the limit from `ℒ` under noiseless enumerations. -/
theorem generatesInLimitSet_kmMembershipSetGenerator {O : ℕ → ℕ → Bool} {ℒ : ℕ → Set ℕ}
    [DecidesMembership O ℒ] : GeneratesInLimitSet (kmMembershipSetGenerator O) ℒ :=
  (generatesInLimitElement_kmMembershipElementGenerator (O := O) (ℒ := ℒ)).to_set

end MembershipDecisionGenerator

section CriticalIndexLowerDensity

open Filter Finset

variable {U ι : Type*}

/-- Finite set of consistent indices `i < hist.length` satisfying `∀ u ∈ hist, u ∈ ℒ i`. -/
noncomputable def kmConsistentIndices (ℒ : ℕ → Set U) (hist : List U) : Finset ℕ := by
  classical exact (range hist.length).filter (fun i ↦ ∀ u ∈ hist, u ∈ ℒ i)

/-- Definitional equation for `kmConsistentIndices` under an explicit decidability instance. -/
lemma kmConsistentIndices_def (ℒ : ℕ → Set U) (hist : List U)
    [∀ i, Decidable (∀ u ∈ hist, u ∈ ℒ i)] :
    kmConsistentIndices ℒ hist = (range hist.length).filter (fun i ↦ ∀ u ∈ hist, u ∈ ℒ i) := by
  rw [kmConsistentIndices]; congr 1

/-- No index is consistent with the empty history `[]` under the length bound. -/
@[simp, grind =] lemma kmConsistentIndices_nil (ℒ : ℕ → Set U) :
    kmConsistentIndices ℒ [] = ∅ := by simp [kmConsistentIndices]

/-- An index `i` belongs to `kmConsistentIndices ℒ hist` if and only if `i < hist.length` and
every observed element `u ∈ hist` belongs to `ℒ i`. -/
theorem mem_kmConsistentIndices {ℒ : ℕ → Set U} {hist : List U} {i : ℕ} :
    i ∈ kmConsistentIndices ℒ hist ↔ i < hist.length ∧ ∀ u ∈ hist, u ∈ ℒ i := by
  classical simp [kmConsistentIndices]

/-- Every index in `kmConsistentIndices ℒ hist` is strictly below `hist.length`. -/
theorem lt_length_of_mem_kmConsistentIndices {ℒ : ℕ → Set U} {hist : List U} {i : ℕ}
    (hi : i ∈ kmConsistentIndices ℒ hist) : i < hist.length :=
  (mem_kmConsistentIndices.mp hi).1

/-- Every observed element `u ∈ hist` belongs to `ℒ i` for any `i ∈ kmConsistentIndices ℒ hist`.
-/
theorem mem_of_mem_kmConsistentIndices {ℒ : ℕ → Set U} {hist : List U} {i : ℕ} {u : U}
    (hi : i ∈ kmConsistentIndices ℒ hist) (hu : u ∈ hist) : u ∈ ℒ i :=
  (mem_kmConsistentIndices.mp hi).2 u hu

/-- Along a stream `x`, index `i` belongs to `kmConsistentIndices ℒ (seqPrefix x (n + 1))` if and
only if `i ≤ n` and `enumPrefixSet x (n + 1) ⊆ ℒ i`. -/
theorem mem_kmConsistentIndices_seqPrefix {ℒ : ℕ → Set U} {x : ℕ → U} {n i : ℕ} :
    i ∈ kmConsistentIndices ℒ (seqPrefix x (n + 1)) ↔ i ≤ n ∧ enumPrefixSet x (n + 1) ⊆ ℒ i := by
  rw [mem_kmConsistentIndices, length_seqPrefix, Nat.lt_succ_iff]
  exact and_congr_right fun _ ↦ ⟨fun h u hu ↦ h u (mem_enumPrefixSet_iff_mem_seqPrefix.mp hu),
    fun h u hu ↦ h (mem_enumPrefixSet_iff_mem_seqPrefix.mpr hu)⟩

/-- Along any stream `x` and target index `i_star`, consistency with `seqPrefix x (n + 1)` for all
`j ≤ i_star` stabilizes after some horizon `N_star ≥ i_star + 1` to `Set.range x ⊆ ℒ j`. -/
theorem exists_kmConsistentIndices_prefix_stabilization (ℒ : ℕ → Set U) (x : ℕ → U) (i_star : ℕ) :
    ∃ N_star ≥ i_star + 1, ∀ n ≥ N_star, ∀ j ≤ i_star,
      (j ∈ kmConsistentIndices ℒ (seqPrefix x (n + 1)) ↔ Set.range x ⊆ ℒ j) := by
  classical
  have hex : ∀ j, ∃ M_j, ∀ n ≥ M_j, (j ∈ kmConsistentIndices ℒ (seqPrefix x (n + 1)) ↔
      Set.range x ⊆ ℒ j) := fun j ↦ by
    by_cases hsub : Set.range x ⊆ ℒ j
    · exact ⟨j, fun n hn ↦ iff_of_true (mem_kmConsistentIndices_seqPrefix.mpr
        ⟨hn, (enumPrefixSet_subset_range x (n + 1)).trans hsub⟩) hsub⟩
    · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Set.not_subset.mp hsub
      exact ⟨max j m, fun n hn ↦ iff_of_false (fun h ↦ hm ((mem_kmConsistentIndices_seqPrefix.mp
        h).2 (mem_enumPrefixSet.mpr
          ⟨m, Nat.lt_succ_of_le ((le_max_right j m).trans hn), rfl⟩))) hsub⟩
  choose M hM using hex
  exact ⟨max (i_star + 1) ((range (i_star + 1)).sup M), le_max_left _ _, fun n hn j hj ↦ hM j n
    ((le_sup (mem_range.mpr (Nat.lt_succ_of_le hj))).trans ((le_max_right _ _).trans hn))⟩

/-- Pairwise finite-difference lower-density condition with constant `c : ℝ` on an indexed
family `ℒ : ι → Set ℕ`. -/
def HasPairwiseFiniteDiffLowerDensity (c : ℝ) (ℒ : ι → Set ℕ) : Prop :=
  ∀ i j : ι, (ℒ i \ ℒ j).Finite → c ≤ lowerDensity (ℒ i) (ℒ j)

/-- Definitional equation for `HasPairwiseFiniteDiffLowerDensity`. -/
lemma hasPairwiseFiniteDiffLowerDensity_def (c : ℝ) (ℒ : ι → Set ℕ) :
    HasPairwiseFiniteDiffLowerDensity c ℒ =
      (∀ i j : ι, (ℒ i \ ℒ j).Finite → c ≤ lowerDensity (ℒ i) (ℒ j)) := by rfl

/-- A family `ℒ` satisfies `HasPairwiseFiniteDiffLowerDensity c ℒ` if and only if
`lowerDensity (ℒ i) (ℒ j) ≥ c` whenever `(ℒ i \ ℒ j).Finite`. -/
theorem hasPairwiseFiniteDiffLowerDensity_iff {c : ℝ} {ℒ : ι → Set ℕ} :
    HasPairwiseFiniteDiffLowerDensity c ℒ ↔
      ∀ i j : ι, (ℒ i \ ℒ j).Finite → c ≤ lowerDensity (ℒ i) (ℒ j) := by rfl

/-- Antitonicity of `HasPairwiseFiniteDiffLowerDensity` in the lower-density threshold `c`. -/
theorem HasPairwiseFiniteDiffLowerDensity.anti {c₁ c₂ : ℝ} {ℒ : ι → Set ℕ} (hc : c₁ ≤ c₂)
    (h : HasPairwiseFiniteDiffLowerDensity c₂ ℒ) : HasPairwiseFiniteDiffLowerDensity c₁ ℒ :=
  fun i j hfin ↦ hc.trans (h i j hfin)

/-- The tail family `i ↦ {n : ℕ | i ≤ n}` satisfies `HasPairwiseFiniteDiffLowerDensity` with
constant `1`. -/
theorem hasPairwiseFiniteDiffLowerDensity_ici :
    HasPairwiseFiniteDiffLowerDensity 1 (fun i : ℕ ↦ {n : ℕ | i ≤ n}) := fun i j _ ↦ by
  have hinf : ({n : ℕ | j ≤ n} : Set ℕ).Infinite := Set.infinite_of_injective_forall_mem
    (f := (· + j)) (fun _ _ h ↦ by dsimp at h; omega)
    (fun _ ↦ Set.mem_ofPred_eq.mpr (Nat.le_add_left j _))
  have hsub : {n : ℕ | max i j ≤ n} ⊆ {n : ℕ | i ≤ n} := fun _ hn ↦
    Set.mem_ofPred_eq.mpr ((le_max_left i j).trans (Set.mem_ofPred_eq.mp hn))
  have heq : {n : ℕ | max i j ≤ n} = {n : ℕ | j ≤ n} \ ↑(range (max i j)) := Set.ext fun n ↦ by
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_coe, mem_range]; omega
  dsimp only
  refine le_trans ?_ (lowerDensity_mono hsub {n : ℕ | j ≤ n})
  rw [heq, lowerDensity_sdiff_finite (finite_toSet _) hinf, lowerDensity_self hinf]

/-- The tail family `i ↦ {n : ℕ | i ≤ n}` does not satisfy `HasPairwiseFiniteDiffLowerDensity`
with constant `2`. -/
theorem not_hasPairwiseFiniteDiffLowerDensity_two_ici :
    ¬ HasPairwiseFiniteDiffLowerDensity 2 (fun i : ℕ ↦ {n : ℕ | i ≤ n}) := fun h ↦ by
  have h0 : ({n : ℕ | 0 ≤ n} : Set ℕ) = Set.univ := Set.ext fun n ↦ by simp
  have h1 := h 0 0 (by simp)
  dsimp only at h1
  rw [h0, lowerDensity_self Set.infinite_univ] at h1
  linarith

/-- Critical indices in `kmConsistentIndices ℒ hist` satisfying `ℒ i ⊆ ℒ j` for every consistent
index `j ≤ i`. -/
noncomputable def kmCriticalIndices (ℒ : ℕ → Set U) (hist : List U) : Finset ℕ := by
  classical exact (kmConsistentIndices ℒ hist).filter fun i ↦
    ∀ j ∈ kmConsistentIndices ℒ hist, j ≤ i → ℒ i ⊆ ℒ j

/-- Definitional equation for `kmCriticalIndices` under an explicit decidability instance. -/
lemma kmCriticalIndices_def (ℒ : ℕ → Set U) (hist : List U)
    [DecidablePred fun i ↦ ∀ j ∈ kmConsistentIndices ℒ hist, j ≤ i → ℒ i ⊆ ℒ j] :
    kmCriticalIndices ℒ hist = (kmConsistentIndices ℒ hist).filter fun i ↦
      ∀ j ∈ kmConsistentIndices ℒ hist, j ≤ i → ℒ i ⊆ ℒ j := by
  rw [kmCriticalIndices]; congr 1

/-- No index is critical for the empty history `[]`. -/
@[simp, grind =] lemma kmCriticalIndices_nil (ℒ : ℕ → Set U) : kmCriticalIndices ℒ [] = ∅ := by
  simp [kmCriticalIndices]

/-- An index `i` belongs to `kmCriticalIndices ℒ hist` iff `i` is consistent with `hist` and
`ℒ i ⊆ ℒ j` for every consistent index `j ≤ i`. -/
theorem mem_kmCriticalIndices {ℒ : ℕ → Set U} {hist : List U} {i : ℕ} :
    i ∈ kmCriticalIndices ℒ hist ↔ i ∈ kmConsistentIndices ℒ hist ∧
      ∀ j ∈ kmConsistentIndices ℒ hist, j ≤ i → ℒ i ⊆ ℒ j := by
  classical simp [kmCriticalIndices]

/-- Every index in `kmCriticalIndices ℒ hist` is consistent with `hist`. -/
theorem mem_kmConsistentIndices_of_mem_kmCriticalIndices {ℒ : ℕ → Set U} {hist : List U} {i : ℕ}
    (hi : i ∈ kmCriticalIndices ℒ hist) : i ∈ kmConsistentIndices ℒ hist :=
  (mem_kmCriticalIndices.mp hi).1

/-- Any critical index `i` satisfies `ℒ i ⊆ ℒ j` for every consistent index `j ≤ i`. -/
theorem subset_of_mem_kmCriticalIndices {ℒ : ℕ → Set U} {hist : List U} {i j : ℕ}
    (hi : i ∈ kmCriticalIndices ℒ hist) (hj : j ∈ kmConsistentIndices ℒ hist) (hji : j ≤ i) :
    ℒ i ⊆ ℒ j :=
  (mem_kmCriticalIndices.mp hi).2 j hj hji

/-- Kleinberg--Mullainathan critical-index set-based generator over a universe `U`. -/
noncomputable def kmCriticalSetGenerator (ℒ : ℕ → Set U) : SetGenerator U :=
  ⟨fun hist ↦ if h : (kmCriticalIndices ℒ hist).Nonempty then
    {u : U | u ∈ ℒ ((kmCriticalIndices ℒ hist).max' h) ∧ u ∉ hist} else {u : U | u ∉ hist}⟩

/-- Definitional equation for `kmCriticalSetGenerator`. -/
lemma kmCriticalSetGenerator_def (ℒ : ℕ → Set U) :
    kmCriticalSetGenerator ℒ = ⟨fun hist ↦ if h : (kmCriticalIndices ℒ hist).Nonempty then
      {u : U | u ∈ ℒ ((kmCriticalIndices ℒ hist).max' h) ∧ u ∉ hist}
      else {u : U | u ∉ hist}⟩ := by rfl

/-- At finite history `hist`, `kmCriticalSetGenerator ℒ` outputs the unseen elements of
`ℒ ((kmCriticalIndices ℒ hist).max' h)` when `kmCriticalIndices ℒ hist` is non-empty, and all
unseen elements of `U` otherwise. -/
@[simp, grind =] theorem kmCriticalSetGenerator_generate (ℒ : ℕ → Set U) (hist : List U) :
    (kmCriticalSetGenerator ℒ).generate hist =
      if h : (kmCriticalIndices ℒ hist).Nonempty then
        {u : U | u ∈ ℒ ((kmCriticalIndices ℒ hist).max' h) ∧ u ∉ hist}
      else {u : U | u ∉ hist} := by rfl

/-- For any `ℒ : ℕ → Set U`, `kmCriticalSetGenerator ℒ` is unseen. -/
instance instIsUnseenKmCriticalSetGenerator (ℒ : ℕ → Set U) :
    (kmCriticalSetGenerator ℒ).IsUnseen :=
  ⟨fun _ _ hu ↦ by rw [kmCriticalSetGenerator_generate] at hu; split_ifs at hu; exacts [hu.2, hu]⟩

/-- For any family `ℒ : ℕ → Set ℕ` of languages satisfying `HasPairwiseFiniteDiffLowerDensity c ℒ`,
`kmCriticalSetGenerator ℒ` achieves set-based lower density `c` under noiseless enumerations. -/
theorem achievesSetLowerDensity_kmCriticalSetGenerator {c : ℝ} {ℒ : ℕ → Set ℕ}
    (hL : ∀ i, IsLanguage (ℒ i)) (hpair : HasPairwiseFiniteDiffLowerDensity c ℒ) :
    AchievesSetLowerDensity c (kmCriticalSetGenerator ℒ) ℒ := by
  -- Step 1: Eventually the largest critical index `i_n` satisfies `ℒ i_n ⊆ ℒ i_star`.
  have hev : ∀ {i_star : ℕ} {x : ℕ → ℕ}, IsEnumeration (ℒ i_star) x → ∃ N : ℕ, ∀ n ≥ N, ∃ i_n : ℕ,
      ℒ i_n ⊆ ℒ i_star ∧
        (kmCriticalSetGenerator ℒ).outputAt x n = ℒ i_n \ enumPrefixSet x (n + 1) :=
    fun {i_star x} hx ↦ by
      classical
      rcases exists_kmConsistentIndices_prefix_stabilization ℒ x i_star with ⟨N, _, hstab⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      let hist := seqPrefix x (n + 1)
      have hi_act : i_star ∈ kmConsistentIndices ℒ hist := (hstab n hn i_star le_rfl).mpr hx.2.le
      have hi_crit : i_star ∈ kmCriticalIndices ℒ hist := mem_kmCriticalIndices.mpr
        ⟨hi_act, fun j hj hj_le ↦ hx.2 ▸ (hstab n hn j hj_le).mp hj⟩
      have hne : (kmCriticalIndices ℒ hist).Nonempty := ⟨i_star, hi_crit⟩
      let i_n := (kmCriticalIndices ℒ hist).max' hne
      have hi_n_mem : i_n ∈ kmCriticalIndices ℒ hist := max'_mem _ hne
      refine ⟨i_n, subset_of_mem_kmCriticalIndices hi_n_mem hi_act (le_max' _ i_star hi_crit),
        Set.ext fun u ↦ ?_⟩
      simp [SetGenerator.outputAt_apply, kmCriticalSetGenerator_generate, hist, hne, i_n,
        Set.mem_sdiff]
  -- Step 2: Deduce both set-based generation in the limit and lower-density bound `≥ c`.
  refine achievesSetLowerDensityUnder_iff.mpr
    ⟨generatesInLimitSetUnder_iff.mpr ⟨inferInstance, fun _ x hx ↦ ?_⟩, fun i_star x hx ↦ ?_⟩
  · rcases hev hx with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨i_n, hsub, hout⟩
    exact hout ▸ ⟨(hL i_n).nonempty_sdiff (finite_enumPrefixSet x (n + 1)),
      Set.sdiff_subset.trans hsub⟩
  · rcases hev hx with ⟨N, hN⟩
    rw [setLowerDensity_apply]
    refine le_liminf_of_le (isBoundedUnder_le_lowerDensity_outputAt _ (ℒ i_star) x).isCobounded_ge
      (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    rcases hN n hn with ⟨i_n, hsub, hout⟩
    rw [hout, lowerDensity_sdiff_finite (finite_enumPrefixSet x (n + 1)) (hL i_star)]
    exact hpair i_n i_star (Set.finite_empty.subset fun u ⟨hu1, hu2⟩ ↦ hu2 (hsub hu1))

/-- On the tail family `i ↦ {n : ℕ | i ≤ n}`, `kmCriticalSetGenerator` achieves set-based lower
density `1` under noiseless enumerations. -/
theorem achievesSetLowerDensity_one_kmCriticalSetGenerator_ici :
    AchievesSetLowerDensity 1 (kmCriticalSetGenerator (fun i : ℕ ↦ {n : ℕ | i ≤ n}))
      (fun i : ℕ ↦ {n : ℕ | i ≤ n}) :=
  achievesSetLowerDensity_kmCriticalSetGenerator
    (fun i ↦ isLanguage_iff.mpr <| Set.infinite_of_injective_forall_mem (f := (· + i))
      (fun _ _ h ↦ by dsimp at h; omega) (fun _ ↦ Set.mem_ofPred_eq.mpr (Nat.le_add_left i _)))
    hasPairwiseFiniteDiffLowerDensity_ici

end CriticalIndexLowerDensity

section SqrtFallbackGenerator

open Filter Finset

variable {U : Type*}

/-- Stable indices up to `Nat.sqrt (hist.length - 1)` for the Kleinberg--Wei fallback generator on
an indexed family `ℒ : ℕ → Set U`. -/
noncomputable def sqrtFallBackStableIndices (ℒ : ℕ → Set U) (hist : List U) : Finset ℕ := by
  classical exact if hist.length ≤ 1 then ∅ else
    let s := Nat.sqrt (hist.length - 1)
    let A_cur := kmConsistentIndices ℒ hist
    let A_sqrt := kmConsistentIndices ℒ (hist.take (s + 1))
    (A_cur.filter (· ≤ s)).filter fun i ↦ (∀ j ≤ i, (j ∈ A_cur ↔ j ∈ A_sqrt)) ∧
      (⋂ j ∈ A_cur.filter (· ≤ i), ℒ j).Infinite

/-- Definitional equation for `sqrtFallBackStableIndices` under an explicit decidability
instance. -/
lemma sqrtFallBackStableIndices_def (ℒ : ℕ → Set U) (hist : List U)
    [DecidablePred fun i ↦
      (∀ j ≤ i, (j ∈ kmConsistentIndices ℒ hist ↔
        j ∈ kmConsistentIndices ℒ (hist.take (Nat.sqrt (hist.length - 1) + 1)))) ∧
      (⋂ j ∈ (kmConsistentIndices ℒ hist).filter (· ≤ i), ℒ j).Infinite] :
    sqrtFallBackStableIndices ℒ hist = (if hist.length ≤ 1 then ∅ else
      ((kmConsistentIndices ℒ hist).filter (· ≤ Nat.sqrt (hist.length - 1))).filter fun i ↦
        (∀ j ≤ i, (j ∈ kmConsistentIndices ℒ hist ↔
          j ∈ kmConsistentIndices ℒ (hist.take (Nat.sqrt (hist.length - 1) + 1)))) ∧
        (⋂ j ∈ (kmConsistentIndices ℒ hist).filter (· ≤ i), ℒ j).Infinite) := by
  ext i; rw [sqrtFallBackStableIndices]; split_ifs <;> simp

/-- For histories of length at most `1`, `sqrtFallBackStableIndices ℒ hist` is empty. -/
@[simp, grind =] lemma sqrtFallBackStableIndices_of_length_le_one (ℒ : ℕ → Set U) {hist : List U}
    (h : hist.length ≤ 1) : sqrtFallBackStableIndices ℒ hist = ∅ := by
  simp [sqrtFallBackStableIndices, h]

/-- Membership characterization for `sqrtFallBackStableIndices ℒ hist` at finite `hist`. -/
theorem mem_sqrtFallBackStableIndices {ℒ : ℕ → Set U} {hist : List U} {i : ℕ} :
    i ∈ sqrtFallBackStableIndices ℒ hist ↔
      1 < hist.length ∧
      (i ∈ kmConsistentIndices ℒ hist ∧ i ≤ Nat.sqrt (hist.length - 1)) ∧
      (∀ j ≤ i, j ∈ kmConsistentIndices ℒ hist ↔
        j ∈ kmConsistentIndices ℒ (hist.take (Nat.sqrt (hist.length - 1) + 1))) ∧
      (⋂ j ∈ (kmConsistentIndices ℒ hist).filter (· ≤ i), ℒ j).Infinite := by
  classical rw [sqrtFallBackStableIndices]; split_ifs with hlen
  exacts [by simp [Nat.not_lt.mpr hlen], by simp [Nat.lt_of_not_ge hlen]]

/-- Every index in `sqrtFallBackStableIndices ℒ hist` is consistent with `hist`. -/
theorem mem_kmConsistentIndices_of_mem_sqrtFallBackStableIndices {ℒ : ℕ → Set U} {hist : List U}
    {i : ℕ} (hi : i ∈ sqrtFallBackStableIndices ℒ hist) : i ∈ kmConsistentIndices ℒ hist :=
  (mem_sqrtFallBackStableIndices.mp hi).2.1.1

/-- For `n ≥ 1`, an index `i` belongs to `sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1))` if and
only if `i ≤ Nat.sqrt n` is consistent at round `n`, consistency up to `i` at round `n` agrees
with consistency at round `Nat.sqrt n`, and the intersection of `ℒ j` over all consistent `j ≤ i`
at round `n` is infinite. -/
theorem mem_sqrtFallBackStableIndices_seqPrefix {ℒ : ℕ → Set U} {x : ℕ → U} {n i : ℕ}
    (hn : 1 ≤ n) :
    i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)) ↔
      (i ∈ kmConsistentIndices ℒ (seqPrefix x (n + 1)) ∧ i ≤ Nat.sqrt n) ∧
      (∀ j ≤ i, (j ∈ kmConsistentIndices ℒ (seqPrefix x (n + 1)) ↔
        j ∈ kmConsistentIndices ℒ (seqPrefix x (Nat.sqrt n + 1)))) ∧
      (⋂ j ∈ (kmConsistentIndices ℒ (seqPrefix x (n + 1))).filter (· ≤ i), ℒ j).Infinite := by
  rw [mem_sqrtFallBackStableIndices, length_seqPrefix]
  have hgt : 1 < n + 1 := by omega
  simp only [hgt, Nat.add_sub_cancel,
    seqPrefix_take x (Nat.add_le_add_right (Nat.sqrt_le_self n) 1), true_and]

/-- Kleinberg--Wei `⌊√n⌋`-fallback set-based generator on an indexed family `ℒ : ℕ → Set U`. -/
noncomputable def sqrtFallBackSetGenerator (ℒ : ℕ → Set U) : SetGenerator U :=
  ⟨fun hist ↦ {u : U | u ∈ ⋂ i ∈ sqrtFallBackStableIndices ℒ hist, ℒ i ∧ u ∉ hist}⟩

/-- Definitional equation for `sqrtFallBackSetGenerator`. -/
lemma sqrtFallBackSetGenerator_def (ℒ : ℕ → Set U) :
    sqrtFallBackSetGenerator ℒ =
      ⟨fun hist ↦ {u : U | u ∈ ⋂ i ∈ sqrtFallBackStableIndices ℒ hist, ℒ i ∧ u ∉ hist}⟩ := by rfl

/-- Evaluation of `(sqrtFallBackSetGenerator ℒ).generate` on `hist`. -/
@[simp, grind =] lemma sqrtFallBackSetGenerator_generate (ℒ : ℕ → Set U) (hist : List U) :
    (sqrtFallBackSetGenerator ℒ).generate hist =
      {u : U | u ∈ ⋂ i ∈ sqrtFallBackStableIndices ℒ hist, ℒ i ∧ u ∉ hist} := by rfl

/-- At round `n` along `x`, `sqrtFallBackSetGenerator ℒ` outputs the unseen elements of the
intersection of `ℒ i` over all `i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1))`. -/
@[grind =] theorem sqrtFallBackSetGenerator_outputAt (ℒ : ℕ → Set U) (x : ℕ → U) (n : ℕ) :
    (sqrtFallBackSetGenerator ℒ).outputAt x n =
      (⋂ i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)), ℒ i) \ enumPrefixSet x (n + 1) := by
  ext u; simp [SetGenerator.outputAt_apply, sqrtFallBackSetGenerator_generate, Set.mem_sdiff]

/-- Over any `U`, `sqrtFallBackSetGenerator ℒ` is unconditionally an unseen-output set generator. -/
instance instIsUnseenSqrtFallBackSetGenerator (ℒ : ℕ → Set U) :
    (sqrtFallBackSetGenerator ℒ).IsUnseen := ⟨fun _ _ hu ↦ hu.2⟩

/-- Over an infinite universe `U`, at every step `n` along any stream `x : ℕ → U`, the output set
of `sqrtFallBackSetGenerator ℒ` is infinite. -/
theorem infinite_sqrtFallBackSetGenerator_outputAt [Infinite U] (ℒ : ℕ → Set U) (x : ℕ → U)
    (n : ℕ) : ((sqrtFallBackSetGenerator ℒ).outputAt x n).Infinite := by
  classical
  rw [sqrtFallBackSetGenerator_outputAt]
  refine (?_ : (⋂ i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)), ℒ i).Infinite).sdiff
    (finite_enumPrefixSet x (n + 1))
  set hist := seqPrefix x (n + 1)
  set S := sqrtFallBackStableIndices ℒ hist
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp [Set.infinite_univ]
  · have himax := mem_sqrtFallBackStableIndices.mp (max'_mem S hne)
    exact himax.2.2.2.mono fun u hu ↦ Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hu i
      (mem_filter.mpr ⟨mem_kmConsistentIndices_of_mem_sqrtFallBackStableIndices hi, le_max' S i hi⟩)

/-- Along any arbitrary-omission enumeration `x` of `ℒ i_star`, the true index `i_star` belongs to
`sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1))` for all sufficiently large `n`. -/
theorem eventually_mem_sqrtFallBackStableIndices_of_isArbitraryOmission {ℒ : ℕ → Set U}
    {i_star : ℕ} {x : ℕ → U} (hx : IsArbitraryOmissionEnumeration (ℒ i_star) x) :
    ∃ N : ℕ, ∀ n ≥ N, i_star ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)) := by
  rcases isArbitraryOmissionEnumeration_iff_injective_range_subset.mp hx with ⟨hinj, hrange_sub⟩
  rcases exists_kmConsistentIndices_prefix_stabilization ℒ x i_star with ⟨N_star, _, hstab⟩
  refine ⟨N_star ^ 2 + 1, fun n hn ↦ ?_⟩
  have hsqrt_ge : N_star ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
  have hn_ge : N_star ≤ n := (Nat.le_self_pow two_ne_zero N_star).trans (by omega)
  rw [mem_sqrtFallBackStableIndices_seqPrefix (by omega)]
  refine ⟨⟨(hstab n hn_ge i_star le_rfl).mpr hrange_sub, by omega⟩, fun j hj ↦ ?_,
    (Set.infinite_range_of_injective hinj).mono fun u hu ↦ Set.mem_iInter₂.mpr fun j hj ↦
      ((hstab n hn_ge j (mem_filter.mp hj).2).mp (mem_filter.mp hj).1) hu⟩
  rw [hstab n hn_ge j hj, hstab (Nat.sqrt n) hsqrt_ge j hj]

/-- For any indexed family `ℒ : ℕ → Set U`, `sqrtFallBackSetGenerator ℒ` generates in the limit
under `IsArbitraryOmissionEnumeration`. -/
theorem generatesInLimitSetUnder_arbitraryOmission_sqrtFallBack (ℒ : ℕ → Set U) :
    GeneratesInLimitSetUnder IsArbitraryOmissionEnumeration (sqrtFallBackSetGenerator ℒ) ℒ :=
  generatesInLimitSetUnder_iff.mpr ⟨inferInstance, fun i_star x hx ↦ by
    have : Infinite U := Infinite.of_injective x
      (isArbitraryOmissionEnumeration_iff_injective_range_subset.mp hx).1
    rcases eventually_mem_sqrtFallBackStableIndices_of_isArbitraryOmission hx with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ⟨(infinite_sqrtFallBackSetGenerator_outputAt ℒ x n).nonempty, ?_⟩⟩
    rw [sqrtFallBackSetGenerator_outputAt]
    exact fun u hu ↦ Set.mem_iInter₂.mp hu.1 i_star (hN n hn)⟩

/-- Along any stream `x : ℕ → U` and any threshold `M₀ ≥ 2`, there exists `M ≥ M₀` such that on
every round `n ∈ Icc M (M ^ 2 - 1)`, every stable index `i` in `sqrtFallBackStableIndices` satisfies
`Set.range x ⊆ ℒ i`. -/
theorem exists_range_subset_of_mem_sqrtFallBackStableIndices (ℒ : ℕ → Set U) (x : ℕ → U) {M₀ : ℕ}
    (hM₀ : 2 ≤ M₀) : ∃ M ≥ M₀, ∀ n ∈ Icc M (M ^ 2 - 1),
      ∀ i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)), Set.range x ⊆ ℒ i := by
  classical
  -- Step 1: Either `M₀` already works, or extract a minimal bad stable index `i₀` on `[M₀, M₀²-1]`.
  by_cases hall : ∀ n ∈ Icc M₀ (M₀ ^ 2 - 1),
      ∀ i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)), Set.range x ⊆ ℒ i
  · exact ⟨M₀, le_rfl, hall⟩
  · push Not at hall
    rcases hall with ⟨n₀, hn₀_mem, i_bad, hi_bad_stable, hi_bad_not⟩
    rw [mem_Icc] at hn₀_mem
    rcases (mem_sqrtFallBackStableIndices_seqPrefix (by omega)).mp hi_bad_stable with
      ⟨⟨hi_bad_act, hi_bad_sqrt⟩, _⟩
    let Bad := (kmConsistentIndices ℒ (seqPrefix x (n₀ + 1))).filter
      (fun i ↦ i ≤ Nat.sqrt n₀ ∧ ¬ Set.range x ⊆ ℒ i)
    have hBad_ne : Bad.Nonempty := ⟨i_bad, mem_filter.mpr ⟨hi_bad_act, hi_bad_sqrt, hi_bad_not⟩⟩
    let i₀ := Bad.min' hBad_ne
    rcases mem_filter.mp (min'_mem Bad hBad_ne) with ⟨hi₀_act, hi₀_sqrt, hi₀_not⟩
    -- Step 2: Take `M` to be the first position where `x M ∉ ℒ i₀`; then `i₀` fails on `[M, M²-1]`.
    obtain ⟨_, ⟨m₀, rfl⟩, hm₀⟩ := Set.not_subset.mp hi₀_not
    have hex_m : ∃ m, x m ∉ ℒ i₀ := ⟨m₀, hm₀⟩
    let M := Nat.find hex_m
    have hM_not : x M ∉ ℒ i₀ := Nat.find_spec hex_m
    have hn₀_lt_M : n₀ < M := not_le.mp fun hle ↦ hM_not ((mem_kmConsistentIndices_seqPrefix.mp
      hi₀_act).2 (mem_enumPrefixSet.mpr ⟨M, Nat.lt_succ_of_le hle, rfl⟩))
    refine ⟨M, hn₀_mem.1.trans hn₀_lt_M.le, fun n hn i hi_stable ↦ ?_⟩
    rw [mem_Icc] at hn
    rcases (mem_sqrtFallBackStableIndices_seqPrefix (by omega)).mp hi_stable with
      ⟨⟨hi_act, _⟩, hi_agree, _⟩
    have _hM2 : 2 ≤ M := hM₀.trans (hn₀_mem.1.trans hn₀_lt_M.le)
    have hsqrt_n_lt_M : Nat.sqrt n < M :=
      Nat.sqrt_lt.mpr (by rw [← sq]; have := Nat.le_self_pow two_ne_zero M; omega)
    have hi₀_act_sqrt : i₀ ∈ kmConsistentIndices ℒ (seqPrefix x (Nat.sqrt n + 1)) :=
      mem_kmConsistentIndices_seqPrefix.mpr ⟨hi₀_sqrt.trans (Nat.sqrt_le_sqrt
        (hn₀_lt_M.le.trans hn.1)), fun _ hu ↦ by
          rcases mem_enumPrefixSet.mp hu with ⟨t, ht, h⟩
          exact h ▸ not_not.mp (Nat.find_min hex_m (Nat.lt_of_lt_of_le ht hsqrt_n_lt_M))⟩
    have hi_lt_i₀ := not_le.mp fun hge ↦ hM_not ((mem_kmConsistentIndices_seqPrefix.mp
      ((hi_agree i₀ hge).mpr hi₀_act_sqrt)).2
        (mem_enumPrefixSet.mpr ⟨M, Nat.lt_succ_of_le hn.1, rfl⟩))
    have hi_le_sqrt_n₀ : i ≤ Nat.sqrt n₀ := hi_lt_i₀.le.trans hi₀_sqrt
    exact not_not.mp fun hnot_sub ↦ not_le_of_gt hi_lt_i₀ (min'_le Bad i (mem_filter.mpr
      ⟨mem_kmConsistentIndices_seqPrefix.mpr ⟨hi_le_sqrt_n₀.trans (Nat.sqrt_le_self n₀),
        (enumPrefixSet_mono x (Nat.succ_le_succ (hn₀_lt_M.le.trans hn.1))).trans
          (mem_kmConsistentIndices_seqPrefix.mp hi_act).2⟩, hi_le_sqrt_n₀, hnot_sub⟩))

/-- Kleinberg--Wei `⌊√n⌋`-fallback element-based generator over `ℕ`. -/
noncomputable def sqrtFallBackElementGenerator (ℒ : ℕ → Set ℕ) : ElementGenerator ℕ :=
  (sqrtFallBackSetGenerator ℒ).toElementGenerator

/-- Definitional equation for `sqrtFallBackElementGenerator`. -/
lemma sqrtFallBackElementGenerator_def (ℒ : ℕ → Set ℕ) :
    sqrtFallBackElementGenerator ℒ = (sqrtFallBackSetGenerator ℒ).toElementGenerator := by rfl

/-- Evaluation of `(sqrtFallBackElementGenerator ℒ).step` on `(hist, prev)`. -/
@[simp, grind =] lemma sqrtFallBackElementGenerator_step (ℒ : ℕ → Set ℕ) (hist prev : List ℕ) :
    (sqrtFallBackElementGenerator ℒ).step hist prev =
      (sqrtFallBackSetGenerator ℒ).toElementGenerator.step hist prev := by rfl

/-- `sqrtFallBackElementGenerator ℒ` is unconditionally a non-repeating element generator. -/
instance instIsNonRepeatingSqrtFallBackElementGenerator (ℒ : ℕ → Set ℕ) :
    (sqrtFallBackElementGenerator ℒ).IsNonRepeating :=
  SetGenerator.instIsNonRepeatingToElementGenerator (sqrtFallBackSetGenerator ℒ)

/-- For any countable family `ℒ : ℕ → Set ℕ`, `sqrtFallBackElementGenerator ℒ` generates in the
limit under `IsArbitraryOmissionEnumeration`. -/
theorem generatesInLimitElementUnder_arbitraryOmission_sqrtFallBack (ℒ : ℕ → Set ℕ) :
    GeneratesInLimitElementUnder IsArbitraryOmissionEnumeration
      (sqrtFallBackElementGenerator ℒ) ℒ :=
  (generatesInLimitSetUnder_arbitraryOmission_sqrtFallBack ℒ).to_element fun _ x _ ↦
    ⟨0, fun n _ ↦ infinite_sqrtFallBackSetGenerator_outputAt ℒ x n⟩

/-- Along any noiseless enumeration `x` of `ℒ i_star` at round `n`, if `i_star` is stable and every
stable index contains `Set.range x`, then the round-`n` output of `sqrtFallBackElementGenerator ℒ`
belongs to `canonicalPrefix (ℒ i_star) (2 * (n + 1))`. -/
theorem sqrtFallBackElementGenerator_outputAt_mem_canonicalPrefix {ℒ : ℕ → Set ℕ} {i_star n : ℕ}
    {x : ℕ → ℕ} (hx : IsEnumeration (ℒ i_star) x)
    (hi : i_star ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)))
    (hall : ∀ i ∈ sqrtFallBackStableIndices ℒ (seqPrefix x (n + 1)), Set.range x ⊆ ℒ i) :
    (sqrtFallBackElementGenerator ℒ).outputAt x n ∈
      canonicalPrefix (ℒ i_star) (2 * (n + 1)) := by
  rw [sqrtFallBackElementGenerator_def]
  let G := sqrtFallBackSetGenerator ℒ
  have hsub_G : G.outputAt x n ⊆ ℒ i_star := fun u hu ↦
    Set.mem_iInter₂.mp ((sqrtFallBackSetGenerator_outputAt ℒ x n ▸ hu).1) i_star hi
  have hsub_K : ℒ i_star \ enumPrefixSet x (n + 1) ⊆ G.outputAt x n := by
    rw [sqrtFallBackSetGenerator_outputAt, ← hx.2]
    exact fun u ⟨hr, hn'⟩ ↦ ⟨Set.mem_iInter₂.mpr fun i hmem ↦ hall i hmem hr, hn'⟩
  have hne := G.nonempty_unseen_of_infinite
    ((hx.isLanguage.infinite_sdiff (finite_enumPrefixSet x _)).mono hsub_K)
  have hncard : 2 * (n + 1) ≤ (ℒ i_star ∩ ↑(canonicalPrefix (ℒ i_star) (2 * (n + 1)))).ncard := by
    rw [Set.inter_eq_right.mpr (canonicalPrefix_subset hx.isLanguage _), Set.ncard_coe_finset,
      card_canonicalPrefix_of_infinite hx.isLanguage]
  rcases exists_mem_inter_canonicalPrefix_notMem hncard (seqPrefix x (n + 1))
    (G.toElementGenerator.outputHistory x n) (length_seqPrefix _ _).le
    (ElementGenerator.length_outputHistory _ _ _).le with ⟨u, ⟨hu_K, hu_pre⟩, hu_hist, hu_prev⟩
  exact mem_canonicalPrefix_of_le hx.isLanguage (hsub_G (G.toElementGenerator_outputAt_mem hne))
    hu_pre (G.toElementGenerator_outputAt_eq_sInf hne ▸ Nat.sInf_le ⟨G.outputAt_apply x n ▸
      hsub_K ⟨hu_K, fun h ↦ hu_hist (mem_enumPrefixSet_iff_mem_seqPrefix.mp h)⟩,
      hu_hist, hu_prev⟩)

/-- For any countable family `ℒ : ℕ → Set ℕ`, `sqrtFallBackElementGenerator ℒ` achieves
element-based upper density `1 / 2` on `ℒ` under noiseless enumerations. -/
theorem achievesElementUpperDensity_sqrtFallBackElementGenerator (ℒ : ℕ → Set ℕ) :
    AchievesElementUpperDensity (1 / 2) (sqrtFallBackElementGenerator ℒ) ℒ := by
  classical
  -- Step 1: Generation in the limit follows from arbitrary-omission generation.
  have hgen := generatesInLimitElementUnder_iff.mp
    (generatesInLimitElementUnder_arbitraryOmission_sqrtFallBack ℒ)
  refine achievesElementUpperDensityUnder_iff.mpr ⟨generatesInLimitElementUnder_iff.mpr
    ⟨hgen.1, fun i x hx ↦ hgen.2 i x hx.isArbitraryOmissionEnumeration⟩, fun i_star x hx ↦ ?_⟩
  rcases eventually_mem_sqrtFallBackStableIndices_of_isArbitraryOmission
    hx.isArbitraryOmissionEnumeration with ⟨N, hN⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Step 2: For any `ε > 0`, find arbitrarily large windows `[M, M² - 1]` with `M² - M` hits.
  have hfreq : ∃ᶠ m in atTop, 1 / 2 - ε ≤ empiricalDensity (elementOutputSet
      (sqrtFallBackElementGenerator ℒ) x) (ℒ i_star) m := by
    rw [frequently_atTop]
    intro m₀
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / (2 * ε))
    rcases exists_range_subset_of_mem_sqrtFallBackStableIndices ℒ x
      ((le_max_right M₁ 2).trans (le_max_right (max N m₀) _)) with ⟨M, hM_ge, hwin⟩
    have hM2 : 2 ≤ M := ((le_max_right M₁ 2).trans (le_max_right _ _)).trans hM_ge
    refine ⟨2 * M ^ 2, by
      have := ((le_max_right N m₀).trans (le_max_left _ _)).trans hM_ge; nlinarith, ?_⟩
    have hint : ∀ n ∈ Icc M (M ^ 2 - 1), (sqrtFallBackElementGenerator ℒ).outputAt x n ∈
        canonicalPrefix (ℒ i_star) (2 * (n + 1)) := fun n hn ↦
      sqrtFallBackElementGenerator_outputAt_mem_canonicalPrefix hx
        (hN n ((((le_max_left N m₀).trans (le_max_left _ _)).trans hM_ge).trans (mem_Icc.mp hn).1))
        (hwin n hn)
    have h_interval_card : M ^ 2 - M = #(Icc M (M ^ 2 - 1)) := by
      have := Nat.le_self_pow two_ne_zero M; rw [Nat.card_Icc]; omega
    have hcard : M ^ 2 - M ≤ #((canonicalPrefix (ℒ i_star) (2 * M ^ 2)).filter
        (· ∈ elementOutputSet (sqrtFallBackElementGenerator ℒ) x)) := (h_interval_card.trans
      (card_image_of_injective _
        ((instIsNonRepeatingSqrtFallBackElementGenerator ℒ).injective_outputAt x)).symm).trans_le
      (card_le_card fun _ hw ↦ by
        rcases mem_image.mp hw with ⟨n, hn, rfl⟩
        rw [mem_Icc] at hn
        exact mem_filter.mpr ⟨canonicalPrefix_mono (ℒ i_star) (by omega)
          (hint n (mem_Icc.mpr hn)), mem_elementOutputSet_iff.mpr ⟨n, rfl⟩⟩)
    -- Step 3: Convert the prefix hit lower bound into an empirical density bound `≥ 1 / 2 - ε`.
    have h_density_eq :
        ((M ^ 2 - M : ℕ) : ℝ) / ((2 * M ^ 2 : ℕ) : ℝ) = 1 / 2 - 1 / (2 * (M : ℝ)) := by
      rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero M)]; push_cast; field_simp
    have h_inv_le_eps : 1 / (2 * (M : ℝ)) ≤ ε := by
      have hM₁_lt : 1 / (2 * ε) < (M : ℝ) := hM₁.trans_le
        (Nat.cast_le.mpr (((le_max_left M₁ 2).trans (le_max_right _ _)).trans hM_ge))
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity)).mp hM₁_lt
      linarith
    rw [empiricalDensity_eq_card_canonicalPrefix_div hx.isLanguage]
    exact (by linarith : 1 / 2 - ε ≤ ((M ^ 2 - M : ℕ) : ℝ) / ((2 * M ^ 2 : ℕ) : ℝ)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
  have hlimsup := le_limsup_of_frequently_le hfreq (isBoundedUnder_le_empiricalDensity _ (ℒ i_star))
  rw [elementUpperDensity_apply, upperDensity_def]
  exact sub_le_iff_le_add.mp hlimsup

end SqrtFallbackGenerator

section NoisyClosureDimension

open Finset

variable {U ι : Type*} [Fintype ι]

/-- Noisy version space `{i : ι | ((X : Set U) \ ℒ i).ncard ≤ n}` on a finite sample `X` at
noise budget `n` for a finite-index family `ℒ : ι → Set U`. -/
noncomputable def noisyVersionSpace (ℒ : ι → Set U) (X : Finset U) (n : ℕ) : Finset ι :=
  univ.filter (fun i ↦ ((X : Set U) \ ℒ i).ncard ≤ n)

/-- Definitional equation for `noisyVersionSpace`. -/
lemma noisyVersionSpace_def (ℒ : ι → Set U) (X : Finset U) (n : ℕ) :
    noisyVersionSpace ℒ X n = univ.filter (fun i ↦ ((X : Set U) \ ℒ i).ncard ≤ n) := by rfl

/-- On the empty sample `∅`, every index belongs to `noisyVersionSpace ℒ ∅ n`. -/
@[simp, grind =] lemma noisyVersionSpace_empty (ℒ : ι → Set U) (n : ℕ) :
    noisyVersionSpace ℒ ∅ n = univ := by ext i; simp [noisyVersionSpace]

/-- An index `i : ι` belongs to `noisyVersionSpace ℒ X n` if and only if
`((X : Set U) \ ℒ i).ncard ≤ n`. -/
@[simp, grind =] theorem mem_noisyVersionSpace {ℒ : ι → Set U} {X : Finset U} {n : ℕ} {i : ι} :
    i ∈ noisyVersionSpace ℒ X n ↔ ((X : Set U) \ ℒ i).ncard ≤ n := by simp [noisyVersionSpace]

/-- At zero noise budget `n = 0`, `noisyVersionSpace ℒ X 0` consists of all indices `i` with
`(X : Set U) ⊆ ℒ i`. -/
theorem mem_noisyVersionSpace_zero {ℒ : ι → Set U} {X : Finset U} {i : ι} :
    i ∈ noisyVersionSpace ℒ X 0 ↔ (X : Set U) ⊆ ℒ i := by
  rw [mem_noisyVersionSpace, Nat.le_zero,
    Set.ncard_eq_zero X.finite_toSet.sdiff, Set.sdiff_eq_empty]

/-- When membership in `ℒ i` is decidable, `i ∈ noisyVersionSpace ℒ X n` holds if and only if at
most `n` elements of `X` fail `ℒ i`. -/
theorem mem_noisyVersionSpace_iff_card_filter {ℒ : ι → Set U} {X : Finset U} {n : ℕ} {i : ι}
    [DecidablePred (· ∈ ℒ i)] :
    i ∈ noisyVersionSpace ℒ X n ↔ #(X.filter (· ∉ ℒ i)) ≤ n := by
  rw [mem_noisyVersionSpace]
  have heq : (X : Set U) \ ℒ i = ↑(X.filter (· ∉ ℒ i)) := by ext x; simp
  rw [heq, Set.ncard_coe_finset]

/-- Monotonicity of `noisyVersionSpace` with respect to the noise budget `n`. -/
@[gcongr] theorem noisyVersionSpace_mono_budget {ℒ : ι → Set U} {X : Finset U} {m n : ℕ}
    (hmn : m ≤ n) : noisyVersionSpace ℒ X m ⊆ noisyVersionSpace ℒ X n := fun _ hi ↦
  mem_noisyVersionSpace.mpr ((mem_noisyVersionSpace.mp hi).trans hmn)

/-- Antitonicity of `noisyVersionSpace` with respect to sample inclusion `X ⊆ Y`. -/
@[gcongr] theorem noisyVersionSpace_anti_sample {ℒ : ι → Set U} {X Y : Finset U} (hXY : X ⊆ Y)
    (n : ℕ) : noisyVersionSpace ℒ Y n ⊆ noisyVersionSpace ℒ X n := fun _ hi ↦
  mem_noisyVersionSpace.mpr ((Set.ncard_le_ncard
    (Set.sdiff_subset_sdiff_left (coe_subset.mpr hXY)) Y.finite_toSet.sdiff).trans
    (mem_noisyVersionSpace.mp hi))

/-- Noisy closure `⋂ i ∈ noisyVersionSpace ℒ X n, ℒ i` on a finite sample `X` at noise budget
`n`. -/
def noisyClosure (ℒ : ι → Set U) (X : Finset U) (n : ℕ) : Set U :=
  ⋂ i ∈ noisyVersionSpace ℒ X n, ℒ i

/-- Definitional equation for `noisyClosure`. -/
lemma noisyClosure_def (ℒ : ι → Set U) (X : Finset U) (n : ℕ) :
    noisyClosure ℒ X n = ⋂ i ∈ noisyVersionSpace ℒ X n, ℒ i := by rfl

/-- On the empty sample `∅`, `noisyClosure ℒ ∅ n` equals `collectionClosure ℒ`. -/
@[simp, grind =] lemma noisyClosure_empty (ℒ : ι → Set U) (n : ℕ) :
    noisyClosure ℒ ∅ n = collectionClosure ℒ := by
  ext u; simp [noisyClosure, mem_collectionClosure_iff]

/-- An element `u : U` belongs to `noisyClosure ℒ X n` if and only if `u ∈ ℒ i` for every index
`i ∈ noisyVersionSpace ℒ X n`. -/
theorem mem_noisyClosure {ℒ : ι → Set U} {X : Finset U} {n : ℕ} {u : U} :
    u ∈ noisyClosure ℒ X n ↔ ∀ i ∈ noisyVersionSpace ℒ X n, u ∈ ℒ i := by simp [noisyClosure]

/-- For every `i ∈ noisyVersionSpace ℒ X n`, `noisyClosure ℒ X n ⊆ ℒ i`. -/
theorem noisyClosure_subset_of_mem {ℒ : ι → Set U} {X : Finset U} {n : ℕ} {i : ι}
    (hi : i ∈ noisyVersionSpace ℒ X n) : noisyClosure ℒ X n ⊆ ℒ i := fun _ hu ↦
  mem_noisyClosure.mp hu i hi

/-- Monotonicity of `noisyClosure` with respect to sample inclusion `X ⊆ Y`. -/
@[gcongr] theorem noisyClosure_mono_sample {ℒ : ι → Set U} {X Y : Finset U} (hXY : X ⊆ Y)
    (n : ℕ) : noisyClosure ℒ X n ⊆ noisyClosure ℒ Y n := fun _ hu ↦
  mem_noisyClosure.mpr fun i hi ↦ mem_noisyClosure.mp hu i (noisyVersionSpace_anti_sample hXY n hi)

/-- Antitonicity of `noisyClosure` with respect to the noise budget `n`. -/
@[gcongr] theorem noisyClosure_anti_budget {ℒ : ι → Set U} {X : Finset U} {m n : ℕ}
    (hmn : m ≤ n) : noisyClosure ℒ X n ⊆ noisyClosure ℒ X m := fun _ hu ↦
  mem_noisyClosure.mpr fun i hi ↦ mem_noisyClosure.mp hu i (noisyVersionSpace_mono_budget hmn hi)

/-- Maximum finite intersection cardinality `d⋆(ℒ)` over non-empty index subsets `S : Finset ι`
whose intersection `⋂ i ∈ S, ℒ i` is finite. -/
noncomputable def maxFiniteIntersectionCard (ℒ : ι → Set U) : ℕ := by
  classical exact (univ.filter (fun S : Finset ι ↦ S.Nonempty ∧
    (⋂ i ∈ S, ℒ i).Finite)).sup (fun S ↦ (⋂ i ∈ S, ℒ i).ncard)

/-- Definitional equation for `maxFiniteIntersectionCard` under an explicit decidability
instance. -/
lemma maxFiniteIntersectionCard_def (ℒ : ι → Set U)
    [DecidablePred fun S : Finset ι ↦ S.Nonempty ∧ (⋂ i ∈ S, ℒ i).Finite] :
    maxFiniteIntersectionCard ℒ =
      (univ.filter (fun S : Finset ι ↦ S.Nonempty ∧ (⋂ i ∈ S, ℒ i).Finite)).sup
        (fun S ↦ (⋂ i ∈ S, ℒ i).ncard) := by
  dsimp [maxFiniteIntersectionCard]; congr 1; ext S; simp only [mem_filter]

/-- For every non-empty index subset `S : Finset ι` with finite intersection `⋂ i ∈ S, ℒ i`, its
`Set.ncard` is at most `maxFiniteIntersectionCard ℒ`. -/
theorem ncard_iInter_le_maxFiniteIntersectionCard {ℒ : ι → Set U} {S : Finset ι}
    (hne : S.Nonempty) (hfin : (⋂ i ∈ S, ℒ i).Finite) :
    (⋂ i ∈ S, ℒ i).ncard ≤ maxFiniteIntersectionCard ℒ := by
  classical
  rw [maxFiniteIntersectionCard_def]
  exact le_sup (f := fun T : Finset ι ↦ (⋂ i ∈ T, ℒ i).ncard)
    (mem_filter.mpr ⟨mem_univ S, hne, hfin⟩)

/-- For every non-empty index subset `S : Finset ι` with finite intersection `⋂ i ∈ S, ℒ i`, the
`Finset` cardinality `#hfin.toFinset` is at most `maxFiniteIntersectionCard ℒ`. -/
theorem card_toFinset_le_maxFiniteIntersectionCard {ℒ : ι → Set U} {S : Finset ι}
    (hne : S.Nonempty) (hfin : (⋂ i ∈ S, ℒ i).Finite) :
    #hfin.toFinset ≤ maxFiniteIntersectionCard ℒ :=
  (Set.ncard_eq_toFinset_card _ hfin).symm.trans_le
    (ncard_iInter_le_maxFiniteIntersectionCard hne hfin)

/-- `maxFiniteIntersectionCard ℒ` is at most `m` whenever every non-empty index subset
`S : Finset ι` with finite intersection `⋂ i ∈ S, ℒ i` has cardinality at most `m`. -/
theorem maxFiniteIntersectionCard_le {ℒ : ι → Set U} {m : ℕ}
    (h : ∀ S : Finset ι, S.Nonempty → ∀ hfin : (⋂ i ∈ S, ℒ i).Finite, #hfin.toFinset ≤ m) :
    maxFiniteIntersectionCard ℒ ≤ m := by
  classical
  rw [maxFiniteIntersectionCard_def]
  refine Finset.sup_le fun S hS ↦ ?_
  rcases (mem_filter.mp hS).2 with ⟨hne, hfin⟩
  exact (Set.ncard_eq_toFinset_card _ hfin).trans_le (h S hne hfin)

/-- When every non-empty index subset `S : Finset ι` has infinite intersection,
`maxFiniteIntersectionCard ℒ` equals `0`. -/
@[simp] theorem maxFiniteIntersectionCard_eq_zero_of_forall_infinite {ℒ : ι → Set U}
    (hinf : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, ℒ i).Infinite) :
    maxFiniteIntersectionCard ℒ = 0 :=
  Nat.eq_zero_of_le_zero (maxFiniteIntersectionCard_le fun S hne hfin ↦ (hinf S hne hfin).elim)

/-- Sample cardinality bound `#X ≤ n * Fintype.card ι + maxFiniteIntersectionCard ℒ` whenever the
noisy version space is non-empty and the noisy closure is finite. -/
theorem card_le_of_nonempty_noisyVersionSpace_of_finite_noisyClosure (ℒ : ι → Set U)
    (X : Finset U) (n : ℕ) (hne : (noisyVersionSpace ℒ X n).Nonempty)
    (hfin : (noisyClosure ℒ X n).Finite) :
    #X ≤ n * Fintype.card ι + maxFiniteIntersectionCard ℒ := by
  classical
  let V := noisyVersionSpace ℒ X n
  have hsub : X ⊆ hfin.toFinset ∪ V.biUnion (fun i ↦ X.filter (· ∉ ℒ i)) := fun x hx ↦ by
    by_cases hx_cl : x ∈ noisyClosure ℒ X n
    · exact mem_union_left _ (hfin.mem_toFinset.mpr hx_cl)
    · rw [mem_noisyClosure] at hx_cl; push Not at hx_cl; rcases hx_cl with ⟨i, hi, h⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hx, h⟩⟩)
  have hcard_bound : #X ≤ #hfin.toFinset + ∑ i ∈ V, #(X.filter (· ∉ ℒ i)) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hcard_cl : #hfin.toFinset ≤ maxFiniteIntersectionCard ℒ :=
    card_toFinset_le_maxFiniteIntersectionCard hne hfin
  have hsum_le : ∑ i ∈ V, #(X.filter (· ∉ ℒ i)) ≤ ∑ _ ∈ V, n :=
    sum_le_sum fun _ hi ↦ mem_noisyVersionSpace_iff_card_filter.mp hi
  simp only [sum_const, smul_eq_mul] at hsum_le
  have hsum := hsum_le.trans ((Nat.mul_le_mul_right n (card_le_univ V)).trans_eq
    (Nat.mul_comm (Fintype.card ι) n))
  omega

/-- Set of sample sizes `#X` having non-empty noisy version space and finite noisy closure for a
finite-index family `ℒ : ι → Set U` at noise budget `n`. -/
def noisyClosureDimSet (ℒ : ι → Set U) (n : ℕ) : Set ℕ :=
  {d : ℕ | ∃ X : Finset U, #X = d ∧ (noisyVersionSpace ℒ X n).Nonempty ∧
    (noisyClosure ℒ X n).Finite}

/-- Definitional equation for `noisyClosureDimSet`. -/
lemma noisyClosureDimSet_def (ℒ : ι → Set U) (n : ℕ) :
    noisyClosureDimSet ℒ n = {d : ℕ |
      ∃ X : Finset U, #X = d ∧ (noisyVersionSpace ℒ X n).Nonempty ∧
        (noisyClosure ℒ X n).Finite} := by rfl

/-- A natural number `d` belongs to `noisyClosureDimSet ℒ n` if and only if there exists a finite
sample `X : Finset U` of cardinality `d` with non-empty noisy version space and finite noisy
closure. -/
theorem mem_noisyClosureDimSet {ℒ : ι → Set U} {n d : ℕ} :
    d ∈ noisyClosureDimSet ℒ n ↔ ∃ X : Finset U, #X = d ∧ (noisyVersionSpace ℒ X n).Nonempty ∧
      (noisyClosure ℒ X n).Finite := by rfl

/-- `noisyClosureDimSet ℒ n` is always bounded above by `n * Fintype.card ι +
maxFiniteIntersectionCard ℒ`. -/
theorem bddAbove_noisyClosureDimSet (ℒ : ι → Set U) (n : ℕ) :
    BddAbove (noisyClosureDimSet ℒ n) :=
  ⟨n * Fintype.card ι + maxFiniteIntersectionCard ℒ, fun _ ⟨X, hd, hV, hfin⟩ ↦
    hd ▸ card_le_of_nonempty_noisyVersionSpace_of_finite_noisyClosure ℒ X n hV hfin⟩

/-- Noisy closure dimension `NC_n(ℒ)` of a finite-index family `ℒ : ι → Set U` at noise budget `n`.
-/
noncomputable def noisyClosureDim (ℒ : ι → Set U) (n : ℕ) : ℕ := sSup (noisyClosureDimSet ℒ n)

/-- Definitional equation for `noisyClosureDim`. -/
lemma noisyClosureDim_def (ℒ : ι → Set U) :
    noisyClosureDim ℒ = fun n ↦ sSup (noisyClosureDimSet ℒ n) := by rfl

/-- Evaluation of `noisyClosureDim ℒ` at noise budget `n`. -/
@[grind =] lemma noisyClosureDim_apply (ℒ : ι → Set U) (n : ℕ) :
    noisyClosureDim ℒ n = sSup (noisyClosureDimSet ℒ n) := by rfl

/-- Any finite sample `X : Finset U` with non-empty noisy version space and finite noisy closure has
cardinality at most `noisyClosureDim ℒ n`. -/
theorem le_noisyClosureDim {ℒ : ι → Set U} {X : Finset U} {n : ℕ}
    (hne : (noisyVersionSpace ℒ X n).Nonempty) (hfin : (noisyClosure ℒ X n).Finite) :
    #X ≤ noisyClosureDim ℒ n :=
  le_csSup (bddAbove_noisyClosureDimSet ℒ n) ⟨X, rfl, hne, hfin⟩

/-- Raman--Raman--Tewari bound
`noisyClosureDim ℒ n ≤ n * Fintype.card ι + maxFiniteIntersectionCard ℒ` on the noisy closure
dimension of a finite-index family `ℒ : ι → Set U`. -/
theorem noisyClosureDim_le (ℒ : ι → Set U) (n : ℕ) :
    noisyClosureDim ℒ n ≤ n * Fintype.card ι + maxFiniteIntersectionCard ℒ := by
  rw [noisyClosureDim_apply]
  rcases Set.eq_empty_or_nonempty (noisyClosureDimSet ℒ n) with hemp | hne
  exacts [hemp ▸ csSup_empty.trans_le (Nat.zero_le _), csSup_le hne fun _ ⟨X, hd, hV, hfin⟩ ↦
    hd ▸ card_le_of_nonempty_noisyVersionSpace_of_finite_noisyClosure ℒ X n hV hfin]

/-- For every finite sample `X : Finset U` with non-empty noisy version space and
`noisyClosureDim ℒ n < #X`, the noisy closure `noisyClosure ℒ X n` is infinite. -/
theorem infinite_noisyClosure_of_noisyClosureDim_lt (ℒ : ι → Set U) (X : Finset U) (n : ℕ)
    (hne : (noisyVersionSpace ℒ X n).Nonempty) (hlt : noisyClosureDim ℒ n < #X) :
    (noisyClosure ℒ X n).Infinite :=
  fun hfin ↦ not_le_of_gt hlt (le_noisyClosureDim hne hfin)

/-- Monotonicity of `noisyClosureDim` with respect to the noise budget `n`. -/
@[gcongr] theorem noisyClosureDim_mono {ℒ : ι → Set U} {m n : ℕ} (hmn : m ≤ n) :
    noisyClosureDim ℒ m ≤ noisyClosureDim ℒ n := by
  rw [noisyClosureDim_apply, noisyClosureDim_apply]
  rcases Set.eq_empty_or_nonempty (noisyClosureDimSet ℒ m) with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun d hd ↦ le_csSup (bddAbove_noisyClosureDimSet ℒ n) ?_
    rcases mem_noisyClosureDimSet.mp hd with ⟨X, rfl, hV, hfin⟩
    exact mem_noisyClosureDimSet.mpr ⟨X, rfl, hV.mono (noisyVersionSpace_mono_budget hmn),
      hfin.subset (noisyClosure_anti_budget hmn)⟩

end NoisyClosureDimension

section NoisyClosureWitnesses

open Finset

private lemma inter_even_zero_or_odd :
    ({k : ℕ | Even k} ∩ {k : ℕ | k = 0 ∨ Odd k} : Set ℕ) = {0} := by
  ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, even_iff_two_dvd,
    Nat.odd_iff]; omega

private lemma sdiff_range_even_zero_or_odd_one (m : ℕ) :
    ((range m : Set ℕ) \ {k : ℕ | k = 0 ∨ Odd k}).ncard ≤ (m - 1) / 2 := by
  have hsub : ((range m : Set ℕ) \ {k : ℕ | k = 0 ∨ Odd k}) ⊆
      ↑((range ((m - 1) / 2)).image (fun t ↦ 2 * t + 2)) := fun k hk ↦ by
    simp only [Set.mem_sdiff, mem_coe, mem_range, Set.mem_ofPred_eq, not_or, Nat.odd_iff] at hk
    simp only [mem_coe, mem_image, mem_range]
    exact ⟨k / 2 - 1, by omega, by omega⟩
  exact (Set.ncard_le_ncard hsub (finite_toSet _)).trans
    ((Set.ncard_coe_finset _).trans_le (card_image_le.trans_eq (card_range _)))

private lemma ncard_sdiff_range_even (m : ℕ) :
    ((range (2 * m) : Set ℕ) \ {k : ℕ | Even k}).ncard = m := by
  have heq : ((range (2 * m) : Set ℕ) \ {k : ℕ | Even k}) =
      ↑((range m).image (fun t ↦ 2 * t + 1)) := by
    ext k
    simp only [Set.mem_sdiff, mem_coe, mem_range, Set.mem_ofPred_eq, even_iff_two_dvd, mem_image]
    exact ⟨fun hk ↦ ⟨k / 2, by omega, by omega⟩, fun ⟨t, _ht, htk⟩ ↦ by omega⟩
  have hinj : Function.Injective (fun t : ℕ ↦ 2 * t + 1) := fun a b h ↦ by dsimp at h; omega
  rw [heq, Set.ncard_coe_finset, card_image_of_injective _ hinj, card_range]

/-- On the two-language parity family over `ℕ` indexed by `Fin 2` consisting of the even integers
and `{0} ∪ {2m + 1 | m : ℕ}`, the maximum finite intersection cardinality equals `1`. -/
theorem maxFiniteIntersectionCard_fin_two_even_odd :
    maxFiniteIntersectionCard
      (fun i : Fin 2 ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k}) = 1 := by
  let ℒ : Fin 2 → Set ℕ :=
    fun i ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k}
  have huniv : (⋂ i ∈ (univ : Finset (Fin 2)), ℒ i) = {0} := by
    rw [← inter_even_zero_or_odd]
    ext k; simp only [Set.mem_iInter, mem_univ, true_imp_iff, Fin.forall_fin_two, ℒ]; rfl
  refine le_antisymm (maxFiniteIntersectionCard_le fun S hne hfin ↦ ?_) ?_
  · by_cases h0 : (0 : Fin 2) ∈ S
    · by_cases h1 : (1 : Fin 2) ∈ S
      · have hsub : (⋂ i ∈ S, ℒ i) ⊆ {0} := by
          rw [← inter_even_zero_or_odd]
          exact fun k hk ↦ ⟨Set.mem_iInter₂.mp hk 0 h0, Set.mem_iInter₂.mp hk 1 h1⟩
        exact (card_le_card fun k hk ↦ mem_singleton.mpr (hsub (hfin.mem_toFinset.mp hk))).trans
          (by simp)
      · have hS0 : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
        have hinf : (⋂ i ∈ S, ℒ i).Infinite :=
          Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
            (fun a b hab ↦ by dsimp at hab; omega) fun m ↦ by rw [hS0]; simp [ℒ]
        exact (hinf hfin).elim
    · have h1 : (1 : Fin 2) ∈ S := by
        rcases hne with ⟨i, hi⟩; fin_cases i
        exacts [(h0 hi).elim, hi]
      have hS1 : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      have hinf : (⋂ i ∈ S, ℒ i).Infinite :=
        Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
          (fun a b hab ↦ by dsimp at hab; omega) fun m ↦ by rw [hS1]; simp [ℒ, Odd]
      exact (hinf hfin).elim
  · have hfin : (⋂ i ∈ (univ : Finset (Fin 2)), ℒ i).Finite := huniv ▸ Set.finite_singleton 0
    have hle := ncard_iInter_le_maxFiniteIntersectionCard (ℒ := ℒ) univ_nonempty hfin
    rwa [huniv, Set.ncard_singleton] at hle

/-- For every noise budget `n : ℕ`, the two-language parity family on `Fin 2` attains the
Raman--Raman--Tewari upper bound `noisyClosureDim ℒ n = 2 * n + 1`. -/
theorem noisyClosureDim_fin_two_even_odd (n : ℕ) :
    noisyClosureDim
      (fun i : Fin 2 ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k}) n =
      2 * n + 1 := by
  let ℒ : Fin 2 → Set ℕ :=
    fun i ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k}
  have hupper : noisyClosureDim ℒ n ≤ 2 * n + 1 := by
    have h := noisyClosureDim_le ℒ n
    rw [Fintype.card_fin, maxFiniteIntersectionCard_fin_two_even_odd] at h
    omega
  have h0_mem : (0 : Fin 2) ∈ noisyVersionSpace ℒ (range (2 * n + 1)) n := by
    rw [mem_noisyVersionSpace]
    have hsub : ((range (2 * n + 1) : Set ℕ) \ ℒ 0) ⊆ (range (2 * n) : Set ℕ) \ {k : ℕ | Even k} :=
      fun k hk ↦ by
        simp only [Set.mem_sdiff, mem_coe, mem_range, ℒ, ↓reduceIte, Set.mem_ofPred_eq,
          even_iff_two_dvd] at hk ⊢
        exact ⟨by omega, hk.2⟩
    exact (Set.ncard_le_ncard hsub
      (finite_toSet _).sdiff).trans_eq (ncard_sdiff_range_even n)
  have h1_mem : (1 : Fin 2) ∈ noisyVersionSpace ℒ (range (2 * n + 1)) n :=
    mem_noisyVersionSpace.mpr ((sdiff_range_even_zero_or_odd_one (2 * n + 1)).trans_eq (by omega))
  have hcl : noisyClosure ℒ (range (2 * n + 1)) n = {0} := by
    rw [← inter_even_zero_or_odd]; ext k; simp only [mem_noisyClosure, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h 0 h0_mem, h 1 h1_mem⟩, fun ⟨hk0, hk1⟩ i _ ↦ by fin_cases i <;> assumption⟩
  have hlower : 2 * n + 1 ≤ noisyClosureDim ℒ n := by
    have := le_noisyClosureDim ⟨0, h0_mem⟩ (hcl ▸ Set.finite_singleton 0)
    rwa [card_range] at this
  exact le_antisymm hupper hlower

/-- At sample `{0, ..., 2n + 1}`, index `1` belongs to `noisyVersionSpace` for the two-language
parity family at noise budget `n`. -/
theorem mem_noisyVersionSpace_fin_two_even_odd (n : ℕ) :
    (1 : Fin 2) ∈ noisyVersionSpace
      (fun i : Fin 2 ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k})
      (range (2 * n + 2)) n :=
  mem_noisyVersionSpace.mpr ((sdiff_range_even_zero_or_odd_one (2 * n + 2)).trans_eq (by omega))

/-- At sample `{0, ..., 2n + 1}`, index `0` does not belong to `noisyVersionSpace` for the
two-language parity family at noise budget `n`. -/
theorem notMem_noisyVersionSpace_fin_two_even_odd (n : ℕ) :
    (0 : Fin 2) ∉ noisyVersionSpace
      (fun i : Fin 2 ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k})
      (range (2 * n + 2)) n := by
  rw [mem_noisyVersionSpace]; simp only [↓reduceIte]
  have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [h2, ncard_sdiff_range_even (n + 1)]
  omega

/-- At sample `{0, ..., 2n + 1}` of size `2n + 2 > noisyClosureDim ℒ n`, the noisy closure of the
two-language parity family is infinite. -/
theorem infinite_noisyClosure_fin_two_even_odd (n : ℕ) :
    (noisyClosure
      (fun i : Fin 2 ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k})
      (range (2 * n + 2)) n).Infinite :=
  infinite_noisyClosure_of_noisyClosureDim_lt _ (range (2 * n + 2)) n
    ⟨1, mem_noisyVersionSpace_fin_two_even_odd n⟩
    (by rw [noisyClosureDim_fin_two_even_odd, card_range]; omega)

end NoisyClosureWitnesses

section Examples

open Finset

-- Sanity check: `kmMembershipElementGenerator` generates in the limit on the tail family.
example :
    let ℒ : ℕ → Set ℕ := fun i ↦ {k : ℕ | i ≤ k}
    GeneratesInLimitElement (kmMembershipElementGenerator (decideMembership ℒ)) ℒ :=
  generatesInLimitElement_kmMembershipElementGenerator

-- Sanity check: noisy version space and closure monotonicity on the two-language parity family.
example :
    let ℒ : Fin 2 → Set ℕ :=
      fun i ↦ if i = 0 then {k : ℕ | Even k} else {k : ℕ | k = 0 ∨ Odd k}
    (0 : Fin 2) ∉ noisyVersionSpace ℒ (range 2) 0 ∧
      (1 : Fin 2) ∈ noisyVersionSpace ℒ (range 2) 0 ∧
      (noisyClosure ℒ (range 2) 0).Infinite := by
  refine ⟨notMem_noisyVersionSpace_fin_two_even_odd 0,
    mem_noisyVersionSpace_fin_two_even_odd 0,
    infinite_noisyClosure_fin_two_even_odd 0⟩

end Examples

end PaperLib.LanguageIdentification
