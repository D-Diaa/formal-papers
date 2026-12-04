module

public import PaperLib.Optimization.AdaptiveSubmodular.Greedy

/-!
# Coin-Tested Execution Trace and Deferred-Decision Identities for Hereditary Greedy

This module develops the coin-tested candidate set and pre-test observation map for the
Bernoulli-subsampled weighted hereditary adaptive greedy policy `hereditaryGreedySampled`, proving
the two exact deferred-decision charging identities and the unfiltered rejected-item terminal
marginal bounds:

* **Coin-tested trace (`deferredTestedSet`, `deferredTestedObs`)**: all candidate items tested by
  the independent `Bernoulli(σ)` coins (`selectedSet ⊔ deferredRejectedSet`) together with the
  partial realization `ψ_e` observed right before each candidate `e` is coin-tested, its
  sub-realization bound `deferredTestedObs_le_finalObs`, positivity
  `condMarginal_deferredTestedObs_pos`, and agreement `deferredTestedObs_deferredStepItem` with
  `deferredStepObs` along `deferredSelectedList`.
* **Exact deferred-decision identities**:
  `expectedUtility_hereditaryGreedySampled_sub_eq_mul_tested` and
  `one_sub_mul_expectedUtility_hereditaryGreedySampled_sub_eq_mul_rejected`, holding for arbitrary
  objectives `(f, p)`, constraint families `ℱ`, weights `w`, and `0 ≤ σ ≤ 1`.
* **Unfiltered rejected-item terminal marginal bounds**:
  `mul_unfiltered_rejected_le_one_sub_mul_gain` and `mul_unfiltered_rejected_le_gain` under
  `IsAdaptiveSubmodular f p`.

## Main declarations

* `AdaptiveSubmodular.deferredTestedSet`, `AdaptiveSubmodular.deferredTestedObs`,
  `AdaptiveSubmodular.deferredTestedObs_le_finalObs`,
  `AdaptiveSubmodular.condMarginal_deferredTestedObs_pos`,
  `AdaptiveSubmodular.notMem_dom_finalObs_of_mem_deferredRejectedSet`,
  `AdaptiveSubmodular.condMarginal_finalObs_le_deferredTestedObs`,
  `AdaptiveSubmodular.deferredTestedObs_deferredStepItem`,
  `AdaptiveSubmodular.sum_selectedSet_condMarginal_deferredTestedObs`.
* `AdaptiveSubmodular.expectedUtility_hereditaryGreedySampled_sub_eq_mul_tested`,
  `AdaptiveSubmodular.one_sub_mul_expectedUtility_hereditaryGreedySampled_sub_eq_mul_rejected`.
* `AdaptiveSubmodular.mul_unfiltered_rejected_le_one_sub_mul_gain`,
  `AdaptiveSubmodular.mul_unfiltered_rejected_le_gain`.
-/

public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

private lemma ofRestrict_dom_eq_self_aux {α β : Type*} {ψ : PartialRealization α β} {φ : α → β}
    (hψ : ψ.ConsistentWith φ) : PartialRealization.ofRestrict ψ.dom φ = ψ :=
  PartialRealization.eq_of_le_of_dom_subset
    (PartialRealization.le_of_dom_subset_of_consistentWith Finset.Subset.rfl
      (PartialRealization.ofRestrict_consistentWith_self _ φ) hψ)
    Finset.Subset.rfl

section TestedTrace
variable {E O : Type*} [Fintype E] [Fintype O]

/-- Finite set of all candidate items coin-tested during the deferred-decision greedy execution on
`Finset.univ` starting at `⊥` under Bernoulli realization `S` and outcome realization `φ`,
partitioned into `(hereditaryGreedyDet f p ℱ w S).selectedSet φ` and
`deferredRejectedSet f p ℱ w S φ`. -/
noncomputable def deferredTestedSet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) : Finset E := by
  classical
  exact (hereditaryGreedyDet f p ℱ w S).selectedSet φ ∪ deferredRejectedSet f p ℱ w S φ

/-- Membership characterization for `deferredTestedSet`: an item is coin-tested if and only if it
is either selected by `hereditaryGreedyDet` or placed into `deferredRejectedSet`. -/
@[simp, grind =]
theorem mem_deferredTestedSet_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    {ℱ : Set (Finset E)} {w : E → ℝ} {S : Finset E} {φ : E → O} {e : E} :
    e ∈ deferredTestedSet f p ℱ w S φ ↔
      e ∈ (hereditaryGreedyDet f p ℱ w S).selectedSet φ ∨
        e ∈ deferredRejectedSet f p ℱ w S φ := by
  unfold deferredTestedSet
  classical
  exact Finset.mem_union

/-- With `[DecidableEq E]`, `deferredTestedSet` equals the union of the selected set of
`hereditaryGreedyDet` and `deferredRejectedSet`. -/
theorem deferredTestedSet_eq_union [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    deferredTestedSet f p ℱ w S φ =
      (hereditaryGreedyDet f p ℱ w S).selectedSet φ ∪ deferredRejectedSet f p ℱ w S φ := by
  ext e
  simp only [mem_deferredTestedSet_iff, Finset.mem_union]

/-- Every item selected by `hereditaryGreedyDet` belongs to `deferredTestedSet`. -/
theorem subset_deferredTestedSet_selectedSet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (hereditaryGreedyDet f p ℱ w S).selectedSet φ ⊆ deferredTestedSet f p ℱ w S φ :=
  fun _ he ↦ mem_deferredTestedSet_iff.mpr (Or.inl he)

/-- Every item in `deferredRejectedSet` belongs to `deferredTestedSet`. -/
theorem subset_deferredTestedSet_deferredRejectedSet (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    deferredRejectedSet f p ℱ w S φ ⊆ deferredTestedSet f p ℱ w S φ :=
  fun _ he ↦ mem_deferredTestedSet_iff.mpr (Or.inr he)

/-- Because the selected set and `deferredRejectedSet` are disjoint, the cardinality of
`deferredTestedSet` equals the sum of their cardinalities. -/
@[simp]
theorem card_deferredTestedSet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (deferredTestedSet f p ℱ w S φ).card =
      ((hereditaryGreedyDet f p ℱ w S).selectedSet φ).card +
        (deferredRejectedSet f p ℱ w S φ).card := by
  classical
  rw [deferredTestedSet_eq_union,
    Finset.card_union_of_disjoint (disjoint_selectedSet_deferredRejectedSet f p ℱ w S φ)]

/-- Every rejected item in `deferredRejectedSet` lies outside the observed domain of the terminal
partial realization `(hereditaryGreedyDet f p ℱ w S).finalObs φ`. -/
theorem notMem_dom_finalObs_of_mem_deferredRejectedSet {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} {ℱ : Set (Finset E)} {w : E → ℝ} {S : Finset E} {φ : E → O} {e : E}
    (he : e ∈ deferredRejectedSet f p ℱ w S φ) :
    e ∉ ((hereditaryGreedyDet f p ℱ w S).finalObs φ).dom := by
  rw [(hereditaryGreedyDet f p ℱ w S).dom_finalObs φ]
  exact Finset.disjoint_right.mp (disjoint_selectedSet_deferredRejectedSet f p ℱ w S φ) he

private noncomputable def deferredTestedObsAux (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) :
    ℕ → Finset E → Finset E → PartialRealization E O → (E → O) → E → PartialRealization E O
  | 0, _, _, _, _, _ => ⊥
  | n + 1, U, S, ψ, φ, z => by
      classical
      exact if hF : (greedyCandidates f p ℱ U ψ).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
        if z = e then ψ
        else if e ∈ S then
          deferredTestedObsAux f p ℱ w n (U.erase e) S (ψ.extend e (φ e)) φ z
        else deferredTestedObsAux f p ℱ w n (U.erase e) S ψ φ z
      else ⊥

/-- Pre-test partial realization `ψ_e` observed right before candidate item `e` is coin-tested
during the deferred-decision greedy execution on `Finset.univ` starting at `⊥` (returning `⊥` if
`e` is never coin-tested). -/
noncomputable def deferredTestedObs (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) (e : E) :
    PartialRealization E O :=
  deferredTestedObsAux f p ℱ w (Fintype.card E) Finset.univ S ⊥ φ e

section PoolHelpers
variable (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)

private noncomputable def poolSel (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) : List E :=
  deferredSelAux f p ℱ w U.card U S ψ φ

private noncomputable def poolRej (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) : Finset E :=
  deferredRejAux f p ℱ w U.card U S ψ φ

private noncomputable def poolTestedObs (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) (x : E) : PartialRealization E O :=
  deferredTestedObsAux f p ℱ w U.card U S ψ φ x

private lemma deferredSelAux_zero (U S : Finset E) (ψ : PartialRealization E O) (φ : E → O) :
    deferredSelAux f p ℱ w 0 U S ψ φ = [] := rfl

private lemma deferredSelAux_succ (n : ℕ) (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) :
    deferredSelAux f p ℱ w (n + 1) U S ψ φ = (by
      classical
      exact if hF : (greedyCandidates f p ℱ U ψ).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
        if e ∈ S then e :: deferredSelAux f p ℱ w n (U.erase e) S (ψ.extend e (φ e)) φ
        else deferredSelAux f p ℱ w n (U.erase e) S ψ φ
      else []) := rfl

private lemma deferredRejAux_zero (U S : Finset E) (ψ : PartialRealization E O) (φ : E → O) :
    deferredRejAux f p ℱ w 0 U S ψ φ = ∅ := rfl

private lemma deferredRejAux_succ (n : ℕ) (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) :
    deferredRejAux f p ℱ w (n + 1) U S ψ φ = (by
      classical
      exact if hF : (greedyCandidates f p ℱ U ψ).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
        if e ∈ S then deferredRejAux f p ℱ w n (U.erase e) S (ψ.extend e (φ e)) φ
        else insert e (deferredRejAux f p ℱ w n (U.erase e) S ψ φ)
      else ∅) := rfl

private lemma deferredSelectedList_eq_poolSel (S : Finset E) (φ : E → O) :
    deferredSelectedList f p ℱ w S φ = poolSel f p ℱ w Finset.univ S ⊥ φ := by
  unfold poolSel; rw [Finset.card_univ]; rfl

private lemma deferredRejectedSet_eq_poolRej (S : Finset E) (φ : E → O) :
    deferredRejectedSet f p ℱ w S φ = poolRej f p ℱ w Finset.univ S ⊥ φ := by
  unfold poolRej; rw [Finset.card_univ]; rfl

private lemma deferredTestedObs_eq_poolTestedObs (S : Finset E) (φ : E → O) (x : E) :
    deferredTestedObs f p ℱ w S φ x = poolTestedObs f p ℱ w Finset.univ S ⊥ φ x := by
  unfold deferredTestedObs poolTestedObs; rw [Finset.card_univ]

private lemma poolSel_of_not_nonempty (U S : Finset E) (ψ : PartialRealization E O) (φ : E → O)
    (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    poolSel f p ℱ w U S ψ φ = [] := by
  unfold poolSel
  cases U.card with
  | zero => exact deferredSelAux_zero f p ℱ w U S ψ φ
  | succ n => rw [deferredSelAux_succ]; simp [hF]

private lemma poolSel_of_nonempty [DecidableEq E] (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    poolSel f p ℱ w U S ψ φ =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      if e ∈ S then e :: poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ
      else poolSel f p ℱ w (U.erase e) S ψ φ := by
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hcard := (Finset.card_erase_add_one
    (greedyCandidates_subset f p ℱ U ψ (argmaxScore_mem _ _ hF) : e ∈ U)).symm
  unfold poolSel; conv_lhs => rw [hcard]
  rw [deferredSelAux_succ]; simp only [hF, ↓reduceDIte]; convert rfl

private lemma poolRej_of_not_nonempty (U S : Finset E) (ψ : PartialRealization E O) (φ : E → O)
    (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    poolRej f p ℱ w U S ψ φ = ∅ := by
  unfold poolRej
  cases U.card with
  | zero => exact deferredRejAux_zero f p ℱ w U S ψ φ
  | succ n => rw [deferredRejAux_succ]; simp [hF]

private lemma poolRej_of_nonempty [DecidableEq E] (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    poolRej f p ℱ w U S ψ φ =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      if e ∈ S then poolRej f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ
      else insert e (poolRej f p ℱ w (U.erase e) S ψ φ) := by
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hcard := (Finset.card_erase_add_one
    (greedyCandidates_subset f p ℱ U ψ (argmaxScore_mem _ _ hF) : e ∈ U)).symm
  unfold poolRej; conv_lhs => rw [hcard]
  rw [deferredRejAux_succ]; simp only [hF, ↓reduceDIte]; convert rfl

private lemma poolTestedObs_of_not_nonempty (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) (x : E) (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    poolTestedObs f p ℱ w U S ψ φ x = ⊥ := by
  unfold poolTestedObs
  cases U.card <;> simp [deferredTestedObsAux, hF]

private lemma poolTestedObs_of_nonempty [DecidableEq E] (U S : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) (z : E)
    (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    poolTestedObs f p ℱ w U S ψ φ z =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      if z = e then ψ
      else if e ∈ S then poolTestedObs f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ z
      else poolTestedObs f p ℱ w (U.erase e) S ψ φ z := by
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hcard := (Finset.card_erase_add_one
    (greedyCandidates_subset f p ℱ U ψ (argmaxScore_mem _ _ hF) : e ∈ U)).symm
  unfold poolTestedObs; conv_lhs => rw [hcard]
  simp only [deferredTestedObsAux, hF, ↓reduceDIte]
  convert rfl

private lemma pool_basic [DecidableEq E] (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) :
    (poolSel f p ℱ w U S ψ φ).toFinset =
        (hereditaryGreedyTree f p ℱ w (U ∩ S) ψ).selectedSet φ ∧
      (poolSel f p ℱ w U S ψ φ).toFinset ⊆ U ∧
      poolRej f p ℱ w U S ψ φ ⊆ U ∧
      Disjoint (poolSel f p ℱ w U S ψ φ).toFinset (poolRej f p ℱ w U S ψ φ) ∧
      (∀ x, x ∉ (poolSel f p ℱ w U S ψ φ).toFinset ∪ poolRej f p ℱ w U S ψ φ →
        poolTestedObs f p ℱ w U S ψ φ x = ⊥) ∧
      (∀ x ∈ (poolSel f p ℱ w U S ψ φ).toFinset ∪ poolRej f p ℱ w U S ψ φ,
        0 < condMarginal f p x (poolTestedObs f p ℱ w U S ψ φ x) ∧
          insert x (poolTestedObs f p ℱ w U S ψ φ x).dom ∈ ℱ) := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦
      (poolSel f p ℱ w U S ψ φ).toFinset =
          (hereditaryGreedyTree f p ℱ w (U ∩ S) ψ).selectedSet φ ∧
        (poolSel f p ℱ w U S ψ φ).toFinset ⊆ U ∧
        poolRej f p ℱ w U S ψ φ ⊆ U ∧
        Disjoint (poolSel f p ℱ w U S ψ φ).toFinset (poolRej f p ℱ w U S ψ φ) ∧
        (∀ x, x ∉ (poolSel f p ℱ w U S ψ φ).toFinset ∪ poolRej f p ℱ w U S ψ φ →
          poolTestedObs f p ℱ w U S ψ φ x = ⊥) ∧
        (∀ x ∈ (poolSel f p ℱ w U S ψ φ).toFinset ∪ poolRej f p ℱ w U S ψ φ,
          0 < condMarginal f p x (poolTestedObs f p ℱ w U S ψ φ x) ∧
            insert x (poolTestedObs f p ℱ w U S ψ φ x).dom ∈ ℱ))
    (fun U ψ hF ↦ by
      have hFS : ¬ (greedyCandidates f p ℱ (U ∩ S) ψ).Nonempty := by
        rw [greedyCandidates_inter]
        exact fun ⟨x, hx⟩ ↦ hF ⟨x, (Finset.mem_inter.mp hx).1⟩
      rw [poolSel_of_not_nonempty f p ℱ w U S ψ φ hF,
        poolRej_of_not_nonempty f p ℱ w U S ψ φ hF,
        hereditaryGreedyTree_of_not_nonempty f p ℱ w (U ∩ S) ψ hFS]
      simp [poolTestedObs_of_not_nonempty f p ℱ w U S ψ φ _ hF])
    (fun U ψ hF heU he_memℱ he_pos ih ↦ ?_) U ψ
  set e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
    with he_def
  have he_cand : e ∈ greedyCandidates f p ℱ U ψ := argmaxScore_mem _ _ hF
  rw [poolSel_of_nonempty f p ℱ w U S ψ φ hF, poolRej_of_nonempty f p ℱ w U S ψ φ hF]
  dsimp only; rw [← he_def]
  by_cases heS : e ∈ S
  · obtain ⟨hiia_ih, hsel, hrej, hdj, hbot, hpos⟩ := ih (ψ.extend e (φ e))
    have he_inter : e ∈ greedyCandidates f p ℱ (U ∩ S) ψ := by
      rw [greedyCandidates_inter]; exact Finset.mem_inter.mpr ⟨he_cand, heS⟩
    have hFS : (greedyCandidates f p ℱ (U ∩ S) ψ).Nonempty := ⟨e, he_inter⟩
    have hsub : greedyCandidates f p ℱ (U ∩ S) ψ ⊆ greedyCandidates f p ℱ U ψ := by
      rw [greedyCandidates_inter]; exact Finset.inter_subset_left
    have hiia := argmaxScore_eq_of_subset (fun x ↦ condMarginal f p x ψ / w x) hFS hF hsub he_inter
    have herase_inter : U.erase e ∩ S = (U ∩ S).erase e := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    simp only [heS, ↓reduceIte, List.toFinset_cons]
    refine ⟨?_, Finset.insert_subset heU (hsel.trans (Finset.erase_subset _ U)),
      hrej.trans (Finset.erase_subset _ U),
      Finset.disjoint_insert_left.mpr ⟨fun hm ↦ Finset.notMem_erase _ U (hrej hm), hdj⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hiia_ih, hereditaryGreedyTree_of_nonempty f p ℱ w (U ∩ S) ψ hFS, DetTree.selectedSet_pick]
      rw [hiia, ← he_def, herase_inter]
    · have hxe : x ≠ e := by rintro rfl; exact hx (by simp)
      have hx' : x ∉ (poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset ∪
          poolRej f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ :=
        fun hm ↦ hx (by simp only [Finset.mem_union, Finset.mem_insert] at hm ⊢; tauto)
      rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF]; dsimp only; rw [← he_def]
      simp [hxe, heS, hbot x hx']
    · rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF]; dsimp only; rw [← he_def]
      by_cases hxe : x = e
      · subst hxe; simp [he_pos, he_memℱ]
      · have hx' : x ∈ (poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset ∪
            poolRej f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
          simp only [Finset.mem_union, Finset.mem_insert, hxe, false_or] at hx ⊢; exact hx
        simp [hxe, heS, hpos x hx']
  · obtain ⟨hiia_ih, hsel, hrej, hdj, hbot, hpos⟩ := ih ψ
    have herase_inter : U.erase e ∩ S = U ∩ S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hxU⟩, hxS⟩ ↦ ⟨hxU, hxS⟩,
        fun ⟨hxU, hxS⟩ ↦ ⟨⟨fun hxe ↦ heS (hxe ▸ hxS), hxU⟩, hxS⟩⟩
    simp only [heS, ↓reduceIte]
    refine ⟨by rw [hiia_ih, herase_inter], hsel.trans (Finset.erase_subset _ U),
      Finset.insert_subset heU (hrej.trans (Finset.erase_subset _ U)),
      Finset.disjoint_insert_right.mpr ⟨fun hm ↦ Finset.notMem_erase _ U (hsel hm), hdj⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxe : x ≠ e := by rintro rfl; exact hx (by simp)
      have hx' : x ∉ (poolSel f p ℱ w (U.erase e) S ψ φ).toFinset ∪
          poolRej f p ℱ w (U.erase e) S ψ φ :=
        fun hm ↦ hx (by simp only [Finset.mem_union, Finset.mem_insert] at hm ⊢; tauto)
      rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF]; dsimp only; rw [← he_def]
      simp [hxe, heS, hbot x hx']
    · rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF]; dsimp only; rw [← he_def]
      by_cases hxe : x = e
      · subst hxe; simp [he_pos, he_memℱ]
      · have hx' : x ∈ (poolSel f p ℱ w (U.erase e) S ψ φ).toFinset ∪
            poolRej f p ℱ w (U.erase e) S ψ φ := by
          simp only [Finset.mem_union, Finset.mem_insert, hxe, false_or] at hx ⊢; exact hx
        simp [hxe, heS, hpos x hx']

private lemma pool_obs_consistent_and_step [DecidableEq E] (U S : Finset E)
    {ψ : PartialRealization E O} {φ : E → O} (hψ : ψ.ConsistentWith φ)
    (hdisj : Disjoint U ψ.dom) :
    (∀ x : E, (poolTestedObs f p ℱ w U S ψ φ x).ConsistentWith φ ∧
      (poolTestedObs f p ℱ w U S ψ φ x).dom ⊆ ψ.dom ∪ (poolSel f p ℱ w U S ψ φ).toFinset ∧
      x ∉ (poolTestedObs f p ℱ w U S ψ φ x).dom) ∧
    (∀ i : Fin (poolSel f p ℱ w U S ψ φ).length,
      poolTestedObs f p ℱ w U S ψ φ ((poolSel f p ℱ w U S ψ φ).get i) =
        PartialRealization.ofRestrict
          (ψ.dom ∪ ((poolSel f p ℱ w U S ψ φ).take i.val).toFinset) φ) := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ ψ.ConsistentWith φ → Disjoint U ψ.dom →
      (∀ x : E, (poolTestedObs f p ℱ w U S ψ φ x).ConsistentWith φ ∧
        (poolTestedObs f p ℱ w U S ψ φ x).dom ⊆ ψ.dom ∪ (poolSel f p ℱ w U S ψ φ).toFinset ∧
        x ∉ (poolTestedObs f p ℱ w U S ψ φ x).dom) ∧
      (∀ i : Fin (poolSel f p ℱ w U S ψ φ).length,
        poolTestedObs f p ℱ w U S ψ φ ((poolSel f p ℱ w U S ψ φ).get i) =
          PartialRealization.ofRestrict
            (ψ.dom ∪ ((poolSel f p ℱ w U S ψ φ).take i.val).toFinset) φ))
    (fun U ψ hF _ _ ↦ ⟨fun x ↦ by
        rw [poolTestedObs_of_not_nonempty f p ℱ w U S ψ φ x hF]
        exact ⟨PartialRealization.bot_consistentWith φ, Finset.empty_subset _,
          Finset.notMem_empty x⟩,
      fun i ↦ False.elim (Nat.not_lt_zero i.val
        (by simpa [poolSel_of_not_nonempty f p ℱ w U S ψ φ hF] using i.isLt))⟩)
    (fun U ψ hF heU _ _ ih hψ hdisj ↦ ?_) U ψ hψ hdisj
  set e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
    with he_def
  have he_not : e ∉ ψ.dom := Finset.disjoint_left.mp hdisj heU
  have hsel := poolSel_of_nonempty f p ℱ w U S ψ φ hF
  by_cases heS : e ∈ S
  · have hsel_eq : poolSel f p ℱ w U S ψ φ =
        e :: poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
      rw [hsel]; dsimp only; rw [← he_def]; simp [heS]
    have hext_cons := (PartialRealization.extend_consistentWith_iff he_not).mpr ⟨hψ, rfl⟩
    have hdisj' : Disjoint (U.erase e) (ψ.extend e (φ e)).dom := by
      rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase e U, hdisj.mono_left (Finset.erase_subset e U)⟩
    obtain ⟨hobs_ih, hstep_ih⟩ := ih (ψ.extend e (φ e)) hext_cons hdisj'
    refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
    · rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF, hsel_eq]; dsimp only; rw [← he_def]
      by_cases hxe : x = e
      · subst hxe; simp only [↓reduceIte]; exact ⟨hψ, Finset.subset_union_left, he_not⟩
      · simp only [hxe, heS, ↓reduceIte, List.toFinset_cons]
        obtain ⟨hc, hd, hnm⟩ := hobs_ih x
        have hdom_eq : (ψ.extend e (φ e)).dom ∪
            (poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset =
            ψ.dom ∪ insert e (poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset := by
          simp only [PartialRealization.dom_extend, Finset.insert_union, Finset.union_insert]
        exact ⟨hc, hdom_eq ▸ hd, hnm⟩
    · revert i; rw [hsel_eq]; intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, List.take_zero,
          List.toFinset_nil, Finset.union_empty, ofRestrict_dom_eq_self_aux hψ]
        rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ e hF]; dsimp only; rw [← he_def]; simp
      · let x := (poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).get j
        have hx_mem : x ∈ (poolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset :=
          List.mem_toFinset.mpr (List.get_mem _ j)
        have hxe : x ≠ e := Finset.ne_of_mem_erase
          ((pool_basic f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).2.1 hx_mem)
        simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ,
          List.take_succ_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union,
          ← PartialRealization.dom_extend (o := φ e)]
        change poolTestedObs f p ℱ w U S ψ φ x = _
        rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF]; dsimp only; rw [← he_def]
        simp only [hxe, heS, ↓reduceIte]; exact hstep_ih j
  · have hsel_eq : poolSel f p ℱ w U S ψ φ = poolSel f p ℱ w (U.erase e) S ψ φ := by
      rw [hsel]; dsimp only; rw [← he_def]; simp [heS]
    obtain ⟨hobs_ih, hstep_ih⟩ := ih ψ hψ (hdisj.mono_left (Finset.erase_subset e U))
    refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
    · rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF, hsel_eq]; dsimp only; rw [← he_def]
      by_cases hxe : x = e
      · subst hxe; simp only [↓reduceIte]; exact ⟨hψ, Finset.subset_union_left, he_not⟩
      · simp only [hxe, heS, ↓reduceIte]; exact hobs_ih x
    · revert i; rw [hsel_eq]; intro i
      let x := (poolSel f p ℱ w (U.erase e) S ψ φ).get i
      have hx_mem : x ∈ (poolSel f p ℱ w (U.erase e) S ψ φ).toFinset :=
        List.mem_toFinset.mpr (List.get_mem _ i)
      have hxe : x ≠ e := Finset.ne_of_mem_erase
        ((pool_basic f p ℱ w (U.erase e) S ψ φ).2.1 hx_mem)
      change poolTestedObs f p ℱ w U S ψ φ x = _
      rw [poolTestedObs_of_nonempty f p ℱ w U S ψ φ x hF]; dsimp only; rw [← he_def]
      simp only [hxe, heS, ↓reduceIte]; exact hstep_ih i

private lemma pool_congr_inter [DecidableEq E] (U : Finset E) {S₁ S₂ : Finset E}
    (hinter : U ∩ S₁ = U ∩ S₂) (ψ : PartialRealization E O) (φ : E → O) :
    poolRej f p ℱ w U S₁ ψ φ = poolRej f p ℱ w U S₂ ψ φ ∧
      ∀ x, poolTestedObs f p ℱ w U S₁ ψ φ x = poolTestedObs f p ℱ w U S₂ ψ φ x := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ U ∩ S₁ = U ∩ S₂ →
      poolRej f p ℱ w U S₁ ψ φ = poolRej f p ℱ w U S₂ ψ φ ∧
        ∀ x, poolTestedObs f p ℱ w U S₁ ψ φ x = poolTestedObs f p ℱ w U S₂ ψ φ x)
    (fun U ψ hF _ ↦ ⟨by rw [poolRej_of_not_nonempty f p ℱ w U S₁ ψ φ hF,
        poolRej_of_not_nonempty f p ℱ w U S₂ ψ φ hF],
      fun x ↦ by rw [poolTestedObs_of_not_nonempty f p ℱ w U S₁ ψ φ x hF,
        poolTestedObs_of_not_nonempty f p ℱ w U S₂ ψ φ x hF]⟩)
    (fun U ψ hF heU _ _ ih hinter ↦ ?_) U ψ hinter
  set e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
    with he_def
  have hiff : e ∈ S₁ ↔ e ∈ S₂ := by
    have h1 : e ∈ U ∩ S₁ ↔ e ∈ U ∩ S₂ := by rw [hinter]
    exact ⟨fun h ↦ (Finset.mem_inter.mp (h1.mp (Finset.mem_inter.mpr ⟨heU, h⟩))).2,
      fun h ↦ (Finset.mem_inter.mp (h1.mpr (Finset.mem_inter.mpr ⟨heU, h⟩))).2⟩
  have hinter' : U.erase e ∩ S₁ = U.erase e ∩ S₂ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    by_cases hxe : x = e
    · simp [hxe]
    · have hx1 : x ∈ U ∩ S₁ ↔ x ∈ U ∩ S₂ := by rw [hinter]
      simp only [Finset.mem_inter] at hx1; tauto
  rw [poolRej_of_nonempty f p ℱ w U S₁ ψ φ hF, poolRej_of_nonempty f p ℱ w U S₂ ψ φ hF]
  dsimp only; rw [← he_def]
  by_cases heS₁ : e ∈ S₁
  · obtain ⟨hr, ho⟩ := ih (ψ.extend e (φ e)) hinter'
    refine ⟨by simp [heS₁, hiff.mp heS₁, hr], fun x ↦ ?_⟩
    rw [poolTestedObs_of_nonempty f p ℱ w U S₁ ψ φ x hF,
      poolTestedObs_of_nonempty f p ℱ w U S₂ ψ φ x hF]; dsimp only; rw [← he_def]
    by_cases hxe : x = e
    · simp [hxe]
    · simp [hxe, heS₁, hiff.mp heS₁, ho x]
  · have heS₂ : e ∉ S₂ := fun h ↦ heS₁ (hiff.mpr h)
    obtain ⟨hr, ho⟩ := ih ψ hinter'
    refine ⟨by simp [heS₁, heS₂, hr], fun x ↦ ?_⟩
    rw [poolTestedObs_of_nonempty f p ℱ w U S₁ ψ φ x hF,
      poolTestedObs_of_nonempty f p ℱ w U S₂ ψ φ x hF]; dsimp only; rw [← he_def]
    by_cases hxe : x = e
    · simp [hxe]
    · simp [hxe, heS₁, heS₂, ho x]

private lemma deferredTestedSet_eq_pool_union [DecidableEq E] (S : Finset E) (φ : E → O) :
    deferredTestedSet f p ℱ w S φ =
      (poolSel f p ℱ w Finset.univ S ⊥ φ).toFinset ∪ poolRej f p ℱ w Finset.univ S ⊥ φ := by
  have hiia := (pool_basic f p ℱ w Finset.univ S ⊥ φ).1
  rw [Finset.univ_inter] at hiia
  rw [deferredTestedSet_eq_union, selectedSet_hereditaryGreedyDet_eq, ← hiia,
    deferredRejectedSet_eq_poolRej]

end PoolHelpers

/-- For any item `e` outside `deferredTestedSet`, `deferredTestedObs` evaluates to `⊥`. -/
@[simp]
theorem deferredTestedObs_of_notMem {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    {ℱ : Set (Finset E)} {w : E → ℝ} {S : Finset E} {φ : E → O} {e : E}
    (he : e ∉ deferredTestedSet f p ℱ w S φ) :
    deferredTestedObs f p ℱ w S φ e = ⊥ := by
  classical
  rw [deferredTestedSet_eq_pool_union] at he
  rw [deferredTestedObs_eq_poolTestedObs]
  exact (pool_basic f p ℱ w Finset.univ S ⊥ φ).2.2.2.2.1 e he

/-- For every item `e : E`, `deferredTestedObs f p ℱ w S φ e` is consistent with `φ`. -/
theorem deferredTestedObs_consistentWith (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) (e : E) :
    (deferredTestedObs f p ℱ w S φ e).ConsistentWith φ := by
  classical
  rw [deferredTestedObs_eq_poolTestedObs]
  exact ((pool_obs_consistent_and_step f p ℱ w Finset.univ S
    (PartialRealization.bot_consistentWith φ) (by simp)).1 e).1

/-- For every item `e : E`, the pre-test partial realization `deferredTestedObs f p ℱ w S φ e` is a
sub-realization of the terminal partial realization `(hereditaryGreedyDet f p ℱ w S).finalObs φ`. -/
theorem deferredTestedObs_le_finalObs (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) (e : E) :
    deferredTestedObs f p ℱ w S φ e ≤ (hereditaryGreedyDet f p ℱ w S).finalObs φ := by
  classical
  rw [finalObs_hereditaryGreedyDet_eq, PartialRealization.le_ofRestrict_iff]
  refine ⟨?_, deferredTestedObs_consistentWith f p ℱ w S φ e⟩
  rw [deferredTestedObs_eq_poolTestedObs, selectedSet_hereditaryGreedyDet_eq]
  have hiia := (pool_basic f p ℱ w Finset.univ S ⊥ φ).1
  rw [Finset.univ_inter] at hiia
  have hsub := ((pool_obs_consistent_and_step f p ℱ w Finset.univ S
    (PartialRealization.bot_consistentWith φ) (by simp)).1 e).2.1
  simpa only [PartialRealization.dom_bot, Finset.empty_union, hiia] using hsub

/-- No item `e : E` belongs to the domain of its own pre-test partial realization
`deferredTestedObs f p ℱ w S φ e`. -/
@[simp]
theorem notMem_dom_deferredTestedObs (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) (e : E) :
    e ∉ (deferredTestedObs f p ℱ w S φ e).dom := by
  classical
  rw [deferredTestedObs_eq_poolTestedObs]
  exact ((pool_obs_consistent_and_step f p ℱ w Finset.univ S
    (PartialRealization.bot_consistentWith φ) (by simp)).1 e).2.2

/-- Every coin-tested item `e ∈ deferredTestedSet f p ℱ w S φ` has strictly positive conditional
marginal utility at its pre-test partial realization `deferredTestedObs f p ℱ w S φ e`. -/
theorem condMarginal_deferredTestedObs_pos {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    {ℱ : Set (Finset E)} {w : E → ℝ} {S : Finset E} {φ : E → O} {e : E}
    (he : e ∈ deferredTestedSet f p ℱ w S φ) :
    0 < condMarginal f p e (deferredTestedObs f p ℱ w S φ e) := by
  classical
  rw [deferredTestedSet_eq_pool_union] at he
  rw [deferredTestedObs_eq_poolTestedObs]
  exact ((pool_basic f p ℱ w Finset.univ S ⊥ φ).2.2.2.2.2 e he).1

/-- Adjoining any coin-tested item `e ∈ deferredTestedSet f p ℱ w S φ` to the domain of its
pre-test partial realization `deferredTestedObs f p ℱ w S φ e` yields a member of `ℱ`. -/
theorem insert_dom_deferredTestedObs_mem [DecidableEq E] {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} {ℱ : Set (Finset E)} {w : E → ℝ} {S : Finset E} {φ : E → O} {e : E}
    (he : e ∈ deferredTestedSet f p ℱ w S φ) :
    insert e (deferredTestedObs f p ℱ w S φ e).dom ∈ ℱ := by
  rw [deferredTestedSet_eq_pool_union] at he
  rw [deferredTestedObs_eq_poolTestedObs]
  exact ((pool_basic f p ℱ w Finset.univ S ⊥ φ).2.2.2.2.2 e he).2

/-- Under `IsAdaptiveSubmodular f p` and `φ ∈ p.support`, every rejected item
`e ∈ deferredRejectedSet f p ℱ w S φ` has terminal conditional marginal utility at most its
pre-test conditional marginal utility at `deferredTestedObs f p ℱ w S φ e`. -/
theorem condMarginal_finalObs_le_deferredTestedObs
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    {ℱ : Set (Finset E)} {w : E → ℝ} {S : Finset E} {φ : E → O} (hφ : φ ∈ p.support)
    {e : E} (he : e ∈ deferredRejectedSet f p ℱ w S φ) :
    condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ) ≤
      condMarginal f p e (deferredTestedObs f p ℱ w S φ e) :=
  hf.condMarginal_le (deferredTestedObs_le_finalObs f p ℱ w S φ e)
    (probConsistent_pos_iff.mpr
      ⟨φ, hφ, (hereditaryGreedyDet f p ℱ w S).finalObs_consistentWith_self φ⟩)
    (notMem_dom_finalObs_of_mem_deferredRejectedSet he)

/-- Along `deferredSelectedList`, the pre-test partial realization `deferredTestedObs` at the
`i`-th selected item `deferredStepItem ... i` coincides with `deferredStepObs ... i.castSucc`. -/
theorem deferredTestedObs_deferredStepItem
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (S : Finset E) (φ : E → O) (i : Fin (deferredSelectedList f p ℱ w S φ).length) :
    deferredTestedObs f p ℱ w S φ (deferredStepItem f p ℱ w S φ i) =
      deferredStepObs f p ℱ w S φ i.castSucc := by
  classical
  have hstep := (pool_obs_consistent_and_step f p ℱ w Finset.univ S
    (PartialRealization.bot_consistentWith φ) (by simp)).2
  have hL := deferredSelectedList_eq_poolSel f p ℱ w S φ
  let i' : Fin (poolSel f p ℱ w Finset.univ S ⊥ φ).length := i.cast (congrArg List.length hL)
  have hget : deferredStepItem f p ℱ w S φ i = (poolSel f p ℱ w Finset.univ S ⊥ φ).get i' := by
    change (deferredSelectedList f p ℱ w S φ).get i = _
    simp only [List.get_eq_getElem, i', Fin.val_cast, hL]
  have hpref : deferredPrefixFinset f p ℱ w S φ i.castSucc =
      ((poolSel f p ℱ w Finset.univ S ⊥ φ).take i'.val).toFinset := by
    have htake : ((deferredSelectedList f p ℱ w S φ).take i.val).toFinset =
        ((poolSel f p ℱ w Finset.univ S ⊥ φ).take i'.val).toFinset := by
      simp only [i', Fin.val_cast, hL]
    rw [← htake]
    ext x
    change x ∈ (by
        classical
        exact ((deferredSelectedList f p ℱ w S φ).take i.castSucc.val).toFinset) ↔
      x ∈ ((deferredSelectedList f p ℱ w S φ).take i.val).toFinset
    simp [Fin.val_castSucc]
  rw [deferredTestedObs_eq_poolTestedObs, hget, hstep i']
  change _ = PartialRealization.ofRestrict (deferredPrefixFinset f p ℱ w S φ i.castSucc) φ
  rw [hpref, PartialRealization.dom_bot, Finset.empty_union]

/-- Pathwise equality between summing pre-test conditional marginals over the selected set of
`hereditaryGreedyDet` and summing step conditional marginals along `deferredSelectedList`. -/
theorem sum_selectedSet_condMarginal_deferredTestedObs
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (S : Finset E) (φ : E → O) :
    ∑ e ∈ (hereditaryGreedyDet f p ℱ w S).selectedSet φ,
        condMarginal f p e (deferredTestedObs f p ℱ w S φ e) =
      ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
        condMarginal f p (deferredStepItem f p ℱ w S φ i)
          (deferredStepObs f p ℱ w S φ i.castSucc) := by
  classical
  let L := deferredSelectedList f p ℱ w S φ
  let g : E → ℝ := fun e ↦ condMarginal f p e (deferredTestedObs f p ℱ w S φ e)
  have hsel_eq : (hereditaryGreedyDet f p ℱ w S).selectedSet φ = L.toFinset := by
    rw [selectedSet_hereditaryGreedyDet_eq]
    have hiia := (pool_basic f p ℱ w Finset.univ S ⊥ φ).1
    rw [Finset.univ_inter, ← deferredSelectedList_eq_poolSel] at hiia
    exact hiia.symm
  have hlist_fin : (L.map g).sum = ∑ i : Fin L.length, g (L.get i) := by
    have hmap : L.map g = List.ofFn (fun i : Fin L.length ↦ g (L.get i)) :=
      List.ext_getElem (by simp) (fun n hn1 hn2 ↦ by simp)
    rw [hmap, List.sum_ofFn]
  rw [hsel_eq, List.sum_toFinset g (nodup_deferredSelectedList f p ℱ w S φ), hlist_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change g (deferredStepItem f p ℱ w S φ i) = _
  dsimp only [g]
  rw [deferredTestedObs_deferredStepItem]

end TestedTrace

/-! ### Exact deferred-decision charging identities and unfiltered rejected-item bounds -/

section DeferredIdentities

private def bernPowWt {α : Type*} (σ : ℝ) (U T : Finset α) : ℝ :=
  σ ^ T.card * (1 - σ) ^ (U.card - T.card)

private lemma sum_powerset_bernPowWt_eq_one {α : Type*} (σ : ℝ) (U : Finset α) :
    ∑ T ∈ U.powerset, bernPowWt σ U T = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [bernPowWt]
  | @insert e U he ih =>
    rw [Finset.sum_powerset_insert he, ← Finset.sum_add_distrib]
    have hstep : ∀ T ∈ U.powerset,
        bernPowWt σ (insert e U) T + bernPowWt σ (insert e U) (insert e T) =
          bernPowWt σ U T := fun T hT ↦ by
      have hTU := Finset.mem_powerset.mp hT
      have heT : e ∉ T := fun h ↦ he (hTU h)
      have hcard := Finset.card_le_card hTU
      have hs1 : (insert e U).card - T.card = (U.card - T.card) + 1 := by
        rw [Finset.card_insert_of_notMem he]; omega
      have hs2 : (insert e U).card - (insert e T).card = U.card - T.card := by
        rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem heT]; omega
      dsimp only [bernPowWt]
      rw [hs1, hs2, Finset.card_insert_of_notMem heT, pow_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl hstep, ih]

private lemma sum_powerset_bernPowWt_split {α : Type*} [DecidableEq α] {U : Finset α}
    {e : α} (he : e ∈ U) (σ : ℝ) (G : Finset α → ℝ) :
    ∑ T ∈ U.powerset, bernPowWt σ U T * G T =
      ∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
        ((1 - σ) * G T + σ * G (insert e T)) := by
  conv_lhs => rw [← Finset.insert_erase he]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase e U), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTU := Finset.mem_powerset.mp hT
  have heT : e ∉ T := fun h ↦ Finset.notMem_erase e U (hTU h)
  have hcard := Finset.card_le_card hTU
  have hUcard : U.card = (U.erase e).card + 1 := (Finset.card_erase_add_one he).symm
  have hs1 : U.card - T.card = ((U.erase e).card - T.card) + 1 := by omega
  have hs2 : U.card - (insert e T).card = (U.erase e).card - T.card := by
    rw [Finset.card_insert_of_notMem heT]; omega
  simp only [bernPowWt, Finset.insert_erase he]
  rw [hs1, hs2, Finset.card_insert_of_notMem heT, pow_succ, pow_succ]; ring

private lemma sum_bernPowWt_linear {α : Type*} {U : Finset α} {σ : ℝ} (c : ℝ)
    (A B : Finset α → ℝ) :
    (∑ T ∈ U.powerset, bernPowWt σ U T * (c + (1 - σ) * A T + σ * B T)) =
      c + (1 - σ) * (∑ T ∈ U.powerset, bernPowWt σ U T * A T) +
        σ * (∑ T ∈ U.powerset, bernPowWt σ U T * B T) := by
  have hc : ∀ T ∈ U.powerset, bernPowWt σ U T * (c + (1 - σ) * A T + σ * B T) =
      bernPowWt σ U T * c + (1 - σ) * (bernPowWt σ U T * A T) + σ * (bernPowWt σ U T * B T) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_powerset_bernPowWt_eq_one, one_mul, ← Finset.mul_sum, ← Finset.mul_sum]

section Charging
variable {E O : Type*} [Fintype E] [Fintype O]

private noncomputable def poolSelMarginalSum [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U T : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) : ℝ :=
  ∑ x ∈ (poolSel f p ℱ w U T ψ φ).toFinset,
    condMarginal f p x (poolTestedObs f p ℱ w U T ψ φ x)

private noncomputable def poolTestedMarginalSum [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U T : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) : ℝ :=
  ∑ x ∈ (poolSel f p ℱ w U T ψ φ).toFinset ∪ poolRej f p ℱ w U T ψ φ,
    condMarginal f p x (poolTestedObs f p ℱ w U T ψ φ x)

private lemma pool_sel_sum_eq_mul_tested_sum [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (σ : ℝ) (U : Finset E) (ψ : PartialRealization E O) (φ : E → O) :
    ∑ T ∈ U.powerset, bernPowWt σ U T * poolSelMarginalSum f p ℱ w U T ψ φ =
      σ * ∑ T ∈ U.powerset, bernPowWt σ U T * poolTestedMarginalSum f p ℱ w U T ψ φ := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦
      ∑ T ∈ U.powerset, bernPowWt σ U T * poolSelMarginalSum f p ℱ w U T ψ φ =
        σ * ∑ T ∈ U.powerset, bernPowWt σ U T * poolTestedMarginalSum f p ℱ w U T ψ φ)
    (fun U ψ hF ↦ by
      simp [poolSelMarginalSum, poolTestedMarginalSum,
        poolSel_of_not_nonempty f p ℱ w U _ ψ φ hF,
        poolRej_of_not_nonempty f p ℱ w U _ ψ φ hF])
    (fun U ψ hF heU _ _ ih ↦ ?_) U ψ
  set e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
    with he_def
  rw [sum_powerset_bernPowWt_split heU σ (fun T ↦ poolSelMarginalSum f p ℱ w U T ψ φ),
    sum_powerset_bernPowWt_split heU σ (fun T ↦ poolTestedMarginalSum f p ℱ w U T ψ φ)]
  have hinter_ins : ∀ T : Finset E, U.erase e ∩ insert e T = U.erase e ∩ T := fun T ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
    by_cases hxe : x = e <;> simp [hxe]
  have hsel_T : ∀ T ∈ (U.erase e).powerset,
      poolSelMarginalSum f p ℱ w U T ψ φ =
        poolSelMarginalSum f p ℱ w (U.erase e) T ψ φ := fun T hT ↦ by
    have heT : e ∉ T := fun h ↦ Finset.notMem_erase e U (Finset.mem_powerset.mp hT h)
    have hsub := (pool_basic f p ℱ w (U.erase e) T ψ φ).2.1
    dsimp only [poolSelMarginalSum]
    rw [poolSel_of_nonempty f p ℱ w U T ψ φ hF]; dsimp only; rw [← he_def]
    simp only [heT, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxe : x ≠ e := Finset.ne_of_mem_erase (hsub hx)
    rw [poolTestedObs_of_nonempty f p ℱ w U T ψ φ x hF]; dsimp only; rw [← he_def]
    simp [hxe, heT]
  have hsel_ins : ∀ T ∈ (U.erase e).powerset,
      poolSelMarginalSum f p ℱ w U (insert e T) ψ φ =
        condMarginal f p e ψ +
          poolSelMarginalSum f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ := fun T _ ↦ by
    let ψ' := ψ.extend e (φ e)
    have hsel_c : (poolSel f p ℱ w (U.erase e) (insert e T) ψ' φ).toFinset =
        (poolSel f p ℱ w (U.erase e) T ψ' φ).toFinset := by
      rw [(pool_basic f p ℱ w (U.erase e) (insert e T) ψ' φ).1,
        (pool_basic f p ℱ w (U.erase e) T ψ' φ).1, hinter_ins T]
    have ho_c := (pool_congr_inter f p ℱ w (U.erase e) (hinter_ins T) ψ' φ).2
    have hsub := (pool_basic f p ℱ w (U.erase e) T ψ' φ).2.1
    have he_not_sel : e ∉ (poolSel f p ℱ w (U.erase e) T ψ' φ).toFinset :=
      fun hm ↦ Finset.notMem_erase e U (hsub hm)
    dsimp only [poolSelMarginalSum]
    rw [poolSel_of_nonempty f p ℱ w U (insert e T) ψ φ hF]; dsimp only; rw [← he_def]
    simp only [Finset.mem_insert_self, ↓reduceIte, List.toFinset_cons]
    rw [hsel_c, Finset.sum_insert he_not_sel]
    congr 1
    · rw [poolTestedObs_of_nonempty f p ℱ w U (insert e T) ψ φ e hF]
      dsimp only; rw [← he_def]; simp
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxe : x ≠ e := Finset.ne_of_mem_erase (hsub hx)
      rw [poolTestedObs_of_nonempty f p ℱ w U (insert e T) ψ φ x hF]; dsimp only; rw [← he_def]
      simp [hxe, ho_c x, ψ']
  have htest_T : ∀ T ∈ (U.erase e).powerset,
      poolTestedMarginalSum f p ℱ w U T ψ φ =
        condMarginal f p e ψ + poolTestedMarginalSum f p ℱ w (U.erase e) T ψ φ := fun T hT ↦ by
    have heT : e ∉ T := fun h ↦ Finset.notMem_erase e U (Finset.mem_powerset.mp hT h)
    have hsub_u : (poolSel f p ℱ w (U.erase e) T ψ φ).toFinset ∪
        poolRej f p ℱ w (U.erase e) T ψ φ ⊆ U.erase e :=
      Finset.union_subset (pool_basic f p ℱ w (U.erase e) T ψ φ).2.1
        (pool_basic f p ℱ w (U.erase e) T ψ φ).2.2.1
    have he_not_u : e ∉ (poolSel f p ℱ w (U.erase e) T ψ φ).toFinset ∪
        poolRej f p ℱ w (U.erase e) T ψ φ := fun hm ↦ Finset.notMem_erase e U (hsub_u hm)
    dsimp only [poolTestedMarginalSum]
    rw [poolSel_of_nonempty f p ℱ w U T ψ φ hF, poolRej_of_nonempty f p ℱ w U T ψ φ hF]
    dsimp only; rw [← he_def]
    simp only [heT, ↓reduceIte, Finset.union_insert, Finset.sum_insert he_not_u]
    congr 1
    · rw [poolTestedObs_of_nonempty f p ℱ w U T ψ φ e hF]; dsimp only; rw [← he_def]; simp
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxe : x ≠ e := Finset.ne_of_mem_erase (hsub_u hx)
      rw [poolTestedObs_of_nonempty f p ℱ w U T ψ φ x hF]; dsimp only; rw [← he_def]
      simp [hxe, heT]
  have htest_ins : ∀ T ∈ (U.erase e).powerset,
      poolTestedMarginalSum f p ℱ w U (insert e T) ψ φ =
        condMarginal f p e ψ +
          poolTestedMarginalSum f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ := fun T _ ↦ by
    let ψ' := ψ.extend e (φ e)
    have hsel_c : (poolSel f p ℱ w (U.erase e) (insert e T) ψ' φ).toFinset =
        (poolSel f p ℱ w (U.erase e) T ψ' φ).toFinset := by
      rw [(pool_basic f p ℱ w (U.erase e) (insert e T) ψ' φ).1,
        (pool_basic f p ℱ w (U.erase e) T ψ' φ).1, hinter_ins T]
    obtain ⟨hrej_c, ho_c⟩ := pool_congr_inter f p ℱ w (U.erase e) (hinter_ins T) ψ' φ
    have hsub_u : (poolSel f p ℱ w (U.erase e) T ψ' φ).toFinset ∪
        poolRej f p ℱ w (U.erase e) T ψ' φ ⊆ U.erase e :=
      Finset.union_subset (pool_basic f p ℱ w (U.erase e) T ψ' φ).2.1
        (pool_basic f p ℱ w (U.erase e) T ψ' φ).2.2.1
    have he_not_u : e ∉ (poolSel f p ℱ w (U.erase e) T ψ' φ).toFinset ∪
        poolRej f p ℱ w (U.erase e) T ψ' φ := fun hm ↦ Finset.notMem_erase e U (hsub_u hm)
    dsimp only [poolTestedMarginalSum]
    rw [poolSel_of_nonempty f p ℱ w U (insert e T) ψ φ hF,
      poolRej_of_nonempty f p ℱ w U (insert e T) ψ φ hF]; dsimp only; rw [← he_def]
    simp only [Finset.mem_insert_self, ↓reduceIte, List.toFinset_cons]
    rw [hsel_c, hrej_c, Finset.insert_union, Finset.sum_insert he_not_u]
    congr 1
    · rw [poolTestedObs_of_nonempty f p ℱ w U (insert e T) ψ φ e hF]
      dsimp only; rw [← he_def]; simp
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxe : x ≠ e := Finset.ne_of_mem_erase (hsub_u hx)
      rw [poolTestedObs_of_nonempty f p ℱ w U (insert e T) ψ φ x hF]; dsimp only; rw [← he_def]
      simp [hxe, ho_c x, ψ']
  have hLHS : (∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
      ((1 - σ) * poolSelMarginalSum f p ℱ w U T ψ φ +
        σ * poolSelMarginalSum f p ℱ w U (insert e T) ψ φ)) =
      σ * condMarginal f p e ψ +
      (1 - σ) * (∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
        poolSelMarginalSum f p ℱ w (U.erase e) T ψ φ) +
      σ * (∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
        poolSelMarginalSum f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ) := by
    refine (Finset.sum_congr rfl fun T hT ↦ ?_).trans (sum_bernPowWt_linear _ _ _)
    rw [hsel_T T hT, hsel_ins T hT]; ring
  have hRHS : (∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
      ((1 - σ) * poolTestedMarginalSum f p ℱ w U T ψ φ +
        σ * poolTestedMarginalSum f p ℱ w U (insert e T) ψ φ)) =
      condMarginal f p e ψ +
      (1 - σ) * (∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
        poolTestedMarginalSum f p ℱ w (U.erase e) T ψ φ) +
      σ * (∑ T ∈ (U.erase e).powerset, bernPowWt σ (U.erase e) T *
        poolTestedMarginalSum f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ) := by
    refine (Finset.sum_congr rfl fun T hT ↦ ?_).trans (sum_bernPowWt_linear _ _ _)
    rw [htest_T T hT, htest_ins T hT]; ring
  rw [hLHS, hRHS, ih ψ, ih (ψ.extend e (φ e))]
  ring

private lemma bernoulli_sel_sum_eq_mul_tested_sum
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (φ : E → O) :
    ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ e ∈ (hereditaryGreedyDet f p ℱ w S).selectedSet φ,
          condMarginal f p e (deferredTestedObs f p ℱ w S φ e) =
      σ * ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ e ∈ deferredTestedSet f p ℱ w S φ,
          condMarginal f p e (deferredTestedObs f p ℱ w S φ e) := by
  classical
  have hmain := pool_sel_sum_eq_mul_tested_sum f p ℱ w σ Finset.univ ⊥ φ
  rw [Finset.powerset_univ] at hmain
  have hL : (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ e ∈ (hereditaryGreedyDet f p ℱ w S).selectedSet φ,
        condMarginal f p e (deferredTestedObs f p ℱ w S φ e)) =
      ∑ S : Finset E, bernPowWt σ Finset.univ S *
        poolSelMarginalSum f p ℱ w Finset.univ S ⊥ φ := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [bernoulliSubsetPMF_toReal h0 h1 S]
    have hiia := (pool_basic f p ℱ w Finset.univ S ⊥ φ).1
    rw [Finset.univ_inter] at hiia
    dsimp only [bernPowWt, poolSelMarginalSum]
    rw [Finset.card_univ, selectedSet_hereditaryGreedyDet_eq, ← hiia]
    simp_rw [deferredTestedObs_eq_poolTestedObs]
  have hR : (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ e ∈ deferredTestedSet f p ℱ w S φ,
        condMarginal f p e (deferredTestedObs f p ℱ w S φ e)) =
      ∑ S : Finset E, bernPowWt σ Finset.univ S *
        poolTestedMarginalSum f p ℱ w Finset.univ S ⊥ φ := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [bernoulliSubsetPMF_toReal h0 h1 S]
    dsimp only [bernPowWt, poolTestedMarginalSum]
    rw [Finset.card_univ, deferredTestedSet_eq_pool_union]
    simp_rw [deferredTestedObs_eq_poolTestedObs]
  rw [hL, hR, hmain]

private lemma sum_comm_mul {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ) (g : α → β → ℝ) :
    (∑ x : α, a x * ∑ y : β, b y * g x y) = ∑ y : β, b y * ∑ x : α, a x * g x y := by
  have h1 : ∀ x : α, a x * ∑ y : β, b y * g x y = ∑ y : β, a x * (b y * g x y) :=
    fun x ↦ Finset.mul_sum Finset.univ _ (a x)
  have h2 : ∀ y : β, b y * ∑ x : α, a x * g x y = ∑ x : α, a x * (b y * g x y) := fun y ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- **First Deferred-Decision Identity for `hereditaryGreedySampled`**: for any objective `f`,
prior `p`, constraint family `ℱ`, weights `w`, and sampling probability `0 ≤ σ ≤ 1`, the expected
gain of `hereditaryGreedySampled f p ℱ w σ` over `emptyExpected f p` equals `σ` times the expected
sum of pre-test conditional marginals over all coin-tested items `deferredTestedSet`. -/
theorem expectedUtility_hereditaryGreedySampled_sub_eq_mul_tested [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p =
      σ * ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ deferredTestedSet f p ℱ w S φ,
            condMarginal f p e (deferredTestedObs f p ℱ w S φ e) := by
  rw [expectedUtility_hereditaryGreedySampled_sub_emptyExpected]
  simp_rw [← sum_selectedSet_condMarginal_deferredTestedObs]
  rw [sum_comm_mul]
  conv_rhs => rw [sum_comm_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [bernoulli_sel_sum_eq_mul_tested_sum f p ℱ w h0 h1 φ]
  ring

/-- **Second Deferred-Decision Identity for `hereditaryGreedySampled`**: for any objective `f`,
prior `p`, constraint family `ℱ`, weights `w`, and sampling probability `0 ≤ σ ≤ 1`, `(1 - σ)`
times the expected gain of `hereditaryGreedySampled f p ℱ w σ` over `emptyExpected f p` equals `σ`
times the expected sum of pre-test conditional marginals over all rejected items
`deferredRejectedSet`. -/
theorem one_sub_mul_expectedUtility_hereditaryGreedySampled_sub_eq_mul_rejected
    [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (1 - σ) * ((hereditaryGreedySampled f p ℱ w σ).expectedUtility f p -
        emptyExpected f p) =
      σ * ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ deferredRejectedSet f p ℱ w S φ,
            condMarginal f p e (deferredTestedObs f p ℱ w S φ e) := by
  have hfirst := expectedUtility_hereditaryGreedySampled_sub_eq_mul_tested f p ℱ w h0 h1
  have hgain_sel : (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p =
      ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ (hereditaryGreedyDet f p ℱ w S).selectedSet φ,
            condMarginal f p e (deferredTestedObs f p ℱ w S φ e) := by
    rw [expectedUtility_hereditaryGreedySampled_sub_emptyExpected]
    simp_rw [sum_selectedSet_condMarginal_deferredTestedObs]
  have hsplit : (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ deferredTestedSet f p ℱ w S φ,
          condMarginal f p e (deferredTestedObs f p ℱ w S φ e)) =
      ((hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p) +
      ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ deferredRejectedSet f p ℱ w S φ,
            condMarginal f p e (deferredTestedObs f p ℱ w S φ e) := by
    rw [hgain_sel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [← mul_add, deferredTestedSet_eq_union,
      Finset.sum_union (disjoint_selectedSet_deferredRejectedSet f p ℱ w S φ)]
  rw [hsplit] at hfirst
  linarith

/-- **Unfiltered `(1 - σ)` Rejected-Item Terminal Marginal Bound**: for any adaptive submodular
`(f, p)` and `0 ≤ σ ≤ 1`, `σ` times the expected sum of terminal conditional marginals over all
rejected items `deferredRejectedSet` is at most `(1 - σ)` times the expected gain of
`hereditaryGreedySampled`. -/
theorem mul_unfiltered_rejected_le_one_sub_mul_gain [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) (w : E → ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ deferredRejectedSet f p ℱ w S φ,
          condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) ≤
    (1 - σ) * ((hereditaryGreedySampled f p ℱ w σ).expectedUtility f p -
      emptyExpected f p) := by
  rw [one_sub_mul_expectedUtility_hereditaryGreedySampled_sub_eq_mul_rejected f p ℱ w h0 h1]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun φ _ ↦ ?_) ENNReal.toReal_nonneg) h0
  by_cases hφ : φ ∈ p.support
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e he ↦ condMarginal_finalObs_le_deferredTestedObs hf hφ he)
      ENNReal.toReal_nonneg
  · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
    simp [hz]

/-- **Unfiltered Rejected-Item Terminal Marginal Bound**: for any adaptive submodular `(f, p)` and
`0 ≤ σ ≤ 1`, `σ` times the expected sum of terminal conditional marginals over all rejected items
`deferredRejectedSet` is at most the expected gain of `hereditaryGreedySampled`. -/
theorem mul_unfiltered_rejected_le_gain [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) (w : E → ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ deferredRejectedSet f p ℱ w S φ,
          condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) ≤
    (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p := by
  have hsharp := mul_unfiltered_rejected_le_one_sub_mul_gain hf ℱ w h0 h1
  have hgain := sub_nonneg.mpr
    (emptyExpected_le_expectedUtility_hereditaryGreedySampled f p ℱ w σ)
  nlinarith

end Charging

end DeferredIdentities

end AdaptiveSubmodular
