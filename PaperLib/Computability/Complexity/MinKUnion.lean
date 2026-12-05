module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.MaxKCover.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Minimum $k$-Union Optimization, $\mathrm{NP}$ Membership, and $\mathrm{NP}$-Completeness

Defines the canonical Minimum $k$-Union validity predicate (`Computability.IsMinKUnionValid`),
exact-$k$ feasibility (`Computability.IsMinKUnionFeasible`), optimal union cardinality
(`Computability.minKUnionOpt`), and decision language (`Computability.minKUnionDecisionLanguage`)
over `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance`, establishes $\mathrm{NP}$
membership (`Computability.minKUnionDecisionLanguage_inNP`) via bounded `ArrayMachine` combinators,
constructs Karp's polynomial-time reduction from Independent Set
(`Computability.independentSetToMinKUnion`), and proves unconditional $\mathrm{NP}$-hardness
(`Computability.minKUnionDecisionLanguage_isNPHard`), $\mathrm{NP}$-completeness
(`Computability.minKUnionDecisionLanguage_isNPComplete`), and the $\mathrm{P} = \mathrm{NP}$
collapse equivalence (`Computability.inP_minKUnionDecisionLanguage_iff_eq`) under standard Lean
axioms.

## Main declarations

- **Validity, feasibility, optimum, & decision language**:
  `Computability.IsMinKUnionValid`, `Computability.isMinKUnionValid_def`,
  `Computability.isMinKUnionValid_iff`, `Computability.instDecidableIsMinKUnionValid`,
  `Computability.IsMinKUnionFeasible`, `Computability.isMinKUnionFeasible_def`,
  `Computability.isMinKUnionFeasible_iff`, `Computability.instDecidablePredIsMinKUnionFeasible`,
  `Computability.IsMinKUnionFeasible.isFeasible`, `Computability.IsMinKUnionFeasible.k_le_m`,
  `Computability.minKUnionFeasibleFinsets`, `Computability.minKUnionFeasibleFinsets_nonempty`,
  `Computability.minKUnionOpt`, `Computability.minKUnionOpt_def`,
  `Computability.coverCard_ge_minKUnionOpt`,
  `Computability.exists_isMinKUnionFeasible_coverCard_eq_minKUnionOpt`,
  `Computability.minKUnionOpt_le_n`, `Computability.minKUnionDecisionLanguage`,
  `Computability.minKUnionDecisionLanguage_def`, `Computability.mem_minKUnionDecisionLanguage_iff`,
  `Computability.mem_minKUnionDecisionLanguage_iff_opt`.
- **$\mathrm{NP}$ membership**: `Computability.minKUnionDecisionLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**:
  `Computability.yesWitnessMinKUnion`, `Computability.noWitnessMinKUnion`,
  `Computability.yesWitnessMinKUnion_mem`, `Computability.noWitnessMinKUnion_not_mem`,
  `Computability.exists_mem_and_not_mem_minKUnionDecisionLanguage`,
  `Computability.minKUnionReductionSets`, `Computability.independentSetToMinKUnion`,
  `Computability.independentSetToMinKUnion_def`, `Computability.independentSetToMinKUnion_zero`,
  `Computability.independentSetToMinKUnion_of_lt`,
  `Computability.computableInPolyTime_independentSetToMinKUnion`,
  `Computability.independentSetToMinKUnion_mem_iff`,
  `Computability.polyTimeManyOneReducible_independentSet_minKUnion`,
  `Computability.minKUnionDecisionLanguage_isNPHard`,
  `Computability.minKUnionDecisionLanguage_isNPComplete`,
  `Computability.inP_minKUnionDecisionLanguage_iff_eq`,
  `Computability.independentSetToMinKUnion_yesWitness_mem`,
  `Computability.independentSetToMinKUnion_noWitness_not_mem`.
-/

@[expose] public section

namespace Computability

open PaperLib.Computability.Complexity.MaxKCover

/-! ### Section 1: Minimum $k$-Union Validity, Feasibility, Optimum, and Decision Language -/

/-- Validity predicate for a Min-$k$-Union instance `I : MaxKCoverInstance`: requires `1 ≤ I.k`,
`I.k ≤ I.m`, and that every ground element `j : Fin I.n` belongs to `I.sets i` for at least one
index `i : Fin I.m`. -/
def IsMinKUnionValid (I : MaxKCoverInstance) : Prop :=
  1 ≤ I.k ∧ I.k ≤ I.m ∧ ∀ j : Fin I.n, ∃ i : Fin I.m, j ∈ I.sets i

lemma isMinKUnionValid_def (I : MaxKCoverInstance) :
    IsMinKUnionValid I =
      (1 ≤ I.k ∧ I.k ≤ I.m ∧ ∀ j : Fin I.n, ∃ i : Fin I.m, j ∈ I.sets i) :=
  rfl

@[simp, grind =]
lemma isMinKUnionValid_iff (I : MaxKCoverInstance) :
    IsMinKUnionValid I ↔ 1 ≤ I.k ∧ I.k ≤ I.m ∧ ∀ j : Fin I.n, ∃ i : Fin I.m, j ∈ I.sets i :=
  Iff.rfl

/-- Decidability of `Computability.IsMinKUnionValid`. -/
instance instDecidableIsMinKUnionValid (I : MaxKCoverInstance) : Decidable (IsMinKUnionValid I) :=
  inferInstanceAs
    (Decidable (1 ≤ I.k ∧ I.k ≤ I.m ∧ ∀ j : Fin I.n, ∃ i : Fin I.m, j ∈ I.sets i))

/-- Feasibility predicate for a Min-$k$-Union index selection `J : Finset ℕ` on `I`: every
selected index satisfies `i < I.m` and `J` has exact cardinality `I.k`. -/
def IsMinKUnionFeasible (I : MaxKCoverInstance) (J : Finset ℕ) : Prop :=
  (∀ i ∈ J, i < I.m) ∧ J.card = I.k

lemma isMinKUnionFeasible_def (I : MaxKCoverInstance) (J : Finset ℕ) :
    IsMinKUnionFeasible I J = ((∀ i ∈ J, i < I.m) ∧ J.card = I.k) :=
  rfl

@[simp, grind =]
lemma isMinKUnionFeasible_iff (I : MaxKCoverInstance) (J : Finset ℕ) :
    IsMinKUnionFeasible I J ↔ (∀ i ∈ J, i < I.m) ∧ J.card = I.k :=
  Iff.rfl

/-- Decidability of `Computability.IsMinKUnionFeasible`. -/
instance instDecidablePredIsMinKUnionFeasible (I : MaxKCoverInstance) :
    DecidablePred (IsMinKUnionFeasible I) :=
  fun J ↦ inferInstanceAs (Decidable ((∀ i ∈ J, i < I.m) ∧ J.card = I.k))

/-- Every Min-$k$-Union feasible selection is also feasible for `MaxKCoverInstance`. -/
lemma IsMinKUnionFeasible.isFeasible {I : MaxKCoverInstance} {J : Finset ℕ}
    (hJ : IsMinKUnionFeasible I J) : I.IsFeasible J :=
  (I.isFeasible_iff J).mpr ⟨hJ.1, hJ.2.le⟩

/-- Any Min-$k$-Union feasible index selection forces `I.k ≤ I.m`. -/
lemma IsMinKUnionFeasible.k_le_m {I : MaxKCoverInstance} {J : Finset ℕ}
    (hJ : IsMinKUnionFeasible I J) : I.k ≤ I.m := by
  have hsub : J ⊆ Finset.range I.m := fun i hi ↦ Finset.mem_range.mpr (hJ.1 i hi)
  simpa [hJ.2] using Finset.card_le_card hsub

/-- Finite family of all Min-$k$-Union feasible index subsets `J ⊆ {0, ..., I.m - 1}` of exact
cardinality `I.k`. -/
def minKUnionFeasibleFinsets (I : MaxKCoverInstance) : Finset (Finset ℕ) :=
  (Finset.range I.m).powerset.filter fun J ↦ J.card = I.k

lemma minKUnionFeasibleFinsets_def (I : MaxKCoverInstance) :
    minKUnionFeasibleFinsets I = (Finset.range I.m).powerset.filter fun J ↦ J.card = I.k :=
  rfl

@[simp, grind =]
lemma mem_minKUnionFeasibleFinsets_iff (I : MaxKCoverInstance) (J : Finset ℕ) :
    J ∈ minKUnionFeasibleFinsets I ↔ IsMinKUnionFeasible I J := by
  simp [minKUnionFeasibleFinsets_def, isMinKUnionFeasible_iff, Finset.subset_iff]

/-- Whenever `I.k ≤ I.m`, the finite family `minKUnionFeasibleFinsets I` is nonempty. -/
lemma minKUnionFeasibleFinsets_nonempty {I : MaxKCoverInstance} (h : I.k ≤ I.m) :
    (minKUnionFeasibleFinsets I).Nonempty := by
  obtain ⟨J, hsub, hcard⟩ :=
    Finset.exists_subset_card_eq (by simpa using h : I.k ≤ (Finset.range I.m).card)
  exact ⟨J, (mem_minKUnionFeasibleFinsets_iff I J).mpr
    ⟨fun i hi ↦ Finset.mem_range.mp (hsub hi), hcard⟩⟩

/-- Optimal Min-$k$-Union objective value: minimum of `I.coverCard J` over all index subsets
`J ⊆ {0, ..., I.m - 1}` of exact cardinality `I.k` when `I.k ≤ I.m`, and `0` otherwise. -/
def minKUnionOpt (I : MaxKCoverInstance) : ℕ :=
  if h : I.k ≤ I.m then
    (minKUnionFeasibleFinsets I).inf' (minKUnionFeasibleFinsets_nonempty h) I.coverCard
  else 0

lemma minKUnionOpt_def (I : MaxKCoverInstance) :
    minKUnionOpt I =
      if h : I.k ≤ I.m then
        (minKUnionFeasibleFinsets I).inf' (minKUnionFeasibleFinsets_nonempty h) I.coverCard
      else 0 :=
  rfl

private lemma minKUnionOpt_eq_inf' {I : MaxKCoverInstance} (h : I.k ≤ I.m) :
    minKUnionOpt I =
      (minKUnionFeasibleFinsets I).inf' (minKUnionFeasibleFinsets_nonempty h) I.coverCard := by
  rw [minKUnionOpt_def]
  split_ifs
  rfl

/-- Every Min-$k$-Union feasible index selection has coverage cardinality at least
`minKUnionOpt I`. -/
theorem coverCard_ge_minKUnionOpt {I : MaxKCoverInstance} {J : Finset ℕ}
    (hJ : IsMinKUnionFeasible I J) : minKUnionOpt I ≤ I.coverCard J := by
  rw [minKUnionOpt_eq_inf' hJ.k_le_m]
  exact Finset.inf'_le I.coverCard ((mem_minKUnionFeasibleFinsets_iff I J).mpr hJ)

/-- Whenever `I.k ≤ I.m`, there exists a Min-$k$-Union feasible index selection attaining
`minKUnionOpt I`. -/
theorem exists_isMinKUnionFeasible_coverCard_eq_minKUnionOpt {I : MaxKCoverInstance}
    (h : I.k ≤ I.m) :
    ∃ J : Finset ℕ, IsMinKUnionFeasible I J ∧ I.coverCard J = minKUnionOpt I := by
  obtain ⟨J, hJ, heq⟩ :=
    Finset.exists_mem_eq_inf' (minKUnionFeasibleFinsets_nonempty h) I.coverCard
  exact ⟨J, (mem_minKUnionFeasibleFinsets_iff I J).mp hJ,
    heq.symm.trans (minKUnionOpt_eq_inf' h).symm⟩

/-- The optimal Min-$k$-Union union cardinality never exceeds the ground universe size `I.n`. -/
theorem minKUnionOpt_le_n (I : MaxKCoverInstance) : minKUnionOpt I ≤ I.n := by
  by_cases h : I.k ≤ I.m
  · obtain ⟨J, _, heq⟩ := exists_isMinKUnionFeasible_coverCard_eq_minKUnionOpt h
    exact heq ▸ I.coverCard_le_n J
  · rw [minKUnionOpt_def]
    split_ifs
    exact Nat.zero_le I.n

/-- The Min-$k$-Union decision language: pairs `(I, B)` where `I` is Min-$k$-Union valid and
there exists a Min-$k$-Union feasible index selection `J` covering at most `B` elements. -/
def minKUnionDecisionLanguage : Set (MaxKCoverInstance × ℕ) :=
  {p | IsMinKUnionValid p.1 ∧ ∃ J : Finset ℕ, IsMinKUnionFeasible p.1 J ∧ p.1.coverCard J ≤ p.2}

lemma minKUnionDecisionLanguage_def :
    minKUnionDecisionLanguage =
      {p : MaxKCoverInstance × ℕ |
        IsMinKUnionValid p.1 ∧
          ∃ J : Finset ℕ, IsMinKUnionFeasible p.1 J ∧ p.1.coverCard J ≤ p.2} :=
  rfl

@[simp, grind =]
lemma mem_minKUnionDecisionLanguage_iff (p : MaxKCoverInstance × ℕ) :
    p ∈ minKUnionDecisionLanguage ↔
      IsMinKUnionValid p.1 ∧
        ∃ J : Finset ℕ, IsMinKUnionFeasible p.1 J ∧ p.1.coverCard J ≤ p.2 :=
  Iff.rfl

/-- Characterization of `minKUnionDecisionLanguage` in terms of `minKUnionOpt`: `(I, B)` belongs
to `minKUnionDecisionLanguage` if and only if `IsMinKUnionValid I` and `minKUnionOpt I ≤ B`. -/
theorem mem_minKUnionDecisionLanguage_iff_opt (p : MaxKCoverInstance × ℕ) :
    p ∈ minKUnionDecisionLanguage ↔ IsMinKUnionValid p.1 ∧ minKUnionOpt p.1 ≤ p.2 := by
  rw [mem_minKUnionDecisionLanguage_iff]
  refine and_congr_right fun hvalid ↦ ⟨fun ⟨_, hJ, hle⟩ ↦ (coverCard_ge_minKUnionOpt hJ).trans hle,
    fun hopt ↦ ?_⟩
  obtain ⟨J, hJ, heq⟩ := exists_isMinKUnionFeasible_coverCard_eq_minKUnionOpt hvalid.2.1
  exact ⟨J, hJ, heq ▸ hopt⟩

/-! ### Section 2: Local Combinators and List/Finset Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma getElem?_flatMap_of_length_eq {α β : Type*} (xs : List α) (f : α → List β) (n : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = n) {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    (xs.flatMap f)[i * n + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = n := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (hx ▸ hj)]
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * n + j = (f x).length + (i' * n + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) hi'

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_of_length_eq (List.finRange G.1) _ G.1 (by simp) (by simp) j.2]
  simp

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma list_filter_range_length_eq_card (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((Finset.range n).filter fun i ↦ p i = true).card := by
  have hnodup : ((List.range n).filter p).Nodup := (List.nodup_range).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i; simp

private lemma coverCard_eq_filter_range (I : MaxKCoverInstance) (w : List Bool) :
    ((List.range I.n).filter fun j ↦
      (List.range I.m).any fun i ↦
        w.getD i false && I.incidenceBits.getD (i * I.n + j) false).length =
      I.coverCard ((Finset.range I.m).filter fun i ↦ w.getD i false = true) := by
  rw [list_filter_range_length_eq_card, I.coverCard_def,
    ← Finset.card_image_of_injective (I.coverSet _) Fin.val_injective]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Finset.mem_image, I.mem_coverSet_iff]
  constructor
  · rintro ⟨hj, i, hi, hwi, hbit⟩
    rw [I.getD_incidenceBits hi hj, decide_eq_true_eq] at hbit
    have hiJ : i ∈ (Finset.range I.m).filter fun x ↦ w.getD x false = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hwi⟩
    exact ⟨⟨j, hj⟩, ⟨⟨i, hi⟩, by simpa using hiJ, hbit⟩, rfl⟩
  · rintro ⟨⟨j', hj'⟩, ⟨⟨i, hi⟩, hiJ, hjmem⟩, rfl⟩
    exact ⟨hj', i, hi, hiJ.2, by rw [I.getD_incidenceBits hi hj']; exact decide_eq_true hjmem⟩

/-! ### Section 3: $\mathrm{NP}$ Membership of the Min-$k$-Union Decision Language -/

/-- The Min-$k$-Union decision language belongs to `InNP encodeMaxKCoverDecision`. -/
theorem minKUnionDecisionLanguage_inNP :
    InNP encodeMaxKCoverDecision minKUnionDecisionLanguage := by
  let enc := encodeProdList encodeMaxKCoverDecision (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  let encJI := encodeProdList encJ unaryUnit
  have hI : ComputableInPolyTime enc encodeMaxKCover
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.1) :=
    pfst.comp computableInPolyTime_maxKCoverDecision_fst
  have hB : ComputableInPolyTime enc unaryUnit
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.1.2) :=
    pfst.comp computableInPolyTime_maxKCoverDecision_snd
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (MaxKCoverInstance × ℕ) × List Bool ↦ q.2) := psnd
  have hn := hI.comp computableInPolyTime_maxKCover_n
  have hm := hI.comp computableInPolyTime_maxKCover_m
  have hk := hI.comp computableInPolyTime_maxKCover_k
  have hbits := hI.comp computableInPolyTime_maxKCover_incidenceBits
  have hchkK1 := ple (pconst 1) hk
  have hchkKm := ple hk hm
  have hwJI : ComputableInPolyTime encJI (id : List Bool → List Bool)
      (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp hw
  have hbitsJI : ComputableInPolyTime encJI (id : List Bool → List Bool)
      (fun r ↦ r.1.1.1.1.incidenceBits) := (pfst.comp pfst).comp hbits
  have hnJI : ComputableInPolyTime encJI unaryUnit (fun r ↦ r.1.1.1.1.n) :=
    (pfst.comp pfst).comp hn
  have hjJI : ComputableInPolyTime encJI unaryUnit
      (fun r : (((MaxKCoverInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hiJI : ComputableInPolyTime encJI unaryUnit
      (fun r : (((MaxKCoverInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hbitJI := pgetD hbitsJI (padd (pmul hiJI hnJI) hjJI)
  have hchkFull := hn.forall_lt ((pfst.comp hm).exists_lt hbitJI)
  have hchkLen := peq (hw.comp (computableInPolyTime_length (id : List Bool → List Bool))) hm
  have hcntJ := hm.count_lt (pgetD (pfst.comp hw) psnd)
  have hchkCard := peq hcntJ hk
  have hhit := (pgetD hwJI hiJI).and hbitJI
  have hcntCov := hn.count_lt ((pfst.comp hm).exists_lt hhit)
  have hchkCov := ple hcntCov hB
  refine inNP_iff.mpr ⟨Polynomial.X, _,
    (((hchkK1.and hchkKm).and hchkFull).and (hchkLen.and hchkCard)).and hchkCov,
    fun ⟨I, B⟩ ↦ ?_⟩
  rw [mem_minKUnionDecisionLanguage_iff, isMinKUnionValid_iff]
  simp only [Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hk1, hkm, hfull⟩, J, hJ, hcov⟩
    let w : List Bool := (List.range I.m).map fun i ↦ decide (i ∈ J)
    have hw_len : w.length = I.m := by simp [w]
    have hw_le : w.length ≤ (encodeMaxKCoverDecision (I, B)).length := by
      rw [hw_len, length_encodeMaxKCoverDecision]; dsimp only; omega
    have hw_getD : ∀ i, i < I.m → w.getD i false = decide (i ∈ J) := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w, hi])]; simp [w]
    have hJ_eq : ((Finset.range I.m).filter fun i ↦ w.getD i false = true) = J := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨hi, h⟩ ↦ ?_, fun hiJ ↦ ?_⟩
      · rw [hw_getD i hi, decide_eq_true_eq] at h; exact h
      · have him := ((isMinKUnionFeasible_iff I J).mp hJ).1 i hiJ
        exact ⟨him, by rw [hw_getD i him]; simp [hiJ]⟩
    have hcard_eq :
        ((List.range I.m).filter fun i ↦ w.getD i false).length = I.k := by
      rw [list_filter_range_length_eq_card, hJ_eq]
      exact ((isMinKUnionFeasible_iff I J).mp hJ).2
    have hfull' : ∀ j, j < I.n →
        ∃ i, i < I.m ∧ I.incidenceBits.getD (i * I.n + j) false = true := by
      intro j hj
      obtain ⟨⟨i, hi⟩, hmem⟩ := hfull ⟨j, hj⟩
      exact ⟨i, hi, by rw [I.getD_incidenceBits hi hj, decide_eq_true_eq]; exact hmem⟩
    have hcov_eq :
        ((List.range I.n).filter fun j ↦
          (List.range I.m).any fun i ↦
            w.getD i false && I.incidenceBits.getD (i * I.n + j) false).length =
          I.coverCard J := by
      rw [coverCard_eq_filter_range I w, hJ_eq]
    exact ⟨w, hw_le, ⟨⟨⟨hk1, hkm⟩, hfull'⟩, hw_len, hcard_eq⟩, hcov_eq ▸ hcov⟩
  · rintro ⟨w, _, ⟨⟨⟨hk1, hkm⟩, hfull⟩, _, hcard⟩, hcov⟩
    let J : Finset ℕ := (Finset.range I.m).filter fun i ↦ w.getD i false = true
    have hfull' : ∀ j : Fin I.n, ∃ i : Fin I.m, j ∈ I.sets i := fun ⟨j, hj⟩ ↦ by
      obtain ⟨i, hi, hbit⟩ := hfull j hj
      rw [I.getD_incidenceBits hi hj, decide_eq_true_eq] at hbit
      exact ⟨⟨i, hi⟩, hbit⟩
    have hJ_feas : IsMinKUnionFeasible I J := by
      refine (isMinKUnionFeasible_iff I J).mpr ⟨fun i hi ↦ ?_, ?_⟩
      · exact Finset.mem_range.mp (Finset.mem_of_mem_filter _ hi)
      · rwa [list_filter_range_length_eq_card] at hcard
    have hcov_eq :
        ((List.range I.n).filter fun j ↦
          (List.range I.m).any fun i ↦
            w.getD i false && I.incidenceBits.getD (i * I.n + j) false).length =
          I.coverCard J :=
      coverCard_eq_filter_range I w
    exact ⟨⟨hk1, hkm, hfull'⟩, J, hJ_feas, hcov_eq ▸ hcov⟩

/-! ### Section 4: Non-Vacuity Witnesses and Karp's Reduction from Independent Set -/

/-- Canonical trivial yes-instance for Min-$k$-Union: one universe element `{0}` covered by one
singleton set `{0}`, budget `k = 1`, and threshold `B = 1`. -/
def yesWitnessMinKUnion : MaxKCoverInstance × ℕ :=
  (⟨1, 1, fun _ ↦ {0}, 1⟩, 1)

/-- Canonical valid no-instance for Min-$k$-Union: two universe elements `{0, 1}` covered by one
set `{0, 1}`, budget `k = 1`, and threshold `B = 1`. -/
def noWitnessMinKUnion : MaxKCoverInstance × ℕ :=
  (⟨2, 1, fun _ ↦ {0, 1}, 1⟩, 1)

/-- `yesWitnessMinKUnion` is Min-$k$-Union valid and belongs to `minKUnionDecisionLanguage`. -/
theorem yesWitnessMinKUnion_mem : yesWitnessMinKUnion ∈ minKUnionDecisionLanguage := by
  rw [mem_minKUnionDecisionLanguage_iff]
  refine ⟨by decide, {0}, by decide, by decide⟩

/-- `noWitnessMinKUnion` is Min-$k$-Union valid and does not belong to
`minKUnionDecisionLanguage`. -/
theorem noWitnessMinKUnion_not_mem : noWitnessMinKUnion ∉ minKUnionDecisionLanguage := by
  rw [mem_minKUnionDecisionLanguage_iff]
  rintro ⟨_, J, hJ, hcov⟩
  have hJpow : J ∈ (Finset.range 1).powerset :=
    Finset.mem_powerset.mpr fun i hi ↦ Finset.mem_range.mpr
      (((isMinKUnionFeasible_iff noWitnessMinKUnion.1 J).mp hJ).1 i hi)
  have hforall : ∀ S ∈ (Finset.range 1).powerset,
      ¬ (IsMinKUnionFeasible noWitnessMinKUnion.1 S ∧
        noWitnessMinKUnion.1.coverCard S ≤ noWitnessMinKUnion.2) := by
    decide
  exact hforall J hJpow ⟨hJ, hcov⟩

/-- Non-vacuity: `minKUnionDecisionLanguage` contains both valid yes-instances and valid
no-instances. -/
theorem exists_mem_and_not_mem_minKUnionDecisionLanguage :
    ∃ p₁ p₂ : MaxKCoverInstance × ℕ, IsMinKUnionValid p₁.1 ∧ IsMinKUnionValid p₂.1 ∧
      p₁ ∈ minKUnionDecisionLanguage ∧ p₂ ∉ minKUnionDecisionLanguage :=
  ⟨yesWitnessMinKUnion, noWitnessMinKUnion, by decide, by decide,
    yesWitnessMinKUnion_mem, noWitnessMinKUnion_not_mem⟩

private noncomputable def compDeg (G : SimpleGraph.FinGraph) (v : Fin G.1) : ℕ :=
  let _ := Classical.decRel G.2.Adj
  (Finset.univ.filter fun w : Fin G.1 ↦ w ≠ v ∧ ¬ G.2.Adj v w).card

private lemma compDeg_le (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    compDeg G v ≤ G.1 - 1 := by
  classical
  have hsub : (Finset.univ.filter fun w : Fin G.1 ↦ w ≠ v ∧ ¬ G.2.Adj v w) ⊆
      Finset.univ.erase v :=
    fun w hw ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ w⟩
  have hcard : (Finset.univ.erase v).card = G.1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- Indexed family of `V + 1` subsets of `Fin (3 * (V * V))` used in Karp's reduction from
Independent Set (`G : SimpleGraph.FinGraph` with `V := G.1`): `S_0, ..., S_{V-1}` encode
complement-graph edges in Block 0 and complement-degree padding in Block 1 (empty in Block 2),
while `S_V` covers all `3 * V^2` ground elements. -/
noncomputable def minKUnionReductionSets (G : SimpleGraph.FinGraph) :
    Fin (G.1 + 1) → Finset (Fin (3 * (G.1 * G.1))) :=
  fun j ↦
    let _ := Classical.decRel G.2.Adj
    let V := G.1
    let V2 := V * V
    if j.1 = V then
      Finset.univ
    else
      Finset.univ.filter fun q : Fin (3 * V2) ↦
        if h0 : q.1 < V2 then
          let u := q.1 / V
          let w := q.1 % V
          u < w ∧
            ¬ G.2.Adj ⟨u, Nat.div_lt_of_lt_mul h0⟩
              ⟨w, Nat.mod_lt q.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h0))⟩ ∧
            (u = j.1 ∨ w = j.1)
        else if h1 : q.1 < 2 * V2 then
          let r := q.1 - V2
          let v := r / V
          let t := r % V
          have hr : r < V2 := by omega
          have hv : v < V := Nat.div_lt_of_lt_mul hr
          let d :=
            (Finset.univ.filter fun w : Fin V ↦ w ≠ ⟨v, hv⟩ ∧ ¬ G.2.Adj ⟨v, hv⟩ w).card
          j.1 = v ∧ t < (V - 1) - d
        else
          false

/-- Karp's polynomial-time reduction from `IndependentSetInstance` to `MaxKCoverInstance × ℕ`
for Min-$k$-Union. Maps `inst.2 = 0` to `yesWitnessMinKUnion` and `inst.1.1 < inst.2` to
`noWitnessMinKUnion`; for `1 ≤ inst.2 ≤ V` (`V := inst.1.1`), constructs a `3 * V^2`-element
universe partitioned into three `V^2`-element blocks and `V + 1` sets where `S_0, ..., S_{V-1}`
encode complement-graph edges and degree padding (each of cardinality `V - 1`), `S_V` covers the
entire universe, budget `k = inst.2`, and threshold `B = k * (V - 1) - k * (k - 1) / 2`. -/
noncomputable def independentSetToMinKUnion (inst : IndependentSetInstance) :
    MaxKCoverInstance × ℕ :=
  if inst.2 = 0 then
    yesWitnessMinKUnion
  else if inst.1.1 < inst.2 then
    noWitnessMinKUnion
  else
    let V := inst.1.1
    let s := inst.2
    (⟨3 * (V * V), V + 1, minKUnionReductionSets inst.1, s⟩,
     s * (V - 1) - s * (s - 1) / 2)

lemma independentSetToMinKUnion_def (inst : IndependentSetInstance) :
    independentSetToMinKUnion inst =
      (if inst.2 = 0 then
        yesWitnessMinKUnion
      else if inst.1.1 < inst.2 then
        noWitnessMinKUnion
      else
        let V := inst.1.1
        let s := inst.2
        (⟨3 * (V * V), V + 1, minKUnionReductionSets inst.1, s⟩,
         s * (V - 1) - s * (s - 1) / 2)) :=
  rfl

@[simp, grind =]
lemma independentSetToMinKUnion_zero (G : SimpleGraph.FinGraph) :
    independentSetToMinKUnion (G, 0) = yesWitnessMinKUnion := by
  rw [independentSetToMinKUnion_def]; simp

@[simp, grind =]
lemma independentSetToMinKUnion_of_lt {inst : IndependentSetInstance}
    (hs0 : inst.2 ≠ 0) (hlt : inst.1.1 < inst.2) :
    independentSetToMinKUnion inst = noWitnessMinKUnion := by
  rw [independentSetToMinKUnion_def]; simp [hs0, hlt]

private lemma compDeg_eq_list_filter (G : SimpleGraph.FinGraph) {j : ℕ} (hj : j < G.1) :
    ((List.range G.1).filter fun w ↦
      decide (j ≠ w) && !((SimpleGraph.encodeFinGraph G).getD (j * G.1 + w) false)).length =
      compDeg G ⟨j, hj⟩ := by
  classical
  rw [list_filter_range_length_eq_card, compDeg]
  have hfin :
      ((Finset.range G.1).filter fun w ↦
        (decide (j ≠ w) && !((SimpleGraph.encodeFinGraph G).getD (j * G.1 + w) false)) = true) =
      (Finset.univ.filter fun w : Fin G.1 ↦ w ≠ ⟨j, hj⟩ ∧ ¬ G.2.Adj ⟨j, hj⟩ w).image Fin.val := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hne, hbit⟩
      refine ⟨⟨w, hw⟩, ⟨fun h ↦ hne (congrArg Fin.val h).symm, ?_⟩, rfl⟩
      have hent := encodeFinGraph_getD_entry G ⟨j, hj⟩ ⟨w, hw⟩
      change (SimpleGraph.encodeFinGraph G).getD (j * G.1 + w) false = _ at hent
      rw [hent] at hbit
      intro hadj
      rw [decide_eq_true hadj] at hbit
      cases hbit
    · rintro ⟨⟨w, hw⟩, ⟨hne, hnadj⟩, rfl⟩
      refine ⟨hw, fun h ↦ hne (Fin.ext h.symm), ?_⟩
      have hent := encodeFinGraph_getD_entry G ⟨j, hj⟩ ⟨w, hw⟩
      change (SimpleGraph.encodeFinGraph G).getD (j * G.1 + w) false = _ at hent
      rw [hent, decide_eq_false hnadj]
  rw [hfin, Finset.card_image_of_injective _ Fin.val_injective]

private lemma reductionSets_bit_eq (G : SimpleGraph.FinGraph) (j : Fin (G.1 + 1))
    (q : Fin (3 * (G.1 * G.1))) :
    decide (q ∈ minKUnionReductionSets G j) =
      (decide (j.1 = G.1) ||
        (if decide (q.1 < G.1 * G.1) then
          decide (q.1 / G.1 < q.1 % G.1) &&
            !((SimpleGraph.encodeFinGraph G).getD
              ((q.1 / G.1) * G.1 + (q.1 % G.1)) false) &&
            (decide (q.1 / G.1 = j.1) || decide (q.1 % G.1 = j.1))
        else if decide (q.1 < 2 * (G.1 * G.1)) then
          decide (j.1 = (q.1 - G.1 * G.1) / G.1) &&
            decide ((q.1 - G.1 * G.1) % G.1 < (G.1 - 1) -
              ((List.range G.1).filter fun w ↦
                decide (j.1 ≠ w) &&
                  !((SimpleGraph.encodeFinGraph G).getD (j.1 * G.1 + w) false)).length)
        else
          false)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  dsimp only [minKUnionReductionSets]
  by_cases hj : j.1 = G.1
  · simp [hj]
  · have hjlt : j.1 < G.1 := by omega
    simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, decide_false,
      Bool.false_or]
    by_cases h0 : q.1 < G.1 * G.1
    · rw [dite_eq_left h0]
      simp only [decide_eq_true h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.or_eq_true]
      have hpos : 0 < G.1 := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h0)
      let u : Fin G.1 := ⟨q.1 / G.1, Nat.div_lt_of_lt_mul h0⟩
      let w : Fin G.1 := ⟨q.1 % G.1, Nat.mod_lt q.1 hpos⟩
      have hent := encodeFinGraph_getD_entry G u w
      change (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + w.1) false = _ at hent
      rw [hent]
      simp only [decide_eq_false_iff_not, u, w]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    · rw [dite_eq_right h0]
      simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : q.1 < 2 * (G.1 * G.1)
      · rw [dite_eq_left h1]
        simp only [decide_eq_true h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [compDeg_eq_list_filter G hjlt]
        have hcomp :
            (Finset.univ.filter fun w : Fin G.1 ↦
              w ≠ ⟨(q.1 - G.1 * G.1) / G.1, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
                ¬ G.2.Adj ⟨(q.1 - G.1 * G.1) / G.1, Nat.div_lt_of_lt_mul (by omega)⟩ w).card =
              compDeg G ⟨(q.1 - G.1 * G.1) / G.1, Nat.div_lt_of_lt_mul (by omega)⟩ :=
          rfl
        rw [hcomp]
        constructor
        · rintro ⟨hjv, ht⟩
          refine ⟨hjv, ?_⟩
          have hfin : (⟨(q.1 - G.1 * G.1) / G.1,
              Nat.div_lt_of_lt_mul (by omega : q.1 - G.1 * G.1 < G.1 * G.1)⟩ : Fin G.1) =
              ⟨j.1, hjlt⟩ := Fin.ext hjv.symm
          exact hfin ▸ ht
        · rintro ⟨hjv, ht⟩
          refine ⟨hjv, ?_⟩
          have hfin : (⟨(q.1 - G.1 * G.1) / G.1,
              Nat.div_lt_of_lt_mul (by omega : q.1 - G.1 * G.1 < G.1 * G.1)⟩ : Fin G.1) =
              ⟨j.1, hjlt⟩ := Fin.ext hjv.symm
          exact hfin.symm ▸ ht
      · rw [dite_eq_right h1]
        simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]

private lemma computableInPolyTime_compDeg :
    ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
      (fun p : IndependentSetInstance × ℕ ↦
        ((List.range p.1.1.1).filter fun w ↦
          decide (p.2 ≠ w) &&
            !((SimpleGraph.encodeFinGraph p.1.1).getD (p.2 * p.1.1.1 + w) false)).length) := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun inst ↦ SimpleGraph.encodeFinGraph inst.1) :=
    computableInPolyTime_graph_independentSet.comp hbits0
  have hV1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_independentSet
  have hinst2 : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hV2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) :=
    hinst2.comp computableInPolyTime_numVertices_independentSet
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) := hinst2.comp hbits
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hw2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hpred := (peq hj2 hw2).not.and (pgetD hbits2 (padd (pmul hj2 hV2) hw2)).not
  exact hV1.count_lt hpred

private lemma computableInPolyTime_reductionBits :
    ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun inst : IndependentSetInstance ↦
        (List.range (inst.1.1 + 1)).flatMap fun j ↦
          (List.range (3 * (inst.1.1 * inst.1.1))).map fun q ↦
            decide (j = inst.1.1) ||
              (if decide (q < inst.1.1 * inst.1.1) then
                decide (q / inst.1.1 < q % inst.1.1) &&
                  !((SimpleGraph.encodeFinGraph inst.1).getD
                    ((q / inst.1.1) * inst.1.1 + (q % inst.1.1)) false) &&
                  (decide (q / inst.1.1 = j) || decide (q % inst.1.1 = j))
              else if decide (q < 2 * (inst.1.1 * inst.1.1)) then
                decide (j = (q - inst.1.1 * inst.1.1) / inst.1.1) &&
                  decide ((q - inst.1.1 * inst.1.1) % inst.1.1 < (inst.1.1 - 1) -
                    ((List.range inst.1.1).filter fun w ↦
                      decide (j ≠ w) &&
                        !((SimpleGraph.encodeFinGraph inst.1).getD
                          (j * inst.1.1 + w) false)).length)
              else
                false)) := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun inst ↦ SimpleGraph.encodeFinGraph inst.1) :=
    computableInPolyTime_graph_independentSet.comp hbits0
  have hV := computableInPolyTime_numVertices_independentSet
  have h3V2 := pmul (pconst 3) (pmul hV hV)
  have hinst2 : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hV2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) := hinst2.comp hV
  have hV2sq := pmul hV2 hV2
  have h2V2sq := pmul (pconst 2) hV2sq
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) := hinst2.comp hbits
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hq2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hu := pdiv hq2 hV2
  have hw := pmod hq2 hV2
  have hblk0 := (plt hu hw).and
    ((pgetD hbits2 (padd (pmul hu hV2) hw)).not.and ((peq hu hj2).or (peq hw hj2)))
  have hr := psub hq2 hV2sq
  have hv := pdiv hr hV2
  have ht := pmod hr hV2
  have hdeg := (pfst : ComputableInPolyTime enc2 enc1 Prod.fst).comp computableInPolyTime_compDeg
  have hblk1 := (peq hj2 hv).and (plt ht (psub (psub hV2 (pconst 1)) hdeg))
  have hcell := (peq hj2 hV2).or
    (ComputableInPolyTime.ite (plt hq2 hV2sq) hblk0
      (ComputableInPolyTime.ite (plt hq2 h2V2sq) hblk1 (pconst false)))
  have hrow := (pfst.comp h3V2).build_bool_list hcell
  refine ((padd hV (pconst 1)).build_flatMap_bool hrow).of_eq fun inst ↦ ?_
  dsimp only [Function.comp_apply]
  refine List.flatMap_congr fun j _ ↦ List.map_congr_left fun q _ ↦ ?_
  by_cases h0 : q < inst.1.1 * inst.1.1
  · simp [h0, Bool.and_assoc]
  · by_cases h1 : q < 2 * (inst.1.1 * inst.1.1) <;> simp [h0, h1]

/-- Karp's reduction `independentSetToMinKUnion` is computable in deterministic polynomial time
from `encodeIndependentSet` to `encodeMaxKCoverDecision`. -/
theorem computableInPolyTime_independentSetToMinKUnion :
    ComputableInPolyTime encodeIndependentSet encodeMaxKCoverDecision
      independentSetToMinKUnion := by
  let hV := computableInPolyTime_numVertices_independentSet
  let hs := computableInPolyTime_target_independentSet
  let hs0 := peq hs (pconst 0)
  let hlt := plt hV hs
  let h3V2 := pmul (pconst 3) (pmul hV hV)
  let fn : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 1 else if decide (inst.1.1 < inst.2) then 2 else
      3 * (inst.1.1 * inst.1.1)
  let fm : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 1 else if decide (inst.1.1 < inst.2) then 1 else
      inst.1.1 + 1
  let fk : IndependentSetInstance → ℕ :=
    fun inst ↦ if decide (inst.2 = 0) then 1 else if decide (inst.1.1 < inst.2) then 1 else
      inst.2
  have hfn : ComputableInPolyTime encodeIndependentSet unaryUnit fn :=
    ComputableInPolyTime.ite hs0 (pconst 1) (ComputableInPolyTime.ite hlt (pconst 2) h3V2)
  have hfm : ComputableInPolyTime encodeIndependentSet unaryUnit fm :=
    ComputableInPolyTime.ite hs0 (pconst 1)
      (ComputableInPolyTime.ite hlt (pconst 1) (padd hV (pconst 1)))
  have hfk : ComputableInPolyTime encodeIndependentSet unaryUnit fk :=
    ComputableInPolyTime.ite hs0 (pconst 1) (ComputableInPolyTime.ite hlt (pconst 1) hs)
  have hfb : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun inst ↦
        if decide (inst.2 = 0) then yesWitnessMinKUnion.1.incidenceBits
        else if decide (inst.1.1 < inst.2) then noWitnessMinKUnion.1.incidenceBits
        else (independentSetToMinKUnion inst).1.incidenceBits) := by
    refine (ComputableInPolyTime.ite hs0 (pconst yesWitnessMinKUnion.1.incidenceBits)
      (ComputableInPolyTime.ite hlt (pconst noWitnessMinKUnion.1.incidenceBits)
        computableInPolyTime_reductionBits)).of_eq fun inst ↦ ?_
    by_cases h0 : inst.2 = 0
    · simp [h0]
    · by_cases h1 : inst.1.1 < inst.2
      · simp [h0, h1]
      · simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [independentSetToMinKUnion_def]
        simp only [h0, h1, ↓reduceIte]
        rw [MaxKCoverInstance.incidenceBits_def]
        refine (flatMap_finRange_eq_range (inst.1.1 + 1) _ _ fun j ↦ ?_).symm
        refine map_finRange_eq_range (3 * (inst.1.1 * inst.1.1)) _ _ fun q ↦ ?_
        exact reductionSets_bit_eq inst.1 j q
  have hfst : ComputableInPolyTime encodeIndependentSet encodeMaxKCover
      (fun inst ↦ (independentSetToMinKUnion inst).1) := by
    refine PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.mkMaxKCover
      hfn hfm hfb hfk ?_ ?_ ?_ ?_
    · intro inst; rw [independentSetToMinKUnion_def]
      dsimp only [fn]; by_cases h0 : inst.2 = 0 <;> [simp [h0, yesWitnessMinKUnion]; skip]
      by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1, noWitnessMinKUnion]
    · intro inst; rw [independentSetToMinKUnion_def]
      dsimp only [fm]; by_cases h0 : inst.2 = 0 <;> [simp [h0, yesWitnessMinKUnion]; skip]
      by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1, noWitnessMinKUnion]
    · intro inst
      by_cases h0 : inst.2 = 0
      · have hinst : inst = (inst.1, 0) := Prod.ext rfl h0
        rw [hinst, independentSetToMinKUnion_zero]
        simp only [decide_true, ↓reduceIte]
      · by_cases h1 : inst.1.1 < inst.2
        · simp [h0, h1]
        · simp [h0, h1]
    · intro inst; rw [independentSetToMinKUnion_def]
      dsimp only [fk]; by_cases h0 : inst.2 = 0 <;> [simp [h0, yesWitnessMinKUnion]; skip]
      by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1, noWitnessMinKUnion]
  have hB_main := psub (pmul hs (psub hV (pconst 1)))
    (pdiv (pmul hs (psub hs (pconst 1))) (pconst 2))
  have hsnd : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun inst ↦ (independentSetToMinKUnion inst).2) := by
    refine (ComputableInPolyTime.ite hs0 (pconst 1)
      (ComputableInPolyTime.ite hlt (pconst 1) hB_main)).of_eq fun inst ↦ ?_
    rw [independentSetToMinKUnion_def]
    by_cases h0 : inst.2 = 0 <;> [simp [h0, yesWitnessMinKUnion]; skip]
    by_cases h1 : inst.1.1 < inst.2 <;> simp [h0, h1, noWitnessMinKUnion]
  have hid : ComputableInPolyTime (encodeProdList encodeMaxKCover unaryUnit)
      encodeMaxKCoverDecision (id : MaxKCoverInstance × ℕ → MaxKCoverInstance × ℕ) :=
    (computableInPolyTime_id
      (id : List MaxKCoverDecisionAlphabet → List MaxKCoverDecisionAlphabet)).reencode
        fun p ↦ by rw [encodeMaxKCoverDecision_def]; rfl
  exact ((hfst.prodMk hsnd).comp hid).of_eq fun _ ↦ rfl

private def pairEquiv (V : ℕ) : Fin V × Fin V ≃ Fin (V * V) where
  toFun x := ⟨x.1.1 * V + x.2.1, by nlinarith [x.1.2, x.2.2]⟩
  invFun p :=
    (⟨p.1 / V, Nat.div_lt_of_lt_mul p.2⟩,
     ⟨p.1 % V, Nat.mod_lt p.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.2))⟩)
  left_inv x := by
    rcases x with ⟨u, w⟩
    have hV : 0 < V := Nat.zero_lt_of_lt u.2
    ext <;> dsimp only
    · rw [Nat.mul_comm, Nat.mul_add_div hV, Nat.div_eq_of_lt w.2, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.2]
  right_inv p := by
    ext; dsimp only
    have h := Nat.div_add_mod p.1 V
    rw [Nat.mul_comm] at h
    exact h

private def block0 (V : ℕ) (p : Fin (V * V)) : Fin (3 * (V * V)) := ⟨p.1, by omega⟩

private def block1 (V : ℕ) (r : Fin (V * V)) : Fin (3 * (V * V)) := ⟨V * V + r.1, by omega⟩

private def block2 (V : ℕ) (r : Fin (V * V)) : Fin (3 * (V * V)) := ⟨2 * (V * V) + r.1, by omega⟩

private lemma block0_injective (V : ℕ) : Function.Injective (block0 V) :=
  fun a b h ↦ Fin.ext (by simpa [block0] using Fin.ext_iff.mp h)

private lemma block1_injective (V : ℕ) : Function.Injective (block1 V) :=
  fun _ _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp only [block1] at this; omega)

private lemma block2_injective (V : ℕ) : Function.Injective (block2 V) :=
  fun _ _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp only [block2] at this; omega)

private lemma card_eq_blocks (V : ℕ) (S : Finset (Fin (3 * (V * V)))) :
    S.card =
      (Finset.univ.filter fun p : Fin (V * V) ↦ block0 V p ∈ S).card +
      (Finset.univ.filter fun r : Fin (V * V) ↦ block1 V r ∈ S).card +
      (Finset.univ.filter fun r : Fin (V * V) ↦ block2 V r ∈ S).card := by
  let S0 := (Finset.univ.filter fun p : Fin (V * V) ↦ block0 V p ∈ S).image (block0 V)
  let S1 := (Finset.univ.filter fun r : Fin (V * V) ↦ block1 V r ∈ S).image (block1 V)
  let S2 := (Finset.univ.filter fun r : Fin (V * V) ↦ block2 V r ∈ S).image (block2 V)
  have hS : S = (S0 ∪ S1) ∪ S2 := by
    ext q
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S0, S1, S2]
    constructor
    · intro hq
      by_cases h0 : q.1 < V * V
      · left; left; exact ⟨⟨q.1, h0⟩, hq, rfl⟩
      · by_cases h1 : q.1 < 2 * (V * V)
        · left; right
          have hq1 : block1 V ⟨q.1 - V * V, by omega⟩ = q := Fin.ext (by dsimp [block1]; omega)
          exact ⟨⟨q.1 - V * V, by omega⟩, hq1 ▸ hq, hq1⟩
        · right
          have hq2 : block2 V ⟨q.1 - 2 * (V * V), by omega⟩ = q :=
            Fin.ext (by dsimp [block2]; omega)
          exact ⟨⟨q.1 - 2 * (V * V), by omega⟩, hq2 ▸ hq, hq2⟩
    · rintro ((⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) <;> assumption
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun q hq0 hq1 ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq0
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hq1
    have hv := Fin.ext_iff.mp hr
    dsimp only [block0, block1] at hv; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun q hq01 hq2 ↦ by
    obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hq2
    rcases Finset.mem_union.mp hq01 with hq0 | hq1
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hq0
      have hv := Fin.ext_iff.mp hp; dsimp only [block0, block2] at hv; omega
    · obtain ⟨r1, _, hr1⟩ := Finset.mem_image.mp hq1
      have hv := Fin.ext_iff.mp hr1; dsimp only [block1, block2] at hv; omega
  nth_rw 1 [hS]
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    Finset.card_image_of_injective _ (block0_injective V),
    Finset.card_image_of_injective _ (block1_injective V),
    Finset.card_image_of_injective _ (block2_injective V)]

private lemma card_lt_pairs {α : Type*} [LinearOrder α] (s : Finset α) :
    ((s ×ˢ s).filter fun x : α × α ↦ x.1 < x.2).card = s.card * (s.card - 1) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let f : α → α × α := fun u ↦ (u, a)
    let g : α → α × α := fun w ↦ (a, w)
    have hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).1
    have hg : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).2
    let P0 := (s ×ˢ s).filter fun x : α × α ↦ x.1 < x.2
    let P1 := (s.filter fun u ↦ u < a).image f
    let P2 := (s.filter fun w ↦ a < w).image g
    have hpart : ((insert a s ×ˢ insert a s).filter fun x : α × α ↦ x.1 < x.2) =
        (P0 ∪ P1) ∪ P2 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, P0, P1, P2, f, g]
      constructor
      · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
        · exact (lt_irrefl _ hxy).elim
        · right; exact ⟨y, ⟨hy, hxy⟩, rfl⟩
        · left; right; exact ⟨x, ⟨hx, hxy⟩, rfl⟩
        · left; left; exact ⟨⟨hx, hy⟩, hxy⟩
      · rintro ((⟨⟨hx, hy⟩, hxy⟩ | ⟨u, ⟨hu, hua⟩, h⟩) | ⟨w, ⟨hw, haw⟩, h⟩)
        · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨⟨Or.inr hu, Or.inl rfl⟩, hua⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨⟨Or.inl rfl, Or.inr hw⟩, haw⟩
    have hd01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun ⟨x, y⟩ h0 h1 ↦ by
      obtain ⟨u, _, h⟩ := Finset.mem_image.mp h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ha (Finset.mem_product.mp (Finset.mem_filter.mp h0).1).2
    have hd012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_left.mpr fun ⟨x, y⟩ h01 h2 ↦ by
      obtain ⟨w, _, h⟩ := Finset.mem_image.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases Finset.mem_union.mp h01 with h0 | h1
      · exact ha (Finset.mem_product.mp (Finset.mem_filter.mp h0).1).1
      · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
        obtain ⟨rfl, _⟩ := Prod.mk.inj hu_eq
        exact ha (Finset.mem_filter.mp hu).1
    have hsplit : (s.filter fun u ↦ u < a).card + (s.filter fun w ↦ a < w).card = s.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      rcases lt_trichotomy x a with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact (ha hx).elim
      · exact Or.inr ⟨hx, hgt⟩
    rw [hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg, ih,
      Finset.card_insert_of_notMem ha, Nat.add_assoc, hsplit, Nat.add_sub_cancel]
    have hmul : s.card * (s.card - 1) + 2 * s.card = (s.card + 1) * s.card := by
      cases hs : s.card with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [← Nat.add_mul_div_left (s.card * (s.card - 1)) s.card (by norm_num : 0 < 2), hmul]

private lemma compDeg_eq_pair_filter (G : SimpleGraph.FinGraph) [DecidableRel G.2.Adj]
    (v : Fin G.1) :
    ((Finset.univ.filter fun x : Fin G.1 × Fin G.1 ↦
      (x.1 < x.2 ∧ ¬ G.2.Adj x.1 x.2) ∧ (x.1 = v ∨ x.2 = v)).card) = compDeg G v := by
  classical
  let f : Fin G.1 → Fin G.1 × Fin G.1 := fun w ↦ if v < w then (v, w) else (w, v)
  let N := Finset.univ.filter fun w : Fin G.1 ↦ w ≠ v ∧ ¬ G.2.Adj v w
  have himg : (Finset.univ.filter fun x : Fin G.1 × Fin G.1 ↦
      (x.1 < x.2 ∧ ¬ G.2.Adj x.1 x.2) ∧ (x.1 = v ∨ x.2 = v)) = N.image f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, N, f]
    constructor
    · rintro ⟨⟨hab, hnadj⟩, rfl | rfl⟩
      · exact ⟨b, ⟨ne_of_gt hab, hnadj⟩, ite_eq_left hab⟩
      · exact ⟨a, ⟨ne_of_lt hab, fun h ↦ hnadj (G.2.adj_symm h)⟩,
          ite_eq_right (lt_asymm hab)⟩
    · rintro ⟨w, ⟨hne, hnadj⟩, hw⟩
      by_cases hvw : v < w
      · rw [ite_eq_left hvw] at hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
        exact ⟨⟨hvw, hnadj⟩, Or.inl rfl⟩
      · have hwv : w < v := lt_of_le_of_ne (le_of_not_gt hvw) hne
        rw [ite_eq_right hvw] at hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
        exact ⟨⟨hwv, fun h ↦ hnadj (G.2.adj_symm h)⟩, Or.inr rfl⟩
  have hinj : Set.InjOn f N := by
    intro w₁ hw₁ w₂ hw₂ h
    have hne1 : w₁ ≠ v := (Finset.mem_filter.mp hw₁).2.1
    have hne2 : w₂ ≠ v := (Finset.mem_filter.mp hw₂).2.1
    dsimp only [f] at h
    by_cases h1 : v < w₁ <;> by_cases h2 : v < w₂
    · simp only [h1, ↓reduceIte, h2] at h; exact (Prod.mk.inj h).2
    · simp only [h1, ↓reduceIte, h2] at h; exact (hne2 (Prod.mk.inj h).1.symm).elim
    · simp only [h1, ↓reduceIte, h2] at h; exact (hne1 (Prod.mk.inj h).1).elim
    · simp only [h1, ↓reduceIte, h2] at h; exact (Prod.mk.inj h).1
  rw [himg, Finset.card_image_of_injOn hinj]
  dsimp only [compDeg]
  congr 1
  ext w
  simp [N]

private lemma coverCard_reduction_eq (G : SimpleGraph.FinGraph) [DecidableRel G.2.Adj]
    (hV : 1 ≤ G.1) (JFin : Finset (Fin G.1)) :
    (⟨3 * (G.1 * G.1), G.1 + 1, minKUnionReductionSets G, 1⟩ : MaxKCoverInstance).coverCard
        (JFin.image Fin.val) =
      JFin.card * (G.1 - 1) -
        ((JFin ×ˢ JFin).filter fun x : Fin G.1 × Fin G.1 ↦
          x.1 < x.2 ∧ ¬ G.2.Adj x.1 x.2).card := by
  classical
  let I : MaxKCoverInstance := ⟨3 * (G.1 * G.1), G.1 + 1, minKUnionReductionSets G, 1⟩
  let J : Finset ℕ := JFin.image Fin.val
  have hmem_iff : ∀ q : Fin (3 * (G.1 * G.1)),
      q ∈ I.coverSet J ↔ ∃ v ∈ JFin, q ∈ minKUnionReductionSets G v.castSucc := by
    intro q
    rw [I.mem_coverSet_iff]
    constructor
    · rintro ⟨i, hiJ, hq⟩
      obtain ⟨v, hvJ, hiv⟩ := Finset.mem_image.mp hiJ
      have hi_eq : i = v.castSucc := Fin.ext hiv.symm
      exact ⟨v, hvJ, hi_eq ▸ hq⟩
    · rintro ⟨v, hvJ, hq⟩
      exact ⟨v.castSucc, Finset.mem_image.mpr ⟨v, hvJ, rfl⟩, hq⟩
  let E₀ : Finset (Fin G.1 × Fin G.1) :=
    Finset.univ.filter fun x ↦ x.1 < x.2 ∧ ¬ G.2.Adj x.1 x.2
  let A₀ := E₀.filter fun x ↦ x.1 ∈ JFin ∨ x.2 ∈ JFin
  let C₀ := E₀.filter fun x ↦ x.1 ∈ JFin ∧ x.2 ∈ JFin
  have hcard0 : (Finset.univ.filter fun p : Fin (G.1 * G.1) ↦
      block0 G.1 p ∈ I.coverSet J).card = A₀.card := by
    have himg : (Finset.univ.filter fun p : Fin (G.1 * G.1) ↦
        block0 G.1 p ∈ I.coverSet J) = A₀.image (pairEquiv G.1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A₀, E₀]
      rw [hmem_iff]
      constructor
      · rintro ⟨v, hvJ, hq⟩
        have hlt1 : (block0 G.1 p).1 < G.1 * G.1 := p.2
        have hne : v.castSucc.1 ≠ G.1 := Nat.ne_of_lt v.2
        dsimp only [minKUnionReductionSets] at hq
        simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [dite_eq_left hlt1] at hq
        dsimp only [block0] at hq
        rcases hq with ⟨huw, hnadj, huv | hwv⟩
        · refine ⟨(pairEquiv G.1).symm p, ⟨⟨huw, hnadj⟩, Or.inl ?_⟩,
            (pairEquiv G.1).apply_symm_apply p⟩
          have hv_eq : (⟨p.1 / G.1, Nat.div_lt_of_lt_mul p.2⟩ : Fin G.1) = v := Fin.ext huv
          simpa [pairEquiv, hv_eq] using hvJ
        · refine ⟨(pairEquiv G.1).symm p, ⟨⟨huw, hnadj⟩, Or.inr ?_⟩,
            (pairEquiv G.1).apply_symm_apply p⟩
          have hv_eq : (⟨p.1 % G.1, Nat.mod_lt p.1
              (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.2))⟩ : Fin G.1) = v := Fin.ext hwv
          simpa [pairEquiv, hv_eq] using hvJ
      · rintro ⟨⟨u, w⟩, ⟨⟨huw, hnadj⟩, huJ | hwJ⟩, rfl⟩
        · refine ⟨u, huJ, ?_⟩
          have hne : u.castSucc.1 ≠ G.1 := Nat.ne_of_lt u.2
          have hlt1 : (block0 G.1 (pairEquiv G.1 (u, w))).1 < G.1 * G.1 :=
            (pairEquiv G.1 (u, w)).2
          dsimp only [minKUnionReductionSets]
          simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left hlt1]
          have hp_eq : (pairEquiv G.1).symm (pairEquiv G.1 (u, w)) = (u, w) :=
            (pairEquiv G.1).symm_apply_apply (u, w)
          have hdiv : (block0 G.1 (pairEquiv G.1 (u, w))).1 / G.1 = u.1 :=
            congrArg (fun z : Fin G.1 × Fin G.1 ↦ z.1.1) hp_eq
          have hmod : (block0 G.1 (pairEquiv G.1 (u, w))).1 % G.1 = w.1 :=
            congrArg (fun z : Fin G.1 × Fin G.1 ↦ z.2.1) hp_eq
          refine ⟨by rw [hdiv, hmod]; exact huw, ?_, Or.inl hdiv⟩
          convert hnadj using 2 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
        · refine ⟨w, hwJ, ?_⟩
          have hne : w.castSucc.1 ≠ G.1 := Nat.ne_of_lt w.2
          have hlt1 : (block0 G.1 (pairEquiv G.1 (u, w))).1 < G.1 * G.1 :=
            (pairEquiv G.1 (u, w)).2
          dsimp only [minKUnionReductionSets]
          simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [dite_eq_left hlt1]
          have hp_eq : (pairEquiv G.1).symm (pairEquiv G.1 (u, w)) = (u, w) :=
            (pairEquiv G.1).symm_apply_apply (u, w)
          have hdiv : (block0 G.1 (pairEquiv G.1 (u, w))).1 / G.1 = u.1 :=
            congrArg (fun z : Fin G.1 × Fin G.1 ↦ z.1.1) hp_eq
          have hmod : (block0 G.1 (pairEquiv G.1 (u, w))).1 % G.1 = w.1 :=
            congrArg (fun z : Fin G.1 × Fin G.1 ↦ z.2.1) hp_eq
          refine ⟨by rw [hdiv, hmod]; exact huw, ?_, Or.inr hmod⟩
          convert hnadj using 2 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
    rw [himg, Finset.card_image_of_injective _ (pairEquiv G.1).injective]
  have hsum0 : ∑ v ∈ JFin, compDeg G v = A₀.card + C₀.card := by
    have h1 : ∑ v ∈ JFin, compDeg G v =
        ∑ v ∈ JFin, ∑ x ∈ E₀, if x.1 = v ∨ x.2 = v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← compDeg_eq_pair_filter G v, Finset.card_filter]
      simp only [E₀, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x.1 < x.2 ∧ ¬ G.2.Adj x.1 x.2 <;>
        by_cases h2 : x.1 = v ∨ x.2 = v <;> simp [h1, h2]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ x ∈ E₀, (∑ v ∈ JFin, if x.1 = v ∨ x.2 = v then 1 else 0) =
        ∑ x ∈ E₀, ((if x.1 ∈ JFin ∨ x.2 ∈ JFin then 1 else 0) +
          (if x.1 ∈ JFin ∧ x.2 ∈ JFin then 1 else 0)) := by
      refine Finset.sum_congr rfl fun ⟨u, w⟩ hx ↦ ?_
      have huw : u ≠ w := ne_of_lt (Finset.mem_filter.mp hx).2.1
      have hsplit : (∑ v ∈ JFin, if u = v ∨ w = v then 1 else 0) =
          (∑ v ∈ JFin, if u = v then 1 else 0) + (∑ v ∈ JFin, if w = v then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u = v <;> by_cases hwv : w = v
        · exact (huw (huv.trans hwv.symm)).elim
        · simp [huv, hwv]
        · simp [huv, hwv]
        · simp [huv, hwv]
      rw [hsplit]
      have su : (∑ v ∈ JFin, if u = v then 1 else 0) = if u ∈ JFin then 1 else 0 :=
        Finset.sum_ite_eq JFin u (fun _ ↦ 1)
      have sw : (∑ v ∈ JFin, if w = v then 1 else 0) = if w ∈ JFin then 1 else 0 :=
        Finset.sum_ite_eq JFin w (fun _ ↦ 1)
      rw [su, sw]
      by_cases hu : u ∈ JFin <;> by_cases hw : w ∈ JFin <;> simp [hu, hw]
    rw [h2, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
  have hcard1 : (Finset.univ.filter fun r : Fin (G.1 * G.1) ↦
      block1 G.1 r ∈ I.coverSet J).card = ∑ v ∈ JFin, ((G.1 - 1) - compDeg G v) := by
    let fiber : Fin G.1 → Finset (Fin (G.1 * G.1)) := fun v ↦
      (Finset.univ.filter fun t : Fin G.1 ↦ t.1 < (G.1 - 1) - compDeg G v).map
        ⟨fun t ↦ pairEquiv G.1 (v, t),
          fun _ _ h ↦ (Prod.mk.inj ((pairEquiv G.1).injective h)).2⟩
    have hunion : (Finset.univ.filter fun r : Fin (G.1 * G.1) ↦
        block1 G.1 r ∈ I.coverSet J) = JFin.biUnion fiber := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, fiber]
      rw [hmem_iff]
      constructor
      · rintro ⟨v, hvJ, hq⟩
        have hne : v.castSucc.1 ≠ G.1 := Nat.ne_of_lt v.2
        have hn0 : ¬ (block1 G.1 r).1 < G.1 * G.1 := by dsimp [block1]; omega
        have hlt2 : (block1 G.1 r).1 < 2 * (G.1 * G.1) := by
          have := r.2; dsimp [block1]; omega
        dsimp only [minKUnionReductionSets] at hq
        simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [dite_eq_right hn0, dite_eq_left hlt2] at hq
        have hsub : (block1 G.1 r).1 - G.1 * G.1 = r.1 := by dsimp [block1]; omega
        simp only [hsub] at hq
        rcases hq with ⟨hv_eq, ht⟩
        let t : Fin G.1 := ⟨r.1 % G.1, Nat.mod_lt r.1
          (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt r.2))⟩
        have hv_fin : (⟨r.1 / G.1, Nat.div_lt_of_lt_mul r.2⟩ : Fin G.1) = v := Fin.ext hv_eq.symm
        refine ⟨v, hvJ, t, ?_, ?_⟩
        · have hcomp :
              (Finset.univ.filter fun w : Fin G.1 ↦
                w ≠ ⟨r.1 / G.1, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
                  ¬ G.2.Adj ⟨r.1 / G.1, Nat.div_lt_of_lt_mul (by omega)⟩ w).card =
                compDeg G ⟨r.1 / G.1, Nat.div_lt_of_lt_mul r.2⟩ := by
            dsimp only [compDeg]
            congr 1
            ext w
            simp
          rw [hcomp, hv_fin] at ht
          exact ht
        · rw [← hv_fin]; exact (pairEquiv G.1).apply_symm_apply r
      · rintro ⟨v, hvJ, t, ht, hr⟩
        change pairEquiv G.1 (v, t) = r at hr
        subst hr
        refine ⟨v, hvJ, ?_⟩
        have hne : v.castSucc.1 ≠ G.1 := Nat.ne_of_lt v.2
        have hn0 : ¬ (block1 G.1 (pairEquiv G.1 (v, t))).1 < G.1 * G.1 := by
          dsimp [block1]; omega
        have hlt2 : (block1 G.1 (pairEquiv G.1 (v, t))).1 < 2 * (G.1 * G.1) := by
          have := (pairEquiv G.1 (v, t)).2; dsimp [block1]; omega
        dsimp only [minKUnionReductionSets]
        simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_right hn0, dite_eq_left hlt2]
        have hsub : (block1 G.1 (pairEquiv G.1 (v, t))).1 - G.1 * G.1 =
            (pairEquiv G.1 (v, t)).1 := by dsimp [block1]; omega
        have hp_eq := (pairEquiv G.1).symm_apply_apply (v, t)
        have hdiv : (pairEquiv G.1 (v, t)).1 / G.1 = v.1 :=
          congrArg (fun z : Fin G.1 × Fin G.1 ↦ z.1.1) hp_eq
        have hmod : (pairEquiv G.1 (v, t)).1 % G.1 = t.1 :=
          congrArg (fun z : Fin G.1 × Fin G.1 ↦ z.2.1) hp_eq
        simp only [hsub, hdiv, hmod]
        have hcomp :
            (Finset.univ.filter fun w : Fin G.1 ↦ w ≠ v ∧ ¬ G.2.Adj v w).card =
              compDeg G v := by
          dsimp only [compDeg]
          congr 1
          ext w
          simp
        change v.1 = v.1 ∧
          t.1 < (G.1 - 1) - (Finset.univ.filter fun w : Fin G.1 ↦ w ≠ v ∧ ¬ G.2.Adj v w).card
        rw [hcomp]
        exact ⟨rfl, ht⟩
    have hdisj : Set.PairwiseDisjoint (JFin : Set (Fin G.1)) fiber := by
      intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hr1
      obtain ⟨t₂, _, h⟩ := Finset.mem_map.mp hr2
      exact hne (Prod.mk.inj ((pairEquiv G.1).injective h)).1.symm
    rw [hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_map]
    let k := (G.1 - 1) - compDeg G v
    have hk_lt : k < G.1 := by omega
    have himg : (Finset.univ.filter fun t : Fin G.1 ↦ t.1 < k).image Fin.val =
        Finset.range k := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨t, ht, htm⟩ ↦ htm ▸ ht, fun hm ↦ ⟨⟨m, hm.trans hk_lt⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hcard2 : (Finset.univ.filter fun r : Fin (G.1 * G.1) ↦
      block2 G.1 r ∈ I.coverSet J).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hmem
    obtain ⟨v, _, hq⟩ := (hmem_iff (block2 G.1 r)).mp hmem
    have hne : v.castSucc.1 ≠ G.1 := Nat.ne_of_lt v.2
    have hn0 : ¬ (block2 G.1 r).1 < G.1 * G.1 := by dsimp [block2]; omega
    have hn1 : ¬ (block2 G.1 r).1 < 2 * (G.1 * G.1) := by dsimp [block2]; omega
    dsimp only [minKUnionReductionSets] at hq
    simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [dite_eq_right hn0, dite_eq_right hn1] at hq
    exact Bool.noConfusion hq
  rw [I.coverCard_def, card_eq_blocks, hcard0, hcard1, hcard2, Nat.add_zero]
  have hC_eq : C₀ = (JFin ×ˢ JFin).filter fun x : Fin G.1 × Fin G.1 ↦
      x.1 < x.2 ∧ ¬ G.2.Adj x.1 x.2 := by
    ext ⟨u, w⟩
    simp only [C₀, E₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    tauto
  have hC_le_A : C₀.card ≤ A₀.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [C₀, A₀, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, Or.inl hx.2.1⟩
  have htot : (∑ v ∈ JFin, compDeg G v) + (∑ v ∈ JFin, ((G.1 - 1) - compDeg G v)) =
      JFin.card * (G.1 - 1) := by
    rw [← Finset.sum_add_distrib]
    have hcon : ∑ v ∈ JFin, (compDeg G v + ((G.1 - 1) - compDeg G v)) =
        ∑ _v ∈ JFin, (G.1 - 1) :=
      Finset.sum_congr rfl fun v _ ↦ Nat.add_sub_cancel' (compDeg_le G v)
    rw [hcon, Finset.sum_const, smul_eq_mul]
  rw [← hC_eq]
  omega

/-- Exact soundness and completeness of Karp's Independent-Set-to-Min-$k$-Union reduction:
`independentSetToMinKUnion inst ∈ minKUnionDecisionLanguage` if and only if
`inst ∈ independentSetLanguage`. -/
theorem independentSetToMinKUnion_mem_iff (inst : IndependentSetInstance) :
    independentSetToMinKUnion inst ∈ minKUnionDecisionLanguage ↔
      inst ∈ independentSetLanguage := by
  by_cases hs0 : inst.2 = 0
  · rcases inst with ⟨G, s⟩; dsimp only at hs0; subst hs0
    rw [independentSetToMinKUnion_zero]
    exact ⟨fun _ ↦ zero_mem_independentSetLanguage G, fun _ ↦ yesWitnessMinKUnion_mem⟩
  · by_cases hlt : inst.1.1 < inst.2
    · rw [independentSetToMinKUnion_of_lt hs0 hlt]
      refine ⟨fun h ↦ (noWitnessMinKUnion_not_mem h).elim, fun hmem ↦ ?_⟩
      obtain ⟨A, hA⟩ := (mem_independentSetLanguage_iff).mp hmem
      have hle : A.card ≤ inst.1.1 := by simpa using A.card_le_univ
      have hcard := hA.card_eq
      omega
    · rw [independentSetToMinKUnion_def]
      simp only [hs0, hlt, ↓reduceIte]
      classical
      let V := inst.1.1
      let G := inst.1.2
      let s := inst.2
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hsV : s ≤ V := Nat.le_of_not_lt hlt
      have hV1 : 1 ≤ V := hs1.trans hsV
      let I : MaxKCoverInstance := ⟨3 * (V * V), V + 1, minKUnionReductionSets inst.1, s⟩
      let B : ℕ := s * (V - 1) - s * (s - 1) / 2
      have hV_univ : I.sets ⟨V, Nat.lt_succ_self V⟩ = Finset.univ := by
        dsimp only [I, minKUnionReductionSets]
        exact ite_eq_left rfl
      have hvalid : IsMinKUnionValid I :=
        (isMinKUnionValid_iff I).mpr ⟨hs1, by dsimp [I]; omega, fun q ↦
          ⟨⟨V, Nat.lt_succ_self V⟩, hV_univ ▸ Finset.mem_univ q⟩⟩
      rw [mem_minKUnionDecisionLanguage_iff, mem_independentSetLanguage_iff]
      refine (and_iff_right hvalid).trans ?_
      change (∃ J : Finset ℕ, IsMinKUnionFeasible I J ∧ I.coverCard J ≤ B) ↔ _
      constructor
      · rintro ⟨J, hJ, hcov⟩
        obtain ⟨hJ_lt, hJ_card⟩ := (isMinKUnionFeasible_iff I J).mp hJ
        have hV_not_mem : V ∉ J := by
          intro hVJ
          have hsub : Finset.univ ⊆ I.coverSet J := fun q _ ↦
            (I.mem_coverSet_iff J q).mpr
              ⟨⟨V, Nat.lt_succ_self V⟩, hVJ, hV_univ ▸ Finset.mem_univ q⟩
          have hcard_univ : 3 * (V * V) ≤ I.coverCard J := by
            have := Finset.card_le_card hsub
            simpa [I.coverCard_def, I] using this
          have hV_sq : 1 ≤ V * V := Nat.mul_pos hV1 hV1
          have hs_mul : s * (V - 1) ≤ V * (V - 1) := Nat.mul_le_mul_right (V - 1) hsV
          have hV_mul : V * (V - 1) ≤ V * V := Nat.mul_le_mul_left V (Nat.sub_le V 1)
          omega
        let JFin : Finset (Fin V) := Finset.univ.filter fun v : Fin V ↦ v.1 ∈ J
        have himg : JFin.image Fin.val = J := by
          ext i
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, JFin]
          refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ hv, fun hi ↦ ?_⟩
          have hilt : i < V + 1 := hJ_lt i hi
          have hine : i ≠ V := fun h ↦ hV_not_mem (h ▸ hi)
          exact ⟨⟨i, by omega⟩, hi, rfl⟩
        have hJFin_card : JFin.card = s := by
          rw [← himg] at hJ_card
          rw [Finset.card_image_of_injective JFin Fin.val_injective] at hJ_card
          exact hJ_card
        have hcov_eq : I.coverCard J =
            s * (V - 1) -
              ((JFin ×ˢ JFin).filter fun x : Fin V × Fin V ↦
                x.1 < x.2 ∧ ¬ G.Adj x.1 x.2).card := by
          have hI_eq : I.coverCard J =
              (⟨3 * (V * V), V + 1, minKUnionReductionSets inst.1, 1⟩ :
                MaxKCoverInstance).coverCard (JFin.image Fin.val) := by
            simp only [MaxKCoverInstance.coverCard_def, MaxKCoverInstance.coverSet_def, I, himg]
          rw [hI_eq, coverCard_reduction_eq inst.1 hV1 JFin, hJFin_card]
        let P₀ := (JFin ×ˢ JFin).filter fun x : Fin V × Fin V ↦ x.1 < x.2
        let C₀ := (JFin ×ˢ JFin).filter fun x : Fin V × Fin V ↦ x.1 < x.2 ∧ ¬ G.Adj x.1 x.2
        have hP₀_card : P₀.card = s * (s - 1) / 2 := by
          rw [card_lt_pairs JFin, hJFin_card]
        have hC_sub_P : C₀ ⊆ P₀ := fun x hx ↦ by
          simp only [C₀, P₀, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        have hC_le_P : C₀.card ≤ s * (s - 1) / 2 := hP₀_card ▸ Finset.card_le_card hC_sub_P
        have hP_le_sV : s * (s - 1) / 2 ≤ s * (V - 1) :=
          (Nat.div_le_self (s * (s - 1)) 2).trans
            (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hsV 1))
        have hP_le_C : P₀.card ≤ C₀.card := by
          rw [hP₀_card]
          rw [hcov_eq] at hcov
          change s * (V - 1) - C₀.card ≤ s * (V - 1) - s * (s - 1) / 2 at hcov
          omega
        have hC_eq_P : C₀ = P₀ := Finset.eq_of_subset_of_card_le hC_sub_P hP_le_C
        refine ⟨JFin, ⟨fun u hu v hv huv hadj ↦ ?_, hJFin_card⟩⟩
        rcases lt_or_gt_of_ne huv with hlt_uv | hlt_vu
        · have hmemP : (u, v) ∈ P₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hlt_uv⟩
          rw [← hC_eq_P] at hmemP
          exact (Finset.mem_filter.mp hmemP).2.2 hadj
        · have hmemP : (v, u) ∈ P₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hlt_vu⟩
          rw [← hC_eq_P] at hmemP
          exact (Finset.mem_filter.mp hmemP).2.2 (G.adj_symm hadj)
      · rintro ⟨A, hA_indep, hA_card⟩
        let J : Finset ℕ := A.image Fin.val
        have hJ_feas : IsMinKUnionFeasible I J := by
          refine (isMinKUnionFeasible_iff I J).mpr ⟨fun i hi ↦ ?_, ?_⟩
          · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.lt_succ_of_lt v.2
          · rw [Finset.card_image_of_injective A Fin.val_injective]; exact hA_card
        have hcov_eq : I.coverCard J =
            s * (V - 1) -
              ((A ×ˢ A).filter fun x : Fin V × Fin V ↦
                x.1 < x.2 ∧ ¬ G.Adj x.1 x.2).card := by
          have hI_eq : I.coverCard J =
              (⟨3 * (V * V), V + 1, minKUnionReductionSets inst.1, 1⟩ :
                MaxKCoverInstance).coverCard (A.image Fin.val) :=
            rfl
          rw [hI_eq, coverCard_reduction_eq inst.1 hV1 A, hA_card]
        have hfilter_eq :
            ((A ×ˢ A).filter fun x : Fin V × Fin V ↦ x.1 < x.2 ∧ ¬ G.Adj x.1 x.2) =
            (A ×ˢ A).filter fun x : Fin V × Fin V ↦ x.1 < x.2 := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          refine ⟨fun ⟨hmem, hlt_uw, _⟩ ↦ ⟨hmem, hlt_uw⟩, fun ⟨⟨hu, hw⟩, hlt_uw⟩ ↦
            ⟨⟨hu, hw⟩, hlt_uw, hA_indep hu hw (ne_of_lt hlt_uw)⟩⟩
        rw [hfilter_eq, card_lt_pairs A, hA_card] at hcov_eq
        exact ⟨J, hJ_feas, hcov_eq.le⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`minKUnionDecisionLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_minKUnion :
    PolyTimeManyOneReducible encodeIndependentSet encodeMaxKCoverDecision
      independentSetLanguage minKUnionDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToMinKUnion, computableInPolyTime_independentSetToMinKUnion,
      fun inst ↦ (independentSetToMinKUnion_mem_iff inst).symm⟩

/-- `minKUnionDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeMaxKCoverDecision`. -/
theorem minKUnionDecisionLanguage_isNPHard :
    IsNPHard encodeMaxKCoverDecision minKUnionDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_minKUnion)

/-- **$\mathrm{NP}$-Completeness of Min-$k$-Union**: `minKUnionDecisionLanguage` is
unconditionally $\mathrm{NP}$-complete under `encodeMaxKCoverDecision`. -/
theorem minKUnionDecisionLanguage_isNPComplete :
    IsNPComplete encodeMaxKCoverDecision minKUnionDecisionLanguage :=
  isNPComplete_iff.mpr ⟨minKUnionDecisionLanguage_inNP, minKUnionDecisionLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Min-$k$-Union**:
`minKUnionDecisionLanguage` belongs to `InP encodeMaxKCoverDecision` if and only if
`InP encodeMaxKCoverDecision` and `InNP encodeMaxKCoverDecision` coincide on all languages over
`MaxKCoverInstance × ℕ`. -/
theorem inP_minKUnionDecisionLanguage_iff_eq :
    InP encodeMaxKCoverDecision minKUnionDecisionLanguage ↔
      {S : Set (MaxKCoverInstance × ℕ) | InP encodeMaxKCoverDecision S} =
        {S : Set (MaxKCoverInstance × ℕ) | InNP encodeMaxKCoverDecision S} :=
  minKUnionDecisionLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `independentSetToMinKUnion yesWitnessIndependentSet`
belongs to `minKUnionDecisionLanguage`. -/
theorem independentSetToMinKUnion_yesWitness_mem :
    independentSetToMinKUnion yesWitnessIndependentSet ∈ minKUnionDecisionLanguage :=
  (independentSetToMinKUnion_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete negative reduction witness: `independentSetToMinKUnion noWitnessIndependentSet`
does not belong to `minKUnionDecisionLanguage`. -/
theorem independentSetToMinKUnion_noWitness_not_mem :
    independentSetToMinKUnion noWitnessIndependentSet ∉ minKUnionDecisionLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem
      ((independentSetToMinKUnion_mem_iff noWitnessIndependentSet).mp h)

end Computability
