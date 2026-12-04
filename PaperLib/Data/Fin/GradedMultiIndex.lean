module

public import PaperLib.Data.Fin.ColexRanking
public import PaperLib.Data.Finset.MultiIndexOrder

/-!
# Graded Multi-Index Strata, Graded Colexicographical Ranking, and Coordinatewise Differences

This module develops the degree-graded decomposition and graded colexicographical linear indexing
of bounded-degree multi-index simplices $I_l^d = \{\alpha \in \mathbb{N}_0^d \mid |\alpha| \le l\}$
on `MultiIndex d` (building on `MultiIndex.degreeEqFinset` from
`PaperLib.Data.Finset.MultiIndexOrder`):

1. **Exact-degree multi-index strata**: the subtype `MultiIndex.DegreeEqIndex`, the universal
   stars-and-bars cardinality identity
   $|{\{\alpha \in \mathbb{N}_0^d \mid |\alpha| = k\}}| = \binom{d + k - 1}{k}$ (valid for all
   $d, k \in \mathbb{N}$, including $d = 0$), and the hockey-stick summation identities
   `MultiIndex.sum_choose_degreeEq` and `MultiIndex.sum_fin_choose_degreeEq`.
2. **Within-stratum colexicographical ranking**: the colexicographical image
   `MultiIndex.colexEqSimplexFinset`, canonical order isomorphism `MultiIndex.colexEqRankOrderIso`,
   bijection `MultiIndex.colexEqRankEquiv`, and ranking/unranking maps `MultiIndex.colexEqRank` and
   `MultiIndex.colexEqUnrank` preserving the colexicographical order on each degree stratum.
3. **Graded colexicographical ranking on $I_l^d$**: the disjoint-union decomposition
   `MultiIndex.gradedSigmaEquiv`, block-sum equivalence `MultiIndex.gradedRankEquiv`, and graded
   ranking bijection `MultiIndex.gradedDegreeLeRankEquiv` (`MultiIndex.gradedDegreeLeRank` and
   `MultiIndex.gradedDegreeLeUnrank`), together with its graded colexicographical order
   characterization, initial-segment compatibility under the degree-stepping embedding
   `MultiIndex.degreeLeCastLe`, and threshold characterization
   `MultiIndex.val_gradedDegreeLeRank_lt_choose_iff_degree_le`.
4. **Coordinatewise integer differences**: `MultiIndex.intDiff` and the strict colexicographical
   order-reversal lemma `MultiIndex.colex_intDiff_lt_of_toColex_lt`, accompanied by concrete
   ranking and difference witnesses.

## Main declarations

- `MultiIndex.DegreeEqIndex`, `MultiIndex.card_degreeEqFinset`,
  `MultiIndex.card_degreeEqIndex`, `MultiIndex.sum_choose_degreeEq`,
  `MultiIndex.sum_fin_choose_degreeEq`: exact-degree multi-index strata and hockey-stick identities.
- `MultiIndex.colexEqSimplexFinset`, `MultiIndex.degreeEqEquivColexSubtype`,
  `MultiIndex.colexEqRankOrderIso`, `MultiIndex.colexEqRankEquiv`, `MultiIndex.colexEqRank`,
  `MultiIndex.colexEqUnrank`: colexicographical ranking within each exact-degree stratum.
- `MultiIndex.gradedSigmaEquiv`, `MultiIndex.gradedRankEquiv`,
  `MultiIndex.gradedDegreeLeRankEquiv`, `MultiIndex.gradedDegreeLeRank`,
  `MultiIndex.gradedDegreeLeUnrank`, `MultiIndex.degreeLeCastLe`,
  `MultiIndex.gradedDegreeLeRank_lt_iff`, `MultiIndex.gradedDegreeLeRank_degreeLeCastLe`,
  `MultiIndex.val_gradedDegreeLeRank_lt_choose_iff_degree_le`: graded colexicographical ranking and
  initial-segment compatibility across degree bounds.
- `MultiIndex.intDiff`, `MultiIndex.colex_intDiff_lt_of_toColex_lt`: coordinatewise integer
  differences and colexicographical order reversal.
-/

@[expose] public section

open Finset

namespace MultiIndex

section ExactDegreeStrata

/-- The subtype of $d$-dimensional multi-indices of exact total degree $k$,
$\{\alpha \in \mathbb{N}_0^d \mid \alpha \in \mathrm{degreeEqFinset}\, d\, k\}$. -/
abbrev DegreeEqIndex (d k : ℕ) : Type :=
  {α : MultiIndex d // α ∈ degreeEqFinset d k}

/-- Exact-degree stars-and-bars cardinality formula: for all $d, k \in \mathbb{N}$ (including
$d = 0$), the number of $d$-dimensional multi-indices of exact total degree $k$ equals
$\binom{d + k - 1}{k}$. -/
@[simp, grind =]
theorem card_degreeEqFinset (d k : ℕ) :
    (degreeEqFinset d k).card = Nat.choose (d + k - 1) k := by
  cases k with
  | zero =>
    have heq : degreeEqFinset d 0 = degreeLeFinset d 0 := by
      ext α
      simp
    rw [heq, card_degreeLeFinset_eq_choose]
    simp
  | succ k =>
    have hdisj : Disjoint (degreeLeFinset d k) (degreeEqFinset d (k + 1)) := by
      rw [disjoint_left]
      intro α hle heq
      rw [mem_degreeLeFinset_iff] at hle
      rw [mem_degreeEqFinset_iff] at heq
      omega
    have hunion : degreeLeFinset d (k + 1) = degreeLeFinset d k ∪ degreeEqFinset d (k + 1) := by
      ext α
      simp only [mem_union, mem_degreeLeFinset_iff, mem_degreeEqFinset_iff]
      omega
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_degreeLeFinset_eq_choose,
      card_degreeLeFinset_eq_choose] at hcard
    cases d with
    | zero =>
      simp only [add_zero, Nat.choose_zero_right] at hcard
      have heq0 : (degreeEqFinset 0 (k + 1)).card = 0 := by omega
      rw [heq0]
      simp
    | succ d =>
      have hpas : Nat.choose (k + 1 + (d + 1)) (d + 1) =
          Nat.choose (k + (d + 1)) (d + 1) + Nat.choose (k + (d + 1)) d := by
        have h1 : k + 1 + (d + 1) = (k + (d + 1)) + 1 := by omega
        rw [h1, Nat.choose_succ_succ (k + (d + 1)) d, add_comm]
      have hsym : Nat.choose (d + 1 + (k + 1) - 1) (k + 1) = Nat.choose (k + (d + 1)) d := by
        have h1 : d + 1 + (k + 1) - 1 = k + (d + 1) := by omega
        have h2 : k + (d + 1) - d = k + 1 := by omega
        rw [h1, ← Nat.choose_symm (by omega : d ≤ k + (d + 1)), h2]
      omega

/-- The cardinality of the exact-degree multi-index subtype `MultiIndex.DegreeEqIndex d k` equals
$\binom{d + k - 1}{k}$. -/
theorem card_degreeEqIndex (d k : ℕ) :
    Fintype.card (DegreeEqIndex d k) = Nat.choose (d + k - 1) k := by
  rw [Fintype.card_coe, card_degreeEqFinset]

/-- Hockey-stick summation identity over `Finset.range (l + 1)`:
$\sum_{k=0}^l \binom{d + k - 1}{k} = \binom{l + d}{d}$ for all $d, l \in \mathbb{N}$. -/
theorem sum_choose_degreeEq (d l : ℕ) :
    (∑ k ∈ range (l + 1), Nat.choose (d + k - 1) k) = Nat.choose (l + d) d := by
  have hdisj :
      ((range (l + 1) : Set ℕ).PairwiseDisjoint (fun k ↦ degreeEqFinset d k)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun α hi hj ↦
      hij ((mem_degreeEqFinset_iff.mp hi).symm.trans (mem_degreeEqFinset_iff.mp hj))
  have hbi : (range (l + 1)).biUnion (fun k ↦ degreeEqFinset d k) = degreeLeFinset d l := by
    ext α
    simp only [mem_biUnion, mem_range, mem_degreeEqFinset_iff, mem_degreeLeFinset_iff]
    exact ⟨fun ⟨k, hk, hdeg⟩ ↦ by omega, fun hle ↦ ⟨α.degree, by omega, rfl⟩⟩
  have hcard := congrArg Finset.card hbi
  rw [card_biUnion hdisj, card_degreeLeFinset_eq_choose] at hcard
  simpa only [card_degreeEqFinset] using hcard

/-- `Fin (l + 1)`-indexed hockey-stick summation identity:
$\sum_{k : \mathrm{Fin}(l + 1)} \binom{d + k - 1}{k} = \binom{l + d}{d}$ for all
$d, l \in \mathbb{N}$. -/
theorem sum_fin_choose_degreeEq (d l : ℕ) :
    (∑ k : Fin (l + 1), Nat.choose (d + k.1 - 1) k.1) = Nat.choose (l + d) d := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Nat.choose (d + k - 1) k) (l + 1),
    sum_choose_degreeEq]

/-- The exact-degree stratum `MultiIndex.degreeEqFinset d k` embedded into `Colex (MultiIndex d)`
for colexicographical sorting. -/
def colexEqSimplexFinset (d k : ℕ) : Finset (Colex (MultiIndex d)) :=
  (degreeEqFinset d k).map toColex.toEmbedding

/-- Defining formula for `MultiIndex.colexEqSimplexFinset`. -/
theorem colexEqSimplexFinset_def (d k : ℕ) :
    colexEqSimplexFinset d k = (degreeEqFinset d k).map toColex.toEmbedding := rfl

/-- Membership in `MultiIndex.colexEqSimplexFinset d k` corresponds to membership of `ofColex x` in
`MultiIndex.degreeEqFinset d k`. -/
@[simp, grind =]
theorem mem_colexEqSimplexFinset_iff {d k : ℕ} {x : Colex (MultiIndex d)} :
    x ∈ colexEqSimplexFinset d k ↔ ofColex x ∈ degreeEqFinset d k := by
  simp [colexEqSimplexFinset]

/-- The cardinality of `MultiIndex.colexEqSimplexFinset d k` equals $\binom{d + k - 1}{k}$. -/
@[simp, grind =]
theorem card_colexEqSimplexFinset (d k : ℕ) :
    (colexEqSimplexFinset d k).card = Nat.choose (d + k - 1) k := by
  simp [colexEqSimplexFinset]

/-- Canonical equivalence between `MultiIndex.DegreeEqIndex d k` and the colexicographically
ordered subtype `{x : Colex (MultiIndex d) // x ∈ colexEqSimplexFinset d k}`. -/
def degreeEqEquivColexSubtype (d k : ℕ) :
    DegreeEqIndex d k ≃ {x : Colex (MultiIndex d) // x ∈ colexEqSimplexFinset d k} :=
  toColex.subtypeEquiv fun _ ↦ mem_colexEqSimplexFinset_iff.symm

/-- Defining subtype-equivalence formula for `MultiIndex.degreeEqEquivColexSubtype`. -/
theorem degreeEqEquivColexSubtype_def (d k : ℕ) :
    degreeEqEquivColexSubtype d k =
      toColex.subtypeEquiv fun _ ↦ mem_colexEqSimplexFinset_iff.symm := rfl

/-- Forward underlying colexicographical element of `MultiIndex.degreeEqEquivColexSubtype`. -/
@[simp, grind =]
theorem val_degreeEqEquivColexSubtype_apply (d k : ℕ) (α : DegreeEqIndex d k) :
    (degreeEqEquivColexSubtype d k α).1 = toColex α.1 := rfl

/-- Inverse underlying multi-index of `MultiIndex.degreeEqEquivColexSubtype`. -/
@[simp, grind =]
theorem val_degreeEqEquivColexSubtype_symm_apply (d k : ℕ)
    (x : {x : Colex (MultiIndex d) // x ∈ colexEqSimplexFinset d k}) :
    ((degreeEqEquivColexSubtype d k).symm x).1 = ofColex x.1 := rfl

end ExactDegreeStrata

noncomputable section ColexEqRanking

/-- Canonical order isomorphism from `{x : Colex (MultiIndex d) // x ∈ colexEqSimplexFinset d k}`
onto `Fin (Nat.choose (d + k - 1) k)`. -/
def colexEqRankOrderIso (d k : ℕ) :
    {x : Colex (MultiIndex d) // x ∈ colexEqSimplexFinset d k} ≃o
      Fin (Nat.choose (d + k - 1) k) :=
  ((colexEqSimplexFinset d k).orderIsoOfFin (card_colexEqSimplexFinset d k)).symm

/-- Defining formula for `MultiIndex.colexEqRankOrderIso`. -/
theorem colexEqRankOrderIso_def (d k : ℕ) :
    colexEqRankOrderIso d k =
      ((colexEqSimplexFinset d k).orderIsoOfFin (card_colexEqSimplexFinset d k)).symm := rfl

/-- Canonical colexicographical ranking bijection between `MultiIndex.DegreeEqIndex d k` and
`Fin (Nat.choose (d + k - 1) k)`. -/
def colexEqRankEquiv (d k : ℕ) : DegreeEqIndex d k ≃ Fin (Nat.choose (d + k - 1) k) :=
  (degreeEqEquivColexSubtype d k).trans (colexEqRankOrderIso d k).toEquiv

/-- Defining formula for `MultiIndex.colexEqRankEquiv`. -/
theorem colexEqRankEquiv_def (d k : ℕ) :
    colexEqRankEquiv d k =
      (degreeEqEquivColexSubtype d k).trans (colexEqRankOrderIso d k).toEquiv := rfl

/-- The within-stratum colexicographical linear index of an exact-degree multi-index
$\alpha \in \mathrm{DegreeEqIndex}\, d\, k$. -/
def colexEqRank {d k : ℕ} (α : DegreeEqIndex d k) : Fin (Nat.choose (d + k - 1) k) :=
  colexEqRankEquiv d k α

/-- Defining formula for `MultiIndex.colexEqRank`. -/
theorem colexEqRank_def {d k : ℕ} (α : DegreeEqIndex d k) :
    colexEqRank α = colexEqRankEquiv d k α := rfl

/-- The inverse within-stratum colexicographical unranking map sending
$i \in \mathrm{Fin}\binom{d + k - 1}{k}$ to its unique multi-index in
`MultiIndex.DegreeEqIndex d k`. -/
def colexEqUnrank (d k : ℕ) (i : Fin (Nat.choose (d + k - 1) k)) : DegreeEqIndex d k :=
  (colexEqRankEquiv d k).symm i

/-- Defining formula for `MultiIndex.colexEqUnrank`. -/
theorem colexEqUnrank_def (d k : ℕ) (i : Fin (Nat.choose (d + k - 1) k)) :
    colexEqUnrank d k i = (colexEqRankEquiv d k).symm i := rfl

/-- Forward evaluation of `MultiIndex.colexEqRankOrderIso` in terms of `MultiIndex.colexEqRank`
and `MultiIndex.degreeEqEquivColexSubtype`. -/
@[simp, grind =]
theorem colexEqRankOrderIso_apply (d k : ℕ)
    (x : {x : Colex (MultiIndex d) // x ∈ colexEqSimplexFinset d k}) :
    colexEqRankOrderIso d k x = colexEqRank ((degreeEqEquivColexSubtype d k).symm x) := by
  rw [colexEqRank_def, colexEqRankEquiv_def, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Inverse evaluation of `MultiIndex.colexEqRankOrderIso` in terms of `MultiIndex.colexEqUnrank`
and `MultiIndex.degreeEqEquivColexSubtype`. -/
@[simp, grind =]
theorem colexEqRankOrderIso_symm_apply (d k : ℕ) (i : Fin (Nat.choose (d + k - 1) k)) :
    (colexEqRankOrderIso d k).symm i = degreeEqEquivColexSubtype d k (colexEqUnrank d k i) := by
  rw [colexEqUnrank_def, colexEqRankEquiv_def, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Forward evaluation of `MultiIndex.colexEqRankEquiv` equals `MultiIndex.colexEqRank`. -/
@[simp, grind =]
theorem colexEqRankEquiv_apply {d k : ℕ} (α : DegreeEqIndex d k) :
    colexEqRankEquiv d k α = colexEqRank α := rfl

/-- Inverse evaluation of `MultiIndex.colexEqRankEquiv` equals `MultiIndex.colexEqUnrank`. -/
@[simp, grind =]
theorem colexEqRankEquiv_symm_apply (d k : ℕ) (i : Fin (Nat.choose (d + k - 1) k)) :
    (colexEqRankEquiv d k).symm i = colexEqUnrank d k i := rfl

/-- Left-inverse identity `colexEqUnrank d k (colexEqRank α) = α`. -/
@[simp, grind =]
theorem colexEqUnrank_colexEqRank {d k : ℕ} (α : DegreeEqIndex d k) :
    colexEqUnrank d k (colexEqRank α) = α :=
  (colexEqRankEquiv d k).symm_apply_apply α

/-- Right-inverse identity `colexEqRank (colexEqUnrank d k i) = i`. -/
@[simp, grind =]
theorem colexEqRank_colexEqUnrank (d k : ℕ) (i : Fin (Nat.choose (d + k - 1) k)) :
    colexEqRank (colexEqUnrank d k i) = i :=
  (colexEqRankEquiv d k).apply_symm_apply i

/-- Strict order-preservation of `MultiIndex.colexEqRank`: `colexEqRank α < colexEqRank β` if and
only if `toColex α.1 < toColex β.1`. -/
@[simp, grind =]
theorem colexEqRank_lt_iff {d k : ℕ} {α β : DegreeEqIndex d k} :
    colexEqRank α < colexEqRank β ↔ toColex α.1 < toColex β.1 := by
  rw [colexEqRank_def, colexEqRank_def, colexEqRankEquiv_def]
  exact (colexEqRankOrderIso d k).lt_iff_lt

/-- Weak order-preservation of `MultiIndex.colexEqRank`: `colexEqRank α ≤ colexEqRank β` if and
only if `toColex α.1 ≤ toColex β.1`. -/
@[simp, grind =]
theorem colexEqRank_le_iff {d k : ℕ} {α β : DegreeEqIndex d k} :
    colexEqRank α ≤ colexEqRank β ↔ toColex α.1 ≤ toColex β.1 := by
  rw [colexEqRank_def, colexEqRank_def, colexEqRankEquiv_def]
  exact (colexEqRankOrderIso d k).le_iff_le

end ColexEqRanking

section GradedDecomposition

/-- Canonical equivalence decomposing the bounded-degree simplex `MultiIndex.DegreeLeIndex d l`
into the disjoint union of its exact-degree strata `MultiIndex.DegreeEqIndex d k` for
$k \in \mathrm{Fin}(l + 1)$. -/
def gradedSigmaEquiv (d l : ℕ) :
    (Σ k : Fin (l + 1), DegreeEqIndex d k.1) ≃ DegreeLeIndex d l where
  toFun x :=
    ⟨x.2.1, mem_degreeLeFinset_iff.mpr ((mem_degreeEqFinset_iff.mp x.2.2).trans_le
      (Nat.lt_succ_iff.mp x.1.isLt))⟩
  invFun α :=
    ⟨⟨α.1.degree, Nat.lt_succ_of_le (mem_degreeLeFinset_iff.mp α.2)⟩,
      ⟨α.1, mem_degreeEqFinset_iff.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨α, hα⟩⟩
    have hdeg : α.degree = k := mem_degreeEqFinset_iff.mp hα
    subst hdeg
    rfl
  right_inv α := Subtype.ext rfl

/-- Forward evaluation of `MultiIndex.gradedSigmaEquiv`: the underlying multi-index of
`gradedSigmaEquiv d l x` is `x.2.1`. -/
@[simp, grind =]
theorem gradedSigmaEquiv_apply (d l : ℕ) (x : Σ k : Fin (l + 1), DegreeEqIndex d k.1) :
    (gradedSigmaEquiv d l x).1 = x.2.1 := rfl

/-- Inverse evaluation of `MultiIndex.gradedSigmaEquiv`: `(gradedSigmaEquiv d l).symm α` packages
the total degree `α.1.degree` together with `α.1` in that exact-degree stratum. -/
@[simp, grind =]
theorem gradedSigmaEquiv_symm_apply (d l : ℕ) (α : DegreeLeIndex d l) :
    (gradedSigmaEquiv d l).symm α =
      ⟨⟨α.1.degree, Nat.lt_succ_of_le (mem_degreeLeFinset_iff.mp α.2)⟩,
        ⟨α.1, mem_degreeEqFinset_iff.mpr rfl⟩⟩ := rfl

/-- Initial-segment embedding `MultiIndex.DegreeLeIndex d l ↪ MultiIndex.DegreeLeIndex d (l + 1)`
relaxing the total degree bound from $l$ to $l + 1$. -/
def degreeLeCastLe (d l : ℕ) : DegreeLeIndex d l ↪ DegreeLeIndex d (l + 1) where
  toFun α :=
    ⟨α.1, mem_degreeLeFinset_iff.mpr ((mem_degreeLeFinset_iff.mp α.2).trans (Nat.le_succ l))⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

/-- Defining formula for `MultiIndex.degreeLeCastLe`. -/
theorem degreeLeCastLe_def (d l : ℕ) (α : DegreeLeIndex d l) :
    degreeLeCastLe d l α =
      ⟨α.1, mem_degreeLeFinset_iff.mpr ((mem_degreeLeFinset_iff.mp α.2).trans (Nat.le_succ l))⟩ :=
  rfl

/-- Underlying multi-index of `MultiIndex.degreeLeCastLe`. -/
@[simp, grind =]
theorem coe_degreeLeCastLe {d l : ℕ} (α : DegreeLeIndex d l) :
    (degreeLeCastLe d l α : MultiIndex d) = α.1 := rfl

/-- Block-sum equivalence flattening `(Σ k : Fin (l + 1), Fin (Nat.choose (d + k.1 - 1) k.1))`
onto `Fin (Nat.choose (l + d) d)` via `finSigmaFinEquiv` and `finCongr`. -/
def gradedRankEquiv (d l : ℕ) :
    (Σ k : Fin (l + 1), Fin (Nat.choose (d + k.1 - 1) k.1)) ≃ Fin (Nat.choose (l + d) d) :=
  finSigmaFinEquiv.trans (finCongr (sum_fin_choose_degreeEq d l))

/-- Defining formula for `MultiIndex.gradedRankEquiv`. -/
theorem gradedRankEquiv_def (d l : ℕ) :
    gradedRankEquiv d l = finSigmaFinEquiv.trans (finCongr (sum_fin_choose_degreeEq d l)) := rfl

/-- Explicit numerical value of `MultiIndex.gradedRankEquiv`: the sum of lower-degree stratum
cardinalities plus the within-stratum index. -/
theorem val_gradedRankEquiv_apply (d l : ℕ)
    (x : Σ k : Fin (l + 1), Fin (Nat.choose (d + k.1 - 1) k.1)) :
    (gradedRankEquiv d l x).val =
      (∑ i ∈ range x.1.1, Nat.choose (d + i - 1) i) + x.2.val := by
  rw [gradedRankEquiv_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ Nat.choose (d + i - 1) i) x.1.1

end GradedDecomposition

noncomputable section GradedRanking

/-- Graded colexicographical ranking bijection between `MultiIndex.DegreeLeIndex d l` and
`Fin (Nat.choose (l + d) d)`, ordering multi-indices first by total degree and then
colexicographically within each degree stratum. -/
def gradedDegreeLeRankEquiv (d l : ℕ) : DegreeLeIndex d l ≃ Fin (Nat.choose (l + d) d) :=
  ((gradedSigmaEquiv d l).symm.trans
    (Equiv.sigmaCongrRight (β₁ := fun k : Fin (l + 1) ↦ DegreeEqIndex d k.1)
      (β₂ := fun k : Fin (l + 1) ↦ Fin (Nat.choose (d + k.1 - 1) k.1))
      (fun k ↦ colexEqRankEquiv d k.1))).trans
    (gradedRankEquiv d l)

/-- Defining formula for `MultiIndex.gradedDegreeLeRankEquiv`. -/
theorem gradedDegreeLeRankEquiv_def (d l : ℕ) :
    gradedDegreeLeRankEquiv d l =
      ((gradedSigmaEquiv d l).symm.trans
        (Equiv.sigmaCongrRight (β₁ := fun k : Fin (l + 1) ↦ DegreeEqIndex d k.1)
          (β₂ := fun k : Fin (l + 1) ↦ Fin (Nat.choose (d + k.1 - 1) k.1))
          (fun k ↦ colexEqRankEquiv d k.1))).trans
        (gradedRankEquiv d l) :=
  rfl

/-- The graded colexicographical linear index of $\alpha \in I_l^d$ in
`Fin (Nat.choose (l + d) d)`. -/
def gradedDegreeLeRank {d l : ℕ} (α : DegreeLeIndex d l) : Fin (Nat.choose (l + d) d) :=
  gradedDegreeLeRankEquiv d l α

/-- Defining formula for `MultiIndex.gradedDegreeLeRank`. -/
theorem gradedDegreeLeRank_def {d l : ℕ} (α : DegreeLeIndex d l) :
    gradedDegreeLeRank α = gradedDegreeLeRankEquiv d l α := rfl

/-- The inverse graded colexicographical unranking map sending $i \in \mathrm{Fin}\binom{l + d}{d}$
to its unique multi-index in `MultiIndex.DegreeLeIndex d l`. -/
def gradedDegreeLeUnrank (d l : ℕ) (i : Fin (Nat.choose (l + d) d)) : DegreeLeIndex d l :=
  (gradedDegreeLeRankEquiv d l).symm i

/-- Defining formula for `MultiIndex.gradedDegreeLeUnrank`. -/
theorem gradedDegreeLeUnrank_def (d l : ℕ) (i : Fin (Nat.choose (l + d) d)) :
    gradedDegreeLeUnrank d l i = (gradedDegreeLeRankEquiv d l).symm i := rfl

/-- Forward evaluation of `MultiIndex.gradedDegreeLeRankEquiv` equals
`MultiIndex.gradedDegreeLeRank`. -/
@[simp, grind =]
theorem gradedDegreeLeRankEquiv_apply {d l : ℕ} (α : DegreeLeIndex d l) :
    gradedDegreeLeRankEquiv d l α = gradedDegreeLeRank α := rfl

/-- Inverse evaluation of `MultiIndex.gradedDegreeLeRankEquiv` equals
`MultiIndex.gradedDegreeLeUnrank`. -/
@[simp, grind =]
theorem gradedDegreeLeRankEquiv_symm_apply (d l : ℕ) (i : Fin (Nat.choose (l + d) d)) :
    (gradedDegreeLeRankEquiv d l).symm i = gradedDegreeLeUnrank d l i := rfl

/-- Left-inverse identity `gradedDegreeLeUnrank d l (gradedDegreeLeRank α) = α`. -/
@[simp, grind =]
theorem gradedDegreeLeUnrank_gradedDegreeLeRank {d l : ℕ} (α : DegreeLeIndex d l) :
    gradedDegreeLeUnrank d l (gradedDegreeLeRank α) = α :=
  (gradedDegreeLeRankEquiv d l).symm_apply_apply α

/-- Right-inverse identity `gradedDegreeLeRank (gradedDegreeLeUnrank d l i) = i`. -/
@[simp, grind =]
theorem gradedDegreeLeRank_gradedDegreeLeUnrank (d l : ℕ) (i : Fin (Nat.choose (l + d) d)) :
    gradedDegreeLeRank (gradedDegreeLeUnrank d l i) = i :=
  (gradedDegreeLeRankEquiv d l).apply_symm_apply i

/-- Explicit numerical formula for `MultiIndex.gradedDegreeLeRank`: the sum of cardinalities of
strictly lower degree strata plus the within-stratum colexicographical rank. -/
theorem val_gradedDegreeLeRank {d l : ℕ} (α : DegreeLeIndex d l) :
    (gradedDegreeLeRank α).val =
      (∑ i ∈ range α.1.degree, Nat.choose (d + i - 1) i) +
        (colexEqRank (⟨α.1, mem_degreeEqFinset_iff.mpr rfl⟩ : DegreeEqIndex d α.1.degree)).val := by
  rw [gradedDegreeLeRank_def, gradedDegreeLeRankEquiv_def, Equiv.trans_apply, Equiv.trans_apply,
    gradedSigmaEquiv_symm_apply, Equiv.sigmaCongrRight_apply, val_gradedRankEquiv_apply]
  rfl

private lemma sum_range_add_lt_sum_range_of_lt {f : ℕ → ℕ} {a b r : ℕ} (hab : a < b)
    (hr : r < f a) :
    (∑ i ∈ range a, f i) + r < ∑ i ∈ range b, f i := by
  have hle : a + 1 ≤ b := hab
  have hsub : range (a + 1) ⊆ range b := range_mono hle
  calc
    (∑ i ∈ range a, f i) + r < (∑ i ∈ range a, f i) + f a := Nat.add_lt_add_left hr _
    _ = ∑ i ∈ range (a + 1), f i := (sum_range_succ f a).symm
    _ ≤ ∑ i ∈ range b, f i := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

private lemma val_colexEqRank_congr {d k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : MultiIndex d)
    (h₁ : α ∈ degreeEqFinset d k₁) (h₂ : α ∈ degreeEqFinset d k₂) :
    (colexEqRank (⟨α, h₁⟩ : DegreeEqIndex d k₁)).val =
      (colexEqRank (⟨α, h₂⟩ : DegreeEqIndex d k₂)).val := by
  subst hk
  rfl

/-- Graded colexicographical strict order characterization: `gradedDegreeLeRank α <
gradedDegreeLeRank β` if and only if either `α.1.degree < β.1.degree` or `α.1.degree = β.1.degree`
and `toColex α.1 < toColex β.1`. -/
theorem gradedDegreeLeRank_lt_iff {d l : ℕ} {α β : DegreeLeIndex d l} :
    gradedDegreeLeRank α < gradedDegreeLeRank β ↔
      α.1.degree < β.1.degree ∨ (α.1.degree = β.1.degree ∧ toColex α.1 < toColex β.1) := by
  rw [Fin.lt_def, val_gradedDegreeLeRank, val_gradedDegreeLeRank]
  set rα := colexEqRank (⟨α.1, mem_degreeEqFinset_iff.mpr rfl⟩ : DegreeEqIndex d α.1.degree)
  set rβ := colexEqRank (⟨β.1, mem_degreeEqFinset_iff.mpr rfl⟩ : DegreeEqIndex d β.1.degree)
  constructor
  · intro hlt
    rcases lt_trichotomy α.1.degree β.1.degree with hdeg | hdeg | hdeg
    · exact Or.inl hdeg
    · right
      refine ⟨hdeg, ?_⟩
      have hsum : ∑ i ∈ range α.1.degree, Nat.choose (d + i - 1) i =
          ∑ i ∈ range β.1.degree, Nat.choose (d + i - 1) i := by
        rw [hdeg]
      have hr : rα.val < rβ.val := by omega
      let α' : DegreeEqIndex d β.1.degree := ⟨α.1, mem_degreeEqFinset_iff.mpr hdeg⟩
      let β' : DegreeEqIndex d β.1.degree := ⟨β.1, mem_degreeEqFinset_iff.mpr rfl⟩
      have hcast : (colexEqRank α').val = rα.val :=
        val_colexEqRank_congr hdeg.symm α.1 α'.2 (mem_degreeEqFinset_iff.mpr rfl)
      have hlt' : colexEqRank α' < colexEqRank β' := by
        rw [Fin.lt_def, hcast]
        exact hr
      exact colexEqRank_lt_iff.mp hlt'
    · exfalso
      have hgt : (∑ i ∈ range β.1.degree, Nat.choose (d + i - 1) i) + rβ.val <
          ∑ i ∈ range α.1.degree, Nat.choose (d + i - 1) i :=
        sum_range_add_lt_sum_range_of_lt hdeg rβ.isLt
      omega
  · rintro (hdeg | ⟨hdeg, hcolex⟩)
    · have h1 := sum_range_add_lt_sum_range_of_lt
        (f := fun i ↦ Nat.choose (d + i - 1) i) hdeg rα.isLt
      omega
    · let α' : DegreeEqIndex d β.1.degree := ⟨α.1, mem_degreeEqFinset_iff.mpr hdeg⟩
      let β' : DegreeEqIndex d β.1.degree := ⟨β.1, mem_degreeEqFinset_iff.mpr rfl⟩
      have hcast : (colexEqRank α').val = rα.val :=
        val_colexEqRank_congr hdeg.symm α.1 α'.2 (mem_degreeEqFinset_iff.mpr rfl)
      have hlt' : colexEqRank α' < colexEqRank β' := colexEqRank_lt_iff.mpr hcolex
      have hr : rα.val < rβ.val := by
        rw [← hcast]
        exact Fin.lt_def.mp hlt'
      have hsum : ∑ i ∈ range α.1.degree, Nat.choose (d + i - 1) i =
          ∑ i ∈ range β.1.degree, Nat.choose (d + i - 1) i := by
        rw [hdeg]
      omega

/-- Graded colexicographical weak order characterization: `gradedDegreeLeRank α ≤
gradedDegreeLeRank β` if and only if either `α.1.degree < β.1.degree` or `α.1.degree = β.1.degree`
and `toColex α.1 ≤ toColex β.1`. -/
theorem gradedDegreeLeRank_le_iff {d l : ℕ} {α β : DegreeLeIndex d l} :
    gradedDegreeLeRank α ≤ gradedDegreeLeRank β ↔
      α.1.degree < β.1.degree ∨ (α.1.degree = β.1.degree ∧ toColex α.1 ≤ toColex β.1) := by
  rw [le_iff_lt_or_eq, gradedDegreeLeRank_lt_iff]
  constructor
  · rintro ((hdeg | ⟨hdeg, hlt⟩) | heq)
    · exact Or.inl hdeg
    · exact Or.inr ⟨hdeg, hlt.le⟩
    · have hαβ : α = β := (gradedDegreeLeRankEquiv d l).injective heq
      subst hαβ
      exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (hdeg | ⟨hdeg, hle⟩)
    · exact Or.inl (Or.inl hdeg)
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (Or.inr ⟨hdeg, hlt⟩)
      · right
        have hαβ : α = β := Subtype.ext (toColex.injective heq)
        subst hαβ
        rfl

/-- Initial-segment compatibility of `MultiIndex.gradedDegreeLeRank` under the degree-stepping
embedding `MultiIndex.degreeLeCastLe`: increasing the total degree bound from $l$ to $l + 1$
preserves the graded colexicographical rank via `Fin.castLE`. -/
@[simp, grind =]
theorem gradedDegreeLeRank_degreeLeCastLe {d l : ℕ} (α : DegreeLeIndex d l) :
    gradedDegreeLeRank (degreeLeCastLe d l α) =
      Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right (Nat.le_succ l) d))
        (gradedDegreeLeRank α) := by
  apply Fin.ext
  rw [Fin.val_castLE, val_gradedDegreeLeRank, val_gradedDegreeLeRank]
  rfl

/-- Threshold characterization of the degree-$\le l$ initial segment inside $I_{l+1}^d$: an element
$\alpha \in I_{l+1}^d$ has graded colexicographical rank strictly below $\binom{l + d}{d}$ if and
only if its total degree satisfies $|\alpha| \le l$. -/
theorem val_gradedDegreeLeRank_lt_choose_iff_degree_le {d l : ℕ}
    (α : DegreeLeIndex d (l + 1)) :
    (gradedDegreeLeRank α).val < Nat.choose (l + d) d ↔ α.1.degree ≤ l := by
  rw [val_gradedDegreeLeRank, ← sum_choose_degreeEq d l]
  set rα := colexEqRank (⟨α.1, mem_degreeEqFinset_iff.mpr rfl⟩ : DegreeEqIndex d α.1.degree)
  constructor
  · intro hlt
    by_contra hnotle
    have hge : l + 1 ≤ α.1.degree := Nat.lt_of_not_ge hnotle
    have hsub : range (l + 1) ⊆ range α.1.degree := range_mono hge
    have hle : ∑ i ∈ range (l + 1), Nat.choose (d + i - 1) i ≤
        ∑ i ∈ range α.1.degree, Nat.choose (d + i - 1) i :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    omega
  · intro hle
    exact sum_range_add_lt_sum_range_of_lt (Nat.lt_succ_of_le hle) rα.isLt

end GradedRanking

section CoordinatewiseDifference

/-- Coordinatewise integer difference `intDiff α β i = (α i : ℤ) - (β i : ℤ)` between two
$d$-dimensional multi-indices $\alpha, \beta \in \mathbb{N}_0^d$. -/
def intDiff {d : ℕ} (α β : MultiIndex d) (i : Fin d) : ℤ :=
  (α i : ℤ) - (β i : ℤ)

/-- Defining coordinate formula for `MultiIndex.intDiff`. -/
theorem intDiff_def {d : ℕ} (α β : MultiIndex d) (i : Fin d) :
    intDiff α β i = (α i : ℤ) - (β i : ℤ) := rfl

/-- Strict colexicographical order reversal under subtraction from a fixed multi-index $\alpha$:
if `toColex β₁ < toColex β₂`, then `intDiff α β₂` strictly precedes `intDiff α β₁` in the
colexicographical order on $\mathbb{Z}^d$, i.e. there exists $i \in \mathrm{Fin}\, d$ such that
`intDiff α β₂ j = intDiff α β₁ j` for all $j > i$ and `intDiff α β₂ i < intDiff α β₁ i`. -/
theorem colex_intDiff_lt_of_toColex_lt {d : ℕ} (α : MultiIndex d) {β₁ β₂ : MultiIndex d}
    (h : toColex β₁ < toColex β₂) :
    ∃ i : Fin d,
      (∀ j : Fin d, i < j → intDiff α β₂ j = intDiff α β₁ j) ∧
        intDiff α β₂ i < intDiff α β₁ i := by
  rcases toColex_lt_toColex_iff.mp h with ⟨i, hgt, hlt⟩
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    rw [intDiff_def, intDiff_def, hgt j hj]
  · rw [intDiff_def, intDiff_def]
    omega

end CoordinatewiseDifference

section ConcreteWitnesses

private lemma colexEqRank_eq_of_strictChain_two {d k : ℕ} (a₀ a₁ : DegreeEqIndex d k)
    (hcard : Nat.choose (d + k - 1) k = 2)
    (h01 : toColex a₀.1 < toColex a₁.1) :
    (colexEqRank a₀).val = 0 ∧ (colexEqRank a₁).val = 1 := by
  have hr01 : (colexEqRank a₀).val < (colexEqRank a₁).val := colexEqRank_lt_iff.mpr h01
  have hlt2 : (colexEqRank a₁).val < 2 := (colexEqRank a₁).isLt.trans_eq hcard
  exact ⟨by omega, by omega⟩

private lemma colexEqRank_eq_of_strictChain_four {d k : ℕ}
    (a₀ a₁ a₂ a₃ : DegreeEqIndex d k) (hcard : Nat.choose (d + k - 1) k = 4)
    (h01 : toColex a₀.1 < toColex a₁.1) (h12 : toColex a₁.1 < toColex a₂.1)
    (h23 : toColex a₂.1 < toColex a₃.1) :
    (colexEqRank a₀).val = 0 ∧ (colexEqRank a₁).val = 1 ∧
      (colexEqRank a₂).val = 2 ∧ (colexEqRank a₃).val = 3 := by
  have hr01 : (colexEqRank a₀).val < (colexEqRank a₁).val := colexEqRank_lt_iff.mpr h01
  have hr12 : (colexEqRank a₁).val < (colexEqRank a₂).val := colexEqRank_lt_iff.mpr h12
  have hr23 : (colexEqRank a₂).val < (colexEqRank a₃).val := colexEqRank_lt_iff.mpr h23
  have hlt4 : (colexEqRank a₃).val < 4 := (colexEqRank a₃).isLt.trans_eq hcard
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mem_degreeEq_two_one_10 : (![1, 0] : MultiIndex 2) ∈ degreeEqFinset 2 1 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_two]
  rfl

private lemma mem_degreeEq_two_one_01 : (![0, 1] : MultiIndex 2) ∈ degreeEqFinset 2 1 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_two]
  rfl

/-- Concrete witness in $d = 2, k = 1$: unranking $0$ yields $(1, 0)$. -/
theorem coe_colexEqUnrank_two_one_zero :
    (colexEqUnrank 2 1 ⟨0, by decide⟩).1 = (![1, 0] : MultiIndex 2) := by
  let a₀ : DegreeEqIndex 2 1 := ⟨![1, 0], mem_degreeEq_two_one_10⟩
  let a₁ : DegreeEqIndex 2 1 := ⟨![0, 1], mem_degreeEq_two_one_01⟩
  have hchain := colexEqRank_eq_of_strictChain_two a₀ a₁ (by decide)
    (colexLtBool_eq_true_iff.mp rfl)
  have hrank : colexEqRank a₀ = ⟨0, by decide⟩ := Fin.ext hchain.1
  have hunr : colexEqUnrank 2 1 ⟨0, by decide⟩ = a₀ := by
    rw [← hrank, colexEqUnrank_colexEqRank]
  exact congrArg Subtype.val hunr

/-- Concrete witness in $d = 2, k = 1$: unranking $1$ yields $(0, 1)$. -/
theorem coe_colexEqUnrank_two_one_one :
    (colexEqUnrank 2 1 ⟨1, by decide⟩).1 = (![0, 1] : MultiIndex 2) := by
  let a₀ : DegreeEqIndex 2 1 := ⟨![1, 0], mem_degreeEq_two_one_10⟩
  let a₁ : DegreeEqIndex 2 1 := ⟨![0, 1], mem_degreeEq_two_one_01⟩
  have hchain := colexEqRank_eq_of_strictChain_two a₀ a₁ (by decide)
    (colexLtBool_eq_true_iff.mp rfl)
  have hrank : colexEqRank a₁ = ⟨1, by decide⟩ := Fin.ext hchain.2
  have hunr : colexEqUnrank 2 1 ⟨1, by decide⟩ = a₁ := by
    rw [← hrank, colexEqUnrank_colexEqRank]
  exact congrArg Subtype.val hunr

private lemma mem_degreeEq_two_three_30 : (![3, 0] : MultiIndex 2) ∈ degreeEqFinset 2 3 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_two]
  rfl

private lemma mem_degreeEq_two_three_21 : (![2, 1] : MultiIndex 2) ∈ degreeEqFinset 2 3 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_two]
  rfl

private lemma mem_degreeEq_two_three_12 : (![1, 2] : MultiIndex 2) ∈ degreeEqFinset 2 3 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_two]
  rfl

private lemma mem_degreeEq_two_three_03 : (![0, 3] : MultiIndex 2) ∈ degreeEqFinset 2 3 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_two]
  rfl

/-- Concrete witness in $d = 2, k = 3$: `colexEqUnrank 2 3` enumerates the degree-$3$ stratum in
exact colexicographical order $(3, 0), (2, 1), (1, 2), (0, 3)$. -/
theorem coe_colexEqUnrank_two_three :
    (colexEqUnrank 2 3 ⟨0, by decide⟩).1 = (![3, 0] : MultiIndex 2) ∧
    (colexEqUnrank 2 3 ⟨1, by decide⟩).1 = (![2, 1] : MultiIndex 2) ∧
    (colexEqUnrank 2 3 ⟨2, by decide⟩).1 = (![1, 2] : MultiIndex 2) ∧
    (colexEqUnrank 2 3 ⟨3, by decide⟩).1 = (![0, 3] : MultiIndex 2) := by
  let a₀ : DegreeEqIndex 2 3 := ⟨![3, 0], mem_degreeEq_two_three_30⟩
  let a₁ : DegreeEqIndex 2 3 := ⟨![2, 1], mem_degreeEq_two_three_21⟩
  let a₂ : DegreeEqIndex 2 3 := ⟨![1, 2], mem_degreeEq_two_three_12⟩
  let a₃ : DegreeEqIndex 2 3 := ⟨![0, 3], mem_degreeEq_two_three_03⟩
  have hchain := colexEqRank_eq_of_strictChain_four a₀ a₁ a₂ a₃ (by decide)
    (colexLtBool_eq_true_iff.mp rfl)
    (colexLtBool_eq_true_iff.mp rfl)
    (colexLtBool_eq_true_iff.mp rfl)
  have hr0 : colexEqRank a₀ = ⟨0, by decide⟩ := Fin.ext hchain.1
  have hr1 : colexEqRank a₁ = ⟨1, by decide⟩ := Fin.ext hchain.2.1
  have hr2 : colexEqRank a₂ = ⟨2, by decide⟩ := Fin.ext hchain.2.2.1
  have hr3 : colexEqRank a₃ = ⟨3, by decide⟩ := Fin.ext hchain.2.2.2
  have h0 : colexEqUnrank 2 3 ⟨0, by decide⟩ = a₀ := by
    rw [← hr0, colexEqUnrank_colexEqRank]
  have h1 : colexEqUnrank 2 3 ⟨1, by decide⟩ = a₁ := by
    rw [← hr1, colexEqUnrank_colexEqRank]
  have h2 : colexEqUnrank 2 3 ⟨2, by decide⟩ = a₂ := by
    rw [← hr2, colexEqUnrank_colexEqRank]
  have h3 : colexEqUnrank 2 3 ⟨3, by decide⟩ = a₃ := by
    rw [← hr3, colexEqUnrank_colexEqRank]
  exact ⟨congrArg Subtype.val h0, congrArg Subtype.val h1,
    congrArg Subtype.val h2, congrArg Subtype.val h3⟩

private lemma mem_degreeEq_three_three_300 : (![3, 0, 0] : MultiIndex 3) ∈ degreeEqFinset 3 3 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_three]
  rfl

private lemma mem_degreeEq_three_three_003 : (![0, 0, 3] : MultiIndex 3) ∈ degreeEqFinset 3 3 := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_three]
  rfl

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> decide

private lemma toColex_three_zero_zero_le {α : MultiIndex 3} (hα : α ∈ degreeEqFinset 3 3) :
    toColex (![3, 0, 0] : MultiIndex 3) ≤ toColex α := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_three] at hα
  by_contra hnotle
  have hlt : toColex α < toColex (![3, 0, 0] : MultiIndex 3) := lt_of_not_ge hnotle
  rcases toColex_lt_toColex_iff.mp hlt with ⟨k, hgt, hlt_k⟩
  rcases fin3_cases k with rfl | rfl | rfl
  · have h1 : α 1 = 0 := hgt 1 (by decide)
    have h2 : α 2 = 0 := hgt 2 (by decide)
    have h0 : α 0 < 3 := hlt_k
    omega
  · exact Nat.not_lt_zero (α 1) hlt_k
  · exact Nat.not_lt_zero (α 2) hlt_k

private lemma le_toColex_zero_zero_three {α : MultiIndex 3} (hα : α ∈ degreeEqFinset 3 3) :
    toColex α ≤ toColex (![0, 0, 3] : MultiIndex 3) := by
  rw [mem_degreeEqFinset_iff, degree_def, Fin.sum_univ_three] at hα
  by_contra hnotle
  have hlt : toColex (![0, 0, 3] : MultiIndex 3) < toColex α := lt_of_not_ge hnotle
  rcases toColex_lt_toColex_iff.mp hlt with ⟨k, hgt, hlt_k⟩
  rcases fin3_cases k with rfl | rfl | rfl
  · have h2 : 3 = α 2 := hgt 2 (by decide)
    have h0 : 0 < α 0 := hlt_k
    omega
  · have h2 : 3 = α 2 := hgt 2 (by decide)
    have h1 : 0 < α 1 := hlt_k
    omega
  · have h2 : 3 < α 2 := hlt_k
    omega

/-- Concrete witness in $d = 3, k = 3$: unranking $0$ yields the colexicographical minimum
$(3, 0, 0)$. -/
theorem coe_colexEqUnrank_three_three_zero :
    (colexEqUnrank 3 3 ⟨0, by decide⟩).1 = (![3, 0, 0] : MultiIndex 3) := by
  let a₀ : DegreeEqIndex 3 3 := ⟨![3, 0, 0], mem_degreeEq_three_three_300⟩
  have hmin : ∀ β : DegreeEqIndex 3 3, colexEqRank a₀ ≤ colexEqRank β := fun β ↦
    colexEqRank_le_iff.mpr (toColex_three_zero_zero_le β.2)
  have hle0 : (colexEqRank a₀).val ≤ 0 := by
    have h := hmin (colexEqUnrank 3 3 ⟨0, by decide⟩)
    rw [colexEqRank_colexEqUnrank] at h
    exact Fin.le_def.mp h
  have hr0 : colexEqRank a₀ = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle0)
  have hunr : colexEqUnrank 3 3 ⟨0, by decide⟩ = a₀ := by
    rw [← hr0, colexEqUnrank_colexEqRank]
  exact congrArg Subtype.val hunr

/-- Concrete witness in $d = 3, k = 3$: unranking $9$ yields the colexicographical maximum
$(0, 0, 3)$. -/
theorem coe_colexEqUnrank_three_three_nine :
    (colexEqUnrank 3 3 ⟨9, by decide⟩).1 = (![0, 0, 3] : MultiIndex 3) := by
  let a₉ : DegreeEqIndex 3 3 := ⟨![0, 0, 3], mem_degreeEq_three_three_003⟩
  have hmax : ∀ β : DegreeEqIndex 3 3, colexEqRank β ≤ colexEqRank a₉ := fun β ↦
    colexEqRank_le_iff.mpr (le_toColex_zero_zero_three β.2)
  have hge9 : 9 ≤ (colexEqRank a₉).val := by
    have h := hmax (colexEqUnrank 3 3 ⟨9, by decide⟩)
    rw [colexEqRank_colexEqUnrank] at h
    exact Fin.le_def.mp h
  have hlt10 : (colexEqRank a₉).val < 10 := (colexEqRank a₉).isLt.trans_eq (by decide)
  have hval9 : (colexEqRank a₉).val = 9 := by omega
  have hr9 : colexEqRank a₉ = ⟨9, by decide⟩ := Fin.ext hval9
  have hunr : colexEqUnrank 3 3 ⟨9, by decide⟩ = a₉ := by
    rw [← hr9, colexEqUnrank_colexEqRank]
  exact congrArg Subtype.val hunr

/-- Positive concrete witness for `MultiIndex.colex_intDiff_lt_of_toColex_lt` on $\mathbb{N}_0^2$:
with $\alpha = (3, 2)$, $\beta_1 = (2, 1) <_{\mathrm{colex}} \beta_2 = (1, 2)$, the integer
differences satisfy $\alpha - \beta_2 = (2, 0) <_{\mathrm{colex}} (1, 1) = \alpha - \beta_1$. -/
theorem exists_colex_intDiff_lt_witness :
    ∃ α β₁ β₂ : MultiIndex 2,
      toColex β₁ < toColex β₂ ∧
      ∃ i : Fin 2,
        (∀ j : Fin 2, i < j → intDiff α β₂ j = intDiff α β₁ j) ∧
          intDiff α β₂ i < intDiff α β₁ i := by
  refine ⟨![3, 2], ![2, 1], ![1, 2], colexLtBool_eq_true_iff.mp rfl, ?_⟩
  exact colex_intDiff_lt_of_toColex_lt ![3, 2] (colexLtBool_eq_true_iff.mp rfl)

/-- Negative concrete witness for `MultiIndex.colex_intDiff_lt_of_toColex_lt` on $\mathbb{N}_0^2$:
when $\beta_1 = (1, 2)$ and $\beta_2 = (2, 1)$ violate `toColex β₁ < toColex β₂`, the reversed
colexicographical inequality on `MultiIndex.intDiff` fails at $\alpha = (3, 2)$. -/
theorem exists_not_colex_intDiff_lt_witness :
    ∃ α β₁ β₂ : MultiIndex 2,
      ¬ toColex β₁ < toColex β₂ ∧
      ¬ ∃ i : Fin 2,
        (∀ j : Fin 2, i < j → intDiff α β₂ j = intDiff α β₁ j) ∧
          intDiff α β₂ i < intDiff α β₁ i := by
  refine ⟨![3, 2], ![1, 2], ![2, 1], ?_, ?_⟩
  · intro h
    have hb := colexLtBool_eq_true_iff.mpr h
    cases hb
  · rintro ⟨i, hgt, hlt⟩
    fin_cases i
    · have h1 := hgt 1 (by decide)
      have heq1 : intDiff (![3, 2] : MultiIndex 2) ![2, 1] 1 = 1 := by decide
      have heq2 : intDiff (![3, 2] : MultiIndex 2) ![1, 2] 1 = 0 := by decide
      rw [heq1, heq2] at h1
      omega
    · have heq1 : intDiff (![3, 2] : MultiIndex 2) ![2, 1] ⟨1, by decide⟩ = 1 := by decide
      have heq2 : intDiff (![3, 2] : MultiIndex 2) ![1, 2] ⟨1, by decide⟩ = 0 := by decide
      rw [heq1, heq2] at hlt
      omega

end ConcreteWitnesses

end MultiIndex
