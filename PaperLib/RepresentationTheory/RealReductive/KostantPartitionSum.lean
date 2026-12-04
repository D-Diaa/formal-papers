module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noncompact Kostant Partition Sums for Unitary Groups of Signature `(p, q)`

Combinatorics, pointed-cone geometry, single-root step recursion, finite inclusion-exclusion
inversion, analytic generating series on contracting torus and open polydisk domains, and closed
low-rank formulas for the noncompact Kostant partition function `Q_{p, q}(ν)` of `G = U(p, q)`
(`p + q ≥ 2`), following H. Hecht and W. Schmid (1975, *Invent. Math.* 31, 129-154) and
A. W. Knapp (1986, *Representation Theory of Semisimple Groups*, Ch. XII).
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.KostantPartitionSum

open Finset

/-! ### 1. Signature `(p, q)` Root Geometry and Real Split Rank -/

/-- Type-`A` root vector `e_i - e_j` in the Cartan weight lattice `Fin n → ℤ`. -/
def rootVec (n : ℕ) (i j : Fin n) : Fin n → ℤ :=
  Pi.single i 1 - Pi.single j 1

/-- Every diagonal root difference `e_i - e_i` vanishes. -/
@[scoped simp]
theorem rootVec_self (n : ℕ) (i : Fin n) : rootVec n i i = 0 :=
  sub_self (Pi.single i 1)

/-- Reversing the root indices negates `e_i - e_j`. -/
theorem rootVec_swap (n : ℕ) (i j : Fin n) : rootVec n j i = -rootVec n i j := by
  unfold rootVec
  abel

/-- Every root vector `e_i - e_j` has total coordinate sum zero. -/
theorem sum_rootVec (n : ℕ) (i j : Fin n) : ∑ k : Fin n, rootVec n i j k = 0 := by
  simp [rootVec, Pi.single_apply]

/-- Standard bilinear pairing `∑_i ℓ_i ν_i` on the Cartan weight lattice `Fin n → ℤ`. -/
def dotWeight {n : ℕ} (ℓ ν : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ℓ i * ν i

/-- Pairing with the zero weight vanishes. -/
@[scoped simp]
theorem dotWeight_zero_right {n : ℕ} (ℓ : Fin n → ℤ) : dotWeight ℓ 0 = 0 := by
  simp [dotWeight]

/-- Additivity of `dotWeight` in its second argument. -/
theorem dotWeight_add_right {n : ℕ} (ℓ μ ν : Fin n → ℤ) :
    dotWeight ℓ (μ + ν) = dotWeight ℓ μ + dotWeight ℓ ν := by
  simp only [dotWeight, Pi.add_apply, mul_add, sum_add_distrib]

/-- Negation linearity of `dotWeight` in its second argument. -/
theorem dotWeight_neg_right {n : ℕ} (ℓ ν : Fin n → ℤ) :
    dotWeight ℓ (-ν) = -dotWeight ℓ ν := by
  simp only [dotWeight, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- Subtraction linearity of `dotWeight` in its second argument. -/
theorem dotWeight_sub_right {n : ℕ} (ℓ μ ν : Fin n → ℤ) :
    dotWeight ℓ (μ - ν) = dotWeight ℓ μ - dotWeight ℓ ν := by
  rw [sub_eq_add_neg, dotWeight_add_right, dotWeight_neg_right, sub_eq_add_neg]

/-- Integer scalar linearity of `dotWeight` in its second argument. -/
theorem dotWeight_zsmul_right {n : ℕ} (ℓ : Fin n → ℤ) (c : ℤ) (ν : Fin n → ℤ) :
    dotWeight ℓ (c • ν) = c * dotWeight ℓ ν := by
  rw [dotWeight, dotWeight, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluation of a linear functional `ℓ` on a root `e_i - e_j` equals `ℓ i - ℓ j`. -/
@[scoped simp]
theorem dotWeight_rootVec {n : ℕ} (ℓ : Fin n → ℤ) (i j : Fin n) :
    dotWeight ℓ (rootVec n i j) = ℓ i - ℓ j := by
  rw [rootVec, dotWeight_sub_right, dotWeight, dotWeight]
  simp [Pi.single_apply]

/-- Canonical `(p, q)`-signature predicate identifying index pairs crossing between `U(p)`
(`val < p`) and `U(q)` (`p ≤ val`). -/
def IsNoncompactPair (p q : ℕ) (ij : Fin (p + q) × Fin (p + q)) : Prop :=
  (ij.1.val < p ∧ p ≤ ij.2.val) ∨ (p ≤ ij.1.val ∧ ij.2.val < p)

/-- Decidability of `IsNoncompactPair`. -/
scoped instance instDecNoncompact (p q : ℕ) : DecidablePred (IsNoncompactPair p q) := fun ij => by
  unfold IsNoncompactPair
  infer_instance

/-- Symmetric invariance of `IsNoncompactPair` under coordinate swap. -/
theorem isNoncompactPair_swap (p q : ℕ) (ij : Fin (p + q) × Fin (p + q)) :
    IsNoncompactPair p q ij.swap ↔ IsNoncompactPair p q ij := by
  unfold IsNoncompactPair
  dsimp [Prod.swap]
  tauto

/-- Every noncompact root pair has distinct endpoints `ij.1 ≠ ij.2`. -/
theorem ne_of_isNoncompactPair {p q : ℕ} {ij : Fin (p + q) × Fin (p + q)}
    (h : IsNoncompactPair p q ij) : ij.1 ≠ ij.2 := by
  intro hEq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals rw [hEq] at h1
  all_goals omega

/-- Finite set of all `2 * p * q` noncompact root index pairs for `G = U(p, q)`. -/
def allNoncompactPairs (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  univ.filter (IsNoncompactPair p q)

private def upperBlockFinset (p q : ℕ) : Finset (Fin (p + q)) :=
  univ.filter (fun i : Fin (p + q) => i.val < p)

private def lowerBlockFinset (p q : ℕ) : Finset (Fin (p + q)) :=
  univ.filter (fun i : Fin (p + q) => p ≤ i.val)

private theorem card_upperBlockFinset (p q : ℕ) : (upperBlockFinset p q).card = p := by
  let emb : Fin p ↪ Fin (p + q) :=
    { toFun := fun a => ⟨a.val, by omega⟩
      inj' := fun a₁ a₂ h => Fin.ext (by simpa using congrArg Fin.val h) }
  have hImg : upperBlockFinset p q = univ.map emb := by
    ext i
    simp only [upperBlockFinset, mem_filter, mem_univ, true_and, mem_map]
    refine ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
    rintro ⟨a, rfl⟩
    exact a.isLt
  rw [hImg, card_map, card_univ, Fintype.card_fin]

private theorem card_lowerBlockFinset (p q : ℕ) : (lowerBlockFinset p q).card = q := by
  have hCompl : upperBlockFinset p q ∪ lowerBlockFinset p q = univ := by
    ext i
    simp only [upperBlockFinset, lowerBlockFinset, mem_union, mem_filter, mem_univ, true_and,
      iff_true]
    exact lt_or_ge i.val p
  have hDisj : Disjoint (upperBlockFinset p q) (lowerBlockFinset p q) := by
    rw [disjoint_left]
    intro i hi1 hi2
    simp only [upperBlockFinset, lowerBlockFinset, mem_filter, mem_univ, true_and] at hi1 hi2
    omega
  have hSum : (upperBlockFinset p q).card + (lowerBlockFinset p q).card = p + q := by
    rw [← card_union_of_disjoint hDisj, hCompl, card_univ, Fintype.card_fin]
  have hUp := card_upperBlockFinset p q
  omega

/-- The total number of noncompact roots of `G = U(p, q)` equals `2 * (p * q)`. -/
theorem card_allNoncompactPairs (p q : ℕ) :
    (allNoncompactPairs p q).card = 2 * (p * q) := by
  let s1 := (upperBlockFinset p q) ×ˢ (lowerBlockFinset p q)
  let s2 := (lowerBlockFinset p q) ×ˢ (upperBlockFinset p q)
  have hEq : allNoncompactPairs p q = s1 ∪ s2 := by
    ext ij
    simp [allNoncompactPairs, IsNoncompactPair, s1, s2, upperBlockFinset, lowerBlockFinset]
  have hDisj : Disjoint s1 s2 := by
    rw [disjoint_left]
    intro ij hij1 hij2
    simp only [s1, s2, mem_product, upperBlockFinset, lowerBlockFinset, mem_filter,
      mem_univ, true_and] at hij1 hij2
    omega
  rw [hEq, card_union_of_disjoint hDisj, card_product, card_product,
    card_upperBlockFinset, card_lowerBlockFinset]
  ring

/-- Regularity predicate `∀ i ≠ j, Λ i ≠ Λ j` ensuring nonvanishing on every root of `𝔤_ℂ`. -/
def IsRegularChamber (p q : ℕ) (Λ : Fin (p + q) → ℤ) : Prop :=
  ∀ i j : Fin (p + q), i ≠ j → Λ i ≠ Λ j

/-- Positive noncompact root index pairs `Δ⁺(𝔭_ℂ)` selected by `Λ j < Λ i`. -/
def noncompactPairs (p q : ℕ) (Λ : Fin (p + q) → ℤ) :
    Finset (Fin (p + q) × Fin (p + q)) :=
  (allNoncompactPairs p q).filter (fun ij => Λ ij.2 < Λ ij.1)

/-- Every root in `noncompactPairs p q Λ` pairs strictly positively with `Λ`. -/
theorem dotWeight_pos_of_mem (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    {ij : Fin (p + q) × Fin (p + q)} (hij : ij ∈ noncompactPairs p q Λ) :
    0 < dotWeight Λ (rootVec (p + q) ij.1 ij.2) := by
  simp only [noncompactPairs, mem_filter] at hij
  rw [dotWeight_rootVec]
  linarith [hij.2]

/-- For every regular parameter `Λ`, `Δ⁺(𝔭_ℂ)` contains exactly `p * q` roots. -/
theorem card_noncompactPairs (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hReg : IsRegularChamber p q Λ) :
    (noncompactPairs p q Λ).card = p * q := by
  let negSet := (allNoncompactPairs p q).filter (fun ij => Λ ij.1 < Λ ij.2)
  have hUnion : noncompactPairs p q Λ ∪ negSet = allNoncompactPairs p q := by
    ext ij
    simp only [noncompactPairs, negSet, mem_union, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hMem => ?_⟩
    have hNeVal := hReg ij.1 ij.2 (ne_of_isNoncompactPair (mem_filter.mp hMem).2)
    rcases lt_or_gt_of_ne hNeVal with hLt | hGt
    · exact Or.inr ⟨hMem, hLt⟩
    · exact Or.inl ⟨hMem, hGt⟩
  have hDisj : Disjoint (noncompactPairs p q Λ) negSet := by
    rw [disjoint_left]
    intro ij h1 h2
    simp only [noncompactPairs, negSet, mem_filter] at h1 h2
    omega
  have hBij : negSet.card = (noncompactPairs p q Λ).card := by
    refine Finset.card_bij (fun ij _ => ij.swap) ?_ ?_ ?_
    · intro ij hij
      simp only [negSet, noncompactPairs, mem_filter, allNoncompactPairs, mem_univ,
        true_and] at hij ⊢
      exact ⟨(isNoncompactPair_swap p q ij).mpr hij.1, hij.2⟩
    · intro a _ b _ hEq
      exact Prod.swap_injective hEq
    · intro ij hij
      refine ⟨ij.swap, ?_, Prod.swap_swap ij⟩
      simp only [negSet, noncompactPairs, mem_filter, allNoncompactPairs, mem_univ,
        true_and] at hij ⊢
      exact ⟨(isNoncompactPair_swap p q ij).mpr hij.1, hij.2⟩
  have hTotal := card_allNoncompactPairs p q
  rw [← hUnion, card_union_of_disjoint hDisj, hBij] at hTotal
  omega

/-- Real split rank `min p q` of the indefinite unitary group `G = U(p, q)`. -/
def splitRank (p q : ℕ) : ℕ :=
  min p q

/-- On equal signature `(p, p)`, the split rank of `U(p, p)` equals `p`. -/
@[scoped simp]
theorem splitRank_self (p : ℕ) : splitRank p p = p :=
  min_self p

/-- Symmetry of the split rank under signature reversal `(p, q) ↔ (q, p)`. -/
theorem splitRank_symm (p q : ℕ) : splitRank p q = splitRank q p :=
  min_comm p q

/-- Harish-Chandra strong orthogonality for a family of upper-to-lower noncompact root pairs. -/
def IsStronglyOrthog (p q : ℕ) (S : Finset (Fin (p + q) × Fin (p + q))) : Prop :=
  (∀ ij ∈ S, ij.1.val < p ∧ p ≤ ij.2.val) ∧
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2)

/-- Every strongly orthogonal family of noncompact roots in `U(p, q)` has size at most
`splitRank p q = min p q`. -/
theorem card_le_splitRank (p q : ℕ) (S : Finset (Fin (p + q) × Fin (p + q)))
    (hSO : IsStronglyOrthog p q S) :
    S.card ≤ splitRank p q := by
  have hLeP : S.card ≤ p := by
    calc S.card
      _ ≤ (upperBlockFinset p q).card := by
        refine Finset.card_le_card_of_injOn Prod.fst
          (fun ij hij => by
            simp only [upperBlockFinset, mem_coe, mem_filter, mem_univ, true_and]
            exact (hSO.1 ij hij).1)
          (fun u hu v hv hEq => by
            by_contra hNe
            exact (hSO.2 u hu v hv hNe).1 hEq)
      _ = p := card_upperBlockFinset p q
  have hLeQ : S.card ≤ q := by
    calc S.card
      _ ≤ (lowerBlockFinset p q).card := by
        refine Finset.card_le_card_of_injOn Prod.snd
          (fun ij hij => by
            simp only [lowerBlockFinset, mem_coe, mem_filter, mem_univ, true_and]
            exact (hSO.1 ij hij).2)
          (fun u hu v hv hEq => by
            by_contra hNe
            exact (hSO.2 u hu v hv hNe).2 hEq)
      _ = q := card_lowerBlockFinset p q
  exact le_min hLeP hLeQ

private def cayleyPair (p q : ℕ) (r : Fin (splitRank p q)) : Fin (p + q) × Fin (p + q) :=
  (⟨r.val, lt_of_lt_of_le (lt_of_lt_of_le r.isLt (min_le_left p q)) (Nat.le_add_right p q)⟩,
   ⟨p + r.val, Nat.add_lt_add_left (lt_of_lt_of_le r.isLt (min_le_right p q)) p⟩)

/-- Attainment of the split rank `min p q` by an explicit strongly orthogonal root family. -/
theorem exists_stronglyOrthog_max (p q : ℕ) :
    ∃ S : Finset (Fin (p + q) × Fin (p + q)),
      IsStronglyOrthog p q S ∧ S.card = splitRank p q := by
  let emb : Fin (splitRank p q) ↪ Fin (p + q) × Fin (p + q) :=
    { toFun := cayleyPair p q
      inj' := fun r₁ r₂ hEq =>
        Fin.ext (by simpa [cayleyPair] using congrArg (fun x => x.1.val) hEq) }
  refine ⟨univ.map emb, ⟨?_, ?_⟩, by rw [card_map, card_univ, Fintype.card_fin]⟩
  · intro ij hij
    rcases mem_map.mp hij with ⟨r, _, rfl⟩
    change (cayleyPair p q r).1.val < p ∧ p ≤ (cayleyPair p q r).2.val
    unfold cayleyPair
    exact ⟨lt_of_lt_of_le r.isLt (min_le_left p q), Nat.le_add_right p r.val⟩
  · intro u hu v hv hNe
    rcases mem_map.mp hu with ⟨ru, _, rfl⟩
    rcases mem_map.mp hv with ⟨rv, _, rfl⟩
    have hRne : ru.val ≠ rv.val := fun hVal => hNe (congrArg emb (Fin.ext hVal))
    change (cayleyPair p q ru).1 ≠ (cayleyPair p q rv).1 ∧
      (cayleyPair p q ru).2 ≠ (cayleyPair p q rv).2
    unfold cayleyPair
    refine ⟨fun h1 => hRne (by simpa using congrArg Fin.val h1), fun h2 => ?_⟩
    have hAdd : p + ru.val = p + rv.val := by simpa using congrArg Fin.val h2
    omega

/-! ### 2. Pointed Noncompact Cone and Finite Kostant Decomposition Fiber -/

/-- Root-combination map `∑_{ij ∈ R} c(ij) • (e_{ij.1} - e_{ij.2})` over a finite root set `R`. -/
def subsetRootSum (n : ℕ) (R : Finset (Fin n × Fin n))
    (c : (Fin n × Fin n) → ℕ) : Fin n → ℤ :=
  ∑ ij ∈ R, (c ij : ℤ) • rootVec n ij.1 ij.2

/-- Over the empty root set, `subsetRootSum` vanishes identically. -/
@[scoped simp]
theorem subsetRootSum_empty (n : ℕ) (c : (Fin n × Fin n) → ℕ) : subsetRootSum n ∅ c = 0 := by
  simp [subsetRootSum]

/-- At the zero multiplicity tuple, `subsetRootSum` vanishes. -/
@[scoped simp]
theorem subsetRootSum_zero (n : ℕ) (R : Finset (Fin n × Fin n)) : subsetRootSum n R 0 = 0 := by
  simp [subsetRootSum]

/-- Pointwise evaluation of `subsetRootSum`. -/
theorem subsetRootSum_apply (n : ℕ) (R : Finset (Fin n × Fin n))
    (c : (Fin n × Fin n) → ℕ) (k : Fin n) :
    subsetRootSum n R c k = ∑ ij ∈ R, (c ij : ℤ) * rootVec n ij.1 ij.2 k := by
  unfold subsetRootSum
  rw [Finset.sum_apply]
  refine sum_congr rfl fun ij _ => ?_
  simp [Pi.smul_apply]

/-- Pairing `dotWeight ℓ` with `subsetRootSum` distributes over `R`. -/
theorem dotWeight_subsetRootSum (n : ℕ) (R : Finset (Fin n × Fin n))
    (ℓ : Fin n → ℤ) (c : (Fin n × Fin n) → ℕ) :
    dotWeight ℓ (subsetRootSum n R c) =
      ∑ ij ∈ R, (c ij : ℤ) * dotWeight ℓ (rootVec n ij.1 ij.2) := by
  induction R using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    unfold subsetRootSum at ih ⊢
    rw [sum_cons, dotWeight_add_right, dotWeight_zsmul_right, ih, sum_cons]

/-- Open half-space condition `∀ ij ∈ R, 0 < dotWeight ℓ (e_{ij.1} - e_{ij.2})`. -/
def IsOpenHalfspace (n : ℕ) (R : Finset (Fin n × Fin n)) (ℓ : Fin n → ℤ) : Prop :=
  ∀ ij ∈ R, 0 < dotWeight ℓ (rootVec n ij.1 ij.2)

/-- Every chamber noncompact root set `noncompactPairs p q Λ` lies in the open half-space
defined by `Λ` itself. -/
theorem isOpenHalfSpace_chamber (p q : ℕ) (Λ : Fin (p + q) → ℤ) :
    IsOpenHalfspace (p + q) (noncompactPairs p q Λ) Λ :=
  fun _ hij => dotWeight_pos_of_mem p q Λ hij

/-- Fiber of nonnegative integer decompositions of `ν` supported on `R`. -/
def SubsetDecomp (n : ℕ) (R : Finset (Fin n × Fin n)) (ν : Fin n → ℤ) : Type :=
  {c : (Fin n × Fin n) → ℕ // (∀ ij, ij ∉ R → c ij = 0) ∧ subsetRootSum n R c = ν}

private theorem coeff_le_of_openHalfSpace {n : ℕ} {R : Finset (Fin n × Fin n)}
    {ℓ ν : Fin n → ℤ} (hHalf : IsOpenHalfspace n R ℓ)
    (d : SubsetDecomp n R ν) (ij : Fin n × Fin n) :
    (d.1 ij : ℤ) ≤ max 0 (dotWeight ℓ ν) := by
  rcases d with ⟨c, hcSupp, hcSum⟩
  by_cases hMem : ij ∈ R
  · have hEq : dotWeight ℓ ν = ∑ uv ∈ R, (c uv : ℤ) * dotWeight ℓ (rootVec n uv.1 uv.2) := by
      rw [← hcSum, dotWeight_subsetRootSum]
    have hNonneg : ∀ uv ∈ R.erase ij, 0 ≤ (c uv : ℤ) * dotWeight ℓ (rootVec n uv.1 uv.2) := by
      intro uv huv
      have hPos := hHalf uv (mem_of_mem_erase huv)
      positivity
    have hSplit : (c ij : ℤ) * dotWeight ℓ (rootVec n ij.1 ij.2) ≤ dotWeight ℓ ν := by
      rw [hEq, ← add_sum_erase R _ hMem]
      linarith [sum_nonneg hNonneg]
    have hLeMul : (c ij : ℤ) * 1 ≤ (c ij : ℤ) * dotWeight ℓ (rootVec n ij.1 ij.2) :=
      mul_le_mul_of_nonneg_left (hHalf ij hMem) (Nat.cast_nonneg _)
    exact le_trans (by linarith) (le_max_right 0 _)
  · change (c ij : ℤ) ≤ max 0 (dotWeight ℓ ν)
    rw [hcSupp ij hMem]
    simp

/-- Whenever `R` lies in an open half-space, every decomposition fiber `SubsetDecomp n R ν`
is finite. -/
theorem finite_subsetDecomp (n : ℕ) (R : Finset (Fin n × Fin n)) (ℓ ν : Fin n → ℤ)
    (hHalf : IsOpenHalfspace n R ℓ) :
    Finite (SubsetDecomp n R ν) := by
  let B : ℕ := Int.natAbs (max 0 (dotWeight ℓ ν))
  have hB : max 0 (dotWeight ℓ ν) = (B : ℤ) :=
    (Int.natAbs_of_nonneg (le_max_left 0 _)).symm
  let injMap : SubsetDecomp n R ν → ((Fin n × Fin n) → Set.Iic B) :=
    fun d ij => ⟨d.1 ij, by
      have hLe := coeff_le_of_openHalfSpace hHalf d ij
      rw [hB] at hLe
      exact Nat.cast_le.mp hLe⟩
  refine Finite.of_injective injMap fun d₁ d₂ hEq => ?_
  apply Subtype.ext
  funext ij
  exact congrArg Subtype.val (congrFun hEq ij)

/-- Noncompact Kostant decomposition fiber for `G = U(p, q)` at parameter `Λ` and weight `ν`. -/
def KostantDecomp (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) : Type :=
  SubsetDecomp (p + q) (noncompactPairs p q Λ) ν

/-- Unconditional finiteness of the chamber Kostant decomposition fiber `KostantDecomp`. -/
scoped instance instFiniteKostant (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) :
    Finite (KostantDecomp p q Λ ν) :=
  finite_subsetDecomp (p + q) (noncompactPairs p q Λ) Λ ν (isOpenHalfSpace_chamber p q Λ)

/-- Canonical `Fintype` structure on `KostantDecomp` induced by its unconditional finiteness. -/
noncomputable scoped instance instFintypeKostant (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) :
    Fintype (KostantDecomp p q Λ ν) :=
  Fintype.ofFinite (KostantDecomp p q Λ ν)

/-- Noncompact Kostant partition function `Q_{p, q}(ν)` counting nonnegative integer
decompositions of `ν` along `Δ⁺(𝔭_ℂ)`. -/
noncomputable def kostantCount (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) : ℕ :=
  Nat.card (KostantDecomp p q Λ ν)

/-- Nonnegative integer cone `C(Δ⁺(𝔭_ℂ))` spanned by the positive noncompact roots. -/
def noncompactCone (p q : ℕ) (Λ : Fin (p + q) → ℤ) : Set (Fin (p + q) → ℤ) :=
  {ν | Nonempty (KostantDecomp p q Λ ν)}

/-- At the zero weight `ν = 0`, `Q_{p, q}(0) = 1` (uniquely witnessed by the zero tuple). -/
@[scoped simp]
theorem kostantCount_zero (p q : ℕ) (Λ : Fin (p + q) → ℤ) :
    kostantCount p q Λ 0 = 1 := by
  unfold kostantCount
  have hSub : Unique (KostantDecomp p q Λ 0) :=
    { default := ⟨0, ⟨fun _ _ => rfl, subsetRootSum_zero (p + q) (noncompactPairs p q Λ)⟩⟩
      uniq := fun d => by
        apply Subtype.ext
        funext ij
        have hLe := coeff_le_of_openHalfSpace (isOpenHalfSpace_chamber p q Λ) d ij
        rw [dotWeight_zero_right, max_self] at hLe
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hLe) }
  exact Nat.card_unique

/-- Strict positivity of `kostantCount` characterizes membership in `noncompactCone`. -/
theorem kostantCount_pos_iff (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) :
    0 < kostantCount p q Λ ν ↔ ν ∈ noncompactCone p q Λ := by
  unfold kostantCount noncompactCone
  change 0 < Nat.card (KostantDecomp p q Λ ν) ↔ Nonempty (KostantDecomp p q Λ ν)
  exact ⟨fun h => (Nat.card_pos_iff.mp h).1, fun h => Nat.card_pos_iff.mpr ⟨h, inferInstance⟩⟩

/-- Vanishing of `Q_{p, q}(ν) = 0` holds if and only if `ν` lies outside `noncompactCone`. -/
theorem kostantCount_eq_zero_iff (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) :
    kostantCount p q Λ ν = 0 ↔ ν ∉ noncompactCone p q Λ := by
  have hPos := kostantCount_pos_iff p q Λ ν
  refine ⟨fun hZero hMem => ?_, fun hNot => ?_⟩
  · have hGt := hPos.mpr hMem
    omega
  · by_contra hNe
    exact hNot (hPos.mp (Nat.pos_of_ne_zero hNe))

/-- Every vector in `noncompactCone` pairs nonnegatively with `Λ`, with equality only at `0`. -/
theorem dotWeight_nonneg_of_cone (p q : ℕ) (Λ ν : Fin (p + q) → ℤ)
    (hMem : ν ∈ noncompactCone p q Λ) :
    0 ≤ dotWeight Λ ν ∧ (dotWeight Λ ν = 0 → ν = 0) := by
  rcases hMem with ⟨⟨c, _, hcSum⟩⟩
  have hSum : dotWeight Λ ν =
      ∑ ij ∈ noncompactPairs p q Λ, (c ij : ℤ) * dotWeight Λ (rootVec (p + q) ij.1 ij.2) := by
    rw [← hcSum, dotWeight_subsetRootSum]
  have hTermNonneg : ∀ ij ∈ noncompactPairs p q Λ,
      0 ≤ (c ij : ℤ) * dotWeight Λ (rootVec (p + q) ij.1 ij.2) := by
    intro ij hij
    have hPos := dotWeight_pos_of_mem p q Λ hij
    positivity
  refine ⟨le_of_le_of_eq (sum_nonneg hTermNonneg) hSum.symm, fun hZero => ?_⟩
  rw [hSum] at hZero
  have hAllZero := (sum_eq_zero_iff_of_nonneg hTermNonneg).mp hZero
  rw [← hcSum]
  unfold subsetRootSum
  refine sum_eq_zero fun ij hij => ?_
  have hPos := dotWeight_pos_of_mem p q Λ hij
  have hCoeffZero : (c ij : ℤ) = 0 := by
    rcases mul_eq_zero.mp (hAllZero ij hij) with hC | hD
    · exact hC
    · omega
  rw [hCoeffZero, zero_smul]

/-- The noncompact root cone `C(Δ⁺(𝔭_ℂ))` is strictly pointed (`C ∩ (-C) = {0}`). -/
theorem cone_pointed (p q : ℕ) (Λ ν : Fin (p + q) → ℤ)
    (hMem : ν ∈ noncompactCone p q Λ) (hNeg : -ν ∈ noncompactCone p q Λ) :
    ν = 0 := by
  have h1 := dotWeight_nonneg_of_cone p q Λ ν hMem
  have h2 := dotWeight_nonneg_of_cone p q Λ (-ν) hNeg
  rw [dotWeight_neg_right] at h2
  exact h1.2 (by linarith [h1.1, h2.1])

/-- Outside the closed half-space `{ν | 0 ≤ dotWeight Λ ν}`, `Q_{p, q}(ν)` vanishes. -/
theorem kostantCount_outside_half (p q : ℕ) (Λ ν : Fin (p + q) → ℤ)
    (hNeg : dotWeight Λ ν < 0) :
    kostantCount p q Λ ν = 0 := by
  rw [kostantCount_eq_zero_iff]
  intro hMem
  have hNonneg := (dotWeight_nonneg_of_cone p q Λ ν hMem).1
  omega

/-- Every vector in `noncompactCone` has total coordinate sum zero. -/
theorem sum_eq_zero_of_mem_cone (p q : ℕ) (Λ ν : Fin (p + q) → ℤ)
    (hMem : ν ∈ noncompactCone p q Λ) :
    ∑ k : Fin (p + q), ν k = 0 := by
  rcases hMem with ⟨⟨c, _, hcSum⟩⟩
  rw [← hcSum]
  have hExpand : ∑ k : Fin (p + q), subsetRootSum (p + q) (noncompactPairs p q Λ) c k =
      ∑ k : Fin (p + q), ∑ ij ∈ noncompactPairs p q Λ,
        (c ij : ℤ) * rootVec (p + q) ij.1 ij.2 k :=
    sum_congr rfl fun k _ => subsetRootSum_apply (p + q) (noncompactPairs p q Λ) c k
  rw [hExpand, sum_comm]
  refine sum_eq_zero fun ij _ => ?_
  rw [← mul_sum, sum_rootVec, mul_zero]

/-! ### 3. Step Recursion and Finite Inclusion-Exclusion Inversion -/

/-- Subset-restricted Kostant partition count `Nat.card (SubsetDecomp n R ν)`. -/
noncomputable def subsetKostant (n : ℕ) (R : Finset (Fin n × Fin n))
    (ν : Fin n → ℤ) : ℕ :=
  Nat.card (SubsetDecomp n R ν)

/-- Over the empty root set, `subsetKostant` at `0` equals `1`. -/
@[scoped simp]
theorem subsetKostant_empty_zero (n : ℕ) : subsetKostant n ∅ 0 = 1 := by
  unfold subsetKostant
  have hUnique : Unique (SubsetDecomp n ∅ 0) :=
    { default := ⟨0, ⟨fun _ _ => rfl, subsetRootSum_empty n 0⟩⟩
      uniq := fun d => Subtype.ext (funext fun ij => d.2.1 ij (notMem_empty ij)) }
  exact Nat.card_unique

/-- Over the empty root set, `subsetKostant` vanishes on every nonzero vector `ν ≠ 0`. -/
theorem subsetKostant_empty_ne (n : ℕ) {ν : Fin n → ℤ} (hν : ν ≠ 0) :
    subsetKostant n ∅ ν = 0 := by
  unfold subsetKostant
  have hEmpty : IsEmpty (SubsetDecomp n ∅ ν) :=
    ⟨fun d => hν ((subsetRootSum_empty n d.1).symm.trans d.2.2).symm⟩
  exact Nat.card_of_isEmpty

/-- `kostantCount` agrees with `subsetKostant` on `noncompactPairs p q Λ`. -/
theorem kostantCount_eq_subset (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) :
    kostantCount p q Λ ν = subsetKostant (p + q) (noncompactPairs p q Λ) ν :=
  rfl

private theorem sum_erase_update_rootVec {n : ℕ} (R : Finset (Fin n × Fin n))
    (c : (Fin n × Fin n) → ℕ) (ij : Fin n × Fin n) (m : ℕ) :
    ∑ x ∈ R.erase ij, (Function.update c ij m x : ℤ) • rootVec n x.1 x.2 =
      ∑ x ∈ R.erase ij, (c x : ℤ) • rootVec n x.1 x.2 := by
  refine sum_congr rfl fun x hx => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hx)]

/-- Single-root deletion step identity `Q_R(ν) = Q_{R \ {ij}}(ν) + Q_R(ν - β_{ij})` for any
finite root set `R` contained in an open half-space. -/
theorem subsetKostant_step_add (n : ℕ) (R : Finset (Fin n × Fin n))
    (ℓ ν : Fin n → ℤ) (hHalf : IsOpenHalfspace n R ℓ)
    {ij : Fin n × Fin n} (hij : ij ∈ R) :
    subsetKostant n R ν =
      subsetKostant n (R.erase ij) ν +
        subsetKostant n R (ν - rootVec n ij.1 ij.2) := by
  have hHalfErase : IsOpenHalfspace n (R.erase ij) ℓ :=
    fun uv huv => hHalf uv (mem_of_mem_erase huv)
  have hFinR : Finite (SubsetDecomp n R ν) := finite_subsetDecomp n R ℓ ν hHalf
  have hFinE : Finite (SubsetDecomp n (R.erase ij) ν) :=
    finite_subsetDecomp n (R.erase ij) ℓ ν hHalfErase
  have hFinS : Finite (SubsetDecomp n R (ν - rootVec n ij.1 ij.2)) :=
    finite_subsetDecomp n R ℓ (ν - rootVec n ij.1 ij.2) hHalf
  let equivSplit :
      SubsetDecomp n (R.erase ij) ν ⊕ SubsetDecomp n R (ν - rootVec n ij.1 ij.2) ≃
        SubsetDecomp n R ν :=
    { toFun := fun x =>
        match x with
        | Sum.inl ⟨c, hcSupp, hcSum⟩ =>
          ⟨c, ⟨fun uv huv => hcSupp uv (by simp [huv]), by
            unfold subsetRootSum
            rw [← add_sum_erase R (fun x => (c x : ℤ) • rootVec n x.1 x.2) hij,
              hcSupp ij (notMem_erase ij R), Nat.cast_zero, zero_smul, zero_add]
            exact hcSum⟩⟩
        | Sum.inr ⟨c, hcSupp, hcSum⟩ =>
          ⟨Function.update c ij (c ij + 1), ⟨fun uv huv => by
            rw [Function.update_of_ne (fun hEq => huv (by rwa [hEq]))]
            exact hcSupp uv huv, by
            unfold subsetRootSum
            rw [← add_sum_erase R (fun x =>
              (Function.update c ij (c ij + 1) x : ℤ) • rootVec n x.1 x.2) hij,
              Function.update_self, sum_erase_update_rootVec, Nat.cast_add, Nat.cast_one,
              add_zsmul, one_zsmul]
            have hOrig : (c ij : ℤ) • rootVec n ij.1 ij.2 +
                ∑ x ∈ R.erase ij, (c x : ℤ) • rootVec n x.1 x.2 =
                ν - rootVec n ij.1 ij.2 := by
              rw [add_sum_erase R (fun x => (c x : ℤ) • rootVec n x.1 x.2) hij]
              exact hcSum
            calc
              ((c ij : ℤ) • rootVec n ij.1 ij.2 + rootVec n ij.1 ij.2) +
                  ∑ x ∈ R.erase ij, (c x : ℤ) • rootVec n x.1 x.2
                = ((c ij : ℤ) • rootVec n ij.1 ij.2 +
                    ∑ x ∈ R.erase ij, (c x : ℤ) • rootVec n x.1 x.2) +
                  rootVec n ij.1 ij.2 := by abel
              _ = (ν - rootVec n ij.1 ij.2) + rootVec n ij.1 ij.2 := by rw [hOrig]
              _ = ν := sub_add_cancel ν _⟩⟩
      invFun := fun ⟨c, hcSupp, hcSum⟩ =>
        if hZero : c ij = 0 then
          Sum.inl ⟨c, ⟨fun uv huv => by
            by_cases hEq : uv = ij
            · exact hEq ▸ hZero
            · exact hcSupp uv (fun hInR => huv (mem_erase.mpr ⟨hEq, hInR⟩)), by
            unfold subsetRootSum at hcSum ⊢
            rw [← add_sum_erase R (fun x => (c x : ℤ) • rootVec n x.1 x.2) hij,
              hZero, Nat.cast_zero, zero_smul, zero_add] at hcSum
            exact hcSum⟩⟩
        else
          Sum.inr ⟨Function.update c ij (c ij - 1), ⟨fun uv huv => by
            rw [Function.update_of_ne (fun hEq => huv (by rwa [hEq]))]
            exact hcSupp uv huv, by
            have hPos : 1 ≤ c ij := Nat.one_le_iff_ne_zero.mpr hZero
            unfold subsetRootSum at hcSum ⊢
            rw [← add_sum_erase R (fun x =>
              (Function.update c ij (c ij - 1) x : ℤ) • rootVec n x.1 x.2) hij,
              Function.update_self, sum_erase_update_rootVec]
            rw [← add_sum_erase R (fun x => (c x : ℤ) • rootVec n x.1 x.2) hij] at hcSum
            rw [Nat.cast_sub hPos, Nat.cast_one, sub_zsmul, one_zsmul, ← hcSum]
            abel⟩⟩
      left_inv := by
        rintro (⟨c, hcSupp, hcSum⟩ | ⟨c, hcSupp, hcSum⟩)
        · simp only [hcSupp ij (notMem_erase ij R), ↓reduceDIte]
        · have hNe : Function.update c ij (c ij + 1) ij ≠ 0 := by
            rw [Function.update_self]
            omega
          simp only [hNe, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          funext uv
          by_cases hEq : uv = ij
          · subst hEq
            simp
          · simp [hEq]
      right_inv := by
        rintro ⟨c, hcSupp, hcSum⟩
        by_cases hZero : c ij = 0
        · simp only [hZero, ↓reduceDIte]
          rfl
        · simp only [hZero, ↓reduceDIte]
          apply Subtype.ext
          funext uv
          by_cases hEq : uv = ij
          · subst hEq
            simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hZero)]
          · simp [hEq] }
  unfold subsetKostant
  rw [← Nat.card_congr equivSplit, Nat.card_sum]

/-- Difference form `Q_{p, q}(ν) - Q_{p, q}(ν - β) = Q_{Δ⁺_n \ {β}}(ν)` of the Kostant step
recursion on `G = U(p, q)`. -/
theorem kostantCount_step_sub (p q : ℕ) (Λ ν : Fin (p + q) → ℤ)
    {ij : Fin (p + q) × Fin (p + q)} (hij : ij ∈ noncompactPairs p q Λ) :
    (kostantCount p q Λ ν : ℤ) -
      (kostantCount p q Λ (ν - rootVec (p + q) ij.1 ij.2) : ℤ) =
      (subsetKostant (p + q) ((noncompactPairs p q Λ).erase ij) ν : ℤ) := by
  have hStep := subsetKostant_step_add (p + q) (noncompactPairs p q Λ) Λ ν
    (isOpenHalfSpace_chamber p q Λ) hij
  rw [kostantCount_eq_subset, kostantCount_eq_subset, hStep]
  push_cast
  ring

/-- Sum of roots `∑_{ij ∈ S} (e_{ij.1} - e_{ij.2})` over a subset `S`. -/
def subsetVecSum (n : ℕ) (S : Finset (Fin n × Fin n)) : Fin n → ℤ :=
  ∑ ij ∈ S, rootVec n ij.1 ij.2

/-- Empty subset root sum vanishes. -/
@[scoped simp]
theorem subsetVecSum_empty (n : ℕ) : subsetVecSum n ∅ = 0 := by
  unfold subsetVecSum
  simp

private theorem subsetKostant_alt_aux (n : ℕ) (R : Finset (Fin n × Fin n)) (ℓ : Fin n → ℤ)
    (hHalf : IsOpenHalfspace n R ℓ) :
    ∀ ν : Fin n → ℤ,
      ∑ S ∈ R.powerset,
        (-1 : ℤ) ^ S.card * (subsetKostant n R (ν - subsetVecSum n S) : ℤ) =
      if ν = 0 then 1 else 0 := by
  induction R using Finset.induction with
  | empty =>
    intro ν
    rw [powerset_empty, sum_singleton, card_empty, pow_zero, one_mul,
      subsetVecSum_empty, sub_zero]
    by_cases hν : ν = 0
    · subst hν
      simp
    · simp [hν, subsetKostant_empty_ne n hν]
  | insert a s ha ih =>
    intro ν
    have hHalfS : IsOpenHalfspace n s ℓ := fun uv huv => hHalf uv (mem_insert_of_mem huv)
    rw [powerset_insert]
    have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro T hT1 hT2
      rcases mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact ha (mem_powerset.mp hT1 (mem_insert_self a U))
    rw [sum_union hDisj, sum_image]
    · rw [← sum_add_distrib]
      have hCombine :
          ∑ S ∈ s.powerset,
            ((-1 : ℤ) ^ S.card *
                (subsetKostant n (insert a s) (ν - subsetVecSum n S) : ℤ) +
              (-1 : ℤ) ^ (insert a S).card *
                (subsetKostant n (insert a s) (ν - subsetVecSum n (insert a S)) : ℤ)) =
          ∑ S ∈ s.powerset,
            (-1 : ℤ) ^ S.card * (subsetKostant n s (ν - subsetVecSum n S) : ℤ) := by
        refine sum_congr rfl fun S hS => ?_
        have haNotS : a ∉ S := fun hIn => ha (mem_powerset.mp hS hIn)
        rw [card_insert_of_notMem haNotS, pow_succ]
        have hVec : subsetVecSum n (insert a S) = rootVec n a.1 a.2 + subsetVecSum n S :=
          sum_insert haNotS
        have hShift : ν - subsetVecSum n (insert a S) =
            (ν - subsetVecSum n S) - rootVec n a.1 a.2 := by
          rw [hVec]
          abel
        have hStep := subsetKostant_step_add n (insert a s) ℓ (ν - subsetVecSum n S) hHalf
          (mem_insert_self a s)
        rw [erase_insert ha] at hStep
        rw [hShift, hStep]
        push_cast
        ring
      rw [hCombine, ih hHalfS ν]
    · intro U hU V hV hEq
      have haU : a ∉ U := fun hIn => ha (mem_powerset.mp hU hIn)
      have haV : a ∉ V := fun hIn => ha (mem_powerset.mp hV hIn)
      simpa [erase_insert haU, erase_insert haV] using congrArg (fun X => X.erase a) hEq

/-- Exact finite Euler inclusion-exclusion inversion for `Q_{p, q}`: convolving `kostantCount`
against the alternating subset sums over `Δ⁺(𝔭_ℂ)` recovers the Kronecker delta at `0`. -/
theorem kostantCount_alt_sum (p q : ℕ) (Λ ν : Fin (p + q) → ℤ) :
    ∑ S ∈ (noncompactPairs p q Λ).powerset,
      (-1 : ℤ) ^ S.card *
        (kostantCount p q Λ (ν - subsetVecSum (p + q) S) : ℤ) =
    if ν = 0 then 1 else 0 := by
  simpa [kostantCount_eq_subset] using
    subsetKostant_alt_aux (p + q) (noncompactPairs p q Λ) Λ (isOpenHalfSpace_chamber p q Λ) ν

/-! ### 4. Analytic Polydisk and Contracting-Torus Generating-Series Identities -/

/-- Complex Laurent monomial `z^ν = ∏_i (z i)^(ν i)` on `(ℂˣ)^n` viewed inside `Fin n → ℂ`. -/
noncomputable def charMonomial {n : ℕ} (z : Fin n → ℂ) (ν : Fin n → ℤ) : ℂ :=
  ∏ i : Fin n, (z i) ^ (ν i)

/-- At the zero weight, `charMonomial z 0 = 1`. -/
@[scoped simp]
theorem charMonomial_zero {n : ℕ} (z : Fin n → ℂ) : charMonomial z 0 = 1 := by
  unfold charMonomial
  simp

/-- Multiplicativity `z^(μ + ν) = z^μ * z^ν` for nonvanishing complex torus coordinates. -/
theorem charMonomial_add {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i : Fin n, z i ≠ 0)
    (μ ν : Fin n → ℤ) :
    charMonomial z (μ + ν) = charMonomial z μ * charMonomial z ν := by
  unfold charMonomial
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => zpow_add₀ (hz i) (μ i) (ν i)

/-- Integer power law `z^(m • ν) = (z^ν)^m` for nonvanishing complex torus coordinates. -/
theorem charMonomial_nsmul {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i : Fin n, z i ≠ 0)
    (m : ℕ) (ν : Fin n → ℤ) :
    charMonomial z ((m : ℤ) • ν) = (charMonomial z ν) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, charMonomial_add hz, ih, pow_succ]

private theorem charMonomial_subsetRootSum {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ i : Fin n, z i ≠ 0) (R : Finset (Fin n × Fin n))
    (c : (Fin n × Fin n) → ℕ) :
    charMonomial z (subsetRootSum n R c) =
      ∏ ij ∈ R, (charMonomial z (rootVec n ij.1 ij.2)) ^ (c ij) := by
  induction R using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    unfold subsetRootSum at ih ⊢
    rw [sum_cons, charMonomial_add hz, charMonomial_nsmul hz, ih, prod_cons]

private def SuppTuple (n : ℕ) (R : Finset (Fin n × Fin n)) : Type :=
  {c : (Fin n × Fin n) → ℕ // ∀ ij, ij ∉ R → c ij = 0}

private def suppTupleInsertEquiv {n : ℕ} {a : Fin n × Fin n} {s : Finset (Fin n × Fin n)}
    (ha : a ∉ s) : ℕ × SuppTuple n s ≃ SuppTuple n (insert a s) where
  toFun kd := ⟨Function.update kd.2.1 a kd.1, fun ij hij => by
    have hNe : ij ≠ a := fun hEq => hij (mem_insert.mpr (Or.inl hEq))
    rw [Function.update_of_ne hNe]
    exact kd.2.2 ij (fun hIn => hij (mem_insert_of_mem hIn))⟩
  invFun d := (d.1 a, ⟨Function.update d.1 a 0, fun ij hij => by
    by_cases hEq : ij = a
    · subst hEq
      simp
    · rw [Function.update_of_ne hEq]
      exact d.2 ij (by simp [hEq, hij])⟩)
  left_inv := by
    rintro ⟨k, d⟩
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext ij
      by_cases hEq : ij = a
      · subst hEq
        simpa using (d.2 ij ha).symm
      · simp [hEq]
  right_inv := by
    intro d
    apply Subtype.ext
    funext ij
    by_cases hEq : ij = a
    · subst hEq
      simp
    · simp [hEq]

private theorem hasSum_suppTuple_norm {n : ℕ} (R : Finset (Fin n × Fin n))
    {w : (Fin n × Fin n) → ℝ} (hw0 : ∀ ij ∈ R, 0 ≤ w ij) (hw1 : ∀ ij ∈ R, w ij < 1) :
    HasSum (fun d : SuppTuple n R => ∏ ij ∈ R, (w ij) ^ (d.1 ij))
      (∏ ij ∈ R, (1 - w ij)⁻¹) := by
  induction R using Finset.induction with
  | empty =>
    have hUnique : Unique (SuppTuple n ∅) :=
      { default := ⟨0, fun _ _ => rfl⟩
        uniq := fun d => Subtype.ext (funext fun ij => d.2 ij (notMem_empty ij)) }
    have h1 := hasSum_unique (fun _ : SuppTuple n ∅ => (1 : ℝ))
    simp at h1 ⊢
  | insert a s ha ih =>
    have hw0s : ∀ ij ∈ s, 0 ≤ w ij := fun ij hij => hw0 ij (mem_insert_of_mem hij)
    have ihS := ih hw0s (fun ij hij => hw1 ij (mem_insert_of_mem hij))
    have hGeom : HasSum (fun k : ℕ => (w a) ^ k) (1 - w a)⁻¹ := by
      refine hasSum_geometric_of_norm_lt_one ?_
      rw [Real.norm_of_nonneg (hw0 a (mem_insert_self a s))]
      exact hw1 a (mem_insert_self a s)
    have hGeomNorm : Summable (fun k : ℕ => ‖(w a) ^ k‖) := by
      refine hGeom.summable.congr fun k => ?_
      exact (Real.norm_of_nonneg (pow_nonneg (hw0 a (mem_insert_self a s)) k)).symm
    have ihSNorm : Summable (fun d : SuppTuple n s => ‖∏ ij ∈ s, (w ij) ^ (d.1 ij)‖) := by
      refine ihS.summable.congr fun d => ?_
      exact (Real.norm_of_nonneg (prod_nonneg fun ij hij => pow_nonneg (hw0s ij hij) _)).symm
    have hProd := HasSum.mul hGeom ihS (summable_mul_of_summable_norm hGeomNorm ihSNorm)
    rw [prod_insert ha, ← (suppTupleInsertEquiv ha).hasSum_iff]
    refine hProd.congr_fun ?_
    rintro ⟨k, d⟩
    simp only [Function.comp_apply, suppTupleInsertEquiv, prod_insert ha]
    change (w a) ^ (Function.update d.1 a k a) *
        ∏ ij ∈ s, (w ij) ^ (Function.update d.1 a k ij) =
      (w a) ^ k * ∏ ij ∈ s, (w ij) ^ (d.1 ij)
    rw [Function.update_self]
    congr 1
    refine prod_congr rfl fun ij hij => ?_
    rw [Function.update_of_ne (fun hEq => ha (by rwa [← hEq]))]

private theorem hasSum_suppTuple_complex {n : ℕ} (R : Finset (Fin n × Fin n))
    {u : (Fin n × Fin n) → ℂ} (hu : ∀ ij ∈ R, ‖u ij‖ < 1) :
    HasSum (fun d : SuppTuple n R => ∏ ij ∈ R, (u ij) ^ (d.1 ij))
      (∏ ij ∈ R, (1 - u ij)⁻¹) := by
  induction R using Finset.induction with
  | empty =>
    have hUnique : Unique (SuppTuple n ∅) :=
      { default := ⟨0, fun _ _ => rfl⟩
        uniq := fun d => Subtype.ext (funext fun ij => d.2 ij (notMem_empty ij)) }
    have h1 := hasSum_unique (fun _ : SuppTuple n ∅ => (1 : ℂ))
    simp at h1 ⊢
  | insert a s ha ih =>
    have hus : ∀ ij ∈ s, ‖u ij‖ < 1 := fun ij hij => hu ij (mem_insert_of_mem hij)
    have ihS := ih hus
    have hGeom : HasSum (fun k : ℕ => (u a) ^ k) (1 - u a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hu a (mem_insert_self a s))
    have hGeomNorm : Summable (fun k : ℕ => ‖(u a) ^ k‖) := by
      have hR : HasSum (fun k : ℕ => ‖u a‖ ^ k) (1 - ‖u a‖)⁻¹ := by
        refine hasSum_geometric_of_norm_lt_one ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hu a (mem_insert_self a s)
      exact hR.summable.congr fun k => (norm_pow (u a) k).symm
    have ihSNorm : Summable (fun d : SuppTuple n s => ‖∏ ij ∈ s, (u ij) ^ (d.1 ij)‖) := by
      have hR := hasSum_suppTuple_norm s (w := fun ij => ‖u ij‖)
        (fun ij _ => norm_nonneg _) hus
      exact hR.summable.congr fun d => by simp [norm_prod]
    have hProd := HasSum.mul hGeom ihS (summable_mul_of_summable_norm hGeomNorm ihSNorm)
    rw [prod_insert ha, ← (suppTupleInsertEquiv ha).hasSum_iff]
    refine hProd.congr_fun ?_
    rintro ⟨k, d⟩
    simp only [Function.comp_apply, suppTupleInsertEquiv, prod_insert ha]
    change (u a) ^ (Function.update d.1 a k a) *
        ∏ ij ∈ s, (u ij) ^ (Function.update d.1 a k ij) =
      (u a) ^ k * ∏ ij ∈ s, (u ij) ^ (d.1 ij)
    rw [Function.update_self]
    congr 1
    refine prod_congr rfl fun ij hij => ?_
    rw [Function.update_of_ne (fun hEq => ha (by rwa [← hEq]))]

private def sigmaDecompEquiv (p q : ℕ) (Λ : Fin (p + q) → ℤ) :
    (Σ ν : Fin (p + q) → ℤ, KostantDecomp p q Λ ν) ≃
      SuppTuple (p + q) (noncompactPairs p q Λ) where
  toFun s := ⟨s.2.1, s.2.2.1⟩
  invFun d := ⟨subsetRootSum (p + q) (noncompactPairs p q Λ) d.1, ⟨d.1, ⟨d.2, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨ν, ⟨c, hc1, rfl⟩⟩
    rfl
  right_inv := by
    rintro ⟨c, hc1⟩
    rfl

/-- Analytic Laurent generating-series identity for `Q_{p, q}`: on the open contracting torus
region where `∀ i, z i ≠ 0`, `‖z^β‖ < 1`, and `1 - z^β ≠ 0` for every `β ∈ Δ⁺(𝔭_ℂ)`,
`∑_ν Q_{p, q}(ν) z^ν` converges unconditionally to `∏_{β ∈ Δ⁺(𝔭_ℂ)} (1 - z^β)⁻¹`. -/
theorem kostant_laurent_hasSum (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (z : Fin (p + q) → ℂ) (hz : ∀ i : Fin (p + q), z i ≠ 0)
    (hNorm : ∀ ij ∈ noncompactPairs p q Λ,
      ‖charMonomial z (rootVec (p + q) ij.1 ij.2)‖ < 1)
    (hDen : ∀ ij ∈ noncompactPairs p q Λ,
      1 - charMonomial z (rootVec (p + q) ij.1 ij.2) ≠ 0) :
    HasSum (fun ν : Fin (p + q) → ℤ => (kostantCount p q Λ ν : ℂ) * charMonomial z ν)
      (∏ ij ∈ noncompactPairs p q Λ,
        (1 - charMonomial z (rootVec (p + q) ij.1 ij.2))⁻¹) := by
  have hDenUse := hDen
  clear hDenUse
  have hTuple := hasSum_suppTuple_complex (noncompactPairs p q Λ) (u := fun ij =>
    charMonomial z (rootVec (p + q) ij.1 ij.2)) hNorm
  have hSigma :
      HasSum (fun s : Σ ν : Fin (p + q) → ℤ, KostantDecomp p q Λ ν => charMonomial z s.1)
        (∏ ij ∈ noncompactPairs p q Λ,
          (1 - charMonomial z (rootVec (p + q) ij.1 ij.2))⁻¹) := by
    rw [← (sigmaDecompEquiv p q Λ).hasSum_iff] at hTuple
    refine hTuple.congr_fun ?_
    rintro ⟨ν, ⟨c, hcSupp, hcSum⟩⟩
    change charMonomial z ν =
      ∏ ij ∈ noncompactPairs p q Λ, (charMonomial z (rootVec (p + q) ij.1 ij.2)) ^ (c ij)
    rw [← hcSum, charMonomial_subsetRootSum hz]
  refine hSigma.sigma fun ν => ?_
  have hFinSum : HasSum (fun _ : KostantDecomp p q Λ ν => charMonomial z ν)
      (∑ _ : KostantDecomp p q Λ ν, charMonomial z ν) :=
    hasSum_fintype _
  simpa [kostantCount, sum_const, card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul] using hFinSum

/-- Open unit polydisk root-monomial evaluation `w^(Λ i - Λ j)` assigning `(w i)^(natAbs ...)`. -/
def polydiskRootEval (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (w : Fin (p + q) → ℂ) (ij : Fin (p + q) × Fin (p + q)) : ℂ :=
  w ij.1 ^ (Int.natAbs (Λ ij.1 - Λ ij.2))

/-- Polydisk weight monomial `∏_{ij} w_{ij}^{c ij}` at `w : Fin (p + q) → ℂ`. -/
def polydiskTupleEval (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (w : Fin (p + q) → ℂ) (c : (Fin (p + q) × Fin (p + q)) → ℕ) : ℂ :=
  ∏ ij ∈ noncompactPairs p q Λ, (polydiskRootEval p q Λ w ij) ^ (c ij)

/-- Strict norm contraction `‖polydiskRootEval p q Λ w ij‖ < 1` on the open unit polydisk. -/
theorem norm_polydiskRootEval_lt_one (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (w : Fin (p + q) → ℂ) (hw : ∀ i : Fin (p + q), ‖w i‖ < 1)
    {ij : Fin (p + q) × Fin (p + q)} (hij : ij ∈ noncompactPairs p q Λ) :
    ‖polydiskRootEval p q Λ w ij‖ < 1 := by
  unfold polydiskRootEval
  rw [norm_pow]
  have hMem := (mem_filter.mp hij).2
  exact pow_lt_one₀ (norm_nonneg _) (hw ij.1) (by omega)

/-- On the open unit polydisk `∀ i, ‖w i‖ < 1` (with explicit nonvanishing denominator guard),
summing `polydiskTupleEval` fiberwise over `ν` yields `∏_{β ∈ Δ⁺(𝔭_ℂ)} (1 - w_β)⁻¹`. -/
theorem kostant_polydisk_hasSum (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (w : Fin (p + q) → ℂ) (hw : ∀ i : Fin (p + q), ‖w i‖ < 1)
    (hDen : ∀ ij ∈ noncompactPairs p q Λ, 1 - polydiskRootEval p q Λ w ij ≠ 0) :
    HasSum (fun ν : Fin (p + q) → ℤ =>
        ∑ d : KostantDecomp p q Λ ν, polydiskTupleEval p q Λ w d.1)
      (∏ ij ∈ noncompactPairs p q Λ, (1 - polydiskRootEval p q Λ w ij)⁻¹) := by
  have hDenUse := hDen
  clear hDenUse
  have hRootLt : ∀ ij ∈ noncompactPairs p q Λ, ‖polydiskRootEval p q Λ w ij‖ < 1 :=
    fun _ hij => norm_polydiskRootEval_lt_one p q Λ w hw hij
  have hTuple := hasSum_suppTuple_complex (noncompactPairs p q Λ)
    (u := polydiskRootEval p q Λ w) hRootLt
  rw [← (sigmaDecompEquiv p q Λ).hasSum_iff] at hTuple
  exact hTuple.sigma fun ν =>
    hasSum_fintype (fun d : KostantDecomp p q Λ ν => polydiskTupleEval p q Λ w d.1)

/-! ### 5. Closed Low-Rank Formulas, Chamber Configurations, and Sharpness -/

/-- Closed formula for `Q_{1, 1}(ν)` in the holomorphic chamber `Λ 1 < Λ 0`. -/
theorem kostantCount_u11_holo (Λ ν : Fin (1 + 1) → ℤ) (hChamber : Λ 1 < Λ 0) :
    kostantCount 1 1 Λ ν = if 0 ≤ ν 0 ∧ ν 0 + ν 1 = 0 then 1 else 0 := by
  have hPairs : noncompactPairs 1 1 Λ = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i
    all_goals fin_cases j
    all_goals simp [noncompactPairs, allNoncompactPairs, IsNoncompactPair]
    all_goals omega
  split_ifs with hCond
  · unfold kostantCount KostantDecomp SubsetDecomp
    rw [hPairs]
    let c0 : (Fin 2 × Fin 2) → ℕ := fun ij => if ij = (0, 1) then Int.natAbs (ν 0) else 0
    have hc0Sum : subsetRootSum 2 {(0, 1)} c0 = ν := by
      funext k
      rw [subsetRootSum_apply, sum_singleton]
      simp only [c0, ↓reduceIte, Int.natAbs_of_nonneg hCond.1]
      match k with
      | ⟨0, _⟩ => exact mul_one (ν 0)
      | ⟨1, _⟩ =>
        change ν 0 * rootVec 2 0 1 1 = ν 1
        rw [show rootVec 2 0 1 1 = -1 by decide]
        omega
    have hUnique : Unique {c : (Fin 2 × Fin 2) → ℕ //
        (∀ ij, ij ∉ ({(0, 1)} : Finset _) → c ij = 0) ∧ subsetRootSum 2 {(0, 1)} c = ν} :=
      { default := ⟨c0, ⟨fun ij hij => by simp [c0, show ij ≠ (0, 1) by simpa using hij], hc0Sum⟩⟩
        uniq := fun ⟨c, hcSupp, hcSum⟩ => Subtype.ext <| funext fun ij => by
          change c ij = c0 ij
          by_cases hEq : ij = (0, 1)
          · subst hEq
            have hAt0 := congrFun hcSum 0
            rw [subsetRootSum_apply, sum_singleton, show rootVec 2 0 1 0 = 1 by decide] at hAt0
            simp only [c0, ↓reduceIte]
            omega
          · rw [hcSupp ij (by simpa using hEq)]
            simp [c0, hEq] }
    exact Nat.card_unique
  · rw [kostantCount_eq_zero_iff]
    rintro ⟨⟨c, hcSupp, hcSum⟩⟩
    apply hCond
    have hSum0 := sum_eq_zero_of_mem_cone 1 1 Λ ν ⟨⟨c, hcSupp, hcSum⟩⟩
    rw [Fin.sum_univ_two] at hSum0
    have hAt0 := congrFun hcSum 0
    rw [hPairs, subsetRootSum_apply, sum_singleton, show rootVec 2 0 1 0 = 1 by decide] at hAt0
    exact ⟨by omega, hSum0⟩

private theorem subsetKostant_two_u21 (r₁ r₂ : Fin 3 × Fin 3) (hr : r₁ ≠ r₂)
    (s₁ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hr0 : rootVec 3 r₁.1 r₁.2 0 = 1 ∧ rootVec 3 r₂.1 r₂.2 0 = 0)
    (hr1 : rootVec 3 r₁.1 r₁.2 1 = 0 ∧ rootVec 3 r₂.1 r₂.2 1 = s₁)
    (hr2 : rootVec 3 r₁.1 r₁.2 2 = -1 ∧ rootVec 3 r₂.1 r₂.2 2 = -s₁)
    (ν : Fin 3 → ℤ) :
    subsetKostant 3 {r₁, r₂} ν =
      if 0 ≤ ν 0 ∧ 0 ≤ s₁ * ν 1 ∧ ν 0 + ν 1 + ν 2 = 0 then 1 else 0 := by
  have hsSq : s₁ * s₁ = 1 := by
    rcases hs₁ with rfl | rfl
    all_goals ring
  split_ifs with hCond
  · unfold subsetKostant SubsetDecomp
    let c0 : (Fin 3 × Fin 3) → ℕ := fun ij =>
      if ij = r₁ then Int.natAbs (ν 0)
      else if ij = r₂ then Int.natAbs (s₁ * ν 1) else 0
    have hc0Sum : subsetRootSum 3 {r₁, r₂} c0 = ν := by
      funext k
      rw [subsetRootSum_apply, sum_pair hr]
      have hc1 : c0 r₁ = Int.natAbs (ν 0) := by simp [c0]
      have hc2 : c0 r₂ = Int.natAbs (s₁ * ν 1) := by simp [c0, hr.symm]
      rw [hc1, hc2, Int.natAbs_of_nonneg hCond.1, Int.natAbs_of_nonneg hCond.2.1]
      match k with
      | ⟨0, _⟩ =>
        change ν 0 * rootVec 3 r₁.1 r₁.2 0 + s₁ * ν 1 * rootVec 3 r₂.1 r₂.2 0 = ν 0
        rw [hr0.1, hr0.2]
        ring
      | ⟨1, _⟩ =>
        change ν 0 * rootVec 3 r₁.1 r₁.2 1 + s₁ * ν 1 * rootVec 3 r₂.1 r₂.2 1 = ν 1
        rw [hr1.1, hr1.2]
        calc ν 0 * 0 + s₁ * ν 1 * s₁ = (s₁ * s₁) * ν 1 := by ring
          _ = ν 1 := by rw [hsSq, one_mul]
      | ⟨2, _⟩ =>
        change ν 0 * rootVec 3 r₁.1 r₁.2 2 + s₁ * ν 1 * rootVec 3 r₂.1 r₂.2 2 = ν 2
        rw [hr2.1, hr2.2]
        have h2 : s₁ * ν 1 * (-s₁) = -((s₁ * s₁) * ν 1) := by ring
        rw [h2, hsSq, one_mul]
        linarith [hCond.2.2]
    have hUnique : Unique {c : (Fin 3 × Fin 3) → ℕ //
        (∀ ij, ij ∉ ({r₁, r₂} : Finset _) → c ij = 0) ∧ subsetRootSum 3 {r₁, r₂} c = ν} :=
      { default := ⟨c0, ⟨fun ij hij => by
          simp [c0, show ij ≠ r₁ from fun h => hij (by simp [h]),
            show ij ≠ r₂ from fun h => hij (by simp [h])], hc0Sum⟩⟩
        uniq := fun ⟨c, hcSupp, hcSum⟩ => Subtype.ext <| funext fun ij => by
          change c ij = c0 ij
          have hAt0 := congrFun hcSum 0
          have hAt1 := congrFun hcSum 1
          rw [subsetRootSum_apply, sum_pair hr, hr0.1, hr0.2] at hAt0
          rw [subsetRootSum_apply, sum_pair hr, hr1.1, hr1.2] at hAt1
          by_cases e1 : ij = r₁
          · subst e1
            simp only [c0, ↓reduceIte]
            omega
          · by_cases e2 : ij = r₂
            · subst e2
              simp only [c0, e1, ↓reduceIte]
              have hMul : (c ij : ℤ) = s₁ * ν 1 := by
                calc (c ij : ℤ) = (s₁ * s₁) * (c ij : ℤ) := by rw [hsSq, one_mul]
                  _ = s₁ * ((c r₁ : ℤ) * 0 + (c ij : ℤ) * s₁) := by ring
                  _ = s₁ * ν 1 := by rw [hAt1]
              omega
            · rw [hcSupp ij (by simp [e1, e2])]
              simp [c0, e1, e2] }
    exact Nat.card_unique
  · unfold subsetKostant
    have hEmpty : IsEmpty (SubsetDecomp 3 {r₁, r₂} ν) :=
      ⟨fun ⟨c, _, hcSum⟩ => by
        apply hCond
        have h0 := congrFun hcSum 0
        have h1 := congrFun hcSum 1
        have h2 := congrFun hcSum 2
        rw [subsetRootSum_apply, sum_pair hr, hr0.1, hr0.2] at h0
        rw [subsetRootSum_apply, sum_pair hr, hr1.1, hr1.2] at h1
        rw [subsetRootSum_apply, sum_pair hr, hr2.1, hr2.2] at h2
        have hS1 : s₁ * ν 1 = (c r₂ : ℤ) := by
          calc s₁ * ν 1 = s₁ * ((c r₁ : ℤ) * 0 + (c r₂ : ℤ) * s₁) := by rw [h1]
            _ = (s₁ * s₁) * (c r₂ : ℤ) := by ring
            _ = (c r₂ : ℤ) := by rw [hsSq, one_mul]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℤ) (c r₁)],
          by linarith [Nat.cast_nonneg (α := ℤ) (c r₂)], by linarith⟩⟩
    exact Nat.card_of_isEmpty

/-- Closed formula for `Q_{2, 1}(ν)` in the holomorphic chamber `Λ 2 < Λ 1 ∧ Λ 1 < Λ 0`. -/
theorem kostantCount_u21_holo (Λ ν : Fin (2 + 1) → ℤ)
    (h21 : Λ 2 < Λ 1) (h10 : Λ 1 < Λ 0) :
    kostantCount 2 1 Λ ν =
      if 0 ≤ ν 0 ∧ 0 ≤ ν 1 ∧ ν 0 + ν 1 + ν 2 = 0 then 1 else 0 := by
  have hPairs : noncompactPairs 2 1 Λ = {(0, 2), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i
    all_goals fin_cases j
    all_goals simp [noncompactPairs, allNoncompactPairs, IsNoncompactPair]
    all_goals omega
  rw [kostantCount_eq_subset, hPairs]
  simpa using subsetKostant_two_u21 (0, 2) (1, 2) (by decide) 1 (Or.inl rfl)
    (by decide) (by decide) (by decide) ν

/-- Closed formula for `Q_{2, 1}(ν)` in the non-holomorphic middle chamber
`Λ 1 < Λ 2 ∧ Λ 2 < Λ 0` (`Δ⁺(𝔭_ℂ) = {e_0 - e_2, e_2 - e_1}`). -/
theorem kostantCount_u21_mid (Λ ν : Fin (2 + 1) → ℤ)
    (h12 : Λ 1 < Λ 2) (h20 : Λ 2 < Λ 0) :
    kostantCount 2 1 Λ ν =
      if 0 ≤ ν 0 ∧ ν 1 ≤ 0 ∧ ν 0 + ν 1 + ν 2 = 0 then 1 else 0 := by
  have hPairs : noncompactPairs 2 1 Λ = {(0, 2), (2, 1)} := by
    ext ⟨i, j⟩
    fin_cases i
    all_goals fin_cases j
    all_goals simp [noncompactPairs, allNoncompactPairs, IsNoncompactPair]
    all_goals omega
  rw [kostantCount_eq_subset, hPairs]
  have hGen := subsetKostant_two_u21 (0, 2) (2, 1) (by decide) (-1) (Or.inr rfl)
    (by decide) (by decide) (by decide) ν
  have hEquiv : (0 ≤ (-1 : ℤ) * ν 1) ↔ (ν 1 ≤ 0) := by omega
  simpa [hEquiv] using hGen

private theorem ext_four_pairs {R : Finset (Fin 4 × Fin 4)}
    {p1 p2 p3 p4 : Fin 4 × Fin 4} (hR : R = {p1, p2, p3, p4})
    {c₁ c₂ : (Fin 4 × Fin 4) → ℕ}
    (hs₁ : ∀ ij, ij ∉ R → c₁ ij = 0) (hs₂ : ∀ ij, ij ∉ R → c₂ ij = 0)
    (h1 : c₁ p1 = c₂ p1) (h2 : c₁ p2 = c₂ p2)
    (h3 : c₁ p3 = c₂ p3) (h4 : c₁ p4 = c₂ p4) : c₁ = c₂ := by
  funext ij
  by_cases hMem : ij ∈ R
  · rw [hR] at hMem
    simp only [mem_insert, mem_singleton] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rw [hs₁ ij hMem, hs₂ ij hMem]

/-- Closed piecewise-linear formula for `(Q_{2, 2}(ν) : ℤ)` in the holomorphic chamber
`Λ 3 < Λ 2 ∧ Λ 2 < Λ 1 ∧ Λ 1 < Λ 0`. -/
theorem kostantCount_u22_holo (Λ ν : Fin (2 + 2) → ℤ)
    (h32 : Λ 3 < Λ 2) (h21 : Λ 2 < Λ 1) (h10 : Λ 1 < Λ 0) :
    (kostantCount 2 2 Λ ν : ℤ) =
      if (0 ≤ ν 0 ∧ 0 ≤ ν 1) ∧ (ν 2 ≤ 0 ∧ ν 3 ≤ 0) ∧ ν 0 + ν 1 + ν 2 + ν 3 = 0 then
        min (ν 0) (-ν 2) - max 0 (ν 0 + ν 3) + 1
      else 0 := by
  let R4 : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 2), (1, 3)}
  have hPairs : noncompactPairs 2 2 Λ = R4 := by
    ext ⟨i, j⟩
    fin_cases i
    all_goals fin_cases j
    all_goals simp [R4, noncompactPairs, allNoncompactPairs, IsNoncompactPair]
    all_goals omega
  have hSumR4 : ∀ c : (Fin 4 × Fin 4) → ℕ, ∀ k : Fin 4,
      subsetRootSum 4 R4 c k =
        (c (0, 2) : ℤ) * rootVec 4 0 2 k + (c (0, 3) : ℤ) * rootVec 4 0 3 k +
        (c (1, 2) : ℤ) * rootVec 4 1 2 k + (c (1, 3) : ℤ) * rootVec 4 1 3 k := by
    intro c k
    rw [subsetRootSum_apply]
    have h02 : ((0 : Fin 4), (2 : Fin 4)) ∉ ({(0, 3), (1, 2), (1, 3)} : Finset _) := by decide
    have h03 : ((0 : Fin 4), (3 : Fin 4)) ∉ ({(1, 2), (1, 3)} : Finset _) := by decide
    have h12 : ((1 : Fin 4), (2 : Fin 4)) ≠ (1, 3) := by decide
    change ∑ ij ∈ insert (0, 2) (insert (0, 3) (insert (1, 2) {(1, 3)})),
      (c ij : ℤ) * rootVec 4 ij.1 ij.2 k = _
    rw [sum_insert h02, sum_insert h03, sum_pair h12]
    ring
  have r0 : rootVec 4 0 2 0 = 1 ∧ rootVec 4 0 3 0 = 1 ∧
      rootVec 4 1 2 0 = 0 ∧ rootVec 4 1 3 0 = 0 := by decide
  have r1 : rootVec 4 0 2 1 = 0 ∧ rootVec 4 0 3 1 = 0 ∧
      rootVec 4 1 2 1 = 1 ∧ rootVec 4 1 3 1 = 1 := by decide
  have r2 : rootVec 4 0 2 2 = -1 ∧ rootVec 4 0 3 2 = 0 ∧
      rootVec 4 1 2 2 = -1 ∧ rootVec 4 1 3 2 = 0 := by decide
  have r3 : rootVec 4 0 2 3 = 0 ∧ rootVec 4 0 3 3 = -1 ∧
      rootVec 4 1 2 3 = 0 ∧ rootVec 4 1 3 3 = -1 := by decide
  split_ifs with hCond
  · let lo : ℤ := max 0 (ν 0 + ν 3)
    let hi : ℤ := min (ν 0) (-ν 2)
    have hLoLeHi : lo ≤ hi := by
      simp only [lo, hi, max_le_iff, le_min_iff]
      omega
    let ivl : Finset ℤ := Finset.Icc lo hi
    let buildTuple : ↥ivl → SubsetDecomp 4 R4 ν := fun t =>
      let fn : (Fin 4 × Fin 4) → ℕ := fun ij =>
        if ij = (0, 2) then Int.natAbs t.1
        else if ij = (0, 3) then Int.natAbs (ν 0 - t.1)
        else if ij = (1, 2) then Int.natAbs (-ν 2 - t.1)
        else if ij = (1, 3) then Int.natAbs (t.1 - (ν 0 + ν 3)) else 0
      have hSuppFn : ∀ ij, ij ∉ R4 → fn ij = 0 := fun ij hij => by
        simp [fn, show ij ≠ (0, 2) from fun h => hij (by simp [R4, h]),
          show ij ≠ (0, 3) from fun h => hij (by simp [R4, h]),
          show ij ≠ (1, 2) from fun h => hij (by simp [R4, h]),
          show ij ≠ (1, 3) from fun h => hij (by simp [R4, h])]
      ⟨fn, ⟨hSuppFn, by
        have htMem := Finset.mem_Icc.mp t.2
        have hLo0 : 0 ≤ lo := le_max_left 0 _
        have hLoSum : ν 0 + ν 3 ≤ lo := le_max_right 0 _
        have hHi0 : hi ≤ ν 0 := min_le_left _ _
        have hHi2 : hi ≤ -ν 2 := min_le_right _ _
        have hc02 : (fn (0, 2) : ℤ) = t.1 := Int.natAbs_of_nonneg (by linarith [htMem.1])
        have hc03 : (fn (0, 3) : ℤ) = ν 0 - t.1 := by
          simp only [fn, show ((0 : Fin 4), (3 : Fin 4)) ≠ (0, 2) by decide, ↓reduceIte]
          exact Int.natAbs_of_nonneg (by linarith [htMem.2])
        have hc12 : (fn (1, 2) : ℤ) = -ν 2 - t.1 := by
          simp only [fn, show ((1 : Fin 4), (2 : Fin 4)) ≠ (0, 2) by decide,
            show ((1 : Fin 4), (2 : Fin 4)) ≠ (0, 3) by decide, ↓reduceIte]
          exact Int.natAbs_of_nonneg (by linarith [htMem.2])
        have hc13 : (fn (1, 3) : ℤ) = t.1 - (ν 0 + ν 3) := by
          simp only [fn, show ((1 : Fin 4), (3 : Fin 4)) ≠ (0, 2) by decide,
            show ((1 : Fin 4), (3 : Fin 4)) ≠ (0, 3) by decide,
            show ((1 : Fin 4), (3 : Fin 4)) ≠ (1, 2) by decide, ↓reduceIte]
          exact Int.natAbs_of_nonneg (by linarith [htMem.1])
        funext k
        rw [hSumR4, hc02, hc03, hc12, hc13]
        match k with
        | ⟨0, _⟩ =>
          change t.1 * rootVec 4 0 2 0 + (ν 0 - t.1) * rootVec 4 0 3 0 +
              (-ν 2 - t.1) * rootVec 4 1 2 0 + (t.1 - (ν 0 + ν 3)) * rootVec 4 1 3 0 = ν 0
          rw [r0.1, r0.2.1, r0.2.2.1, r0.2.2.2]
          ring
        | ⟨1, _⟩ =>
          change t.1 * rootVec 4 0 2 1 + (ν 0 - t.1) * rootVec 4 0 3 1 +
              (-ν 2 - t.1) * rootVec 4 1 2 1 + (t.1 - (ν 0 + ν 3)) * rootVec 4 1 3 1 = ν 1
          rw [r1.1, r1.2.1, r1.2.2.1, r1.2.2.2]
          omega
        | ⟨2, _⟩ =>
          change t.1 * rootVec 4 0 2 2 + (ν 0 - t.1) * rootVec 4 0 3 2 +
              (-ν 2 - t.1) * rootVec 4 1 2 2 + (t.1 - (ν 0 + ν 3)) * rootVec 4 1 3 2 = ν 2
          rw [r2.1, r2.2.1, r2.2.2.1, r2.2.2.2]
          ring
        | ⟨3, _⟩ =>
          change t.1 * rootVec 4 0 2 3 + (ν 0 - t.1) * rootVec 4 0 3 3 +
              (-ν 2 - t.1) * rootVec 4 1 2 3 + (t.1 - (ν 0 + ν 3)) * rootVec 4 1 3 3 = ν 3
          rw [r3.1, r3.2.1, r3.2.2.1, r3.2.2.2]
          ring⟩⟩
    have hBij : Function.Bijective buildTuple := by
      refine ⟨fun t₁ t₂ hEq => ?_, fun ⟨c, hcSupp, hcSum⟩ => ?_⟩
      · have hVal := congrFun (congrArg Subtype.val hEq) (0, 2)
        simp only [buildTuple, ↓reduceIte] at hVal
        have ht10 : 0 ≤ t₁.1 := le_trans (le_max_left 0 _) (Finset.mem_Icc.mp t₁.2).1
        have ht20 : 0 ≤ t₂.1 := le_trans (le_max_left 0 _) (Finset.mem_Icc.mp t₂.2).1
        ext
        have hCast : (Int.natAbs t₁.1 : ℤ) = (Int.natAbs t₂.1 : ℤ) := congrArg Nat.cast hVal
        rw [Int.natAbs_of_nonneg ht10, Int.natAbs_of_nonneg ht20] at hCast
        exact hCast
      · have h0 := congrFun hcSum 0
        have h2 := congrFun hcSum 2
        have h3 := congrFun hcSum 3
        rw [hSumR4] at h0 h2 h3
        rw [r0.1, r0.2.1, r0.2.2.1, r0.2.2.2] at h0
        rw [r2.1, r2.2.1, r2.2.2.1, r2.2.2.2] at h2
        rw [r3.1, r3.2.1, r3.2.2.1, r3.2.2.2] at h3
        have htMem : (c (0, 2) : ℤ) ∈ ivl := by
          rw [Finset.mem_Icc]
          simp only [lo, hi, max_le_iff, le_min_iff]
          omega
        refine ⟨⟨(c (0, 2) : ℤ), htMem⟩, Subtype.ext ?_⟩
        refine ext_four_pairs rfl (buildTuple ⟨(c (0, 2) : ℤ), htMem⟩).2.1 hcSupp ?_ ?_ ?_ ?_
        · simp [buildTuple]
        · dsimp only [buildTuple]
          simp only [show ((0 : Fin 4), (3 : Fin 4)) ≠ (0, 2) by decide, ↓reduceIte]
          omega
        · dsimp only [buildTuple]
          simp only [show ((1 : Fin 4), (2 : Fin 4)) ≠ (0, 2) by decide,
            show ((1 : Fin 4), (2 : Fin 4)) ≠ (0, 3) by decide, ↓reduceIte]
          omega
        · dsimp only [buildTuple]
          simp only [show ((1 : Fin 4), (3 : Fin 4)) ≠ (0, 2) by decide,
            show ((1 : Fin 4), (3 : Fin 4)) ≠ (0, 3) by decide,
            show ((1 : Fin 4), (3 : Fin 4)) ≠ (1, 2) by decide, ↓reduceIte]
          omega
    unfold kostantCount KostantDecomp
    rw [hPairs, ← Nat.card_congr (Equiv.ofBijective buildTuple hBij)]
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    rw [Int.toNat_of_nonneg (by linarith : 0 ≤ hi + 1 - lo)]
    simp only [lo, hi]
    ring
  · suffices hZero : kostantCount 2 2 Λ ν = 0 by simp [hZero]
    rw [kostantCount_eq_zero_iff]
    rintro ⟨⟨c, _, hcSum⟩⟩
    apply hCond
    rw [hPairs] at hcSum
    have h0 := congrFun hcSum 0
    have h1 := congrFun hcSum 1
    have h2 := congrFun hcSum 2
    have h3 := congrFun hcSum 3
    rw [hSumR4] at h0 h1 h2 h3
    rw [r0.1, r0.2.1, r0.2.2.1, r0.2.2.2] at h0
    rw [r1.1, r1.2.1, r1.2.2.1, r1.2.2.2] at h1
    rw [r2.1, r2.2.1, r2.2.2.1, r2.2.2.2] at h2
    rw [r3.1, r3.2.1, r3.2.2.1, r3.2.2.2] at h3
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

/-- Pure-data chamber root configuration bundling `hcParam`, `sepWeight`, and `targetVec`. -/
structure ChamberConfig (p q : ℕ) where
  /-- Doubled Harish-Chandra parameter `2λ` selecting `Δ⁺(𝔭_ℂ)`. -/
  hcParam : Fin (p + q) → ℤ
  /-- Separating linear functional strictly positive on `Δ⁺(𝔭_ℂ)`. -/
  sepWeight : Fin (p + q) → ℤ
  /-- Target Cartan weight vector `ν` decomposed along `Δ⁺(𝔭_ℂ)`. -/
  targetVec : Fin (p + q) → ℤ

/-- Extensionality for `ChamberConfig`. -/
@[scoped ext]
theorem ChamberConfig.ext {p q : ℕ} {A B : ChamberConfig p q}
    (h1 : A.hcParam = B.hcParam) (h2 : A.sepWeight = B.sepWeight)
    (h3 : A.targetVec = B.targetVec) : A = B := by
  cases A
  cases B
  congr

/-- Admissibility predicate for `ChamberConfig`. -/
def IsAdmissibleChamber (p q : ℕ) (C : ChamberConfig p q) : Prop :=
  IsRegularChamber p q C.hcParam ∧
  IsOpenHalfspace (p + q) (noncompactPairs p q C.hcParam) C.sepWeight ∧
  C.targetVec ∈ noncompactCone p q C.hcParam ∧
  0 < dotWeight C.sepWeight C.targetVec

/-- Closed `U(1, 1)` holomorphic chamber configuration with pairwise-distinct coordinates. -/
def u11HoloChamber : ChamberConfig 1 1 where
  hcParam := ![3, -1]
  sepWeight := ![2, -1]
  targetVec := ![2, -2]

/-- Closed `U(2, 1)` holomorphic chamber configuration with pairwise-distinct coordinates. -/
def u21HoloChamber : ChamberConfig 2 1 where
  hcParam := ![6, 2, -2]
  sepWeight := ![3, 2, -1]
  targetVec := ![2, 1, -3]

/-- Closed `U(2, 2)` holomorphic chamber configuration with multi-partition `Q_{2, 2} = 2`. -/
def u22HoloChamber : ChamberConfig 2 2 where
  hcParam := ![7, 5, 1, -3]
  sepWeight := ![5, 3, 1, -2]
  targetVec := ![2, 3, -1, -4]

/-- Ground evaluation theorem for `u11HoloChamber`. -/
theorem u11HoloChamber_ground :
    kostantCount 1 1 u11HoloChamber.hcParam u11HoloChamber.targetVec = 1 ∧
    dotWeight u11HoloChamber.sepWeight u11HoloChamber.targetVec = 6 ∧
    IsRegularChamber 1 1 u11HoloChamber.hcParam ∧
    IsAdmissibleChamber 1 1 u11HoloChamber := by
  have hCount : kostantCount 1 1 u11HoloChamber.hcParam u11HoloChamber.targetVec = 1 := by
    rw [kostantCount_u11_holo]
    all_goals decide
  have hCone : u11HoloChamber.targetVec ∈ noncompactCone 1 1 u11HoloChamber.hcParam :=
    (kostantCount_pos_iff 1 1 _ _).mp (by omega)
  have hPairs : noncompactPairs 1 1 u11HoloChamber.hcParam = {(0, 1)} := by decide
  have hReg : IsRegularChamber 1 1 u11HoloChamber.hcParam := by
    unfold IsRegularChamber
    decide
  have hHalf : IsOpenHalfspace 2 (noncompactPairs 1 1 u11HoloChamber.hcParam)
      u11HoloChamber.sepWeight := by
    rw [hPairs]
    intro ij hij
    rw [mem_singleton] at hij
    subst hij
    decide
  exact ⟨hCount, by decide, hReg, ⟨hReg, hHalf, hCone, by decide⟩⟩

/-- Ground evaluation theorem for `u21HoloChamber`. -/
theorem u21HoloChamber_ground :
    kostantCount 2 1 u21HoloChamber.hcParam u21HoloChamber.targetVec = 1 ∧
    dotWeight u21HoloChamber.sepWeight u21HoloChamber.targetVec = 11 ∧
    IsNoncompactPair 2 1 (0, 2) ∧
    IsAdmissibleChamber 2 1 u21HoloChamber := by
  have hCount : kostantCount 2 1 u21HoloChamber.hcParam u21HoloChamber.targetVec = 1 := by
    rw [kostantCount_u21_holo]
    all_goals decide
  have hCone : u21HoloChamber.targetVec ∈ noncompactCone 2 1 u21HoloChamber.hcParam :=
    (kostantCount_pos_iff 2 1 _ _).mp (by omega)
  have hPairs : noncompactPairs 2 1 u21HoloChamber.hcParam = {(0, 2), (1, 2)} := by decide
  have hReg : IsRegularChamber 2 1 u21HoloChamber.hcParam := by
    unfold IsRegularChamber
    decide
  have hHalf : IsOpenHalfspace 3 (noncompactPairs 2 1 u21HoloChamber.hcParam)
      u21HoloChamber.sepWeight := by
    rw [hPairs]
    intro ij hij
    simp only [mem_insert, mem_singleton] at hij
    rcases hij with rfl | rfl
    all_goals decide
  exact ⟨hCount, by decide, by decide, ⟨hReg, hHalf, hCone, by decide⟩⟩

/-- Ground evaluation theorem for `u22HoloChamber` proving `Q_{2, 2}(![2, 3, -1, -4]) = 2`. -/
theorem u22HoloChamber_ground :
    kostantCount 2 2 u22HoloChamber.hcParam u22HoloChamber.targetVec = 2 ∧
    dotWeight u22HoloChamber.sepWeight u22HoloChamber.targetVec = 26 ∧
    IsAdmissibleChamber 2 2 u22HoloChamber := by
  have hCast : (kostantCount 2 2 u22HoloChamber.hcParam u22HoloChamber.targetVec : ℤ) = 2 := by
    rw [kostantCount_u22_holo]
    all_goals decide
  have hCount : kostantCount 2 2 u22HoloChamber.hcParam u22HoloChamber.targetVec = 2 := by
    exact_mod_cast hCast
  have hCone : u22HoloChamber.targetVec ∈ noncompactCone 2 2 u22HoloChamber.hcParam :=
    (kostantCount_pos_iff 2 2 _ _).mp (by omega)
  have hPairs : noncompactPairs 2 2 u22HoloChamber.hcParam =
      {(0, 2), (0, 3), (1, 2), (1, 3)} := by decide
  have hReg : IsRegularChamber 2 2 u22HoloChamber.hcParam := by
    unfold IsRegularChamber
    decide
  have hHalf : IsOpenHalfspace 4 (noncompactPairs 2 2 u22HoloChamber.hcParam)
      u22HoloChamber.sepWeight := by
    rw [hPairs]
    intro ij hij
    simp only [mem_insert, mem_singleton] at hij
    rcases hij with rfl | rfl | rfl | rfl
    all_goals decide
  exact ⟨hCount, by decide, ⟨hReg, hHalf, hCone, by decide⟩⟩

/-- Sharpness of the open half-space hypothesis: when `R = {(0, 1), (1, 0)}` contains both
opposite noncompact roots `±(e_0 - e_1)` of `U(1, 1)`, no linear functional `ℓ` makes `R`
lie in an open half-space, and `SubsetDecomp 2 R 0` is infinite. -/
theorem infinite_opposite_fiber :
    (∀ ℓ : Fin 2 → ℤ, ¬ IsOpenHalfspace 2 {(0, 1), (1, 0)} ℓ) ∧
    Infinite (SubsetDecomp 2 {(0, 1), (1, 0)} 0) := by
  refine ⟨fun ℓ hHalf => ?_, ?_⟩
  · have h01 := hHalf (0, 1) (by simp)
    have h10 := hHalf (1, 0) (by simp)
    rw [dotWeight_rootVec] at h01 h10
    dsimp at h01 h10
    omega
  · have hNePair : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
    let ray : ℕ → SubsetDecomp 2 {(0, 1), (1, 0)} 0 := fun m =>
      ⟨fun ij => if ij = (0, 1) ∨ ij = (1, 0) then m else 0,
       ⟨fun ij hij => by simp [show ij ≠ (0, 1) from fun h => hij (by simp [h]),
         show ij ≠ (1, 0) from fun h => hij (by simp [h])], by
         funext k
         rw [subsetRootSum_apply, sum_pair hNePair]
         simp only [true_or, or_true, ↓reduceIte]
         match k with
         | ⟨0, _⟩ =>
           change (m : ℤ) * rootVec 2 0 1 0 + (m : ℤ) * rootVec 2 1 0 0 = 0
           rw [show rootVec 2 0 1 0 = 1 by decide, show rootVec 2 1 0 0 = -1 by decide]
           ring
         | ⟨1, _⟩ =>
           change (m : ℤ) * rootVec 2 0 1 1 + (m : ℤ) * rootVec 2 1 0 1 = 0
           rw [show rootVec 2 0 1 1 = -1 by decide, show rootVec 2 1 0 1 = 1 by decide]
           ring⟩⟩
    refine Infinite.of_injective ray fun m₁ m₂ hEq => ?_
    simpa [ray] using congrFun (congrArg Subtype.val hEq) (0, 1)

end RepresentationTheory.RealReductive.KostantPartitionSum
