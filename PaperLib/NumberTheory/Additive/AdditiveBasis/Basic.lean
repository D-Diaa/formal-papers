module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Set.Nat

/-!
# Additive Bases, Basis Order, Finite Stability, and Positive-Interval Counting Bounds

This module develops the foundational theory of additive bases in additive monoids `M` and on `ℕ`,
together with exact basis orders, finite perturbation stability, positive-interval cardinality
bounds for `(A ∩ Set.Icc 1 n).ncard`, and an existence proof of an unstable additive basis of
order `3`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Set.IsAddBasis`: predicate for an additive basis (`∃ h > 0, h • A = Set.univ`).
- `PaperLib.Set.addBasisOrder`: exact basis order `sInf {h | 0 < h ∧ h • A = Set.univ}`
  (defaulting to `0` when `A` is not an additive basis).
- `PaperLib.Set.IsFinitelyStableAddBasis`: finite stability of an additive basis under adjoining
  any finite set `F`.

## Main results

- `PaperLib.Set.isAddBasis_def`, `PaperLib.Set.isAddBasis_iff`, `PaperLib.Set.IsAddBasis.mono`,
  `PaperLib.Set.isAddBasis_univ`, `PaperLib.Set.not_isAddBasis_empty`: basic API for additive
  bases.
- `PaperLib.Set.addBasisOrder_def`, `PaperLib.Set.addBasisOrder_pos`,
  `PaperLib.Set.addBasisOrder_pos_iff`, `PaperLib.Set.addBasisOrder_eq_zero_iff`,
  `PaperLib.Set.addBasisOrder_nsmul_eq_univ`, `PaperLib.Set.addBasisOrder_le`,
  `PaperLib.Set.addBasisOrder_eq_iff`, `PaperLib.Set.addBasisOrder_le_of_subset`,
  `PaperLib.Set.addBasisOrder_univ`, `PaperLib.Set.zero_mem_of_isAddBasis`,
  `PaperLib.Set.nsmul_subset_nsmul_of_zero_mem`: exact basis order characterizations and sumset
  monotonicity.
- `PaperLib.Set.isFinitelyStableAddBasis_def`, `PaperLib.Set.isFinitelyStableAddBasis_iff`,
  `PaperLib.Set.isFinitelyStableAddBasis_iff_finset`,
  `PaperLib.Set.IsFinitelyStableAddBasis.isAddBasis`,
  `PaperLib.Set.IsFinitelyStableAddBasis.union_isAddBasis`,
  `PaperLib.Set.IsFinitelyStableAddBasis.addBasisOrder_union_eq`,
  `PaperLib.Set.isFinitelyStableAddBasis_univ`: finite stability API.
- `PaperLib.Set.ncard_biUnion_inter_Icc_le`, `PaperLib.Set.ncard_add_const_inter_Icc_le`,
  `PaperLib.Set.ncard_add_finset_inter_Icc_le`,
  `PaperLib.Set.ncard_univ_sdiff_singleton_inter_Icc`: positive-interval cardinality bounds for
  `(A ∩ Set.Icc 1 n).ncard` under finite unions, shifts, and finset sums.
- `PaperLib.Set.exists_not_isFinitelyStableAddBasis_of_addBasisOrder_three`: existence of an
  order-`3` additive basis of `ℕ` (witnessed by `{0, 1} ∪ Set.Ici 4`) that is not finitely stable.

## References

- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, `doi:10.1007/978-1-4757-3845-2`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
- A. Stöhr, *Gelöste und ungelöste Fragen über Basen der natürlichen Zahlenreihe. I*, J. Reine
  Angew. Math. **194** (1955), 40–65, `doi:10.1515/crll.1955.194.40`.
- A. Stöhr, *Gelöste und ungelöste Fragen über Basen der natürlichen Zahlenreihe. II*, J. Reine
  Angew. Math. **194** (1955), 111–140, `doi:10.1515/crll.1955.194.111`.
- X.-D. Jia and M. B. Nathanson, *A simple construction of minimal asymptotic bases*, Acta Arith.
  **52** (1989), no. 2, 95–101, `doi:10.4064/aa-52-2-95-101`.

## Tags

additive basis, basis order, finite stability, sumset, counting bound
-/

public section

namespace PaperLib.Set

open scoped Pointwise

/-! ### 1. Additive Bases and Exact Basis Order -/

section AdditiveBasis

variable {M : Type*} [AddMonoid M]

/-- A subset `A : Set M` of an additive monoid `M` is an *additive basis* if `h • A = Set.univ`
for some positive integer `h`. -/
@[expose] def IsAddBasis (A : Set M) : Prop :=
  ∃ h : ℕ, 0 < h ∧ h • A = Set.univ

/-- Definitional equality for `PaperLib.Set.IsAddBasis`. -/
theorem isAddBasis_def (A : Set M) :
    IsAddBasis A = ∃ h : ℕ, 0 < h ∧ h • A = Set.univ :=
  rfl

/-- Pointwise membership characterization of `PaperLib.Set.IsAddBasis`. -/
theorem isAddBasis_iff {A : Set M} :
    IsAddBasis A ↔ ∃ h : ℕ, 0 < h ∧ ∀ x : M, x ∈ h • A := by
  simp only [isAddBasis_def, Set.eq_univ_iff_forall]

/-- Upward monotonicity of `PaperLib.Set.IsAddBasis` under set inclusion. -/
theorem IsAddBasis.mono {A B : Set M} (hAB : A ⊆ B) (hA : IsAddBasis A) : IsAddBasis B := by
  rw [isAddBasis_def] at hA ⊢
  obtain ⟨h, hh, huniv⟩ := hA
  refine ⟨h, hh, Set.eq_univ_of_univ_subset ?_⟩
  rw [← huniv]
  exact Set.nsmul_subset_nsmul_left hAB

/-- The whole monoid `Set.univ` is an additive basis. -/
@[simp]
theorem isAddBasis_univ : IsAddBasis (Set.univ : Set M) :=
  ⟨1, Nat.one_pos, one_nsmul _⟩

/-- The empty set is not an additive basis of any additive monoid `M` (since `0 ∈ Set.univ`). -/
theorem not_isAddBasis_empty : ¬ IsAddBasis (∅ : Set M) := by
  rintro ⟨h, hh, huniv⟩
  rw [Set.nsmul_empty hh.ne'] at huniv
  have h0 : (0 : M) ∈ (∅ : Set M) := huniv ▸ Set.mem_univ (0 : M)
  exact h0

/-- The *basis order* of `A : Set M`, defined as the least positive `h : ℕ` with `h • A = Set.univ`
(defaulting to `0` when `A` is not an additive basis). -/
@[expose] noncomputable def addBasisOrder (A : Set M) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ h • A = Set.univ}

/-- Definitional equality for `PaperLib.Set.addBasisOrder`. -/
theorem addBasisOrder_def (A : Set M) :
    addBasisOrder A = sInf {h : ℕ | 0 < h ∧ h • A = Set.univ} :=
  rfl

private theorem addBasisOrder_mem_of_isAddBasis {A : Set M} (hA : IsAddBasis A) :
    addBasisOrder A ∈ {h : ℕ | 0 < h ∧ h • A = Set.univ} :=
  Nat.sInf_mem hA

/-- The basis order of an additive basis is positive. -/
theorem addBasisOrder_pos {A : Set M} (hA : IsAddBasis A) : 0 < addBasisOrder A :=
  (addBasisOrder_mem_of_isAddBasis hA).1

/-- A subset `A : Set M` is an additive basis if and only if its basis order is positive. -/
theorem addBasisOrder_pos_iff {A : Set M} : 0 < addBasisOrder A ↔ IsAddBasis A := by
  constructor
  · intro hpos
    have hne : {h : ℕ | 0 < h ∧ h • A = Set.univ}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [addBasisOrder_def, hempty] at hpos
    exact hne
  · exact addBasisOrder_pos

/-- The basis order of `A` vanishes if and only if `A` is not an additive basis. -/
theorem addBasisOrder_eq_zero_iff {A : Set M} : addBasisOrder A = 0 ↔ ¬ IsAddBasis A := by
  rw [← addBasisOrder_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- An additive basis spans `Set.univ` at its exact basis order. -/
theorem addBasisOrder_nsmul_eq_univ {A : Set M} (hA : IsAddBasis A) :
    addBasisOrder A • A = Set.univ :=
  (addBasisOrder_mem_of_isAddBasis hA).2

/-- Any positive `h` with `h • A = Set.univ` is an upper bound on `addBasisOrder A`. -/
theorem addBasisOrder_le {A : Set M} {h : ℕ} (hh : 0 < h) (hA : h • A = Set.univ) :
    addBasisOrder A ≤ h :=
  Nat.sInf_le ⟨hh, hA⟩

/-- Characterization of `addBasisOrder A = h` for `0 < h`. -/
theorem addBasisOrder_eq_iff {A : Set M} {h : ℕ} (hh : 0 < h) :
    addBasisOrder A = h ↔ h • A = Set.univ ∧ ∀ k, 0 < k → k • A = Set.univ → h ≤ k := by
  constructor
  · rintro rfl
    have hA : IsAddBasis A := addBasisOrder_pos_iff.mp hh
    exact ⟨addBasisOrder_nsmul_eq_univ hA, fun k hk hAk ↦ addBasisOrder_le hk hAk⟩
  · rintro ⟨hA, hmin⟩
    exact le_antisymm (addBasisOrder_le hh hA)
      (hmin (addBasisOrder A) (addBasisOrder_pos ⟨h, hh, hA⟩)
        (addBasisOrder_nsmul_eq_univ ⟨h, hh, hA⟩))

/-- Enlarging an additive basis cannot increase its basis order. -/
theorem addBasisOrder_le_of_subset {A B : Set M} (hAB : A ⊆ B) (hA : IsAddBasis A) :
    addBasisOrder B ≤ addBasisOrder A := by
  refine addBasisOrder_le (addBasisOrder_pos hA) (Set.eq_univ_of_univ_subset ?_)
  rw [← addBasisOrder_nsmul_eq_univ hA]
  exact Set.nsmul_subset_nsmul_left hAB

/-- The whole monoid `Set.univ` has basis order `1`. -/
@[simp, grind =]
theorem addBasisOrder_univ : addBasisOrder (Set.univ : Set M) = 1 :=
  le_antisymm (addBasisOrder_le Nat.one_pos (one_nsmul _)) (addBasisOrder_pos isAddBasis_univ)

/-- Every additive basis in `ℕ` contains `0`. -/
theorem zero_mem_of_isAddBasis {A : Set ℕ} (hA : IsAddBasis A) : 0 ∈ A := by
  obtain ⟨h, hh, huniv⟩ := hA
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have h0 : (0 : ℕ) ∈ (k + 1) • A := by rw [huniv]; trivial
  rw [succ_nsmul, Set.mem_add] at h0
  obtain ⟨x, _, a, ha, hxa⟩ := h0
  have ha0 : a = 0 := by omega
  simpa [ha0] using ha

/-- If `0 ∈ A`, then iterated pointwise sumsets `m • A` are monotone in `m`. -/
theorem nsmul_subset_nsmul_of_zero_mem {A : Set M} (h0 : 0 ∈ A) {m n : ℕ} (hmn : m ≤ n) :
    m • A ⊆ n • A :=
  Set.nsmul_subset_nsmul_right h0 hmn

end AdditiveBasis

/-! ### 2. Finite Stability of Additive Bases -/

section FiniteStability

variable {M : Type*} [AddMonoid M]

/-- An additive basis `A : Set M` is *finitely stable* if adjoining any finite set `F : Set M`
preserves its exact basis order. -/
@[expose] def IsFinitelyStableAddBasis (A : Set M) : Prop :=
  IsAddBasis A ∧ ∀ F : Set M, F.Finite → addBasisOrder (A ∪ F) = addBasisOrder A

/-- Definitional equality for `PaperLib.Set.IsFinitelyStableAddBasis`. -/
theorem isFinitelyStableAddBasis_def (A : Set M) :
    IsFinitelyStableAddBasis A =
      (IsAddBasis A ∧ ∀ F : Set M, F.Finite → addBasisOrder (A ∪ F) = addBasisOrder A) :=
  rfl

/-- Characterization of `PaperLib.Set.IsFinitelyStableAddBasis`. -/
theorem isFinitelyStableAddBasis_iff {A : Set M} :
    IsFinitelyStableAddBasis A ↔
      IsAddBasis A ∧ ∀ F : Set M, F.Finite → addBasisOrder (A ∪ F) = addBasisOrder A :=
  Iff.rfl

/-- Finset characterization of `PaperLib.Set.IsFinitelyStableAddBasis`. -/
theorem isFinitelyStableAddBasis_iff_finset {A : Set M} :
    IsFinitelyStableAddBasis A ↔
      IsAddBasis A ∧ ∀ F : Finset M, addBasisOrder (A ∪ (F : Set M)) = addBasisOrder A := by
  classical
  constructor
  · rintro ⟨hA, hstab⟩
    exact ⟨hA, fun F ↦ hstab (F : Set M) F.finite_toSet⟩
  · rintro ⟨hA, hstab⟩
    refine ⟨hA, fun F hF ↦ ?_⟩
    simpa [Set.Finite.coe_toFinset hF] using hstab hF.toFinset

/-- Every finitely stable additive basis is an additive basis. -/
theorem IsFinitelyStableAddBasis.isAddBasis {A : Set M} (h : IsFinitelyStableAddBasis A) :
    IsAddBasis A :=
  h.1

/-- Adjoining any set to a finitely stable additive basis yields an additive basis. -/
theorem IsFinitelyStableAddBasis.union_isAddBasis {A : Set M} (h : IsFinitelyStableAddBasis A)
    (F : Set M) : IsAddBasis (A ∪ F) :=
  h.1.mono Set.subset_union_left

/-- Adjoining a finite set to a finitely stable additive basis preserves its basis order. -/
theorem IsFinitelyStableAddBasis.addBasisOrder_union_eq {A : Set M}
    (h : IsFinitelyStableAddBasis A) {F : Set M} (hF : F.Finite) :
    addBasisOrder (A ∪ F) = addBasisOrder A :=
  h.2 F hF

/-- The whole monoid `Set.univ` is a finitely stable additive basis. -/
@[simp]
theorem isFinitelyStableAddBasis_univ : IsFinitelyStableAddBasis (Set.univ : Set M) :=
  ⟨isAddBasis_univ, fun F _ ↦ by rw [Set.univ_union]⟩

end FiniteStability

/-! ### 3. Positive-Interval Cardinality Bounds -/

section PositiveIntervalCount

private lemma finite_inter_Icc (A : Set ℕ) (n : ℕ) : (A ∩ Set.Icc 1 n).Finite :=
  (Set.finite_Icc 1 n).subset Set.inter_subset_right

/-- Subadditivity of `((·) ∩ Set.Icc 1 n).ncard` over finite indexed unions. -/
theorem ncard_biUnion_inter_Icc_le {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) (n : ℕ) :
    ((⋃ i ∈ s, f i) ∩ Set.Icc 1 n).ncard ≤ ∑ i ∈ s, (f i ∩ Set.Icc 1 n).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.union_inter_distrib_right]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Shifting a subset of `ℕ` by a constant `c` increases its cardinality in `[1, n]` by at most `1`
(accounting for the possibility `0 ∈ A`, whose translate `c` may enter `[1, n]`). -/
theorem ncard_add_const_inter_Icc_le (A : Set ℕ) (c n : ℕ) :
    (((fun x ↦ c + x) '' A) ∩ Set.Icc 1 n).ncard ≤ (A ∩ Set.Icc 1 n).ncard + 1 := by
  let S : Set ℕ := insert 0 (A ∩ Set.Icc 1 n)
  have hS_fin : S.Finite := (finite_inter_Icc A n).insert 0
  have hsub : ((fun x ↦ c + x) '' A) ∩ Set.Icc 1 n ⊆ (fun x ↦ c + x) '' S := by
    rintro y ⟨⟨x, hxA, rfl⟩, hy1, hyn⟩
    dsimp only at hy1 hyn
    refine ⟨x, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 ⟨hxA, hxpos, by omega⟩
  have h1 : (((fun x ↦ c + x) '' A) ∩ Set.Icc 1 n).ncard ≤ ((fun x ↦ c + x) '' S).ncard :=
    Set.ncard_le_ncard hsub (hS_fin.image _)
  have h2 : ((fun x ↦ c + x) '' S).ncard ≤ S.ncard := Set.ncard_image_le hS_fin
  have h3 : S.ncard ≤ (A ∩ Set.Icc 1 n).ncard + 1 := Set.ncard_insert_le 0 (A ∩ Set.Icc 1 n)
  exact h1.trans (h2.trans h3)

/-- Adding a finite set `F : Finset ℕ` to `B : Set ℕ` satisfies
`((B + (F : Set ℕ)) ∩ Set.Icc 1 n).ncard ≤ F.card * ((B ∩ Set.Icc 1 n).ncard + 1)`. -/
theorem ncard_add_finset_inter_Icc_le (B : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    ((B + (F : Set ℕ)) ∩ Set.Icc 1 n).ncard ≤ F.card * ((B ∩ Set.Icc 1 n).ncard + 1) := by
  have hEq : B + (F : Set ℕ) = ⋃ c ∈ F, (fun x ↦ c + x) '' B := by
    ext y
    simp only [Set.mem_add, Finset.mem_coe, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      exact ⟨c, hc, b, hb, Nat.add_comm c b⟩
    · rintro ⟨c, hc, b, hb, rfl⟩
      exact ⟨b, hb, c, hc, Nat.add_comm b c⟩
  rw [hEq]
  refine (ncard_biUnion_inter_Icc_le F (fun c ↦ (fun x ↦ c + x) '' B) n).trans ?_
  calc
    ∑ c ∈ F, (((fun x ↦ c + x) '' B) ∩ Set.Icc 1 n).ncard
      ≤ ∑ _c ∈ F, ((B ∩ Set.Icc 1 n).ncard + 1) :=
        Finset.sum_le_sum fun c _ ↦ ncard_add_const_inter_Icc_le B c n
    _ = F.card * ((B ∩ Set.Icc 1 n).ncard + 1) := by simp

/-- Removing a single element `a ∈ [1, n]` from `Set.univ` leaves `n - 1` elements in `[1, n]`. -/
theorem ncard_univ_sdiff_singleton_inter_Icc {a n : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    ((Set.univ \ {a} : Set ℕ) ∩ Set.Icc 1 n).ncard = n - 1 := by
  have hnot : a ∉ (Set.univ \ {a} : Set ℕ) ∩ Set.Icc 1 n := by simp
  have hins : insert a ((Set.univ \ {a} : Set ℕ) ∩ Set.Icc 1 n) = Set.Icc 1 n := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · exact ⟨ha1, han⟩
      · exact h
    · intro h
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr ⟨hxa, h⟩
  have hncard := Set.ncard_insert_of_notMem hnot (finite_inter_Icc _ n)
  rw [hins, Set.ncard_Icc_nat] at hncard
  omega

end PositiveIntervalCount

/-! ### 4. Existence of an Unstable Additive Basis of Order `3` -/

section UnstableBasisExistence

private def unstableOrderThreeBasis : Set ℕ :=
  {0, 1} ∪ Set.Ici 4

private lemma mem_unstableOrderThreeBasis_iff {n : ℕ} :
    n ∈ unstableOrderThreeBasis ↔ n = 0 ∨ n = 1 ∨ 4 ≤ n := by
  simp [unstableOrderThreeBasis, or_assoc]

private lemma two_nsmul_unstableOrderThreeBasis :
    2 • unstableOrderThreeBasis = (Set.univ \ {3} : Set ℕ) := by
  ext x
  simp only [two_nsmul, Set.mem_add, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ h3
    rw [mem_unstableOrderThreeBasis_iff] at ha hb
    omega
  · intro hx3
    rcases le_or_gt 4 x with hx4 | hx4
    · exact ⟨0, mem_unstableOrderThreeBasis_iff.mpr (Or.inl rfl), x,
        mem_unstableOrderThreeBasis_iff.mpr (Or.inr (Or.inr hx4)), zero_add x⟩
    · have hx2 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hx2 with rfl | rfl | rfl
      · exact ⟨0, mem_unstableOrderThreeBasis_iff.mpr (Or.inl rfl),
          0, mem_unstableOrderThreeBasis_iff.mpr (Or.inl rfl), rfl⟩
      · exact ⟨0, mem_unstableOrderThreeBasis_iff.mpr (Or.inl rfl),
          1, mem_unstableOrderThreeBasis_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨1, mem_unstableOrderThreeBasis_iff.mpr (Or.inr (Or.inl rfl)),
          1, mem_unstableOrderThreeBasis_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩

private lemma three_nsmul_unstableOrderThreeBasis :
    3 • unstableOrderThreeBasis = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, Set.mem_add]
  by_cases hx3 : x = 3
  · subst hx3
    refine ⟨2, ?_, 1, mem_unstableOrderThreeBasis_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩
    rw [two_nsmul_unstableOrderThreeBasis]
    simp
  · refine ⟨x, ?_, 0, mem_unstableOrderThreeBasis_iff.mpr (Or.inl rfl), add_zero x⟩
    rw [two_nsmul_unstableOrderThreeBasis]
    simp [hx3]

/-- There exists an additive basis `A : Set ℕ` of exact order `3` that is not finitely stable
(witnessed by `{0, 1} ∪ Set.Ici 4`, whose basis order drops to `2` upon adjoining `{3}`). -/
theorem exists_not_isFinitelyStableAddBasis_of_addBasisOrder_three :
    ∃ A : Set ℕ, IsAddBasis A ∧ addBasisOrder A = 3 ∧ ¬ IsFinitelyStableAddBasis A := by
  refine ⟨unstableOrderThreeBasis, ⟨3, by omega, three_nsmul_unstableOrderThreeBasis⟩, ?_, ?_⟩
  · rw [addBasisOrder_eq_iff (by omega)]
    refine ⟨three_nsmul_unstableOrderThreeBasis, fun k hk hkuniv ↦ ?_⟩
    by_contra hlt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · rw [one_nsmul] at hkuniv
      have h2 : (2 : ℕ) ∈ unstableOrderThreeBasis := by rw [hkuniv]; trivial
      rw [mem_unstableOrderThreeBasis_iff] at h2
      omega
    · have h3 : (3 : ℕ) ∈ 2 • unstableOrderThreeBasis := by rw [hkuniv]; trivial
      rw [two_nsmul_unstableOrderThreeBasis] at h3
      simp at h3
  · intro hstab
    have h2univ : 2 • (unstableOrderThreeBasis ∪ {3}) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      by_cases hx3 : x = 3
      · subst hx3
        rw [two_nsmul, Set.mem_add]
        exact ⟨0, Set.mem_union_left _ (mem_unstableOrderThreeBasis_iff.mpr (Or.inl rfl)),
          3, Set.mem_union_right _ rfl, zero_add 3⟩
      · have hx2 : x ∈ 2 • unstableOrderThreeBasis := by
          rw [two_nsmul_unstableOrderThreeBasis]
          simp [hx3]
        exact Set.nsmul_subset_nsmul_left Set.subset_union_left hx2
    have hle2 : addBasisOrder (unstableOrderThreeBasis ∪ {3}) ≤ 2 :=
      addBasisOrder_le (by omega) h2univ
    have hord3 : addBasisOrder unstableOrderThreeBasis = 3 := by
      rw [addBasisOrder_eq_iff (by omega)]
      refine ⟨three_nsmul_unstableOrderThreeBasis, fun k hk hkuniv ↦ ?_⟩
      by_contra hlt
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · rw [one_nsmul] at hkuniv
        have h2 : (2 : ℕ) ∈ unstableOrderThreeBasis := by rw [hkuniv]; trivial
        rw [mem_unstableOrderThreeBasis_iff] at h2
        omega
      · have h3 : (3 : ℕ) ∈ 2 • unstableOrderThreeBasis := by rw [hkuniv]; trivial
        rw [two_nsmul_unstableOrderThreeBasis] at h3
        simp at h3
    have hord := hstab.addBasisOrder_union_eq (Set.finite_singleton 3)
    omega

end UnstableBasisExistence

end PaperLib.Set
