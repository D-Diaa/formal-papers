module

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.Matroid.Truncation

/-!
# Matroid Tangles, Tangle Matroids, Truncation, Breadth, and Minor Generation

This module develops Robertson–Seymour matroid tangles on canonical `Matroid α` carriers:

1. **Matroid Tangles (`Matroid.IsTangle`)**: tangles of order `k ≥ 2` defined via axioms (T1)–(T4),
   together with basic closure properties (`empty_mem`, `singleton_mem`, `subset_mem`,
   `union_mem_of_tutteConn_lt`).
2. **Tangle Matroids and Truncation (`Matroid.tangleRank`, `Matroid.tangleMatroid`,
   `Matroid.tangleTrunc`)**: the submodular rank construction of the tangle matroid `M_T`, its rank
   and ambient-rank formulas, order-`i` tangle truncation `T_i`, and the truncation identity
   `M_{T_i} = (M_T).truncation (i - 1)`.
3. **Tangle Breadth, Minor Generation, and Equivalence Transport (`Matroid.tangleBreadth`,
   `Matroid.GeneratesTangle`)**: breadth as maximum spanning uniform restriction size
   (`(M_T).maxUniformWitnessCard (k - 1)`), minor rank comparison and breadth upper bounds, and
   `mapEquiv` transport for tangles, truncations, tangle matroids, breadth, and generation.
4. **Nonspanning Tangles (`Matroid.nonspanningTangle`)**: the no-three-cover criterion,
   `M_T = M`, truncated breadth formulas, uniqueness of order-`(r + 1)` tangles, and the
   large-witness criterion.

## Main declarations

- Tangles and tangle matroids: `Matroid.IsTangle`, `Matroid.isTangle_def`, `Matroid.isTangle_iff`,
  `Matroid.tangleRank`, `Matroid.tangleRank_def`, `Matroid.IsTangle.isMatroidRankOn_tangleRank`,
  `Matroid.tangleMatroid`, `Matroid.tangleMatroid_ground`, `Matroid.tangleMatroid_rk_eq`,
  `Matroid.tangleMatroid_rank_eq`, `Matroid.tangleTrunc`, `Matroid.tangleTrunc_def`,
  `Matroid.IsTangle.tangleTrunc`, `Matroid.tangleMatroid_tangleTrunc`, `Matroid.tangleBreadth`,
  `Matroid.tangleBreadth_def`, `Matroid.tangleBreadth_eq_sSup_isSpanningUniformRestriction`,
  `Matroid.GeneratesTangle`, `Matroid.generatesTangle_def`, `Matroid.generatesTangle_iff`.
- Rank comparison and minor breadth bounds: `Matroid.IsTangle.mem_of_rk_le`,
  `Matroid.IsTangle.tangleMatroid_rk_le_min`, `Matroid.IsTangle.sub_one_le_rank`,
  `Matroid.IsMinor.rk_le`, `Matroid.IsMinor.isUniformWitness_of_tangleMatroid`,
  `Matroid.IsMinor.tangleBreadth_le_maxUniformWitnessCard`.
- Equivalence transport: `Matroid.mapEquiv_tutteConn_eq`, `Matroid.mapEquiv_isTangle`,
  `Matroid.mapEquiv_isTangle_iff`, `Matroid.mapEquiv_tangleTrunc_eq`,
  `Matroid.mapEquiv_tangleMatroid_eq`, `Matroid.mapEquiv_tangleBreadth_eq`,
  `Matroid.mapEquiv_generatesTangle_iff`.
- Nonspanning tangles and witnesses: `Matroid.nonspanningTangle`, `Matroid.nonspanningTangle_def`,
  `Matroid.isTangle_nonspanningTangle_of_no_three_cover`, `Matroid.tangleMatroid_nonspanningTangle`,
  `Matroid.tangleBreadth_tangleTrunc_nonspanningTangle`, `Matroid.eq_nonspanningTangle_of_isTangle`,
  `Matroid.isTangle_nonspanningTangle_of_large_witness`,
  `Matroid.unif_three_seven_isTangle_nonspanningTangle`, `Matroid.exists_not_isTangle`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Matroid Tangles and Tangle Matroids -/

section Tangle

variable {α β : Type*} {M N : Matroid α} {T S : Set (Set α)} {A B C X W : Set α}
  {k i : ℕ} {e : α}

/-- A collection `T : Set (Set α)` is a *matroid tangle of order `k ≥ 2`* in `M`
(Robertson–Seymour 1991) if `T ⊆ 𝒫(M.E)` satisfies:
- (T1) `M.tutteConn A < k - 1` for every `A ∈ T`;
- (T2) for every `A ⊆ M.E` with `M.tutteConn A < k - 1`, either `A ∈ T` or `M.E \ A ∈ T`;
- (T3) for every `A, B, C ∈ T`, `A ∪ B ∪ C ≠ M.E`;
- (T4) for every `e ∈ M.E`, `M.E \ {e} ∉ T`. -/
def IsTangle (M : Matroid α) (k : ℕ) (T : Set (Set α)) : Prop :=
  2 ≤ k ∧
  (∀ ⦃A : Set α⦄, A ∈ T → A ⊆ M.E) ∧
  (∀ ⦃A : Set α⦄, A ∈ T → M.tutteConn A < k - 1) ∧
  (∀ ⦃A : Set α⦄, A ⊆ M.E → M.tutteConn A < k - 1 → A ∈ T ∨ M.E \ A ∈ T) ∧
  (∀ ⦃A B C : Set α⦄, A ∈ T → B ∈ T → C ∈ T → A ∪ B ∪ C ≠ M.E) ∧
  (∀ ⦃e : α⦄, e ∈ M.E → M.E \ {e} ∉ T)

/-- Unfolded definition of `Matroid.IsTangle`. -/
lemma isTangle_def (M : Matroid α) (k : ℕ) (T : Set (Set α)) :
    M.IsTangle k T ↔
      2 ≤ k ∧
      (∀ ⦃A : Set α⦄, A ∈ T → A ⊆ M.E) ∧
      (∀ ⦃A : Set α⦄, A ∈ T → M.tutteConn A < k - 1) ∧
      (∀ ⦃A : Set α⦄, A ⊆ M.E → M.tutteConn A < k - 1 → A ∈ T ∨ M.E \ A ∈ T) ∧
      (∀ ⦃A B C : Set α⦄, A ∈ T → B ∈ T → C ∈ T → A ∪ B ∪ C ≠ M.E) ∧
      (∀ ⦃e : α⦄, e ∈ M.E → M.E \ {e} ∉ T) := Iff.rfl

/-- Characterization of `Matroid.IsTangle`. -/
@[simp, grind =] lemma isTangle_iff :
    M.IsTangle k T ↔
      2 ≤ k ∧
      (∀ ⦃A : Set α⦄, A ∈ T → A ⊆ M.E) ∧
      (∀ ⦃A : Set α⦄, A ∈ T → M.tutteConn A < k - 1) ∧
      (∀ ⦃A : Set α⦄, A ⊆ M.E → M.tutteConn A < k - 1 → A ∈ T ∨ M.E \ A ∈ T) ∧
      (∀ ⦃A B C : Set α⦄, A ∈ T → B ∈ T → C ∈ T → A ∪ B ∪ C ≠ M.E) ∧
      (∀ ⦃e : α⦄, e ∈ M.E → M.E \ {e} ∉ T) := Iff.rfl

/-- Every matroid tangle has order at least `2`. -/
lemma IsTangle.two_le (hT : M.IsTangle k T) : 2 ≤ k := hT.1

/-- Every `T`-small set is a subset of `M.E`. -/
lemma IsTangle.subset_ground (hT : M.IsTangle k T) (hA : A ∈ T) : A ⊆ M.E := hT.2.1 hA

/-- Axiom (T1): every `T`-small set has Tutte connectivity strictly less than `k - 1`. -/
lemma IsTangle.tutteConn_lt (hT : M.IsTangle k T) (hA : A ∈ T) : M.tutteConn A < k - 1 :=
  hT.2.2.1 hA

/-- Axiom (T2): every `A ⊆ M.E` with `M.tutteConn A < k - 1` satisfies
`A ∈ T ∨ M.E \ A ∈ T`. -/
lemma IsTangle.mem_or_compl_mem (hT : M.IsTangle k T) (hAE : A ⊆ M.E)
    (hconn : M.tutteConn A < k - 1) : A ∈ T ∨ M.E \ A ∈ T := hT.2.2.2.1 hAE hconn

/-- Axiom (T3): no three `T`-small sets cover `M.E`. -/
lemma IsTangle.union_ne_ground (hT : M.IsTangle k T) (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) :
    A ∪ B ∪ C ≠ M.E := hT.2.2.2.2.1 hA hB hC

/-- Axiom (T4): no co-singleton `M.E \ {e}` (`e ∈ M.E`) belongs to `T`. -/
lemma IsTangle.compl_singleton_notMem (hT : M.IsTangle k T) (he : e ∈ M.E) :
    M.E \ {e} ∉ T := hT.2.2.2.2.2 he

/-- The full ground set `M.E` is never `T`-small. -/
lemma IsTangle.ground_notMem (hT : M.IsTangle k T) : M.E ∉ T := fun hE ↦
  hT.union_ne_ground hE hE hE (by simp)

/-- A tangle never contains both a set `A` and its ground-set complement `M.E \ A`. -/
lemma IsTangle.compl_notMem_of_mem (hT : M.IsTangle k T) (hA : A ∈ T) : M.E \ A ∉ T :=
  fun hAc ↦
    hT.union_ne_ground hA hA hAc (by rw [union_self, union_sdiff_cancel (hT.subset_ground hA)])

/-- For any `A ⊆ M.E` with `M.tutteConn A < k - 1`, `A ∉ T` if and only if `M.E \ A ∈ T`. -/
lemma IsTangle.notMem_iff_compl_mem (hT : M.IsTangle k T) (hAE : A ⊆ M.E)
    (hconn : M.tutteConn A < k - 1) : A ∉ T ↔ M.E \ A ∈ T :=
  ⟨fun hnot ↦ (hT.mem_or_compl_mem hAE hconn).resolve_left hnot,
    fun hAc hA ↦ hT.compl_notMem_of_mem hA hAc⟩

/-- The empty set `∅` belongs to every matroid tangle `T`. -/
lemma IsTangle.empty_mem (hT : M.IsTangle k T) : ∅ ∈ T := by
  have h2 := hT.two_le
  have hconn : M.tutteConn ∅ < k - 1 := by rw [tutteConn_empty]; omega
  rcases hT.mem_or_compl_mem (empty_subset M.E) hconn with h | h
  · exact h
  · rw [sdiff_empty] at h; exact (hT.ground_notMem h).elim

/-- In a finite-rank matroid, every singleton `{e}` (`e ∈ M.E`) belongs to every tangle of order
`k ≥ 3`. -/
lemma IsTangle.singleton_mem [RankFinite M] (hT : M.IsTangle k T) (hk : 3 ≤ k) (he : e ∈ M.E) :
    {e} ∈ T := by
  have hconn : M.tutteConn {e} < k - 1 := by
    have h1 := M.tutteConn_le_rk {e}
    have h2 : M.rk {e} ≤ 1 := by
      simpa [ncard_singleton] using rk_le_ncard (M := M) (finite_singleton e)
    omega
  exact (hT.mem_or_compl_mem (singleton_subset_iff.mpr he) hconn).resolve_right
    (hT.compl_singleton_notMem he)

/-- Downward closure of a tangle on low-connectivity sets: if `A ∈ T`, `B ⊆ A`, and
`M.tutteConn B < k - 1`, then `B ∈ T`. -/
lemma IsTangle.subset_mem (hT : M.IsTangle k T) (hA : A ∈ T) (hBA : B ⊆ A)
    (hconn : M.tutteConn B < k - 1) : B ∈ T := by
  have hBE : B ⊆ M.E := hBA.trans (hT.subset_ground hA)
  refine (hT.mem_or_compl_mem hBE hconn).resolve_right fun hBc ↦
    hT.union_ne_ground hA hA hBc ?_
  rw [union_self]
  exact Subset.antisymm (union_subset (hT.subset_ground hA) sdiff_subset) fun x hxE ↦
    (em (x ∈ B)).elim (fun hxB ↦ Or.inl (hBA hxB)) fun hxB ↦ Or.inr ⟨hxE, hxB⟩

/-- Union closure of a tangle on low-connectivity sets: if `A ∈ T`, `B ∈ T`, and
`M.tutteConn (A ∪ B) < k - 1`, then `A ∪ B ∈ T`. -/
lemma IsTangle.union_mem_of_tutteConn_lt (hT : M.IsTangle k T) (hA : A ∈ T) (hB : B ∈ T)
    (hconn : M.tutteConn (A ∪ B) < k - 1) : A ∪ B ∈ T := by
  have hABE : A ∪ B ⊆ M.E := union_subset (hT.subset_ground hA) (hT.subset_ground hB)
  exact (hT.mem_or_compl_mem hABE hconn).resolve_right fun hcompl ↦
    hT.union_ne_ground hA hB hcompl (union_sdiff_cancel hABE)

/-- The tangle rank function `r_{M_T}(X) = min ({k - 1} ∪ {λ_M(A) | X ∩ M.E ⊆ A, A ∈ T})`
of a tangle `T` of order `k` in `M`. -/
noncomputable def tangleRank (M : Matroid α) (k : ℕ) (T : Set (Set α)) (X : Set α) : ℕ :=
  sInf ({k - 1} ∪ {n : ℕ | ∃ A ∈ T, X ∩ M.E ⊆ A ∧ M.tutteConn A = n})

/-- Unfolded definition of `Matroid.tangleRank`. -/
lemma tangleRank_def (M : Matroid α) (k : ℕ) (T : Set (Set α)) (X : Set α) :
    M.tangleRank k T X =
      sInf ({k - 1} ∪ {n : ℕ | ∃ A ∈ T, X ∩ M.E ⊆ A ∧ M.tutteConn A = n}) :=
  rfl

private lemma tangleRank_le_sub_one (M : Matroid α) (k : ℕ) (T : Set (Set α)) (X : Set α) :
    M.tangleRank k T X ≤ k - 1 :=
  Nat.sInf_le (Or.inl rfl)

private lemma tangleRank_le_of_mem (hA : A ∈ T) (hXA : X ∩ M.E ⊆ A) :
    M.tangleRank k T X ≤ M.tutteConn A :=
  Nat.sInf_le (Or.inr ⟨A, hA, hXA, rfl⟩)

private lemma tangleRank_cases (M : Matroid α) (k : ℕ) (T : Set (Set α)) (X : Set α) :
    M.tangleRank k T X = k - 1 ∨
      ∃ A ∈ T, X ∩ M.E ⊆ A ∧ M.tutteConn A = M.tangleRank k T X := by
  have hne :
      ({k - 1} ∪ {n : ℕ | ∃ A ∈ T, X ∩ M.E ⊆ A ∧ M.tutteConn A = n}).Nonempty :=
    ⟨k - 1, Or.inl rfl⟩
  have hmem := Nat.sInf_mem hne
  rw [← tangleRank_def] at hmem
  exact hmem.imp id fun ⟨A, hA, hXA, hEq⟩ ↦ ⟨A, hA, hXA, hEq⟩

private lemma tangleRank_mono (M : Matroid α) (k : ℕ) (T : Set (Set α)) {X Y : Set α}
    (hXY : X ⊆ Y) : M.tangleRank k T X ≤ M.tangleRank k T Y := by
  rcases tangleRank_cases M k T Y with hEq | ⟨A, hA, hYA, hEq⟩
  · rw [hEq]; exact tangleRank_le_sub_one M k T X
  · rw [← hEq]; exact tangleRank_le_of_mem hA ((inter_subset_inter_left M.E hXY).trans hYA)

/-- **Tangle Matroid Rank Theorem**: for any tangle `T` of order `k` in a finite-rank matroid `M`,
`M.tangleRank k T` satisfies the matroid rank axioms `IsMatroidRankOn M.E`. -/
theorem IsTangle.isMatroidRankOn_tangleRank [RankFinite M] (hT : M.IsTangle k T) :
    IsMatroidRankOn M.E (M.tangleRank k T) := by
  refine ⟨?_, fun X hX e he ↦ ⟨tangleRank_mono M k T (subset_insert e X), ?_⟩, ?_⟩
  · exact Nat.eq_zero_of_le_zero <|
      (tangleRank_le_of_mem hT.empty_mem (by simp)).trans_eq M.tutteConn_empty
  · by_cases hlt_eq : M.tangleRank k T X = k - 1
    · exact (tangleRank_le_sub_one M k T _).trans (by omega)
    · rcases tangleRank_cases M k T X with hEq | ⟨A, hA, hXA, hEq⟩
      · exact (hlt_eq hEq).elim
      · by_cases heA : e ∈ A
        · have hsub : insert e X ∩ M.E ⊆ A := by
            rw [inter_eq_self_of_subset_left (insert_subset he hX)]
            exact insert_subset heA (inter_eq_self_of_subset_left hX ▸ hXA)
          exact (tangleRank_le_of_mem hA hsub).trans (by omega)
        · have hAE : A ⊆ M.E := hT.subset_ground hA
          have hconn_ins : M.tutteConn (insert e A) ≤ M.tutteConn A + 1 := by
            have h1 := M.tutteConn_add_rank (insert e A)
            have h2 := M.tutteConn_add_rank A
            have h3 := M.rk_insert_le (M.isRkFinite_set A) e
            have h4 : M.rk (M.E \ insert e A) ≤ M.rk (M.E \ A) :=
              M.rk_mono (sdiff_subset_sdiff_right (subset_insert e A))
            omega
          by_cases hlt : M.tutteConn (insert e A) < k - 1
          · have hinsT : insert e A ∈ T := by
              refine (hT.mem_or_compl_mem (insert_subset he hAE) hlt).resolve_right
                fun hcompl ↦ ?_
              have hsubmod := M.tutteConn_inter_add_tutteConn_union_le (insert e A) (M.E \ A)
              have hinter : insert e A ∩ (M.E \ A) = {e} := by
                ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
                refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2.2, ?_⟩
                rintro rfl
                exact ⟨Or.inl rfl, he, heA⟩
              have hunion : insert e A ∪ (M.E \ A) = M.E := by
                ext z; simp only [mem_union, mem_insert_iff, mem_sdiff]
                refine ⟨fun h ↦ ?_, fun hzE ↦ ?_⟩
                · rcases h with (rfl | hzA) | ⟨hzE, _⟩
                  · exact he
                  · exact hAE hzA
                  · exact hzE
                · exact (em (z ∈ A)).elim (fun hzA ↦ Or.inl (Or.inr hzA))
                    (fun hzA ↦ Or.inr ⟨hzE, hzA⟩)
              rw [hinter, hunion, tutteConn_ground, add_zero, tutteConn_compl] at hsubmod
              have he_lt : M.tutteConn {e} < k - 1 := by
                have h1 : M.rk {e} ≤ 1 := by
                  simpa [ncard_singleton] using rk_le_ncard (M := M) (finite_singleton e)
                have h2 := M.tutteConn_le_rk {e}
                have h3 := hT.tutteConn_lt hA
                omega
              have heT : {e} ∈ T :=
                (hT.mem_or_compl_mem (singleton_subset_iff.mpr he) he_lt).resolve_right
                  (hT.compl_singleton_notMem he)
              refine hT.union_ne_ground hA heT hcompl ?_
              ext z; simp only [mem_union, mem_singleton_iff, mem_sdiff, mem_insert_iff]
              refine ⟨fun h ↦ ?_, fun hzE ↦ ?_⟩
              · rcases h with (hzA | rfl) | ⟨hzE, _⟩
                · exact hAE hzA
                · exact he
                · exact hzE
              · exact (em (z = e ∨ z ∈ A)).elim (fun h ↦ Or.inl (h.elim Or.inr Or.inl))
                  (fun h ↦ Or.inr ⟨hzE, h⟩)
            have hsub : insert e X ∩ M.E ⊆ insert e A := by
              rw [inter_eq_self_of_subset_left (insert_subset he hX)]
              exact insert_subset_insert (inter_eq_self_of_subset_left hX ▸ hXA)
            exact (tangleRank_le_of_mem hinsT hsub).trans (by omega)
          · exact (tangleRank_le_sub_one M k T _).trans (by omega)
  · intro X hXE Y hYE
    rcases tangleRank_cases M k T X with hXeq | ⟨A, hA, hXA, hXeq⟩
    · have h1 := tangleRank_le_sub_one M k T (X ∪ Y)
      have h2 := tangleRank_mono M k T (X := X ∩ Y) (Y := Y) inter_subset_right
      omega
    · rcases tangleRank_cases M k T Y with hYeq | ⟨B, hB, hYB, hYeq⟩
      · have h1 := tangleRank_le_sub_one M k T (X ∪ Y)
        have h2 := tangleRank_mono M k T (X := X ∩ Y) (Y := X) inter_subset_left
        omega
      · have hsubmod := M.tutteConn_inter_add_tutteConn_union_le A B
        have hXY_inter : (X ∩ Y) ∩ M.E ⊆ A ∩ B :=
          subset_inter ((inter_subset_inter_left M.E inter_subset_left).trans hXA)
            ((inter_subset_inter_left M.E inter_subset_right).trans hYB)
        have hXY_union : (X ∪ Y) ∩ M.E ⊆ A ∪ B := by
          rw [union_inter_distrib_right]; exact union_subset_union hXA hYB
        by_cases hU : M.tutteConn (A ∪ B) < k - 1
        · have hAB_union : A ∪ B ∈ T := hT.union_mem_of_tutteConn_lt hA hB hU
          by_cases hI : M.tutteConn (A ∩ B) < k - 1
          · have hAB_inter : A ∩ B ∈ T := hT.subset_mem hA inter_subset_left hI
            have h1 := tangleRank_le_of_mem (k := k) hAB_inter hXY_inter
            have h2 := tangleRank_le_of_mem (k := k) hAB_union hXY_union
            omega
          · have h1 := tangleRank_le_sub_one M k T (X ∩ Y)
            have h2 := tangleRank_le_of_mem (k := k) hAB_union hXY_union
            omega
        · have hI : M.tutteConn (A ∩ B) < k - 1 := by
            have h1 := hT.tutteConn_lt hA
            have h2 := hT.tutteConn_lt hB
            omega
          have hAB_inter : A ∩ B ∈ T := hT.subset_mem hA inter_subset_left hI
          have h1 := tangleRank_le_of_mem (k := k) hAB_inter hXY_inter
          have h2 := tangleRank_le_sub_one M k T (X ∪ Y)
          omega

/-- The *tangle matroid* `M_T` associated to a tangle `T` of order `k` in a finite matroid `M`,
constructed from the submodular rank function `M.tangleRank k T` on ground set `M.E`. -/
noncomputable def tangleMatroid (M : Matroid α) [M.Finite] (k : ℕ) (T : Set (Set α))
    (hT : M.IsTangle k T) : Matroid α :=
  ofSubmodularRank M.ground_finite (M.tangleRank k T) hT.isMatroidRankOn_tangleRank

/-- The ground set of `M.tangleMatroid k T hT` is `M.E`. -/
@[simp, grind =] theorem tangleMatroid_ground (M : Matroid α) [M.Finite] (k : ℕ)
    (T : Set (Set α)) (hT : M.IsTangle k T) : (M.tangleMatroid k T hT).E = M.E := rfl

/-- The tangle matroid of a finite matroid is finite. -/
instance instFiniteTangleMatroid (M : Matroid α) [M.Finite] (k : ℕ) (T : Set (Set α))
    (hT : M.IsTangle k T) : (M.tangleMatroid k T hT).Finite :=
  instFiniteOfSubmodularRank M.ground_finite _ _

/-- Subset rank of the tangle matroid on subsets `X ⊆ M.E`. -/
@[simp] theorem tangleMatroid_rk_eq [M.Finite] (hT : M.IsTangle k T) (hX : X ⊆ M.E) :
    (M.tangleMatroid k T hT).rk X = M.tangleRank k T X :=
  ofSubmodularRank_rk_eq hX

/-- Subset rank of the tangle matroid on an arbitrary set `X : Set α`. -/
theorem tangleMatroid_rk_eq' [M.Finite] (hT : M.IsTangle k T) (X : Set α) :
    (M.tangleMatroid k T hT).rk X = M.tangleRank k T X := by
  rw [tangleMatroid, ofSubmodularRank_rk_eq', tangleRank_def, tangleRank_def, inter_assoc,
    inter_self]

/-- The ambient rank of the tangle matroid of an order-`k` tangle is `k - 1`. -/
@[simp] theorem tangleMatroid_rank_eq [M.Finite] (hT : M.IsTangle k T) :
    (M.tangleMatroid k T hT).rank = k - 1 := by
  rw [← rk_ground, tangleMatroid_ground, tangleMatroid_rk_eq hT Subset.rfl]
  rcases tangleRank_cases M k T M.E with hEq | ⟨A, hA, hEA, _⟩
  · exact hEq
  · rw [inter_self] at hEA
    exact (hT.ground_notMem ((Subset.antisymm (hT.subset_ground hA) hEA) ▸ hA)).elim

/-- Every `T`-small superset `A` of `X ∩ M.E` bounds `(M.tangleMatroid k T hT).rk X` from above by
`M.tutteConn A`. -/
lemma tangleMatroid_rk_le_tutteConn [M.Finite] (hT : M.IsTangle k T) (hA : A ∈ T)
    (hXA : X ∩ M.E ⊆ A) : (M.tangleMatroid k T hT).rk X ≤ M.tutteConn A := by
  rw [tangleMatroid_rk_eq' hT X]
  exact tangleRank_le_of_mem hA hXA

/-- Every set has rank at most `k - 1` in `M.tangleMatroid k T hT`. -/
lemma tangleMatroid_rk_le_sub_one [M.Finite] (hT : M.IsTangle k T) (X : Set α) :
    (M.tangleMatroid k T hT).rk X ≤ k - 1 := by
  rw [tangleMatroid_rk_eq' hT X]
  exact tangleRank_le_sub_one M k T X

/-! ### 2. Tangle Truncation, Breadth, and Generation -/

/-- The order-`i` truncation of a tangle `T` in `M`: `{A ∈ T | M.tutteConn A < i - 1}`. -/
def tangleTrunc (M : Matroid α) (i : ℕ) (T : Set (Set α)) : Set (Set α) :=
  {A ∈ T | M.tutteConn A < i - 1}

/-- Unfolded definition of `Matroid.tangleTrunc`. -/
lemma tangleTrunc_def (M : Matroid α) (i : ℕ) (T : Set (Set α)) :
    M.tangleTrunc i T = {A ∈ T | M.tutteConn A < i - 1} := rfl

/-- Membership characterization for `Matroid.tangleTrunc`. -/
@[simp, grind =] lemma mem_tangleTrunc_iff :
    A ∈ M.tangleTrunc i T ↔ A ∈ T ∧ M.tutteConn A < i - 1 := Iff.rfl

/-- For `2 ≤ i ≤ k`, the order-`i` truncation `M.tangleTrunc i T` of an order-`k` tangle `T`
is a tangle of order `i` in `M`. -/
theorem IsTangle.tangleTrunc (hT : M.IsTangle k T) (hi : 2 ≤ i) (hik : i ≤ k) :
    M.IsTangle i (M.tangleTrunc i T) := by
  refine ⟨hi, fun _ hA ↦ hT.subset_ground hA.1, fun _ hA ↦ hA.2, fun A hAE hconn ↦ ?_,
    fun _ _ _ hA hB hC ↦ hT.union_ne_ground hA.1 hB.1 hC.1,
    fun _ he hmem ↦ hT.compl_singleton_notMem he hmem.1⟩
  have hconn_k : M.tutteConn A < k - 1 := lt_of_lt_of_le hconn (Nat.sub_le_sub_right hik 1)
  exact (hT.mem_or_compl_mem hAE hconn_k).imp (fun hA ↦ ⟨hA, hconn⟩)
    (fun hAc ↦ ⟨hAc, by rwa [tutteConn_compl]⟩)

/-- Truncating an order-`k` tangle at its own order `k` recovers `T`. -/
lemma tangleTrunc_self (hT : M.IsTangle k T) : M.tangleTrunc k T = T :=
  Set.ext fun _ ↦ ⟨And.left, fun hA ↦ ⟨hA, hT.tutteConn_lt hA⟩⟩

/-- **Tangle Truncation Identity**: for any tangle `T` of order `k` in a finite matroid `M` and
any `2 ≤ i ≤ k`, the tangle matroid of the order-`i` truncation equals the rank-`(i - 1)`
truncation of the tangle matroid: `M_{T_i} = (M_T).truncation (i - 1)`. -/
theorem tangleMatroid_tangleTrunc [M.Finite] (hT : M.IsTangle k T) (hi : 2 ≤ i) (hik : i ≤ k) :
    M.tangleMatroid i (M.tangleTrunc i T) (hT.tangleTrunc hi hik) =
      (M.tangleMatroid k T hT).truncation (i - 1) := by
  have hrk : ∀ X ⊆ M.E,
      (M.tangleMatroid i (M.tangleTrunc i T) (hT.tangleTrunc hi hik)).rk X =
        ((M.tangleMatroid k T hT).truncation (i - 1)).rk X := fun X hXE ↦ by
    rw [tangleMatroid_rk_eq (hT.tangleTrunc hi hik) hXE, truncation_rk_eq,
      tangleMatroid_rk_eq hT hXE]
    refine le_antisymm ?_ ?_
    · refine le_min ?_ (tangleRank_le_sub_one M i _ X)
      rcases tangleRank_cases M k T X with hEq | ⟨A, hA, hXA, hEq⟩
      · exact (tangleRank_le_sub_one M i _ X).trans (by omega)
      · by_cases hlt : M.tutteConn A < i - 1
        · exact (tangleRank_le_of_mem (T := M.tangleTrunc i T) ⟨hA, hlt⟩ hXA).trans (by omega)
        · exact (tangleRank_le_sub_one M i _ X).trans (by omega)
    · rcases tangleRank_cases M i (M.tangleTrunc i T) X with hEq | ⟨A, hA, hXA, hEq⟩
      · exact (min_le_right _ _).trans_eq hEq.symm
      · exact (min_le_left _ _).trans ((tangleRank_le_of_mem hA.1 hXA).trans_eq hEq)
  refine ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ ?_
  have hIfin : I.Finite := M.ground_finite.subset hIE
  rw [indep_iff_eRk_eq_encard_of_finite hIfin, indep_iff_eRk_eq_encard_of_finite hIfin,
    ← cast_rk_eq ((M.tangleMatroid i (M.tangleTrunc i T) _).isRkFinite_set I),
    ← cast_rk_eq (((M.tangleMatroid k T hT).truncation (i - 1)).isRkFinite_set I), hrk I hIE]

/-- The *breadth* of a tangle `T` of order `k` in a finite matroid `M`, defined as the maximum
cardinality of a `(k - 1)`-uniform witness (equivalently, spanning uniform restriction) of the
tangle matroid `M.tangleMatroid k T hT`. -/
noncomputable def tangleBreadth (M : Matroid α) [M.Finite] (k : ℕ) (T : Set (Set α))
    (hT : M.IsTangle k T) : ℕ :=
  (M.tangleMatroid k T hT).maxUniformWitnessCard (k - 1)

/-- Unfolded definition of `Matroid.tangleBreadth`. -/
lemma tangleBreadth_def (M : Matroid α) [M.Finite] (k : ℕ) (T : Set (Set α))
    (hT : M.IsTangle k T) :
    M.tangleBreadth k T hT = (M.tangleMatroid k T hT).maxUniformWitnessCard (k - 1) := rfl

/-- Equivalent spanning-uniform-restriction characterization of `Matroid.tangleBreadth`:
`M.tangleBreadth k T hT` equals the supremum of cardinalities of spanning uniform restrictions of
`M.tangleMatroid k T hT`. -/
theorem tangleBreadth_eq_sSup_isSpanningUniformRestriction [M.Finite] (hT : M.IsTangle k T) :
    M.tangleBreadth k T hT =
      sSup {n : ℕ | ∃ W : Set α, (M.tangleMatroid k T hT).IsSpanningUniformRestriction W ∧
        W.ncard = n} := by
  rw [tangleBreadth_def, maxUniformWitnessCard_def]
  congr 1; ext n
  have hrk : (M.tangleMatroid k T hT).rank = k - 1 := tangleMatroid_rank_eq hT
  have h1 : 1 ≤ k - 1 := by have := hT.two_le; omega
  simp only [mem_ofPred_eq, isSpanningUniformRestriction_iff_isUniformWitness, hrk, h1, true_and]

/-- A tangle `T` of order `k` in `M` *generates* a tangle `S` of order `k` in a minor `N` of `M` if
`N ≤m M`, `M.IsTangle k T`, `N.IsTangle k S`, `{A ∩ N.E | A ∈ T} ⊆ S`, and `S` is the unique
order-`k` tangle in `N` with this containment property. -/
def GeneratesTangle (M N : Matroid α) (k : ℕ) (T S : Set (Set α)) : Prop :=
  N ≤m M ∧ M.IsTangle k T ∧ N.IsTangle k S ∧
    (∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S) ∧
    ∀ ⦃S' : Set (Set α)⦄, N.IsTangle k S' →
      (∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S') → S' = S

/-- Unfolded definition of `Matroid.GeneratesTangle`. -/
lemma generatesTangle_def (M N : Matroid α) (k : ℕ) (T S : Set (Set α)) :
    M.GeneratesTangle N k T S ↔
      N ≤m M ∧ M.IsTangle k T ∧ N.IsTangle k S ∧
        (∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S) ∧
        ∀ ⦃S' : Set (Set α)⦄, N.IsTangle k S' →
          (∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S') → S' = S :=
  Iff.rfl

/-- Characterization of `Matroid.GeneratesTangle`. -/
@[simp, grind =] lemma generatesTangle_iff :
    M.GeneratesTangle N k T S ↔
      N ≤m M ∧ M.IsTangle k T ∧ N.IsTangle k S ∧
        (∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S) ∧
        ∀ ⦃S' : Set (Set α)⦄, N.IsTangle k S' →
          (∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S') → S' = S :=
  Iff.rfl

/-- Projection: if `T` in `M` generates `S` in `N`, then `N ≤m M`. -/
lemma GeneratesTangle.isMinor (h : M.GeneratesTangle N k T S) : N ≤m M := h.1

/-- Projection: if `T` in `M` generates `S` in `N`, then `M.IsTangle k T`. -/
lemma GeneratesTangle.isTangle_left (h : M.GeneratesTangle N k T S) : M.IsTangle k T := h.2.1

/-- Projection: if `T` in `M` generates `S` in `N`, then `N.IsTangle k S`. -/
lemma GeneratesTangle.isTangle_right (h : M.GeneratesTangle N k T S) : N.IsTangle k S := h.2.2.1

/-- Projection: if `T` in `M` generates `S` in `N`, then `A ∈ T` implies `A ∩ N.E ∈ S`. -/
lemma GeneratesTangle.inter_mem (h : M.GeneratesTangle N k T S) (hA : A ∈ T) : A ∩ N.E ∈ S :=
  h.2.2.2.1 hA

/-- Uniqueness projection for `Matroid.GeneratesTangle`. -/
lemma GeneratesTangle.unique (h : M.GeneratesTangle N k T S) {S' : Set (Set α)}
    (hS' : N.IsTangle k S') (hsub : ∀ ⦃A : Set α⦄, A ∈ T → A ∩ N.E ∈ S') : S' = S :=
  h.2.2.2.2 hS' hsub

/-! ### 3. Equivalence Transport for Tangles -/

/-- Tutte connectivity is preserved by `mapEquiv` on finite-rank matroids. -/
theorem mapEquiv_tutteConn_eq [RankFinite M] (f : α ≃ β) (X : Set β) :
    (M.mapEquiv f).tutteConn X = M.tutteConn (f.symm '' X) := by
  have h1 := (M.mapEquiv f).tutteConn_add_rank X
  have h2 := M.tutteConn_add_rank (f.symm '' X)
  have hdiff : f.symm '' ((M.mapEquiv f).E \ X) = M.E \ (f.symm '' X) := by
    rw [mapEquiv_ground_eq, image_sdiff f.symm.injective, Equiv.symm_image_image]
  rw [mapEquiv_rk_eq, mapEquiv_rk_eq, hdiff, mapEquiv_rank_eq] at h1
  omega

/-- Pushing a tangle forward along `mapEquiv f` yields a tangle of the same order. -/
theorem mapEquiv_isTangle [RankFinite M] (f : α ≃ β) (hT : M.IsTangle k T) :
    (M.mapEquiv f).IsTangle k ((Set.image f) '' T) := by
  refine ⟨hT.two_le, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [mapEquiv_ground_eq]
    exact image_mono (hT.subset_ground hA)
  · rintro _ ⟨A, hA, rfl⟩
    rw [mapEquiv_tutteConn_eq, Equiv.symm_image_image]
    exact hT.tutteConn_lt hA
  · intro B hBE hconn
    rw [mapEquiv_tutteConn_eq] at hconn
    have hsub : f.symm '' B ⊆ M.E := by
      rw [mapEquiv_ground_eq] at hBE
      simpa [Equiv.symm_image_image] using image_mono (f := f.symm) hBE
    rcases hT.mem_or_compl_mem hsub hconn with h1 | h2
    · exact Or.inl ⟨f.symm '' B, h1, Equiv.image_symm_image f B⟩
    · refine Or.inr ⟨M.E \ (f.symm '' B), h2, ?_⟩
      rw [mapEquiv_ground_eq, image_sdiff f.injective, Equiv.image_symm_image]
  · rintro _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩ hEq
    rw [← image_union, ← image_union, mapEquiv_ground_eq] at hEq
    exact hT.union_ne_ground hA hB hC (f.injective.image_injective hEq)
  · rintro b hb ⟨A, hA, hEq⟩
    rw [mapEquiv_ground_eq] at hb hEq
    obtain ⟨a, ha, rfl⟩ := hb
    rw [← image_singleton, ← image_sdiff f.injective] at hEq
    exact hT.compl_singleton_notMem ha (f.injective.image_injective hEq ▸ hA)

/-- `IsTangle` transfers across `mapEquiv` in both directions. -/
theorem mapEquiv_isTangle_iff [RankFinite M] (f : α ≃ β) :
    (M.mapEquiv f).IsTangle k ((Set.image f) '' T) ↔ M.IsTangle k T := by
  refine ⟨fun hT' ↦ ?_, mapEquiv_isTangle f⟩
  have h := mapEquiv_isTangle f.symm hT'
  have hT_eq : (Set.image f.symm) '' ((Set.image f) '' T) = T := by
    ext A; simp [Equiv.symm_image_image]
  rwa [mapEquiv_symm_mapEquiv, hT_eq] at h

/-- `mapEquiv` commutes with order-`i` tangle truncation. -/
theorem mapEquiv_tangleTrunc_eq [RankFinite M] (f : α ≃ β) (i : ℕ) (T : Set (Set α)) :
    (M.mapEquiv f).tangleTrunc i ((Set.image f) '' T) =
      (Set.image f) '' (M.tangleTrunc i T) := by
  ext B
  simp only [mem_tangleTrunc_iff, mem_image]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hconn⟩
    rw [mapEquiv_tutteConn_eq, Equiv.symm_image_image] at hconn
    exact ⟨A, ⟨hA, hconn⟩, rfl⟩
  · rintro ⟨A, ⟨hA, hconn⟩, rfl⟩
    refine ⟨⟨A, hA, rfl⟩, ?_⟩
    rwa [mapEquiv_tutteConn_eq, Equiv.symm_image_image]

/-- `mapEquiv` commutes with forming the tangle matroid. -/
theorem mapEquiv_tangleMatroid_eq [M.Finite] (f : α ≃ β)
    (hT : M.IsTangle k T) (hT' : (M.mapEquiv f).IsTangle k ((Set.image f) '' T)) :
    (M.mapEquiv f).tangleMatroid k ((Set.image f) '' T) hT' =
      (M.tangleMatroid k T hT).mapEquiv f := by
  have hrk : ∀ X ⊆ (M.mapEquiv f).E,
      ((M.mapEquiv f).tangleMatroid k _ hT').rk X =
        ((M.tangleMatroid k T hT).mapEquiv f).rk X := fun X hXE ↦ by
    rw [tangleMatroid_rk_eq _ hXE, mapEquiv_rk_eq, tangleMatroid_rk_eq' hT,
      tangleRank_def, tangleRank_def]
    congr 1; congr 1; ext n
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hsub, rfl⟩
      refine ⟨A, hA, ?_, ?_⟩
      · have h1 := image_mono (f := f.symm) hsub
        rwa [image_inter f.symm.injective, mapEquiv_ground_eq,
          Equiv.symm_image_image, Equiv.symm_image_image] at h1
      · rw [mapEquiv_tutteConn_eq, Equiv.symm_image_image]
    · rintro ⟨A, hA, hsub, rfl⟩
      refine ⟨f '' A, ⟨A, hA, rfl⟩, ?_, ?_⟩
      · have h1 := image_mono (f := f) hsub
        rwa [image_inter f.injective, Equiv.image_symm_image, ← mapEquiv_ground_eq] at h1
      · rw [mapEquiv_tutteConn_eq, Equiv.symm_image_image]
  refine ext_indep rfl fun I hIE ↦ ?_
  have hIfin : I.Finite := (M.mapEquiv f).ground_finite.subset hIE
  rw [indep_iff_eRk_eq_encard_of_finite hIfin, indep_iff_eRk_eq_encard_of_finite hIfin,
    ← cast_rk_eq (((M.mapEquiv f).tangleMatroid _ _ _).isRkFinite_set I),
    ← cast_rk_eq (((M.tangleMatroid k T hT).mapEquiv f).isRkFinite_set I), hrk I hIE]

/-- `mapEquiv` preserves tangle breadth. -/
theorem mapEquiv_tangleBreadth_eq [M.Finite] (f : α ≃ β)
    (hT : M.IsTangle k T) (hT' : (M.mapEquiv f).IsTangle k ((Set.image f) '' T)) :
    (M.mapEquiv f).tangleBreadth k ((Set.image f) '' T) hT' = M.tangleBreadth k T hT := by
  rw [tangleBreadth_def, tangleBreadth_def, mapEquiv_tangleMatroid_eq f hT hT',
    mapEquiv_maxUniformWitnessCard_eq]

/-- `GeneratesTangle` transfers across `mapEquiv`. -/
theorem mapEquiv_generatesTangle_iff [RankFinite M] [RankFinite N] (f : α ≃ β) :
    (M.mapEquiv f).GeneratesTangle (N.mapEquiv f) k
      ((Set.image f) '' T) ((Set.image f) '' S) ↔ M.GeneratesTangle N k T S := by
  simp only [generatesTangle_iff, mapEquiv_isMinor_iff, mapEquiv_isTangle_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have himg_eq : ∀ {A : Set α}, (f '' A) ∩ (N.mapEquiv f).E = f '' (A ∩ N.E) := fun {A} ↦ by
    rw [mapEquiv_ground_eq, image_inter f.injective]
  have hmem_iff : ∀ {S₀ : Set (Set α)} {X : Set α},
      f '' X ∈ (Set.image f) '' S₀ ↔ X ∈ S₀ := fun {S₀ X} ↦
    ⟨fun ⟨Y, hY, hEq⟩ ↦ (f.injective.image_injective hEq) ▸ hY, fun hX ↦ ⟨X, hX, rfl⟩⟩
  constructor
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun A hA ↦ hmem_iff.mp (by rw [← himg_eq]; exact hsub ⟨A, hA, rfl⟩),
      fun S' hS' hsub' ↦ ?_⟩
    have hEq := huniq ((mapEquiv_isTangle_iff f).mpr hS') (by
      rintro _ ⟨A, hA, rfl⟩; rw [himg_eq]; exact ⟨A ∩ N.E, hsub' hA, rfl⟩)
    ext X
    rw [← hmem_iff (S₀ := S'), hEq, hmem_iff]
  · rintro ⟨hsub, huniq⟩
    refine ⟨by rintro _ ⟨A, hA, rfl⟩; rw [himg_eq]; exact ⟨A ∩ N.E, hsub hA, rfl⟩,
      fun S' hS' hsub' ↦ ?_⟩
    let S₀ : Set (Set α) := (Set.image f.symm) '' S'
    have hS'_eq : (Set.image f) '' S₀ = S' := by ext B; simp [S₀, Equiv.image_symm_image]
    have hS₀ : N.IsTangle k S₀ := (mapEquiv_isTangle_iff f).mp (hS'_eq.symm ▸ hS')
    have hS₀_eq : S₀ = S := huniq hS₀ fun A hA ↦
      hmem_iff.mp (by rw [hS'_eq, ← himg_eq]; exact hsub' ⟨A, hA, rfl⟩)
    rw [← hS'_eq, hS₀_eq]

/-! ### 4. Rank Comparison and Minor Breadth Bounds -/

/-- Every subset `A ⊆ M.E` of rank at most `k - 2` in a finite matroid `M` belongs to every tangle
`T` of order `k ≥ 3`. -/
theorem IsTangle.mem_of_rk_le [M.Finite] (hT : M.IsTangle k T) (hk : 3 ≤ k)
    (hAE : A ⊆ M.E) (hrk : M.rk A ≤ k - 2) : A ∈ T := by
  have hfin : A.Finite := M.ground_finite.subset hAE
  induction A, hfin using Set.Finite.induction_on with
  | empty => exact hT.empty_mem
  | @insert e B heB _ ih =>
    have hBE : B ⊆ M.E := (subset_insert e B).trans hAE
    have heE : e ∈ M.E := hAE (mem_insert e B)
    have hBT : B ∈ T := ih hBE ((M.rk_mono (subset_insert e B)).trans hrk)
    have heT : {e} ∈ T := hT.singleton_mem hk heE
    have hconn : M.tutteConn (insert e B) < k - 1 := by
      have hle := M.tutteConn_le_rk (insert e B); omega
    exact (hT.mem_or_compl_mem hAE hconn).resolve_right fun hcompl ↦
      hT.union_ne_ground hBT heT hcompl (by
        rw [union_singleton, union_sdiff_cancel hAE])

/-- **Tangle Rank Comparison**: for any tangle `T` of order `k ≥ 3` in a finite matroid `M` and
any `X ⊆ M.E`, `(M.tangleMatroid k T hT).rk X ≤ min (k - 1) (M.rk X)`. -/
theorem IsTangle.tangleMatroid_rk_le_min [M.Finite] (hT : M.IsTangle k T) (hk : 3 ≤ k)
    (hX : X ⊆ M.E) :
    (M.tangleMatroid k T hT).rk X ≤ min (k - 1) (M.rk X) := by
  refine le_min (tangleMatroid_rk_le_sub_one hT X) ?_
  by_cases hr : M.rk X ≤ k - 2
  · have hXT : X ∈ T := hT.mem_of_rk_le hk hX hr
    exact (tangleMatroid_rk_le_tutteConn hT hXT inter_subset_left).trans (M.tutteConn_le_rk X)
  · exact (tangleMatroid_rk_le_sub_one hT X).trans (by omega)

/-- Any finite matroid admitting a tangle of order `k ≥ 3` has rank at least `k - 1`. -/
theorem IsTangle.sub_one_le_rank [M.Finite] (hT : M.IsTangle k T) (hk : 3 ≤ k) :
    k - 1 ≤ M.rank := by
  have h := hT.tangleMatroid_rk_le_min hk Subset.rfl
  rw [show (M.tangleMatroid k T hT).rk M.E = (M.tangleMatroid k T hT).rank by
      rw [← rk_ground, tangleMatroid_ground],
    tangleMatroid_rank_eq hT, rk_ground] at h
  exact h.trans (min_le_right _ _)

/-- Taking a minor of a finite-rank matroid never increases the natural-number rank of a set `X`:
if `N ≤m M`, then `N.rk X ≤ M.rk X`. -/
theorem IsMinor.rk_le [RankFinite M] (hNM : N ≤m M) (X : Set α) : N.rk X ≤ M.rk X := by
  obtain ⟨K, D, -, -, -, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  rw [delete_rk_eq]
  have hcon := M.contract_rk_add_rk_eq K (X \ D)
  have hsub := M.rk_submod (X \ D) K
  have hmono : M.rk (X \ D) ≤ M.rk X := M.rk_mono sdiff_subset
  omega

/-- If `N ≤m M` and `S` is a tangle of order `s + 1 ≥ 3` in `N`, then every spanning uniform
restriction (or `s`-uniform witness) of `N_S` is an `s`-uniform witness in `M ↾ N.E`. -/
theorem IsMinor.isUniformWitness_of_tangleMatroid [M.Finite] [N.Finite] (hNM : N ≤m M) {s : ℕ}
    (hs : 2 ≤ s) (hS : N.IsTangle (s + 1) S)
    (hW : (N.tangleMatroid (s + 1) S hS).IsUniformWitness s W) :
    (M ↾ N.E).IsUniformWitness s W := by
  refine ⟨hW.subset_ground, hW.le_encard, fun X hXW hXcard ↦ ?_⟩
  have hXfin : X.Finite := finite_of_encard_le_coe hXcard
  have hXN : X ⊆ N.E := hXW.trans hW.subset_ground
  have hXindS : (N.tangleMatroid (s + 1) S hS).Indep X := hW.indep_of_subset hXW hXcard
  have h1 : X.ncard = (N.tangleMatroid (s + 1) S hS).rk X := hXindS.rk_eq_ncard.symm
  have h2 : (N.tangleMatroid (s + 1) S hS).rk X ≤ N.rk X :=
    (hS.tangleMatroid_rk_le_min (by omega) hXN).trans (min_le_right _ _)
  have h3 : N.rk X ≤ M.rk X := hNM.rk_le X
  have h4 : M.rk X ≤ X.ncard := rk_le_ncard hXfin
  have hEq : M.rk X = X.ncard := by omega
  have hXindM : M.Indep X := by
    rw [indep_iff_eRk_eq_encard_of_finite hXfin, ← cast_rk_eq (M.isRkFinite_of_finite hXfin),
      ← hXfin.cast_ncard_eq, hEq]
  exact restrict_indep_iff.mpr ⟨hXindM, hXN⟩

/-- **Minor Breadth Bound**: if `N ≤m M` and `S` is a tangle of order `s + 1 ≥ 3` in `N`, then
`N.tangleBreadth (s + 1) S hS ≤ (M ↾ N.E).maxUniformWitnessCard s`. -/
theorem IsMinor.tangleBreadth_le_maxUniformWitnessCard [M.Finite] [N.Finite] (hNM : N ≤m M)
    {s : ℕ} (hs : 2 ≤ s) (hS : N.IsTangle (s + 1) S) :
    N.tangleBreadth (s + 1) S hS ≤ (M ↾ N.E).maxUniformWitnessCard s := by
  have _ : (M ↾ N.E).Finite := restrict_finite (M.ground_finite.subset hNM.subset)
  rw [tangleBreadth_def, Nat.add_sub_cancel]
  exact maxUniformWitnessCard_le fun W hW ↦
    le_maxUniformWitnessCard (hNM.isUniformWitness_of_tangleMatroid hs hS hW)

/-! ### 5. Nonspanning Tangles, Uniqueness, and Large-Witness Criterion -/

/-- The family of nonspanning subsets of `M`: `{A ⊆ M.E | M.rk A < M.rank}`. -/
def nonspanningTangle (M : Matroid α) : Set (Set α) :=
  {A : Set α | A ⊆ M.E ∧ M.rk A < M.rank}

/-- Unfolded definition of `Matroid.nonspanningTangle`. -/
lemma nonspanningTangle_def (M : Matroid α) :
    M.nonspanningTangle = {A : Set α | A ⊆ M.E ∧ M.rk A < M.rank} := rfl

/-- Membership characterization for `Matroid.nonspanningTangle`. -/
@[simp, grind =] lemma mem_nonspanningTangle_iff :
    A ∈ M.nonspanningTangle ↔ A ⊆ M.E ∧ M.rk A < M.rank := Iff.rfl

/-- If `M` is a finite-rank matroid with `2 ≤ M.rank`, no three nonspanning sets cover `M.E`, and
no co-singleton `M.E \ {e}` is nonspanning, then `M.nonspanningTangle` is a tangle of order
`M.rank + 1`. -/
theorem isTangle_nonspanningTangle_of_no_three_cover [RankFinite M] (hr : 2 ≤ M.rank)
    (h3 : ∀ A B C, A ∈ M.nonspanningTangle → B ∈ M.nonspanningTangle →
      C ∈ M.nonspanningTangle → A ∪ B ∪ C ≠ M.E)
    (h4 : ∀ e ∈ M.E, M.E \ {e} ∉ M.nonspanningTangle) :
    M.IsTangle (M.rank + 1) M.nonspanningTangle := by
  refine ⟨by omega, fun _ hA ↦ hA.1, fun A hA ↦ ?_, fun A hAE hconn ↦ ?_, h3, h4⟩
  · have h1 := M.tutteConn_le_rk A
    have h2 := hA.2
    omega
  · by_cases hA : A ∈ M.nonspanningTangle
    · exact Or.inl hA
    · right
      refine ⟨sdiff_subset, ?_⟩
      have hAr : M.rk A = M.rank := by
        have hle := M.rk_le_rank A
        rw [mem_nonspanningTangle_iff, not_and_or, not_lt] at hA
        have hge : M.rank ≤ M.rk A := hA.resolve_left (not_not.mpr hAE)
        omega
      have htc := M.tutteConn_add_rank A
      omega

/-- Whenever `M.nonspanningTangle` is a tangle of order `M.rank + 1`, its tangle matroid equals
`M` itself. -/
theorem tangleMatroid_nonspanningTangle [M.Finite]
    (hT : M.IsTangle (M.rank + 1) M.nonspanningTangle) :
    M.tangleMatroid (M.rank + 1) M.nonspanningTangle hT = M := by
  have hrk : ∀ X ⊆ M.E,
      (M.tangleMatroid (M.rank + 1) M.nonspanningTangle hT).rk X = M.rk X := by
    intro X hXE
    rw [tangleMatroid_rk_eq hT hXE]
    have hconn_ns : ∀ A ∈ M.nonspanningTangle, M.tutteConn A = M.rk A := fun A hA ↦ by
      have hcompl_sp : M.rk (M.E \ A) = M.rank := by
        have hle := M.rk_le_rank (M.E \ A)
        by_contra hne
        have hAc : M.E \ A ∈ M.nonspanningTangle := ⟨sdiff_subset, by omega⟩
        exact hT.compl_notMem_of_mem hA hAc
      have htc := M.tutteConn_add_rank A
      omega
    by_cases hX : M.rk X < M.rank
    · have hXT : X ∈ M.nonspanningTangle := ⟨hXE, hX⟩
      refine le_antisymm ?_ ?_
      · exact (tangleRank_le_of_mem hXT inter_subset_left).trans_eq (hconn_ns X hXT)
      · rcases tangleRank_cases M (M.rank + 1) M.nonspanningTangle X with
          hEq | ⟨A, hA, hXA, hEq⟩
        · omega
        · rw [← hEq, hconn_ns A hA]
          rw [inter_eq_self_of_subset_left hXE] at hXA
          exact M.rk_mono hXA
    · have hXr : M.rk X = M.rank := le_antisymm (M.rk_le_rank X) (not_lt.mp hX)
      rcases tangleRank_cases M (M.rank + 1) M.nonspanningTangle X with hEq | ⟨A, hA, hXA, _⟩
      · omega
      · rw [inter_eq_self_of_subset_left hXE] at hXA
        have h1 : M.rank ≤ M.rk A := hXr ▸ M.rk_mono hXA
        have h2 := hA.2
        omega
  refine ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ ?_
  have hIfin : I.Finite := M.ground_finite.subset hIE
  rw [indep_iff_eRk_eq_encard_of_finite hIfin, indep_iff_eRk_eq_encard_of_finite hIfin,
    ← cast_rk_eq ((M.tangleMatroid _ _ _).isRkFinite_set I),
    ← cast_rk_eq (M.isRkFinite_set I), hrk I hIE]

/-- Breadth of order-`i` truncations of the nonspanning tangle: whenever `M.nonspanningTangle` is
a tangle of order `M.rank + 1` in a finite matroid `M` and `2 ≤ i ≤ M.rank + 1`, the breadth of
its order-`i` truncation equals `M.maxUniformWitnessCard (i - 1)`. -/
theorem tangleBreadth_tangleTrunc_nonspanningTangle [M.Finite]
    (hT : M.IsTangle (M.rank + 1) M.nonspanningTangle) (hi : 2 ≤ i) (hir : i ≤ M.rank + 1) :
    M.tangleBreadth i (M.tangleTrunc i M.nonspanningTangle) (hT.tangleTrunc hi hir) =
      M.maxUniformWitnessCard (i - 1) := by
  rw [tangleBreadth_def, tangleMatroid_tangleTrunc hT hi hir,
    tangleMatroid_nonspanningTangle hT, maxUniformWitnessCard_truncation]

/-- **Uniqueness of the Nonspanning Tangle**: if `M` is a finite matroid of rank `r ≥ 2` and `T`
is any tangle of order `r + 1` in `M`, then `T = M.nonspanningTangle`. -/
theorem eq_nonspanningTangle_of_isTangle [M.Finite] (hr : 2 ≤ M.rank)
    (hT : M.IsTangle (M.rank + 1) T) : T = M.nonspanningTangle := by
  ext A
  refine ⟨fun hA ↦ ⟨hT.subset_ground hA, ?_⟩, fun hA ↦ ?_⟩
  · by_contra hge
    have hAr : M.rk A = M.rank := le_antisymm (M.rk_le_rank A) (not_lt.mp hge)
    have hconn := hT.tutteConn_lt hA
    have htc := M.tutteConn_add_rank A
    have hcompl_lt : M.rk (M.E \ A) < M.rank := by omega
    have hAc : M.E \ A ∈ T := hT.mem_of_rk_le (by omega) sdiff_subset (by omega)
    exact hT.compl_notMem_of_mem hA hAc
  · have hlt : M.rk A < M.rank := hA.2
    exact hT.mem_of_rk_le (by omega) hA.1 (by omega)

/-- **Large-Witness Tangle Lemma**: if a finite matroid `M` of rank `r ≥ 3` admits an `r`-uniform
witness `W` with `3 * (r - 1) < W.ncard`, then `M.nonspanningTangle` is a tangle of order `r + 1`
in `M`. -/
theorem isTangle_nonspanningTangle_of_large_witness [M.Finite] (hr : 3 ≤ M.rank)
    (hW : M.IsUniformWitness M.rank W) (hcard : 3 * (M.rank - 1) < W.ncard) :
    M.IsTangle (M.rank + 1) M.nonspanningTangle := by
  have hWfin : W.Finite := M.ground_finite.subset hW.subset_ground
  have hmeet : ∀ A ∈ M.nonspanningTangle, (A ∩ W).ncard ≤ M.rank - 1 := fun A hA ↦ by
    by_contra hgt
    have hge : M.rank ≤ (A ∩ W).ncard := by omega
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hge
    have hIfin : I.Finite := (hWfin.subset inter_subset_right).subset hIsub
    have hIenc : I.encard ≤ (M.rank : ℕ∞) := by rw [← hIfin.cast_ncard_eq, hIcard]
    have hIind : M.Indep I := hW.indep_of_subset (hIsub.trans inter_subset_right) hIenc
    have hIrk : M.rank ≤ M.rk A := by
      rw [← hIcard, ← hIind.rk_eq_ncard]
      exact M.rk_mono (hIsub.trans inter_subset_left)
    have hAlt := hA.2
    omega
  refine isTangle_nonspanningTangle_of_no_three_cover (by omega) (fun A B C hA hB hC hEq ↦ ?_)
    (fun e he hmem ↦ ?_)
  · have h1 := hmeet A hA
    have h2 := hmeet B hB
    have h3 := hmeet C hC
    have hW_eq : (A ∩ W) ∪ (B ∩ W) ∪ (C ∩ W) = W := by
      rw [← union_inter_distrib_right, ← union_inter_distrib_right, hEq,
        inter_eq_self_of_subset_right hW.subset_ground]
    have hle1 := ncard_union_le ((A ∩ W) ∪ (B ∩ W)) (C ∩ W)
    have hle2 := ncard_union_le (A ∩ W) (B ∩ W)
    rw [hW_eq] at hle1
    omega
  · have h1 := hmeet (M.E \ {e}) hmem
    have hsdiff : (M.E \ {e}) ∩ W = W \ {e} := by
      ext z; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨⟨_, hze⟩, hzW⟩ ↦ ⟨hzW, hze⟩,
        fun ⟨hzW, hze⟩ ↦ ⟨⟨hW.subset_ground hzW, hze⟩, hzW⟩⟩
    rw [hsdiff] at h1
    have hle : W.ncard - 1 ≤ (W \ {e}).ncard := by
      by_cases heW : e ∈ W
      · have h := ncard_sdiff_singleton_add_one heW hWfin; omega
      · rw [sdiff_singleton_eq_self heW]; omega
    omega

/-- Non-vacuity witness for `Matroid.IsTangle`: in `unif 3 7` ($U_{3,7}$), `nonspanningTangle` is a
tangle of order `4` with tangle matroid `unif 3 7`. -/
theorem unif_three_seven_isTangle_nonspanningTangle :
    (unif 3 7).IsTangle 4 (unif 3 7).nonspanningTangle := by
  have hr : (unif 3 7).rank = 3 := by simp
  have hW : (unif 3 7).IsUniformWitness (unif 3 7).rank (univ : Set (Fin 7)) := by
    rw [hr]
    refine ⟨Subset.rfl, ?_, fun X _ hX ↦ unif_indep_iff.mpr hX⟩
    simp only [Nat.cast_ofNat, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  have h := isTangle_nonspanningTangle_of_large_witness (M := unif 3 7) (W := univ)
    (by omega) hW (by simp [hr])
  simpa [hr] using h

/-- Non-tautology witness for `Matroid.IsTangle`: on any nontrivial carrier `α`, there exists a
finite matroid `M` admitting no tangle of order `2` (in particular failing `M.IsTangle 2 ∅`). -/
theorem exists_not_isTangle (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Finite ∧ ∀ T, ¬ M.IsTangle 2 T := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hfin : (freeOn ({a, b} : Set α)).Finite := ⟨(finite_singleton b).insert a⟩
  refine ⟨freeOn {a, b}, hfin, fun T hT ↦ ?_⟩
  have hconn : (freeOn {a, b}).tutteConn {a} = 0 := by
    have ha : (freeOn {a, b}).IsColoop a :=
      (isColoop_iff_forall_notMem_isCircuit (mem_insert a {b})).mpr fun _ hC _ ↦
        hC.not_indep (freeOn_indep hC.subset_ground)
    exact ha.isSeparator_singleton.tutteConn_eq_zero
  have haE : ({a} : Set α) ⊆ (freeOn {a, b}).E := singleton_subset_iff.mpr (mem_insert a {b})
  rcases hT.mem_or_compl_mem haE (by omega) with haT | hcomplT
  · have hcompl_eq : (freeOn {a, b}).E \ {b} = {a} := by
      rw [freeOn_ground]; exact pair_sdiff_right hab
    exact hT.compl_singleton_notMem (mem_insert_of_mem a (mem_singleton b)) (hcompl_eq ▸ haT)
  · exact hT.compl_singleton_notMem (mem_insert a {b}) hcomplT

end Tangle

end Matroid
