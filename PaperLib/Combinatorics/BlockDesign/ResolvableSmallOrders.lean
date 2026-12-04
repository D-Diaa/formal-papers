module

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple

/-!
# Small-Order Dichotomies for Resolvable Twofold Triple Systems

Classification (under standard Lean axioms) of simple and multiset resolvable twofold triple systems
$\mathrm{TS}(v, 2)$ across the four smallest multiples of three, `v ∈ {0, 3, 6, 9}`:

- **Order `0`**: empty simple and multiset resolvable $\mathrm{TS}(0, 2)$ on any empty ground type.
- **Order `3`**: every simple $\mathrm{TS}(3, \lambda)$ satisfies `lam ≤ 1` (hence no simple
  $\mathrm{TS}(3, 2)$ exists), whereas `2 • {Finset.univ}` is a multiset-resolvable
  $\mathrm{TS}(3, 2)$ whenever `Fintype.card X = 3`.
- **Order `6`**: `BlockDesign.tsSixTwoBlocks` realizes a simple (non-resolvable) `10`-block
  $\mathrm{TS}(6, 2)$ on `Fin 6`, whereas an intersection double-counting argument rules out every
  multiset-resolvable (and hence every simple resolvable) $\mathrm{TS}(6, 2)$ on any ground type.
- **Order `9`**: combining the affine plane $\mathrm{AG}(2, 3)$ (`BlockDesign.agTwoThreeBlocks`) on
  `Fin 3 × Fin 3` with its disjoint image under `BlockDesign.agTwoThreeDisjointPerm` yields an
  explicit `24`-block simple resolvable $\mathrm{TS}(9, 2)$ (`BlockDesign.tsNineTwoBlocks`).

## Main declarations

- `BlockDesign.isTripleSystem_empty_of_card_eq_zero`, `BlockDesign.exists_isTripleSystem_zero_two`,
  `BlockDesign.exists_isMultisetTripleSystem_zero_two`: order-`0` simple and multiset realizations.
- `BlockDesign.IsTripleSystem.lam_le_one_of_three`, `BlockDesign.not_isTripleSystem_three_two`,
  `BlockDesign.not_exists_isTripleSystem_three_two`,
  `BlockDesign.isMultisetTripleSystem_two_nsmul_singleton_univ`,
  `BlockDesign.isMultisetResolvable_two_nsmul_singleton_univ`,
  `BlockDesign.exists_isMultisetTripleSystem_three_two`: order-`3` simple vs. multiset dichotomy.
- `BlockDesign.tsSixTwoBlocks`, `BlockDesign.isTripleSystem_tsSixTwoBlocks`,
  `BlockDesign.exists_isTripleSystem_six_two`,
  `BlockDesign.not_exists_isMultisetTripleSystem_six_two`,
  `BlockDesign.not_exists_isTripleSystem_six_two_isResolvable`: order-`6` non-resolvable realization
  and resolvability obstruction.
- `BlockDesign.agVertLine`, `BlockDesign.agSlopeLine`, `BlockDesign.agTwoThreeClasses`,
  `BlockDesign.agTwoThreeBlocks`, `BlockDesign.isResolution_agTwoThree`,
  `BlockDesign.isSteinerTriple_agTwoThreeBlocks`, `BlockDesign.isTripleSystem_agTwoThreeBlocks`,
  `BlockDesign.agTwoThreeDisjointPerm`, `BlockDesign.tsNineTwoBlocks`,
  `BlockDesign.isTripleSystem_tsNineTwoBlocks`, `BlockDesign.isResolvable_tsNineTwoBlocks`,
  `BlockDesign.exists_isTripleSystem_nine_two`,
  `BlockDesign.exists_isMultisetTripleSystem_nine_two`,
  `BlockDesign.exists_isTripleSystem_nine_two_fin_nine`,
  `BlockDesign.exists_nontrivial_isTripleSystem_nine_two`: order-`9` Kirkman and twofold
  resolutions.
-/

@[expose] public section

open Finset

namespace BlockDesign

/-! ### Section 1: Small Orders `0`, `3`, and `6` -/

section SmallOrdersZeroThreeSix

variable {X : Type*} [Fintype X]

/-- On an empty ground type (`Fintype.card X = 0`), `∅` is a simple $\mathrm{TS}(0, \lambda)$. -/
theorem isTripleSystem_empty_of_card_eq_zero (hX : Fintype.card X = 0) (lam : ℕ) :
    IsTripleSystem 0 lam (∅ : Finset (Finset X)) := by
  classical
  rw [isTripleSystem_iff]
  refine ⟨hX, fun _ hB ↦ False.elim (notMem_empty _ hB), fun S hS ↦ ?_⟩
  have hle : #S ≤ Fintype.card X := card_le_univ S
  omega

/-- Existence of a simple resolvable $\mathrm{TS}(0, 2)$ whenever `Fintype.card X = 0`. -/
theorem exists_isTripleSystem_zero_two (hX : Fintype.card X = 0) :
    ∃ blocks : Finset (Finset X), IsTripleSystem 0 2 blocks ∧ IsResolvable blocks := by
  classical
  have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
  exact ⟨∅, isTripleSystem_empty_of_card_eq_zero hX 2, {∅}, isResolution_iff.mpr
    ⟨singleton_nonempty _, fun P hP ↦ mem_singleton.mp hP ▸ isParallelClass_empty_of_isEmpty,
      by simp, by simp⟩⟩

/-- Existence of a multiset-resolvable $\mathrm{TS}(0, 2)$ whenever `Fintype.card X = 0`. -/
theorem exists_isMultisetTripleSystem_zero_two (hX : Fintype.card X = 0) :
    ∃ blocks : Multiset (Finset X),
      IsMultisetTripleSystem 0 2 blocks ∧ IsMultisetResolvable blocks := by
  obtain ⟨blocks, hts, hres⟩ := exists_isTripleSystem_zero_two hX
  exact ⟨blocks.val, hts.toMultiset, hres.toMultiset⟩

/-- Every simple triple system $\mathrm{TS}(3, \lambda)$ satisfies `lam ≤ 1`. -/
theorem IsTripleSystem.lam_le_one_of_three {lam : ℕ} {blocks : Finset (Finset X)}
    (h : IsTripleSystem 3 lam blocks) : lam ≤ 1 := by
  classical
  have hmul : 3 * #blocks = lam * (3 : ℕ).choose 2 := h.three_mul_card_blocks
  have hle : #blocks ≤ #((univ : Finset X).powersetCard 3) :=
    card_le_card fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, h.2.1 B hB⟩
  rw [card_powersetCard, card_univ, h.1] at hle
  have hc2 : (3 : ℕ).choose 2 = 3 := by decide
  have hc3 : (3 : ℕ).choose 3 = 1 := by decide
  rw [hc2] at hmul; rw [hc3] at hle; omega

/-- No simple twofold triple system $\mathrm{TS}(3, 2)$ exists on any finite type `X`. -/
theorem not_isTripleSystem_three_two (blocks : Finset (Finset X)) :
    ¬ IsTripleSystem 3 2 blocks := fun h ↦ by have hle := h.lam_le_one_of_three; omega

/-- No simple resolvable twofold triple system $\mathrm{TS}(3, 2)$ exists on any finite type `X`. -/
theorem not_exists_isTripleSystem_three_two :
    ¬ ∃ blocks : Finset (Finset X), IsTripleSystem 3 2 blocks ∧ IsResolvable blocks :=
  fun ⟨blocks, hts, _⟩ ↦ not_isTripleSystem_three_two blocks hts

/-- Whenever `Fintype.card X = 3`, `2 • {Finset.univ}` is a multiset $\mathrm{TS}(3, 2)$. -/
theorem isMultisetTripleSystem_two_nsmul_singleton_univ (hX : Fintype.card X = 3) :
    IsMultisetTripleSystem 3 2 (2 • ({Finset.univ} : Multiset (Finset X))) := by
  classical
  have h1 : IsMultisetTripleSystem 3 1 ({Finset.univ} : Multiset (Finset X)) := by
    rw [isMultisetTripleSystem_iff]
    refine ⟨hX, fun B hB ↦ Multiset.mem_singleton.mp hB ▸ (card_univ.trans hX), fun S _ ↦ ?_⟩
    rw [Multiset.filter_singleton]
    split_ifs with hsub
    · exact Multiset.card_singleton _
    · exact absurd (subset_univ S) hsub
  simpa using h1.nsmul 2

/-- Whenever `Fintype.card X = 3`, `2 • {Finset.univ}` is multiset-resolvable. -/
theorem isMultisetResolvable_two_nsmul_singleton_univ (hX : Fintype.card X = 3) :
    IsMultisetResolvable (2 • ({Finset.univ} : Multiset (Finset X))) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have h1 : IsMultisetResolvable ({Finset.univ} : Multiset (Finset X)) :=
    ⟨{{Finset.univ}}, Multiset.singleton_ne_zero _,
      fun P hP ↦ Multiset.mem_singleton.mp hP ▸ isParallelClass_singleton_univ, by simp⟩
  exact h1.nsmul (by decide)

/-- Existence of a multiset-resolvable $\mathrm{TS}(3, 2)$ whenever `Fintype.card X = 3`. -/
theorem exists_isMultisetTripleSystem_three_two (hX : Fintype.card X = 3) :
    ∃ blocks : Multiset (Finset X),
      IsMultisetTripleSystem 3 2 blocks ∧ IsMultisetResolvable blocks :=
  ⟨2 • {Finset.univ}, isMultisetTripleSystem_two_nsmul_singleton_univ hX,
    isMultisetResolvable_two_nsmul_singleton_univ hX⟩

/-- Explicit `10`-block simple (non-resolvable) twofold triple system $\mathrm{TS}(6, 2)$ on
`Fin 6`. -/
def tsSixTwoBlocks : Finset (Finset (Fin 6)) :=
  {{5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0},
   {0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2}}

/-- Definitional unfolding of `BlockDesign.tsSixTwoBlocks`. -/
lemma tsSixTwoBlocks_def :
    tsSixTwoBlocks =
      {{5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0},
       {0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2}} := rfl

/-- `BlockDesign.tsSixTwoBlocks` consists of `10` distinct blocks. -/
@[simp, grind =]
lemma card_tsSixTwoBlocks : #tsSixTwoBlocks = 10 := by decide

attribute [local instance 2000] Finset.decidableDforallFinset List.decidableBAll in
/-- `BlockDesign.tsSixTwoBlocks` is a simple twofold triple system $\mathrm{TS}(6, 2)$ on `Fin 6`.
-/
theorem isTripleSystem_tsSixTwoBlocks : IsTripleSystem 6 2 tsSixTwoBlocks := by
  rw [isTripleSystem_iff]
  refine ⟨by decide, by decide, fun S hS ↦ ?_⟩
  have hmem : S ∈ (univ : Finset (Fin 6)).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ S, hS⟩
  revert S hmem
  decide

/-- Whenever `Fintype.card X = 6`, a simple (non-resolvable) $\mathrm{TS}(6, 2)$ exists on `X`. -/
theorem exists_isTripleSystem_six_two (hX : Fintype.card X = 6) :
    ∃ blocks : Finset (Finset X), IsTripleSystem 6 2 blocks := by
  let e : Fin 6 ≃ X := (Fintype.equivFinOfCardEq hX).symm
  exact ⟨tsSixTwoBlocks.map e.finsetCongr.toEmbedding, isTripleSystem_tsSixTwoBlocks.map e⟩

private lemma card_inter_add_card_inter_compl_eq [DecidableEq X] (A B : Finset X) :
    #(A ∩ B) + #(A ∩ Bᶜ) = #A := by
  have hd : Disjoint (A ∩ B) (A ∩ Bᶜ) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ mem_compl.mp (mem_inter.mp hx₂).2 (mem_inter.mp hx₁).2
  have hu : (A ∩ B) ∪ (A ∩ Bᶜ) = A := by
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  rw [← card_union_of_disjoint hd, hu]

private lemma exists_compl_of_isParallelClass_six [DecidableEq X] (hX : Fintype.card X = 6)
    {Q : Finset (Finset X)} (hQ : IsParallelClass Q) (h3 : ∀ B ∈ Q, #B = 3) :
    ∃ A : Finset X, #A = 3 ∧ Q = {A, Aᶜ} := by
  have hmul : 6 = 3 * #Q := hX.symm.trans (hQ.card_ground_eq_mul h3)
  obtain ⟨A, C, hAC, rfl⟩ := card_eq_two.mp (by omega : #Q = 2)
  have hA3 : #A = 3 := h3 A (mem_insert_self A {C})
  have hC3 : #C = 3 := h3 C (mem_insert_of_mem (mem_singleton_self C))
  have hdisj : Disjoint A C :=
    hQ.2.1 (mem_insert_self A {C}) (mem_insert_of_mem (mem_singleton_self C)) hAC
  have hsub : C ⊆ Aᶜ := fun _ hx ↦ mem_compl.mpr (disjoint_left.mp hdisj.symm hx)
  have hAc : #(Aᶜ) = 3 := by rw [card_compl, hX, hA3]
  exact ⟨A, hA3, by rw [eq_of_subset_of_card_le hsub (by omega)]⟩

private lemma two_le_filter_of_disjoint_pieces {U : Finset (Finset X)}
    {p : Finset X → Prop} [DecidablePred p] {C₁ C₂ : Finset X} (hdisj : Disjoint C₁ C₂)
    (hC₁ : 2 ≤ #C₁) (hC₂ : 2 ≤ #C₂) (hp₁ : ∀ S : Finset X, S ⊆ C₁ → p S)
    (hp₂ : ∀ S : Finset X, S ⊆ C₂ → p S)
    (hU : U = ((univ : Finset X).powersetCard 2).filter p) : 2 ≤ #U := by
  classical
  obtain ⟨S₁, hS₁sub, hS₁card⟩ := exists_subset_card_eq hC₁
  obtain ⟨S₂, hS₂sub, hS₂card⟩ := exists_subset_card_eq hC₂
  have hne : S₁ ≠ S₂ := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #S₁)
    exact fun heq ↦ disjoint_left.mp hdisj (hS₁sub hx) (hS₂sub (heq ▸ hx))
  have hsub : ({S₁, S₂} : Finset (Finset X)) ⊆ U := by
    rw [hU]
    intro S hS
    rcases mem_insert.mp hS with rfl | hS₂'
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hS₁card⟩, hp₁ S hS₁sub⟩
    · rw [mem_singleton.mp hS₂']
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hS₂card⟩, hp₂ S₂ hS₂sub⟩
  simpa [card_pair hne] using card_le_card hsub

private lemma two_le_card_common_pairs_of_six [DecidableEq X]
    {p : Finset (Finset X) → Finset X → Prop} [∀ Q S, Decidable (p Q S)]
    (hp : ∀ Q S, p Q S ↔ Covers Q S) (hX : Fintype.card X = 6) {A B : Finset X} (hA : #A = 3)
    (hB : #B = 3) :
    2 ≤ #(((univ : Finset X).powersetCard 2).filter (fun S ↦ p {A, Aᶜ} S ∧ p {B, Bᶜ} S)) := by
  have hAc : #(Aᶜ) = 3 := by rw [card_compl, hX, hA]
  have ha1 : #(A ∩ B) + #(A ∩ Bᶜ) = 3 := (card_inter_add_card_inter_compl_eq A B).trans hA
  have ha2 : #(A ∩ B) + #(Aᶜ ∩ B) = 3 := by
    rw [inter_comm Aᶜ B, inter_comm A B]
    exact (card_inter_add_card_inter_compl_eq B A).trans hB
  have ha3 : #(Aᶜ ∩ B) + #(Aᶜ ∩ Bᶜ) = 3 := (card_inter_add_card_inter_compl_eq Aᶜ B).trans hAc
  have hdisj : ∀ D₁ D₂ : Finset X, Disjoint (A ∩ D₁) (Aᶜ ∩ D₂) := fun _ _ ↦
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ mem_compl.mp (mem_inter.mp hx₂).1 (mem_inter.mp hx₁).1
  rcases le_or_gt 2 #(A ∩ B) with hge | hlt
  · refine two_le_filter_of_disjoint_pieces (hdisj B Bᶜ) hge (by omega) ?_ ?_ rfl
    · exact fun S hS ↦ ⟨(hp _ _).mpr ⟨A, mem_insert_self _ _, (subset_inter_iff.mp hS).1⟩,
        (hp _ _).mpr ⟨B, mem_insert_self _ _, (subset_inter_iff.mp hS).2⟩⟩
    · exact fun S hS ↦ ⟨(hp _ _).mpr ⟨Aᶜ, mem_insert_of_mem (mem_singleton_self _),
        (subset_inter_iff.mp hS).1⟩,
        (hp _ _).mpr ⟨Bᶜ, mem_insert_of_mem (mem_singleton_self _), (subset_inter_iff.mp hS).2⟩⟩
  · refine two_le_filter_of_disjoint_pieces (hdisj Bᶜ B) (by omega) (by omega) ?_ ?_ rfl
    · exact fun S hS ↦ ⟨(hp _ _).mpr ⟨A, mem_insert_self _ _, (subset_inter_iff.mp hS).1⟩,
        (hp _ _).mpr ⟨Bᶜ, mem_insert_of_mem (mem_singleton_self _), (subset_inter_iff.mp hS).2⟩⟩
    · exact fun S hS ↦ ⟨(hp _ _).mpr ⟨Aᶜ, mem_insert_of_mem (mem_singleton_self _),
        (subset_inter_iff.mp hS).1⟩,
        (hp _ _).mpr ⟨B, mem_insert_self _ _, (subset_inter_iff.mp hS).2⟩⟩

/-- Standard Lean axioms nonexistence of a multiset-resolvable twofold triple system $\mathrm{TS}(6,
  2)$ on any
finite type `X`. -/
theorem not_exists_isMultisetTripleSystem_six_two :
    ¬ ∃ blocks : Multiset (Finset X),
      IsMultisetTripleSystem 6 2 blocks ∧ IsMultisetResolvable blocks := by
  classical
  rintro ⟨blocks, hts, classes, hres⟩
  have hm := isMultisetTripleSystem_iff.mp hts
  have hX : Fintype.card X = 6 := hm.1
  have hcard_c : classes.card = 5 := hts.card_classes_eq_sub_one_of_two hres (by decide)
  obtain ⟨P, huniv_map⟩ : ∃ P : Fin 5 → Finset (Finset X),
      (univ : Finset (Fin 5)).val.map P = classes := by
    let L := classes.toList
    have hL_coe : (L : Multiset (Finset (Finset X))) = classes := Multiset.coe_toList classes
    have hL_len : L.length = 5 := by rw [← Multiset.coe_card, hL_coe, hcard_c]
    refine ⟨fun i ↦ L[i.1]'(by omega), ?_⟩
    have hfr : (univ : Finset (Fin 5)).val = (List.finRange 5 : Multiset (Fin 5)) := rfl
    have hlist : (List.finRange 5).map (fun i : Fin 5 ↦ L[i.1]'(by omega)) = L :=
      List.ext_getElem (by simp [hL_len]) fun _ _ _ ↦ by simp
    rw [hfr, Multiset.map_coe, hlist, hL_coe]
  have hP_mem (i : Fin 5) : P i ∈ classes :=
    huniv_map ▸ Multiset.mem_map_of_mem P (mem_val.mpr (mem_univ i))
  have hcov_ite (Q : Finset (Finset X)) (hQ : IsParallelClass Q) (S : Finset X)
      (hSne : S.Nonempty) : #(Q.filter (S ⊆ ·)) = if Covers Q S then 1 else 0 := by
    split_ifs with hc
    · rcases hc with ⟨B, hBQ, hSB⟩
      obtain ⟨x, hxS⟩ := hSne
      have hfeq : Q.filter (S ⊆ ·) = {B} := by
        ext A; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hAQ, hSA⟩ ↦ hQ.eq_of_mem hAQ hBQ (hSA hxS) (hSB hxS),
          fun hAB ↦ hAB ▸ ⟨hBQ, hSB⟩⟩
      rw [hfeq, card_singleton]
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun B hBQ hSB ↦ hc ⟨B, hBQ, hSB⟩
  have h_lower : 40 ≤ ∑ p ∈ (univ : Finset (Fin 5)).offDiag,
      #(((univ : Finset X).powersetCard 2).filter
        (fun S ↦ Covers (P p.1) S ∧ Covers (P p.2) S)) := by
    have hp_ge (p : Fin 5 × Fin 5) (_ : p ∈ (univ : Finset (Fin 5)).offDiag) :
        2 ≤ #(((univ : Finset X).powersetCard 2).filter
          (fun S ↦ Covers (P p.1) S ∧ Covers (P p.2) S)) := by
      obtain ⟨A, hA3, hPA⟩ := exists_compl_of_isParallelClass_six hX (hres.2.1 _ (hP_mem p.1))
        (fun B hB ↦ hm.2.1 B (hres.mem_blocks_of_mem (hP_mem p.1) hB))
      obtain ⟨B, hB3, hPB⟩ := exists_compl_of_isParallelClass_six hX (hres.2.1 _ (hP_mem p.2))
        (fun B hB ↦ hm.2.1 B (hres.mem_blocks_of_mem (hP_mem p.2) hB))
      rw [hPA, hPB]
      exact two_le_card_common_pairs_of_six (fun _ _ ↦ Iff.rfl) hX hA3 hB3
    have hOD_card : #((univ : Finset (Fin 5)).offDiag) = 20 := by decide
    calc 40 = ∑ _p ∈ (univ : Finset (Fin 5)).offDiag, 2 := by
          rw [sum_const, hOD_card, smul_eq_mul]
      _ ≤ _ := sum_le_sum hp_ge
  have h_upper : ∑ p ∈ (univ : Finset (Fin 5)).offDiag,
      #(((univ : Finset X).powersetCard 2).filter
        (fun S ↦ Covers (P p.1) S ∧ Covers (P p.2) S)) = 30 := by
    have hswap : ∑ p ∈ (univ : Finset (Fin 5)).offDiag,
        #(((univ : Finset X).powersetCard 2).filter
          (fun S ↦ Covers (P p.1) S ∧ Covers (P p.2) S)) =
        ∑ S ∈ (univ : Finset X).powersetCard 2,
          #(((univ : Finset (Fin 5)).offDiag).filter
            (fun p ↦ Covers (P p.1) S ∧ Covers (P p.2) S)) := by
      simp only [card_filter]; exact sum_comm
    rw [hswap]
    have hS_eq (S : Finset X) (hS : S ∈ (univ : Finset X).powersetCard 2) :
        #(((univ : Finset (Fin 5)).offDiag).filter
          (fun p ↦ Covers (P p.1) S ∧ Covers (P p.2) S)) = 2 := by
      have hS2 : #S = 2 := (mem_powersetCard.mp hS).2
      have hSne : S.Nonempty := card_pos.mp (by omega)
      have hIS_card : #((univ : Finset (Fin 5)).filter (fun i ↦ Covers (P i) S)) = 2 := by
        rw [card_filter]
        have h1 (i : Fin 5) (_ : i ∈ (univ : Finset (Fin 5))) :
            (if Covers (P i) S then 1 else 0) = ((P i).val.filter (S ⊆ ·)).card :=
          (hcov_ite (P i) (hres.2.1 _ (hP_mem i)) S hSne).symm
        rw [sum_congr rfl h1]
        have hbind_S : ((classes.bind Finset.val).filter (S ⊆ ·)).card =
            ∑ i : Fin 5, ((P i).val.filter (S ⊆ ·)).card := by
          rw [Multiset.filter_bind, Multiset.card_bind, ← huniv_map, Multiset.map_map]
          rfl
        exact hbind_S.symm.trans (hres.2.2 ▸ hm.2.2 S hS2)
      have hOD_eq : ((univ : Finset (Fin 5)).offDiag).filter
          (fun p ↦ Covers (P p.1) S ∧ Covers (P p.2) S) =
          ((univ : Finset (Fin 5)).filter (fun i ↦ Covers (P i) S)).offDiag := by
        ext ⟨i, j⟩
        simp only [mem_filter, mem_offDiag, mem_univ, true_and]
        exact ⟨fun ⟨hij, hi, hj⟩ ↦ ⟨hi, hj, hij⟩, fun ⟨hi, hj, hij⟩ ↦ ⟨hij, hi, hj⟩⟩
      rw [hOD_eq, offDiag_card, hIS_card]
    have hP2_card : #((univ : Finset X).powersetCard 2) = 15 := by
      rw [card_powersetCard, card_univ, hX]; decide
    rw [sum_const_nat hS_eq, hP2_card]
  omega

/-- Standard Lean axioms nonexistence of a simple resolvable twofold triple system $\mathrm{TS}(6,
  2)$ on any
finite type `X`. -/
theorem not_exists_isTripleSystem_six_two_isResolvable :
    ¬ ∃ blocks : Finset (Finset X), IsTripleSystem 6 2 blocks ∧ IsResolvable blocks :=
  fun ⟨blocks, hts, hres⟩ ↦
    not_exists_isMultisetTripleSystem_six_two ⟨blocks.val, hts.toMultiset, hres.toMultiset⟩

end SmallOrdersZeroThreeSix

/-! ### Section 2: Order `9` via $\mathrm{AG}(2, 3)$ and an Arc-Complement Permutation -/

section OrderNine

/-- Vertical line `x = c` in the affine plane $\mathrm{AG}(2, 3)$ on `Fin 3 × Fin 3`. -/
def agVertLine (c : Fin 3) : Finset (Fin 3 × Fin 3) :=
  univ.map ⟨fun y ↦ (c, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Definitional unfolding of `BlockDesign.agVertLine`. -/
lemma agVertLine_def (c : Fin 3) :
    agVertLine c = univ.map ⟨fun y ↦ (c, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

/-- Non-vertical line `y = m * x + c` of slope `m` in $\mathrm{AG}(2, 3)$ on `Fin 3 × Fin 3`. -/
def agSlopeLine (m c : Fin 3) : Finset (Fin 3 × Fin 3) :=
  univ.map ⟨fun x ↦ (x, m * x + c), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Definitional unfolding of `BlockDesign.agSlopeLine`. -/
lemma agSlopeLine_def (m c : Fin 3) :
    agSlopeLine m c = univ.map ⟨fun x ↦ (x, m * x + c), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := rfl

/-- A point `p` belongs to `BlockDesign.agVertLine c` iff `p.1 = c`. -/
@[simp, grind =]
lemma mem_agVertLine {c : Fin 3} {p : Fin 3 × Fin 3} : p ∈ agVertLine c ↔ p.1 = c := by
  simp only [agVertLine, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨y, hy⟩ ↦ by cases hy; rfl, fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩⟩

/-- A point `p` belongs to `BlockDesign.agSlopeLine m c` iff `p.2 = m * p.1 + c`. -/
@[simp, grind =]
lemma mem_agSlopeLine {m c : Fin 3} {p : Fin 3 × Fin 3} :
    p ∈ agSlopeLine m c ↔ p.2 = m * p.1 + c := by
  simp only [agSlopeLine, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ by cases hx; rfl, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩

private lemma agVertLine_ne_agSlopeLine (c m d : Fin 3) : agVertLine c ≠ agSlopeLine m d := by
  intro heq
  have h0 : (c, (0 : Fin 3)) ∈ agSlopeLine m d := heq ▸ mem_agVertLine.mpr rfl
  have h1 : (c, (1 : Fin 3)) ∈ agSlopeLine m d := heq ▸ mem_agVertLine.mpr rfl
  rw [mem_agSlopeLine] at h0 h1
  exact (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)

private lemma agSlopeLine_inj {m₁ c₁ m₂ c₂ : Fin 3}
    (heq : agSlopeLine m₁ c₁ = agSlopeLine m₂ c₂) : m₁ = m₂ ∧ c₁ = c₂ := by
  have h0 : ((0 : Fin 3), c₁) ∈ agSlopeLine m₂ c₂ := heq ▸ mem_agSlopeLine.mpr (by simp)
  rw [mem_agSlopeLine, mul_zero, zero_add] at h0
  subst h0
  have h1 : ((1 : Fin 3), m₁ + c₁) ∈ agSlopeLine m₂ c₁ := heq ▸ mem_agSlopeLine.mpr (by simp)
  rw [mem_agSlopeLine, mul_one] at h1
  exact ⟨add_right_cancel h1, rfl⟩

/-- The `4` parallel classes of the affine plane $\mathrm{AG}(2, 3)$ on `Fin 3 × Fin 3`. -/
def agTwoThreeClasses : Finset (Finset (Finset (Fin 3 × Fin 3))) :=
  {univ.image agVertLine, univ.image (agSlopeLine 0),
   univ.image (agSlopeLine 1), univ.image (agSlopeLine 2)}

/-- Definitional unfolding of `BlockDesign.agTwoThreeClasses`. -/
lemma agTwoThreeClasses_def :
    agTwoThreeClasses =
      {univ.image agVertLine, univ.image (agSlopeLine 0),
       univ.image (agSlopeLine 1), univ.image (agSlopeLine 2)} := rfl

/-- The `12` affine lines of $\mathrm{AG}(2, 3)$ on `Fin 3 × Fin 3`. -/
def agTwoThreeBlocks : Finset (Finset (Fin 3 × Fin 3)) := agTwoThreeClasses.biUnion id

/-- Definitional unfolding of `BlockDesign.agTwoThreeBlocks`. -/
lemma agTwoThreeBlocks_def : agTwoThreeBlocks = agTwoThreeClasses.biUnion id := rfl

private lemma mem_agTwoThreeBlocks {B : Finset (Fin 3 × Fin 3)} :
    B ∈ agTwoThreeBlocks ↔
      (∃ c : Fin 3, B = agVertLine c) ∨ ∃ m c : Fin 3, B = agSlopeLine m c := by
  rw [agTwoThreeBlocks_def, agTwoThreeClasses_def, mem_biUnion]
  constructor
  · rintro ⟨P, hP, hBP⟩
    simp only [mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · rcases mem_image.mp hBP with ⟨c, -, rfl⟩; exact Or.inl ⟨c, rfl⟩
    · rcases mem_image.mp hBP with ⟨c, -, rfl⟩; exact Or.inr ⟨0, c, rfl⟩
    · rcases mem_image.mp hBP with ⟨c, -, rfl⟩; exact Or.inr ⟨1, c, rfl⟩
    · rcases mem_image.mp hBP with ⟨c, -, rfl⟩; exact Or.inr ⟨2, c, rfl⟩
  · rintro (⟨c, rfl⟩ | ⟨m, c, rfl⟩)
    · exact ⟨univ.image agVertLine, mem_insert_self _ _, mem_image_of_mem _ (mem_univ c)⟩
    · fin_cases m
      · exact ⟨univ.image (agSlopeLine 0), mem_insert_of_mem (mem_insert_self _ _),
          mem_image_of_mem _ (mem_univ c)⟩
      · exact ⟨univ.image (agSlopeLine 1),
          mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
          mem_image_of_mem _ (mem_univ c)⟩
      · exact ⟨univ.image (agSlopeLine 2),
          mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
          mem_image_of_mem _ (mem_univ c)⟩

private lemma isParallelClass_agVert : IsParallelClass (univ.image agVertLine) := by
  rw [isParallelClass_iff_forall]
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun p ↦ ⟨agVertLine p.1,
    mem_image_of_mem _ (mem_univ _), mem_agVertLine.mpr rfl⟩⟩
  · rcases mem_image.mp hB with ⟨c, -, rfl⟩; exact ⟨(c, 0), mem_agVertLine.mpr rfl⟩
  · rcases mem_image.mp hB₁ with ⟨c₁, -, rfl⟩; rcases mem_image.mp hB₂ with ⟨c₂, -, rfl⟩
    exact disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne (congrArg agVertLine ((mem_agVertLine.mp hp₁).symm.trans (mem_agVertLine.mp hp₂)))

private lemma isParallelClass_agSlope (m : Fin 3) :
    IsParallelClass (univ.image (agSlopeLine m)) := by
  rw [isParallelClass_iff_forall]
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun p ↦ ⟨agSlopeLine m (p.2 - m * p.1),
    mem_image_of_mem _ (mem_univ _), mem_agSlopeLine.mpr (add_sub_cancel _ _).symm⟩⟩
  · rcases mem_image.mp hB with ⟨c, -, rfl⟩; exact ⟨(0, c), mem_agSlopeLine.mpr (by simp)⟩
  · rcases mem_image.mp hB₁ with ⟨c₁, -, rfl⟩; rcases mem_image.mp hB₂ with ⟨c₂, -, rfl⟩
    exact disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne (congrArg (agSlopeLine m) (add_left_cancel
        ((mem_agSlopeLine.mp hp₁).symm.trans (mem_agSlopeLine.mp hp₂))))

/-- `BlockDesign.agTwoThreeClasses` is a resolution of `BlockDesign.agTwoThreeBlocks`. -/
theorem isResolution_agTwoThree : IsResolution agTwoThreeBlocks agTwoThreeClasses := by
  rw [isResolution_iff]
  refine ⟨⟨univ.image agVertLine, by simp [agTwoThreeClasses]⟩, fun P hP ↦ ?_, ?_, rfl⟩
  · simp only [agTwoThreeClasses, mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact isParallelClass_agVert
    · exact isParallelClass_agSlope 0
    · exact isParallelClass_agSlope 1
    · exact isParallelClass_agSlope 2
  · intro P₁ hP₁ P₂ hP₂ hne
    rw [Function.onFun, id_eq, disjoint_left]
    intro B hB₁ hB₂
    simp only [mem_coe, agTwoThreeClasses, mem_insert, mem_singleton] at hP₁ hP₂
    have hslope_disj {m₁ m₂ : Fin 3} (hm : m₁ ≠ m₂)
        (h₁ : B ∈ univ.image (agSlopeLine m₁)) (h₂ : B ∈ univ.image (agSlopeLine m₂)) : False := by
      rcases mem_image.mp h₁ with ⟨c₁, -, rfl⟩; rcases mem_image.mp h₂ with ⟨c₂, -, heq⟩
      exact hm (agSlopeLine_inj heq.symm).1
    have hvert_disj {m : Fin 3} (h₁ : B ∈ univ.image agVertLine)
        (h₂ : B ∈ univ.image (agSlopeLine m)) : False := by
      rcases mem_image.mp h₁ with ⟨c, -, rfl⟩; rcases mem_image.mp h₂ with ⟨d, -, heq⟩
      exact agVertLine_ne_agSlopeLine c m d heq.symm
    rcases hP₁ with rfl | rfl | rfl | rfl <;> rcases hP₂ with rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | exact hvert_disj hB₁ hB₂ | exact hvert_disj hB₂ hB₁ |
        exact hslope_disj (by decide) hB₁ hB₂

/-- `BlockDesign.agTwoThreeBlocks` is resolvable on `Fin 3 × Fin 3`. -/
theorem isResolvable_agTwoThreeBlocks : IsResolvable agTwoThreeBlocks :=
  ⟨agTwoThreeClasses, isResolution_agTwoThree⟩

private lemma fin_three_slope_hit {x₁ y₁ x₂ y₂ : Fin 3} (hx : x₁ ≠ x₂) :
    y₂ = (y₂ - y₁) * (x₂ - x₁) * x₂ + (y₁ - (y₂ - y₁) * (x₂ - x₁) * x₁) := by
  revert x₁ y₁ x₂ y₂ hx; decide

private lemma fin_three_slope_eq {x₁ y₁ x₂ y₂ m' c' : Fin 3} (hx : x₁ ≠ x₂)
    (h₁ : y₁ = m' * x₁ + c') (h₂ : y₂ = m' * x₂ + c') :
    m' = (y₂ - y₁) * (x₂ - x₁) ∧ c' = y₁ - (y₂ - y₁) * (x₂ - x₁) * x₁ := by
  subst h₁; subst h₂; revert x₁ x₂ m' c' hx; decide

/-- The `12` lines `BlockDesign.agTwoThreeBlocks` of $\mathrm{AG}(2, 3)$ form a Steiner triple
design on `Fin 3 × Fin 3`. -/
theorem isSteinerTriple_agTwoThreeBlocks : IsSteinerTriple agTwoThreeBlocks where
  card_eq_three B hB := by
    rcases mem_agTwoThreeBlocks.mp hB with ⟨c, rfl⟩ | ⟨m, c, rfl⟩
    · simp [agVertLine]
    · simp [agSlopeLine]
  existsUnique_block {p q} hpq := by
    rcases eq_or_ne p.1 q.1 with hx | hx
    · have hy : p.2 ≠ q.2 := fun hy ↦ hpq (Prod.ext hx hy)
      refine ⟨agVertLine p.1, ⟨mem_agTwoThreeBlocks.mpr (Or.inl ⟨p.1, rfl⟩),
        mem_agVertLine.mpr rfl, mem_agVertLine.mpr hx.symm⟩, fun B ⟨hB, hpB, hqB⟩ ↦ ?_⟩
      rcases mem_agTwoThreeBlocks.mp hB with ⟨c, rfl⟩ | ⟨m, c, rfl⟩
      · exact congrArg agVertLine (mem_agVertLine.mp hpB).symm
      · rw [mem_agSlopeLine] at hpB hqB
        exact False.elim (hy (hpB.trans (hx ▸ hqB.symm)))
    · let m : Fin 3 := (q.2 - p.2) * (q.1 - p.1)
      let c : Fin 3 := p.2 - m * p.1
      refine ⟨agSlopeLine m c, ⟨mem_agTwoThreeBlocks.mpr (Or.inr ⟨m, c, rfl⟩),
        mem_agSlopeLine.mpr (add_sub_cancel _ _).symm,
        mem_agSlopeLine.mpr (fin_three_slope_hit hx)⟩, fun B ⟨hB, hpB, hqB⟩ ↦ ?_⟩
      rcases mem_agTwoThreeBlocks.mp hB with ⟨d, rfl⟩ | ⟨m', c', rfl⟩
      · exact False.elim (hx ((mem_agVertLine.mp hpB).trans (mem_agVertLine.mp hqB).symm))
      · obtain ⟨hm', hc'⟩ := fin_three_slope_eq hx (mem_agSlopeLine.mp hpB) (mem_agSlopeLine.mp hqB)
        exact congrArg₂ agSlopeLine hm' hc'

/-- `BlockDesign.agTwoThreeBlocks` is a simple $\mathrm{TS}(9, 1)$ on `Fin 3 × Fin 3`. -/
theorem isTripleSystem_agTwoThreeBlocks : IsTripleSystem 9 1 agTwoThreeBlocks :=
  isTripleSystem_one_iff_isSteinerTriple.mpr ⟨isSteinerTriple_agTwoThreeBlocks, by decide⟩

/-- The affine plane $\mathrm{AG}(2, 3)$ on `Fin 3 × Fin 3` has `12` lines. -/
@[simp, grind =]
lemma card_agTwoThreeBlocks : #agTwoThreeBlocks = 12 := by
  rw [isTripleSystem_agTwoThreeBlocks.card_blocks_eq]; decide

/-- Permutation of `Fin 3 × Fin 3` fixing the `4`-arc `{(0, 0), (0, 1), (1, 1), (2, 0)}`, swapping
`(0, 2) ↔ (1, 0)`, and cycling `(1, 2) ↦ (2, 1) ↦ (2, 2) ↦ (1, 2)`. -/
def agTwoThreeDisjointPerm : Equiv.Perm (Fin 3 × Fin 3) :=
  Equiv.swap (0, 2) (1, 0) * (Equiv.swap (1, 2) (2, 2) * Equiv.swap (1, 2) (2, 1))

/-- Definitional unfolding of `BlockDesign.agTwoThreeDisjointPerm`. -/
lemma agTwoThreeDisjointPerm_def :
    agTwoThreeDisjointPerm =
      Equiv.swap (0, 2) (1, 0) * (Equiv.swap (1, 2) (2, 2) * Equiv.swap (1, 2) (2, 1)) := rfl

private lemma sum_agVertLine (c : Fin 3) : ∑ p ∈ agVertLine c, p = (0, 0) := by
  rw [agVertLine, sum_map]; revert c; decide

private lemma sum_agSlopeLine (m c : Fin 3) : ∑ p ∈ agSlopeLine m c, p = (0, 0) := by
  rw [agSlopeLine, sum_map]; revert m c; decide

private lemma sum_map_perm_agVertLine_ne (c : Fin 3) :
    ∑ p ∈ agTwoThreeDisjointPerm.finsetCongr (agVertLine c), p ≠ (0, 0) := by
  rw [Equiv.finsetCongr_apply, agVertLine, map_map, sum_map]
  change ∑ y : Fin 3, agTwoThreeDisjointPerm (c, y) ≠ (0, 0)
  revert c; decide

private lemma sum_map_perm_agSlopeLine_ne (m c : Fin 3) :
    ∑ p ∈ agTwoThreeDisjointPerm.finsetCongr (agSlopeLine m c), p ≠ (0, 0) := by
  rw [Equiv.finsetCongr_apply, agSlopeLine, map_map, sum_map]
  change ∑ x : Fin 3, agTwoThreeDisjointPerm (x, m * x + c) ≠ (0, 0)
  revert m c; decide

private lemma disjoint_agTwoThreeBlocks_map :
    Disjoint agTwoThreeBlocks
      (agTwoThreeBlocks.map agTwoThreeDisjointPerm.finsetCongr.toEmbedding) := by
  rw [disjoint_left]
  intro B hB₁ hB₂
  rcases mem_map.mp hB₂ with ⟨A, hA, rfl⟩
  have hsum0 : ∑ p ∈ agTwoThreeDisjointPerm.finsetCongr A, p = (0, 0) := by
    rcases mem_agTwoThreeBlocks.mp hB₁ with ⟨c, heq⟩ | ⟨m, c, heq⟩
    · exact heq ▸ sum_agVertLine c
    · exact heq ▸ sum_agSlopeLine m c
  rcases mem_agTwoThreeBlocks.mp hA with ⟨c, rfl⟩ | ⟨m, c, rfl⟩
  · exact sum_map_perm_agVertLine_ne c hsum0
  · exact sum_map_perm_agSlopeLine_ne m c hsum0

/-- Explicit `24`-block simple resolvable twofold triple system $\mathrm{TS}(9, 2)$ on
`Fin 3 × Fin 3`, formed as the disjoint union of $\mathrm{AG}(2, 3)$ and its image under
`BlockDesign.agTwoThreeDisjointPerm`. -/
def tsNineTwoBlocks : Finset (Finset (Fin 3 × Fin 3)) :=
  agTwoThreeBlocks ∪ agTwoThreeBlocks.map agTwoThreeDisjointPerm.finsetCongr.toEmbedding

/-- Definitional unfolding of `BlockDesign.tsNineTwoBlocks`. -/
lemma tsNineTwoBlocks_def :
    tsNineTwoBlocks =
      agTwoThreeBlocks ∪ agTwoThreeBlocks.map agTwoThreeDisjointPerm.finsetCongr.toEmbedding := rfl

/-- `BlockDesign.tsNineTwoBlocks` consists of `24` distinct blocks. -/
@[simp, grind =]
lemma card_tsNineTwoBlocks : #tsNineTwoBlocks = 24 := by
  rw [tsNineTwoBlocks_def, card_union_of_disjoint disjoint_agTwoThreeBlocks_map, card_map,
    card_agTwoThreeBlocks]

/-- `BlockDesign.tsNineTwoBlocks` is a simple twofold triple system $\mathrm{TS}(9, 2)$ on
`Fin 3 × Fin 3`. -/
theorem isTripleSystem_tsNineTwoBlocks : IsTripleSystem 9 2 tsNineTwoBlocks :=
  isTripleSystem_agTwoThreeBlocks.union disjoint_agTwoThreeBlocks_map
    (isTripleSystem_agTwoThreeBlocks.map agTwoThreeDisjointPerm)

/-- `BlockDesign.tsNineTwoBlocks` is resolvable on `Fin 3 × Fin 3`. -/
theorem isResolvable_tsNineTwoBlocks : IsResolvable tsNineTwoBlocks :=
  isResolvable_agTwoThreeBlocks.union disjoint_agTwoThreeBlocks_map
    (isResolvable_agTwoThreeBlocks.map agTwoThreeDisjointPerm)

/-- Standard Lean axioms existence of a simple resolvable twofold triple system $\mathrm{TS}(9, 2)$
  on any
finite type `X` of cardinality `9`. -/
theorem exists_isTripleSystem_nine_two {X : Type*} [Fintype X] (hX : Fintype.card X = 9) :
    ∃ blocks : Finset (Finset X), IsTripleSystem 9 2 blocks ∧ IsResolvable blocks := by
  have hcard : Fintype.card (Fin 3 × Fin 3) = Fintype.card X := by rw [hX]; decide
  let e : Fin 3 × Fin 3 ≃ X := Fintype.equivOfCardEq hcard
  exact ⟨tsNineTwoBlocks.map e.finsetCongr.toEmbedding,
    isTripleSystem_tsNineTwoBlocks.map e, isResolvable_tsNineTwoBlocks.map e⟩

/-- Standard Lean axioms existence of a multiset-resolvable twofold triple system $\mathrm{TS}(9,
  2)$ on any
finite type `X` of cardinality `9`. -/
theorem exists_isMultisetTripleSystem_nine_two {X : Type*} [Fintype X] (hX : Fintype.card X = 9) :
    ∃ blocks : Multiset (Finset X),
      IsMultisetTripleSystem 9 2 blocks ∧ IsMultisetResolvable blocks := by
  obtain ⟨blocks, hts, hres⟩ := exists_isTripleSystem_nine_two hX
  exact ⟨blocks.val, hts.toMultiset, hres.toMultiset⟩

/-- Explicit specialization of simple resolvable $\mathrm{TS}(9, 2)$ existence to `Fin 9`. -/
theorem exists_isTripleSystem_nine_two_fin_nine :
    ∃ blocks : Finset (Finset (Fin 9)), IsTripleSystem 9 2 blocks ∧ IsResolvable blocks :=
  exists_isTripleSystem_nine_two (Fintype.card_fin 9)

/-- `[Nontrivial]` witness of a simple resolvable twofold triple system $\mathrm{TS}(9, 2)$ on
`Fin 3 × Fin 3`. -/
theorem exists_nontrivial_isTripleSystem_nine_two :
    ∃ (X : Type) (_ : Nontrivial X) (_ : Fintype X) (blocks : Finset (Finset X)),
      IsTripleSystem 9 2 blocks ∧ IsResolvable blocks :=
  ⟨Fin 3 × Fin 3, inferInstance, inferInstance, tsNineTwoBlocks, isTripleSystem_tsNineTwoBlocks,
    isResolvable_tsNineTwoBlocks⟩

end OrderNine

end BlockDesign
