module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PaperLib.Combinatorics.Matroid.Representable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rado's Independent Transversal Theorem

This module proves Rado's theorem characterizing the existence of an independent transversal
(system of distinct representatives forming an independent set) for a finite family of subsets
of a finite-rank matroid, together with its specializations to families of subspaces of a
finite-dimensional vector space and invertible column transversals of square matrices.

## Main Results

- `Matroid.exists_indep_transversal_iff`: Rado's theorem for a finite family of subsets of a
  finite-rank matroid.
- `LinearIndependent.exists_transversal_iff_forall_finrank_span_ge`: Rado's theorem for a
  finite family of subspaces of a finite-dimensional vector space.
- `Matrix.exists_col_transversal_isUnit_iff_forall_rank_ge`: characterization of invertible
  square matrices whose columns lie in prescribed subspaces.
- `Matrix.exists_col_transversal_isUnit_fin2_witness` and
  `Matrix.not_exists_col_transversal_isUnit_fin2_counterexample`: concrete positive and
  negative witnesses in dimension two over `ℝ`.

## Axioms

All results in this module are proved using only standard Lean axioms.
-/

public section

namespace Matroid

private lemma exists_indep_transversal_of_finset {α ι : Type*} [Finite ι]
    {M : Matroid α} [M.RankFinite] (B : ι → Finset α)
    (hBE : ∀ i, (B i : Set α) ⊆ M.E)
    (hRado : ∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, (B i : Set α))) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ B i) ∧ M.Indep (Set.range f) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ n : ℕ, ∀ B : ι → Finset α, (∑ i : ι, (B i).card) = n →
      (∀ i, (B i : Set α) ⊆ M.E) →
      (∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, (B i : Set α))) →
      ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ B i) ∧ M.Indep (Set.range f) from
    h (∑ i : ι, (B i).card) B rfl hBE hRado
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hsum hBE hRado
    by_cases hcard : ∀ i : ι, (B i).card ≤ 1
    · have hone : ∀ i : ι, (B i).card = 1 := by
        intro i
        have h1 : 1 ≤ M.rk (⋃ j ∈ ({i} : Finset ι), (B j : Set α)) := by
          simpa using hRado {i}
        have h2 : M.rk (B i : Set α) ≤ (B i).card := by
          simpa [Set.ncard_coe_finset] using M.rk_le_ncard (B i).finite_toSet
        have h3 : (⋃ j ∈ ({i} : Finset ι), (B j : Set α)) = (B i : Set α) := by
          simp
        rw [h3] at h1
        exact le_antisymm (hcard i) (h1.trans h2)
      choose f hf using fun i ↦ Finset.card_eq_one.mp (hone i)
      have hmem : ∀ i, f i ∈ B i := fun i ↦ by rw [hf i]; exact Finset.mem_singleton_self (f i)
      have hrange : (⋃ i ∈ (Finset.univ : Finset ι), (B i : Set α)) = Set.range f := by
        ext x
        simp [hf, eq_comm]
      have hle_rk : Fintype.card ι ≤ M.rk (Set.range f) := by
        have h := hRado Finset.univ
        rw [Finset.card_univ, hrange] at h
        exact h
      have hrk_le : M.rk (Set.range f) ≤ (Set.range f).ncard :=
        M.rk_le_ncard (Set.finite_range f)
      have hncard_eq : (Set.range f).ncard = (Finset.univ.image f).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      have hcard_le : (Finset.univ.image f).card ≤ Fintype.card ι := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := f)
      have hcard_eq : (Finset.univ.image f).card = (Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        omega
      have hinj : Function.Injective f := by
        intro i j hij
        exact Finset.card_image_iff.mp hcard_eq (Finset.mem_univ i) (Finset.mem_univ j) hij
      have hsubE : Set.range f ⊆ M.E := by
        rintro _ ⟨i, rfl⟩
        exact hBE i (hmem i)
      have hrk_eq : M.rk (Set.range f) = (Set.range f).ncard := by omega
      have hnull : M.nullity (Set.range f) = 0 := by
        rw [M.nullity_def, Set.inter_eq_left.mpr hsubE, hrk_eq, Nat.sub_self]
      have hind : M.Indep (Set.range f) :=
        (M.nullity_eq_zero_iff_indep hsubE (Set.finite_range f)).mp hnull
      exact ⟨f, hinj, hmem, hind⟩
    · push Not at hcard
      rcases hcard with ⟨k, hk⟩
      rcases Finset.one_lt_card.mp hk with ⟨x, hx, y, hy, hxy⟩
      let B₁ : ι → Finset α := Function.update B k ((B k).erase x)
      let B₂ : ι → Finset α := Function.update B k ((B k).erase y)
      have hB₁_sub : ∀ i, B₁ i ⊆ B i := by
        intro i
        by_cases hik : i = k
        · subst hik
          simpa [B₁] using Finset.erase_subset x (B i)
        · simp [B₁, hik]
      have hB₂_sub : ∀ i, B₂ i ⊆ B i := by
        intro i
        by_cases hik : i = k
        · subst hik
          simpa [B₂] using Finset.erase_subset y (B i)
        · simp [B₂, hik]
      have hsum₁ : ∑ i : ι, (B₁ i).card < n := by
        rw [← hsum]
        apply Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (hB₁_sub i))
        refine ⟨k, Finset.mem_univ k, ?_⟩
        simpa [B₁] using Finset.card_erase_lt_of_mem hx
      have hsum₂ : ∑ i : ι, (B₂ i).card < n := by
        rw [← hsum]
        apply Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (hB₂_sub i))
        refine ⟨k, Finset.mem_univ k, ?_⟩
        simpa [B₂] using Finset.card_erase_lt_of_mem hy
      by_cases hR₁ : ∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, (B₁ i : Set α))
      · rcases ih _ hsum₁ B₁ rfl
            (fun i ↦ (Finset.coe_subset.mpr (hB₁_sub i)).trans (hBE i)) hR₁ with
          ⟨f, hinj, hmem, hind⟩
        exact ⟨f, hinj, fun i ↦ hB₁_sub i (hmem i), hind⟩
      · by_cases hR₂ : ∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, (B₂ i : Set α))
        · rcases ih _ hsum₂ B₂ rfl
              (fun i ↦ (Finset.coe_subset.mpr (hB₂_sub i)).trans (hBE i)) hR₂ with
            ⟨f, hinj, hmem, hind⟩
          exact ⟨f, hinj, fun i ↦ hB₂_sub i (hmem i), hind⟩
        · exfalso
          push Not at hR₁ hR₂
          rcases hR₁ with ⟨S₁, hS₁⟩
          rcases hR₂ with ⟨S₂, hS₂⟩
          have hkS₁ : k ∈ S₁ := by
            by_contra hk1
            have heq : (⋃ i ∈ S₁, (B₁ i : Set α)) = ⋃ i ∈ S₁, (B i : Set α) := by
              refine Set.iUnion₂_congr fun i hi ↦ ?_
              have hik : i ≠ k := fun h ↦ hk1 (h ▸ hi)
              simp [B₁, hik]
            rw [heq] at hS₁
            exact absurd (hRado S₁) (not_le_of_gt hS₁)
          have hkS₂ : k ∈ S₂ := by
            by_contra hk2
            have heq : (⋃ i ∈ S₂, (B₂ i : Set α)) = ⋃ i ∈ S₂, (B i : Set α) := by
              refine Set.iUnion₂_congr fun i hi ↦ ?_
              have hik : i ≠ k := fun h ↦ hk2 (h ▸ hi)
              simp [B₂, hik]
            rw [heq] at hS₂
            exact absurd (hRado S₂) (not_le_of_gt hS₂)
          let T₁ : Finset ι := S₁.erase k
          let T₂ : Finset ι := S₂.erase k
          have hcardS₁ : S₁.card = T₁.card + 1 := (Finset.card_erase_add_one hkS₁).symm
          have hcardS₂ : S₂.card = T₂.card + 1 := (Finset.card_erase_add_one hkS₂).symm
          let X₁ : Set α := ⋃ i ∈ S₁, (B₁ i : Set α)
          let X₂ : Set α := ⋃ i ∈ S₂, (B₂ i : Set α)
          have hS₁' : M.rk X₁ < S₁.card := hS₁
          have hS₂' : M.rk X₂ < S₂.card := hS₂
          have hsub_union : (⋃ i ∈ S₁ ∪ S₂, (B i : Set α)) ⊆ X₁ ∪ X₂ := by
            rintro z hz
            simp only [Set.mem_iUnion, Finset.mem_union, Finset.mem_coe] at hz
            rcases hz with ⟨i, hi | hi, hzi⟩
            · by_cases hik : i = k
              · subst hik
                by_cases hzx : z = x
                · right
                  refine Set.mem_iUnion₂.mpr ⟨i, hkS₂, ?_⟩
                  simp [B₂, hzx, hxy, hx]
                · left
                  refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
                  simp [B₁, hzx, hzi]
              · left
                refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
                simp [B₁, hik, hzi]
            · by_cases hik : i = k
              · subst hik
                by_cases hzy : z = y
                · left
                  refine Set.mem_iUnion₂.mpr ⟨i, hkS₁, ?_⟩
                  simp [B₁, hzy, hxy.symm, hy]
                · right
                  refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
                  simp [B₂, hzy, hzi]
              · right
                refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
                simp [B₂, hik, hzi]
          have hsub_inter : (⋃ i ∈ T₁ ∩ T₂, (B i : Set α)) ⊆ X₁ ∩ X₂ := by
            rintro z hz
            simp only [Set.mem_iUnion, Finset.mem_inter, Finset.mem_erase, Finset.mem_coe,
              T₁, T₂] at hz
            rcases hz with ⟨i, ⟨⟨hik, hi₁⟩, ⟨_, hi₂⟩⟩, hzi⟩
            refine ⟨Set.mem_iUnion₂.mpr ⟨i, hi₁, ?_⟩, Set.mem_iUnion₂.mpr ⟨i, hi₂, ?_⟩⟩
            · simp [B₁, hik, hzi]
            · simp [B₂, hik, hzi]
          have hrk_union : (S₁ ∪ S₂).card ≤ M.rk (X₁ ∪ X₂) :=
            (hRado (S₁ ∪ S₂)).trans (M.rk_mono hsub_union)
          have hrk_inter : (T₁ ∩ T₂).card ≤ M.rk (X₁ ∩ X₂) :=
            (hRado (T₁ ∩ T₂)).trans (M.rk_mono hsub_inter)
          have hsubmod : M.rk (X₁ ∩ X₂) + M.rk (X₁ ∪ X₂) ≤ M.rk X₁ + M.rk X₂ :=
            M.rk_submod X₁ X₂
          have hUnion_eq : S₁ ∪ S₂ = insert k (T₁ ∪ T₂) := by
            ext i
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, T₁, T₂]
            by_cases hik : i = k
            · subst hik; simp [hkS₁]
            · simp [hik]
          have hkT : k ∉ T₁ ∪ T₂ := by simp [T₁, T₂]
          have hcard_union : (S₁ ∪ S₂).card = (T₁ ∪ T₂).card + 1 := by
            rw [hUnion_eq, Finset.card_insert_of_notMem hkT]
          have hcard_add : (T₁ ∪ T₂).card + (T₁ ∩ T₂).card = T₁.card + T₂.card :=
            Finset.card_union_add_card_inter T₁ T₂
          omega

/-- **Rado's theorem** for finite-rank matroids: a finite family `A` of subsets of the ground set
of a finite-rank matroid `M` admits an independent transversal (an injective selector `f` with
`f i ∈ A i` and `M.Indep (Set.range f)`) if and only if for every subset `S` of indices, the rank
of `⋃ i ∈ S, A i` is at least `S.card`. -/
theorem exists_indep_transversal_iff {α ι : Type*} [Finite ι] {M : Matroid α}
    [M.RankFinite] {A : ι → Set α} (hAE : ∀ i, A i ⊆ M.E) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f)) ↔
      ∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, A i) := by
  constructor
  · rintro ⟨f, hinj, hmem, hind⟩ S
    have hI_ind : M.Indep (f '' (S : Set ι)) :=
      hind.subset (Set.image_subset_range f (S : Set ι))
    have hI_sub : f '' (S : Set ι) ⊆ ⋃ i ∈ S, A i := by
      rintro _ ⟨i, hi, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hmem i⟩
    have hcard : (f '' (S : Set ι)).ncard = S.card := by
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
    calc
      S.card = (f '' (S : Set ι)).ncard := hcard.symm
      _ = M.rk (f '' (S : Set ι)) := hI_ind.rk_eq_ncard.symm
      _ ≤ M.rk (⋃ i ∈ S, A i) := M.rk_mono hI_sub
  · intro hRado
    choose I hI using fun i ↦ M.exists_isBasis (A i) (hAE i)
    let B : ι → Finset α := fun i ↦ (hI i).indep.finite.toFinset
    have hB_coe : ∀ i, (B i : Set α) = I i := fun i ↦ by
      simp [B]
    have hBE : ∀ i, (B i : Set α) ⊆ M.E := fun i ↦ by
      rw [hB_coe i]
      exact (hI i).subset.trans (hAE i)
    have hB_rado : ∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, (B i : Set α)) := by
      intro S
      have hsub : (⋃ i ∈ S, A i) ⊆ M.closure (⋃ i ∈ S, (B i : Set α)) := by
        refine Set.iUnion₂_subset fun i hi ↦ ?_
        have hAi : A i ⊆ M.closure (I i) := (hI i).subset_closure
        have hIi : I i ⊆ ⋃ j ∈ S, (B j : Set α) := by
          rw [← hB_coe i]
          exact Set.subset_iUnion₂_of_subset i hi le_rfl
        exact hAi.trans (M.closure_subset_closure hIi)
      calc
        S.card ≤ M.rk (⋃ i ∈ S, A i) := hRado S
        _ ≤ M.rk (M.closure (⋃ i ∈ S, (B i : Set α))) := M.rk_mono hsub
        _ = M.rk (⋃ i ∈ S, (B i : Set α)) := M.rk_closure_eq _
    rcases exists_indep_transversal_of_finset B hBE hB_rado with ⟨f, hinj, hmem, hind⟩
    refine ⟨f, hinj, fun i ↦ ?_, hind⟩
    have hfi : f i ∈ (B i : Set α) := hmem i
    rw [hB_coe i] at hfi
    exact (hI i).subset hfi

end Matroid

namespace LinearIndependent

/-- **Vector-space Rado theorem**: a finite family `S` of subspaces of a finite-dimensional
vector space `V` over a field `K` admits a linearly independent transversal `v` with `v i ∈ S i`
if and only if `J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i)` for every `J : Finset ι`. -/
theorem exists_transversal_iff_forall_finrank_span_ge
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Finite ι] (S : ι → Submodule K V) :
    (∃ v : ι → V, LinearIndependent K v ∧ ∀ i, v i ∈ S i) ↔
      ∀ J : Finset ι, J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i) := by
  let M : Matroid V := Matroid.vectorMatroid K (id : V → V) Set.univ
  have hM_rf : M.RankFinite := by
    rw [← Matroid.eRank_ne_top_iff, Matroid.eRank_def, Matroid.eRk_ne_top_iff,
      Matroid.vectorMatroid_ground]
    exact Matroid.vectorMatroid_isRkFinite K (id : V → V) Set.univ Set.univ
  have hAE : ∀ i : ι, (S i : Set V) ⊆ M.E := fun _ ↦ by
    rw [Matroid.vectorMatroid_ground]
    exact Set.subset_univ _
  have hrk : ∀ J : Finset ι,
      M.rk (⋃ i ∈ J, (S i : Set V)) = Module.finrank K ↥(⨆ i ∈ J, S i) := by
    intro J
    have hspan :
        Submodule.span K ((id : V → V) '' ((⋃ i ∈ J, (S i : Set V)) ∩ Set.univ)) =
          ⨆ i ∈ J, S i := by
      simp only [Set.inter_univ, Set.image_id]
      rw [Submodule.span_iUnion]
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.span_iUnion]
      refine iSup_congr fun _ ↦ ?_
      exact Submodule.span_eq (S i)
    rw [Matroid.vectorMatroid_rk_eq_finrank K (id : V → V) Set.univ (⋃ i ∈ J, (S i : Set V))]
    exact congrArg (fun N : Submodule K V ↦ Module.finrank K N) hspan
  have hr := Matroid.exists_indep_transversal_iff (M := M) hAE
  have hcond :
      (∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (S i : Set V))) ↔
        ∀ J : Finset ι, J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i) := by
    simp only [hrk]
  rw [← hcond, ← hr]
  constructor
  · rintro ⟨v, hv, hmem⟩
    refine ⟨v, hv.injective, hmem, ?_⟩
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn]
    exact ⟨Set.subset_univ _, hv.linearIndepOn_id⟩
  · rintro ⟨v, hinj, hmem, hind⟩
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn] at hind
    refine ⟨v, ?_, hmem⟩
    exact hind.2.comp (fun i ↦ (⟨v i, Set.mem_range_self i⟩ : Set.range v))
      (fun _ _ h ↦ hinj (congrArg Subtype.val h))

end LinearIndependent

namespace Matrix

/-- **Matrix column-transversal Rado theorem**: for a finite family `S` of subspaces of `ι → K`
over a field `K`, there exists a family `v : ι → ι → K` with `v i ∈ S i` whose column matrix
`Matrix.transpose (Matrix.of v)` is invertible if and only if
`J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i)` for every `J : Finset ι`. -/
theorem exists_col_transversal_isUnit_iff_forall_rank_ge
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (S : ι → Submodule K (ι → K)) :
    (∃ v : ι → ι → K, IsUnit (Matrix.transpose (Matrix.of v)) ∧ ∀ i, v i ∈ S i) ↔
      ∀ J : Finset ι, J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i) := by
  rw [← LinearIndependent.exists_transversal_iff_forall_finrank_span_ge S]
  constructor <;> rintro ⟨v, hv, hmem⟩
  · refine ⟨v, ?_, hmem⟩
    have hcol : (Matrix.transpose (Matrix.of v)).col = v := rfl
    exact hcol ▸ (Matrix.linearIndependent_col_iff_isUnit (A := Matrix.transpose (Matrix.of v))).mpr
      hv
  · refine ⟨v, ?_, hmem⟩
    have hcol : (Matrix.transpose (Matrix.of v)).col = v := rfl
    exact (Matrix.linearIndependent_col_iff_isUnit (A := Matrix.transpose (Matrix.of v))).mp
      (hcol.symm ▸ hv)

/-- Concrete positive witness of the matrix column-transversal Rado theorem in dimension `2`:
the two distinct coordinate lines in `ℝ²` admit an invertible column transversal. -/
theorem exists_col_transversal_isUnit_fin2_witness :
    ∃ v : Fin 2 → Fin 2 → ℝ,
      IsUnit (Matrix.transpose (Matrix.of v)) ∧
        ∀ i, v i ∈ Submodule.span ℝ {(Pi.single i (1 : ℝ) : Fin 2 → ℝ)} := by
  refine ⟨fun i ↦ Pi.single i (1 : ℝ), ?_, fun i ↦ Submodule.subset_span (Set.mem_singleton _)⟩
  have h1 : Matrix.transpose (Matrix.of (fun i : Fin 2 ↦ Pi.single i (1 : ℝ))) = 1 := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  rw [h1]
  exact isUnit_one

/-- Concrete negative counterexample to the matrix column-transversal Rado theorem in dimension
`2`: when both prescribed subspaces equal the same one-dimensional coordinate line in `ℝ²`, the
Rado rank condition fails on `Finset.univ` and no invertible column transversal exists. -/
theorem not_exists_col_transversal_isUnit_fin2_counterexample :
    ¬ ∃ v : Fin 2 → Fin 2 → ℝ,
      IsUnit (Matrix.transpose (Matrix.of v)) ∧
        ∀ i, v i ∈ Submodule.span ℝ {(Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)} := by
  let e₀ : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let S : Fin 2 → Submodule ℝ (Fin 2 → ℝ) := fun _ ↦ Submodule.span ℝ {e₀}
  change ¬ ∃ v : Fin 2 → Fin 2 → ℝ, IsUnit (Matrix.transpose (Matrix.of v)) ∧ ∀ i, v i ∈ S i
  rw [exists_col_transversal_isUnit_iff_forall_rank_ge S]
  push Not
  refine ⟨Finset.univ, ?_⟩
  have hsup : (⨆ i ∈ (Finset.univ : Finset (Fin 2)), S i) = Submodule.span ℝ {e₀} := by
    apply le_antisymm
    · exact iSup₂_le fun _ _ ↦ le_rfl
    · exact le_iSup₂_of_le (0 : Fin 2) (Finset.mem_univ 0) le_rfl
  rw [hsup]
  have hle : Module.finrank ℝ (Submodule.span ℝ {e₀}) ≤ 1 := by
    simpa using finrank_span_le_card ({e₀} : Set (Fin 2 → ℝ))
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  omega

end Matrix

end
