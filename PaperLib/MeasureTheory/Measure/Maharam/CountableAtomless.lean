module

public import PaperLib.MeasureTheory.Measure.Maharam.BernoulliExtension

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Countably Generated Atomless Probability Spaces (Carathéodory Theorem)

Standard Lean axioms proof of Carathéodory's isomorphism theorem via iterative dyadic partition
refinement:

1. **Finite dyadic partitions** (`Maharam.exists_isIndepHalf_fin_of_isAtomless`): every atomless
   probability space `(X, μ)` admits a mutually independent family `f : Fin N → MeasureAlgebra μ`
   of measure `1 / 2` for every finite length `N : ℕ`.
2. **Countable Carathéodory theorem** (`Maharam.exists_isIndepHalf_nat_of_isAtomless`): every
   atomless probability space `(X, μ)` with `maharamType μ ≤ ℵ₀` admits a mutually independent
   sequence `f : ℕ → MeasureAlgebra μ` of measure `1 / 2` that $\sigma$-generates
   `MeasureAlgebra μ`. Combined with `Maharam.iso_bernoulliProduct_of_isIndepHalf`, this realizes
   `MeasureAlgebra μ ≃ MeasureAlgebra (bernoulliProduct ℕ)` under standard Lean axioms.

## Main declarations

- `PaperLib.MeasureTheory.Maharam.exists_isIndepHalf_fin_of_isAtomless`
- `PaperLib.MeasureTheory.Maharam.exists_isIndepHalf_nat_of_isAtomless`
-/

public section

open Set Filter Function Cardinal
open scoped ENNReal NNReal symmDiff Topology
open _root_.MeasureTheory

namespace PaperLib.MeasureTheory
namespace Maharam

/-! ### 1. Finite Dyadic Partitions and Their Coordinate Generators -/

private structure DyadicPartition {X : Type*} [MeasurableSpace X] (μ : Measure X) (N : ℕ) where
  atoms : (Fin N → Bool) → Set X
  measurableSet_atoms : ∀ σ, MeasurableSet (atoms σ)
  pairwiseDisjoint_atoms : Pairwise (Disjoint on atoms)
  iUnion_atoms : (⋃ σ, atoms σ) = Set.univ
  measure_atoms : ∀ σ, μ (atoms σ) = (1 / 2 : ℝ≥0∞) ^ N

namespace DyadicPartition

private def base {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    DyadicPartition μ 0 where
  atoms _ := Set.univ
  measurableSet_atoms _ := MeasurableSet.univ
  pairwiseDisjoint_atoms _ _ h := (h (Subsingleton.elim _ _)).elim
  iUnion_atoms := iUnion_const Set.univ
  measure_atoms _ := by simp

private def genSet {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (i : Fin N) : Set X :=
  ⋃ σ : {σ : Fin N → Bool // σ i = true}, P.atoms σ.1

private lemma measurableSet_genSet {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (i : Fin N) : MeasurableSet (P.genSet i) :=
  MeasurableSet.iUnion fun σ ↦ P.measurableSet_atoms σ.1

private lemma mem_genSet_of_mem_atoms {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) {τ : Fin N → Bool} {x : X} (hx : x ∈ P.atoms τ) (i : Fin N) :
    x ∈ P.genSet i ↔ τ i = true := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.mpr ⟨⟨τ, h⟩, hx⟩⟩
  rcases mem_iUnion.mp h with ⟨⟨σ, hσ⟩, hxσ⟩
  by_contra hne
  have hst : σ ≠ τ := fun h ↦ hne (h ▸ hσ)
  exact (P.pairwiseDisjoint_atoms hst).le_bot ⟨hxσ, hx⟩

private lemma exists_mem_atoms {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (x : X) : ∃ τ : Fin N → Bool, x ∈ P.atoms τ :=
  mem_iUnion.mp (P.iUnion_atoms.symm ▸ mem_univ x)

private lemma biInter_genSet_eq_biUnion_atoms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} (P : DyadicPartition μ N) (F : Finset (Fin N)) (σ : Fin N → Bool) :
    (⋂ i ∈ F, if σ i then P.genSet i else (P.genSet i)ᶜ) =
      ⋃ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ ∀ i ∈ F, τ i = σ i), P.atoms τ := by
  ext x
  obtain ⟨τ₀, hxτ₀⟩ := P.exists_mem_atoms x
  simp only [mem_iInter, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  refine ⟨fun h ↦ ⟨τ₀, fun i hi ↦ ?_, hxτ₀⟩, ?_⟩
  · have hi' := h i hi
    by_cases hσ : σ i = true
    · simp only [hσ, ↓reduceIte, P.mem_genSet_of_mem_atoms hxτ₀] at hi'; exact hi'.trans hσ.symm
    · have hsf : σ i = false := Bool.eq_false_iff.mpr hσ
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, mem_compl_iff,
        P.mem_genSet_of_mem_atoms hxτ₀] at hi'
      exact (Bool.eq_false_iff.mpr hi').trans hsf.symm
  · rintro ⟨τ, hτ, hxτ⟩ i hi
    have heq : τ = τ₀ := by
      by_contra hne
      exact (P.pairwiseDisjoint_atoms hne).le_bot ⟨hxτ, hxτ₀⟩
    subst heq
    by_cases hσ : σ i = true
    · simp only [hσ, ↓reduceIte, P.mem_genSet_of_mem_atoms hxτ]; exact (hτ i hi).trans hσ
    · have hsf : σ i = false := Bool.eq_false_iff.mpr hσ
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, mem_compl_iff,
        P.mem_genSet_of_mem_atoms hxτ]
      rw [hτ i hi, hsf]; simp

private lemma iInter_genSet_eq_atoms {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (τ : Fin N → Bool) :
    (⋂ i : Fin N, if τ i then P.genSet i else (P.genSet i)ᶜ) = P.atoms τ := by
  have h := P.biInter_genSet_eq_biUnion_atoms Finset.univ τ
  have hfilt : Finset.univ.filter (fun τ' : Fin N → Bool ↦ ∀ i ∈ Finset.univ, τ' i = τ i) =
      {τ} := by
    ext τ'; simp [funext_iff]
  rw [hfilt] at h
  simpa using h

private noncomputable def genClass {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (i : Fin N) : MeasureAlgebra μ :=
  MeasureAlgebra.mk μ (P.genSet i) (P.measurableSet_genSet i)

private noncomputable def atomClass {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (τ : Fin N → Bool) : MeasureAlgebra μ :=
  MeasureAlgebra.mk μ (P.atoms τ) (P.measurableSet_atoms τ)

private lemma mk_finsetInf_eq' {X Z : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : Finset Z) (A : Z → Set X) (hA : ∀ z, MeasurableSet (A z)) :
    F.inf (fun z ↦ MeasureAlgebra.mk μ (A z) (hA z)) =
      MeasureAlgebra.mk μ (⋂ z ∈ F, A z) (Finset.measurableSet_biInter F fun z _ ↦ hA z) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert z s _ ih =>
    simp_rw [Finset.inf_insert, Finset.set_biInter_insert]
    rw [ih, ← MeasureAlgebra.mk_inter]

private lemma atomClass_eq_finsetInf {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) (τ : Fin N → Bool) :
    P.atomClass τ =
      (Finset.univ : Finset (Fin N)).inf (fun i ↦
        if τ i then P.genClass i else (P.genClass i)ᶜ) := by
  have hmk : ∀ i : Fin N, (if τ i then P.genClass i else (P.genClass i)ᶜ) =
      MeasureAlgebra.mk μ (if τ i then P.genSet i else (P.genSet i)ᶜ)
        (by split_ifs; exacts [P.measurableSet_genSet i, (P.measurableSet_genSet i).compl]) :=
    fun i ↦ by
      by_cases hτ : τ i = true
      · simp [hτ, genClass]
      · have hτf : τ i = false := Bool.eq_false_iff.mpr hτ
        simp only [hτf, Bool.false_eq_true, ↓reduceIte, genClass]
        exact (MeasureAlgebra.mk_compl _ (P.measurableSet_genSet i)).symm
  simp_rw [hmk, mk_finsetInf_eq', atomClass]
  have hi : (⋂ i ∈ (Finset.univ : Finset (Fin N)),
      if τ i then P.genSet i else (P.genSet i)ᶜ) = P.atoms τ := by
    simpa using P.iInter_genSet_eq_atoms τ
  congr 1; exact hi.symm

private lemma biUnion_atoms_mem_sigmaSubalgebraGenerated {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : ℕ} (P : DyadicPartition μ N) (U : Finset (Fin N → Bool)) :
    MeasureAlgebra.mk μ (⋃ τ ∈ U, P.atoms τ)
        (Finset.measurableSet_biUnion U fun τ _ ↦ P.measurableSet_atoms τ) ∈
      MeasureAlgebra.sigmaSubalgebraGenerated (Set.range P.genClass) := by
  let S := MeasureAlgebra.sigmaSubalgebraGenerated (Set.range P.genClass)
  have hatom : ∀ τ, P.atomClass τ ∈ S := fun τ ↦ by
    rw [P.atomClass_eq_finsetInf]
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) S.top_mem fun i s _ ih ↦ ?_
    rw [Finset.inf_insert]
    refine S.inf_mem ?_ ih
    have hmem : P.genClass i ∈ S := MeasureAlgebra.subset_sigmaSubalgebraGenerated _ ⟨i, rfl⟩
    by_cases hτ : τ i = true
    · simp [hτ, hmem]
    · simp [hτ, S.compl_mem hmem]
  classical
  induction U using Finset.induction with
  | empty =>
    rw [show MeasureAlgebra.mk μ (⋃ τ ∈ (∅ : Finset (Fin N → Bool)), P.atoms τ)
        (Finset.measurableSet_biUnion ∅ fun τ _ ↦ P.measurableSet_atoms τ) = ⊥ by
      rw [MeasureAlgebra.mk_eq_bot_iff]; simp]
    exact S.bot_mem
  | insert τ U _ ih =>
    have hunion : (⋃ σ ∈ insert τ U, P.atoms σ) = P.atoms τ ∪ ⋃ σ ∈ U, P.atoms σ := by
      simp
    have hmk_eq : MeasureAlgebra.mk μ (⋃ σ ∈ insert τ U, P.atoms σ)
        (Finset.measurableSet_biUnion (insert τ U) fun σ _ ↦ P.measurableSet_atoms σ) =
        P.atomClass τ ⊔ MeasureAlgebra.mk μ (⋃ σ ∈ U, P.atoms σ)
          (Finset.measurableSet_biUnion U fun σ _ ↦ P.measurableSet_atoms σ) := by
      rw [atomClass, ← MeasureAlgebra.mk_union]; congr 1
    rw [hmk_eq]
    exact S.sup_mem (hatom τ) ih

private lemma isIndepHalf_genClass {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (P : DyadicPartition μ N) : MeasureAlgebra.IsIndepHalf μ P.genClass := by
  rw [MeasureAlgebra.isIndepHalf_iff]
  intro F σ
  have hmk : ∀ i : Fin N, (if σ i then P.genClass i else (P.genClass i)ᶜ) =
      MeasureAlgebra.mk μ (if σ i then P.genSet i else (P.genSet i)ᶜ)
        (by split_ifs; exacts [P.measurableSet_genSet i, (P.measurableSet_genSet i).compl]) :=
    fun i ↦ by
      by_cases hσ : σ i = true
      · simp [hσ, genClass]
      · have hsf : σ i = false := Bool.eq_false_iff.mpr hσ
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, genClass]
        exact (MeasureAlgebra.mk_compl _ (P.measurableSet_genSet i)).symm
  simp_rw [hmk, mk_finsetInf_eq', MeasureAlgebra.measure_mk, P.biInter_genSet_eq_biUnion_atoms]
  let G : Finset (Fin N → Bool) := Finset.univ.filter fun τ : Fin N → Bool ↦ ∀ i ∈ F, τ i = σ i
  have hdisj : (G : Set (Fin N → Bool)).PairwiseDisjoint P.atoms :=
    fun τ₁ _ τ₂ _ hne ↦ P.pairwiseDisjoint_atoms hne
  rw [measure_biUnion_finset hdisj (fun τ _ ↦ P.measurableSet_atoms τ),
    Finset.sum_congr rfl (fun τ _ ↦ P.measure_atoms τ), Finset.sum_const, nsmul_eq_mul]
  let eG : G ≃ ({i : Fin N // i ∉ F} → Bool) :=
    { toFun := fun τ i ↦ τ.1 i.1
      invFun := fun ρ ↦ ⟨fun i ↦ if h : i ∈ F then σ i else ρ ⟨i, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩⟩
      left_inv := fun τ ↦ Subtype.ext (funext fun i ↦ by
        by_cases h : i ∈ F
        · simp [h, ((Finset.mem_filter.mp τ.2).2 i h).symm]
        · simp [h])
      right_inv := fun ρ ↦ funext fun i ↦ by simp [i.2] }
  have hcard_G : G.card = 2 ^ (N - F.card) := by
    rw [← Fintype.card_coe G, Fintype.card_congr eG, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hle : F.card ≤ N := (Finset.card_le_univ F).trans_eq (Fintype.card_fin N)
  rw [hcard_G, Nat.cast_pow, Nat.cast_ofNat]
  conv_lhs => enter [2, 2]; rw [← Nat.add_sub_of_le hle]
  rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ (N - F.card)) _, mul_assoc, ← mul_pow,
    one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

end DyadicPartition

/-! ### 2. Atomless Partition Refinement and Finite Independent Families -/

private lemma exists_split_atom_approx {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsAtomless μ] {A E : Set X} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (N m : ℕ) (hμA : μ A = (1 / 2 : ℝ≥0∞) ^ N) :
    ∃ (Q : (Fin m → Bool) → Set X) (good : Finset (Fin m → Bool)),
      (∀ τ, MeasurableSet (Q τ)) ∧ Pairwise (Disjoint on Q) ∧ (⋃ τ, Q τ) = A ∧
      (∀ τ, μ (Q τ) = (1 / 2 : ℝ≥0∞) ^ (N + m)) ∧
      μ ((A ∩ E) ∆ (⋃ τ ∈ good, Q τ)) ≤ (1 / 2 : ℝ≥0∞) ^ (N + m) := by
  let δ : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (N + m)
  have hpow_mul : ((2 ^ m : ℕ) : ℝ≥0∞) * δ = (1 / 2 : ℝ≥0∞) ^ N := by
    simp only [δ, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    rw [← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ m) _, mul_assoc, ← mul_pow, one_div,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  have hA_ne_top : μ A ≠ ∞ := by rw [hμA]; exact ENNReal.pow_ne_top (by simp)
  have hA_lt : μ A < ∞ := hA_ne_top.lt_top
  let q : ℝ≥0∞ := μ (A ∩ E)
  let r : ℝ≥0∞ := μ (A \ E)
  have hsum : q + r = ((2 ^ m : ℕ) : ℝ≥0∞) * δ :=
    (measure_inter_add_sdiff A hE).trans (hμA.trans hpow_mul.symm)
  let Sk : Finset ℕ := (Finset.range (2 ^ m + 1)).filter fun j : ℕ ↦ (j : ℝ≥0∞) * δ ≤ q
  have h0 : 0 ∈ Sk := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  let k : ℕ := Sk.max' ⟨0, h0⟩
  have hk_mem := Finset.max'_mem Sk ⟨0, h0⟩
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  have hk_le_pow : k ≤ 2 ^ m := Nat.lt_succ_iff.mp hk_mem.1
  have hk_le : (k : ℝ≥0∞) * δ ≤ q := hk_mem.2
  rcases eq_or_lt_of_le hk_le_pow with hk_eq | hk_lt
  · have hq_ge : ((2 ^ m : ℕ) : ℝ≥0∞) * δ ≤ q := hk_eq ▸ hk_le
    have hq_le : q ≤ ((2 ^ m : ℕ) : ℝ≥0∞) * δ := hsum ▸ le_self_add
    have hq_eq : q = ((2 ^ m : ℕ) : ℝ≥0∞) * δ := le_antisymm hq_le hq_ge
    have hq_ne_top : q ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hA_lt).ne
    have hr_eq : r = 0 := by
      have h0' : q + r = q + 0 := hsum.trans (by rw [hq_eq, add_zero])
      exact (ENNReal.add_right_inj hq_ne_top).mp h0'
    have hsumB : ∑ _ : Fin (2 ^ m), δ = μ (A ∩ E) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hq_eq]
    obtain ⟨B, hB_meas, hB_disj, hB_union, hB_eq⟩ := IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
      (hA.inter hE) ((measure_mono inter_subset_left).trans_lt hA_lt)
      (Finset.univ_nonempty (α := Fin (2 ^ m))) hsumB
    let i₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
    let C : Fin (2 ^ m) → Set X := Function.update B i₀ (B i₀ ∪ (A \ E))
    have hB_all : (⋃ i, B i) = A ∩ E := by simpa using hB_union
    have hB_sub : ∀ l, B l ⊆ A ∩ E := fun l ↦ hB_all ▸ subset_iUnion B l
    have hB_dj_rem : ∀ l, Disjoint (B l) (A \ E) := fun l ↦
      (disjoint_sdiff_self_right.mono_left inter_subset_right).mono (hB_sub l) Subset.rfl
    have hC_meas : ∀ i, MeasurableSet (C i) := fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi]; simp only [C, Function.update_self]
        exact (hB_meas i₀ (Finset.mem_univ _)).union (hA.diff hE)
      · simp [C, hi, hB_meas i (Finset.mem_univ _)]
    have hC_disj : Pairwise (Disjoint on C) := fun i j hij ↦ by
      have hBdij : Disjoint (B i) (B j) := hB_disj (Finset.mem_univ i) (Finset.mem_univ j) hij
      change Disjoint (C i) (C j)
      by_cases hi : i = i₀
      · subst hi; simp only [C, Function.update_self, Function.update_of_ne hij.symm]
        exact disjoint_sup_left.mpr ⟨hBdij, (hB_dj_rem j).symm⟩
      · by_cases hj : j = i₀
        · subst hj; simp only [C, Function.update_self, Function.update_of_ne hij]
          exact disjoint_sup_right.mpr ⟨hBdij, hB_dj_rem i⟩
        · simp only [C, Function.update_of_ne hi, Function.update_of_ne hj]; exact hBdij
    have hC_union : (⋃ i, C i) = A := by
      have hsub_C : A \ E ⊆ ⋃ i, C i := fun x hx ↦
        mem_iUnion.mpr ⟨i₀, by simp only [C, Function.update_self]; exact Or.inr hx⟩
      have hsub_B : ∀ i, B i ⊆ ⋃ j, C j := fun i x hx ↦ by
        by_cases hi : i = i₀
        · rw [hi] at hx
          exact mem_iUnion.mpr ⟨i₀, by simp only [C, Function.update_self]; exact Or.inl hx⟩
        · exact mem_iUnion.mpr ⟨i, by simp only [C, Function.update_of_ne hi]; exact hx⟩
      refine Subset.antisymm (iUnion_subset fun i ↦ ?_) (fun x hx ↦ ?_)
      · by_cases hi : i = i₀
        · rw [hi]; simp only [C, Function.update_self]
          exact union_subset ((hB_sub i₀).trans inter_subset_left) sdiff_subset
        · simp only [C, Function.update_of_ne hi]
          exact (hB_sub i).trans inter_subset_left
      · by_cases hxE : x ∈ E
        · have hxAE : x ∈ ⋃ i, B i := hB_all.symm ▸ ⟨hx, hxE⟩
          rcases mem_iUnion.mp hxAE with ⟨i, hxi⟩
          exact hsub_B i hxi
        · exact hsub_C ⟨hx, hxE⟩
    have hC_meas_eq : ∀ i, μ (C i) = δ := fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi]; simp only [C, Function.update_self]
        rw [measure_union (hB_dj_rem i₀) (hA.diff hE), hB_eq i₀ (Finset.mem_univ _)]
        change δ + r = δ
        rw [hr_eq, add_zero]
      · simp only [C, Function.update_of_ne hi]; exact hB_eq i (Finset.mem_univ _)
    let e : (Fin m → Bool) ≃ Fin (2 ^ m) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_bool])
    refine ⟨C ∘ e, Finset.univ, fun τ ↦ hC_meas _, fun τ₁ τ₂ hne ↦ hC_disj (e.injective.ne hne),
      ?_, fun τ ↦ hC_meas_eq _, ?_⟩
    · rw [← hC_union]; exact e.surjective.iUnion_comp C
    · have hun : (⋃ τ ∈ (Finset.univ : Finset (Fin m → Bool)), (C ∘ e) τ) = A := by
        simpa [e.surjective.iUnion_comp C] using hC_union
      rw [hun]
      have hsymm : (A ∩ E) ∆ A = A \ E := by
        ext x; simp only [mem_symmDiff, Set.mem_sdiff, mem_inter_iff]; tauto
      rw [hsymm]; change r ≤ δ; rw [hr_eq]; exact zero_le
  · have hk1_mem : k + 1 ∈ Finset.range (2 ^ m + 1) := Finset.mem_range.mpr (by omega)
    have hq_lt : q < ((k + 1 : ℕ) : ℝ≥0∞) * δ := by
      by_contra hge; push Not at hge
      have := Finset.le_max' Sk (k + 1) (Finset.mem_filter.mpr ⟨hk1_mem, hge⟩)
      omega
    let l : ℕ := 2 ^ m - k - 1
    have hkl : k + 1 + l = 2 ^ m := by omega
    have hpow_split : ((2 ^ m : ℕ) : ℝ≥0∞) * δ =
        ((k + 1 : ℕ) : ℝ≥0∞) * δ + (l : ℝ≥0∞) * δ := by
      rw [← hkl, Nat.cast_add, add_mul]
    have hl_le : (l : ℝ≥0∞) * δ ≤ r := by
      by_contra hlt; push Not at hlt
      exact (ENNReal.add_lt_add hq_lt hlt).ne (hsum.trans hpow_split)
    have hq_sub_lt : q - (k : ℝ≥0∞) * δ ≤ δ := by
      refine tsub_le_iff_left.mpr ?_
      have heq : (k : ℝ≥0∞) * δ + δ = ((k + 1 : ℕ) : ℝ≥0∞) * δ := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact heq ▸ hq_lt.le
    have hr_rem : (q - (k : ℝ≥0∞) * δ) + (r - (l : ℝ≥0∞) * δ) = δ := by
      have hk_ne : (k : ℝ≥0∞) * δ ≠ ∞ :=
        ((hk_le.trans (measure_mono inter_subset_left)).trans_lt hA_lt).ne
      have hl_ne : (l : ℝ≥0∞) * δ ≠ ∞ :=
        ((hl_le.trans (measure_mono sdiff_subset)).trans_lt hA_lt).ne
      have htot : ((q - (k : ℝ≥0∞) * δ) + (r - (l : ℝ≥0∞) * δ)) +
          ((k : ℝ≥0∞) * δ + (l : ℝ≥0∞) * δ) = δ + ((k : ℝ≥0∞) * δ + (l : ℝ≥0∞) * δ) := by
        calc ((q - (k : ℝ≥0∞) * δ) + (r - (l : ℝ≥0∞) * δ)) +
              ((k : ℝ≥0∞) * δ + (l : ℝ≥0∞) * δ)
            = ((q - (k : ℝ≥0∞) * δ) + (k : ℝ≥0∞) * δ) +
                ((r - (l : ℝ≥0∞) * δ) + (l : ℝ≥0∞) * δ) := by ring
          _ = q + r := by rw [tsub_add_cancel_of_le hk_le, tsub_add_cancel_of_le hl_le]
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * δ + (l : ℝ≥0∞) * δ := hsum.trans hpow_split
          _ = δ + ((k : ℝ≥0∞) * δ + (l : ℝ≥0∞) * δ) := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ring
      exact WithTop.add_right_cancel (ENNReal.add_ne_top.mpr ⟨hk_ne, hl_ne⟩) htot
    let t₁ : Fin k ⊕ Unit → ℝ≥0∞ := Sum.elim (fun _ ↦ δ) (fun _ ↦ q - (k : ℝ≥0∞) * δ)
    let t₂ : Fin l ⊕ Unit → ℝ≥0∞ := Sum.elim (fun _ ↦ δ) (fun _ ↦ r - (l : ℝ≥0∞) * δ)
    have hsum₁ : ∑ x : Fin k ⊕ Unit, t₁ x = μ (A ∩ E) := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, t₁, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul, Nat.cast_one,
        one_mul]
      rw [add_comm, tsub_add_cancel_of_le hk_le]
    have hsum₂ : ∑ x : Fin l ⊕ Unit, t₂ x = μ (A \ E) := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, t₂, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul, Nat.cast_one,
        one_mul]
      rw [add_comm, tsub_add_cancel_of_le hl_le]
    obtain ⟨B₁, hB₁_m, hB₁_d, hB₁_u, hB₁_e⟩ := IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
      (hA.inter hE) ((measure_mono inter_subset_left).trans_lt hA_lt)
      (Finset.univ_nonempty (α := Fin k ⊕ Unit)) hsum₁
    obtain ⟨B₂, hB₂_m, hB₂_d, hB₂_u, hB₂_e⟩ := IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
      (hA.diff hE) ((measure_mono sdiff_subset).trans_lt hA_lt)
      (Finset.univ_nonempty (α := Fin l ⊕ Unit)) hsum₂
    have hB₁_all : (⋃ x, B₁ x) = A ∩ E := by simpa using hB₁_u
    have hB₂_all : (⋃ x, B₂ x) = A \ E := by simpa using hB₂_u
    have hB₁_sub : ∀ x, B₁ x ⊆ A ∩ E := fun x ↦ hB₁_all ▸ subset_iUnion B₁ x
    have hB₂_sub : ∀ x, B₂ x ⊆ A \ E := fun x ↦ hB₂_all ▸ subset_iUnion B₂ x
    let C : Fin k ⊕ Unit ⊕ Fin l → Set X := fun
      | .inl i => B₁ (.inl i)
      | .inr (.inl ()) => B₁ (.inr ()) ∪ B₂ (.inr ())
      | .inr (.inr j) => B₂ (.inl j)
    have hC_meas : ∀ x, MeasurableSet (C x) := by
      rintro (i | ⟨⟨⟩ | j⟩)
      · exact hB₁_m (.inl i) (Finset.mem_univ _)
      · exact (hB₁_m (.inr ()) (Finset.mem_univ _)).union (hB₂_m (.inr ()) (Finset.mem_univ _))
      · exact hB₂_m (.inl j) (Finset.mem_univ _)
    have hAE_dj : Disjoint (A ∩ E) (A \ E) := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hC_disj : Pairwise (Disjoint on C) := by
      intro x y hxy
      rcases x with i₁ | (⟨⟩ | j₁) <;> rcases y with i₂ | (⟨⟩ | j₂)
      · exact hB₁_d (Finset.mem_univ _) (Finset.mem_univ _) (fun h ↦ hxy (by cases h; rfl))
      · exact disjoint_sup_right.mpr
          ⟨hB₁_d (Finset.mem_univ _) (Finset.mem_univ _) (by simp),
            hAE_dj.mono (hB₁_sub _) (hB₂_sub _)⟩
      · exact hAE_dj.mono (hB₁_sub _) (hB₂_sub _)
      · exact disjoint_sup_left.mpr
          ⟨hB₁_d (Finset.mem_univ _) (Finset.mem_univ _) (by simp),
            (hAE_dj.mono (hB₁_sub _) (hB₂_sub _)).symm⟩
      · exact (hxy rfl).elim
      · exact disjoint_sup_left.mpr
          ⟨hAE_dj.mono (hB₁_sub _) (hB₂_sub _),
            hB₂_d (Finset.mem_univ _) (Finset.mem_univ _) (by simp)⟩
      · exact (hAE_dj.mono (hB₁_sub _) (hB₂_sub _)).symm
      · exact disjoint_sup_right.mpr
          ⟨(hAE_dj.mono (hB₁_sub _) (hB₂_sub _)).symm,
            hB₂_d (Finset.mem_univ _) (Finset.mem_univ _) (by simp)⟩
      · exact hB₂_d (Finset.mem_univ _) (Finset.mem_univ _) (fun h ↦ hxy (by cases h; rfl))
    have hC_union : (⋃ x, C x) = A := by
      refine Subset.antisymm (iUnion_subset ?_) fun a ha ↦ ?_
      · rintro (i | ⟨⟨⟩ | j⟩)
        · exact (hB₁_sub _).trans inter_subset_left
        · exact union_subset ((hB₁_sub _).trans inter_subset_left)
            ((hB₂_sub _).trans sdiff_subset)
        · exact (hB₂_sub _).trans sdiff_subset
      · by_cases haE : a ∈ E
        · rcases mem_iUnion.mp (hB₁_all.symm ▸ ⟨ha, haE⟩ : a ∈ ⋃ x, B₁ x) with ⟨i | ⟨⟩, hai⟩
          · exact mem_iUnion.mpr ⟨.inl i, hai⟩
          · exact mem_iUnion.mpr ⟨.inr (.inl ()), Or.inl hai⟩
        · rcases mem_iUnion.mp (hB₂_all.symm ▸ ⟨ha, haE⟩ : a ∈ ⋃ x, B₂ x) with ⟨j | ⟨⟩, haj⟩
          · exact mem_iUnion.mpr ⟨.inr (.inr j), haj⟩
          · exact mem_iUnion.mpr ⟨.inr (.inl ()), Or.inr haj⟩
    have hC_eq : ∀ x, μ (C x) = δ := by
      rintro (i | ⟨⟨⟩ | j⟩)
      · exact hB₁_e (.inl i) (Finset.mem_univ _)
      · have hdj : Disjoint (B₁ (.inr ())) (B₂ (.inr ())) := hAE_dj.mono (hB₁_sub _) (hB₂_sub _)
        rw [measure_union hdj (hB₂_m (.inr ()) (Finset.mem_univ _)),
          hB₁_e (.inr ()) (Finset.mem_univ _), hB₂_e (.inr ()) (Finset.mem_univ _)]
        exact hr_rem
      · exact hB₂_e (.inl j) (Finset.mem_univ _)
    let e : (Fin m → Bool) ≃ Fin k ⊕ Unit ⊕ Fin l :=
      Fintype.equivOfCardEq (by simp [Fintype.card_bool]; omega)
    let good : Finset (Fin m → Bool) :=
      Finset.univ.filter fun τ ↦ ∃ i : Fin k, e τ = .inl i
    refine ⟨C ∘ e, good, fun τ ↦ hC_meas _, fun τ₁ τ₂ hne ↦ hC_disj (e.injective.ne hne),
      (e.surjective.iUnion_comp C).trans hC_union, fun τ ↦ hC_eq _, ?_⟩
    have hgood_eq : (⋃ τ ∈ good, (C ∘ e) τ) = ⋃ i : Fin k, B₁ (.inl i) := by
      ext a; simp only [good, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      refine ⟨?_, fun ⟨i, hai⟩ ↦ ⟨e.symm (.inl i), ⟨i, e.apply_symm_apply _⟩, by
        simp [C, hai]⟩⟩
      rintro ⟨τ, ⟨i, hi⟩, hτ⟩
      exact ⟨i, by simpa [C, hi] using hτ⟩
    have hsymm : (A ∩ E) ∆ (⋃ i : Fin k, B₁ (.inl i)) = B₁ (.inr ()) := by
      have hdisj : Disjoint (⋃ i : Fin k, B₁ (.inl i)) (B₁ (.inr ())) :=
        disjoint_iUnion_left.mpr fun i ↦
          hB₁_d (Finset.mem_univ _) (Finset.mem_univ _) (by simp)
      have hunion : (⋃ i : Fin k, B₁ (.inl i)) ∪ B₁ (.inr ()) = A ∩ E := by
        rw [← hB₁_all]; ext a; simp only [mem_union, mem_iUnion]
        exact ⟨by rintro (⟨i, h⟩ | h); exacts [⟨.inl i, h⟩, ⟨.inr (), h⟩],
          by rintro ⟨i | ⟨⟩, h⟩; exacts [Or.inl ⟨i, h⟩, Or.inr h]⟩
      ext a; simp only [mem_symmDiff]
      constructor
      · rintro (⟨ha1, ha2⟩ | ha)
        · have := hunion.symm ▸ ha1; exact this.resolve_left ha2
        · exact False.elim (ha.2 (hunion ▸ Or.inl ha.1))
      · intro ha; left; exact ⟨hunion ▸ Or.inr ha, fun h ↦ hdisj.le_bot ⟨h, ha⟩⟩
    rw [hgood_eq, hsymm, hB₁_e (.inr ()) (Finset.mem_univ _)]
    exact hq_sub_lt

private noncomputable def refineApprox {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsAtomless μ] {N : ℕ} (P : DyadicPartition μ N) (E : Set X) (hE : MeasurableSet E)
    (m : ℕ) :
    Σ' (Q : DyadicPartition μ (N + m)) (U : Finset (Fin (N + m) → Bool)),
      (∀ i : Fin N, Q.genSet (Fin.castAdd m i) = P.genSet i) ∧
      μ (E ∆ (⋃ σ' ∈ U, Q.atoms σ')) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  classical
  let splitL : (Fin (N + m) → Bool) → (Fin N → Bool) := fun σ' i ↦ σ' (Fin.castAdd m i)
  let splitR : (Fin (N + m) → Bool) → (Fin m → Bool) := fun σ' j ↦ σ' (Fin.natAdd N j)
  let joinLR : (Fin N → Bool) → (Fin m → Bool) → (Fin (N + m) → Bool) := fun σ τ ↦
    Fin.addCases σ τ
  have hjoinL : ∀ σ τ, splitL (joinLR σ τ) = σ := fun σ τ ↦ funext fun i ↦
    Fin.addCases_left i
  have hjoinR : ∀ σ τ, splitR (joinLR σ τ) = τ := fun σ τ ↦ funext fun j ↦
    Fin.addCases_right j
  choose Q good hQ_m hQ_d hQ_u hQ_vol hQ_err using fun σ : Fin N → Bool ↦
    exists_split_atom_approx (P.measurableSet_atoms σ) hE N m (P.measure_atoms σ)
  let Q' : DyadicPartition μ (N + m) :=
    { atoms := fun σ' ↦ Q (splitL σ') (splitR σ')
      measurableSet_atoms := fun σ' ↦ hQ_m (splitL σ') (splitR σ')
      pairwiseDisjoint_atoms := fun σ₁ σ₂ hne ↦ by
        by_cases hL : splitL σ₁ = splitL σ₂
        · have hR : splitR σ₁ ≠ splitR σ₂ := fun hR ↦ hne <| funext fun k ↦ by
            cases k using Fin.addCases with
            | left i => exact congrFun hL i
            | right j => exact congrFun hR j
          change Disjoint (Q (splitL σ₁) (splitR σ₁)) (Q (splitL σ₂) (splitR σ₂))
          rw [hL]; exact hQ_d (splitL σ₂) hR
        · have hsub₁ : Q (splitL σ₁) (splitR σ₁) ⊆ P.atoms (splitL σ₁) :=
            hQ_u (splitL σ₁) ▸ subset_iUnion _ (splitR σ₁)
          have hsub₂ : Q (splitL σ₂) (splitR σ₂) ⊆ P.atoms (splitL σ₂) :=
            hQ_u (splitL σ₂) ▸ subset_iUnion _ (splitR σ₂)
          exact (P.pairwiseDisjoint_atoms hL).mono hsub₁ hsub₂
      iUnion_atoms := by
        rw [← P.iUnion_atoms]
        ext x; simp only [mem_iUnion]
        refine ⟨fun ⟨σ', hx⟩ ↦ ⟨splitL σ', hQ_u (splitL σ') ▸ mem_iUnion.mpr ⟨splitR σ', hx⟩⟩,
          fun ⟨σ, hx⟩ ↦ ?_⟩
        rcases mem_iUnion.mp ((hQ_u σ).symm ▸ hx) with ⟨τ, hxτ⟩
        exact ⟨joinLR σ τ, by rwa [hjoinL, hjoinR]⟩
      measure_atoms := fun σ' ↦ hQ_vol (splitL σ') (splitR σ') }
  let U : Finset (Fin (N + m) → Bool) :=
    Finset.univ.filter fun σ' ↦ splitR σ' ∈ good (splitL σ')
  refine ⟨Q', U, fun i ↦ ?_, ?_⟩
  · ext x; simp only [DyadicPartition.genSet, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨σ', hσ', hx⟩
      refine ⟨splitL σ', hσ', ?_⟩
      exact (hQ_u (splitL σ')).symm ▸ mem_iUnion.mpr ⟨splitR σ', hx⟩
    · rintro ⟨σ, hσ, hx⟩
      rcases mem_iUnion.mp ((hQ_u σ).symm ▸ hx) with ⟨τ, hxτ⟩
      refine ⟨joinLR σ τ, ?_, ?_⟩
      · simp [joinLR, Fin.addCases_left, hσ]
      · simpa [Q', hjoinL, hjoinR] using hxτ
  · have hE_eq : E = ⋃ σ : Fin N → Bool, (P.atoms σ ∩ E) := by
      rw [← iUnion_inter, P.iUnion_atoms, univ_inter]
    have hU_eq : (⋃ σ' ∈ U, Q'.atoms σ') = ⋃ σ : Fin N → Bool, ⋃ τ ∈ good σ, Q σ τ := by
      ext x
      simp only [U, Q', mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun ⟨σ', hmem, hx⟩ ↦ ⟨splitL σ', splitR σ', hmem, hx⟩,
        fun ⟨σ, τ, hmem, hx⟩ ↦ ⟨joinLR σ τ, by rwa [hjoinL, hjoinR], by rwa [hjoinL, hjoinR]⟩⟩
    rw [hE_eq, hU_eq]
    have hsum_err : ∑ _ : Fin N → Bool, (1 / 2 : ℝ≥0∞) ^ (N + m) = (1 / 2 : ℝ≥0∞) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc,
        ← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow,
        one_mul]
    calc μ ((⋃ σ, (P.atoms σ ∩ E)) ∆ (⋃ σ, ⋃ τ ∈ good σ, Q σ τ))
        ≤ μ (⋃ σ, (P.atoms σ ∩ E) ∆ (⋃ τ ∈ good σ, Q σ τ)) :=
          measure_mono Set.iUnion_symmDiff_iUnion_subset
      _ ≤ ∑ σ : Fin N → Bool, μ ((P.atoms σ ∩ E) ∆ (⋃ τ ∈ good σ, Q σ τ)) :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _ : Fin N → Bool, (1 / 2 : ℝ≥0∞) ^ (N + m) :=
          Finset.sum_le_sum fun σ _ ↦ hQ_err σ
      _ = (1 / 2 : ℝ≥0∞) ^ m := hsum_err

/-- For every atomless probability space `(X, μ)` and every `N : ℕ`, there exists a mutually
independent family `f : Fin N → MeasureAlgebra μ` of measure `1 / 2`. -/
theorem exists_isIndepHalf_fin_of_isAtomless {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [IsAtomless μ] (N : ℕ) :
    ∃ f : Fin N → MeasureAlgebra μ, MeasureAlgebra.IsIndepHalf μ f := by
  have hsum : ∑ _ : Fin N → Bool, (1 / 2 : ℝ≥0∞) ^ N = μ Set.univ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, one_div,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, measure_univ]
  obtain ⟨B, hB_m, hB_d, hB_u, hB_e⟩ := IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
    MeasurableSet.univ (measure_lt_top μ Set.univ) (Finset.univ_nonempty (α := Fin N → Bool)) hsum
  let P : DyadicPartition μ N :=
    { atoms := B
      measurableSet_atoms := fun σ ↦ hB_m σ (Finset.mem_univ _)
      pairwiseDisjoint_atoms := fun _ _ hne ↦ hB_d (Finset.mem_univ _) (Finset.mem_univ _) hne
      iUnion_atoms := by simpa using hB_u
      measure_atoms := fun σ ↦ hB_e σ (Finset.mem_univ _) }
  exact ⟨P.genClass, P.isIndepHalf_genClass⟩

/-! ### 3. Countable Carathéodory Theorem via Iterative Dyadic Approximation -/

private def dyadicLen : ℕ → ℕ
  | 0 => 0
  | k + 1 => dyadicLen k + (k + 1)

private lemma dyadicLen_succ (k : ℕ) : dyadicLen (k + 1) = dyadicLen k + (k + 1) := rfl

private lemma dyadicLen_mono : Monotone dyadicLen :=
  monotone_nat_of_le_succ fun k ↦ by rw [dyadicLen_succ]; omega

private lemma le_dyadicLen (k : ℕ) : k ≤ dyadicLen k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [dyadicLen_succ]; omega

private noncomputable def dyadicChain {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [IsAtomless μ] (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k)) :
    ∀ k : ℕ, DyadicPartition μ (dyadicLen k)
  | 0 => DyadicPartition.base μ
  | k + 1 => (refineApprox (dyadicChain μ E hE k) (E k) (hE k) (k + 1)).1

private lemma dyadicChain_genSet_add {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [IsAtomless μ] (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k))
    (k d n : ℕ) (hk : n < dyadicLen k) (hd : n < dyadicLen (k + d)) :
    (dyadicChain μ E hE (k + d)).genSet ⟨n, hd⟩ = (dyadicChain μ E hE k).genSet ⟨n, hk⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hkd : n < dyadicLen (k + d) :=
      Nat.lt_of_lt_of_le hk (dyadicLen_mono (Nat.le_add_right k d))
    have hstep := (refineApprox (dyadicChain μ E hE (k + d)) (E (k + d)) (hE (k + d))
      (k + d + 1)).2.2.1 ⟨n, hkd⟩
    rw [show Fin.castAdd (k + d + 1) ⟨n, hkd⟩ = ⟨n, hd⟩ from Fin.ext rfl] at hstep
    exact hstep.trans (ih hkd)

private lemma dyadicChain_genSet_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [IsAtomless μ] (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k))
    (k₁ k₂ n : ℕ) (h₁ : n < dyadicLen k₁) (h₂ : n < dyadicLen k₂) :
    (dyadicChain μ E hE k₁).genSet ⟨n, h₁⟩ = (dyadicChain μ E hE k₂).genSet ⟨n, h₂⟩ := by
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (dyadicChain_genSet_add μ E hE k₁ d n h₁ h₂).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact dyadicChain_genSet_add μ E hE k₂ d n h₂ h₁

/-- **Carathéodory's countable generator theorem**: every atomless probability space `(X, μ)` with
`maharamType μ ≤ ℵ₀` admits a mutually independent sequence `f : ℕ → MeasureAlgebra μ` of measure
`1 / 2` that $\sigma$-generates `MeasureAlgebra μ`. -/
theorem exists_isIndepHalf_nat_of_isAtomless {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (hle : MeasureAlgebra.maharamType μ ≤ ℵ₀) :
    ∃ f : ℕ → MeasureAlgebra μ,
      MeasureAlgebra.IsIndepHalf μ f ∧ MeasureAlgebra.IsSigmaGenerating (Set.range f) := by
  classical
  obtain ⟨S, hS_gen, hS_card⟩ := MeasureAlgebra.exists_isSigmaGenerating_card_eq_maharamType μ
  have : Countable S := Cardinal.mk_le_aleph0_iff.mp (hS_card.le.trans hle)
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have h0 : MeasureAlgebra.maharamType μ = 0 := by rw [← hS_card, hEmp]; simp
    have _ : BooleanAlgebra.IsAtomless (MeasureAlgebra μ) := MeasureAlgebra.isAtomless_iff.mpr ‹_›
    have hinf := MeasureAlgebra.aleph0_le_maharamType_of_isAtomless (μ := μ)
    rw [h0] at hinf
    exact (Cardinal.aleph0_pos.not_ge hinf)
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨g, hg⟩ := exists_surjective_nat S
  let e₀ : ℕ → MeasureAlgebra μ := fun m ↦ (g m).1
  let eSeq : ℕ → MeasureAlgebra μ := fun n ↦ e₀ (Nat.unpair n).1
  have hexE : ∀ k : ℕ, ∃ E : Set X, ∃ hE : MeasurableSet E,
      MeasureAlgebra.mk μ E hE = eSeq k := fun k ↦ by
    obtain ⟨⟨E, hE⟩, he⟩ := MeasureAlgebra.ofMeasurableSubtype_surjective μ (eSeq k)
    exact ⟨E, hE, (MeasureAlgebra.ofMeasurableSubtype_apply μ ⟨E, hE⟩).symm.trans he⟩
  choose E₀ hE₀_m hE₀_eq using hexE
  let chain := dyadicChain μ E₀ hE₀_m
  let f : ℕ → MeasureAlgebra μ := fun n ↦
    (chain (n + 1)).genClass ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_dyadicLen (n + 1))⟩
  have hf_eq : ∀ (k : ℕ) (i : Fin (dyadicLen k)), (chain k).genClass i = f i.1 := fun k i ↦ by
    simp only [f, DyadicPartition.genClass]
    congr 1
    exact dyadicChain_genSet_eq μ E₀ hE₀_m k (i.1 + 1) i.1 i.2
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (le_dyadicLen (i.1 + 1)))
  refine ⟨f, ?_, ?_⟩
  · rw [MeasureAlgebra.isIndepHalf_iff]
    intro F σ
    let k : ℕ := F.sup id + 1
    have hlt_k : ∀ n ∈ F, n < dyadicLen k := fun n hn ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) (le_dyadicLen k)
    let G : Finset (Fin (dyadicLen k)) := Finset.univ.filter fun i : Fin (dyadicLen k) ↦ i.1 ∈ F
    let eFG : G ≃ F :=
      { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun n ↦ ⟨⟨n.1, hlt_k n.1 n.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, n.2⟩⟩
        left_inv := fun i ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun n ↦ Subtype.ext rfl }
    have hcard : G.card = F.card := by
      rw [← Fintype.card_coe G, ← Fintype.card_coe F, Fintype.card_congr eFG]
    have hinf_eq : (F.inf fun n ↦ if σ n then f n else (f n)ᶜ) =
        G.inf fun i ↦ if σ i.1 then (chain k).genClass i else ((chain k).genClass i)ᶜ := by
      refine le_antisymm (Finset.le_inf fun i hi ↦ ?_) (Finset.le_inf fun n hn ↦ ?_)
      · rw [hf_eq k i]
        exact Finset.inf_le (Finset.mem_filter.mp hi).2
      · have hiG : (⟨n, hlt_k n hn⟩ : Fin (dyadicLen k)) ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        simpa [hf_eq k ⟨n, hlt_k n hn⟩] using
          Finset.inf_le (f := fun i : Fin (dyadicLen k) ↦
            if σ i.1 then (chain k).genClass i else ((chain k).genClass i)ᶜ) hiG
    rw [hinf_eq, ← hcard]
    exact (MeasureAlgebra.isIndepHalf_iff μ (chain k).genClass).mp
      (chain k).isIndepHalf_genClass G (fun i ↦ σ i.1)
  · rw [MeasureAlgebra.isSigmaGenerating_iff]
    refine top_unique ?_
    rw [← MeasureAlgebra.isSigmaGenerating_iff.mp hS_gen,
      MeasureAlgebra.sigmaSubalgebraGenerated_le_iff]
    rintro a ha
    have ha' : a ∈ S := ha
    obtain ⟨m, hm⟩ := hg ⟨a, ha'⟩
    have hga : e₀ m = a := congrArg Subtype.val hm
    rw [← hga]
    let b : ℕ → MeasureAlgebra μ := fun j ↦
      let n := Nat.pair m j
      let step := refineApprox (chain n) (E₀ n) (hE₀_m n) (n + 1)
      MeasureAlgebra.mk μ (⋃ σ' ∈ step.2.1, (chain (n + 1)).atoms σ')
        (Finset.measurableSet_biUnion step.2.1 fun σ' _ ↦
          (chain (n + 1)).measurableSet_atoms σ')
    have hb_mem : ∀ j, b j ∈ MeasureAlgebra.sigmaSubalgebraGenerated (Set.range f) := fun j ↦ by
      let n := Nat.pair m j
      have hsub : MeasureAlgebra.sigmaSubalgebraGenerated (Set.range (chain (n + 1)).genClass) ≤
          MeasureAlgebra.sigmaSubalgebraGenerated (Set.range f) := by
        rw [MeasureAlgebra.sigmaSubalgebraGenerated_le_iff]
        rintro _ ⟨i, rfl⟩
        exact MeasureAlgebra.subset_sigmaSubalgebraGenerated _ ⟨i.1, (hf_eq (n + 1) i).symm⟩
      exact hsub ((chain (n + 1)).biUnion_atoms_mem_sigmaSubalgebraGenerated _)
    have hb_tend : Tendsto b atTop (𝓝 (e₀ m)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hbound : ∀ j : ℕ, dist (b j) (e₀ m) ≤ (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
        let n := Nat.pair m j
        have he_eq : e₀ m = MeasureAlgebra.mk μ (E₀ n) (hE₀_m n) := by
          have hs : eSeq n = e₀ m := by simp [eSeq, n, Nat.unpair_pair]
          exact hs.symm.trans (hE₀_eq n).symm
        let step := refineApprox (chain n) (E₀ n) (hE₀_m n) (n + 1)
        have hstep_meas : μ (E₀ n ∆ ⋃ σ' ∈ step.2.1, (chain (n + 1)).atoms σ') ≤
            (1 / 2 : ℝ≥0∞) ^ (n + 1) := step.2.2.2
        have hdist_eq : dist (b j) (e₀ m) =
            (μ (E₀ n ∆ ⋃ σ' ∈ step.2.1, (chain (n + 1)).atoms σ')).toReal := by
          change dist (MeasureAlgebra.mk μ (⋃ σ' ∈ step.2.1, (chain (n + 1)).atoms σ') _) _ = _
          rw [he_eq, MeasureAlgebra.dist_mk_mk, symmDiff_comm, measureReal_def]
        rw [hdist_eq]
        have htoReal : (μ (E₀ n ∆ ⋃ σ' ∈ step.2.1, (chain (n + 1)).atoms σ')).toReal ≤
            ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal :=
          ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) hstep_meas
        have hp_eq : ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
          simp
        have hle_j : j + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.right_le_pair m j)
        exact htoReal.trans (hp_eq ▸ pow_le_pow_of_le_one (by positivity) (by norm_num) hle_j)
      have ht0 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact squeeze_zero (fun _ ↦ dist_nonneg) hbound ht0
    exact MeasureAlgebra.mem_sigmaSubalgebraGenerated_of_tendsto hb_mem hb_tend

end Maharam
end PaperLib.MeasureTheory
