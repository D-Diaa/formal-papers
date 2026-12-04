/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.InformationTheory.Coding.SumRankMetric
public import PaperLib.InformationTheory.Coding.NetworkCoding.Channel
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.InformationTheory.Hamming
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Network Channels and Sum-Rank Weight Splitting

This module (`PaperLib.InformationTheory.Coding.NetworkCoding.LinearChannels`) establishes
weight-splitting theorems for Hamming, matrix rank, and sum-rank weights, and instantiates the
generalized network channel and code framework from
`PaperLib.InformationTheory.Coding.NetworkCoding.Channel` on the four standard linear coding and
network coding channel families:

1. **Weight-splitting theorems**:
   - `PaperLib.InformationTheory.hammingNorm_eq_add_exists_add`: any finite-support word whose
     Hamming weight splits as `c₁ + c₂` decomposes as a sum `z₁ + z₂` of words of Hamming
     weights `c₁` and `c₂`.
   - `PaperLib.InformationTheory.exists_add_of_rank_eq_add`: any matrix over a field whose column
     rank splits as `c₁ + c₂` decomposes as a sum `z₁ + z₂` of matrices of ranks `c₁` and `c₂`.
2. **Sum-rank weight (`PaperLib.InformationTheory.sumRankWeight`)**:
   - Blockwise sum of matrix column ranks across a finite shot index `ι`, factored via a
     transparent compatibility shim onto `SumRankMetric.sumRankWeight` (from
     `PaperLib.InformationTheory.Coding.SumRankMetric`), together with
     `PaperLib.InformationTheory.sumRankWeight_def`,
     `PaperLib.InformationTheory.sumRankWeight_zero`,
     `PaperLib.InformationTheory.sumRankWeight_eq_zero_iff`,
     `PaperLib.InformationTheory.sumRankWeight_add_le`,
     `PaperLib.InformationTheory.sumRankWeight_neg`, and
     `PaperLib.InformationTheory.exists_add_of_sumRankWeight_eq_add`.
3. **Concrete $F$-linear network channel and code families**:
   - Classical Hamming block channel and linear block codes
     (`PaperLib.InformationTheory.hammingBlockChannel`,
     `PaperLib.InformationTheory.hammingBlockCode`,
     `PaperLib.InformationTheory.isLinearChannel_hammingBlockChannel`,
     `PaperLib.InformationTheory.isLinearCode_hammingBlockCode`).
   - Coherent linear network channel and codes
     (`PaperLib.InformationTheory.coherentLinearNetworkChannel`,
     `PaperLib.InformationTheory.coherentLinearNetworkCode`,
     `PaperLib.InformationTheory.isLinearChannel_coherentLinearNetworkChannel`,
     `PaperLib.InformationTheory.isLinearCode_coherentLinearNetworkCode`).
   - Rank-metric non-coherent linear network channel and codes
     (`PaperLib.InformationTheory.rankMetricNetworkChannel`,
     `PaperLib.InformationTheory.rankMetricNetworkCode`,
     `PaperLib.InformationTheory.isLinearChannel_rankMetricNetworkChannel`,
     `PaperLib.InformationTheory.isLinearCode_rankMetricNetworkCode`).
   - Multi-shot sum-rank non-coherent linear network channel and codes
     (`PaperLib.InformationTheory.sumRankNetworkChannel`,
     `PaperLib.InformationTheory.sumRankNetworkCode`,
     `PaperLib.InformationTheory.isLinearChannel_sumRankNetworkChannel`,
     `PaperLib.InformationTheory.isLinearCode_sumRankNetworkCode`).
4. **Concrete non-vacuity checks over `ZMod 2`**:
   - Verified privately for each of the four linear network code families over `ZMod 2`.

## Main declarations

- `PaperLib.InformationTheory.hammingNorm_eq_add_exists_add`,
  `PaperLib.InformationTheory.exists_add_of_rank_eq_add`: additive weight-splitting theorems for
  Hamming weight and matrix rank.
- `PaperLib.InformationTheory.matrix_rank_eq_zero_iff`: characterization of rank-zero matrices.
- `PaperLib.InformationTheory.sumRankWeight`, `PaperLib.InformationTheory.sumRankWeight_def`,
  `PaperLib.InformationTheory.sumRankWeight_zero`,
  `PaperLib.InformationTheory.sumRankWeight_eq_zero_iff`,
  `PaperLib.InformationTheory.sumRankWeight_add_le`, `PaperLib.InformationTheory.sumRankWeight_neg`,
  `PaperLib.InformationTheory.exists_add_of_sumRankWeight_eq_add`: sum-rank weight API and
  splitting.
- `PaperLib.InformationTheory.hammingBlockChannel`, `PaperLib.InformationTheory.hammingBlockCode`,
  `PaperLib.InformationTheory.isLinearChannel_hammingBlockChannel`,
  `PaperLib.InformationTheory.isLinearCode_hammingBlockCode`: classical Hamming block channel and
  codes.
- `PaperLib.InformationTheory.coherentLinearNetworkChannel`,
  `PaperLib.InformationTheory.coherentLinearNetworkCode`,
  `PaperLib.InformationTheory.isLinearChannel_coherentLinearNetworkChannel`,
  `PaperLib.InformationTheory.isLinearCode_coherentLinearNetworkCode`: coherent linear network
  channel and codes.
- `PaperLib.InformationTheory.rankMetricNetworkChannel`,
  `PaperLib.InformationTheory.rankMetricNetworkCode`,
  `PaperLib.InformationTheory.isLinearChannel_rankMetricNetworkChannel`,
  `PaperLib.InformationTheory.isLinearCode_rankMetricNetworkCode`: rank-metric non-coherent linear
  network channel and codes.
- `PaperLib.InformationTheory.sumRankNetworkChannel`,
  `PaperLib.InformationTheory.sumRankNetworkCode`,
  `PaperLib.InformationTheory.isLinearChannel_sumRankNetworkChannel`,
  `PaperLib.InformationTheory.isLinearCode_sumRankNetworkCode`: sum-rank multi-shot non-coherent
  linear network channel and codes.
-/

public section

namespace PaperLib.InformationTheory

section WeightSplitting

/-- Any word `z : ι → A` whose Hamming weight splits as `c₁ + c₂` decomposes as a sum `z₁ + z₂`
of words of Hamming weights `c₁` and `c₂`. -/
theorem hammingNorm_eq_add_exists_add {ι A : Type*} [Fintype ι] [AddCommGroup A] [DecidableEq A]
    (z : ι → A) {c₁ c₂ : ℕ} (hc : c₁ + c₂ = hammingNorm z) :
    ∃ z₁ z₂ : ι → A, hammingNorm z₁ = c₁ ∧ hammingNorm z₂ = c₂ ∧ z₁ + z₂ = z := by
  classical
  let S : Finset ι := (Function.support z).toFinset
  have hS : S.card = hammingNorm z :=
    (TauCeti.hammingNorm_eq_card_toFinset_support z).symm
  obtain ⟨s₁, hs₁sub, hs₁card⟩ :=
    Finset.exists_subset_card_eq (show c₁ ≤ S.card from by omega)
  let z₁ : ι → A := fun i => if i ∈ s₁ then z i else 0
  let z₂ : ι → A := fun i => if i ∈ s₁ then 0 else z i
  have hsupp₁ : Function.support z₁ = (s₁ : Set ι) := by
    ext i
    by_cases hi : i ∈ s₁
    · have hzi : z i ≠ 0 := Set.mem_toFinset.mp (hs₁sub hi)
      simp [z₁, hi, hzi]
    · simp [z₁, hi]
  have hz₁ : hammingNorm z₁ = c₁ := by
    rw [TauCeti.hammingNorm_eq_ncard_support, hsupp₁, Set.ncard_coe_finset, hs₁card]
  have hadd : z₁ + z₂ = z := by
    ext i
    by_cases hi : i ∈ s₁ <;> simp [z₁, z₂, hi]
  have hdisj : Disjoint (Function.support z₁) (Function.support z₂) := by
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    by_cases hi : i ∈ s₁
    · exact hi₂ (by simp [z₂, hi])
    · exact hi₁ (by simp [z₁, hi])
  have hsum := TauCeti.hammingNorm_add_of_disjoint hdisj
  rw [hadd] at hsum
  exact ⟨z₁, z₂, hz₁, by omega, hadd⟩

private lemma span_cols_eq_range_comp {F m u : Type*} [Field F] [Finite u]
    {z : Matrix m u F} {W : Submodule F (m → F)}
    (hW : W = Submodule.span F (Set.range z.col))
    (p : W →ₗ[F] W) (M : Matrix m u F)
    (hcol : ∀ j : u, M.col j = W.subtype (p ⟨z.col j, hW ▸ Submodule.subset_span ⟨j, rfl⟩⟩)) :
    Submodule.span F (Set.range M.col) = LinearMap.range (W.subtype.comp p) := by
  have _ : Fintype u := Fintype.ofFinite u
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨z.col j, hW ▸ Submodule.subset_span ⟨j, rfl⟩⟩, (hcol j).symm⟩
  · rintro _ ⟨v, rfl⟩
    have hvW : (v : m → F) ∈ Submodule.span F (Set.range z.col) := hW ▸ v.2
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvW
    have hv_eq : v = a.sum fun j c => c • ⟨z.col j, hW ▸ Submodule.subset_span ⟨j, rfl⟩⟩ := by
      ext i
      have hi := congrFun ha i
      simpa [Finsupp.sum] using hi.symm
    rw [LinearMap.comp_apply, hv_eq, map_finsuppSum, map_finsuppSum]
    refine Submodule.sum_mem _ fun j _ => ?_
    dsimp only
    rw [map_smul, map_smul, ← hcol j]
    exact Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Any matrix `z : Matrix m u F` over a field whose rank splits as `c₁ + c₂` decomposes as a
sum `z₁ + z₂` of matrices of ranks `c₁` and `c₂`. -/
theorem exists_add_of_rank_eq_add {F m u : Type*} [Field F] [Fintype u]
    (z : Matrix m u F) {c₁ c₂ : ℕ} (hc : c₁ + c₂ = z.rank) :
    ∃ z₁ z₂ : Matrix m u F, z₁.rank = c₁ ∧ z₂.rank = c₂ ∧ z₁ + z₂ = z := by
  let W : Submodule F (m → F) := Submodule.span F (Set.range z.col)
  let _ : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range z.col)
  have hW : Module.finrank F W = c₁ + c₂ := by
    rw [← z.rank_eq_finrank_span_cols, hc]
  let b : Module.Basis (Fin (c₁ + c₂)) F W := Module.finBasisOfFinrankEq F W hW
  let p₁ : W →ₗ[F] W :=
    { toFun := fun v => ∑ i : Fin c₁, b.repr v (Fin.castAdd c₂ i) • b (Fin.castAdd c₂ i)
      map_add' := fun x y => by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  let p₂ : W →ₗ[F] W :=
    { toFun := fun v => ∑ j : Fin c₂, b.repr v (Fin.natAdd c₁ j) • b (Fin.natAdd c₁ j)
      map_add' := fun x y => by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hp_add : ∀ v : W, p₁ v + p₂ v = v := fun v => by
    change (∑ i : Fin c₁, b.repr v (Fin.castAdd c₂ i) • b (Fin.castAdd c₂ i)) +
      (∑ j : Fin c₂, b.repr v (Fin.natAdd c₁ j) • b (Fin.natAdd c₁ j)) = v
    rw [← Fin.sum_univ_add (fun k : Fin (c₁ + c₂) => b.repr v k • b k), b.sum_repr]
  let colW : u → W := fun j => ⟨z.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let z₁ : Matrix m u F := Matrix.of fun i j => (p₁ (colW j) : m → F) i
  let z₂ : Matrix m u F := z - z₁
  have hz₁_col : ∀ j : u, z₁.col j = W.subtype (p₁ (colW j)) := fun j => rfl
  have hz₂_col : ∀ j : u, z₂.col j = W.subtype (p₂ (colW j)) := fun j => by
    have hsum : (W.subtype (p₁ (colW j))) + (W.subtype (p₂ (colW j))) = z.col j := by
      rw [← map_add, hp_add]
      rfl
    ext i
    have hi : (p₁ (colW j) : m → F) i + (p₂ (colW j) : m → F) i = z i j := congrFun hsum i
    change z i j - (p₁ (colW j) : m → F) i = (p₂ (colW j) : m → F) i
    rw [← hi, add_sub_cancel_left]
  have hrange₁ : LinearMap.range p₁ =
      Submodule.span F (Set.range fun i : Fin c₁ => b (Fin.castAdd c₂ i)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      change ∑ i : Fin c₁, b.repr v (Fin.castAdd c₂ i) • b (Fin.castAdd c₂ i) ∈ _
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro i
      refine ⟨b (Fin.castAdd c₂ i), ?_⟩
      change ∑ i' : Fin c₁,
        b.repr (b (Fin.castAdd c₂ i)) (Fin.castAdd c₂ i') • b (Fin.castAdd c₂ i') =
        b (Fin.castAdd c₂ i)
      rw [b.repr_self, Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        have hne : Fin.castAdd c₂ i' ≠ Fin.castAdd c₂ i :=
          (Fin.castAdd_injective c₁ c₂).ne hi'
        simp [hne]
      · simp
  have hrange₂ : LinearMap.range p₂ =
      Submodule.span F (Set.range fun j : Fin c₂ => b (Fin.natAdd c₁ j)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      change ∑ j : Fin c₂, b.repr v (Fin.natAdd c₁ j) • b (Fin.natAdd c₁ j) ∈ _
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro j
      refine ⟨b (Fin.natAdd c₁ j), ?_⟩
      change ∑ j' : Fin c₂,
        b.repr (b (Fin.natAdd c₁ j)) (Fin.natAdd c₁ j') • b (Fin.natAdd c₁ j') =
        b (Fin.natAdd c₁ j)
      rw [b.repr_self, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : Fin.natAdd c₁ j' ≠ Fin.natAdd c₁ j :=
          (@Fin.natAdd_injective c₂ c₁).ne hj'
        simp [hne]
      · simp
  have hli₁ : LinearIndependent F (fun i : Fin c₁ => b (Fin.castAdd c₂ i)) :=
    b.linearIndependent.comp (Fin.castAdd c₂) (Fin.castAdd_injective c₁ c₂)
  have hli₂ : LinearIndependent F (fun j : Fin c₂ => b (Fin.natAdd c₁ j)) :=
    b.linearIndependent.comp (Fin.natAdd c₁) (@Fin.natAdd_injective c₂ c₁)
  have hz₁_rank : z₁.rank = c₁ := by
    rw [z₁.rank_eq_finrank_span_cols, span_cols_eq_range_comp rfl p₁ z₁ hz₁_col,
      LinearMap.range_comp, Submodule.finrank_map_subtype_eq, hrange₁,
      finrank_span_eq_card hli₁, Fintype.card_fin]
  have hz₂_rank : z₂.rank = c₂ := by
    rw [z₂.rank_eq_finrank_span_cols, span_cols_eq_range_comp rfl p₂ z₂ hz₂_col,
      LinearMap.range_comp, Submodule.finrank_map_subtype_eq, hrange₂,
      finrank_span_eq_card hli₂, Fintype.card_fin]
  exact ⟨z₁, z₂, hz₁_rank, hz₂_rank, add_sub_cancel z₁ z⟩

end WeightSplitting

section SumRankWeight

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The sum-rank weight of a tuple of matrices `z : ∀ i, Matrix m (u i) F`, factored via a
transparent compatibility shim onto `SumRankMetric.sumRankWeight`. -/
noncomputable abbrev sumRankWeight {ι m : Type*} {u : ι → Type*} [Fintype ι] [∀ i, Fintype (u i)]
    {F : Type*} [Field F] (z : ∀ i, Matrix m (u i) F) : ℕ :=
  @SumRankMetric.sumRankWeight ι _ (fun _ => m) u _ F _ z

/-- Definitional unfolding of `sumRankWeight`. -/
lemma sumRankWeight_def {ι m : Type*} {u : ι → Type*} [Fintype ι] [∀ i, Fintype (u i)]
    {F : Type*} [Field F] (z : ∀ i, Matrix m (u i) F) :
    sumRankWeight z = ∑ i, (z i).rank :=
  @SumRankMetric.sumRankWeight_def ι _ (fun _ => m) u _ F _ z

-- `@[simp]` omitted: `sumRankWeight` is an `abbrev` for `@SumRankMetric.sumRankWeight ...`,
-- so `SumRankMetric.sumRankWeight_zero` already simplifies the LHS (`simpNF`).
/-- The zero tuple of matrices has sum-rank weight `0`. -/
lemma sumRankWeight_zero {ι m : Type*} {u : ι → Type*} [Fintype ι] [∀ i, Fintype (u i)]
    {F : Type*} [Field F] :
    sumRankWeight (0 : ∀ i, Matrix m (u i) F) = 0 :=
  @SumRankMetric.sumRankWeight_zero ι _ (fun _ => m) u _ F _ _

/-- A matrix over a field has rank `0` if and only if it is the zero matrix. -/
lemma matrix_rank_eq_zero_iff {F m n : Type*} [Field F] [Fintype n]
    (A : Matrix m n F) : A.rank = 0 ↔ A = 0 := by
  let _ : Module.Finite F (Submodule.span F (Set.range A.col)) :=
    Module.Finite.span_of_finite F (Set.finite_range A.col)
  rw [A.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot,
    Set.forall_mem_range]
  exact ⟨fun h => Matrix.ext fun i j => congrFun (h j) i, fun h j => by subst h; rfl⟩

-- `@[simp]` omitted: subsumed via `abbrev` by `SumRankMetric.sumRankWeight_eq_zero_iff` (`simpNF`).
/-- A tuple of matrices has sum-rank weight `0` if and only if every block is zero. -/
lemma sumRankWeight_eq_zero_iff {ι m : Type*} {u : ι → Type*} [Fintype ι] [∀ i, Fintype (u i)]
    {F : Type*} [Field F] (z : ∀ i, Matrix m (u i) F) :
    sumRankWeight z = 0 ↔ z = 0 :=
  @SumRankMetric.sumRankWeight_eq_zero_iff ι _ (fun _ => m) u _ F _ z

/-- Sum-rank weight is subadditive under blockwise matrix addition. -/
lemma sumRankWeight_add_le {ι m : Type*} {u : ι → Type*} [Fintype ι] [∀ i, Fintype (u i)]
    {F : Type*} [Field F] (z₁ z₂ : ∀ i, Matrix m (u i) F) :
    sumRankWeight (z₁ + z₂) ≤ sumRankWeight z₁ + sumRankWeight z₂ :=
  @SumRankMetric.sumRankWeight_add_le ι _ (fun _ => m) u _ F _ z₁ z₂

-- `@[simp]` omitted: subsumed via `abbrev` by `SumRankMetric.sumRankWeight_neg` (`simpNF`).
/-- Negation preserves sum-rank weight. -/
lemma sumRankWeight_neg {ι m : Type*} {u : ι → Type*} [Fintype ι] [∀ i, Fintype (u i)]
    {F : Type*} [Field F] (z : ∀ i, Matrix m (u i) F) :
    sumRankWeight (-z) = sumRankWeight z :=
  @SumRankMetric.sumRankWeight_neg ι _ (fun _ => m) u _ F _ z

private lemma exists_add_of_sum_eq_add {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : ∀ c₁ c₂ : ℕ, c₁ + c₂ = ∑ i ∈ s, f i →
    ∃ e d : ι → ℕ, (∀ i ∈ s, e i + d i = f i) ∧ ∑ i ∈ s, e i = c₁ ∧ ∑ i ∈ s, d i = c₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c₁ c₂ hc
    simp only [Finset.sum_empty, Nat.add_eq_zero_iff] at hc
    exact ⟨fun _ => 0, fun _ => 0, fun _ h => by simp at h, by simp [hc.1], by simp [hc.2]⟩
  | insert a s ha ih =>
    intro c₁ c₂ hc
    rw [Finset.sum_insert ha] at hc
    let ea : ℕ := min c₁ (f a)
    let da : ℕ := f a - ea
    have hrem : (c₁ - ea) + (c₂ - da) = ∑ i ∈ s, f i := by omega
    obtain ⟨e, d, hed, he, hd⟩ := ih (c₁ - ea) (c₂ - da) hrem
    refine ⟨Function.update e a ea, Function.update d a da, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [Function.update_self]
        omega
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        simp only [Function.update_of_ne hne]
        exact hed i his
    · rw [Finset.sum_insert ha, Function.update_self]
      have hcongr : ∑ i ∈ s, Function.update e a ea i = ∑ i ∈ s, e i :=
        Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      rw [hcongr, he]
      omega
    · rw [Finset.sum_insert ha, Function.update_self]
      have hcongr : ∑ i ∈ s, Function.update d a da i = ∑ i ∈ s, d i :=
        Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      rw [hcongr, hd]
      omega

/-- Any tuple of matrices `z : ∀ i, Matrix m (u i) F` whose sum-rank weight splits as `c₁ + c₂`
decomposes as a sum `z₁ + z₂` of tuples of sum-rank weights `c₁` and `c₂`. -/
theorem exists_add_of_sumRankWeight_eq_add {ι m : Type*} {u : ι → Type*}
    [Fintype ι] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (z : ∀ i, Matrix m (u i) F) {c₁ c₂ : ℕ} (hc : c₁ + c₂ = sumRankWeight z) :
    ∃ z₁ z₂ : ∀ i, Matrix m (u i) F,
      sumRankWeight z₁ = c₁ ∧ sumRankWeight z₂ = c₂ ∧ z₁ + z₂ = z := by
  classical
  have hsum : c₁ + c₂ = ∑ i ∈ Finset.univ, (z i).rank := hc
  obtain ⟨e, d, hed, he, hd⟩ :=
    exists_add_of_sum_eq_add Finset.univ (fun i => (z i).rank) c₁ c₂ hsum
  have hsplit : ∀ i : ι, ∃ a b : Matrix m (u i) F,
      a.rank = e i ∧ b.rank = d i ∧ a + b = z i :=
    fun i => exists_add_of_rank_eq_add (z i) (hed i (Finset.mem_univ i))
  refine ⟨fun i => (hsplit i).choose, fun i => (hsplit i).choose_spec.choose, ?_, ?_, ?_⟩
  · rw [sumRankWeight_def]
    calc ∑ i, (hsplit i).choose.rank
        = ∑ i, e i := Finset.sum_congr rfl fun i _ => (hsplit i).choose_spec.choose_spec.1
      _ = c₁ := he
  · rw [sumRankWeight_def]
    calc ∑ i, (hsplit i).choose_spec.choose.rank
        = ∑ i, d i := Finset.sum_congr rfl fun i _ => (hsplit i).choose_spec.choose_spec.2.1
      _ = c₂ := hd
  · ext i j r
    exact congrFun (congrFun (hsplit i).choose_spec.choose_spec.2.2 j) r

end SumRankWeight

section ChannelFamilies

/-- The classical Hamming block channel over `ι → A`, with zero error `0`, Hamming weight
`hammingNorm`, and additive transfer `x + z`. -/
@[expose]
def hammingBlockChannel (ι A : Type*) [Fintype ι] [AddCommGroup A] [DecidableEq A] :
    GeneralizedNetworkChannel (ι → A) (ι → A) (ι → A) where
  zeroError := 0
  weight := hammingNorm
  transfer x z := x + z
  weight_eq_zero_iff _ := hammingNorm_eq_zero

@[simp]
lemma hammingBlockChannel_zeroError (ι A : Type*) [Fintype ι] [AddCommGroup A] [DecidableEq A] :
    (hammingBlockChannel ι A).zeroError = 0 :=
  rfl

@[simp]
lemma hammingBlockChannel_weight {ι A : Type*} [Fintype ι] [AddCommGroup A] [DecidableEq A]
    (z : ι → A) :
    (hammingBlockChannel ι A).weight z = hammingNorm z :=
  rfl

@[simp]
lemma hammingBlockChannel_transfer {ι A : Type*} [Fintype ι] [AddCommGroup A] [DecidableEq A]
    (x z : ι → A) :
    (hammingBlockChannel ι A).transfer x z = x + z :=
  rfl

/-- A linear block code `C : TauCeti.LinearCode F ι` viewed as a generalized network code over
`hammingBlockChannel ι F`. -/
@[expose]
def hammingBlockCode {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    GeneralizedNetworkCode (ι → F) (ι → F) (ι → F) where
  channel := hammingBlockChannel ι F
  code := (C : Set (ι → F))
  injOn_zero x₁ _ x₂ _ h := by simpa using h

@[simp]
lemma hammingBlockCode_channel {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    (hammingBlockCode C).channel = hammingBlockChannel ι F :=
  rfl

@[simp]
lemma hammingBlockCode_code {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    (hammingBlockCode C).code = (C : Set (ι → F)) :=
  rfl

/-- The classical Hamming block channel `hammingBlockChannel ι F` is `F`-linear. -/
theorem isLinearChannel_hammingBlockChannel (ι F : Type*) [Fintype ι] [Field F] [DecidableEq F] :
    IsLinearChannel F (hammingBlockChannel ι F) where
  zero_eq := rfl
  exists_linearMap := ⟨LinearMap.id, LinearMap.id, fun _ _ => rfl⟩
  weight_add_le := TauCeti.hammingNorm_add_le
  weight_neg := TauCeti.hammingNorm_neg
  exists_add_of_weight_eq_add z _ _ hc := hammingNorm_eq_add_exists_add z hc

/-- Every linear block code `C : TauCeti.LinearCode F ι` over `hammingBlockChannel ι F` is an
`F`-linear generalized network code. -/
theorem isLinearCode_hammingBlockCode {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    IsLinearCode F (hammingBlockCode C) where
  linearChannel := isLinearChannel_hammingBlockChannel ι F
  isSubmodule := ⟨C, rfl⟩

/-- The coherent linear network channel with codeword transfer matrix `Fst : Matrix ι o F` and
link-error transfer matrix `Ht : Matrix ε o F`, weighted by Hamming weight `hammingNorm` on link
error vectors `ε → F`. -/
@[expose]
def coherentLinearNetworkChannel {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F) :
    GeneralizedNetworkChannel (ι → F) (ε → F) (o → F) where
  zeroError := 0
  weight := hammingNorm
  transfer x z := Matrix.vecMul x Fst + Matrix.vecMul z Ht
  weight_eq_zero_iff _ := hammingNorm_eq_zero

@[simp]
lemma coherentLinearNetworkChannel_zeroError {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F) :
    (coherentLinearNetworkChannel Fst Ht).zeroError = 0 :=
  rfl

@[simp]
lemma coherentLinearNetworkChannel_weight {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F) (z : ε → F) :
    (coherentLinearNetworkChannel Fst Ht).weight z = hammingNorm z :=
  rfl

@[simp]
lemma coherentLinearNetworkChannel_transfer {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F) (x : ι → F) (z : ε → F) :
    (coherentLinearNetworkChannel Fst Ht).transfer x z =
      Matrix.vecMul x Fst + Matrix.vecMul z Ht :=
  rfl

/-- A coherent linear network code formed from a linear code `C : TauCeti.LinearCode F ι` on
which the zero-error transfer `x ↦ Matrix.vecMul x Fst` is injective. -/
@[expose]
def coherentLinearNetworkCode {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F)
    (C : TauCeti.LinearCode F ι) (hinj : Set.InjOn (fun x => Matrix.vecMul x Fst) C) :
    GeneralizedNetworkCode (ι → F) (ε → F) (o → F) where
  channel := coherentLinearNetworkChannel Fst Ht
  code := (C : Set (ι → F))
  injOn_zero := by simpa using hinj

@[simp]
lemma coherentLinearNetworkCode_channel {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F)
    (C : TauCeti.LinearCode F ι) (hinj : Set.InjOn (fun x => Matrix.vecMul x Fst) C) :
    (coherentLinearNetworkCode Fst Ht C hinj).channel = coherentLinearNetworkChannel Fst Ht :=
  rfl

@[simp]
lemma coherentLinearNetworkCode_code {ι ε o F : Type*} [Fintype ι] [Fintype ε] [Field F]
    [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F)
    (C : TauCeti.LinearCode F ι) (hinj : Set.InjOn (fun x => Matrix.vecMul x Fst) C) :
    (coherentLinearNetworkCode Fst Ht C hinj).code = (C : Set (ι → F)) :=
  rfl

/-- Every coherent linear network channel `coherentLinearNetworkChannel Fst Ht` is `F`-linear. -/
theorem isLinearChannel_coherentLinearNetworkChannel {ι ε o F : Type*} [Fintype ι] [Fintype ε]
    [Field F] [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F) :
    IsLinearChannel F (coherentLinearNetworkChannel Fst Ht) where
  zero_eq := rfl
  exists_linearMap := ⟨Fst.vecMulLinear, Ht.vecMulLinear, fun _ _ => rfl⟩
  weight_add_le := TauCeti.hammingNorm_add_le
  weight_neg := TauCeti.hammingNorm_neg
  exists_add_of_weight_eq_add z _ _ hc := hammingNorm_eq_add_exists_add z hc

/-- Every coherent linear network code `coherentLinearNetworkCode Fst Ht C hinj` is an
`F`-linear generalized network code. -/
theorem isLinearCode_coherentLinearNetworkCode {ι ε o F : Type*} [Fintype ι] [Fintype ε]
    [Field F] [DecidableEq F] (Fst : Matrix ι o F) (Ht : Matrix ε o F)
    (C : TauCeti.LinearCode F ι) (hinj : Set.InjOn (fun x => Matrix.vecMul x Fst) C) :
    IsLinearCode F (coherentLinearNetworkCode Fst Ht C hinj) where
  linearChannel := isLinearChannel_coherentLinearNetworkChannel Fst Ht
  isSubmodule := ⟨C, rfl⟩

private def mulRightLinear {m k n F : Type*} [Fintype k] [Field F] (A : Matrix k n F) :
    Matrix m k F →ₗ[F] Matrix m n F where
  toFun x := x * A
  map_add' x y := Matrix.add_mul x y A
  map_smul' a x := Matrix.smul_mul a x A

/-- The rank-metric non-coherent linear network channel sending `x : Matrix m k F` and error
matrix `z : Matrix m u F` to `x * Fst + z * Ht : Matrix m n F`, weighted by column rank
`Matrix.rank`. -/
@[expose]
noncomputable def rankMetricNetworkChannel {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F) :
    GeneralizedNetworkChannel (Matrix m k F) (Matrix m u F) (Matrix m n F) where
  zeroError := 0
  weight := Matrix.rank
  transfer x z := x * Fst + z * Ht
  weight_eq_zero_iff := matrix_rank_eq_zero_iff

@[simp]
lemma rankMetricNetworkChannel_zeroError {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F) :
    (rankMetricNetworkChannel (m := m) Fst Ht).zeroError = 0 :=
  rfl

@[simp]
lemma rankMetricNetworkChannel_weight {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F) (z : Matrix m u F) :
    (rankMetricNetworkChannel Fst Ht).weight z = z.rank :=
  rfl

@[simp]
lemma rankMetricNetworkChannel_transfer {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F) (x : Matrix m k F) (z : Matrix m u F) :
    (rankMetricNetworkChannel Fst Ht).transfer x z = x * Fst + z * Ht :=
  rfl

/-- A linear rank-metric network code given by an `F`-submodule `C : Submodule F (Matrix m k F)`
on which the zero-error transfer `x ↦ x * Fst` is injective. -/
@[expose]
noncomputable def rankMetricNetworkCode {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F)
    (C : Submodule F (Matrix m k F)) (hinj : Set.InjOn (fun x : Matrix m k F => x * Fst) C) :
    GeneralizedNetworkCode (Matrix m k F) (Matrix m u F) (Matrix m n F) where
  channel := rankMetricNetworkChannel Fst Ht
  code := (C : Set (Matrix m k F))
  injOn_zero := by simpa using hinj

@[simp]
lemma rankMetricNetworkCode_channel {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F)
    (C : Submodule F (Matrix m k F)) (hinj : Set.InjOn (fun x : Matrix m k F => x * Fst) C) :
    (rankMetricNetworkCode Fst Ht C hinj).channel = rankMetricNetworkChannel Fst Ht :=
  rfl

@[simp]
lemma rankMetricNetworkCode_code {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F)
    (C : Submodule F (Matrix m k F)) (hinj : Set.InjOn (fun x : Matrix m k F => x * Fst) C) :
    (rankMetricNetworkCode Fst Ht C hinj).code = (C : Set (Matrix m k F)) :=
  rfl

/-- Every rank-metric non-coherent linear network channel `rankMetricNetworkChannel Fst Ht` is
`F`-linear. -/
theorem isLinearChannel_rankMetricNetworkChannel {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F) :
    IsLinearChannel F (rankMetricNetworkChannel (m := m) Fst Ht) where
  zero_eq := rfl
  exists_linearMap := ⟨mulRightLinear Fst, mulRightLinear Ht, fun _ _ => rfl⟩
  weight_add_le := Matrix.rank_add_le
  weight_neg := Matrix.rank_neg
  exists_add_of_weight_eq_add z _ _ hc := exists_add_of_rank_eq_add z hc

/-- Every linear rank-metric network code `rankMetricNetworkCode Fst Ht C hinj` is an `F`-linear
generalized network code. -/
theorem isLinearCode_rankMetricNetworkCode {m k u n F : Type*}
    [Fintype k] [Fintype u] [Field F]
    (Fst : Matrix k n F) (Ht : Matrix u n F)
    (C : Submodule F (Matrix m k F)) (hinj : Set.InjOn (fun x : Matrix m k F => x * Fst) C) :
    IsLinearCode F (rankMetricNetworkCode Fst Ht C hinj) where
  linearChannel := isLinearChannel_rankMetricNetworkChannel Fst Ht
  isSubmodule := ⟨C, rfl⟩

private def piMulRightLinear {ι m : Type*} {k n : ι → Type*}
    [∀ i, Fintype (k i)] {F : Type*} [Field F] (A : ∀ i, Matrix (k i) (n i) F) :
    (∀ i, Matrix m (k i) F) →ₗ[F] (∀ i, Matrix m (n i) F) where
  toFun x i := x i * A i
  map_add' x y := funext fun i => Matrix.add_mul (x i) (y i) (A i)
  map_smul' a x := funext fun i => Matrix.smul_mul a (x i) (A i)

/-- The multi-shot sum-rank non-coherent linear network channel over shot index `ι`, sending
`x : ∀ i, Matrix m (k i) F` and error tuple `z : ∀ i, Matrix m (u i) F` to
`fun i => x i * A i + z i * B i`, weighted by `sumRankWeight`. -/
@[expose]
noncomputable def sumRankNetworkChannel {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F) :
    GeneralizedNetworkChannel (∀ i, Matrix m (k i) F) (∀ i, Matrix m (u i) F)
      (∀ i, Matrix m (n i) F) where
  zeroError := 0
  weight := sumRankWeight
  transfer x z i := x i * A i + z i * B i
  weight_eq_zero_iff := sumRankWeight_eq_zero_iff

@[simp]
lemma sumRankNetworkChannel_zeroError {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F) :
    (sumRankNetworkChannel (m := m) A B).zeroError = 0 :=
  rfl

@[simp]
lemma sumRankNetworkChannel_weight {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F)
    (z : ∀ i, Matrix m (u i) F) :
    (sumRankNetworkChannel A B).weight z = sumRankWeight z :=
  rfl

@[simp]
lemma sumRankNetworkChannel_transfer {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F)
    (x : ∀ i, Matrix m (k i) F) (z : ∀ i, Matrix m (u i) F) :
    (sumRankNetworkChannel A B).transfer x z = fun i => x i * A i + z i * B i :=
  rfl

/-- A linear sum-rank network code given by an `F`-submodule
`C : Submodule F (∀ i, Matrix m (k i) F)` on which the zero-error shotwise transfer
`x ↦ (fun i => x i * A i)` is injective. -/
@[expose]
noncomputable def sumRankNetworkCode {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F)
    (C : Submodule F (∀ i, Matrix m (k i) F))
    (hinj : Set.InjOn (fun (x : ∀ i, Matrix m (k i) F) i => x i * A i) C) :
    GeneralizedNetworkCode (∀ i, Matrix m (k i) F) (∀ i, Matrix m (u i) F)
      (∀ i, Matrix m (n i) F) where
  channel := sumRankNetworkChannel A B
  code := (C : Set (∀ i, Matrix m (k i) F))
  injOn_zero := by simpa using hinj

@[simp]
lemma sumRankNetworkCode_channel {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F)
    (C : Submodule F (∀ i, Matrix m (k i) F))
    (hinj : Set.InjOn (fun (x : ∀ i, Matrix m (k i) F) i => x i * A i) C) :
    (sumRankNetworkCode A B C hinj).channel = sumRankNetworkChannel A B :=
  rfl

@[simp]
lemma sumRankNetworkCode_code {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F)
    (C : Submodule F (∀ i, Matrix m (k i) F))
    (hinj : Set.InjOn (fun (x : ∀ i, Matrix m (k i) F) i => x i * A i) C) :
    (sumRankNetworkCode A B C hinj).code = (C : Set (∀ i, Matrix m (k i) F)) :=
  rfl

/-- Every multi-shot sum-rank non-coherent linear network channel `sumRankNetworkChannel A B` is
`F`-linear. -/
theorem isLinearChannel_sumRankNetworkChannel {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F) :
    IsLinearChannel F (sumRankNetworkChannel (m := m) A B) where
  zero_eq := rfl
  exists_linearMap := ⟨piMulRightLinear A, piMulRightLinear B, fun _ _ => rfl⟩
  weight_add_le := sumRankWeight_add_le
  weight_neg := sumRankWeight_neg
  exists_add_of_weight_eq_add z _ _ hc := exists_add_of_sumRankWeight_eq_add z hc

/-- Every linear sum-rank network code `sumRankNetworkCode A B C hinj` is an `F`-linear generalized
network code. -/
theorem isLinearCode_sumRankNetworkCode {ι m : Type*} {k u n : ι → Type*}
    [Fintype ι] [∀ i, Fintype (k i)] [∀ i, Fintype (u i)] {F : Type*} [Field F]
    (A : ∀ i, Matrix (k i) (n i) F) (B : ∀ i, Matrix (u i) (n i) F)
    (C : Submodule F (∀ i, Matrix m (k i) F))
    (hinj : Set.InjOn (fun (x : ∀ i, Matrix m (k i) F) i => x i * A i) C) :
    IsLinearCode F (sumRankNetworkCode A B C hinj) where
  linearChannel := isLinearChannel_sumRankNetworkChannel A B
  isSubmodule := ⟨C, rfl⟩

end ChannelFamilies

section Witnesses

/-- Non-vacuity witness: the binary repetition block code of length `3` over `ZMod 2` is a
`ZMod 2`-linear generalized network code containing a nonzero codeword. -/
private theorem exists_linearBlockCode_witness :
    ∃ G : GeneralizedNetworkCode (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) (Fin 3 → ZMod 2),
      IsLinearCode (ZMod 2) G ∧ ∃ x ∈ G.code, x ≠ 0 := by
  let w₀ : Fin 3 → ZMod 2 := fun _ => 1
  let C₀ : TauCeti.LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {w₀}
  refine ⟨hammingBlockCode C₀, isLinearCode_hammingBlockCode C₀, w₀,
    Submodule.subset_span (Set.mem_singleton w₀), ?_⟩
  intro h
  exact one_ne_zero (congrFun h 0)

/-- Non-vacuity witness: a coherent linear network code over `ZMod 2` with `2` source edges, `3`
network links, and `2` sink edges, containing a nonzero codeword. -/
private theorem exists_coherentNetworkCode_witness :
    ∃ G : GeneralizedNetworkCode (Fin 2 → ZMod 2) (Fin 3 → ZMod 2) (Fin 2 → ZMod 2),
      IsLinearCode (ZMod 2) G ∧ ∃ x ∈ G.code, x ≠ 0 := by
  let Fst : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let Ht : Matrix (Fin 3) (Fin 2) (ZMod 2) := Matrix.of fun i j => if i.val = j.val then 1 else 0
  let w₀ : Fin 2 → ZMod 2 := fun _ => 1
  let C₀ : TauCeti.LinearCode (ZMod 2) (Fin 2) := Submodule.span (ZMod 2) {w₀}
  have hinj : Set.InjOn (fun x => Matrix.vecMul x Fst) C₀ := fun x₁ _ x₂ _ h => by
    simpa [Fst] using h
  refine ⟨coherentLinearNetworkCode Fst Ht C₀ hinj,
    isLinearCode_coherentLinearNetworkCode Fst Ht C₀ hinj, w₀,
    Submodule.subset_span (Set.mem_singleton w₀), ?_⟩
  intro h
  exact one_ne_zero (congrFun h 0)

/-- Non-vacuity witness: a non-trivial `2 × 2` rank-metric linear network code over `ZMod 2`. -/
private theorem exists_rankMetricCode_witness :
    ∃ G : GeneralizedNetworkCode (Matrix (Fin 2) (Fin 2) (ZMod 2))
        (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsLinearCode (ZMod 2) G ∧ ∃ x ∈ G.code, x ≠ 0 := by
  let Fst : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let Ht : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let M₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let C₀ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) := Submodule.span (ZMod 2) {M₀}
  have hinj : Set.InjOn (fun x : Matrix (Fin 2) (Fin 2) (ZMod 2) => x * Fst) C₀ :=
    fun x₁ _ x₂ _ h => by simpa [Fst] using h
  refine ⟨rankMetricNetworkCode Fst Ht C₀ hinj,
    isLinearCode_rankMetricNetworkCode Fst Ht C₀ hinj, M₀,
    Submodule.subset_span (Set.mem_singleton M₀), one_ne_zero⟩

/-- Non-vacuity witness: a non-trivial two-shot `2 × 2` sum-rank linear network code over
`ZMod 2`. -/
private theorem exists_sumRankCode_witness :
    ∃ G : GeneralizedNetworkCode (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2))
        (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2))
        (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsLinearCode (ZMod 2) G ∧ ∃ x ∈ G.code, x ≠ 0 := by
  let A : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ => 1
  let B : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ => 1
  let X₀ : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ => 1
  let C₀ : Submodule (ZMod 2) (∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Submodule.span (ZMod 2) {X₀}
  have hinj :
      Set.InjOn (fun (x : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) (ZMod 2)) i => x i * A i) C₀ :=
    fun x₁ _ x₂ _ h => by
      ext i r c
      have hi := congrFun (congrFun (congrFun h i) r) c
      simpa [A] using hi
  refine ⟨sumRankNetworkCode A B C₀ hinj,
    isLinearCode_sumRankNetworkCode A B C₀ hinj, X₀,
    Submodule.subset_span (Set.mem_singleton X₀), ?_⟩
  intro h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrFun (congrFun (congrFun h 0) 0) 0)

end Witnesses

end PaperLib.InformationTheory
