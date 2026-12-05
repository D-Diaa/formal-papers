/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity

import Mathlib.Tactic.TautoSet

/-!
# Linear Representability and Connectedness of Parallel Connections and Two-Sums

This module develops the linear representability, circuit gluing, and connectedness theory of
parallel connections and `2`-sums (Oxley, *Matroid Theory*, 2nd ed., Section 7.1), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matroid.parallelConnSubmodule`, `PaperLib.Matroid.parallelConnVec`: quotient-sum
  vector representation of parallel connections over an arbitrary division ring `K`.

## Main results

- `PaperLib.Matroid.vectorMatroid_parallelConnVec_indep_iff`: exact independence characterization
  for `parallelConnVec` matching `Matroid.parallelConnIndep` without finiteness or finite-rank
  assumptions.
- `PaperLib.Matroid.isRepresentableOver_parallelConn`,
  `PaperLib.Matroid.isRepresentableOver_twoSum`,
  `PaperLib.Matroid.isRepresentableOver_parallelConnSum`,
  `PaperLib.Matroid.isRepresentableOver_twoSumSum`: closure of `K`-representability under
  parallel connections and `2`-sums.
- `PaperLib.Matroid.twoSum_isCircuit_of_isCircuit`: circuit gluing in `2`-sums.
- `PaperLib.Matroid.isNonloop_and_not_isColoop_of_connected_of_nontrivial`,
  `PaperLib.Matroid.twoSum_connected_iff`, `PaperLib.Matroid.twoSum_isTutteSeparation_two`,
  `PaperLib.Matroid.twoSumSum_connected_iff`, `PaperLib.Matroid.twoSumSum_isTutteSeparation_two`:
  connectedness equivalence and induced Tutte `2`-separation for `2`-sums.

## References

- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Section 7.1,
  `doi:10.1093/acprof:oso/9780198566946.001.0001`, ISBN 9780198566946.
-/

public section

open Set Function Submodule

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Linear Representability of Parallel Connections and Two-Sums -/

section VectorParallelConn

variable {α : Type*} (K : Type*) [DivisionRing K]
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- The `1`-dimensional line `K ∙ (v₁ p, -v₂ p)` inside `V₁ × V₂` identifying the two basepoint
vectors in the quotient `(V₁ × V₂) ⧸ parallelConnSubmodule K v₁ v₂ p`. -/
@[expose] def parallelConnSubmodule (v₁ : α → V₁) (v₂ : α → V₂) (p : α) :
    Submodule K (V₁ × V₂) :=
  Submodule.span K {(v₁ p, -v₂ p)}

/-- Unfolded definition of `PaperLib.Matroid.parallelConnSubmodule`. -/
lemma parallelConnSubmodule_def (v₁ : α → V₁) (v₂ : α → V₂) (p : α) :
    parallelConnSubmodule K v₁ v₂ p = Submodule.span K {(v₁ p, -v₂ p)} := rfl

/-- The quotient-sum vector family `w : α → (V₁ × V₂) ⧸ parallelConnSubmodule K v₁ v₂ p`
for the parallel connection of `vectorMatroid K v₁ E₁` and `vectorMatroid K v₂ E₂` across `p`. -/
@[expose] noncomputable def parallelConnVec (v₁ : α → V₁) (v₂ : α → V₂)
    (E₁ E₂ : Set α) (p e : α) :
    (V₁ × V₂) ⧸ parallelConnSubmodule K v₁ v₂ p :=
  @ite _ (e ∈ E₁) (Classical.propDecidable _)
    ((parallelConnSubmodule K v₁ v₂ p).mkQ (v₁ e, 0))
    (@ite _ (e ∈ E₂ \ {p}) (Classical.propDecidable _)
      ((parallelConnSubmodule K v₁ v₂ p).mkQ (0, v₂ e)) 0)

/-- Unfolded definition of `PaperLib.Matroid.parallelConnVec`. -/
lemma parallelConnVec_def (v₁ : α → V₁) (v₂ : α → V₂) (E₁ E₂ : Set α) (p e : α) :
    parallelConnVec K v₁ v₂ E₁ E₂ p e =
      @ite _ (e ∈ E₁) (Classical.propDecidable _)
        ((parallelConnSubmodule K v₁ v₂ p).mkQ (v₁ e, 0))
        (@ite _ (e ∈ E₂ \ {p}) (Classical.propDecidable _)
          ((parallelConnSubmodule K v₁ v₂ p).mkQ (0, v₂ e)) 0) := rfl

/-- In the quotient `(V₁ × V₂) ⧸ parallelConnSubmodule K v₁ v₂ p`, `(v₁ p, 0)` and `(0, v₂ p)`
have the same image. -/
lemma parallelConnVec_mkQ_left_eq_right (v₁ : α → V₁) (v₂ : α → V₂) (p : α) :
    (parallelConnSubmodule K v₁ v₂ p).mkQ (v₁ p, 0) =
      (parallelConnSubmodule K v₁ v₂ p).mkQ (0, v₂ p) := by
  change Submodule.Quotient.mk (v₁ p, (0 : V₂)) = Submodule.Quotient.mk ((0 : V₁), v₂ p)
  rw [Submodule.Quotient.eq]
  have hsub : (v₁ p, (0 : V₂)) - ((0 : V₁), v₂ p) = (v₁ p, -v₂ p) := by
    ext <;> simp
  rw [hsub]
  exact Submodule.subset_span (mem_singleton _)

/-- On `p ∈ E₁`, `parallelConnVec` evaluates at `p` to both `mkQ (v₁ p, 0)` and
`mkQ (0, v₂ p)`. -/
lemma parallelConnVec_apply_base {v₁ : α → V₁} {v₂ : α → V₂} {E₁ E₂ : Set α} {p : α}
    (hp₁ : p ∈ E₁) :
    parallelConnVec K v₁ v₂ E₁ E₂ p p = (parallelConnSubmodule K v₁ v₂ p).mkQ (v₁ p, 0) ∧
      parallelConnVec K v₁ v₂ E₁ E₂ p p =
        (parallelConnSubmodule K v₁ v₂ p).mkQ (0, v₂ p) := by
  classical
  have hw : parallelConnVec K v₁ v₂ E₁ E₂ p p = (parallelConnSubmodule K v₁ v₂ p).mkQ (v₁ p, 0) :=
    by rw [parallelConnVec_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hp₁ h
  exact ⟨hw, hw.trans (parallelConnVec_mkQ_left_eq_right K v₁ v₂ p)⟩

private noncomputable def parallelConnLift (v₁ : α → V₁) (v₂ : α → V₂)
    (E₁ E₂ : Set α) (p e : α) : V₁ × V₂ :=
  @ite _ (e ∈ E₁) (Classical.propDecidable _) (v₁ e, 0)
    (@ite _ (e ∈ E₂ \ {p}) (Classical.propDecidable _) (0, v₂ e) 0)

private lemma mkQ_parallelConnLift (v₁ : α → V₁) (v₂ : α → V₂) (E₁ E₂ : Set α) (p e : α) :
    (parallelConnSubmodule K v₁ v₂ p).mkQ (parallelConnLift v₁ v₂ E₁ E₂ p e) =
      parallelConnVec K v₁ v₂ E₁ E₂ p e := by
  classical
  unfold parallelConnLift parallelConnVec
  by_cases h1 : e ∈ E₁
  · simp only [h1, ite_true]
  · by_cases h2 : e ∈ E₂ \ {p}
    · simp only [h1, h2, ite_false, ite_true]
    · simp only [h1, h2, ite_false, map_zero]

private lemma parallelConnVec_linearComb_eq_zero_iff
    {v₁ : α → V₁} {v₂ : α → V₂} {E₁ E₂ : Set α} {p : α} {I : Set α} (c : I →₀ K) :
    Finsupp.linearCombination K (fun x : I ↦ parallelConnVec K v₁ v₂ E₁ E₂ p x.1) c = 0 ↔
      ∃ a : K,
        (Finsupp.linearCombination K (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) c =
          a • v₁ p) ∧
        (Finsupp.linearCombination K (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) c =
          -(a • v₂ p)) := by
  have hmk : (parallelConnSubmodule K v₁ v₂ p).mkQ
      (Finsupp.linearCombination K (fun x : I ↦ parallelConnLift v₁ v₂ E₁ E₂ p x.1) c) =
      Finsupp.linearCombination K (fun x : I ↦ parallelConnVec K v₁ v₂ E₁ E₂ p x.1) c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      mkQ_parallelConnLift]
  rw [← hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, parallelConnSubmodule_def,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have hfst := congr_arg Prod.fst ha.symm
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum] using hfst
    · have hsnd := congr_arg Prod.snd ha.symm
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum, smul_neg] using hsnd
  · rintro ⟨a, h1, h2⟩
    refine ⟨a, ?_⟩
    ext
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum] using h1.symm
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum, smul_neg] using h2.symm

private noncomputable def restrictFinsupp {I : Set α} (c : I →₀ K) (S : Set α) :
    ↑(I ∩ S) →₀ K := by
  classical
  let emb : { x : I // x.1 ∈ S } ↪ ↑(I ∩ S) :=
    ⟨fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congr_arg (Subtype.val : ↑(I ∩ S) → α) h))⟩
  exact Finsupp.onFinset
    ((c.support.subtype (fun x : I ↦ x.1 ∈ S)).map emb)
    (fun y ↦ if hy : y.1 ∈ I then c ⟨y.1, hy⟩ else 0)
    (fun y hy ↦ by
      simp only [Finset.mem_map, Finset.mem_subtype, Finsupp.mem_support_iff, emb]
      have hy' : c ⟨y.1, y.2.1⟩ ≠ 0 := by simpa [y.2.1] using hy
      exact ⟨⟨⟨y.1, y.2.1⟩, y.2.2⟩, hy', rfl⟩)

private lemma restrictFinsupp_apply {I : Set α} (c : I →₀ K) (S : Set α) (y : ↑(I ∩ S)) :
    restrictFinsupp K c S y = c ⟨y.1, y.2.1⟩ := by
  classical
  unfold restrictFinsupp
  rw [Finsupp.onFinset_apply]
  simp [y.2.1]

omit [Module K V₂] in
private lemma linearComb_fst_eq_restrict {v₁ : α → V₁} {v₂ : α → V₂} {E₁ E₂ : Set α} {p : α}
    {I : Set α} (c : I →₀ K) :
    Finsupp.linearCombination K (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) c =
      Finsupp.linearCombination K (fun y : ↑(I ∩ E₁) ↦ v₁ y.1) (restrictFinsupp K c E₁) := by
  classical
  let ι : ↑(I ∩ E₁) → I := fun y ↦ ⟨y.1, y.2.1⟩
  have hmap : (restrictFinsupp K c E₁).mapDomain ι =
      Finsupp.onFinset c.support (fun x : I ↦ if x.1 ∈ E₁ then c x else 0)
        (fun x hx ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ by
          by_cases hx1 : x.1 ∈ E₁ <;> simp_all) := by
    ext x
    by_cases hx1 : x.1 ∈ E₁
    · have hinj : Injective ι := fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : I → α) h)
      have hxeq : x = ι ⟨x.1, ⟨x.2, hx1⟩⟩ := rfl
      rw [hxeq, Finsupp.mapDomain_apply_of_injective hinj, restrictFinsupp_apply,
        Finsupp.onFinset_apply, ← hxeq]
      simp only [hx1, ite_true]
    · have hnot : x ∉ range ι := by
        rintro ⟨y, hy⟩
        exact hx1 ((congr_arg (Subtype.val : I → α) hy) ▸ y.2.2)
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.onFinset_apply]
      simp only [hx1, ite_false]
  have h1 : Finsupp.linearCombination K (fun y : ↑(I ∩ E₁) ↦ v₁ y.1) (restrictFinsupp K c E₁) =
      Finsupp.linearCombination K (fun x : I ↦ v₁ x.1)
        ((restrictFinsupp K c E₁).mapDomain ι) := by
    rw [Finsupp.linearCombination_mapDomain]; rfl
  rw [h1, hmap]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_subset Finsupp.support_onFinset_subset]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Finsupp.onFinset_apply]
    unfold parallelConnLift
    by_cases hx1 : x.1 ∈ E₁
    · simp only [hx1, ite_true]
    · by_cases hx2 : x.1 ∈ E₂ \ {p}
      · simp only [hx1, hx2, ite_false, ite_true, zero_smul, smul_zero]
      · simp only [hx1, hx2, ite_false, zero_smul, Prod.fst_zero, smul_zero]
  · intro x _ hx
    simp only [Finsupp.notMem_support_iff.mp hx, zero_smul]

omit [Module K V₁] in
private lemma linearComb_snd_eq_restrict {v₁ : α → V₁} {v₂ : α → V₂} {E₁ E₂ : Set α} {p : α}
    (hinter : E₁ ∩ E₂ = {p}) {I : Set α} (hIE : I ⊆ E₁ ∪ E₂) (c : I →₀ K) :
    Finsupp.linearCombination K (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) c =
      Finsupp.linearCombination K (fun y : ↑(I ∩ (E₂ \ {p})) ↦ v₂ y.1)
        (restrictFinsupp K c (E₂ \ {p})) := by
  classical
  have hpE : p ∈ E₁ ∧ p ∈ E₂ := by rw [← mem_inter_iff, hinter]; exact mem_singleton p
  let ι : ↑(I ∩ (E₂ \ {p})) → I := fun y ↦ ⟨y.1, y.2.1⟩
  have hmap : (restrictFinsupp K c (E₂ \ {p})).mapDomain ι =
      Finsupp.onFinset c.support (fun x : I ↦ if x.1 ∈ E₂ \ {p} then c x else 0)
        (fun x hx ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ by
          by_cases hx2 : x.1 ∈ E₂ \ {p} <;> simp_all) := by
    ext x
    by_cases hx2 : x.1 ∈ E₂ \ {p}
    · have hinj : Injective ι := fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : I → α) h)
      have hxeq : x = ι ⟨x.1, ⟨x.2, hx2⟩⟩ := rfl
      rw [hxeq, Finsupp.mapDomain_apply_of_injective hinj, restrictFinsupp_apply,
        Finsupp.onFinset_apply, ← hxeq]
      simp only [hx2, ite_true]
    · have hnot : x ∉ range ι := by
        rintro ⟨y, hy⟩
        exact hx2 ((congr_arg (Subtype.val : I → α) hy) ▸ y.2.2)
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.onFinset_apply]
      simp only [hx2, ite_false]
  have h1 : Finsupp.linearCombination K (fun y : ↑(I ∩ (E₂ \ {p})) ↦ v₂ y.1)
      (restrictFinsupp K c (E₂ \ {p})) =
      Finsupp.linearCombination K (fun x : I ↦ v₂ x.1)
        ((restrictFinsupp K c (E₂ \ {p})).mapDomain ι) := by
    rw [Finsupp.linearCombination_mapDomain]; rfl
  rw [h1, hmap]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_subset Finsupp.support_onFinset_subset]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Finsupp.onFinset_apply]
    unfold parallelConnLift
    by_cases hx1 : x.1 ∈ E₁
    · have hx2 : x.1 ∉ E₂ \ {p} := fun ⟨hx2, hxp⟩ ↦
        hxp (by have : x.1 ∈ E₁ ∩ E₂ := ⟨hx1, hx2⟩; rwa [hinter] at this)
      simp only [hx1, hx2, ite_true, ite_false, zero_smul, smul_zero]
    · have hx2 : x.1 ∈ E₂ := (hIE x.2).resolve_left hx1
      have hxp : x.1 ≠ p := fun h ↦ hx1 (h ▸ hpE.1)
      simp only [hx1, hx2, hxp, ite_false, ite_true, mem_sdiff, mem_singleton_iff,
        not_false_eq_true, and_self]
  · intro x _ hx
    simp only [Finsupp.notMem_support_iff.mp hx, zero_smul]

private lemma linearIndepOn_left_of_parallelConnVec
    {v₁ : α → V₁} {v₂ : α → V₂} {E₁ E₂ : Set α} {p : α} {I : Set α}
    (hli' : ∀ c : I →₀ K,
      (∃ a : K,
        (Finsupp.linearCombination K (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) c =
          a • v₁ p) ∧
        (Finsupp.linearCombination K (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) c =
          -(a • v₂ p))) →
      c = 0) :
    LinearIndepOn K v₁ (I ∩ E₁) := by
  classical
  rw [LinearIndepOn, linearIndependent_iff]
  intro d hd
  let ι₁ : ↑(I ∩ E₁) → I := fun y ↦ ⟨y.1, y.2.1⟩
  have hinj : Injective ι₁ := fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : I → α) h)
  have hc0 : d.mapDomain ι₁ = 0 := by
    apply hli' (d.mapDomain ι₁)
    refine ⟨0, ?_, ?_⟩
    · rw [zero_smul, Finsupp.linearCombination_mapDomain]
      have heq : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) ∘ ι₁) =
          fun y : ↑(I ∩ E₁) ↦ v₁ y.1 := by
        ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₁]
        simp only [y.2.2, ite_true]
      rw [heq, hd]
    · simp only [zero_smul, neg_zero, Finsupp.linearCombination_mapDomain]
      have heq : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) ∘ ι₁) =
          fun _ : ↑(I ∩ E₁) ↦ (0 : V₂) := by
        ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₁]
        simp only [y.2.2, ite_true]
      rw [heq, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_zero]
      intro; simp
  exact Finsupp.mapDomain_injective hinj (by simpa using hc0)

/-- **Vector Representation of Parallel-Connection Independence**: for arbitrary left `K`-vector
spaces `V₁, V₂` over a division ring `K` and families `v₁ : α → V₁`, `v₂ : α → V₂` on subsets
`E₁, E₂ : Set α` with `E₁ ∩ E₂ = {p}` and `v₁ p ≠ 0`, `v₂ p ≠ 0` (with no finiteness or
finite-rank hypotheses), independence in `vectorMatroid K (parallelConnVec K v₁ v₂ E₁ E₂ p)
(E₁ ∪ E₂)` coincides with `Matroid.parallelConnIndep (vectorMatroid K v₁ E₁)
(vectorMatroid K v₂ E₂) p`. -/
theorem vectorMatroid_parallelConnVec_indep_iff
    {v₁ : α → V₁} {v₂ : α → V₂} {E₁ E₂ : Set α} {p : α}
    (hinter : E₁ ∩ E₂ = {p}) (hp₁ : v₁ p ≠ 0) (hp₂ : v₂ p ≠ 0) (I : Set α) :
    (vectorMatroid K (parallelConnVec K v₁ v₂ E₁ E₂ p) (E₁ ∪ E₂)).Indep I ↔
      parallelConnIndep (vectorMatroid K v₁ E₁) (vectorMatroid K v₂ E₂) p I := by
  classical
  have _ := hp₂
  have hpE : p ∈ E₁ ∧ p ∈ E₂ := by rw [← mem_inter_iff, hinter]; exact mem_singleton p
  rw [vectorMatroid_indep_iff_linearIndepOn, parallelConnIndep_def]
  simp only [vectorMatroid_ground, vectorMatroid_indep_iff_linearIndepOn]
  by_cases hIE : I ⊆ E₁ ∪ E₂
  · simp only [hIE, true_and, inter_subset_right, insert_subset_iff, hpE.1, hpE.2, and_self]
    by_cases hpI : p ∈ I
    · have hpI1 : p ∈ I ∩ E₁ := ⟨hpI, hpE.1⟩
      have hpI2 : p ∈ I ∩ E₂ := ⟨hpI, hpE.2⟩
      rw [insert_eq_of_mem hpI1]
      constructor
      · intro hli
        have hli' : ∀ c : I →₀ K,
            (∃ a : K,
              (Finsupp.linearCombination K
                (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) c = a • v₁ p) ∧
              (Finsupp.linearCombination K
                (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) c = -(a • v₂ p))) →
            c = 0 := fun c hc ↦
          linearIndependent_iff.mp hli c ((parallelConnVec_linearComb_eq_zero_iff K c).mpr hc)
        have h1 : LinearIndepOn K v₁ (I ∩ E₁) :=
          linearIndepOn_left_of_parallelConnVec K hli'
        have h2 : LinearIndepOn K v₂ (I ∩ E₂) := by
          rw [LinearIndepOn, linearIndependent_iff]
          intro d hd
          let ι₂ : ↑(I ∩ E₂) → I := fun y ↦ ⟨y.1, y.2.1⟩
          have hinj : Injective ι₂ := fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : I → α) h)
          let dp : K := d ⟨p, hpI2⟩
          have hc0 : d.mapDomain ι₂ = 0 := by
            apply hli' (d.mapDomain ι₂)
            refine ⟨dp, ?_, ?_⟩
            · rw [Finsupp.linearCombination_mapDomain]
              have heq : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) ∘ ι₂) =
                  fun y : ↑(I ∩ E₂) ↦ if y = ⟨p, hpI2⟩ then v₁ p else 0 := by
                ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₂]
                by_cases hy : y = ⟨p, hpI2⟩
                · subst hy; simp only [ite_true, hpE.1]
                · have hny1 : y.1 ∉ E₁ := fun hy1 ↦ hy <| Subtype.ext <| by
                    have : y.1 ∈ E₁ ∩ E₂ := ⟨hy1, y.2.2⟩
                    rwa [hinter] at this
                  simp only [hy, hny1, ite_false]
                  split_ifs <;> rfl
              rw [heq, Finsupp.linearCombination_apply]
              simp only [Finsupp.sum]
              have hsum : (∑ y ∈ d.support,
                  d y • (if y = ⟨p, hpI2⟩ then v₁ p else 0)) =
                  ∑ y ∈ d.support, if y = ⟨p, hpI2⟩ then d y • v₁ p else 0 :=
                Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
              rw [hsum, Finset.sum_ite_eq']
              by_cases hmem : (⟨p, hpI2⟩ : ↑(I ∩ E₂)) ∈ d.support
              · simp only [hmem, ite_true, dp]
              · have h0 : dp = 0 := by simpa [dp, Finsupp.notMem_support_iff] using hmem
                simp only [hmem, ite_false, h0, zero_smul]
            · rw [Finsupp.linearCombination_mapDomain]
              have heq : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) ∘ ι₂) =
                  fun y : ↑(I ∩ E₂) ↦ if y = ⟨p, hpI2⟩ then 0 else v₂ y.1 := by
                ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₂]
                by_cases hy : y = ⟨p, hpI2⟩
                · subst hy; simp only [ite_true, hpE.1]
                · have hny1 : y.1 ∉ E₁ := fun hy1 ↦ hy <| Subtype.ext <| by
                    have : y.1 ∈ E₁ ∩ E₂ := ⟨hy1, y.2.2⟩
                    rwa [hinter] at this
                  have hnep : y.1 ≠ p := fun h ↦ hy (Subtype.ext h)
                  simp only [hy, hny1, ite_false, mem_sdiff, mem_singleton_iff, y.2.2, hnep,
                    not_false_eq_true, and_self, ite_true]
              rw [heq, Finsupp.linearCombination_apply]
              simp only [Finsupp.sum]
              have hsplit : (∑ y ∈ d.support, d y •
                  if y = ⟨p, hpI2⟩ then (0 : V₂) else v₂ y.1) =
                  (∑ y ∈ d.support, d y • v₂ y.1) - dp • v₂ p := by
                by_cases hmem : (⟨p, hpI2⟩ : ↑(I ∩ E₂)) ∈ d.support
                · rw [← Finset.add_sum_erase d.support _ hmem]
                  simp only [ite_true, smul_zero, zero_add]
                  have hcongr : (∑ y ∈ d.support.erase ⟨p, hpI2⟩, d y •
                      if y = ⟨p, hpI2⟩ then (0 : V₂) else v₂ y.1) =
                      ∑ y ∈ d.support.erase ⟨p, hpI2⟩, d y • v₂ y.1 :=
                    Finset.sum_congr rfl fun y hy ↦ by
                      simp only [Finset.ne_of_mem_erase hy, ite_false]
                  rw [hcongr]
                  exact eq_sub_of_add_eq'
                    (Finset.add_sum_erase d.support (fun y ↦ d y • v₂ y.1) hmem)
                · have h0 : dp = 0 := by simpa [dp, Finsupp.notMem_support_iff] using hmem
                  rw [h0, zero_smul, sub_zero]
                  refine Finset.sum_congr rfl fun y hy ↦ by
                    have hne : y ≠ ⟨p, hpI2⟩ := fun h ↦ hmem (h ▸ hy)
                    simp only [hne, ite_false]
              rw [hsplit]
              have hd' : ∑ y ∈ d.support, d y • v₂ y.1 = 0 := by
                simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hd
              rw [hd', zero_sub]
          exact Finsupp.mapDomain_injective hinj (by simpa using hc0)
        exact ⟨h1, h2, Or.inl h1⟩
      · rintro ⟨h1, h2, _⟩
        rw [LinearIndepOn, linearIndependent_iff]
        intro c hc
        obtain ⟨a, ha1, ha2⟩ := (parallelConnVec_linearComb_eq_zero_iff K c).mp hc
        rw [linearComb_fst_eq_restrict] at ha1
        rw [linearComb_snd_eq_restrict K hinter hIE] at ha2
        let j₂ : ↑(I ∩ (E₂ \ {p})) → ↑(I ∩ E₂) := fun y ↦ ⟨y.1, ⟨y.2.1, y.2.2.1⟩⟩
        let d₂ : ↑(I ∩ E₂) →₀ K :=
          (restrictFinsupp K c (E₂ \ {p})).mapDomain j₂ + Finsupp.single ⟨p, hpI2⟩ a
        have hd2_sum : Finsupp.linearCombination K (fun y : ↑(I ∩ E₂) ↦ v₂ y.1) d₂ = 0 := by
          simp only [d₂, map_add, Finsupp.linearCombination_mapDomain,
            Finsupp.linearCombination_single]
          have hcomp : (fun y : ↑(I ∩ E₂) ↦ v₂ y.1) ∘ j₂ =
              fun y : ↑(I ∩ (E₂ \ {p})) ↦ v₂ y.1 := rfl
          rw [hcomp, ha2, neg_add_cancel]
        have hd2_zero : d₂ = 0 := (linearIndependent_iff.mp h2) d₂ hd2_sum
        have ha0 : a = 0 := by
          have hjnot : (⟨p, hpI2⟩ : ↑(I ∩ E₂)) ∉ range j₂ := by
            rintro ⟨y, hy⟩
            exact y.2.2.2 (congr_arg (Subtype.val : ↑(I ∩ E₂) → α) hy)
          have hval := congr_arg (fun f : ↑(I ∩ E₂) →₀ K ↦ f ⟨p, hpI2⟩) hd2_zero
          simpa [d₂, Finsupp.mapDomain_of_notMem_range _ _ hjnot] using hval
        have hc_right : ∀ x : I, x.1 ∈ E₂ \ {p} → c x = 0 := by
          intro x hx2
          have hj : Injective j₂ :=
            fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : ↑(I ∩ E₂) → α) h)
          have hne : (⟨x.1, ⟨x.2, hx2.1⟩⟩ : ↑(I ∩ E₂)) ≠ ⟨p, hpI2⟩ :=
            fun h ↦ hx2.2 (congr_arg (Subtype.val : ↑(I ∩ E₂) → α) h)
          have hval := congr_arg (fun f : ↑(I ∩ E₂) →₀ K ↦ f (j₂ ⟨x.1, ⟨x.2, hx2⟩⟩)) hd2_zero
          rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hj, restrictFinsupp_apply,
            Finsupp.single_eq_of_ne hne, add_zero, Finsupp.zero_apply] at hval
          exact hval
        have ha1' : Finsupp.linearCombination K (fun y : ↑(I ∩ E₁) ↦ v₁ y.1)
            (restrictFinsupp K c E₁) = 0 := by
          rw [ha1, ha0, zero_smul]
        have hd1_zero : restrictFinsupp K c E₁ = 0 := (linearIndependent_iff.mp h1) _ ha1'
        ext x
        by_cases hx1 : x.1 ∈ E₁
        · have hval := congr_arg (fun f : ↑(I ∩ E₁) →₀ K ↦ f ⟨x.1, ⟨x.2, hx1⟩⟩) hd1_zero
          simpa [restrictFinsupp_apply] using hval
        · have hx2 : x.1 ∈ E₂ \ {p} := ⟨(hIE x.2).resolve_left hx1, fun h ↦ hx1 (h ▸ hpE.1)⟩
          exact hc_right x hx2
    · -- Case 2: p ∉ I
      have hpI1 : p ∉ I ∩ E₁ := fun h ↦ hpI h.1
      have hpI2 : p ∉ I ∩ E₂ := fun h ↦ hpI h.1
      have hI2_eq : I ∩ (E₂ \ {p}) = I ∩ E₂ := by
        ext x; constructor <;> intro hx
        · exact ⟨hx.1, hx.2.1⟩
        · exact ⟨hx.1, hx.2, fun h ↦ hpI (h ▸ hx.1)⟩
      constructor
      · intro hli
        have hli' : ∀ c : I →₀ K,
            (∃ a : K,
              (Finsupp.linearCombination K
                (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) c = a • v₁ p) ∧
              (Finsupp.linearCombination K
                (fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) c = -(a • v₂ p))) →
            c = 0 := fun c hc ↦
          linearIndependent_iff.mp hli c ((parallelConnVec_linearComb_eq_zero_iff K c).mpr hc)
        have h1 : LinearIndepOn K v₁ (I ∩ E₁) :=
          linearIndepOn_left_of_parallelConnVec K hli'
        have h2 : LinearIndepOn K v₂ (I ∩ E₂) := by
          rw [LinearIndepOn, linearIndependent_iff]
          intro d hd
          let ι₂ : ↑(I ∩ E₂) → I := fun y ↦ ⟨y.1, y.2.1⟩
          have hinj : Injective ι₂ := fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : I → α) h)
          have hc0 : d.mapDomain ι₂ = 0 := by
            apply hli' (d.mapDomain ι₂)
            refine ⟨0, ?_, ?_⟩
            · simp only [zero_smul, Finsupp.linearCombination_mapDomain]
              have heq : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) ∘ ι₂) =
                  fun _ : ↑(I ∩ E₂) ↦ (0 : V₁) := by
                ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₂]
                have hny1 : y.1 ∉ E₁ := fun hy1 ↦ by
                  have hy12 : y.1 ∈ E₁ ∩ E₂ := ⟨hy1, y.2.2⟩
                  rw [hinter] at hy12
                  exact hpI (hy12 ▸ y.2.1)
                simp only [hny1, ite_false]
                split_ifs <;> rfl
              rw [heq, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_zero]
              intro; simp
            · simp only [zero_smul, neg_zero, Finsupp.linearCombination_mapDomain]
              have heq : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) ∘ ι₂) =
                  fun y : ↑(I ∩ E₂) ↦ v₂ y.1 := by
                ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₂]
                have hny1 : y.1 ∉ E₁ := fun hy1 ↦ by
                  have hy12 : y.1 ∈ E₁ ∩ E₂ := ⟨hy1, y.2.2⟩
                  rw [hinter] at hy12
                  exact hpI (hy12 ▸ y.2.1)
                have hnep : y.1 ≠ p := fun h ↦ hpI (h ▸ y.2.1)
                simp only [hny1, ite_false, mem_sdiff, mem_singleton_iff, y.2.2, hnep,
                  not_false_eq_true, and_self, ite_true]
              rw [heq, hd]
          exact Finsupp.mapDomain_injective hinj (by simpa using hc0)
        refine ⟨h1, h2, ?_⟩
        by_contra! hboth
        obtain ⟨hnot1, hnot2⟩ := hboth
        have hv1_span : v₁ p ∈ span K (v₁ '' (I ∩ E₁)) := by
          by_contra hns
          exact hnot1 ((linearIndepOn_insert hpI1).mpr ⟨h1, hns⟩)
        have hv2_span : v₂ p ∈ span K (v₂ '' (I ∩ E₂)) := by
          by_contra hns
          exact hnot2 ((linearIndepOn_insert hpI2).mpr ⟨h2, hns⟩)
        rw [image_eq_range, Finsupp.mem_span_range_iff_exists_finsupp] at hv1_span hv2_span
        obtain ⟨f₁, hf₁⟩ := hv1_span
        obtain ⟨f₂, hf₂⟩ := hv2_span
        let ι₁ : ↑(I ∩ E₁) → I := fun y ↦ ⟨y.1, y.2.1⟩
        let ι₂ : ↑(I ∩ E₂) → I := fun y ↦ ⟨y.1, y.2.1⟩
        let c : I →₀ K := f₁.mapDomain ι₁ - f₂.mapDomain ι₂
        have hc0 : c = 0 := by
          apply hli' c
          refine ⟨1, ?_, ?_⟩
          · simp only [c, map_sub, Finsupp.linearCombination_mapDomain, one_smul]
            have hfst1 : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) ∘ ι₁) =
                fun y : ↑(I ∩ E₁) ↦ v₁ y.1 := by
              ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₁]
              simp only [y.2.2, ite_true]
            have hfst2 : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).1) ∘ ι₂) =
                fun _ : ↑(I ∩ E₂) ↦ (0 : V₁) := by
              ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₂]
              have hny1 : y.1 ∉ E₁ := fun hy1 ↦ by
                have hy12 : y.1 ∈ E₁ ∩ E₂ := ⟨hy1, y.2.2⟩
                rw [hinter] at hy12
                exact hpI (hy12 ▸ y.2.1)
              simp only [hny1, ite_false]
              split_ifs <;> rfl
            rw [hfst1, hfst2]
            have hf1' : Finsupp.linearCombination K (fun y : ↑(I ∩ E₁) ↦ v₁ y.1) f₁ = v₁ p := by
              simpa [Finsupp.linearCombination_apply] using hf₁
            have hz : Finsupp.linearCombination K (fun _ : ↑(I ∩ E₂) ↦ (0 : V₁)) f₂ = 0 := by
              simp [Finsupp.linearCombination_apply]
            rw [hf1', hz, sub_zero]
          · simp only [c, map_sub, Finsupp.linearCombination_mapDomain, one_smul]
            have hsnd1 : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) ∘ ι₁) =
                fun _ : ↑(I ∩ E₁) ↦ (0 : V₂) := by
              ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₁]
              simp only [y.2.2, ite_true]
            have hsnd2 : ((fun x : I ↦ (parallelConnLift v₁ v₂ E₁ E₂ p x.1).2) ∘ ι₂) =
                fun y : ↑(I ∩ E₂) ↦ v₂ y.1 := by
              ext y; unfold parallelConnLift; dsimp only [Function.comp_apply, ι₂]
              have hny1 : y.1 ∉ E₁ := fun hy1 ↦ by
                have hy12 : y.1 ∈ E₁ ∩ E₂ := ⟨hy1, y.2.2⟩
                rw [hinter] at hy12
                exact hpI (hy12 ▸ y.2.1)
              have hnep : y.1 ≠ p := fun h ↦ hpI (h ▸ y.2.1)
              simp only [hny1, ite_false, mem_sdiff, mem_singleton_iff, y.2.2, hnep,
                not_false_eq_true, and_self, ite_true]
            rw [hsnd1, hsnd2]
            have hf2' : Finsupp.linearCombination K (fun y : ↑(I ∩ E₂) ↦ v₂ y.1) f₂ = v₂ p := by
              simpa [Finsupp.linearCombination_apply] using hf₂
            have hz : Finsupp.linearCombination K (fun _ : ↑(I ∩ E₁) ↦ (0 : V₂)) f₁ = 0 := by
              simp [Finsupp.linearCombination_apply]
            rw [hf2', hz, zero_sub]
        have hf₁_zero : f₁ = 0 := by
          ext y
          have hnot2 : ι₁ y ∉ range ι₂ := by
            rintro ⟨z, hz⟩
            have hy12 : y.1 ∈ E₁ ∩ E₂ :=
              ⟨y.2.2, (congr_arg (Subtype.val : I → α) hz) ▸ z.2.2⟩
            rw [hinter] at hy12
            exact hpI (hy12 ▸ y.2.1)
          have hinj1 : Injective ι₁ :=
            fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : I → α) h)
          have hval := congr_arg (fun f : I →₀ K ↦ f (ι₁ y)) hc0
          rw [Finsupp.sub_apply, Finsupp.mapDomain_apply_of_injective hinj1,
            Finsupp.mapDomain_of_notMem_range _ _ hnot2, sub_zero, Finsupp.zero_apply] at hval
          exact hval
        rw [hf₁_zero, Finsupp.sum_zero_index] at hf₁
        exact hp₁ hf₁.symm
      · rintro ⟨h1, h2, hor⟩
        rw [LinearIndepOn, linearIndependent_iff]
        intro c hc
        obtain ⟨a, ha1, ha2⟩ := (parallelConnVec_linearComb_eq_zero_iff K c).mp hc
        rw [linearComb_fst_eq_restrict] at ha1
        rw [linearComb_snd_eq_restrict K hinter hIE] at ha2
        have ha2' : Finsupp.linearCombination K (fun y : ↑(I ∩ E₂) ↦ v₂ y.1)
            (restrictFinsupp K c E₂) = -(a • v₂ p) := by
          let e : ↑(I ∩ (E₂ \ {p})) ≃ ↑(I ∩ E₂) :=
            { toFun := fun y ↦ ⟨y.1, ⟨y.2.1, y.2.2.1⟩⟩
              invFun := fun y ↦ ⟨y.1, ⟨y.2.1, y.2.2, fun h ↦ hpI (h ▸ y.2.1)⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have heq : restrictFinsupp K c E₂ = (restrictFinsupp K c (E₂ \ {p})).mapDomain e := by
            ext y
            have hy' : y = e ⟨y.1, ⟨y.2.1, y.2.2, fun h ↦ hpI (h ▸ y.2.1)⟩⟩ := rfl
            rw [hy', Finsupp.mapDomain_apply_of_injective e.injective, restrictFinsupp_apply,
              restrictFinsupp_apply]
            rfl
          rw [heq, Finsupp.linearCombination_mapDomain]
          exact ha2
        have ha_and_c : a = 0 ∧ restrictFinsupp K c E₁ = 0 ∧ restrictFinsupp K c E₂ = 0 := by
          rcases hor with h1p | h2p
          · let j₁ : ↑(I ∩ E₁) → ↑(insert p (I ∩ E₁)) := fun y ↦ ⟨y.1, mem_insert_of_mem p y.2⟩
            let pm : ↑(insert p (I ∩ E₁)) := ⟨p, mem_insert p _⟩
            let d₁ : ↑(insert p (I ∩ E₁)) →₀ K :=
              (restrictFinsupp K c E₁).mapDomain j₁ - Finsupp.single pm a
            have hd1 : Finsupp.linearCombination K
                (fun y : ↑(insert p (I ∩ E₁)) ↦ v₁ y.1) d₁ = 0 := by
              simp only [d₁, map_sub, Finsupp.linearCombination_mapDomain,
                Finsupp.linearCombination_single]
              have hcomp : (fun y : ↑(insert p (I ∩ E₁)) ↦ v₁ y.1) ∘ j₁ =
                  fun y : ↑(I ∩ E₁) ↦ v₁ y.1 := rfl
              rw [hcomp, ha1, sub_self]
            have hd1_zero : d₁ = 0 := (linearIndependent_iff.mp h1p) d₁ hd1
            have ha0 : a = 0 := by
              have hnot : pm ∉ range j₁ := by
                rintro ⟨y, hy⟩
                have hy' : y.1 = p := congr_arg (Subtype.val : ↑(insert p (I ∩ E₁)) → α) hy
                exact hpI1 (hy' ▸ y.2)
              have hval := congr_arg (fun f : ↑(insert p (I ∩ E₁)) →₀ K ↦ f pm) hd1_zero
              simpa [d₁, Finsupp.mapDomain_of_notMem_range _ _ hnot] using hval
            have hc1 : restrictFinsupp K c E₁ = 0 := by
              ext y
              have hj1 : Injective j₁ := fun _ _ h ↦
                Subtype.ext (congr_arg (Subtype.val : ↑(insert p (I ∩ E₁)) → α) h)
              have hne : j₁ y ≠ pm := fun h ↦ by
                have hy' : y.1 = p := congr_arg (Subtype.val : ↑(insert p (I ∩ E₁)) → α) h
                exact hpI1 (hy' ▸ y.2)
              have hval := congr_arg (fun f : ↑(insert p (I ∩ E₁)) →₀ K ↦ f (j₁ y)) hd1_zero
              rw [Finsupp.sub_apply, Finsupp.mapDomain_apply_of_injective hj1,
                Finsupp.single_eq_of_ne hne, sub_zero, Finsupp.zero_apply] at hval
              exact hval
            have ha2'' : Finsupp.linearCombination K (fun y : ↑(I ∩ E₂) ↦ v₂ y.1)
                (restrictFinsupp K c E₂) = 0 := by
              rw [ha2', ha0, zero_smul, neg_zero]
            have hc2 : restrictFinsupp K c E₂ = 0 := (linearIndependent_iff.mp h2) _ ha2''
            exact ⟨ha0, hc1, hc2⟩
          · let j₂ : ↑(I ∩ E₂) → ↑(insert p (I ∩ E₂)) := fun y ↦ ⟨y.1, mem_insert_of_mem p y.2⟩
            let pm : ↑(insert p (I ∩ E₂)) := ⟨p, mem_insert p _⟩
            let d₂ : ↑(insert p (I ∩ E₂)) →₀ K :=
              (restrictFinsupp K c E₂).mapDomain j₂ + Finsupp.single pm a
            have hd2 : Finsupp.linearCombination K
                (fun y : ↑(insert p (I ∩ E₂)) ↦ v₂ y.1) d₂ = 0 := by
              simp only [d₂, map_add, Finsupp.linearCombination_mapDomain,
                Finsupp.linearCombination_single]
              have hcomp : (fun y : ↑(insert p (I ∩ E₂)) ↦ v₂ y.1) ∘ j₂ =
                  fun y : ↑(I ∩ E₂) ↦ v₂ y.1 := rfl
              rw [hcomp, ha2', neg_add_cancel]
            have hd2_zero : d₂ = 0 := (linearIndependent_iff.mp h2p) d₂ hd2
            have ha0 : a = 0 := by
              have hnot : pm ∉ range j₂ := by
                rintro ⟨y, hy⟩
                have hy' : y.1 = p := congr_arg (Subtype.val : ↑(insert p (I ∩ E₂)) → α) hy
                exact hpI2 (hy' ▸ y.2)
              have hval := congr_arg (fun f : ↑(insert p (I ∩ E₂)) →₀ K ↦ f pm) hd2_zero
              simpa [d₂, Finsupp.mapDomain_of_notMem_range _ _ hnot] using hval
            have hc2 : restrictFinsupp K c E₂ = 0 := by
              ext y
              have hj2 : Injective j₂ := fun _ _ h ↦
                Subtype.ext (congr_arg (Subtype.val : ↑(insert p (I ∩ E₂)) → α) h)
              have hne : j₂ y ≠ pm := fun h ↦ by
                have hy' : y.1 = p := congr_arg (Subtype.val : ↑(insert p (I ∩ E₂)) → α) h
                exact hpI2 (hy' ▸ y.2)
              have hval := congr_arg (fun f : ↑(insert p (I ∩ E₂)) →₀ K ↦ f (j₂ y)) hd2_zero
              rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hj2,
                Finsupp.single_eq_of_ne hne, add_zero, Finsupp.zero_apply] at hval
              exact hval
            have ha1'' : Finsupp.linearCombination K (fun y : ↑(I ∩ E₁) ↦ v₁ y.1)
                (restrictFinsupp K c E₁) = 0 := by
              rw [ha1, ha0, zero_smul]
            have hc1 : restrictFinsupp K c E₁ = 0 := (linearIndependent_iff.mp h1) _ ha1''
            exact ⟨ha0, hc1, hc2⟩
        obtain ⟨_, hc1, hc2⟩ := ha_and_c
        ext x
        by_cases hx1 : x.1 ∈ E₁
        · have hval := congr_arg (fun f : ↑(I ∩ E₁) →₀ K ↦ f ⟨x.1, ⟨x.2, hx1⟩⟩) hc1
          simpa [restrictFinsupp_apply] using hval
        · have hx2 : x.1 ∈ E₂ := (hIE x.2).resolve_left hx1
          have hval := congr_arg (fun f : ↑(I ∩ E₂) →₀ K ↦ f ⟨x.1, ⟨x.2, hx2⟩⟩) hc2
          simpa [restrictFinsupp_apply] using hval
  · simp [hIE]

private lemma isNonloop_vectorMatroid_ne_zero {V : Type*} [AddCommGroup V]
    [Module K V] {v : α → V} {E : Set α} {p : α}
    (hp : (vectorMatroid K v E).IsNonloop p) : v p ≠ 0 := by
  intro hv0
  have hind : (vectorMatroid K v E).Indep {p} := hp.indep
  rw [vectorMatroid_indep_iff_linearIndepOn] at hind
  exact hind.2.ne_zero (mem_singleton p) hv0

/-- **Linear Representability of Parallel Connections**: if finite-rank matroids `M₁, M₂` on `α`
satisfy `M₁.E ∩ M₂.E = {p}` with `p` a nonloop of both `M₁` and `M₂`, and both `M₁` and `M₂` are
representable over a division ring `K`, then `M₁.parallelConn M₂ p` is representable over `K`. -/
theorem isRepresentableOver_parallelConn {M₁ M₂ : Matroid α} [RankFinite M₁] [RankFinite M₂]
    {p : α} (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (h₁ : M₁.IsRepresentableOver K) (h₂ : M₂.IsRepresentableOver K) :
    (M₁.parallelConn M₂ p).IsRepresentableOver K := by
  obtain ⟨v₁, hv₁_eq⟩ := h₁
  obtain ⟨v₂, hv₂_eq⟩ := h₂
  have hp₁' : (vectorMatroid K v₁ M₁.E).IsNonloop p := by rwa [← hv₁_eq]
  have hp₂' : (vectorMatroid K v₂ M₂.E).IsNonloop p := by rwa [← hv₂_eq]
  have hv₁ : v₁ p ≠ 0 := isNonloop_vectorMatroid_ne_zero K hp₁'
  have hv₂ : v₂ p ≠ 0 := isNonloop_vectorMatroid_ne_zero K hp₂'
  let w := parallelConnVec K v₁ v₂ M₁.E M₂.E p
  have heq : M₁.parallelConn M₂ p = vectorMatroid K w (M₁.parallelConn M₂ p).E := by
    refine ext_indep (by simp [parallelConn_ground, vectorMatroid_ground]) fun I _ ↦ ?_
    rw [parallelConn_indep_iff hinter (.inl hp₁), parallelConn_ground]
    have hpc : parallelConnIndep M₁ M₂ p I ↔
        parallelConnIndep (vectorMatroid K v₁ M₁.E) (vectorMatroid K v₂ M₂.E) p I := by
      conv_lhs => rw [hv₁_eq, hv₂_eq]
    rw [hpc, ← vectorMatroid_parallelConnVec_indep_iff K hinter hv₁ hv₂ I]
  exact IsRepresentableOver.of_vectorMatroid heq

/-- **Linear Representability of Two-Sums**: if finite-rank matroids `M₁, M₂` on `α` satisfy
`M₁.E ∩ M₂.E = {p}` with `p` a nonloop of both `M₁` and `M₂`, and both `M₁` and `M₂` are
representable over a division ring `K`, then `M₁.twoSum M₂ p` is representable over `K`. -/
theorem isRepresentableOver_twoSum {M₁ M₂ : Matroid α} [RankFinite M₁] [RankFinite M₂]
    {p : α} (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (h₁ : M₁.IsRepresentableOver K) (h₂ : M₂.IsRepresentableOver K) :
    (M₁.twoSum M₂ p).IsRepresentableOver K := by
  rw [twoSum_def]
  exact (isRepresentableOver_parallelConn K hinter hp₁ hp₂ h₁ h₂).delete {p}

private noncomputable def isoMapEmbedding {α β : Type*} (M : Matroid α) (f : α ↪ β) :
    M.Iso (M.mapEmbedding f) :=
  let g : M.E ≃ (M.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective (mem_image_of_mem f x.2).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2 }
  Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set β) = f '' ((↑) '' I) := by
      ext y; constructor
      · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, h, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, h, rfl⟩, rfl⟩
    rw [himg, mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
      and_iff_left (image_subset_range _ _)]

private lemma isoMapEmbedding_image_singleton {α β : Type*} (M : Matroid α) (f : α ↪ β)
    {a : α} (ha : a ∈ M.E) : (isoMapEmbedding M f).image {a} = {f a} := by
  ext y
  rw [Iso.image_def]
  simp only [mem_image, mem_preimage, Subtype.exists, mem_singleton_iff, isoMapEmbedding,
    Iso.ofForallIndep_toEquiv]
  constructor
  · rintro ⟨x, hx, ⟨b, _, rfl, hbx⟩, rfl⟩
    exact (congr_arg (Subtype.val : (M.mapEmbedding f).E → β) hbx).symm
  · rintro rfl
    exact ⟨f a, mem_image_of_mem f ha, ⟨a, ha, rfl, rfl⟩, rfl⟩

private lemma iso_rankFinite {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) [RankFinite M] : RankFinite N := by
  rw [← eRank_ne_top_iff, ← e.eRank_eq, eRank_ne_top_iff]
  infer_instance

private lemma iso_finite {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) [M.Finite] : N.Finite :=
  ⟨Equiv.finite_iff e.toEquiv |>.mp M.ground_finite⟩

private lemma iso_isNonloop_of_singleton {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {a : α} {b : β} (ha : a ∈ M.E) (heq : e.image {a} = {b}) :
    N.IsNonloop b ↔ M.IsNonloop a := by
  rw [← indep_singleton, ← indep_singleton, ← heq, e.indep_image_iff (singleton_subset_iff.mpr ha)]

private lemma iso_isColoop_of_singleton {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {a : α} {b : β} (ha : a ∈ M.E) (heq : e.image {a} = {b}) :
    N.IsColoop b ↔ M.IsColoop a := by
  rw [← dual_isLoop_iff_isColoop, ← M.dual_isLoop_iff_isColoop]
  have hb : b ∈ N.E := (heq ▸ e.image_subset_ground {a}) (mem_singleton b)
  rw [← dual_ground] at ha hb
  constructor
  · intro hl
    by_contra hnl
    have hnl' : M✶.IsNonloop a := isNonloop_of_not_isLoop ha hnl
    have hnb : N✶.IsNonloop b :=
      (iso_isNonloop_of_singleton e.dual ha (by simpa using heq)).mpr hnl'
    exact hnb.not_isLoop hl
  · intro hl
    by_contra hnl
    have hnl' : N✶.IsNonloop b := isNonloop_of_not_isLoop hb hnl
    have hna : M✶.IsNonloop a :=
      (iso_isNonloop_of_singleton e.dual ha (by simpa using heq)).mp hnl'
    exact hna.not_isLoop hl

private lemma parallelConnSum_map_setup {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    {p₁ : α} {p₂ : β} (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂) :
    (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).E ∩
        (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E = {Sum.inl p₁} ∧
      (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).IsNonloop (Sum.inl p₁) ∧
      (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).IsNonloop (Sum.inl p₁) ∧
      ((M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).IsColoop (Sum.inl p₁) ↔
        M₁.IsColoop p₁) ∧
      ((M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).IsColoop (Sum.inl p₁) ↔
        M₂.IsColoop p₂) := by
  let e₁ := isoMapEmbedding M₁ (Function.Embedding.inl : α ↪ α ⊕ β)
  let e₂ := isoMapEmbedding M₂ (parallelConnRightEmb p₁ p₂)
  have hinter : (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).E ∩
      (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E = {Sum.inl p₁} :=
    parallelConnSum_inter_ground hp₁.mem_ground hp₂.mem_ground
  have hp₁' : (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).IsNonloop (Sum.inl p₁) :=
    (iso_isNonloop_of_singleton e₁ hp₁.mem_ground
      (isoMapEmbedding_image_singleton M₁ _ hp₁.mem_ground)).mpr hp₁
  have heq2 : e₂.image {p₂} = {Sum.inl p₁} := by
    have h := isoMapEmbedding_image_singleton M₂ (parallelConnRightEmb p₁ p₂) hp₂.mem_ground
    rwa [parallelConnRightEmb_self] at h
  have hp₂' : (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).IsNonloop (Sum.inl p₁) :=
    (iso_isNonloop_of_singleton e₂ hp₂.mem_ground heq2).mpr hp₂
  have hc1 : (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).IsColoop (Sum.inl p₁) ↔
      M₁.IsColoop p₁ :=
    iso_isColoop_of_singleton e₁ hp₁.mem_ground
      (isoMapEmbedding_image_singleton M₁ _ hp₁.mem_ground)
  have hc2 : (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).IsColoop (Sum.inl p₁) ↔
      M₂.IsColoop p₂ :=
    iso_isColoop_of_singleton e₂ hp₂.mem_ground heq2
  exact ⟨hinter, hp₁', hp₂', hc1, hc2⟩

/-- **Linear Representability of Disjoint-Ground Parallel Connections**: if finite-rank matroids
`M₁ : Matroid α` and `M₂ : Matroid β` with nonloops `p₁ ∈ M₁.E`, `p₂ ∈ M₂.E` are representable
over a division ring `K`, then `M₁.parallelConnSum M₂ p₁ p₂` is representable over `K`. -/
theorem isRepresentableOver_parallelConnSum {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    [RankFinite M₁] [RankFinite M₂] {p₁ : α} {p₂ : β}
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    (h₁ : M₁.IsRepresentableOver K) (h₂ : M₂.IsRepresentableOver K) :
    (M₁.parallelConnSum M₂ p₁ p₂).IsRepresentableOver K := by
  rw [parallelConnSum_def]
  let e₁ := isoMapEmbedding M₁ (Function.Embedding.inl : α ↪ α ⊕ β)
  let e₂ := isoMapEmbedding M₂ (parallelConnRightEmb p₁ p₂)
  have : RankFinite (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)) := iso_rankFinite e₁
  have : RankFinite (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) := iso_rankFinite e₂
  obtain ⟨hinter, hp₁', hp₂', _, _⟩ := parallelConnSum_map_setup hp₁ hp₂
  exact isRepresentableOver_parallelConn K hinter hp₁' hp₂'
    (e₁.isRepresentableOver_iff.mp h₁) (e₂.isRepresentableOver_iff.mp h₂)

/-- **Linear Representability of Disjoint-Ground Two-Sums**: if finite-rank matroids
`M₁ : Matroid α` and `M₂ : Matroid β` with nonloops `p₁ ∈ M₁.E`, `p₂ ∈ M₂.E` are representable
over a division ring `K`, then `M₁.twoSumSum M₂ p₁ p₂` is representable over `K`. -/
theorem isRepresentableOver_twoSumSum {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    [RankFinite M₁] [RankFinite M₂] {p₁ : α} {p₂ : β}
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    (h₁ : M₁.IsRepresentableOver K) (h₂ : M₂.IsRepresentableOver K) :
    (M₁.twoSumSum M₂ p₁ p₂).IsRepresentableOver K := by
  rw [twoSumSum_def]
  exact (isRepresentableOver_parallelConnSum K hp₁ hp₂ h₁ h₂).delete {Sum.inl p₁}

end VectorParallelConn

/-! ### 2. Circuits and Connectedness of Two-Sums -/

section TwoSumConnected

variable {α β : Type*} {M M₁ M₂ : Matroid α} {C₁ C₂ : Set α} {p : α}

/-- **Circuit Gluing in Two-Sums**: if `M₁.E ∩ M₂.E = {p}` with `p` a nonloop of both `M₁` and
`M₂`, and `C₁` (resp. `C₂`) is a circuit of `M₁` (resp. `M₂`) containing `p`, then
`(C₁ \ {p}) ∪ (C₂ \ {p})` is a circuit of `M₁.twoSum M₂ p`. -/
theorem twoSum_isCircuit_of_isCircuit [RankFinite M₁] [RankFinite M₂]
    (hinter : M₁.E ∩ M₂.E = {p}) (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (hC₁ : M₁.IsCircuit C₁) (hpC₁ : p ∈ C₁) (hC₂ : M₂.IsCircuit C₂) (hpC₂ : p ∈ C₂) :
    (M₁.twoSum M₂ p).IsCircuit ((C₁ \ {p}) ∪ (C₂ \ {p})) := by
  let M := M₁.twoSum M₂ p
  let C := (C₁ \ {p}) ∪ (C₂ \ {p})
  have hCE : C ⊆ M.E := by
    rw [twoSum_ground]
    rintro x (⟨hx1, hxp⟩ | ⟨hx2, hxp⟩)
    · exact ⟨Or.inl (hC₁.subset_ground hx1), hxp⟩
    · exact ⟨Or.inr (hC₂.subset_ground hx2), hxp⟩
  have hC1_inter : C ∩ M₁.E = C₁ \ {p} := by
    ext x; constructor
    · rintro ⟨⟨hx1, hxp⟩ | ⟨hx2, hxp⟩, hxM1⟩
      · exact ⟨hx1, hxp⟩
      · have hx12 : x ∈ M₁.E ∩ M₂.E := ⟨hxM1, hC₂.subset_ground hx2⟩
        rw [hinter] at hx12
        exact absurd hx12 hxp
    · intro hx
      exact ⟨Or.inl hx, hC₁.subset_ground hx.1⟩
  have hC2_inter : C ∩ M₂.E = C₂ \ {p} := by
    ext x; constructor
    · rintro ⟨⟨hx1, hxp⟩ | ⟨hx2, hxp⟩, hxM2⟩
      · have hx12 : x ∈ M₁.E ∩ M₂.E := ⟨hC₁.subset_ground hx1, hxM2⟩
        rw [hinter] at hx12
        exact absurd hx12 hxp
      · exact ⟨hx2, hxp⟩
    · intro hx
      exact ⟨Or.inr hx, hC₂.subset_ground hx.1⟩
  have hnot_indep : ¬ M.Indep C := by
    dsimp only [M]
    rw [twoSum_def, delete_indep_iff, parallelConn_indep_iff hinter (.inl hp₁),
      parallelConnIndep_def, hC1_inter, hC2_inter, insert_sdiff_singleton, insert_sdiff_singleton,
      insert_eq_of_mem hpC₁, insert_eq_of_mem hpC₂]
    rintro ⟨⟨_, _, _, h1 | h2⟩, _⟩
    · exact hC₁.not_indep h1
    · exact hC₂.not_indep h2
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨hnot_indep, hCE⟩, fun z hz ↦ ?_⟩
  have hp_not_Cz : p ∉ C \ {z} := fun ⟨hzC, _⟩ ↦ by
    rcases hzC with ⟨_, hp⟩ | ⟨_, hp⟩ <;> exact hp rfl
  rw [twoSum_def, delete_indep_iff, disjoint_singleton_right, and_iff_left hp_not_Cz,
    parallelConn_indep_iff hinter (.inl hp₁), parallelConnIndep_def]
  have hCz_sub : C \ {z} ⊆ M₁.E ∪ M₂.E := by
    have : C \ {z} ⊆ M.E := sdiff_subset.trans hCE
    rw [twoSum_ground] at this
    exact this.trans sdiff_subset
  refine ⟨hCz_sub, ?_, ?_, ?_⟩
  · have hsub : (C \ {z}) ∩ M₁.E ⊆ C₁ \ {p} := by
      rw [← hC1_inter]; exact inter_subset_inter_left M₁.E sdiff_subset
    exact (hC₁.sdiff_singleton_indep hpC₁).subset hsub
  · have hsub : (C \ {z}) ∩ M₂.E ⊆ C₂ \ {p} := by
      rw [← hC2_inter]; exact inter_subset_inter_left M₂.E sdiff_subset
    exact (hC₂.sdiff_singleton_indep hpC₂).subset hsub
  · rcases hz with ⟨hz1, hzp⟩ | ⟨hz2, hzp⟩
    · left
      have heq1 : (C \ {z}) ∩ M₁.E = (C₁ \ {p}) \ {z} := by
        rw [← hC1_inter]
        ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]; tauto
      rw [heq1]
      have hsub : insert p ((C₁ \ {p}) \ {z}) ⊆ C₁ \ {z} := by
        rintro x (rfl | ⟨⟨hxC1, hxp⟩, hxz⟩)
        · exact ⟨hpC₁, Ne.symm hzp⟩
        · exact ⟨hxC1, hxz⟩
      exact (hC₁.sdiff_singleton_indep hz1).subset hsub
    · right
      have heq2 : (C \ {z}) ∩ M₂.E = (C₂ \ {p}) \ {z} := by
        rw [← hC2_inter]
        ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]; tauto
      rw [heq2]
      have hsub : insert p ((C₂ \ {p}) \ {z}) ⊆ C₂ \ {z} := by
        rintro x (rfl | ⟨⟨hxC2, hxp⟩, hxz⟩)
        · exact ⟨hpC₂, Ne.symm hzp⟩
        · exact ⟨hxC2, hxz⟩
      exact (hC₂.sdiff_singleton_indep hz2).subset hsub

/-- Every element of a connected matroid `M` with nontrivial ground set (`M.E.Nontrivial`,
equivalently `2 ≤ M.E.ncard` when `M` is finite) is both a nonloop and a non-coloop of `M`. -/
theorem isNonloop_and_not_isColoop_of_connected_of_nontrivial [M.Connected] (hE : M.E.Nontrivial)
    {e : α} (he : e ∈ M.E) : M.IsNonloop e ∧ ¬ M.IsColoop e := by
  refine ⟨isNonloop_of_not_isLoop he fun hl ↦ ?_, fun hc ↦ ?_⟩
  · exact hE.ne_singleton hl.eq_singleton_of_connected
  · exact hE.ne_singleton hc.eq_singleton_of_connected

private lemma rk_sdiff_singleton_eq_rank_of_not_isColoop {M : Matroid α}
    {p : α} (hnc : ¬ M.IsColoop p) : M.rk (M.E \ {p}) = M.rank := by
  have hdel := deleteElem_rank_eq_of_not_isColoop hnc
  rw [← rk_ground, delete_ground, delete_rk_eq, sdiff_idem] at hdel
  exact hdel

private lemma sdiff_singleton_nonempty_of_isNonloop_not_isColoop {M : Matroid α}
    {p : α} (hp : M.IsNonloop p) (hnc : ¬ M.IsColoop p) : (M.E \ {p}).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  have hE : M.E = {p} := Subset.antisymm h (singleton_subset_iff.mpr hp.mem_ground)
  have hcol : M.IsColoop p :=
    (isColoop_iff_forall_notMem_isCircuit hp.mem_ground).mpr fun C hC _ ↦ by
      have hsub : C ⊆ {p} := hE ▸ hC.subset_ground
      rcases subset_singleton_iff_eq.mp hsub with rfl | rfl
      · exact absurd rfl hC.nonempty.ne_empty
      · exact hC.not_indep hp.indep
  exact hnc hcol

private lemma one_le_rank_of_isNonloop {M : Matroid α} [RankFinite M] {p : α}
    (hp : M.IsNonloop p) : 1 ≤ M.rank := by
  have h1 : M.rk {p} = 1 := by rw [hp.indep.rk_eq_ncard, ncard_singleton]
  exact h1 ▸ M.rk_le_rank {p}

private lemma connected_left_of_twoSum_connected {α : Type*} {N₁ N₂ : Matroid α} {p : α}
    [N₁.Finite] [N₂.Finite] (hinter : N₁.E ∩ N₂.E = {p})
    (hp₁ : N₁.IsNonloop p) (hp₂ : N₂.IsNonloop p)
    (hnc₁ : ¬ N₁.IsColoop p) (hnc₂ : ¬ N₂.IsColoop p)
    (hconn : (N₁.twoSum N₂ p).Connected) : N₁.Connected := by
  by_contra hdisc
  rw [Matroid.connected_iff] at hdisc
  push Not at hdisc
  obtain ⟨S₀, hS₀sep, hS₀ne, hS₀ground⟩ := hdisc
  obtain ⟨S, hSsep, hSne, hpS⟩ :
      ∃ S, N₁.IsSeparator S ∧ S ≠ ∅ ∧ p ∉ S := by
    by_cases hp0 : p ∈ S₀
    · refine ⟨N₁.E \ S₀, hS₀sep.compl, ?_, fun h ↦ h.2 hp0⟩
      intro hemp
      exact hS₀ground (Subset.antisymm hS₀sep.subset_ground (sdiff_eq_empty.mp hemp))
    · exact ⟨S₀, hS₀sep, hS₀ne.ne_empty, hp0⟩
  have hSE1 : S ⊆ N₁.E \ {p} := subset_sdiff_singleton hSsep.subset_ground hpS
  have hSM : S ⊆ (N₁.twoSum N₂ p).E := by
    rw [twoSum_ground]; exact hSE1.trans (sdiff_subset_sdiff_left subset_union_left)
  have hS_rk : (N₁.twoSum N₂ p).rk S = N₁.rk S := by
    rw [twoSum_rk hinter hp₁ hp₂ hpS]
    have hS2 : S ∩ N₂.E = ∅ := by
      ext x; constructor
      · rintro ⟨hxS, hx2⟩
        have : x ∈ N₁.E ∩ N₂.E := ⟨hSsep.subset_ground hxS, hx2⟩
        rw [hinter] at this
        exact hpS (this ▸ hxS)
      · exact False.elim
    have hS1 : S ∩ N₁.E = S := inter_eq_self_of_subset_left hSsep.subset_ground
    rw [hS1, hS2, rk_empty, add_zero, insert_empty_eq, hp₂.indep.rk_eq_ncard,
      ncard_singleton, Nat.add_sub_cancel]
    exact min_eq_left (N₁.rk_mono (subset_insert p S))
  have hp_compl : p ∉ (N₁.twoSum N₂ p).E \ S := fun h ↦ (twoSum_ground N₁ N₂ p ▸ h.1).2 rfl
  have hcompl_inter1 : ((N₁.twoSum N₂ p).E \ S) ∩ N₁.E = (N₁.E \ {p}) \ S := by
    ext x; simp only [mem_inter_iff, mem_sdiff, twoSum_ground, mem_union, mem_singleton_iff]
    tauto
  have hcompl_inter2 : ((N₁.twoSum N₂ p).E \ S) ∩ N₂.E = N₂.E \ {p} := by
    ext x; simp only [mem_inter_iff, mem_sdiff, twoSum_ground, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨_, hxp⟩, _⟩, hx2⟩; exact ⟨hx2, hxp⟩
    · rintro ⟨hx2, hxp⟩
      refine ⟨⟨⟨Or.inr hx2, hxp⟩, fun hxS ↦ ?_⟩, hx2⟩
      have : x ∈ N₁.E ∩ N₂.E := ⟨hSsep.subset_ground hxS, hx2⟩
      rw [hinter] at this
      exact hxp this
  have hN1_rk_compl : N₁.rk ((N₁.E \ {p}) \ S) = N₁.rk (N₁.E \ S) := by
    rw [isColoop_iff_forall_mem_isBase] at hnc₁
    push Not at hnc₁
    obtain ⟨B₁, hB₁, hpB₁⟩ := hnc₁
    have hle1 : (B₁ ∩ S).ncard ≤ N₁.rk S :=
      (hB₁.indep.inter_right S).rk_eq_ncard ▸ N₁.rk_mono inter_subset_right
    have hB1_compl_sub : B₁ ∩ (N₁.E \ S) ⊆ (N₁.E \ {p}) \ S := by
      rintro x ⟨hxB, hx1, hxS⟩
      exact ⟨⟨hx1, fun h ↦ hpB₁ (h ▸ hxB)⟩, hxS⟩
    have hle2 : (B₁ ∩ (N₁.E \ S)).ncard ≤ N₁.rk ((N₁.E \ {p}) \ S) :=
      (hB₁.indep.inter_right _).rk_eq_ncard ▸ N₁.rk_mono hB1_compl_sub
    have hle3 : N₁.rk ((N₁.E \ {p}) \ S) ≤ N₁.rk (N₁.E \ S) :=
      N₁.rk_mono (sdiff_subset_sdiff_left sdiff_subset)
    have hB1_split : (B₁ ∩ S).ncard + (B₁ ∩ (N₁.E \ S)).ncard = N₁.rank := by
      have hsub : B₁ ∩ (N₁.E \ S) = B₁ \ S := by
        ext x; simp only [mem_inter_iff, mem_sdiff]; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
          fun h ↦ ⟨h.1, hB₁.subset_ground h.1, h.2⟩⟩
      rw [hsub, ncard_inter_add_ncard_sdiff_eq_ncard _ _ hB₁.finite, hB₁.ncard_eq_rank]
    have hsep_rk := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hSsep).2
    omega
  have hN2_rk_compl : N₂.rk (N₂.E \ {p}) = N₂.rank :=
    rk_sdiff_singleton_eq_rank_of_not_isColoop hnc₂
  have hrk2_pos : 1 ≤ N₂.rank := one_le_rank_of_isNonloop hp₂
  have hcompl_rk : (N₁.twoSum N₂ p).rk ((N₁.twoSum N₂ p).E \ S) =
      N₁.rk (N₁.E \ S) + N₂.rank - 1 := by
    rw [twoSum_rk hinter hp₁ hp₂ hp_compl, hcompl_inter1, hcompl_inter2]
    have hins1 : insert p ((N₁.E \ {p}) \ S) = N₁.E \ S := by
      ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨⟨hx1, _⟩, hxS⟩)
        · exact ⟨hp₁.mem_ground, hpS⟩
        · exact ⟨hx1, hxS⟩
      · rintro ⟨hx1, hxS⟩
        by_cases hxp : x = p
        · exact Or.inl hxp
        · exact Or.inr ⟨⟨hx1, hxp⟩, hxS⟩
    have hins2 : insert p (N₂.E \ {p}) = N₂.E := insert_sdiff_singleton.trans
      (insert_eq_of_mem hp₂.mem_ground)
    rw [hins1, hins2, rk_ground, hN1_rk_compl, hN2_rk_compl]
    exact min_eq_right (by omega)
  have h2sum_rank : (N₁.twoSum N₂ p).rank + 1 = N₁.rank + N₂.rank :=
    twoSum_rank hinter hp₁ hp₂ (Or.inl hnc₁)
  have hsep_rk := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hSsep).2
  have hS_Msep : (N₁.twoSum N₂ p).IsSeparator S := by
    rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
    exact ⟨hSM, by omega⟩
  have hne_compl : S ≠ (N₁.twoSum N₂ p).E := by
    intro heq
    obtain ⟨y, hy⟩ := sdiff_singleton_nonempty_of_isNonloop_not_isColoop hp₂ hnc₂
    have hyM : y ∈ (N₁.twoSum N₂ p).E := by
      rw [twoSum_ground]; exact ⟨Or.inr hy.1, hy.2⟩
    rw [← heq] at hyM
    have hy12 : y ∈ N₁.E ∩ N₂.E := ⟨hSsep.subset_ground hyM, hy.1⟩
    rw [hinter] at hy12
    exact hy.2 hy12
  exact (hS_Msep.eq_empty_or_eq_ground).elim hSne hne_compl

/-- **Connectedness Characterization of Two-Sums**: for finite matroids `M₁, M₂` on `α` with
`M₁.E ∩ M₂.E = {p}` such that `p` is neither a loop nor a coloop in either summand,
`M₁.twoSum M₂ p` is connected if and only if both `M₁` and `M₂` are connected. -/
theorem twoSum_connected_iff [M₁.Finite] [M₂.Finite] (hinter : M₁.E ∩ M₂.E = {p})
    (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (hnc₁ : ¬ M₁.IsColoop p) (hnc₂ : ¬ M₂.IsColoop p) :
    (M₁.twoSum M₂ p).Connected ↔ M₁.Connected ∧ M₂.Connected := by
  let M := M₁.twoSum M₂ p
  have hne1 : (M₁.E \ {p}).Nonempty := sdiff_singleton_nonempty_of_isNonloop_not_isColoop hp₁ hnc₁
  have hne2 : (M₂.E \ {p}).Nonempty := sdiff_singleton_nonempty_of_isNonloop_not_isColoop hp₂ hnc₂
  constructor
  · intro hconn
    refine ⟨connected_left_of_twoSum_connected hinter hp₁ hp₂ hnc₁ hnc₂ hconn, ?_⟩
    have hcomm : M₂.twoSum M₁ p = M₁.twoSum M₂ p := by
      rw [twoSum_def, twoSum_def, parallelConn_comm (inter_comm _ _ ▸ hinter) (.inl hp₂)]
    exact connected_left_of_twoSum_connected (inter_comm _ _ ▸ hinter) hp₂ hp₁ hnc₂ hnc₁
      (hcomm ▸ hconn)
  · intro ⟨h1, h2⟩
    rw [connected_iff_forall_circuitRel]
    have hcross : ∀ x ∈ M₁.E \ {p}, ∀ y ∈ M₂.E \ {p}, M.CircuitRel x y := by
      intro x hx y hy
      have hcx : M₁.CircuitRel x p :=
        connected_iff_forall_circuitRel.mp h1 x hx.1 p hp₁.mem_ground
      have hcy : M₂.CircuitRel y p :=
        connected_iff_forall_circuitRel.mp h2 y hy.1 p hp₂.mem_ground
      obtain ⟨C₁, hC₁, hxC₁, hpC₁⟩ := (circuitRel_iff_of_ne hx.2).mp hcx
      obtain ⟨C₂, hC₂, hyC₂, hpC₂⟩ := (circuitRel_iff_of_ne hy.2).mp hcy
      exact (twoSum_isCircuit_of_isCircuit hinter hp₁ hp₂ hC₁ hpC₁ hC₂ hpC₂).circuitRel
        (Or.inl ⟨hxC₁, hx.2⟩) (Or.inr ⟨hyC₂, hy.2⟩)
    obtain ⟨x₀, hx₀⟩ := hne1
    obtain ⟨y₀, hy₀⟩ := hne2
    intro e he f hf
    rw [twoSum_ground] at he hf
    have he' : e ∈ M₁.E \ {p} ∨ e ∈ M₂.E \ {p} := by
      rcases he.1 with h | h <;> [exact Or.inl ⟨h, he.2⟩; exact Or.inr ⟨h, he.2⟩]
    have hf' : f ∈ M₁.E \ {p} ∨ f ∈ M₂.E \ {p} := by
      rcases hf.1 with h | h <;> [exact Or.inl ⟨h, hf.2⟩; exact Or.inr ⟨h, hf.2⟩]
    rcases he' with he1 | he2 <;> rcases hf' with hf1 | hf2
    · exact (hcross e he1 y₀ hy₀).trans (hcross f hf1 y₀ hy₀).symm
    · exact hcross e he1 f hf2
    · exact (hcross f hf1 e he2).symm
    · exact (hcross x₀ hx₀ e he2).symm.trans (hcross x₀ hx₀ f hf2)

/-- **Tutte `2`-Separation of a Two-Sum**: if `M₁, M₂` are finite matroids with `M₁.E ∩ M₂.E = {p}`,
nonloop non-coloop `p`, and `3 ≤ M₁.E.ncard`, `3 ≤ M₂.E.ncard`, then `M₁.E \ {p}` defines a Tutte
`2`-separation of `M₁.twoSum M₂ p` with `tutteConn = 1`. -/
theorem twoSum_isTutteSeparation_two [M₁.Finite] [M₂.Finite] (hinter : M₁.E ∩ M₂.E = {p})
    (hp₁ : M₁.IsNonloop p) (hp₂ : M₂.IsNonloop p)
    (hnc₁ : ¬ M₁.IsColoop p) (hnc₂ : ¬ M₂.IsColoop p)
    (hcard₁ : 3 ≤ M₁.E.ncard) (hcard₂ : 3 ≤ M₂.E.ncard) :
    (M₁.twoSum M₂ p).IsTutteSeparation 2 (M₁.E \ {p}) ∧
      (M₁.twoSum M₂ p).tutteConn (M₁.E \ {p}) = 1 := by
  let M := M₁.twoSum M₂ p
  change M.IsTutteSeparation 2 (M₁.E \ {p}) ∧ M.tutteConn (M₁.E \ {p}) = 1
  have hE1_sub : M₁.E \ {p} ⊆ M.E := by
    rw [twoSum_ground]; exact sdiff_subset_sdiff_left subset_union_left
  have hcompl_eq : M.E \ (M₁.E \ {p}) = M₂.E \ {p} := by
    rw [twoSum_ground]
    ext x; simp only [mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx1 | hx2, hxp⟩, hnot⟩
      · exact False.elim (hnot ⟨hx1, hxp⟩)
      · exact ⟨hx2, hxp⟩
    · rintro ⟨hx2, hxp⟩
      refine ⟨⟨Or.inr hx2, hxp⟩, fun ⟨hx1, _⟩ ↦ ?_⟩
      have hx12 : x ∈ M₁.E ∩ M₂.E := ⟨hx1, hx2⟩
      rw [hinter] at hx12
      exact hxp hx12
  have hc1 : 2 ≤ (M₁.E \ {p}).ncard := by
    have := ncard_sdiff_singleton_add_one hp₁.mem_ground M₁.ground_finite
    omega
  have hc2 : 2 ≤ (M.E \ (M₁.E \ {p})).ncard := by
    rw [hcompl_eq]
    have := ncard_sdiff_singleton_add_one hp₂.mem_ground M₂.ground_finite
    omega
  have hrk1 : M.rk (M₁.E \ {p}) = M₁.rank := by
    have hp_not : p ∉ M₁.E \ {p} := fun h ↦ h.2 rfl
    rw [twoSum_rk hinter hp₁ hp₂ hp_not, inter_eq_self_of_subset_left sdiff_subset]
    have h2 : (M₁.E \ {p}) ∩ M₂.E = ∅ := by
      ext x; constructor
      · rintro ⟨⟨hx1, hxp⟩, hx2⟩
        have : x ∈ M₁.E ∩ M₂.E := ⟨hx1, hx2⟩
        rw [hinter] at this; exact hxp this
      · exact False.elim
    rw [h2, rk_empty, add_zero, insert_empty_eq, hp₂.indep.rk_eq_ncard, ncard_singleton,
      Nat.add_sub_cancel, insert_sdiff_singleton, insert_eq_of_mem hp₁.mem_ground, rk_ground,
      rk_sdiff_singleton_eq_rank_of_not_isColoop hnc₁, min_self]
  have hrk2 : M.rk (M.E \ (M₁.E \ {p})) = M₂.rank := by
    rw [hcompl_eq]
    have hp_not : p ∉ M₂.E \ {p} := fun h ↦ h.2 rfl
    rw [twoSum_rk hinter hp₁ hp₂ hp_not, inter_eq_self_of_subset_left sdiff_subset]
    have h1 : (M₂.E \ {p}) ∩ M₁.E = ∅ := by
      ext x; constructor
      · rintro ⟨⟨hx2, hxp⟩, hx1⟩
        have : x ∈ M₁.E ∩ M₂.E := ⟨hx1, hx2⟩
        rw [hinter] at this; exact hxp this
      · exact False.elim
    rw [h1, rk_empty, zero_add, insert_empty_eq, hp₁.indep.rk_eq_ncard, ncard_singleton,
      insert_sdiff_singleton, insert_eq_of_mem hp₂.mem_ground, rk_ground,
      rk_sdiff_singleton_eq_rank_of_not_isColoop hnc₂, add_comm 1 M₂.rank, Nat.add_sub_cancel,
      min_self]
  have h2sum_rk : M.rank + 1 = M₁.rank + M₂.rank := twoSum_rank hinter hp₁ hp₂ (Or.inl hnc₁)
  have hpos1 : 1 ≤ M₁.rank := one_le_rank_of_isNonloop hp₁
  have hpos2 : 1 ≤ M₂.rank := one_le_rank_of_isNonloop hp₂
  have hconn_eq : M.tutteConn (M₁.E \ {p}) = 1 := by
    rw [tutteConn_def, hrk1, hrk2]; omega
  exact ⟨⟨by omega, hE1_sub, hc1, hc2, by omega⟩, hconn_eq⟩

/-- **Connectedness Characterization of Disjoint-Ground Two-Sums**: for finite matroids
`M₁ : Matroid α` and `M₂ : Matroid β` with nonloop, non-coloop basepoints `p₁ ∈ M₁.E`,
`p₂ ∈ M₂.E`, `M₁.twoSumSum M₂ p₁ p₂` is connected if and only if both `M₁` and `M₂` are
connected. -/
theorem twoSumSum_connected_iff {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    [M₁.Finite] [M₂.Finite] {p₁ : α} {p₂ : β}
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    (hnc₁ : ¬ M₁.IsColoop p₁) (hnc₂ : ¬ M₂.IsColoop p₂) :
    (M₁.twoSumSum M₂ p₁ p₂).Connected ↔ M₁.Connected ∧ M₂.Connected := by
  let e₁ := isoMapEmbedding M₁ (Function.Embedding.inl : α ↪ α ⊕ β)
  let e₂ := isoMapEmbedding M₂ (parallelConnRightEmb p₁ p₂)
  have : (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).Finite := iso_finite e₁
  have : (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).Finite := iso_finite e₂
  obtain ⟨hinter, hp₁', hp₂', hc1, hc2⟩ := parallelConnSum_map_setup hp₁ hp₂
  have hnc₁' : ¬ (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).IsColoop (Sum.inl p₁) :=
    hc1.not.mpr hnc₁
  have hnc₂' : ¬ (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).IsColoop (Sum.inl p₁) :=
    hc2.not.mpr hnc₂
  have heq : M₁.twoSumSum M₂ p₁ p₂ =
      (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).twoSum
        (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) (Sum.inl p₁) := by
    rw [twoSumSum_def, parallelConnSum_def, twoSum_def]
  rw [heq, twoSum_connected_iff hinter hp₁' hp₂' hnc₁' hnc₂', e₁.connected_iff, e₂.connected_iff]

/-- **Tutte `2`-Separation of a Disjoint-Ground Two-Sum**: if `M₁ : Matroid α` and
`M₂ : Matroid β` are finite matroids with nonloop, non-coloop basepoints `p₁ ∈ M₁.E`, `p₂ ∈ M₂.E`,
and `3 ≤ M₁.E.ncard`, `3 ≤ M₂.E.ncard`, then `Sum.inl '' (M₁.E \ {p₁})` defines a Tutte
`2`-separation of `M₁.twoSumSum M₂ p₁ p₂` with `tutteConn = 1`. -/
theorem twoSumSum_isTutteSeparation_two {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    [M₁.Finite] [M₂.Finite] {p₁ : α} {p₂ : β}
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    (hnc₁ : ¬ M₁.IsColoop p₁) (hnc₂ : ¬ M₂.IsColoop p₂)
    (hcard₁ : 3 ≤ M₁.E.ncard) (hcard₂ : 3 ≤ M₂.E.ncard) :
    (M₁.twoSumSum M₂ p₁ p₂).IsTutteSeparation 2 (Sum.inl '' (M₁.E \ {p₁})) ∧
      (M₁.twoSumSum M₂ p₁ p₂).tutteConn (Sum.inl '' (M₁.E \ {p₁})) = 1 := by
  let e₁ := isoMapEmbedding M₁ (Function.Embedding.inl : α ↪ α ⊕ β)
  let e₂ := isoMapEmbedding M₂ (parallelConnRightEmb p₁ p₂)
  have : (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).Finite := iso_finite e₁
  have : (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).Finite := iso_finite e₂
  obtain ⟨hinter, hp₁', hp₂', hc1, hc2⟩ := parallelConnSum_map_setup hp₁ hp₂
  have hnc₁' : ¬ (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).IsColoop (Sum.inl p₁) :=
    hc1.not.mpr hnc₁
  have hnc₂' : ¬ (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).IsColoop (Sum.inl p₁) :=
    hc2.not.mpr hnc₂
  have hc1' : 3 ≤ (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).E.ncard := by
    rw [mapEmbedding_ground_eq,
      ncard_image_of_injective M₁.E (Function.Embedding.inl : α ↪ α ⊕ β).injective]
    exact hcard₁
  have hc2' : 3 ≤ (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E.ncard := by
    rw [mapEmbedding_ground_eq,
      ncard_image_of_injective M₂.E (parallelConnRightEmb p₁ p₂).injective]
    exact hcard₂
  have heq : M₁.twoSumSum M₂ p₁ p₂ =
      (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).twoSum
        (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) (Sum.inl p₁) := by
    rw [twoSumSum_def, parallelConnSum_def, twoSum_def]
  have himg_eq : (M₁.mapEmbedding (Function.Embedding.inl : α ↪ α ⊕ β)).E \ {Sum.inl p₁} =
      Sum.inl '' (M₁.E \ {p₁}) := by
    rw [mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨⟨a, ha, rfl⟩, hne⟩; exact ⟨a, ⟨ha, fun h ↦ hne (congr_arg Sum.inl h)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hne⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun h ↦ hne (Sum.inl.inj h)⟩
  rw [heq, ← himg_eq]
  exact twoSum_isTutteSeparation_two hinter hp₁' hp₂' hnc₁' hnc₂' hc1' hc2'

end TwoSumConnected

end PaperLib.Matroid
