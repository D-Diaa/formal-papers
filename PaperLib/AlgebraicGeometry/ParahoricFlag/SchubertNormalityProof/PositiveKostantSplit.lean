/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.KostantRankOne

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Integral PBW Splitting of the Positive Kostant Subring

For an index set `B` and integer Cartan matrix `A : Matrix B B ℤ` satisfying the Cartan
hypotheses `hdiag : ∀ i, A i i = 2`, `hoff : ∀ i j, i ≠ j → A i j ≤ 0`, and
`hsymm : ∀ i j, A i j = 0 ↔ A j i = 0`, this module proves the integral PBW splitting
`posKostantDegSplitEquiv` identifying `posKostantDeg A β` with
`∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)` via
`y ↦ ∑ m, y m * posKostantEPow A i m.1`.

## Main declarations

* `AlgebraicGeometry.Parahoric.posKostantDegSplitMap`: the `ℤ`-linear divided-power
  multiplication map.
* `AlgebraicGeometry.Parahoric.posKostantDegSplitMap_bijective`: bijectivity of the PBW split
  map under the Cartan hypotheses.
* `AlgebraicGeometry.Parahoric.posKostantDegSplitEquiv`: integral PBW splitting equivalence.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

section SplitEquiv

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

private theorem excl_mul_epow_mem_deg (i : B) (β : B →₀ ℕ) (m : Finset.Iic (β i))
    (y : posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) :
    (⟨(y : SerreUEA A), posKostantExclSubring_le A i y.1.2⟩ : posKostantSubring A) *
        (posKostantEPow A i m.1 : posKostantSubring A) ∈
      posKostantDeg A β := by
  have hm_le : m.1 ≤ β i := Finset.mem_Iic.mp m.2
  have hβ_eq : (β - m.1 • Finsupp.single i 1) + m.1 • Finsupp.single i 1 = β := by
    ext j; by_cases hj : j = i
    · subst hj; simp [Nat.sub_add_cancel hm_le]
    · simp [hj]
  have hmem := SetLike.mul_mem_graded
    ((mem_posKostantDeg_iff A (β - m.1 • Finsupp.single i 1)
      ⟨(y : SerreUEA A), posKostantExclSubring_le A i y.1.2⟩).mpr
      ((mem_posKostantExclDeg_iff A i _ _).mp y.2))
    (posKostantEPow A i m.1).2
  rwa [hβ_eq] at hmem

/-- Integral PBW split map sending a family `(m ≤ β i) ↦ y m ∈ posKostantExclDeg A i (β - m αᵢ)`
to `∑ m, y m * (ι (serreE ℚ A i))⁽ᵐ⁾ ∈ posKostantDeg A β`. -/
noncomputable def posKostantDegSplitMap (i : B) (β : B →₀ ℕ) :
    (∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) →ₗ[ℤ]
      posKostantDeg A β where
  toFun y := ∑ m : Finset.Iic (β i),
    ⟨(⟨(y m : SerreUEA A), posKostantExclSubring_le A i (y m).1.2⟩ : posKostantSubring A) *
        (posKostantEPow A i m.1 : posKostantSubring A),
      excl_mul_epow_mem_deg A i β m (y m)⟩
  map_add' y₁ y₂ := by
    apply posKostantDegVal_injective A β
    rw [posKostantDegVal_apply, map_add, posKostantDegVal_apply, posKostantDegVal_apply]
    simp_rw [← posKostantDegVal_apply A β, map_sum, posKostantDegVal_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change ((y₁ m : SerreUEA A) + (y₂ m : SerreUEA A)) * _ =
      (y₁ m : SerreUEA A) * _ + (y₂ m : SerreUEA A) * _
    exact add_mul _ _ _
  map_smul' r y := by
    apply posKostantDegVal_injective A β
    rw [posKostantDegVal_apply, map_smul, posKostantDegVal_apply]
    change (((∑ m : Finset.Iic (β i), _ : posKostantDeg A β) : SerreUEA A)) =
      r • (((∑ m : Finset.Iic (β i), _ : posKostantDeg A β) : SerreUEA A))
    simp_rw [← posKostantDegVal_apply A β, map_sum, posKostantDegVal_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change ((r • y m : posKostantExclDeg A i _) : SerreUEA A) * _ =
      ((r : ℤ) : ℚ) • ((y m : SerreUEA A) * _)
    rw [← posKostantExclDegVal_apply A i _ (r • y m), map_smul, posKostantExclDegVal_apply,
      smul_mul_assoc, Int.cast_smul_eq_zsmul]

@[simp]
theorem coe_posKostantDegSplitMap (i : B) (β : B →₀ ℕ)
    (y : ∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) :
    ((posKostantDegSplitMap A i β y : posKostantDeg A β) : SerreUEA A) =
      ∑ m : Finset.Iic (β i),
        (y m : SerreUEA A) *
          Associative.dividedPower m.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
  rw [posKostantDegSplitMap, ← posKostantDegVal_apply A β]
  change posKostantDegVal A β (∑ m : Finset.Iic (β i), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [posKostantDegVal_apply]
  change _ * ((posKostantEPow A i m.1 : posKostantSubring A) : SerreUEA A) = _
  rw [coe_posKostantEPow]

private theorem sum_excl_mul_pow_eq_zero_iff
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0)
    (i : B) (s : Finset ℕ) (y : ℕ → SerreUEA A)
    (hy : ∀ m ∈ s, y m ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i))
    (hsum : ∑ m ∈ s, y m * UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ m = 0) :
    ∀ m ∈ s, y m = 0 := by
  classical
  let bExcl := Module.Basis.ofVectorSpace ℚ (serreNPlusExcluding A i)
  let κ := Module.Basis.ofVectorSpaceIndex ℚ (serreNPlusExcluding A i)
  have he_ne : (⟨serreE ℚ A i, serreE_mem_serreESub A i⟩ : serreESub A i) ≠ 0 := fun h0 ↦
    serreE_ne_zero A hdiag hoff hsymm i (congrArg Subtype.val h0)
  let bE : Module.Basis Unit ℚ (serreESub A i) :=
    Module.Basis.mk (v := fun _ ↦ ⟨serreE ℚ A i, serreE_mem_serreESub A i⟩)
      (linearIndependent_unique_iff.mpr he_ne)
      (fun ⟨v, hv⟩ _ ↦ by
        rw [← LieSubalgebra.mem_toSubmodule, serreESub_toSubmodule_eq,
          Submodule.mem_span_singleton] at hv
        obtain ⟨c, rfl⟩ := hv
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self ())))
  let eExclOfLe : serreNPlusExcluding A i ≃ₗ[ℚ]
      ((serreNPlusExcluding A i).ofLe (serreNPlusExcluding_le_serreNPlus A i)) :=
    { toFun := fun x ↦ ⟨⟨x.1, serreNPlusExcluding_le_serreNPlus A i x.2⟩,
        (LieSubalgebra.mem_ofLe (h := serreNPlusExcluding_le_serreNPlus A i) _).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1.1,
        (LieSubalgebra.mem_ofLe (h := serreNPlusExcluding_le_serreNPlus A i) _).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eEOfLe : serreESub A i ≃ₗ[ℚ] ((serreESub A i).ofLe (serreESub_le_serreNPlus A i)) :=
    { toFun := fun x ↦ ⟨⟨x.1, serreESub_le_serreNPlus A i x.2⟩,
        (LieSubalgebra.mem_ofLe (h := serreESub_le_serreNPlus A i) _).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1.1,
        (LieSubalgebra.mem_ofLe (h := serreESub_le_serreNPlus A i) _).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ePlus : (((serreNPlusExcluding A i).ofLe (serreNPlusExcluding_le_serreNPlus A i)) ×
      ((serreESub A i).ofLe (serreESub_le_serreNPlus A i))) ≃ₗ[ℚ] serreNPlus A :=
    Submodule.prodEquivOfIsCompl _ _ (isCompl_span_serreE_serreNPlusExcluding A i).symm
  let bPlus : Module.Basis (κ ⊕ Unit) ℚ (serreNPlus A) :=
    ((bExcl.map eExclOfLe).prod (bE.map eEOfLe)).map ePlus
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (serreNPlus A).toSubmodule
  let bC := Module.Basis.ofVectorSpace ℚ C
  let μ := Module.Basis.ofVectorSpaceIndex ℚ C
  let bN : Module.Basis (κ ⊕ Unit) ℚ (serreNPlus A).toSubmodule := bPlus
  let eAll : ((serreNPlus A).toSubmodule × C) ≃ₗ[ℚ] Matrix.ToLieAlgebra ℚ A :=
    Submodule.prodEquivOfIsCompl _ _ hC
  let ι := (κ ⊕ₗ Unit) ⊕ₗ μ
  let _ : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder μ := IsWellOrder.linearOrder WellOrderingRel
  let eIdx : ι ≃ ((κ ⊕ Unit) ⊕ μ) :=
    { toFun := fun x ↦ match ofLex x with
        | Sum.inl y => Sum.inl (ofLex y)
        | Sum.inr z => Sum.inr z
      invFun := fun x ↦ match x with
        | Sum.inl y => toLex (Sum.inl (toLex y))
        | Sum.inr z => toLex (Sum.inr z)
      left_inv := fun x ↦ by rcases x with y | z <;> [rcases y with a | b <;> rfl; rfl]
      right_inv := fun x ↦ by rcases x with y | z <;> [rcases y with a | b <;> rfl; rfl] }
  let bAll : Module.Basis ι ℚ (Matrix.ToLieAlgebra ℚ A) :=
    ((bN.prod bC).map eAll).reindex eIdx.symm
  let eExcl : κ ↪o ι :=
    { toFun := fun k ↦ toLex (Sum.inl (toLex (Sum.inl k)))
      inj' := fun _ _ h ↦ Sum.inl.inj (congrArg ofLex (Sum.inl.inj (congrArg ofLex h)))
      map_rel_iff' := fun {k₁ k₂} ↦ by
        change toLex (Sum.inl (toLex (Sum.inl k₁))) ≤ toLex (Sum.inl (toLex (Sum.inl k₂))) ↔
          k₁ ≤ k₂
        exact Sum.Lex.inl_le_inl_iff.trans Sum.Lex.inl_le_inl_iff }
  let topIdx : ι := toLex (Sum.inl (toLex (Sum.inr ())))
  have hlt_top : ∀ k : κ, eExcl k < topIdx := fun k ↦
    Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inr k ())
  have hb_excl : ∀ k : κ,
      (serreNPlusExcluding A i).incl (bExcl k) = bAll (eExcl k) := fun k ↦ by
    have heq : eIdx.symm.symm (eExcl k) = Sum.inl (Sum.inl k) := rfl
    dsimp only [bAll]
    rw [Module.Basis.reindex_apply, heq]
    dsimp only [eAll, bN, bPlus]
    simp only [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, ZeroMemClass.coe_zero, add_zero]
    change _ = ((ePlus (eExclOfLe (bExcl k), 0) : serreNPlus A) : Matrix.ToLieAlgebra ℚ A)
    have hp := congrArg Subtype.val
      (Submodule.coe_prodEquivOfIsCompl' ((serreNPlusExcluding A i).ofLe
        (serreNPlusExcluding_le_serreNPlus A i)).toSubmodule
        ((serreESub A i).ofLe (serreESub_le_serreNPlus A i)).toSubmodule
        (isCompl_span_serreE_serreNPlusExcluding A i).symm (eExclOfLe (bExcl k), 0))
    dsimp only [ePlus, eExclOfLe] at hp ⊢
    rw [hp]
    simp
  have hb_top : bAll topIdx = serreE ℚ A i := by
    have heq : eIdx.symm.symm topIdx = Sum.inl (Sum.inr ()) := rfl
    dsimp only [bAll]
    rw [Module.Basis.reindex_apply, heq]
    dsimp only [eAll, bN, bPlus]
    simp only [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.coe_inl, LinearMap.coe_inr,
      ZeroMemClass.coe_zero, add_zero]
    change ((ePlus (0, eEOfLe (bE ())) : serreNPlus A) : Matrix.ToLieAlgebra ℚ A) = _
    have hp := congrArg Subtype.val
      (Submodule.coe_prodEquivOfIsCompl' ((serreNPlusExcluding A i).ofLe
        (serreNPlusExcluding_le_serreNPlus A i)).toSubmodule
        ((serreESub A i).ofLe (serreESub_le_serreNPlus A i)).toSubmodule
        (isCompl_span_serreE_serreNPlusExcluding A i).symm (0, eEOfLe (bE ())))
    dsimp only [ePlus, eEOfLe] at hp ⊢
    rw [hp]
    simp [bE]
  have hmul_pbw : ∀ (n : κ →₀ ℕ) (m : ℕ),
      bAll.pbwBasis (n.embDomain eExcl.toEmbedding) *
          UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ m =
        bAll.pbwBasis (n.embDomain eExcl.toEmbedding + Finsupp.single topIdx m) := by
    intro n m
    let n' := n.embDomain eExcl.toEmbedding
    by_cases hm : m = 0
    · subst hm; simp
    · have htop_not : topIdx ∉ n'.support := by
        intro hmem
        rw [show n'.support = n.support.map eExcl.toEmbedding from
          Finsupp.support_embDomain eExcl.toEmbedding n] at hmem
        obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
        exact (hlt_top k).ne hk
      have hn_lt : ∀ a ∈ n'.support, a < topIdx := by
        intro a ha
        rw [show n'.support = n.support.map eExcl.toEmbedding from
          Finsupp.support_embDomain eExcl.toEmbedding n] at ha
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp ha
        exact hlt_top k
      have hsupp : (n' + Finsupp.single topIdx m).support = insert topIdx n'.support := by
        ext a
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert]
        by_cases ha : a = topIdx
        · subst ha
          have hn0 : n' topIdx = 0 := Finsupp.notMem_support_iff.mp htop_not
          simp [hn0, hm]
        · constructor
          · intro hne
            right
            rwa [ite_eq_right (Ne.symm ha), add_zero] at hne
          · rintro (rfl | ha')
            · exact absurd rfl ha
            · rwa [ite_eq_right (Ne.symm ha), add_zero]
      have hsort : (n' + Finsupp.single topIdx m).support.sort (· ≤ ·) =
          n'.support.sort (· ≤ ·) ++ [topIdx] := by
        refine ((n' + Finsupp.single topIdx m).support.sortedLT_sort).eq_of_mem_iff ?_ ?_
        · have hs1 : (n'.support.sort (· ≤ ·)).SortedLT := n'.support.sortedLT_sort
          have hs2 : ([topIdx] : List ι).SortedLT := List.sortedLT_iff_pairwise.mpr (by simp)
          rw [List.sortedLT_iff_pairwise]
          refine List.pairwise_append.mpr ⟨hs1.pairwise, hs2.pairwise, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton.mp hb]
          exact hn_lt a ((Finset.mem_sort _).mp ha)
        · intro a
          rw [List.mem_append, List.mem_singleton, Finset.mem_sort, Finset.mem_sort, hsupp,
            Finset.mem_insert, or_comm]
      rw [Module.Basis.pbwBasis_eq_prod_pow, Module.Basis.pbwBasis_eq_prod_pow, hsort,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      congr 1
      · refine congrArg List.prod (List.map_congr_left fun a ha ↦ ?_)
        have ha_ne : a ≠ topIdx := (hn_lt a ((Finset.mem_sort _).mp ha)).ne
        simp [ha_ne.symm]
      · have hn0 : n' topIdx = 0 := Finsupp.notMem_support_iff.mp htop_not
        rw [hb_top, Finsupp.add_apply, hn0, zero_add, Finsupp.single_eq_same]
  have hy_span : ∀ m ∈ s, ∃ (t : Finset (κ →₀ ℕ)) (c : (κ →₀ ℕ) → ℚ),
      y m = ∑ n ∈ t, c n • bAll.pbwBasis (n.embDomain eExcl.toEmbedding) := by
    intro m hm
    have hmem := hy m hm
    have hrange :
        y m ∈ Set.range (UniversalEnvelopingAlgebra.map ℚ (serreNPlusExcluding A i).incl) := by
      rw [envelopingSubalgebra_eq_adjoin] at hmem
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨z, hz, rfl⟩; exact ⟨UniversalEnvelopingAlgebra.ι ℚ ⟨z, hz⟩, by simp⟩
      · intro r; exact ⟨algebraMap ℚ _ r, by simp⟩
      · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
      · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
    obtain ⟨w, hw_eq⟩ := hrange
    have hw : w = ∑ n ∈ (bExcl.pbwBasis.repr w).support,
        (bExcl.pbwBasis.repr w n) • bExcl.pbwBasis n := by
      have hl := (bExcl.pbwBasis.linearCombination_repr w).symm
      rw [Finsupp.linearCombination_apply] at hl
      exact hl
    refine ⟨(bExcl.pbwBasis.repr w).support, fun n ↦ bExcl.pbwBasis.repr w n, ?_⟩
    rw [← hw_eq]
    conv_lhs => rw [hw, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, Module.Basis.map_pbwBasis bExcl bAll _ eExcl hb_excl n]
  let T : ℕ → Finset (κ →₀ ℕ) := fun m ↦ if hm : m ∈ s then (hy_span m hm).choose else ∅
  let C : ℕ → (κ →₀ ℕ) → ℚ := fun m ↦
    if hm : m ∈ s then (hy_span m hm).choose_spec.choose else 0
  have hyeq : ∀ m ∈ s, y m = ∑ n ∈ T m, C m n • bAll.pbwBasis (n.embDomain eExcl.toEmbedding) := by
    intro m hm
    dsimp only [T, C]
    simp only [hm, ↓reduceDIte]
    exact (hy_span m hm).choose_spec.choose_spec
  let idx : (Σ m : ℕ, κ →₀ ℕ) → ι →₀ ℕ :=
    fun p ↦ p.2.embDomain eExcl.toEmbedding + Finsupp.single topIdx p.1
  have hidx_inj : Function.Injective idx := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ hEq
    have htop : idx ⟨m₁, n₁⟩ topIdx = idx ⟨m₂, n₂⟩ topIdx := congrArg (fun f ↦ f topIdx) hEq
    have hnot : ∀ n : κ →₀ ℕ, n.embDomain eExcl.toEmbedding topIdx = 0 := by
      intro n; by_contra hne
      have hmem : topIdx ∈ (n.embDomain eExcl.toEmbedding).support :=
        Finsupp.mem_support_iff.mpr hne
      rw [Finsupp.support_embDomain] at hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
      exact (hlt_top k).ne hk
    simp only [idx, Finsupp.add_apply, hnot, zero_add, Finsupp.single_eq_same] at htop
    subst htop
    have hsum_eq : n₁.embDomain eExcl.toEmbedding + Finsupp.single topIdx m₁ =
        n₂.embDomain eExcl.toEmbedding + Finsupp.single topIdx m₁ := hEq
    have hEq' : n₁.embDomain eExcl.toEmbedding = n₂.embDomain eExcl.toEmbedding :=
      add_right_cancel hsum_eq
    have hn : n₁ = n₂ := @Finsupp.embDomain_injective _ _ _ _ eExcl.toEmbedding n₁ n₂ hEq'
    subst hn; rfl
  have hsum_sig : ∑ p ∈ s.sigma T, C p.1 p.2 • bAll.pbwBasis (idx p) = 0 := by
    rw [← hsum, Finset.sum_sigma (s := s) (t := T)]
    symm
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hyeq m hm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_mul_assoc, hmul_pbw]
  have hlin : LinearIndependent ℚ (fun p : s.sigma T ↦ bAll.pbwBasis (idx p.1)) :=
    bAll.pbwBasis.linearIndependent.comp (fun p : s.sigma T ↦ idx p.1)
      (fun p₁ p₂ h ↦ Subtype.ext (hidx_inj h))
  have hsum_att : ∑ p : s.sigma T, C p.1.1 p.1.2 • bAll.pbwBasis (idx p.1) = 0 := by
    rw [Finset.sum_coe_sort (s.sigma T) fun p ↦ C p.1 p.2 • bAll.pbwBasis (idx p)]
    exact hsum_sig
  have hcoeff0 := linearIndependent_iff'.mp hlin Finset.univ (fun p ↦ C p.1.1 p.1.2)
    (by simpa using hsum_att)
  intro m hm
  rw [hyeq m hm]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hp : C m n = 0 := hcoeff0 ⟨⟨m, n⟩, Finset.mem_sigma.mpr ⟨hm, hn⟩⟩ (Finset.mem_univ _)
  rw [hp, zero_smul]

private theorem comul_mem_envelopingSubalgebra_span
    (W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A)) {y : SerreUEA A}
    (hy : y ∈ envelopingSubalgebra ℚ W) :
    Coalgebra.comul (R := ℚ) y ∈
      Submodule.span ℚ {t : SerreUEA A ⊗[ℚ] SerreUEA A |
        ∃ a ∈ envelopingSubalgebra ℚ W, ∃ b ∈ envelopingSubalgebra ℚ W, t = a ⊗ₜ[ℚ] b} := by
  let E := envelopingSubalgebra ℚ W
  let T : Subalgebra ℚ (SerreUEA A ⊗[ℚ] SerreUEA A) :=
    (Algebra.TensorProduct.map E.val E.val).range
  have hmem : Coalgebra.comul (R := ℚ) y ∈ T := by
    change y ∈ envelopingSubalgebra ℚ W at hy
    rw [envelopingSubalgebra_eq_adjoin] at hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι]
      have hxE : UniversalEnvelopingAlgebra.ι ℚ x ∈ E := by
        change UniversalEnvelopingAlgebra.ι ℚ x ∈ envelopingSubalgebra ℚ W
        rw [envelopingSubalgebra_eq_adjoin]; exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      exact T.add_mem ⟨⟨_, hxE⟩ ⊗ₜ[ℚ] 1, rfl⟩ ⟨1 ⊗ₜ[ℚ] ⟨_, hxE⟩, rfl⟩
    | algebraMap r =>
      have h1 : Coalgebra.comul (R := ℚ) (1 : SerreUEA A) = 1 ⊗ₜ[ℚ] 1 := by
        rw [← Bialgebra.comulAlgHom_apply (R := ℚ), map_one]; rfl
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
      exact T.smul_mem T.one_mem r
    | add _ _ _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | mul _ _ _ _ ha hb => rw [Bialgebra.comul_mul]; exact T.mul_mem ha hb
  obtain ⟨t, ht⟩ := hmem
  rw [← ht]; clear ht
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact Submodule.subset_span ⟨a.1, a.2, b.1, b.2, rfl⟩
  | add _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2

/-- Coalgebra projection isolating the `m = M` term of `y * (ι (serreE ℚ A i))⁽ᵐ⁾` for
`y ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i)`. -/
theorem comul_excl_mul_dividedPower_proj (i : B) (β : B →₀ ℕ) (M m : ℕ)
    (_hm_le : m ≤ M) {y : SerreUEA A}
    (hy_excl : y ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i))
    (hy_deg : y ∈ serreUEADeg A (natToIntRootDeg (β - m • Finsupp.single i 1))) :
    (TensorProduct.map
        (serreUEAProj A (natToIntRootDeg (β - M • Finsupp.single i 1)))
        (serreUEAProj A (natToIntRootDeg (M • Finsupp.single i 1))))
      (Coalgebra.comul (R := ℚ) (y * Associative.dividedPower m
        (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)))) =
      if m = M then
        y ⊗ₜ[ℚ] Associative.dividedPower M (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))
      else 0 := by
  classical
  let e := UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)
  let P₁ := serreUEAProj A (natToIntRootDeg (β - M • Finsupp.single i 1))
  let P₂ := serreUEAProj A (natToIntRootDeg (M • Finsupp.single i 1))
  have hmul_comul : Coalgebra.comul (R := ℚ) (y * Associative.dividedPower m e) =
      Coalgebra.comul (R := ℚ) y * Coalgebra.comul (R := ℚ) (Associative.dividedPower m e) :=
    (Bialgebra.comulAlgHom ℚ (SerreUEA A)).map_mul y _
  rw [hmul_comul, comul_dividedPower_ι_serreE]
  have hy_comul := comul_mem_envelopingSubalgebra_span A (serreNPlusExcluding A i) hy_excl
  have hterm : ∀ a ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i),
      ∀ b ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i),
      (TensorProduct.map P₁ P₂)
        ((a ⊗ₜ[ℚ] b) * ∑ k ∈ Finset.antidiagonal m,
          Associative.dividedPower k.1 e ⊗ₜ[ℚ] Associative.dividedPower k.2 e) =
        if m = M then
          P₁ (Coalgebra.counit (R := ℚ) b • a) ⊗ₜ[ℚ] Associative.dividedPower M e
        else 0 := by
    intro a _ b hb
    rw [Finset.mul_sum]
    simp_rw [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul]
    have hkill : ∀ k ∈ Finset.antidiagonal m,
        P₁ (a * Associative.dividedPower k.1 e) ⊗ₜ[ℚ] P₂ (b * Associative.dividedPower k.2 e) =
          if m = M ∧ k = (0, M) then
            P₁ (Coalgebra.counit (R := ℚ) b • a) ⊗ₜ[ℚ] Associative.dividedPower M e
          else 0 := by
      intro k hk
      have hk_sum := Finset.mem_antidiagonal.mp hk
      have hb_decomp : b = ∑ δ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
          (DirectSum.decompose (serreUEADeg A) b δ : SerreUEA A) :=
        (DirectSum.sum_support_decompose (serreUEADeg A) b).symm
      have hδ_zero : ∀ δ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
          δ ≠ 0 ∨ k.2 ≠ M →
          P₂ (((DirectSum.decompose (serreUEADeg A) b δ : serreUEADeg A δ) : SerreUEA A) *
            Associative.dividedPower k.2 e) = 0 := by
        intro δ hδ hne
        refine serreUEAProj_of_mem_ne A (SetLike.mul_mem_graded
          (DirectSum.decompose (serreUEADeg A) b δ).2
          (dividedPower_ι_serreE_mem_serreUEADeg A i k.2)) ?_
        have hδ_ne : serreUEAProj A δ b ≠ 0 := by
          rw [serreUEAProj_apply]
          intro h0
          exact (DFinsupp.mem_support_iff.mp hδ) (Subtype.ext h0)
        intro hadd
        rcases serreUEADeg_support_of_mem_excl A i hb δ hδ_ne with rfl | ⟨_, j, hj, hpos⟩
        · rw [zero_add] at hadd
          have hki := DFunLike.congr_fun (natToIntRootDeg_injective hadd) i
          simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at hki
          rcases hne with h0 | hk2
          · exact h0 rfl
          · exact hk2 hki
        · have h0 := DFunLike.congr_fun hadd j
          simp [hj] at h0
          omega
      have hP2_sum : P₂ (b * Associative.dividedPower k.2 e) =
          ∑ δ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
            P₂ (((DirectSum.decompose (serreUEADeg A) b δ : serreUEADeg A δ) : SerreUEA A) *
              Associative.dividedPower k.2 e) := by
        conv_lhs => rw [hb_decomp, Finset.sum_mul, map_sum]
      rw [hP2_sum]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, hk0⟩
        have hk1 : k.1 = 0 := by rw [hk0]
        have hk2 : k.2 = m := by rw [hk0]
        rw [hk1, Associative.dividedPower_zero, mul_one]
        have hsum_0 : (∑ δ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
            P₂ (((DirectSum.decompose (serreUEADeg A) b δ : serreUEADeg A δ) : SerreUEA A) *
              Associative.dividedPower k.2 e)) =
            P₂ (((DirectSum.decompose (serreUEADeg A) b 0 : serreUEADeg A 0) : SerreUEA A) *
              Associative.dividedPower m e) := by
          by_cases h0mem : (0 : B →₀ ℤ) ∈ (DirectSum.decompose (serreUEADeg A) b).support
          · rw [Finset.sum_eq_single 0]
            · rw [hk2]
            · intro δ hδ hδ0; exact hδ_zero δ hδ (Or.inl hδ0)
            · intro habs; exact absurd h0mem habs
          · rw [DFinsupp.notMem_support_iff.mp h0mem, Submodule.coe_zero, zero_mul, map_zero]
            exact Finset.sum_eq_zero fun δ hδ ↦ hδ_zero δ hδ (Or.inl fun h ↦ h0mem (h ▸ hδ))
        rw [hsum_0]
        have hb0_mem : ((DirectSum.decompose (serreUEADeg A) b 0 : serreUEADeg A 0) :
            SerreUEA A) ∈ envelopingSubalgebra ℚ (serreNPlus A) := by
          have hb0_excl : serreUEAProj A 0 b ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) :=
            serreUEAProj_mem_envelopingSubalgebra_serreNPlusExcluding A i hb 0
          rw [serreUEAProj_apply] at hb0_excl
          exact envelopingSubalgebra_mono ℚ (serreNPlusExcluding_le_serreNPlus A i) hb0_excl
        have hb0_span := envelopingSubalgebra_serreNPlus_deg_zero_le_span A hb0_mem
          (DirectSum.decompose (serreUEADeg A) b 0).2
        rw [Submodule.mem_span_singleton] at hb0_span
        obtain ⟨c0, hc0⟩ := hb0_span
        have hc0_eq : c0 = Coalgebra.counit (R := ℚ) b := by
          have hb_counit : Coalgebra.counit (R := ℚ) b =
              Coalgebra.counit (R := ℚ) ((DirectSum.decompose (serreUEADeg A) b 0 :
                serreUEADeg A 0) : SerreUEA A) := by
            conv_lhs => rw [hb_decomp, map_sum]
            by_cases h0mem : (0 : B →₀ ℤ) ∈ (DirectSum.decompose (serreUEADeg A) b).support
            · rw [Finset.sum_eq_single 0]
              · intro δ _ hδ0
                exact counit_eq_zero_of_mem_serreUEADeg_ne_zero A hδ0
                  (DirectSum.decompose (serreUEADeg A) b δ).2
              · intro habs; exact absurd h0mem habs
            · rw [DFinsupp.notMem_support_iff.mp h0mem, Submodule.coe_zero, map_zero]
              exact Finset.sum_eq_zero fun δ hδ ↦
                counit_eq_zero_of_mem_serreUEADeg_ne_zero A (fun h ↦ h0mem (h ▸ hδ))
                  (DirectSum.decompose (serreUEADeg A) b δ).2
          rw [hb_counit, ← hc0, map_smul]
          change _ = c0 • Coalgebra.counit (R := ℚ) (1 : SerreUEA A)
          rw [Bialgebra.counit_one, smul_eq_mul, mul_one]
        rw [← hc0, smul_mul_assoc, one_mul, map_smul,
          serreUEAProj_of_mem A (dividedPower_ι_serreE_mem_serreUEADeg A i m), hc0_eq,
          TensorProduct.tmul_smul, P₁.map_smul, TensorProduct.smul_tmul']
      · have hk2 : k.2 ≠ M := fun hk2 ↦ hcond ⟨by omega, Prod.ext (by omega) hk2⟩
        have hsum0 : (∑ δ ∈ (DirectSum.decompose (serreUEADeg A) b).support,
            P₂ (((DirectSum.decompose (serreUEADeg A) b δ : serreUEADeg A δ) : SerreUEA A) *
              Associative.dividedPower k.2 e)) = 0 :=
          Finset.sum_eq_zero fun δ hδ ↦ hδ_zero δ hδ (Or.inr hk2)
        rw [hsum0, TensorProduct.tmul_zero]
    rw [Finset.sum_congr rfl hkill]
    split_ifs with hmM
    · subst hmM
      have h0M : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
      rw [Finset.sum_eq_single (0, m)]
      · simp
      · intro k _ hkne; simp [hkne]
      · intro habs; exact absurd h0M habs
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [hmM]
  have hP_comul : ∀ t ∈ Submodule.span ℚ {t : SerreUEA A ⊗[ℚ] SerreUEA A |
        ∃ a ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i),
          ∃ b ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i), t = a ⊗ₜ[ℚ] b},
      (TensorProduct.map P₁ P₂) (t * ∑ k ∈ Finset.antidiagonal m,
        Associative.dividedPower k.1 e ⊗ₜ[ℚ] Associative.dividedPower k.2 e) =
      if m = M then
        (P₁ (TensorProduct.rid ℚ (SerreUEA A) ((Coalgebra.counit (R := ℚ)).lTensor
          (SerreUEA A) t))) ⊗ₜ[ℚ] Associative.dividedPower M e
      else 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem _ ht =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      simpa only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] using hterm a ha b hb
    | zero => simp
    | add _ _ _ _ hu hv =>
      rw [add_mul, map_add, hu, hv, map_add, map_add, map_add]
      split_ifs with h <;> simp [TensorProduct.add_tmul]
    | smul r _ _ hu =>
      rw [smul_mul_assoc, map_smul, hu, map_smul, map_smul, map_smul]
      split_ifs with h <;> simp [TensorProduct.smul_tmul]
  have hres := hP_comul (Coalgebra.comul (R := ℚ) y) hy_comul
  rw [hres]
  split_ifs with hmM
  · subst hmM
    have hrid : TensorProduct.rid ℚ (SerreUEA A) ((Coalgebra.counit (R := ℚ)).lTensor
        (SerreUEA A) (Coalgebra.comul (R := ℚ) y)) = y := by simp
    rw [hrid, serreUEAProj_of_mem A hy_deg]
  · rfl

/-- Bijectivity of `posKostantDegSplitMap A i β` under the Cartan hypotheses. -/
theorem posKostantDegSplitMap_bijective
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (β : B →₀ ℕ) :
    Function.Bijective (posKostantDegSplitMap A i β) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hy0 : ∑ m ∈ (Finset.Iic (β i)).attach,
        ((m.1.factorial : ℚ)⁻¹ • (y m : SerreUEA A)) *
          UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ m.1 = 0 := by
      have hval := congrArg (posKostantDegVal A β) hy
      rw [posKostantDegVal_apply, coe_posKostantDegSplitMap, posKostantDegVal_apply,
        ZeroMemClass.coe_zero, ZeroMemClass.coe_zero] at hval
      rw [← hval, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Associative.dividedPower_def, mul_smul_comm, smul_mul_assoc]
    let z : ℕ → SerreUEA A := fun m ↦
      if hm : m ≤ β i then (m.factorial : ℚ)⁻¹ • (y ⟨m, Finset.mem_Iic.mpr hm⟩ : SerreUEA A)
      else 0
    have hz_sum : ∑ m ∈ Finset.Iic (β i),
        z m * UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ m = 0 := by
      rw [← hy0, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [z, Finset.mem_Iic.mp m.2]
    have hz_excl : ∀ m ∈ Finset.Iic (β i),
        z m ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) := fun m hm ↦ by
      simp only [z, Finset.mem_Iic.mp hm, ↓reduceDIte]
      exact Subalgebra.smul_mem _
        ((mem_posKostantExclSubring_iff A i).mp (y ⟨m, hm⟩).1.2).2 _
    have hz0 := sum_excl_mul_pow_eq_zero_iff A hdiag hoff hsymm i (Finset.Iic (β i)) z
      hz_excl hz_sum
    ext m
    have hzm := hz0 m.1 m.2
    simp only [z, Finset.mem_Iic.mp m.2, ↓reduceDIte, smul_eq_zero, inv_eq_zero,
      Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at hzm
    exact hzm
  · intro x
    let e := UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)
    have hx_excl := envelopingSubalgebra_serreNPlus_eq_sum_excl_mul_pow A i
      ((mem_posKostantSubring_iff A).mp x.1.2).2
    have hsum_rat : ∃ y : ℕ → SerreUEA A,
        (∀ m, y m ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) ∧
          y m ∈ serreUEADeg A (natToIntRootDeg (β - m • Finsupp.single i 1))) ∧
        (x : SerreUEA A) = ∑ m ∈ Finset.range (β i + 1), y m * Associative.dividedPower m e := by
      let P : SerreUEA A → Prop := fun u ↦ ∃ y : ℕ → SerreUEA A,
        (∀ m, y m ∈ envelopingSubalgebra ℚ (serreNPlusExcluding A i) ∧
          y m ∈ serreUEADeg A (natToIntRootDeg (β - m • Finsupp.single i 1))) ∧
        serreUEAProj A (natToIntRootDeg β) u =
          ∑ m ∈ Finset.range (β i + 1), y m * Associative.dividedPower m e
      have hP : ∀ u ∈ ⨆ m : ℕ, (envelopingSubalgebra ℚ (serreNPlusExcluding A i)).toSubmodule.map
          (LinearMap.mulRight ℚ (e ^ m)), P u := by
        intro u hu
        induction hu using Submodule.iSup_induction' with
        | mem k u hu =>
          obtain ⟨y₀, hy₀, rfl⟩ := hu
          by_cases hk : k ≤ β i
          · let y₁ : ℕ → SerreUEA A := fun m ↦
              if m = k then (k.factorial : ℚ) •
                serreUEAProj A (natToIntRootDeg (β - k • Finsupp.single i 1)) y₀
              else 0
            refine ⟨y₁, fun m ↦ ?_, ?_⟩
            · by_cases hmk : m = k
              · subst hmk
                simp only [y₁, ↓reduceIte]
                exact ⟨Subalgebra.smul_mem _
                    (serreUEAProj_mem_envelopingSubalgebra_serreNPlusExcluding A i hy₀ _) _,
                  (serreUEADeg A _).smul_mem _ (serreUEAProj_mem A y₀)⟩
              · simp [y₁, hmk]
            · change serreUEAProj A (natToIntRootDeg β) (y₀ * e ^ k) = _
              rw [serreUEAProj_mul_pow_ι_serreE A i β k hk y₀, Finset.sum_eq_single k]
              · simp only [y₁, ↓reduceIte, smul_mul_assoc]
                rw [Associative.dividedPower_def, mul_smul_comm, smul_smul,
                  mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]
              · intro m _ hmk; simp [y₁, hmk]
              · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) habs
          · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨Subalgebra.zero_mem _, Submodule.zero_mem _⟩, ?_⟩
            simp only [zero_mul, Finset.sum_const_zero]
            classical
            change serreUEAProj A (natToIntRootDeg β) (y₀ * e ^ k) = 0
            conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) y₀,
              Finset.sum_mul, map_sum]
            have hek : e ^ k ∈ serreUEADeg A (natToIntRootDeg (k • Finsupp.single i 1)) :=
              pow_ι_serreE_mem_serreUEADeg A i k
            refine Finset.sum_eq_zero fun δ hδ ↦ ?_
            have hδ_ne : serreUEAProj A δ y₀ ≠ 0 := by
              rw [serreUEAProj_apply]
              intro h0
              exact (DFinsupp.mem_support_iff.mp hδ) (Subtype.ext h0)
            refine serreUEAProj_of_mem_ne A
              (SetLike.mul_mem_graded (DirectSum.decompose (serreUEADeg A) y₀ δ).2 hek) ?_
            intro hadd
            have hi_eq := DFunLike.congr_fun hadd i
            simp only [Finsupp.add_apply, natToIntRootDeg_apply, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_same, mul_one] at hi_eq
            rcases serreUEADeg_support_of_mem_excl A i hy₀ δ hδ_ne with rfl | ⟨hnn, _⟩
            · simp at hi_eq; omega
            · have := hnn i; omega
        | zero =>
          exact ⟨fun _ ↦ 0, fun _ ↦ ⟨Subalgebra.zero_mem _, Submodule.zero_mem _⟩, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨ya, hya, hsuma⟩ := ha; obtain ⟨yb, hyb, hsumb⟩ := hb
          refine ⟨fun m ↦ ya m + yb m, fun m ↦ ⟨Subalgebra.add_mem _ (hya m).1 (hyb m).1,
              (serreUEADeg A _).add_mem (hya m).2 (hyb m).2⟩, ?_⟩
          rw [map_add, hsuma, hsumb, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [add_mul]
      obtain ⟨y, hy, hsum⟩ := hP (x : SerreUEA A) hx_excl
      rw [serreUEAProj_of_mem A ((mem_posKostantDeg_iff A β _).mp x.2)] at hsum
      exact ⟨y, hy, hsum⟩
    obtain ⟨y, hy, hsum⟩ := hsum_rat
    have hint : ∀ M ≤ β i, ∀ u : posKostantDeg A β,
        (u : SerreUEA A) = ∑ m ∈ Finset.range (M + 1), y m * Associative.dividedPower m e →
        ∀ m ≤ M, y m ∈ posKostantSubring A := by
      intro M
      induction M with
      | zero =>
        intro _ u hu m hm
        obtain rfl : m = 0 := Nat.le_zero.mp hm
        rw [Finset.sum_range_one, Associative.dividedPower_zero, mul_one] at hu
        exact hu ▸ u.1.2
      | succ M ih =>
        intro hM_le u hu m hm_le
        let M' := M + 1
        let β₁ := β - M' • Finsupp.single i 1
        let β₂ := M' • Finsupp.single i 1
        have hβ_eq : β₁ + β₂ = β := by
          ext j; by_cases hj : j = i
          · subst hj; simp [β₁, β₂, M', Nat.sub_add_cancel hM_le]
          · simp [β₁, β₂, hj]
        let c := posKostantComulComponent A β₁ β₂ ⟨u.1, by simp [hβ_eq]⟩
        have hc_tmul : ∃ w : posKostantDeg A β₁, c = w ⊗ₜ[ℤ] posKostantEPow A i M' := by
          clear hu
          induction c using TensorProduct.inductionOn with
          | tmul a b =>
            obtain ⟨z, rfl⟩ := posKostantDeg_nsmul_single_mem_zspan A hdiag hoff hsymm i M' b
            exact ⟨z • a, by rw [TensorProduct.smul_tmul]⟩
          | add u₁ u₂ hu₁ hu₂ =>
            obtain ⟨w₁, hw₁⟩ := hu₁; obtain ⟨w₂, hw₂⟩ := hu₂
            exact ⟨w₁ + w₂, by rw [hw₁, hw₂, TensorProduct.add_tmul]⟩
        obtain ⟨w, hw⟩ := hc_tmul
        have hL : posKostantDegTensorMap A β₁ β₂ c =
            (w : SerreUEA A) ⊗ₜ[ℚ] Associative.dividedPower M' e := by
          rw [hw, posKostantDegTensorMap_tmul, coe_posKostantEPow]
        have hR : posKostantDegTensorMap A β₁ β₂ c =
            y M' ⊗ₜ[ℚ] Associative.dividedPower M' e := by
          rw [posKostantDegTensorMap_comulComponent]
          change (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
              (serreUEAProj A (natToIntRootDeg β₂)))
              (Coalgebra.comul (R := ℚ) (u : SerreUEA A)) = _
          rw [hu, map_sum, map_sum, Finset.sum_eq_single M']
          · rw [comul_excl_mul_dividedPower_proj A i β M' M' le_rfl (hy M').1 (hy M').2]
            simp [e]
          · intro k hk hne
            have hk_le : k ≤ M' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [comul_excl_mul_dividedPower_proj A i β M' k hk_le (hy k).1 (hy k).2]
            simp [hne]
          · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M')) habs
        have hdiff : ((w : SerreUEA A) - y M') ⊗ₜ[ℚ] Associative.dividedPower M' e = 0 := by
          rw [TensorProduct.sub_tmul, ← hL, ← hR, sub_self]
        have hw_eq : (w : SerreUEA A) - y M' = 0 := by
          by_contra hne
          exact TauCeti.tmul_ne_zero hne
            (dividedPower_ι_serreE_ne_zero A hdiag hoff hsymm i M') hdiff
        have hyM'_mem : y M' ∈ posKostantSubring A := by
          rw [← sub_eq_zero.mp hw_eq]; exact w.1.2
        by_cases hmM' : m = M'
        · exact hmM' ▸ hyM'_mem
        · have hm_lt : m ≤ M := Nat.le_of_lt_succ (lt_of_le_of_ne hm_le hmM')
          let term : posKostantDeg A β :=
            ⟨(⟨y M', hyM'_mem⟩ : posKostantSubring A) *
                (posKostantEPow A i M' : posKostantSubring A),
              excl_mul_epow_mem_deg A i β ⟨M', Finset.mem_Iic.mpr hM_le⟩
                ⟨⟨y M', (mem_posKostantExclSubring_iff A i).mpr
                  ⟨((mem_posKostantSubring_iff A).mp hyM'_mem).1, (hy M').1⟩⟩,
                  (mem_posKostantExclDeg_iff A i _ _).mpr (hy M').2⟩⟩
          have hu' : ((u - term : posKostantDeg A β) : SerreUEA A) =
              ∑ k ∈ Finset.range (M + 1), y k * Associative.dividedPower k e := by
            rw [Submodule.coe_sub, AddSubgroupClass.coe_sub, hu, Finset.sum_range_succ]
            change (∑ k ∈ Finset.range (M + 1), y k * Associative.dividedPower k e +
              y M' * Associative.dividedPower M' e) -
              ((y M' : SerreUEA A) * (posKostantEPow A i M' : SerreUEA A)) = _
            rw [coe_posKostantEPow]
            exact add_sub_cancel_right _ _
          exact ih (Nat.le_of_succ_le hM_le) (u - term) hu' m hm_lt
    have hy_mem := hint (β i) le_rfl x hsum
    have hIic : Finset.Iic (β i) = Finset.range (β i + 1) := by ext m; simp
    refine ⟨fun m ↦ ⟨⟨y m.1, (mem_posKostantExclSubring_iff A i).mpr
        ⟨((mem_posKostantSubring_iff A).mp (hy_mem m.1 (Finset.mem_Iic.mp m.2))).1,
          (hy m.1).1⟩⟩,
      (mem_posKostantExclDeg_iff A i _ _).mpr (hy m.1).2⟩, ?_⟩
    apply posKostantDegVal_injective A β
    rw [posKostantDegVal_apply, coe_posKostantDegSplitMap, posKostantDegVal_apply, hsum]
    change ∑ m : Finset.Iic (β i), y m.1 * Associative.dividedPower m.1 e =
      ∑ m ∈ Finset.range (β i + 1), y m * Associative.dividedPower m e
    rw [← hIic, ← Finset.sum_coe_sort (Finset.Iic (β i))]

/-- Integral PBW splitting equivalence
`posKostantDeg A β ≃ₗ[ℤ] (∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • single i 1))`. -/
noncomputable def posKostantDegSplitEquiv
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (β : B →₀ ℕ) :
    posKostantDeg A β ≃ₗ[ℤ]
      (∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) :=
  (LinearEquiv.ofBijective (posKostantDegSplitMap A i β)
    (posKostantDegSplitMap_bijective A hdiag hoff hsymm i β)).symm

@[simp]
theorem posKostantDegSplitEquiv_symm_apply
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (β : B →₀ ℕ)
    (y : ∀ m : Finset.Iic (β i), posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) :
    (posKostantDegSplitEquiv A hdiag hoff hsymm i β).symm y = posKostantDegSplitMap A i β y := by
  apply (posKostantDegSplitEquiv A hdiag hoff hsymm i β).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Eq.symm ((LinearEquiv.symm_apply_eq _).mpr rfl)

end SplitEquiv

end AlgebraicGeometry.Parahoric
