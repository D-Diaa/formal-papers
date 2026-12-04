module

public import PaperLib.Combinatorics.MatroidHodge.SplittingGysin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Semi-Small Decomposition Surjectivity and Submodular Pullback

Completes the Braden–Huh–Matherne–Proudfoot–Wang (2020) semi-small orthogonal decomposition of
`ChowRing ℝ M` along deletion of an element `i ∈ M.E`:
- `chowSplitDivisor_chowSubmodClass`: pullback of an ample class on `M ＼ {i}` to each splitting
  summand `M ↾ F ⊗ M ／ insert i F` is a sum of ample classes `ℓ_L ⊗ₜ 1 + 1 ⊗ₜ ℓ_R`.
- `semiSmall_surj_of_not_isColoop`: homogeneous surjectivity onto `chowPiece ℝ M k` for non-coloops.
- `semiSmall_surj_of_isColoop`: homogeneous surjectivity onto `chowPiece ℝ M k` for coloops.
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

section SplittingSubmod
variable {α : Type*}

/-- **Submodular Compatibility of `chowSplitDivisor`**: sends an ample class on `M ＼ {i}` to
`ℓ_L ⊗ₜ 1 + 1 ⊗ₜ ℓ_R` with `ℓ_L` ample on `M ↾ F` and `ℓ_R` ample on `M ／ insert i F`. -/
theorem chowSplitDivisor_chowSubmodClass {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} (F : SplittingFlat M i) {c' : Set α → ℝ}
    (hc' : IsStrictlySubmodular (M ＼ ({i} : Set α)) c') :
    ∃ ℓL ℓR, IsAmpleChowClass (M ↾ (F.carrier : Set α)) ℓL ∧
      IsAmpleChowClass (M ／ (F.lift : Set α)) ℓR ∧
      chowSplitDivisor F (chowSubmodClass (M ＼ ({i} : Set α)) c') =
        ℓL ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓR := by
  classical
  let _ := Fintype.ofFinite (M ＼ ({i} : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ↾ (F.carrier : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ／ (F.lift : Set α)).ProperFlat
  obtain ⟨a₀, b₀, ha₀F, hb₀F', hcL, hcR⟩ :=
    exists_strictlySubmodular_split F.mem_ground F.notMem F.insert_ne_ground hc'
  let cL : Set α → ℝ := fun A ↦
    let _ := Classical.dec (a₀ ∈ A); c' A - if a₀ ∈ A then c' (F.carrier : Set α) else 0
  let cR : Set α → ℝ := fun B ↦
    let _ := Classical.dec (b₀ ∈ B)
    c' (B ∪ (F.carrier : Set α)) - c' (F.carrier : Set α) +
      if b₀ ∈ B then c' (F.carrier : Set α) else 0
  refine ⟨chowSubmodClass (M ↾ (F.carrier : Set α)) cL,
    chowSubmodClass (M ／ (F.lift : Set α)) cR,
    ⟨cL, hcL, rfl⟩, ⟨cR, hcR, rfl⟩, ?_⟩
  rw [chowSubmodClass_def, map_sum]
  simp_rw [map_smul]
  have hsplit : ∑ G : (M ＼ ({i} : Set α)).ProperFlat,
        c' (G : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
      (∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦ G < F.toDelete),
        c' (G : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) +
      c' (F.carrier : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) +
      (∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
        F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))),
        c' (G : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) := by
    have hFsum : c' (F.carrier : Set α) •
          chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) =
        ∑ G : (M ＼ ({i} : Set α)).ProperFlat,
          if G = F.toDelete then
            c' (G : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)
          else 0 := by simp
    rw [Finset.sum_filter, Finset.sum_filter, hFsum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    by_cases hlt : G < F.toDelete
    · simp [hlt, hlt.ne, not_lt_of_gt hlt]
    · by_cases hEq : G = F.toDelete
      · subst hEq; simp
      · by_cases hgt : F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))
        · simp [hlt, hEq, hgt]
        · have h0 : chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) = 0 :=
            chowSplitDivisor_chowFlatClass_of_other F hlt hEq hgt
          simp [hlt, hEq, hgt, h0]
  have hsumL : (∑ G ∈ Finset.univ.filter
        (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦ G < F.toDelete),
        c' (G : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) =
      (∑ K : (M ↾ (F.carrier : Set α)).ProperFlat,
        c' (K : Set α) • chowFlatClass ℝ (M ↾ (F.carrier : Set α)) K) ⊗ₜ[ℝ] 1 := by
    rw [TensorProduct.sum_tmul]
    let fL : ∀ G ∈ Finset.univ.filter
        (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦ G < F.toDelete),
        (M ↾ (F.carrier : Set α)).ProperFlat := fun G hG ↦
      ProperFlat.restrictOfLt (G := F.carrier)
        (F := ⟨⟨(G : Set α), ((restrictFlat_isFlat_iff M F.carrier.carrier).mp
          (by rw [ProperFlat.coe_carrier, ← F.delete_restrict_eq, ← ProperFlat.coe_carrier,
                restrictFlat_isFlat_iff]
              exact ⟨(Finset.mem_filter.mp hG).2.le, G.carrier.isFlat⟩)).2⟩,
          by obtain ⟨a, ha, _⟩ := G.exists_mem_sdiff_loops
             refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
             have h0 : (G : Set α) = ∅ := by
               have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
               simpa [Flat.coe_bot, loops_eq_empty] using this
             exact (h0 ▸ ha : a ∈ (∅ : Set α)),
          lt_of_lt_of_le (show (⟨(G : Set α), _⟩ : M.Flat) < F.carrier.carrier from
            (Finset.mem_filter.mp hG).2) F.carrier.lt_top.le⟩) (Finset.mem_filter.mp hG).2
    refine Finset.sum_bij fL
      (fun _ _ ↦ Finset.mem_univ _)
      (fun G₁ _ G₂ _ hEq ↦ SetLike.coe_injective
        (congrArg (fun K : (M ↾ (F.carrier : Set α)).ProperFlat ↦ (K : Set α)) hEq))
      (fun K _ ↦ by
        have hKsub : (K : Set α) ⊆ (F.carrier : Set α) := K.subset_ground
        have hK_M : M.IsFlat (K : Set α) :=
          ((restrictFlat_isFlat_iff M F.carrier.carrier).mp K.carrier.isFlat).2
        let G : (M ＼ ({i} : Set α)).ProperFlat :=
          { carrier := ⟨(K : Set α), by
              have h : (M ＼ ({i} : Set α)).IsFlat ((K : Set α) \ {i}) :=
                deleteSingle_isFlat_sdiff M i hK_M
              have hEq : (K : Set α) \ {i} = (K : Set α) :=
                Set.sdiff_singleton_eq_self fun hiK ↦ F.notMem (hKsub hiK)
              rwa [hEq] at h⟩
            bot_lt := by
              obtain ⟨a, ha, _⟩ := K.exists_mem_sdiff_loops
              refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
              have h0 : (K : Set α) = ∅ := by
                have := congrArg (fun X : (M ＼ ({i} : Set α)).Flat ↦ (X : Set α)) hEq.symm
                simpa [Flat.coe_bot, loops_eq_empty] using this
              exact (h0 ▸ ha : a ∈ (∅ : Set α))
            lt_top := lt_of_lt_of_le (show (⟨(K : Set α), _⟩ : (M ＼ ({i} : Set α)).Flat) <
                F.toDelete.carrier from K.lt_top) F.toDelete.lt_top.le }
        exact ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.lt_top⟩, SetLike.coe_injective rfl⟩)
      (fun G hG ↦ by
        have hlt := (Finset.mem_filter.mp hG).2
        rw [chowSplitDivisor_chowFlatClass_of_lt F hlt (fL G hG) rfl, TensorProduct.smul_tmul']
        rfl)
  have hsumR : (∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
        F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))),
        c' (G : Set α) • chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) =
      1 ⊗ₜ[ℝ] (∑ L : (M ／ (F.lift : Set α)).ProperFlat,
        c' ((L : Set α) ∪ (F.carrier : Set α)) • chowFlatClass ℝ (M ／ (F.lift : Set α)) L) := by
    rw [TensorProduct.tmul_sum]
    let fR : ∀ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
        F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))),
        (M ／ (F.lift : Set α)).ProperFlat := fun G hG ↦
      ⟨⟨(G : Set α) \ (F.carrier : Set α), by
        have hgt := (Finset.mem_filter.mp hG).2
        rw [← ProperFlat.coe_carrier, contractFlat_isFlat_iff]
        have hGsub : (G : Set α) ⊆ M.E \ {i} := by
          simpa [delete_ground] using G.subset_ground
        refine ⟨fun x ⟨hxG, hxF⟩ ↦ ⟨(hGsub hxG).1, fun hx ↦ hx.elim (hGsub hxG).2 hxF⟩, ?_⟩
        have hunion : ((G : Set α) \ (F.carrier : Set α)) ∪ insert i (F.carrier : Set α) =
            insert i (G : Set α) := by
          ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
          have hFG : (F.carrier : Set α) ⊆ (G : Set α) := hgt.1.le
          tauto
        simpa [SplittingFlat.coe_lift, hunion] using hgt.2⟩,
        by obtain ⟨x, hxG, hxF⟩ := exists_of_ssubset (Finset.mem_filter.mp hG).2.1
           refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
           have h0 : (G : Set α) \ (F.carrier : Set α) = ∅ := by
             have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq.symm
             change (G : Set α) \ (F.carrier : Set α) =
               ((⊥ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
             rwa [Flat.coe_bot, loops_eq_empty] at h1
           exact (h0 ▸ (show x ∈ (G : Set α) \ (F.carrier : Set α) from ⟨hxG, hxF⟩) :
             x ∈ (∅ : Set α)),
        by obtain ⟨b, hbE', hbG⟩ := exists_of_ssubset G.lt_top
           rw [Flat.coe_top, delete_ground] at hbE'
           refine lt_of_le_of_ne le_top fun hEq ↦ ?_
           have htop : (G : Set α) \ (F.carrier : Set α) =
               M.E \ insert i (F.carrier : Set α) := by
             have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq
             change (G : Set α) \ (F.carrier : Set α) =
               ((⊤ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
             rwa [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at h1
           have hbF : b ∉ (F.carrier : Set α) :=
             fun h ↦ hbG ((Finset.mem_filter.mp hG).2.1.le h)
           exact hbG (htop.symm ▸ (show b ∈ M.E \ insert i (F.carrier : Set α) from
             ⟨hbE'.1, fun h ↦ h.elim hbE'.2 hbF⟩)).1⟩
    refine Finset.sum_bij fR
      (fun _ _ ↦ Finset.mem_univ _)
      (fun G₁ hG₁ G₂ hG₂ hEq ↦ by
        have h1 := (Finset.mem_filter.mp hG₁).2.1.le
        have h2 := (Finset.mem_filter.mp hG₂).2.1.le
        have hset : (G₁ : Set α) \ (F.carrier : Set α) =
            (G₂ : Set α) \ (F.carrier : Set α) :=
          congrArg (fun K : (M ／ (F.lift : Set α)).ProperFlat ↦ (K : Set α)) hEq
        exact SetLike.coe_injective (by
          rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2,
            SplittingFlat.coe_toDelete, hset]))
      (fun L _ ↦ by
        have hLsub : (L : Set α) ⊆ M.E \ insert i (F.carrier : Set α) := by
          simpa [contract_ground, SplittingFlat.coe_lift] using L.subset_ground
        have hLflat : M.IsFlat ((L : Set α) ∪ insert i (F.carrier : Set α)) :=
          ((contractFlat_isFlat_iff M F.lift.carrier).mp L.carrier.isFlat).2
        have hUF : ((L : Set α) ∪ insert i (F.carrier : Set α)) \ {i} =
            (L : Set α) ∪ (F.carrier : Set α) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          refine ⟨fun ⟨hx, hne⟩ ↦
              hx.elim Or.inl (fun h ↦ h.elim (fun h1 ↦ absurd h1 hne) Or.inr),
            fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun h1 ↦ (hLsub h).2 (Or.inl h1)⟩)
              (fun h ↦ ⟨Or.inr (Or.inr h), fun h1 ↦ F.notMem (h1 ▸ h)⟩)⟩
        have hins : insert i ((L : Set α) ∪ (F.carrier : Set α)) =
            (L : Set α) ∪ insert i (F.carrier : Set α) := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
        let G : (M ＼ ({i} : Set α)).ProperFlat :=
          { carrier := ⟨(L : Set α) ∪ (F.carrier : Set α),
              hUF ▸ deleteSingle_isFlat_sdiff M i hLflat⟩
            bot_lt := by
              obtain ⟨a, ha, _⟩ := F.carrier.exists_mem_sdiff_loops
              refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
              have h0 : (L : Set α) ∪ (F.carrier : Set α) = ∅ := by
                have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
                simpa [Flat.coe_bot, loops_eq_empty] using this
              exact (h0 ▸ Or.inr ha : a ∈ (∅ : Set α))
            lt_top := by
              obtain ⟨b, hbE', hbL⟩ := exists_of_ssubset L.lt_top
              rw [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at hbE'
              refine lt_of_le_of_ne le_top fun hEq ↦ ?_
              have htop : (L : Set α) ∪ (F.carrier : Set α) = M.E \ {i} := by
                have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
                simpa [Flat.coe_top, delete_ground] using this
              have hbIn : b ∈ (L : Set α) ∪ (F.carrier : Set α) :=
                htop.symm ▸ ⟨hbE'.1, fun h ↦ hbE'.2 (Or.inl h)⟩
              exact hbIn.elim hbL (fun h ↦ hbE'.2 (Or.inr h)) }
        have hFG : F.toDelete < G := by
          obtain ⟨a, haL, _⟩ := L.exists_mem_sdiff_loops
          exact lt_of_le_of_ne subset_union_right fun hEq ↦
            (hLsub haL).2 (Or.inr (show a ∈ (F.carrier : Set α) by
              have h1 : (F.carrier : Set α) = (L : Set α) ∪ (F.carrier : Set α) :=
                congrArg (fun K : (M ＼ ({i} : Set α)).ProperFlat ↦ (K : Set α)) hEq
              exact h1.symm ▸ Or.inl haL))
        refine ⟨G, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hFG, by
              change M.IsFlat (insert i ((L : Set α) ∪ (F.carrier : Set α)))
              rwa [hins]⟩,
          SetLike.coe_injective ?_⟩
        change ((L : Set α) ∪ (F.carrier : Set α)) \ (F.carrier : Set α) = (L : Set α)
        ext x; simp only [Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hx, hnot⟩ ↦ hx.elim id (fun h ↦ absurd h hnot),
          fun hx ↦ ⟨Or.inl hx, fun h ↦ (hLsub hx).2 (Or.inr h)⟩⟩)
      (fun G hG ↦ by
        have hgt := (Finset.mem_filter.mp hG).2
        rw [chowSplitDivisor_chowFlatClass_of_gt F hgt (fR G hG) rfl, TensorProduct.tmul_smul]
        congr 2; exact (sdiff_union_of_subset hgt.1.le).symm)
  have hFself : chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) =
      -(bergmanBetaClass ℝ (M ↾ (F.carrier : Set α)) ⊗ₜ[ℝ] 1 +
        1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (F.lift : Set α))) :=
    chowSplitDivisor_chowFlatClass_self F
  have ha1 : a₀ ∈ (M ↾ (F.carrier : Set α)).E \ (M ↾ (F.carrier : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using ha₀F)
  have hb2 : b₀ ∈ (M ／ (F.lift : Set α)).E \ (M ／ (F.lift : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [contract_ground, SplittingFlat.coe_lift] using hb₀F')
  have hcL_eq : chowSubmodClass (M ↾ (F.carrier : Set α)) cL =
      (∑ K : (M ↾ (F.carrier : Set α)).ProperFlat,
        c' (K : Set α) • chowFlatClass ℝ (M ↾ (F.carrier : Set α)) K) -
      c' (F.carrier : Set α) • bergmanBetaClass ℝ (M ↾ (F.carrier : Set α)) := by
    rw [chowSubmodClass_def, ← chowBetaClass_eq_bergmanBetaClass ℝ ha1, chowBetaClass_def,
      chowIncidenceForm_eq_sum, map_sum, Finset.sum_filter, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    simp_rw [← chowFlatClass_def]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp only [cL, ProperFlat.coe_carrier]
    by_cases h : a₀ ∈ (K : Set α) <;> simp [h, sub_smul]
  have hcR_eq : chowSubmodClass (M ／ (F.lift : Set α)) cR =
      (∑ L : (M ／ (F.lift : Set α)).ProperFlat,
        c' ((L : Set α) ∪ (F.carrier : Set α)) • chowFlatClass ℝ (M ／ (F.lift : Set α)) L) -
      c' (F.carrier : Set α) • bergmanAlphaClass ℝ (M ／ (F.lift : Set α)) := by
    rw [chowSubmodClass_def, ← chowAlphaClass_eq_bergmanAlphaClass ℝ hb2, chowAlphaClass_def,
      chowComplForm_eq_sum, map_sum, Finset.sum_filter, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    simp_rw [← chowFlatClass_def]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    simp only [cR, ProperFlat.coe_carrier]
    by_cases h : b₀ ∈ (L : Set α) <;> simp [h, sub_smul]
  rw [hsplit, hsumL, hsumR, hFself, hcL_eq, hcR_eq, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_neg, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

end SplittingSubmod

/-! ### 4. Algebraic and Homogeneous Surjectivity of the Semi-Small Decomposition -/

section Surjectivity
variable {α : Type*}

attribute [local instance] gradedAlgebraChowPiece

private lemma chowGysinMap_mk_tmul_mk {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat)
    (p : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ)
    (q : MvPolynomial (M ／ (G : Set α)).ProperFlat ℝ) :
    chowGysinMap G (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) =
      gysinLeftPoly G p * gysinRightPoly G q * chowFlatClass ℝ M G := rfl

/-- Homogeneous projection of `A ⊗[ℝ] B` onto `tensorPiece 𝒜 ℬ m` using `DirectSum.decompose`. -/
noncomputable def tensorPieceProj {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] (m : ℕ) :
    A ⊗[ℝ] B →ₗ[ℝ] A ⊗[ℝ] B :=
  TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun a b ↦ ∑ j ∈ Finset.range (m + 1),
      ((DirectSum.decompose 𝒜 a j : 𝒜 j) : A) ⊗ₜ[ℝ]
        ((DirectSum.decompose ℬ b (m - j) : ℬ (m - j)) : B))
    (fun a₁ a₂ b ↦ by
      simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun r a b ↦ by
      simp only [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul,
        TensorProduct.smul_tmul', Finset.smul_sum])
    (fun a b₁ b₂ ↦ by
      simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun r a b ↦ by
      simp only [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul,
        TensorProduct.tmul_smul, Finset.smul_sum]))

@[simp]
lemma tensorPieceProj_tmul {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] (m : ℕ) (a : A) (b : B) :
    tensorPieceProj 𝒜 ℬ m (a ⊗ₜ[ℝ] b) =
      ∑ j ∈ Finset.range (m + 1),
        ((DirectSum.decompose 𝒜 a j : 𝒜 j) : A) ⊗ₜ[ℝ]
          ((DirectSum.decompose ℬ b (m - j) : ℬ (m - j)) : B) := rfl

lemma tensorPieceProj_mem {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] (m : ℕ) (z : A ⊗[ℝ] B) :
    tensorPieceProj 𝒜 ℬ m z ∈ tensorPiece 𝒜 ℬ m := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul a b =>
    change (∑ j ∈ Finset.range (m + 1),
      ((DirectSum.decompose 𝒜 a j : 𝒜 j) : A) ⊗ₜ[ℝ]
        ((DirectSum.decompose ℬ b (m - j) : ℬ (m - j)) : B)) ∈ tensorPiece 𝒜 ℬ m
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact tmul_mem_tensorPiece_of_eq (by omega) (SetLike.coe_mem _) (SetLike.coe_mem _)

lemma exists_sum_tensorPieceProj {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] (z : A ⊗[ℝ] B) :
    ∃ N : ℕ, ∀ n ≥ N, z = ∑ m ∈ Finset.range n, tensorPieceProj 𝒜 ℬ m z := by
  classical
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨N₁, hN₁⟩ := h₁; obtain ⟨N₂, hN₂⟩ := h₂
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp_rw [map_add, Finset.sum_add_distrib]
    rw [← hN₁ n (le_trans (le_max_left _ _) hn), ← hN₂ n (le_trans (le_max_right _ _) hn)]
  | tmul a b =>
    let sA := (DirectSum.decompose 𝒜 a).support
    let sB := (DirectSum.decompose ℬ b).support
    let N := sA.sup id + sB.sup id + 1
    refine ⟨N, fun n hn ↦ ?_⟩
    have ha := DirectSum.sum_support_decompose 𝒜 a
    have hb := DirectSum.sum_support_decompose ℬ b
    have hEq : a ⊗ₜ[ℝ] b = ∑ i ∈ sA, ∑ j ∈ sB,
        ((DirectSum.decompose 𝒜 a i : 𝒜 i) : A) ⊗ₜ[ℝ] ((DirectSum.decompose ℬ b j : ℬ j) : B) := by
      conv_lhs => rw [← ha, ← hb]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ TensorProduct.tmul_sum _ _ _
    simp_rw [tensorPieceProj_tmul]
    rw [hEq, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p hp _ ↦ ?_)
      (fun p₁ _ _ p₂ _ _ hEq ↦ ?_) (fun q hq hne ↦ ?_)
      (fun p _ _ ↦ by
        have hsub : p.1 + p.2 - p.1 = p.2 := Nat.add_sub_cancel_left p.1 p.2
        rw [hsub])
    · obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      have h1 : p.1 ≤ sA.sup id := Finset.le_sup (f := id) hp1
      have h2 : p.2 ≤ sB.sup id := Finset.le_sup (f := id) hp2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_range.mpr (by dsimp only; omega)⟩
    · have h1 : p₁.1 = p₂.1 := congrArg Sigma.snd hEq
      have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst hEq
      cases p₁; cases p₂; dsimp at h1 h2; subst h1
      have : _ = _ := Nat.add_left_cancel h2; subst this; rfl
    · obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      have hqle : q.2 ≤ q.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)
      have ha_ne : DirectSum.decompose 𝒜 a q.2 ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hb_ne : DirectSum.decompose ℬ b (q.1 - q.2) ≠ 0 := fun h0 ↦ hne (by simp [h0])
      refine ⟨⟨q.2, q.1 - q.2⟩, Finset.mem_sigma.mpr ⟨DFinsupp.mem_support_iff.mpr ha_ne,
        DFinsupp.mem_support_iff.mpr hb_ne⟩, hne, ?_⟩
      cases q; dsimp at hqle ⊢
      refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)

/-- Helper: extracting the degree-`k` component of a sum of graded pieces via
`DirectSum.decompose`. -/
private lemma decompose_eq_of_mem_piece {M : Matroid α} [M.Finite] {k m : ℕ}
    {x : ChowRing ℝ M} (hx : x ∈ chowPiece ℝ M m) :
    ((DirectSum.decompose (chowPiece ℝ M) x k : chowPiece ℝ M k) : ChowRing ℝ M) =
      if m = k then x else 0 := by
  by_cases hmk : m = k
  · subst hmk; simp [DirectSum.decompose_of_mem (chowPiece ℝ M) hx]
  · simp only [hmk, ite_false]
    rw [DirectSum.decompose_of_mem (chowPiece ℝ M) hx, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmk),
      Submodule.coe_zero]

/-- Core algebraic surjectivity of the semi-small decomposition: the submodule spanned by the
base image (`π_i^*` if non-coloop, `chowColoopLift` if coloop) and all splitting Gysin images
equals `⊤`. -/
private lemma semiSmall_span_eq_top {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} (hi : i ∈ M.E) (hE' : (M.E \ {i}).Nonempty) [Decidable (M.IsColoop i)] :
    let Vbase : Submodule ℝ (ChowRing ℝ M) :=
      if hc : M.IsColoop i then LinearMap.range (chowColoopLift M hc hE').toLinearMap
      else LinearMap.range (chowDeletePullback M i).toLinearMap
    let V : Submodule ℝ (ChowRing ℝ M) :=
      Vbase ⊔ ⨆ F : SplittingFlat M i, LinearMap.range (splitGysin F)
    V = ⊤ := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (SplittingFlat M i)
  intro Vbase V
  have h1V : (1 : ChowRing ℝ M) ∈ V := by
    refine Submodule.mem_sup_left ?_
    dsimp only [Vbase]
    split_ifs with hc
    · exact ⟨1, map_one (chowColoopLift M hc hE')⟩
    · exact ⟨1, map_one (chowDeletePullback M i)⟩
  have hV_pull : ∀ (y : ChowRing ℝ (M ＼ ({i} : Set α))) (v : ChowRing ℝ M),
      v ∈ V → chowDeletePullback M i y * v ∈ V := by
    intro y v hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mul_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · dsimp only [Vbase] at hv₁ ⊢
      split_ifs at hv₁ ⊢ with hc
      · obtain ⟨u, rfl⟩ := hv₁
        refine ⟨⟨y, 0⟩ * u, ?_⟩
        change chowColoopLift M hc hE' (⟨y, 0⟩ * u) =
          chowDeletePullback M i y * chowColoopLift M hc hE' u
        rw [map_mul, chowColoopLift_apply, map_zero, zero_mul, add_zero]
      · obtain ⟨u, rfl⟩ := hv₁
        exact ⟨y * u, map_mul (chowDeletePullback M i) y u⟩
    · refine Submodule.iSup_induction (fun F : SplittingFlat M i ↦ LinearMap.range (splitGysin F))
        (motive := fun w ↦
          chowDeletePullback M i y * w ∈ ⨆ F : SplittingFlat M i, LinearMap.range (splitGysin F))
        hv₂ (fun F _ ⟨z, hz⟩ ↦ ?_) (by simp)
        (fun _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      rw [← hz, mul_splitGysin]
      exact Submodule.mem_iSup_of_mem F ⟨chowSplitDivisor F y * z, rfl⟩
  have hV_H : ∀ (hc : M.IsColoop i) (v : ChowRing ℝ M),
      v ∈ V → chowFlatClass ℝ M (coloopHyperplane hc hE') * v ∈ V := by
    intro hc v hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mul_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) ?_
    · dsimp only [Vbase] at hv₁ ⊢
      rw [dite_eq_left hc] at hv₁ ⊢
      obtain ⟨u, rfl⟩ := hv₁
      refine ⟨⟨0, 1⟩ * u, ?_⟩
      change chowColoopLift M hc hE' (⟨0, 1⟩ * u) =
        chowFlatClass ℝ M (coloopHyperplane hc hE') * chowColoopLift M hc hE' u
      rw [map_mul, chowColoopLift_apply, map_zero, map_one, zero_add, one_mul]
    · have h0 : chowFlatClass ℝ M (coloopHyperplane hc hE') * v₂ = 0 := by
        refine Submodule.iSup_induction
          (fun F : SplittingFlat M i ↦ LinearMap.range (splitGysin F))
          (motive := fun w ↦ chowFlatClass ℝ M (coloopHyperplane hc hE') * w = 0)
          hv₂ (fun F _ ⟨z, hz⟩ ↦ by rw [← hz, coloopHyperplane_mul_splitGysin])
          (mul_zero _) (fun _ _ ha hb ↦ by rw [mul_add, ha, hb, add_zero])
      rw [h0]; exact V.zero_mem
  have hV_beta : ∀ v ∈ V, bergmanBetaClass ℝ M * v ∈ V := fun v hv ↦ by
    by_cases hc : M.IsColoop i
    · have hEq : bergmanBetaClass ℝ M =
          chowDeletePullback M i (bergmanBetaClass ℝ (M ＼ ({i} : Set α))) +
            chowFlatClass ℝ M (coloopHyperplane hc hE') := by
        rw [chowDeletePullback_bergmanBeta_of_isColoop M hc hE']; ring
      rw [hEq, add_mul]
      exact Submodule.add_mem _ (hV_pull _ v hv) (hV_H hc v hv)
    · rw [← chowDeletePullback_bergmanBeta_of_not_isColoop M hc hE']
      exact hV_pull _ v hv
  -- Strong descending induction on `M.rk K` (via `m := M.rank - M.rk K`)
  have hmul_all : ∀ (m : ℕ) (K : M.ProperFlat), M.rank - M.rk (K : Set α) ≤ m →
      ∀ v ∈ V, chowFlatClass ℝ M K * v ∈ V := by
    intro m
    induction m with
    | zero =>
      intro K hle
      have := K.rk_lt_rank
      omega
    | succ m ih =>
      -- Step A: `i ∉ K` with `M.rank - M.rk K ≤ m + 1`
      have hStepA : ∀ (K : M.ProperFlat), M.rank - M.rk (K : Set α) ≤ m + 1 →
          i ∉ (K : Set α) → ∀ v ∈ V, chowFlatClass ℝ M K * v ∈ V := by
        intro K hle hiK v hv
        by_cases hH : (K : Set α) = M.E \ {i}
        · have hc : M.IsColoop i := by
            rw [isColoop_iff_sdiff_closure, ← hH]
            have hclK : M.closure (K : Set α) = (K : Set α) := K.carrier.isFlat.closure
            rw [hclK]
            intro h
            exact K.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using h))
          have hKH : K = coloopHyperplane hc hE' := SetLike.coe_injective hH
          rw [hKH]; exact hV_H hc v hv
        · let G : (M ＼ ({i} : Set α)).ProperFlat :=
            { carrier := ⟨(K : Set α), by
                have h : (M ＼ ({i} : Set α)).IsFlat ((K : Set α) \ {i}) :=
                  deleteSingle_isFlat_sdiff M i K.carrier.isFlat
                have hs : (K : Set α) \ {i} = (K : Set α) :=
                  Set.sdiff_singleton_eq_self hiK
                rwa [hs] at h⟩
              bot_lt := by
                obtain ⟨a, ha, _⟩ := K.exists_mem_sdiff_loops
                refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                have h0 : (K : Set α) = ∅ := by
                  have := congrArg (fun X : (M ＼ ({i} : Set α)).Flat ↦ (X : Set α)) hEq.symm
                  simpa [Flat.coe_bot, loops_eq_empty] using this
                exact (h0 ▸ ha : a ∈ (∅ : Set α))
              lt_top := lt_of_le_of_ne le_top fun hEq ↦ hH (by
                have := congrArg (fun X : (M ＼ ({i} : Set α)).Flat ↦ (X : Set α)) hEq
                simpa [Flat.coe_top, delete_ground] using this) }
          have hK_ne : insert i (K : Set α) ≠ M.E := fun hEq ↦ hH (by
            ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨fun hx ↦ ⟨K.subset_ground hx, fun h ↦ hiK (h ▸ hx)⟩, fun ⟨hxE, hxi⟩ ↦ ?_⟩
            exact (hEq.symm ▸ hxE : x ∈ insert i (K : Set α)).elim (fun h ↦ absurd h hxi) id)
          by_cases hfl : M.IsFlat (insert i (K : Set α))
          · let F : SplittingFlat M i := ⟨K, hi, hiK, hfl, hK_ne⟩
            have hpull : chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
                chowFlatClass ℝ M K + chowFlatClass ℝ M F.lift := by
              rw [chowDeletePullback_chowFlatClass]
              have hpair : (Finset.univ.filter fun L : M.ProperFlat ↦
                  (L : Set α) \ {i} = (G : Set α)) = {K, F.lift} := by
                ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                rw [properFlat_sdiff_eq_iff]
                change (L : Set α) = M.closure (K : Set α) ∨ (L : Set α) = insert i (K : Set α) ↔ _
                have hclK : M.closure (K : Set α) = (K : Set α) := K.carrier.isFlat.closure
                rw [hclK]
                exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (SetLike.coe_injective h1))
                    (fun h1 ↦ Or.inr (SetLike.coe_injective h1)),
                  fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1])) (fun h1 ↦ Or.inr (by rw [h1]; rfl))⟩
              rw [hpair, Finset.sum_pair F.carrier_lt_lift.ne]
            have hEq : chowFlatClass ℝ M K * v =
                chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) * v -
                  chowFlatClass ℝ M F.lift * v := by rw [hpull]; ring
            rw [hEq]
            refine Submodule.sub_mem _ (hV_pull _ v hv) (ih F.lift ?_ v hv)
            have hrk : M.rk (F.lift : Set α) = M.rk (K : Set α) + 1 := F.rk_lift
            have hlt := F.lift.rk_lt_rank
            omega
          · have hpull : chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
                chowFlatClass ℝ M K := by
              rw [chowDeletePullback_chowFlatClass]
              have hsing : (Finset.univ.filter fun L : M.ProperFlat ↦
                  (L : Set α) \ {i} = (G : Set α)) = {K} := by
                ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                rw [properFlat_sdiff_eq_iff]
                change (L : Set α) = M.closure (K : Set α) ∨ (L : Set α) = insert i (K : Set α) ↔ _
                have hclK : M.closure (K : Set α) = (K : Set α) := K.carrier.isFlat.closure
                rw [hclK]
                exact ⟨fun h ↦ h.elim (fun h1 ↦ SetLike.coe_injective h1)
                    (fun h1 ↦ absurd (h1 ▸ L.carrier.isFlat) hfl),
                  fun h ↦ Or.inl (by rw [h])⟩
              rw [hsing, Finset.sum_singleton]
            rw [← hpull]; exact hV_pull _ v hv
      -- Step B: general `K` with `M.rank - M.rk K ≤ m + 1`
      intro K hle v hv
      by_cases hiK : i ∈ (K : Set α)
      · by_cases hsing : (K : Set α) = {i}
        · have hiM : i ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless hi
          have hβ : chowFlatClass ℝ M K =
              bergmanBetaClass ℝ M -
                ∑ L ∈ Finset.univ.filter (fun L : M.ProperFlat ↦ i ∈ (L : Set α) ∧ L ≠ K),
                  chowFlatClass ℝ M L := by
            rw [← chowBetaClass_eq_bergmanBetaClass ℝ hiM, chowBetaClass_def,
              chowIncidenceForm_eq_sum, map_sum]
            simp_rw [← chowFlatClass_def]
            have hKmem : K ∈ Finset.univ.filter (fun L : M.ProperFlat ↦ i ∈ (L.carrier : Set α)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiK⟩
            rw [← Finset.add_sum_erase _ _ hKmem]
            have her : (Finset.univ.filter fun L : M.ProperFlat ↦ i ∈ (L.carrier : Set α)).erase K =
                Finset.univ.filter fun L : M.ProperFlat ↦ i ∈ (L : Set α) ∧ L ≠ K := by
              ext L; simp [and_comm]
            rw [her]; ring
          rw [hβ, sub_mul, Finset.sum_mul]
          refine Submodule.sub_mem _ (hV_beta v hv) (Submodule.sum_mem _ fun L hL ↦ ?_)
          obtain ⟨_, hiL, hLK⟩ := Finset.mem_filter.mp hL
          have hKltL : K < L := lt_of_le_of_ne (by
            change (K : Set α) ⊆ (L : Set α); rw [hsing]; exact Set.singleton_subset_iff.mpr hiL)
            hLK.symm
          have hrklt := ProperFlat.rk_lt_rk_of_lt hKltL
          exact ih L (by omega) v hv
        · have hKne : ((K : Set α) \ {i}).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            apply hsing; ext x; simp only [Set.mem_singleton_iff]
            refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hiK⟩
            by_contra hxi
            exact (hempty ▸ (show x ∈ (K : Set α) \ {i} from ⟨hx, hxi⟩) : x ∈ (∅ : Set α))
          have hKtop : (K : Set α) \ {i} ≠ M.E \ {i} := fun hEq ↦
            K.lt_top.ne (SetLike.coe_injective (by
              change (K : Set α) = M.E
              ext x; refine ⟨fun hx ↦ K.subset_ground hx, fun hx ↦ ?_⟩
              by_cases hxi : x = i
              · exact hxi ▸ hiK
              · exact (hEq.symm ▸ (show x ∈ M.E \ {i} from ⟨hx, hxi⟩)).1))
          let G : (M ＼ ({i} : Set α)).ProperFlat :=
            { carrier := ⟨(K : Set α) \ {i}, deleteSingle_isFlat_sdiff M i K.carrier.isFlat⟩
              bot_lt := by
                obtain ⟨a, ha⟩ := hKne
                refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                have h0 : (K : Set α) \ {i} = ∅ := by
                  have := congrArg (fun X : (M ＼ ({i} : Set α)).Flat ↦ (X : Set α)) hEq.symm
                  simpa [Flat.coe_bot, loops_eq_empty] using this
                exact (h0 ▸ ha : a ∈ (∅ : Set α))
              lt_top := lt_of_le_of_ne le_top fun hEq ↦ hKtop (by
                have := congrArg (fun X : (M ＼ ({i} : Set α)).Flat ↦ (X : Set α)) hEq
                simpa [Flat.coe_top, delete_ground] using this) }
          have hKins : insert i ((K : Set α) \ {i}) = (K : Set α) := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun h ↦ h.elim (· ▸ hiK) And.left, fun hx ↦ by
              by_cases hxi : x = i
              · exact Or.inl hxi
              · exact Or.inr ⟨hx, hxi⟩⟩
          by_cases hfl : M.IsFlat ((K : Set α) \ {i})
          · -- `K = F.lift` for a splitting flat `F`!
            let Fbase : M.ProperFlat :=
              { carrier := ⟨(K : Set α) \ {i}, hfl⟩
                bot_lt := by
                  obtain ⟨a, ha⟩ := hKne
                  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                  have h0 : (K : Set α) \ {i} = ∅ := by
                    have := congrArg (fun X : M.Flat ↦ (X : Set α)) hEq.symm
                    simpa [Flat.coe_bot, loops_eq_empty] using this
                  exact (h0 ▸ ha : a ∈ (∅ : Set α))
                lt_top := lt_of_le_of_ne le_top fun hEq ↦ K.lt_top.ne (SetLike.coe_injective (by
                  have h1 : (K : Set α) \ {i} = M.E := by
                    have := congrArg (fun X : M.Flat ↦ (X : Set α)) hEq
                    simpa [Flat.coe_top] using this
                  change (K : Set α) = M.E
                  exact Subset.antisymm K.subset_ground (by rw [← h1]; exact Set.sdiff_subset))) }
            let F : SplittingFlat M i :=
              { carrier := Fbase
                mem_ground := hi
                notMem := fun h ↦ h.2 rfl
                isFlat_insert := hKins.symm ▸ K.carrier.isFlat
                insert_ne_ground := fun hEq ↦ K.lt_top.ne (SetLike.coe_injective (by
                  change (K : Set α) = M.E; rw [← hKins]; exact hEq)) }
            have hKeq : K = F.lift := SetLike.coe_injective hKins.symm
            rw [hKeq]
            -- Prove `x_{F.lift} * v ∈ V` by splitting `v` into `Vbase` and `Im(splitGysin H)`
            obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
            rw [mul_add]
            refine Submodule.add_mem _ ?_ ?_
            · -- `v₁ ∈ Vbase`
              dsimp only [Vbase] at hv₁
              split_ifs at hv₁ with hc
              · obtain ⟨u, rfl⟩ := hv₁
                change chowFlatClass ℝ M F.lift * chowColoopLift M hc hE' u ∈ V
                rw [chowColoopLift_apply, mul_add]
                have hsg1 : chowFlatClass ℝ M F.lift = splitGysin F (1 ⊗ₜ[ℝ] 1) := by
                  rw [splitGysin_tmul, map_one,
                    show (1 : ChowRing ℝ (M ↾ (F.lift : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
                    show (1 : ChowRing ℝ (M ／ (F.lift : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
                    chowGysinMap_mk_tmul_mk, map_one, map_one, one_mul, one_mul]
                have h1 : chowFlatClass ℝ M F.lift * chowDeletePullback M i u.fst ∈ V := by
                  rw [mul_comm, hsg1, mul_splitGysin]
                  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem F ⟨_, rfl⟩)
                have h2 : chowFlatClass ℝ M F.lift *
                    (chowDeletePullback M i u.snd *
                      chowFlatClass ℝ M (coloopHyperplane hc hE')) = 0 := by
                  rw [show chowFlatClass ℝ M F.lift *
                      (chowDeletePullback M i u.snd * chowFlatClass ℝ M (coloopHyperplane hc hE')) =
                    chowDeletePullback M i u.snd *
                      (chowFlatClass ℝ M (coloopHyperplane hc hE') * splitGysin F (1 ⊗ₜ[ℝ] 1)) by
                    rw [hsg1]; ring, coloopHyperplane_mul_splitGysin, mul_zero]
                rw [h2, add_zero]; exact h1
              · obtain ⟨u, rfl⟩ := hv₁
                change chowFlatClass ℝ M F.lift * chowDeletePullback M i u ∈ V
                have hsg1 : chowFlatClass ℝ M F.lift = splitGysin F (1 ⊗ₜ[ℝ] 1) := by
                  rw [splitGysin_tmul, map_one,
                    show (1 : ChowRing ℝ (M ↾ (F.lift : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
                    show (1 : ChowRing ℝ (M ／ (F.lift : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
                    chowGysinMap_mk_tmul_mk, map_one, map_one, one_mul, one_mul]
                rw [mul_comm, hsg1, mul_splitGysin]
                exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem F ⟨_, rfl⟩)
            · -- `v₂ ∈ ⨆ H, Im(splitGysin H)`
              refine Submodule.iSup_induction
                (fun H : SplittingFlat M i ↦ LinearMap.range (splitGysin H))
                (motive := fun w ↦ chowFlatClass ℝ M F.lift * w ∈ V)
                hv₂ (fun H w hw ↦ ?_) (by simp)
                (fun _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              rcases hw with ⟨z, rfl⟩
              by_cases hHlt : H < F
              · have hlift : H.lift < F.lift :=
                  lt_of_le_of_ne (Set.insert_subset_insert hHlt.le) fun h1 ↦
                  hHlt.ne (SplittingFlat.ext (SetLike.coe_injective (by
                    have h2 : insert i (H.carrier : Set α) = insert i (F.carrier : Set α) :=
                      congrArg (fun X : M.ProperFlat ↦ (X : Set α)) h1
                    ext x; have hx := congrArg (x ∈ ·) h2
                    by_cases hxi : x = i
                    · subst hxi; simp [H.notMem, F.notMem]
                    · simpa [Set.mem_insert_iff, hxi] using hx)))
                have hmul : chowFlatClass ℝ M F.lift * splitGysin H z =
                    splitGysin H ((1 ⊗ₜ[ℝ] chowFlatClass ℝ (M ／ (H.lift : Set α))
                      (ProperFlat.contractOfGt hlift)) * z) := by
                  induction z using TensorProduct.inductionOn with
                  | add u₁ u₂ h₁ h₂ => rw [map_add, mul_add, mul_add, map_add, h₁, h₂]
                  | tmul a b =>
                    rw [splitGysin_tmul, mul_chowGysinMap, chowDivisorMap_chowFlatClass_of_gt hlift,
                      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                      one_mul, one_mul, splitGysin_tmul]
                rw [hmul]
                exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem H ⟨_, rfl⟩)
              · by_cases hFlt : F < H
                · have hlift : F.lift < H.lift :=
                    lt_of_le_of_ne (Set.insert_subset_insert hFlt.le) fun h1 ↦
                    hFlt.ne (SplittingFlat.ext (SetLike.coe_injective (by
                      have h2 : insert i (F.carrier : Set α) = insert i (H.carrier : Set α) :=
                        congrArg (fun X : M.ProperFlat ↦ (X : Set α)) h1
                      ext x; have hx := congrArg (x ∈ ·) h2
                      by_cases hxi : x = i
                      · subst hxi; simp [F.notMem, H.notMem]
                      · simpa [Set.mem_insert_iff, hxi] using hx)))
                  induction z using TensorProduct.inductionOn with
                  | add u₁ u₂ h₁ h₂ => rw [map_add, mul_add]; exact Submodule.add_mem _ h₁ h₂
                  | tmul a b =>
                    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
                    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
                    rw [splitGysin_mk_tmul_mk, show chowFlatClass ℝ M F.lift *
                        (chowDeletePullback M i _ * gysinRightPoly H.lift q *
                          chowFlatClass ℝ M H.lift) =
                        chowDeletePullback M i _ * ((gysinRightPoly H.lift q *
                          chowFlatClass ℝ M H.lift) * chowFlatClass ℝ M F.lift) by ring]
                    refine hV_pull _ _ ?_
                    have himg : ∃ wR : ChowRing ℝ (M ／ (F.lift : Set α)),
                        chowDivisorMap F.lift (gysinRightPoly H.lift q * chowFlatClass ℝ M H.lift) =
                          1 ⊗ₜ[ℝ] wR := by
                      rw [map_mul, chowDivisorMap_chowFlatClass_of_gt hlift]
                      induction q using MvPolynomial.induction_on with
                      | C r =>
                        refine ⟨algebraMap ℝ _ r *
                          chowFlatClass ℝ _ (ProperFlat.contractOfGt hlift), ?_⟩
                        rw [gysinRightPoly_C, AlgHom.commutes,
                          Algebra.TensorProduct.algebraMap_apply,
                          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                          TensorProduct.smul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
                      | add q₁ q₂ h₁ h₂ =>
                        obtain ⟨b₁, hb₁⟩ := h₁; obtain ⟨b₂, hb₂⟩ := h₂
                        refine ⟨b₁ + b₂, ?_⟩
                        rw [map_add, map_add, add_mul, hb₁, hb₂, TensorProduct.tmul_add]
                      | mul_X q L hq =>
                        obtain ⟨b, hb⟩ := hq
                        have hLgt := lt_trans hlift (H.lift.lt_contractEmb L)
                        refine ⟨chowFlatClass ℝ _ (ProperFlat.contractOfGt hLgt) * b, ?_⟩
                        rw [map_mul, map_mul, mul_assoc,
                          mul_left_comm (chowDivisorMap F.lift _), hb]
                        simp only [gysinRightPoly_X,
                          chowDivisorMap_chowFlatClass_of_gt hLgt,
                          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
                    obtain ⟨wR, hwR⟩ := himg
                    have hsg1 : chowFlatClass ℝ M F.lift = chowGysinMap F.lift (1 ⊗ₜ[ℝ] 1) := by
                      rw [show (1 : ChowRing ℝ (M ↾ (F.lift : Set α))) =
                            Ideal.Quotient.mk _ 1 from rfl,
                        show (1 : ChowRing ℝ (M ／ (F.lift : Set α))) =
                            Ideal.Quotient.mk _ 1 from rfl,
                        chowGysinMap_mk_tmul_mk, map_one, map_one, one_mul, one_mul]
                    rw [hsg1, mul_chowGysinMap, hwR, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
                      mul_one]
                    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem F
                      ⟨1 ⊗ₜ[ℝ] wR, by simp [splitGysin_tmul]⟩)
                · by_cases hHF : H = F
                  · subst hHF
                    -- `H = F`: use `splitGysin_mk_tmul_mk` + `β_M(i) - β_M(b₀) = 0`!
                    have hpullF : chowDeletePullback M i
                          (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) =
                        chowFlatClass ℝ M F.carrier + chowFlatClass ℝ M F.lift := by
                      rw [chowDeletePullback_chowFlatClass]
                      have hpair : (Finset.univ.filter fun L : M.ProperFlat ↦
                          (L : Set α) \ {i} = (F.toDelete : Set α)) = {F.carrier, F.lift} := by
                        ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_insert, Finset.mem_singleton]
                        have hclF : M.closure (F.carrier : Set α) = (F.carrier : Set α) :=
                          F.carrier.carrier.isFlat.closure
                        rw [properFlat_sdiff_eq_iff, SplittingFlat.coe_toDelete, hclF]
                        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (SetLike.coe_injective h1))
                            (fun h1 ↦ Or.inr (SetLike.coe_injective h1)),
                          fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1]))
                            (fun h1 ↦ Or.inr (by rw [h1]; rfl))⟩
                      rw [hpair, Finset.sum_pair F.carrier_lt_lift.ne]
                    induction z using TensorProduct.inductionOn with
                    | add u₁ u₂ h₁ h₂ => rw [map_add, mul_add]; exact Submodule.add_mem _ h₁ h₂
                    | tmul a b =>
                      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
                      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
                      rw [splitGysin_mk_tmul_mk, show chowFlatClass ℝ M F.lift *
                          (chowDeletePullback M i _ * gysinRightPoly F.lift q *
                            chowFlatClass ℝ M F.lift) =
                          chowDeletePullback M i _ * (chowFlatClass ℝ M F.lift *
                            (gysinRightPoly F.lift q * chowFlatClass ℝ M F.lift)) by ring]
                      refine hV_pull _ _ ?_
                      let w : ChowRing ℝ M := gysinRightPoly F.lift q
                      have hwV : w ∈ V := by
                        dsimp only [w]
                        induction q using MvPolynomial.induction_on with
                        | C r =>
                          rw [gysinRightPoly_C, Algebra.algebraMap_eq_smul_one]
                          exact Submodule.smul_mem _ r h1V
                        | add q₁ q₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
                        | mul_X q L hq =>
                          rw [map_mul, mul_comm, gysinRightPoly_X]
                          have hLrk : M.rk (K : Set α) < M.rk (F.lift.contractEmb L : Set α) := by
                            rw [hKeq]; exact ProperFlat.rk_lt_rk_of_lt (F.lift.lt_contractEmb L)
                          exact ih (F.lift.contractEmb L) (by omega) _ hq
                      have hwF'V : w * chowFlatClass ℝ M F.lift ∈ V := by
                        have hsg : w * chowFlatClass ℝ M F.lift =
                            splitGysin F (1 ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) := by
                          rw [splitGysin_tmul, map_one,
                            show (1 : ChowRing ℝ (M ↾ (F.lift : Set α))) =
                              Ideal.Quotient.mk _ 1 from rfl,
                            chowGysinMap_mk_tmul_mk, map_one, one_mul]
                        rw [hsg]
                        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem F ⟨_, rfl⟩)
                      -- Since `x_{F'} = π_i^*(x_F) - x_F`, reduce to `x_F * x_{F'} * w ∈ V`
                      have hred : chowFlatClass ℝ M F.lift * (w * chowFlatClass ℝ M F.lift) =
                          chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) *
                            (w * chowFlatClass ℝ M F.lift) -
                          chowFlatClass ℝ M F.lift * chowFlatClass ℝ M F.carrier * w := by
                        have hxF' : chowFlatClass ℝ M F.lift =
                            chowDeletePullback M i
                                (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) -
                              chowFlatClass ℝ M F.carrier := by rw [hpullF]; ring
                        rw [show chowFlatClass ℝ M F.lift * (w * chowFlatClass ℝ M F.lift) =
                            (chowDeletePullback M i
                                (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) -
                              chowFlatClass ℝ M F.carrier) * (w * chowFlatClass ℝ M F.lift) by
                            rw [← hxF']]
                        ring
                      rw [hred]
                      refine Submodule.sub_mem _ (hV_pull _ _ hwF'V) ?_
                      -- Multiply `β_M(i) - β_M(b₀) = 0` (`b₀ ∈ M.E \ F'`) by `x_F * w`
                      obtain ⟨b₀, hb₀E, hb₀F'⟩ := exists_of_ssubset F.lift.lt_top
                      rw [Flat.coe_top] at hb₀E
                      change b₀ ∉ (F.lift : Set α) at hb₀F'
                      have hiM : i ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless hi
                      have hb₀M : b₀ ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless hb₀E
                      have hrel0 : (chowBetaClass ℝ M i - chowBetaClass ℝ M b₀) *
                          chowFlatClass ℝ M F.carrier * w = 0 := by
                        rw [chowBetaClass_eq_of_mem_sdiff_loops ℝ hiM hb₀M, sub_self, zero_mul,
                          zero_mul]
                      have hsum0 : ∑ L : M.ProperFlat,
                          ((if i ∈ (L : Set α) then chowFlatClass ℝ M L else 0) -
                            (if b₀ ∈ (L : Set α) then chowFlatClass ℝ M L else 0)) *
                            chowFlatClass ℝ M F.carrier * w = 0 := by
                        conv_rhs => rw [← hrel0]
                        symm
                        rw [chowBetaClass_def, chowBetaClass_def,
                          chowIncidenceForm_eq_sum, chowIncidenceForm_eq_sum, map_sum, map_sum,
                          Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
                          Finset.sum_mul, Finset.sum_mul]
                        refine Finset.sum_congr rfl fun L _ ↦ ?_
                        simp only [ProperFlat.coe_carrier, chowFlatClass_def]
                      have hterm_F' :
                          ((if i ∈ (F.lift : Set α) then chowFlatClass ℝ M F.lift else 0) -
                            (if b₀ ∈ (F.lift : Set α) then chowFlatClass ℝ M F.lift else 0)) *
                          chowFlatClass ℝ M F.carrier * w =
                          chowFlatClass ℝ M F.lift * chowFlatClass ℝ M F.carrier * w := by
                        have hiF' : i ∈ (F.lift : Set α) := mem_insert _ _
                        simp [hiF', hb₀F']
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.lift), hterm_F'] at hsum0
                      have htarget : chowFlatClass ℝ M F.lift * chowFlatClass ℝ M F.carrier * w =
                          -(∑ L ∈ Finset.univ.erase F.lift,
                            ((if i ∈ (L : Set α) then chowFlatClass ℝ M L else 0) -
                              (if b₀ ∈ (L : Set α) then chowFlatClass ℝ M L else 0)) *
                              chowFlatClass ℝ M F.carrier * w) := by
                        linear_combination hsum0
                      rw [htarget]
                      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun L hL ↦ ?_)
                      have hLF' : L ≠ F.lift := (Finset.mem_erase.mp hL).1
                      by_cases hFL : F.carrier < L
                      · by_cases hiL : i ∈ (L : Set α)
                        · by_cases hb₀L : b₀ ∈ (L : Set α)
                          · simp [hiL, hb₀L]
                          · simp only [hiL, hb₀L, ite_true, ite_false, sub_zero]
                            have hF'ltL : F.lift < L := lt_of_le_of_ne
                              (insert_subset hiL hFL.le) hLF'.symm
                            have hLrk : M.rk (K : Set α) < M.rk (L : Set α) := by
                              rw [hKeq]; exact ProperFlat.rk_lt_rk_of_lt hF'ltL
                            have hxF : chowFlatClass ℝ M F.carrier =
                                chowDeletePullback M i
                                    (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) -
                                  chowFlatClass ℝ M F.lift := by rw [hpullF]; ring
                            rw [show chowFlatClass ℝ M L * chowFlatClass ℝ M F.carrier * w =
                                chowDeletePullback M i
                                    (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) *
                                  (chowFlatClass ℝ M L * w) -
                                (chowFlatClass ℝ M L * w * chowFlatClass ℝ M F.lift) by
                              rw [hxF]; ring]
                            refine Submodule.sub_mem _ (hV_pull _ _ (ih L (by omega) w hwV)) ?_
                            have hsgL : chowFlatClass ℝ M L * w * chowFlatClass ℝ M F.lift =
                                splitGysin F (1 ⊗ₜ[ℝ] Ideal.Quotient.mk _
                                  (MvPolynomial.X (ProperFlat.contractOfGt hF'ltL) * q)) := by
                              rw [splitGysin_tmul, map_one,
                                show (1 : ChowRing ℝ (M ↾ (F.lift : Set α))) =
                                  Ideal.Quotient.mk _ 1 from rfl,
                                chowGysinMap_mk_tmul_mk, map_one, one_mul, map_mul]
                              simp only [gysinRightPoly_X, ProperFlat.contractEmb_contractOfGt, w]
                            rw [hsgL]
                            exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem F ⟨_, rfl⟩)
                        · by_cases hb₀L : b₀ ∈ (L : Set α)
                          · simp only [hiL, hb₀L, ite_false, ite_true, zero_sub, neg_mul]
                            refine Submodule.neg_mem _ ?_
                            have hLrk : M.rk (K : Set α) ≤ M.rk (L : Set α) := by
                              have hlt := ProperFlat.rk_lt_rk_of_lt hFL
                              have hrk := F.rk_lift
                              rw [hKeq]; omega
                            have hLwV : chowFlatClass ℝ M L * w ∈ V :=
                              hStepA L (by omega) hiL w hwV
                            have hincLF' : AreIncomparableFlats L F.lift :=
                              ⟨fun hle' ↦ hb₀F' (hle' hb₀L),
                               fun hle' ↦ hiL (hle' (mem_insert _ _))⟩
                            have hEq : chowFlatClass ℝ M L * chowFlatClass ℝ M F.carrier * w =
                                chowDeletePullback M i
                                    (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) *
                                  (chowFlatClass ℝ M L * w) := by
                              have hxF : chowFlatClass ℝ M F.carrier =
                                  chowDeletePullback M i
                                      (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) -
                                    chowFlatClass ℝ M F.lift := by rw [hpullF]; ring
                              rw [hxF]
                              calc chowFlatClass ℝ M L *
                                    (chowDeletePullback M i _ - chowFlatClass ℝ M F.lift) * w
                                  = chowDeletePullback M i _ * (chowFlatClass ℝ M L * w) -
                                    (chowFlatClass ℝ M L * chowFlatClass ℝ M F.lift) * w := by ring
                                _ = chowDeletePullback M i _ * (chowFlatClass ℝ M L * w) := by
                                  rw [chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ hincLF',
                                    zero_mul, sub_zero]
                            rw [hEq]; exact hV_pull _ _ hLwV
                          · simp [hiL, hb₀L]
                      · by_cases hLle : L ≤ F.carrier
                        · have hiL : i ∉ (L : Set α) := fun h ↦ F.notMem (hLle h)
                          have hb₀L : b₀ ∉ (L : Set α) := fun h ↦
                            hb₀F' (mem_insert_of_mem i (hLle h))
                          simp [hiL, hb₀L]
                        · have hinc : AreIncomparableFlats L F.carrier :=
                            ⟨hLle, fun hle' ↦ (eq_or_lt_of_le hle').elim
                              (fun hEq ↦ hLle (hEq ▸ le_rfl)) hFL⟩
                          have h0 : chowFlatClass ℝ M L * chowFlatClass ℝ M F.carrier = 0 :=
                            chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ hinc
                          by_cases hiL : i ∈ (L : Set α) <;> by_cases hb₀L : b₀ ∈ (L : Set α) <;>
                            simp [hiL, hb₀L, h0]
                  · -- `H` and `F` incomparable
                    have hinc : AreIncomparableFlats F.lift H.lift :=
                      ⟨fun hle' ↦ (eq_or_lt_of_le (show F ≤ H from fun x hx ↦
                          (hle' (mem_insert_of_mem i hx)).elim
                            (fun h ↦ absurd (h ▸ hx) F.notMem) id)).elim
                        (Ne.symm hHF) hFlt,
                       fun hle' ↦ (eq_or_lt_of_le (show H ≤ F from fun x hx ↦
                          (hle' (mem_insert_of_mem i hx)).elim
                            (fun h ↦ absurd (h ▸ hx) H.notMem) id)).elim
                        hHF hHlt⟩
                    induction z using TensorProduct.inductionOn with
                    | add u₁ u₂ h₁ h₂ => rw [map_add, mul_add]; exact Submodule.add_mem _ h₁ h₂
                    | tmul a b =>
                      rw [splitGysin_tmul, mul_chowGysinMap,
                        chowDivisorMap_chowFlatClass_of_incomp hinc, zero_mul, map_zero]
                      exact V.zero_mem
          · -- `i ∈ K`, `K ≠ {i}`, `¬ M.IsFlat (K \ {i})`: `x_K = π_i^*(x_G)`!
            have hpull : chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
                chowFlatClass ℝ M K := by
              rw [chowDeletePullback_chowFlatClass]
              have hsing : (Finset.univ.filter fun L : M.ProperFlat ↦
                  (L : Set α) \ {i} = (G : Set α)) = {K} := by
                ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                rw [properFlat_sdiff_eq_iff]
                change (L : Set α) = M.closure ((K : Set α) \ {i}) ∨
                    (L : Set α) = insert i ((K : Set α) \ {i}) ↔ L = K
                have hcl : M.closure ((K : Set α) \ {i}) = (K : Set α) := by
                  have hclK : M.closure (K : Set α) = (K : Set α) := K.carrier.isFlat.closure
                  have hsub : M.closure ((K : Set α) \ {i}) ⊆ (K : Set α) :=
                    (M.closure_subset_closure Set.sdiff_subset).trans hclK.le
                  have hsdiff : M.closure ((K : Set α) \ {i}) \ {i} = (K : Set α) \ {i} :=
                    ((deleteSingle_isFlat_iff M i).mp G.carrier.isFlat).2
                  have hiCl : i ∈ M.closure ((K : Set α) \ {i}) := by
                    by_contra hiCl
                    have hEq : M.closure ((K : Set α) \ {i}) = (K : Set α) \ {i} := by
                      conv_rhs => rw [← hsdiff]
                      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
                      exact ⟨fun hx ↦ ⟨hx, fun h ↦ hiCl (h ▸ hx)⟩, And.left⟩
                    exact hfl (isFlat_iff_closure_eq.mpr hEq)
                  refine Subset.antisymm hsub fun x hx ↦ ?_
                  by_cases hxi : x = i
                  · exact hxi ▸ hiCl
                  · exact (hsdiff.symm ▸ (show x ∈ (K : Set α) \ {i} from ⟨hx, hxi⟩)).1
                rw [hcl, hKins, or_self]
                exact ⟨fun h ↦ SetLike.coe_injective h, fun h ↦ by rw [h]⟩
              rw [hsing, Finset.sum_singleton]
            rw [← hpull]; exact hV_pull _ v hv
      · exact hStepA K hle hiK v hv
  -- Conclude `V = ⊤` by polynomial induction on `ChowRing ℝ M`
  suffices ∀ x : ChowRing ℝ M, x ∈ V from eq_top_iff.mpr fun x _ ↦ this x
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r =>
    change algebraMap ℝ _ r ∈ V
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r h1V
  | add p₁ p₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | mul_X p K hp =>
    change Ideal.Quotient.mk _ p * chowFlatClass ℝ M K ∈ V
    rw [mul_comm]
    exact hmul_all M.rank K (Nat.sub_le _ _) _ hp

private lemma directSum_sum_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) {ι : Type*} (s : Finset ι)
    (f : ι → DirectSum ℕ (fun n ↦ 𝒜 n)) (k : ℕ) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, DirectSum.add_apply, ih]

/-- **Homogeneous Surjectivity (Non-Coloop Case)**: every `z ∈ chowPiece ℝ M k` is a sum of a
degree-`k` pullback from `M ＼ {i}` and degree-`(k - 1)` splitting Gysin classes. -/
theorem semiSmall_surj_of_not_isColoop {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} (hi : i ∈ M.E) (hnc : ¬ M.IsColoop i) (hE' : (M.E \ {i}).Nonempty)
    (k : ℕ) (z : chowPiece ℝ M k) :
    let _ := Fintype.ofFinite (SplittingFlat M i)
    ∃ (x₀ : ChowRing ℝ (M ＼ ({i} : Set α)))
      (xS : ∀ F : SplittingFlat M i,
        ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))),
      x₀ ∈ chowPiece ℝ (M ＼ ({i} : Set α)) k ∧
      (∀ F, (1 ≤ k → xS F ∈ tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α))) (k - 1)) ∧ (k < 1 → xS F = 0)) ∧
      z.1 = chowDeletePullback M i x₀ + ∑ F : SplittingFlat M i, splitGysin F (xS F) := by
  classical
  let _ := Fintype.ofFinite (SplittingFlat M i)
  have htop := semiSmall_span_eq_top hi hE'
  dsimp only at htop
  rw [dite_eq_right hnc] at htop
  have hmem : z.1 ∈ LinearMap.range (chowDeletePullback M i).toLinearMap ⊔
      ⨆ F : SplittingFlat M i, LinearMap.range (splitGysin F) := by
    rw [htop]; trivial
  obtain ⟨v₁, hv₁, v₂, hv₂, hvEq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨y₀, rfl⟩ := hv₁
  have hv₂_sum : ∃ w : ∀ F : SplittingFlat M i,
      ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)),
      v₂ = ∑ F : SplittingFlat M i, splitGysin F (w F) := by
    refine Submodule.iSup_induction (fun F : SplittingFlat M i ↦ LinearMap.range (splitGysin F))
      (motive := fun u ↦ ∃ w : ∀ F : SplittingFlat M i, _,
        u = ∑ F : SplittingFlat M i, splitGysin F (w F))
      hv₂ (fun F _ ⟨wF, hwF⟩ ↦ ?_) ⟨fun _ ↦ 0, by simp⟩
      (fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨fun F ↦ w₁ F + w₂ F, by
        simp_rw [map_add, Finset.sum_add_distrib, ← h₁, ← h₂]⟩)
    refine ⟨fun G ↦ if h : G = F then h ▸ wF else 0, ?_⟩
    rw [Finset.sum_eq_single F]
    · simp [hwF]
    · intro G _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ F) h
  obtain ⟨w, rfl⟩ := hv₂_sum
  change chowDeletePullback M i y₀ + ∑ F : SplittingFlat M i, splitGysin F (w F) = z.1 at hvEq
  let x₀ : ChowRing ℝ (M ＼ ({i} : Set α)) :=
    (DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y₀ k :
      chowPiece ℝ (M ＼ ({i} : Set α)) k)
  let xS : ∀ F : SplittingFlat M i,
      ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) := fun F ↦
    if k = 0 then 0
    else tensorPieceProj (chowPiece ℝ (M ↾ (F.carrier : Set α)))
      (chowPiece ℝ (M ／ (F.lift : Set α))) (k - 1) (w F)
  refine ⟨x₀, xS, SetLike.coe_mem _, fun F ↦ ⟨fun hk1 ↦ ?_, fun hk0 ↦ ?_⟩, ?_⟩
  · simp only [xS, show k ≠ 0 by omega, ite_false]; exact tensorPieceProj_mem _ _ _ _
  · simp only [xS, show k = 0 by omega, ite_true]
  · have hz_dec := congrArg (fun u : ChowRing ℝ M ↦
      ((DirectSum.decompose (chowPiece ℝ M) u k : chowPiece ℝ M k) : ChowRing ℝ M)) hvEq
    simp only [DirectSum.decompose_of_mem (chowPiece ℝ M) z.2, DirectSum.of_eq_same,
      DirectSum.decompose_add, DirectSum.decompose_sum, DirectSum.add_apply,
      directSum_sum_apply, Submodule.coe_add, Submodule.coe_sum] at hz_dec
    have hpull_dec : ((DirectSum.decompose (chowPiece ℝ M) (chowDeletePullback M i y₀) k :
        chowPiece ℝ M k) : ChowRing ℝ M) = chowDeletePullback M i x₀ := by
      have hd0 := DirectSum.sum_support_decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y₀
      conv_lhs => rw [← hd0]
      simp only [map_sum, DirectSum.decompose_sum, directSum_sum_apply, Submodule.coe_sum]
      rw [Finset.sum_congr rfl fun m _ ↦ decompose_eq_of_mem_piece
        (chowDeletePullback_mem_chowPiece M i (SetLike.coe_mem _))]
      by_cases hk_supp : k ∈ (DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y₀).support
      · rw [Finset.sum_eq_single k (fun m _ hne ↦ by simp [hne]) (fun h ↦ absurd hk_supp h)]
        simp [x₀]
      · have hx0 : x₀ = 0 := by
          dsimp only [x₀]
          have h0 := DFinsupp.notMem_support_iff.mp hk_supp
          simp [h0]
        rw [Finset.sum_eq_zero (fun m hm ↦ by
          have hne : m ≠ k := fun h ↦ hk_supp (h ▸ hm)
          simp [hne]), hx0, map_zero]
    have hsplit_dec : ∀ F : SplittingFlat M i,
        ((DirectSum.decompose (chowPiece ℝ M) (splitGysin F (w F)) k :
          chowPiece ℝ M k) : ChowRing ℝ M) = splitGysin F (xS F) := fun F ↦ by
      obtain ⟨N, hN⟩ := exists_sum_tensorPieceProj (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α))) (w F)
      have hw := hN (max N (k + 1)) (le_max_left _ _)
      conv_lhs => rw [hw]
      simp only [map_sum, DirectSum.decompose_sum, directSum_sum_apply, Submodule.coe_sum]
      rw [Finset.sum_congr rfl fun m _ ↦ decompose_eq_of_mem_piece
        (splitGysin_mem_chowPiece F (tensorPieceProj_mem _ _ m (w F)))]
      cases k with
      | zero =>
        simp only [xS, ite_true, map_zero]
        exact Finset.sum_eq_zero fun m _ ↦ by simp
      | succ k' =>
        simp only [xS, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have hk'_mem : k' ∈ Finset.range (max N (k' + 1 + 1)) :=
          Finset.mem_range.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
        rw [Finset.sum_eq_single k' (fun m _ hne ↦ by simp [hne])
          (fun h ↦ absurd hk'_mem h)]
        simp
    rw [hpull_dec] at hz_dec
    simp_rw [hsplit_dec] at hz_dec
    exact hz_dec.symm

/-- **Homogeneous Surjectivity (Coloop Case)**: every `z ∈ chowPiece ℝ M k` is a sum of a
degree-`k` projective bundle lift from `ProjBundle (-β_{M ＼ {i}})` and degree-`(k - 1)` splitting
Gysin classes. -/
theorem semiSmall_surj_of_isColoop {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hE' : (M.E \ {i}).Nonempty)
    (k : ℕ) (z : chowPiece ℝ M k) :
    let _ := Fintype.ofFinite (SplittingFlat M i)
    ∃ (x₀ : ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α))))
      (xS : ∀ F : SplittingFlat M i,
        ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))),
      x₀ ∈ projBundlePiece (chowPiece ℝ (M ＼ ({i} : Set α)))
        (Submodule.neg_mem _ (bergmanBetaClass_mem_chowPiece_one ℝ (M ＼ ({i} : Set α)))) k ∧
      (∀ F, (1 ≤ k → xS F ∈ tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α))) (k - 1)) ∧ (k < 1 → xS F = 0)) ∧
      z.1 = chowColoopLift M hc hE' x₀ + ∑ F : SplittingFlat M i, splitGysin F (xS F) := by
  classical
  let _ := Fintype.ofFinite (SplittingFlat M i)
  have htop := semiSmall_span_eq_top hc.mem_ground hE'
  dsimp only at htop
  rw [dite_eq_left hc] at htop
  have hmem : z.1 ∈ LinearMap.range (chowColoopLift M hc hE').toLinearMap ⊔
      ⨆ F : SplittingFlat M i, LinearMap.range (splitGysin F) := by
    rw [htop]; trivial
  obtain ⟨v₁, hv₁, v₂, hv₂, hvEq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u₀, rfl⟩ := hv₁
  have hv₂_sum : ∃ w : ∀ F : SplittingFlat M i,
      ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)),
      v₂ = ∑ F : SplittingFlat M i, splitGysin F (w F) := by
    refine Submodule.iSup_induction (fun F : SplittingFlat M i ↦ LinearMap.range (splitGysin F))
      (motive := fun u ↦ ∃ w : ∀ F : SplittingFlat M i, _,
        u = ∑ F : SplittingFlat M i, splitGysin F (w F))
      hv₂ (fun F _ ⟨wF, hwF⟩ ↦ ?_) ⟨fun _ ↦ 0, by simp⟩
      (fun _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨fun F ↦ w₁ F + w₂ F, by
        simp_rw [map_add, Finset.sum_add_distrib, ← h₁, ← h₂]⟩)
    refine ⟨fun G ↦ if h : G = F then h ▸ wF else 0, ?_⟩
    rw [Finset.sum_eq_single F]
    · simp [hwF]
    · intro G _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ F) h
  obtain ⟨w, rfl⟩ := hv₂_sum
  change chowColoopLift M hc hE' u₀ + ∑ F : SplittingFlat M i, splitGysin F (w F) = z.1 at hvEq
  let x₀ : ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α))) :=
    ⟨(DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) u₀.fst k : _),
     if k = 0 then 0
     else (DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) u₀.snd (k - 1) : _)⟩
  let xS : ∀ F : SplittingFlat M i,
      ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) := fun F ↦
    if k = 0 then 0
    else tensorPieceProj (chowPiece ℝ (M ↾ (F.carrier : Set α)))
      (chowPiece ℝ (M ／ (F.lift : Set α))) (k - 1) (w F)
  have hx₀_mem : x₀ ∈ projBundlePiece (chowPiece ℝ (M ＼ ({i} : Set α)))
      (Submodule.neg_mem _ (bergmanBetaClass_mem_chowPiece_one ℝ (M ＼ ({i} : Set α)))) k := by
    cases k with
    | zero => exact ⟨SetLike.coe_mem _, rfl⟩
    | succ k' => exact ⟨SetLike.coe_mem _, by simp [x₀]⟩
  refine ⟨x₀, xS, hx₀_mem, fun F ↦ ⟨fun hk1 ↦ ?_, fun hk0 ↦ ?_⟩, ?_⟩
  · simp only [xS, show k ≠ 0 by omega, ite_false]; exact tensorPieceProj_mem _ _ _ _
  · simp only [xS, show k = 0 by omega, ite_true]
  · have hz_dec := congrArg (fun u : ChowRing ℝ M ↦
      ((DirectSum.decompose (chowPiece ℝ M) u k : chowPiece ℝ M k) : ChowRing ℝ M)) hvEq
    simp only [DirectSum.decompose_of_mem (chowPiece ℝ M) z.2, DirectSum.of_eq_same,
      DirectSum.decompose_add, DirectSum.decompose_sum, DirectSum.add_apply,
      directSum_sum_apply, Submodule.coe_add, Submodule.coe_sum] at hz_dec
    have hpull_dec : ∀ (y : ChowRing ℝ (M ＼ ({i} : Set α))),
        ((DirectSum.decompose (chowPiece ℝ M) (chowDeletePullback M i y) k :
          chowPiece ℝ M k) : ChowRing ℝ M) =
        chowDeletePullback M i ((DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y k :
          chowPiece ℝ (M ＼ ({i} : Set α)) k) : ChowRing ℝ (M ＼ ({i} : Set α))) := fun y ↦ by
      have hd0 := DirectSum.sum_support_decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y
      conv_lhs => rw [← hd0]
      simp only [map_sum, DirectSum.decompose_sum, directSum_sum_apply, Submodule.coe_sum]
      rw [Finset.sum_congr rfl fun m _ ↦ decompose_eq_of_mem_piece
        (chowDeletePullback_mem_chowPiece M i (SetLike.coe_mem _))]
      by_cases hk_supp : k ∈ (DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y).support
      · rw [Finset.sum_eq_single k (fun m _ hne ↦ by simp [hne]) (fun h ↦ absurd hk_supp h)]
        simp
      · have h0 := DFinsupp.notMem_support_iff.mp hk_supp
        rw [Finset.sum_eq_zero (fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk_supp (h ▸ hm)]),
          h0, Submodule.coe_zero, map_zero]
    have hcol_dec : ((DirectSum.decompose (chowPiece ℝ M) (chowColoopLift M hc hE' u₀) k :
        chowPiece ℝ M k) : ChowRing ℝ M) = chowColoopLift M hc hE' x₀ := by
      rw [chowColoopLift_apply, chowColoopLift_apply, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, hpull_dec u₀.fst]
      congr 1
      have hd0 := DirectSum.sum_support_decompose (chowPiece ℝ (M ＼ ({i} : Set α))) u₀.snd
      conv_lhs => rw [← hd0]
      simp only [map_sum, Finset.sum_mul, DirectSum.decompose_sum, directSum_sum_apply,
        Submodule.coe_sum]
      rw [Finset.sum_congr rfl fun m _ ↦ decompose_eq_of_mem_piece
        (SetLike.GradedMul.mul_mem (chowDeletePullback_mem_chowPiece M i (SetLike.coe_mem _))
          (chowFlatClass_mem_chowPiece_one ℝ M _))]
      cases k with
      | zero =>
        simp only [x₀, ite_true, map_zero, zero_mul]
        exact Finset.sum_eq_zero fun m _ ↦ by simp
      | succ k' =>
        have hsub : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
        simp only [x₀, Nat.succ_ne_zero, ite_false]
        rw [hsub]
        by_cases hk'_supp :
            k' ∈ (DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) u₀.snd).support
        · rw [Finset.sum_eq_single k' (fun m _ hne ↦ by simp [hne])
            (fun h ↦ absurd hk'_supp h)]
          simp
        · have h0 := DFinsupp.notMem_support_iff.mp hk'_supp
          rw [Finset.sum_eq_zero (fun m hm ↦ by
            have hne : m ≠ k' := fun h ↦ hk'_supp (h ▸ hm)
            simp [hne]), h0, Submodule.coe_zero, map_zero, zero_mul]
    have hsplit_dec : ∀ F : SplittingFlat M i,
        ((DirectSum.decompose (chowPiece ℝ M) (splitGysin F (w F)) k :
          chowPiece ℝ M k) : ChowRing ℝ M) = splitGysin F (xS F) := fun F ↦ by
      obtain ⟨N, hN⟩ := exists_sum_tensorPieceProj (chowPiece ℝ (M ↾ (F.carrier : Set α)))
        (chowPiece ℝ (M ／ (F.lift : Set α))) (w F)
      have hw := hN (max N (k + 1)) (le_max_left _ _)
      conv_lhs => rw [hw]
      simp only [map_sum, DirectSum.decompose_sum, directSum_sum_apply, Submodule.coe_sum]
      rw [Finset.sum_congr rfl fun m _ ↦ decompose_eq_of_mem_piece
        (splitGysin_mem_chowPiece F (tensorPieceProj_mem _ _ m (w F)))]
      cases k with
      | zero =>
        simp only [xS, ite_true, map_zero]
        exact Finset.sum_eq_zero fun m _ ↦ by simp
      | succ k' =>
        simp only [xS, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have hk'_mem : k' ∈ Finset.range (max N (k' + 1 + 1)) :=
          Finset.mem_range.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
        rw [Finset.sum_eq_single k' (fun m _ hne ↦ by simp [hne])
          (fun h ↦ absurd hk'_mem h)]
        simp
    rw [hcol_dec] at hz_dec
    simp_rw [hsplit_dec] at hz_dec
    exact hz_dec.symm

end Surjectivity

end Matroid
