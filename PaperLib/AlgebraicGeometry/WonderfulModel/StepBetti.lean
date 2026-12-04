module

public import PaperLib.AlgebraicGeometry.WonderfulModel.CenterNeighborhood

import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-!
# Permutohedral Step Betti-Number Recurrence Across Disjoint Centers

This module combines the single-center neighborhood and blowup homotopy equivalences from
`CenterNeighborhood` with sequential blowups of pairwise disjoint centers (`blowupInfDisjointIso`)
and the division-ring Mayer--Vietoris single-center blowup theorem
(`blowupMayerVietoris_bettiNumber`) to prove the step Betti-number formula from stage `k` to stage
`k + 1` in the projective permutohedral tower.

## Main declarations

* `AlgebraicGeometry.permutohedralStage_step_bettiNumber`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite TopologicalSpace Topology

namespace AlgebraicGeometry

section StepBettiRecurrence

private noncomputable local instance blowupOverSpec {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (J : X.IdealSheafData) : J.blowup.Over (Spec (.of ℂ)) where
  hom := J.blowupToBase ≫ (X ↘ Spec (.of ℂ))

private local instance blowupToBase_isOver {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (J : X.IdealSheafData) : J.blowupToBase.IsOver (Spec (.of ℂ)) where
  comp_over := rfl

private local instance instIsOverMorphismRestrict {X Y : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of ℂ))] (U : X.Opens) :
    (f ∣_ U).IsOver (Spec (.of ℂ)) where
  comp_over := by
    change (f ∣_ U) ≫ (U.ι ≫ (X ↘ Spec (.of ℂ))) = (f ⁻¹ᵁ U).ι ≫ (Y ↘ Spec (.of ℂ))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      HomIsOver.comp_over (f := f) (S := Spec (.of ℂ))]

private lemma isFieldHomologyEquiv_preimage_of_isIso_restrict {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (F : Type) [DivisionRing F]
    (f : Y ⟶ X) [f.IsOver (Spec (.of ℂ))] (O : X.Opens) (hf : IsIso (f ∣_ O))
    {S : Set (X.Analytification ℂ)} {S' : Set (Y.Analytification ℂ)}
    (hS' : S' = f.analytificationMap ⁻¹' S) (hSO : ∀ p ∈ S, p.toScheme ∈ O)
    (hMaps : Set.MapsTo f.analytificationMap S' S) :
    (⟨hMaps.restrict, f.continuous_analytificationMap.restrict hMaps⟩ :
      C(S', S)).IsFieldHomologyEquiv F := by
  let eAmb := restrictAnalytificationHomeomorph f O hf
  have hmemY (q : S') : q.1.toScheme ∈ f ⁻¹ᵁ O := by
    change f q.1.toScheme ∈ O
    rw [← Scheme.Analytification.toScheme_analytificationMap]
    exact hSO (f.analytificationMap q.1) (hMaps q.2)
  let bwd (p : S) : S' :=
    let q₀ := eAmb.symm ⟨p.1, hSO p.1 p.2⟩
    have hfq₀ : f.analytificationMap q₀.1 = p.1 := by
      have h1 := congrArg Subtype.val (eAmb.apply_symm_apply ⟨p.1, hSO p.1 p.2⟩)
      rwa [restrictAnalytificationHomeomorph_coe] at h1
    ⟨q₀.1, hS' ▸ show f.analytificationMap q₀.1 ∈ S from hfq₀.symm ▸ p.2⟩
  have hbwd_cont : Continuous bwd :=
    ((continuous_subtype_val.comp eAmb.symm.continuous).comp
      (continuous_subtype_val.subtype_mk fun p : S ↦ hSO p.1 p.2)).subtype_mk _
  let homeo : S' ≃ₜ S :=
    { toFun := hMaps.restrict
      invFun := bwd
      left_inv := fun q ↦ Subtype.ext <| by
        have hq_eq : (⟨f.analytificationMap q.1, hSO _ (hMaps q.2)⟩ :
            {p : X.Analytification ℂ // p.toScheme ∈ O}) = eAmb ⟨q.1, hmemY q⟩ :=
          Subtype.ext (restrictAnalytificationHomeomorph_coe f O hf ⟨q.1, hmemY q⟩).symm
        change (eAmb.symm ⟨f.analytificationMap q.1, hSO _ (hMaps q.2)⟩).1 = q.1
        rw [hq_eq, eAmb.symm_apply_apply]
      right_inv := fun p ↦ Subtype.ext <| by
        have h1 := congrArg Subtype.val (eAmb.apply_symm_apply ⟨p.1, hSO p.1 p.2⟩)
        rwa [restrictAnalytificationHomeomorph_coe] at h1
      continuous_toFun := f.continuous_analytificationMap.restrict hMaps
      continuous_invFun := hbwd_cont }
  exact homeo.toHomotopyEquiv.isFieldHomologyEquiv F

private lemma disjoint_finset_inf_support {m k : ℕ} (hk : k < m)
    {s : Finset (Finset (Fin (m + 1)))} (hs : ∀ J ∈ s, J.card = m - k)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k) (hnot : I ∉ s) :
    Disjoint (s.inf (permutohedralStage ℂ m k).subspaceSheaf).support
      ((permutohedralStage ℂ m k).subspaceSheaf I).support := by
  classical
  rw [Scheme.IdealSheafData.support_finset_inf]
  refine Finset.disjoint_sup_left.mpr fun J hJ ↦ ?_
  have hne : J ≠ I := fun h ↦ hnot (h ▸ hJ)
  exact disjoint_support_permutohedralStage_subspaceSheaf ℂ hk.le (hs J hJ) hI hne

private lemma disjoint_centerChartOpen_finset_inf_support {m k : ℕ} (hk : k < m)
    {s : Finset (Finset (Fin (m + 1)))} (hs : ∀ J ∈ s, J.card = m - k)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k) (hnot : I ∉ s) :
    Disjoint (centerChartOpen ℂ m hk.le I : Set (permutohedralStage ℂ m k).scheme)
      ((s.inf (permutohedralStage ℂ m k).subspaceSheaf).support :
        Set (permutohedralStage ℂ m k).scheme) := by
  classical
  rw [Scheme.IdealSheafData.support_finset_inf]
  induction s using Finset.induction_on with
  | empty => simp
  | insert J t _ ih =>
    rw [Finset.sup_insert, Closeds.coe_sup, Set.disjoint_union_right]
    refine ⟨disjoint_centerChartOpen_support_subspaceSheaf ℂ hk.le hI
        (hs J (Finset.mem_insert_self J t)) (fun h ↦ hnot (h ▸ Finset.mem_insert_self J t)),
      ih (fun L hL ↦ hs L (Finset.mem_insert_of_mem hL))
        (fun hI_t ↦ hnot (Finset.mem_insert_of_mem hI_t))⟩

/-- **Step Betti-number recurrence across disjoint blowup centers in the permutohedral tower**
(`\label{thm:wond-permutohedral-step-betti}`): for `k < m` and any division ring `F : Type`, if
`((permutohedralStage ℂ m k).scheme).Analytification ℂ` and
`((permutohedralStage ℂ k k).scheme).Analytification ℂ` have degreewise finite-dimensional singular
homology over `F` and vanishing odd Betti numbers, then
`((permutohedralStage ℂ m (k + 1)).scheme).Analytification ℂ` also has degreewise finite-dimensional
singular homology over `F`, vanishing odd Betti numbers, and satisfies the binomial shifted-Betti
recurrence in even degrees. -/
theorem permutohedralStage_step_bettiNumber {m k : ℕ} (hk : k < m) (F : Type) [DivisionRing F]
    (hX_fin : ∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of (((permutohedralStage ℂ m k).scheme).Analytification ℂ))))
    (hX_odd : ∀ i : ℕ,
      TauCeti.bettiNumber F (((permutohedralStage ℂ m k).scheme).Analytification ℂ) (2 * i + 1) =
        0)
    (hZ_fin : ∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of (((permutohedralStage ℂ k k).scheme).Analytification ℂ))))
    (hZ_odd : ∀ i : ℕ,
      TauCeti.bettiNumber F (((permutohedralStage ℂ k k).scheme).Analytification ℂ) (2 * i + 1) =
        0) :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of (((permutohedralStage ℂ m (k + 1)).scheme).Analytification ℂ)))) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F (((permutohedralStage ℂ m (k + 1)).scheme).Analytification ℂ)
        (2 * i + 1) = 0) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F (((permutohedralStage ℂ m (k + 1)).scheme).Analytification ℂ) (2 * i) =
        TauCeti.bettiNumber F (((permutohedralStage ℂ m k).scheme).Analytification ℂ) (2 * i) +
          (m + 1).choose (k + 1) *
            ∑ α ∈ Finset.Ico 1 (min (m - k) (i + 1)),
              TauCeti.bettiNumber F (((permutohedralStage ℂ k k).scheme).Analytification ℂ)
                (2 * (i - α))) := by
  classical
  let X_sch := (permutohedralStage ℂ m k).scheme
  let Z := ((permutohedralStage ℂ k k).scheme).Analytification ℂ
  let d := m - k - 1
  have hd_succ : d + 1 = m - k := by omega
  let A (s : Finset (Finset (Fin (m + 1)))) : X_sch.IdealSheafData :=
    s.inf (permutohedralStage ℂ m k).subspaceSheaf
  have hind : ∀ (s : Finset (Finset (Fin (m + 1)))),
      (∀ J ∈ s, J.card = m - k) →
        (∀ j : ℕ, Module.Finite F
          (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
            (TopCat.of ((A s).blowup.Analytification ℂ)))) ∧
        (∀ i : ℕ, TauCeti.bettiNumber F ((A s).blowup.Analytification ℂ) (2 * i + 1) = 0) ∧
        (∀ i : ℕ, TauCeti.bettiNumber F ((A s).blowup.Analytification ℂ) (2 * i) =
          TauCeti.bettiNumber F (X_sch.Analytification ℂ) (2 * i) +
            s.card * ∑ α ∈ Finset.Ico 1 (min (m - k) (i + 1)),
              TauCeti.bettiNumber F Z (2 * (i - α))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have hiso0 : IsIso (A ∅).blowupToBase :=
        (Scheme.IdealSheafData.isIso_blowupToBase_iff _).mpr
          (Scheme.IdealSheafData.isEffectiveCartier_top _)
      let e0 : (A ∅).blowup ≅ X_sch := @asIso _ _ _ _ (A ∅).blowupToBase hiso0
      let _ : e0.hom.IsOver (Spec (.of ℂ)) := blowupToBase_isOver (A ∅)
      let heqv0 :=
        (Scheme.Iso.analytificationHomeomorph (K := ℂ) e0).toHomotopyEquiv.isFieldHomologyEquiv F
      refine ⟨fun j ↦ (heqv0.finite_singularHomology_iff j).mpr (hX_fin j), fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [heqv0.bettiNumber_eq (2 * i + 1)]
        exact hX_odd i
      · rw [heqv0.bettiNumber_eq (2 * i), Finset.card_empty, zero_mul, add_zero]
    | insert I s hIns ih =>
      intro hs
      have hI : I.card = m - k := hs I (Finset.mem_insert_self I s)
      have hs_sub : ∀ J ∈ s, J.card = m - k := fun J hJ ↦ hs J (Finset.mem_insert_of_mem hJ)
      obtain ⟨hs_fin, hs_odd, hs_even⟩ := ih hs_sub
      let A₀ := A s
      let B := (permutohedralStage ℂ m k).subspaceSheaf I
      let B' := B.comap A₀.blowupToBase
      have hdisj_AB : Disjoint A₀.support B.support :=
        disjoint_finset_inf_support hk hs_sub hI hIns
      have hA_ins : A (insert I s) = A₀ ⊓ B := by
        dsimp only [A, A₀, B]
        rw [Finset.inf_insert, inf_comm]
      let eEq : (A (insert I s)).blowup ≅ (A₀ ⊓ B).blowup :=
        @IsBlowupAlong.isoBlowup _ _ (A₀ ⊓ B) (A (insert I s)).blowupToBase
          (@IsBlowupAlong.of_eq _ _ _ _ _ _ hA_ins rfl
            (Scheme.IdealSheafData.instIsBlowupAlongBlowupToBase _))
      let eDisj : (A₀ ⊓ B).blowup ≅ B'.blowup :=
        Scheme.IdealSheafData.blowupInfDisjointIso hdisj_AB
      let eIns : (A (insert I s)).blowup ≅ B'.blowup := eEq ≪≫ eDisj
      let _ : eIns.hom.IsOver (Spec (.of ℂ)) := ⟨by
        change (eEq.hom ≫ eDisj.hom) ≫
            (B'.blowupToBase ≫ (A₀.blowupToBase ≫ (X_sch ↘ Spec (.of ℂ)))) =
          (A (insert I s)).blowupToBase ≫ (X_sch ↘ Spec (.of ℂ))
        have heEq_comp : eEq.hom ≫ (A₀ ⊓ B).blowupToBase = (A (insert I s)).blowupToBase :=
          @IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ (A₀ ⊓ B) (A (insert I s)).blowupToBase
            (@IsBlowupAlong.of_eq _ _ _ _ _ _ hA_ins rfl
              (Scheme.IdealSheafData.instIsBlowupAlongBlowupToBase _))
        calc (eEq.hom ≫ eDisj.hom) ≫
              (B'.blowupToBase ≫ (A₀.blowupToBase ≫ (X_sch ↘ Spec (.of ℂ))))
          _ = eEq.hom ≫ ((eDisj.hom ≫ B'.blowupToBase ≫ A₀.blowupToBase) ≫
                (X_sch ↘ Spec (.of ℂ))) := by simp only [Category.assoc]
          _ = eEq.hom ≫ ((A₀ ⊓ B).blowupToBase ≫ (X_sch ↘ Spec (.of ℂ))) := by
                rw [Scheme.IdealSheafData.blowupInfDisjointIso_hom_comp hdisj_AB]
          _ = (eEq.hom ≫ (A₀ ⊓ B).blowupToBase) ≫ (X_sch ↘ Spec (.of ℂ)) := by
                simp only [Category.assoc]
          _ = (A (insert I s)).blowupToBase ≫ (X_sch ↘ Spec (.of ℂ)) := by rw [heEq_comp]⟩
      let heqvIns :=
        (Scheme.Iso.analytificationHomeomorph (K := ℂ) eIns).toHomotopyEquiv.isFieldHomologyEquiv F
      let X_s := A₀.blowup.Analytification ℂ
      let X'_s := B'.blowup.Analytification ℂ
      let π_s : C(X'_s, X_s) := B'.blowupToBase.analytificationContinuousMap
      let W_I := centerChartOpen ℂ m hk.le I
      let O_U : A₀.blowup.Opens := B'.support.compl
      let O_V : A₀.blowup.Opens := A₀.blowupToBase ⁻¹ᵁ W_I
      let U : Set X_s := {p | p.toScheme ∈ O_U}
      let V : Set X_s := {p | p.toScheme ∈ O_V}
      let U' : Set X'_s := π_s ⁻¹' U
      let V' : Set X'_s := π_s ⁻¹' V
      have hU : IsOpen U := O_U.isOpen.preimage Scheme.Analytification.continuous_toScheme
      have hV : IsOpen V := O_V.isOpen.preimage Scheme.Analytification.continuous_toScheme
      have hU' : IsOpen U' := hU.preimage π_s.continuous
      have hV' : IsOpen V' := hV.preimage π_s.continuous
      have hUV : U ∪ V = Set.univ := by
        refine Set.eq_univ_of_forall fun p ↦ ?_
        by_cases hp : p.toScheme ∈ O_U
        · exact Or.inl hp
        · refine Or.inr ?_
          have hp_supp : p.toScheme ∈ B'.support := by
            by_contra hnot
            exact hp hnot
          have hbase_supp : A₀.blowupToBase p.toScheme ∈ B.support := by
            dsimp only [B'] at hp_supp
            rwa [Scheme.IdealSheafData.support_comap] at hp_supp
          exact support_subspaceSheaf_le_centerChartOpen ℂ hk.le I hbase_supp
      have hU'V' : U' ∪ V' = Set.univ := by
        dsimp only [U', V']
        rw [← Set.preimage_union, hUV, Set.preimage_univ]
      have hπU : Set.MapsTo π_s U' U := fun _ hx ↦ hx
      have hπV : Set.MapsTo π_s V' V := fun _ hx ↦ hx
      have heqU : (⟨hπU.restrict, π_s.continuous.restrict hπU⟩ :
          C(U', U)).IsFieldHomologyEquiv F :=
        isFieldHomologyEquiv_preimage_of_isIso_restrict (S := U) (S' := U') F B'.blowupToBase O_U
          B'.isIso_blowupToBase_restrict_compl_support rfl (fun _ hp ↦ hp) hπU
      have heqUV : (⟨(hπU.inter_inter hπV).restrict,
          π_s.continuous.restrict (hπU.inter_inter hπV)⟩ :
            C(↥(U' ∩ V'), ↥(U ∩ V))).IsFieldHomologyEquiv F :=
        isFieldHomologyEquiv_preimage_of_isIso_restrict (S := U ∩ V) (S' := U' ∩ V')
          F B'.blowupToBase O_U B'.isIso_blowupToBase_restrict_compl_support
          rfl (fun _ hp ↦ hp.1) (hπU.inter_inter hπV)
      have hdisj_W_A₀ : Disjoint (W_I : Set X_sch) (A₀.support : Set X_sch) :=
        disjoint_centerChartOpen_finset_inf_support hk hs_sub hI hIns
      have hiso_A₀_W : IsIso (A₀.blowupToBase ∣_ W_I) :=
        A₀.isIso_blowupToBase_restrict_of_disjoint_support hdisj_W_A₀
      let eBase : O_V.toScheme ≅ W_I.toScheme := @asIso _ _ _ _ (A₀.blowupToBase ∣_ W_I) hiso_A₀_W
      let _ : eBase.hom.IsOver (Spec (.of ℂ)) := instIsOverMorphismRestrict A₀.blowupToBase W_I
      let J_I := centerBlowupSheaf hk I
      have hcomap_eBase : J_I.comap eBase.hom = B'.comap O_V.ι := by
        dsimp only [J_I, B', eBase]
        rw [centerBlowupSheaf_def]
        change (B.comap W_I.ι).comap (A₀.blowupToBase ∣_ W_I) =
          (B.comap A₀.blowupToBase).comap O_V.ι
        rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι,
          Scheme.IdealSheafData.comap_comp]
      have hcomap_eBase_inv : (B'.comap O_V.ι).comap eBase.inv = J_I := by
        rw [← hcomap_eBase, ← Scheme.IdealSheafData.comap_comp, eBase.inv_hom_id,
          Scheme.IdealSheafData.comap_id]
      let π_WI : (B'.blowupToBase ⁻¹ᵁ O_V).toScheme ⟶ W_I.toScheme :=
        (B'.blowupToBase ∣_ O_V) ≫ eBase.hom
      let _ : π_WI.IsOver (Spec (.of ℂ)) := inferInstance
      let _ : IsBlowupAlong (B'.comap O_V.ι) (B'.blowupToBase ∣_ O_V) :=
        IsBlowupAlong.morphismRestrict B' B'.blowupToBase O_V
      let _ : IsBlowupAlong J_I π_WI :=
        IsBlowupAlong.of_iso_target (I₁ := J_I) (I₂ := B'.comap O_V.ι)
          (π₁ := π_WI) (π₂ := B'.blowupToBase ∣_ O_V) eBase.symm
          (by
            dsimp only [π_WI]
            rw [Category.assoc, Iso.symm_hom, eBase.hom_inv_id, Category.comp_id])
          hcomap_eBase_inv
      let homeoV : V ≃ₜ {p : X_sch.Analytification ℂ // p.toScheme ∈ W_I} :=
        (opensAnalytificationHomeomorph O_V).symm.trans
          ((Scheme.Iso.analytificationHomeomorph (K := ℂ) eBase).trans
            (opensAnalytificationHomeomorph W_I))
      have hV'_eq : V' = {q : X'_s | q.toScheme ∈ B'.blowupToBase ⁻¹ᵁ O_V} := by
        ext q
        change (B'.blowupToBase.analytificationMap q).toScheme ∈ O_V ↔
          B'.blowupToBase q.toScheme ∈ O_V
        rw [Scheme.Analytification.toScheme_analytificationMap]
      let homeoV' : V' ≃ₜ (B'.blowupToBase ⁻¹ᵁ O_V).toScheme.Analytification ℂ :=
        (Homeomorph.setCongr hV'_eq).trans
          (opensAnalytificationHomeomorph (B'.blowupToBase ⁻¹ᵁ O_V)).symm
      let eV : ContinuousMap.HomotopyEquiv V Z :=
        homeoV.toHomotopyEquiv.trans (centerChartOpenHomotopyEquiv hk hI)
      let eV' : ContinuousMap.HomotopyEquiv V' (Z × TauCeti.ComplexProjectiveSpace d) :=
        homeoV'.toHomotopyEquiv.trans (centerBlowupHomotopyEquiv hk hI π_WI)
      have hmaps_eq :
          eV.toFun.comp ⟨hπV.restrict, π_s.continuous.restrict hπV⟩ =
            (ContinuousMap.fst : C(Z × TauCeti.ComplexProjectiveSpace d, Z)).comp eV'.toFun := by
        refine ContinuousMap.ext fun q ↦ ?_
        let q₀ : (B'.blowupToBase ⁻¹ᵁ O_V).toScheme.Analytification ℂ := homeoV' q
        have hq₀_coe : (B'.blowupToBase ⁻¹ᵁ O_V).ι.analytificationMap q₀ = q.1 := by
          rw [← opensAnalytificationHomeomorph_coe]
          exact congrArg Subtype.val
            ((opensAnalytificationHomeomorph (B'.blowupToBase ⁻¹ᵁ O_V)).apply_symm_apply
              (Homeomorph.setCongr hV'_eq q))
        have hres_q₀ :
            (opensAnalytificationHomeomorph O_V).symm ⟨π_s q.1, hπV q.2⟩ =
              (B'.blowupToBase ∣_ O_V).analytificationMap q₀ := by
          apply (opensAnalytificationHomeomorph O_V).injective
          rw [(opensAnalytificationHomeomorph O_V).apply_symm_apply]
          apply Subtype.ext
          rw [opensAnalytificationHomeomorph_coe]
          change π_s q.1 =
            O_V.ι.analytificationMap ((B'.blowupToBase ∣_ O_V).analytificationMap q₀)
          rw [← Scheme.Hom.analytificationMap_comp]
          have h1 : B'.blowupToBase.analytificationMap q.1 =
              ((B'.blowupToBase ⁻¹ᵁ O_V).ι ≫ B'.blowupToBase).analytificationMap q₀ := by
            rw [Scheme.Hom.analytificationMap_comp, hq₀_coe]
          exact h1.trans (Scheme.Analytification.ext
            (congrArg (q₀.hom ≫ ·) (morphismRestrict_ι B'.blowupToBase O_V).symm))
        change centerChartOpenHomotopyEquiv hk hI
            (opensAnalytificationHomeomorph W_I
              (eBase.hom.analytificationMap
                ((opensAnalytificationHomeomorph O_V).symm ⟨π_s q.1, hπV q.2⟩))) =
          (centerBlowupHomotopyEquiv hk hI π_WI q₀).1
        rw [centerBlowupHomotopyEquiv_fst hk hI π_WI q₀, hres_q₀]
        congr 1
        apply Subtype.ext
        rw [opensAnalytificationHomeomorph_coe]
        dsimp only [π_WI]
        rw [Scheme.Hom.analytificationMap_comp]
      obtain ⟨hX'_fin, hX'_odd, hX'_even⟩ :=
        blowupMayerVietoris_bettiNumber d F π_s hU' hV' hU'V' hU hV hUV hπU hπV
          heqU heqUV eV eV' (hmaps_eq ▸ ContinuousMap.Homotopy.refl _)
          hs_fin hs_odd hZ_fin hZ_odd
      refine ⟨fun j ↦ (heqvIns.finite_singularHomology_iff j).mpr (hX'_fin j),
        fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [heqvIns.bettiNumber_eq (2 * i + 1)]
        exact hX'_odd i
      · rw [heqvIns.bettiNumber_eq (2 * i), hX'_even i, hs_even i, hd_succ,
          Finset.card_insert_of_notMem hIns]
        ring
  let sAll := Finset.univ.filter fun I : Finset (Fin (m + 1)) ↦ I.card = m - k
  obtain ⟨hAll_fin, hAll_odd, hAll_even⟩ := hind sAll fun _ hJ ↦ (Finset.mem_filter.mp hJ).2
  have hsAll_card : sAll.card = (m + 1).choose (k + 1) := by
    have heq_pow : sAll = (Finset.univ : Finset (Fin (m + 1))).powersetCard (m - k) := by
      ext I
      simp [sAll, Finset.mem_powersetCard]
    rw [heq_pow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_symm_of_eq_add (by omega)
  let C_k := permutohedralCenter ℂ m k (permutohedralStage ℂ m k)
  have hCk_eq : A sAll = C_k := (permutohedralCenter_of_lt ℂ hk (permutohedralStage ℂ m k)).symm
  let eCk : (A sAll).blowup ≅ C_k.blowup :=
    @IsBlowupAlong.isoBlowup _ _ C_k (A sAll).blowupToBase
      (@IsBlowupAlong.of_eq _ _ _ _ _ _ hCk_eq rfl
        (Scheme.IdealSheafData.instIsBlowupAlongBlowupToBase _))
  have heCk_comp : eCk.hom ≫ C_k.blowupToBase = (A sAll).blowupToBase :=
    @IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ C_k (A sAll).blowupToBase
      (@IsBlowupAlong.of_eq _ _ _ _ _ _ hCk_eq rfl
        (Scheme.IdealSheafData.instIsBlowupAlongBlowupToBase _))
  let eStage : (A sAll).blowup ≅ (permutohedralStage ℂ m (k + 1)).scheme := eCk
  let _ : eStage.hom.IsOver (Spec (.of ℂ)) := ⟨by
    change eCk.hom ≫ ((C_k.blowupToBase ≫ (permutohedralStage ℂ m k).toProj) ≫
        (projectiveSpace ℂ m ↘ Spec (.of ℂ))) =
      (A sAll).blowupToBase ≫
        ((permutohedralStage ℂ m k).toProj ≫ (projectiveSpace ℂ m ↘ Spec (.of ℂ)))
    calc eCk.hom ≫ ((C_k.blowupToBase ≫ (permutohedralStage ℂ m k).toProj) ≫
          (projectiveSpace ℂ m ↘ Spec (.of ℂ)))
      _ = (eCk.hom ≫ C_k.blowupToBase) ≫
          ((permutohedralStage ℂ m k).toProj ≫ (projectiveSpace ℂ m ↘ Spec (.of ℂ))) := by
            simp only [Category.assoc]
      _ = (A sAll).blowupToBase ≫
          ((permutohedralStage ℂ m k).toProj ≫ (projectiveSpace ℂ m ↘ Spec (.of ℂ))) := by
            rw [heCk_comp]⟩
  let homeoStage : (A sAll).blowup.Analytification ℂ ≃ₜ
      ((permutohedralStage ℂ m (k + 1)).scheme).Analytification ℂ :=
    Scheme.Iso.analytificationHomeomorph (K := ℂ) eStage
  let heqvStage := homeoStage.symm.toHomotopyEquiv.isFieldHomologyEquiv F
  refine ⟨fun j ↦ (heqvStage.finite_singularHomology_iff j).mpr (hAll_fin j),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [heqvStage.bettiNumber_eq (2 * i + 1)]
    exact hAll_odd i
  · rw [heqvStage.bettiNumber_eq (2 * i), hAll_even i, hsAll_card]

end StepBettiRecurrence

end AlgebraicGeometry

end
