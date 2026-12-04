/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.SetTheory.IteratedProperForcing.IterOps

/-!
# Rank-Slice Absoluteness, Ultrapower Transfer, and `κ`-c.c. of Countable-Support Iterations

This module establishes the reflection and ultrapower transfer properties of the canonical
countable-support forcing iteration `IsClassCSIter`:

1. **Rank-slice absoluteness (`IsClassCSIter.to_rankSlice`)**: Over any `M`-cardinal `θ > κ`
   with `E, ℓ, F ∈ rankSlice M θ`, the iteration predicate `IsClassCSIter` holds inside
   `setClass (rankSlice M θ)`.
2. **Ultrapower transfer (`UltCollapse.isClassCSIter_jApp`, `jApp_csIter_restrict_kappa`,
   `jApp_csPoset_kappa_eq`, `jApp_csStage_kappa_eq`)**: Under any supercompact ultrapower
   embedding `j : rankSlice M θ → uc.N`, the image `j(F)` is an internal countable-support
   iteration in `uc.N` whose initial segment below `κ` agrees identically with `F ↾ κ`, whose
   stage-`κ` forcing poset equals `(csPoset F κ, csLe F κ)`, and whose stage-`κ` iterand equals
   `(Q, leDot)` whenever `j(ℓ)(κ) = (Q, leDot)` is forced proper in `uc.N`.
3. **The `κ`-chain condition (`IsClassCSIter.hasModelChainCondition`)**: Using a `(κ, κ)`-
   supercompact ultrapower embedding `j`, any antichain of size `κ` in `csPoset F κ` yields two
   distinct conditions agreeing on the overlap of their supports, whose union is a common
   extension — a contradiction.
-/

@[expose] public section

universe u

open FirstOrder

namespace ZFClass

open PaperLib.SetTheory

section RankSliceHelpers

private theorem mem_rankSlice_of_subset {M : ZFClass.{u}} {θ : Ordinal.{u}} {x y : ZFSet.{u}}
    (hxM : x ∈ M) (hsub : x ⊆ y) (hyθ : y ∈ rankSlice M θ) :
    x ∈ rankSlice M θ := by
  have hyrk : y.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hyθ).1
  have hxrk : x.rank ≤ y.rank := ZFSet.subset_vonNeumann.mp fun w hw ↦
    ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hsub hw))
  exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hxrk.trans_lt hyrk), hxM⟩

private theorem zfDom_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFModel) {θ : Ordinal.{u}}
    {p : ZFSet.{u}} (hpθ : p ∈ rankSlice M θ) :
    ZFSet.pfaDm p ∈ rankSlice M θ := by
  have hprk : p.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpθ).1
  have hdomrk : (ZFSet.pfaDm p).rank ≤ p.rank := ZFSet.subset_vonNeumann.mp fun a ha ↦ by
    obtain ⟨b, hab⟩ := ZFSet.pfa_mem_dom_i.mp ha
    have h1 : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by
      change ({a} : ZFSet.{u}) ∈ ({{a}, {a, b}} : ZFSet.{u})
      exact ZFSet.mem_pair.mpr (.inl rfl)
    have hrk : a.rank < p.rank :=
      (ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans
        ((ZFSet.rank_lt_of_mem h1).trans (ZFSet.rank_lt_of_mem hab))
    exact ZFSet.mem_vonNeumann.mpr hrk
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (hdomrk.trans_lt hprk),
      hM.zfDom_mem (mem_rankSlice_iff.mp hpθ).2⟩

private theorem union_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFModel) {θ : Ordinal.{u}}
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    a ∪ b ∈ rankSlice M θ := by
  have hark := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp ha).1
  have hbrk := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hb).1
  have hrk : (a ∪ b).rank ≤ max a.rank b.rank := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
    rcases ZFSet.mem_union.mp hw with h | h
    · exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem h).trans_le (le_max_left _ _))
    · exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem h).trans_le (le_max_right _ _))
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt (max_lt hark hbrk)),
      hM.isRudimentaryClosed.union_mem (mem_rankSlice_iff.mp ha).2
        (mem_rankSlice_iff.mp hb).2⟩

private theorem insert_mem_rankSlice_of_card {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    insert a b ∈ rankSlice M θ := by
  have hlim := hM.pfa_isSuccLim_card hωθ.le hθ
  have hark := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp ha).1
  have hbrk := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hb).1
  have hlt1 : a.rank + 1 < θ := by
    simpa [Order.succ_eq_add_one] using hlim.succ_lt hark
  have hrk : (insert a b).rank ≤ max (a.rank + 1) b.rank :=
    ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      rcases ZFSet.mem_insert_iff.mp hw with rfl | h
      · exact ZFSet.mem_vonNeumann.mpr
          ((Order.lt_succ _).trans_le
            (by rw [Order.succ_eq_add_one]; exact le_max_left _ _))
      · exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem h).trans_le (le_max_right _ _))
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt (max_lt hlt1 hbrk)),
      hM.isRudimentaryClosed.insert_mem (mem_rankSlice_iff.mp ha).2
        (mem_rankSlice_iff.mp hb).2⟩

private theorem zfRestrict_subset {f A : ZFSet.{u}} : ZFSet.zfRestrict f A ⊆ f :=
  fun _ hw ↦ (ZFSet.mem_zfRestrict_iff.mp hw).1

private theorem succIter_mem_rankSlice_of_card {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {x : ZFSet.{u}} (hx : x ∈ rankSlice M θ) :
    ∀ n : ℕ, succIter n x ∈ rankSlice M θ
  | 0 => hx
  | n + 1 =>
    insert_mem_rankSlice_of_card hM hωθ hθ
      (succIter_mem_rankSlice_of_card hM hωθ hθ hx n)
      (succIter_mem_rankSlice_of_card hM hωθ hθ hx n)

private theorem pairName_mem_rankSlice_of_card {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {e a b : ZFSet.{u}} (he : e ∈ rankSlice M θ)
    (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    ZFSet.pfaPairN e a b ∈ rankSlice M θ := by
  have he0 := empty_mem_rankSlice hM (Ordinal.omega0_pos.trans hωθ)
  have h1 := pair_mem_rankSlice_of_card hM hωθ hθ ha he
  have h2 := pair_mem_rankSlice_of_card hM hωθ hθ hb he
  have hup := insert_mem_rankSlice_of_card hM hωθ hθ h1
    (insert_mem_rankSlice_of_card hM hωθ hθ h2 he0)
  have hsing := insert_mem_rankSlice_of_card hM hωθ hθ h1 he0
  have hl := pair_mem_rankSlice_of_card hM hωθ hθ hsing he
  have hr := pair_mem_rankSlice_of_card hM hωθ hθ hup he
  exact insert_mem_rankSlice_of_card hM hωθ hθ hl
    (insert_mem_rankSlice_of_card hM hωθ hθ hr he0)

private theorem isOrdinal_toZFSet_mem_of_lt {α β : Ordinal.{u}} (h : α < β) :
    α.toZFSet ∈ β.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr h

private theorem colSliceOrd_lt_kappa {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {om1 β : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hβV : β ∈ rankSlice M κ)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) :
    colSliceOrd om1 β < κ := by
  have hμV : colSliceSet om1 β ∈ rankSlice M κ := by
    rw [colSliceSet_eq_succIter hom1 hβ]
    exact succIter_mem_rankSlice_of_card hM hκ.1 hκ.2.1 (union_mem_rankSlice hM hom1V hβV) 8
  have hrk : (colSliceSet om1 β).rank < κ :=
    ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hμV).1
  change ((colSliceOrd om1 β).toZFSet).rank < κ at hrk
  rw [Ordinal.rank_toZFSet] at hrk
  exact hrk

private theorem hasTrivStage_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {Q leDot : ZFSet.{u}} :
    HasTrivStage (setClass (rankSlice M θ)) Q leDot ↔
      Q = (1 : Ordinal.{u}).toZFSet ∧ leDot = trivNameLe (1 : Ordinal.{u}).toZFSet := by
  let hzf := hM.isZFModel
  have heθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ :=
    empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  have heeθ : ZFSet.pair (∅ : ZFSet.{u}) ∅ ∈ rankSlice M θ :=
    pair_mem_rankSlice_of_card hzf hωθ hθ heθ heθ
  have hcθ : ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅) ∈ rankSlice M θ :=
    checkName_mem_rankSlice hM hωθ hθ heeθ
  have hwθ : ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅)) ∅ ∈
      rankSlice M θ :=
    pair_mem_rankSlice_of_card hzf hωθ hθ hcθ heθ
  exact hasTrivStage_iff_eq heθ heeθ hcθ hwθ
    (fun c _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ heeθ)

end RankSliceHelpers

section RankSliceAbsoluteness

/-- Over any `M`-cardinal `θ > κ` containing `E, ℓ, F`, the countable-support iteration
predicate `IsClassCSIter` holds inside `setClass (rankSlice M θ)`. -/
theorem IsClassCSIter.to_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ θ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    {om1 E ℓ F : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ) (hFθ : F ∈ rankSlice M θ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    IsClassCSIter (setClass (rankSlice M θ)) om1 E ℓ κ.toZFSet F := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let V := rankSlice M θ
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hVtr : V.IsTransitive := rankSlice_isTransitive htr θ
  have hVtc : (setClass V).IsTransitiveClass := setClass_isTransitiveClass hVtr
  have hVsub : ∀ x ∈ V, x ∈ M := fun _ hx ↦ (mem_rankSlice_iff.mp hx).2
  have hsubV : rankSlice M κ ⊆ V := rankSlice_subset_of_le hκθ.le
  have hκV : κ.toZFSet ∈ V := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hdV : insert κ.toZFSet κ.toZFSet ∈ V :=
    insert_mem_rankSlice_of_card hzf hωθ hθ hκV hκV
  have heV : (∅ : ZFSet.{u}) ∈ V := empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  have hEM : E ∈ M := hVsub E hEθ
  have hFM : F ∈ M := hVsub F hFθ
  have hEpf : ZFSet.IsZFPartialFunc E := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    have hηκ : η ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
    obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hηκ
    exact ZFSet.isOrdinal_toZFSet γ
  have hRankLt : ∀ γ ∈ κ.toZFSet,
      csPoset F γ ∈ rankSlice M κ ∧ csLe F γ ∈ rankSlice M κ ∧
      csStageQ F γ ∈ rankSlice M κ ∧ csStageLe F γ ∈ rankSlice M κ := fun γ hγ ↦ by
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
    obtain ⟨h1, h2, h3, h4, _, _⟩ :=
      hF.mem_rankSlice_of_isModelSupercompact hM hκ hom1V hEM hFM hom1 hEBij hℓFunc δ hδκ
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨hF.1, insert κ.toZFSet κ.toZFSet, hdV, rfl, hF.zfDom_eq.symm, fun α hαd ↦ ?_⟩
  have hαM : α ∈ M := htr.mem_of_mem (hrud.insert_mem hκ.2.1.1 hκ.2.1.1) hαd
  have hαsubκ : α ⊆ κ.toZFSet := by
    rcases ZFSet.mem_insert_iff.mp hαd with rfl | hακ
    · exact fun _ hz ↦ hz
    · exact fun _ hz ↦ (ZFSet.isOrdinal_toZFSet κ).isTransitive α hακ hz
  have hhV : ZFSet.zfRestrict F α ∈ V :=
    mem_rankSlice_of_subset (hzf.zfRestrict_mem hFM hαM) zfRestrict_subset hFθ
  obtain ⟨hpair, Pα, hPαM, leα, hleαM, Qα, hQαM, leDotα, hleDotαM, hy, hPosM, hcase⟩ :=
    hF.step_at hαd
  have hyV : ZFSet.zfApp F α ∈ V := pfa_pairR_mem hVtc (hVtr F hFθ hpair)
  have hPαV : Pα ∈ V := pfa_pairL_mem hVtc (pfa_pairL_mem hVtc (hy ▸ hyV))
  have hleαV : leα ∈ V := pfa_pairR_mem hVtc (pfa_pairL_mem hVtc (hy ▸ hyV))
  have hQαV : Qα ∈ V := pfa_pairL_mem hVtc (pfa_pairR_mem hVtc (hy ▸ hyV))
  have hleDotαV : leDotα ∈ V := pfa_pairR_mem hVtc (pfa_pairR_mem hVtc (hy ▸ hyV))
  refine ⟨ZFSet.zfRestrict F α, hhV, rfl, ZFSet.zfApp F α, hyV, hpair,
    Pα, hPαV, leα, hleαV, Qα, hQαV, leDotα, hleDotαV, hy, ?_, ?_⟩
  · -- `HasCSPoset (setClass V) α (zfRestrict F α) Pα leα`
    constructor
    · intro p hpV
      have hpM := hVsub p hpV
      rw [hPosM.1 p hpM]
      constructor
      · rintro ⟨hpf, ⟨d, _, hd, hsub, hcnt⟩, hcoord⟩
        have hdV' : d ∈ V := hd ▸ zfDom_mem_rankSlice hzf hpV
        refine ⟨hpf, ⟨d, hdV', hd, hsub,
            (isClassCountable_rankSlice_iff hzf hωθ hθ hdV').mpr
              ((isClassCountable_iff_isModelCountable hzf).mp hcnt)⟩,
          fun β hβV σ hσV hβσ ↦ ?_⟩
        obtain ⟨Pβ, _, leβ, _, Qβ, _, leDotβ, _, hst, ⟨S, hSM, hS, hσS⟩,
          _, _, rfl, c, hcM, hc, hfor⟩ := hcoord β (hVsub β hβV) σ (hVsub σ hσV) hβσ
        have hβκ : β ∈ κ.toZFSet := hαsubκ (hsub (hd ▸ ZFSet.pfa_mem_dom_i.mpr ⟨σ, hβσ⟩))
        obtain ⟨hstF, _⟩ := isStageAt_zfRestrict_iff.mp hst
        have hEqP := csPoset_of_isStageAt hF.1 hstF
        have hEqle := csLe_of_isStageAt hF.1 hstF
        have hEqQ := csStageQ_of_isStageAt hF.1 hstF
        have hEqleD := csStageLe_of_isStageAt hF.1 hstF
        obtain ⟨hPβK, hleβK, hQβK, hleDβK⟩ := hRankLt β hβκ
        rw [hEqP] at hPβK; rw [hEqle] at hleβK; rw [hEqQ] at hQβK; rw [hEqleD] at hleDβK
        have hPβV := hsubV hPβK; have hleβV := hsubV hleβK
        have hQβV := hsubV hQβK; have hleDβV := hsubV hleDβK
        have hSEq : S = ordNameSpace M Pβ Qβ :=
          (hasOrdNameSpace_iff_eq hzf (hVsub _ hPβV) (hVsub _ hQβV) hSM).mp hS
        have hSpaceK : ordNameSpace M Pβ Qβ ∈ rankSlice M κ :=
          hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPβK hQβK
        have hBaseV : ordNameBase Pβ Qβ ∈ V :=
          hsubV (rankSlice_isTransitive htr κ _ hSpaceK
            (mem_ordNameSpace_iff.mpr ⟨fun _ hz ↦ hz,
              hzf.ordNameBase_mem (hVsub _ hPβV) (hVsub _ hQβV)⟩))
        have hSV : S ∈ V := hSEq ▸ hsubV hSpaceK
        have hcEq : c = ZFSet.checkName ∅ Qβ :=
          (hasCheckName_iff_eq hzf (hVsub _ hQβV)).mp hc
        have hcV : c ∈ V := hcEq ▸ checkName_mem_rankSlice hM hωθ hθ hQβV
        have hforM : ForcesMem Pβ leβ ∅ σ c :=
          (hasForcesMem_iff_forcesMem hzf (hVsub _ hPβV) (hVsub _ hleβV)
            (hVsub _ hσV) hcM).mp hfor
        exact ⟨Pβ, hPβV, leβ, hleβV, Qβ, hQβV, leDotβ, hleDβV, hst,
          ⟨S, hSV, (hasOrdNameSpace_rankSlice_iff hM hωθ hθ hQβV hSV hBaseV).mpr hSEq, hσS⟩,
          ∅, heV, rfl, c, hcV, (hasCheckName_rankSlice_iff hM hωθ hθ hQβV).mpr hcEq,
          (hasForcesMem_rankSlice_iff hM hωθ hθ hPβV hleβV hσV hcV).mpr hforM⟩
      · rintro ⟨hpf, ⟨d, hdV', hd, hsub, hcnt⟩, hcoord⟩
        refine ⟨hpf, ⟨d, hVsub d hdV', hd, hsub,
            (isClassCountable_iff_isModelCountable hzf).mpr
              ((isClassCountable_rankSlice_iff hzf hωθ hθ hdV').mp hcnt)⟩,
          fun β _ σ _ hβσ ↦ ?_⟩
        have hβV := pfa_pairL_mem hVtc (hVtr p hpV hβσ)
        have hσV := pfa_pairR_mem hVtc (hVtr p hpV hβσ)
        obtain ⟨Pβ, hPβV, leβ, hleβV, Qβ, hQβV, leDotβ, hleDβV, hst,
          ⟨S, hSV, hS, hσS⟩, _, _, rfl, c, hcV, hc, hfor⟩ := hcoord β hβV σ hσV hβσ
        have hβκ : β ∈ κ.toZFSet := hαsubκ (hsub (hd ▸ ZFSet.pfa_mem_dom_i.mpr ⟨σ, hβσ⟩))
        obtain ⟨hstF, _⟩ := isStageAt_zfRestrict_iff.mp hst
        obtain ⟨hPβK, _, hQβK, _⟩ := hRankLt β hβκ
        rw [csPoset_of_isStageAt hF.1 hstF] at hPβK
        rw [csStageQ_of_isStageAt hF.1 hstF] at hQβK
        have hSpaceK := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPβK hQβK
        have hBaseV : ordNameBase Pβ Qβ ∈ V :=
          hsubV (rankSlice_isTransitive htr κ _ hSpaceK
            (mem_ordNameSpace_iff.mpr ⟨fun _ hz ↦ hz,
              hzf.ordNameBase_mem (hVsub _ hPβV) (hVsub _ hQβV)⟩))
        have hSEq := (hasOrdNameSpace_rankSlice_iff hM hωθ hθ hQβV hSV hBaseV).mp hS
        have hcEq := (hasCheckName_rankSlice_iff hM hωθ hθ hQβV).mp hc
        have hforM := (hasForcesMem_rankSlice_iff hM hωθ hθ hPβV hleβV hσV hcV).mp hfor
        exact ⟨Pβ, hVsub _ hPβV, leβ, hVsub _ hleβV, Qβ, hVsub _ hQβV,
          leDotβ, hVsub _ hleDβV, hst,
          ⟨S, hVsub _ hSV,
            (hasOrdNameSpace_iff_eq hzf (hVsub _ hPβV) (hVsub _ hQβV) (hVsub _ hSV)).mpr hSEq,
            hσS⟩,
          ∅, hrud.empty_mem, rfl, c, hVsub _ hcV,
          (hasCheckName_iff_eq hzf (hVsub _ hQβV)).mpr hcEq,
          (hasForcesMem_iff_forcesMem hzf (hVsub _ hPβV) (hVsub _ hleβV)
            (hVsub _ hσV) (hVsub _ hcV)).mpr hforM⟩
    · intro w hwV
      rw [hPosM.2 w (hVsub w hwV)]
      constructor
      · rintro ⟨q, hq, p, hp, rfl, hord⟩
        have hqV : q ∈ V := hVtr Pα hPαV hq
        have hpV : p ∈ V := hVtr Pα hPαV hp
        refine ⟨q, hq, p, hp, rfl, fun β hβV τ hτV hβτ ↦ ?_⟩
        obtain ⟨σ, _, hβσ, Pβ, hPβM, leβ, hleβM, Qβ, hQβM, leDotβ, hleDβM, hst,
          qβ, _, hqβ, _, _, rfl, pr, _, hpr, hfor⟩ :=
            hord β (hVsub _ hβV) τ (hVsub _ hτV) hβτ
        have hσV : σ ∈ V := pfa_pairR_mem hVtc (hVtr q hqV hβσ)
        have hβκ : β ∈ κ.toZFSet := hαsubκ (isStageAt_zfRestrict_iff.mp hst).2
        obtain ⟨hstF, _⟩ := isStageAt_zfRestrict_iff.mp hst
        obtain ⟨hPβK, hleβK, hQβK, hleDβK⟩ := hRankLt β hβκ
        rw [csPoset_of_isStageAt hF.1 hstF] at hPβK
        rw [csLe_of_isStageAt hF.1 hstF] at hleβK
        rw [csStageQ_of_isStageAt hF.1 hstF] at hQβK
        rw [csStageLe_of_isStageAt hF.1 hstF] at hleDβK
        have hPβV := hsubV hPβK; have hleβV := hsubV hleβK
        have hQβV := hsubV hQβK; have hleDβV := hsubV hleDβK
        have hqβV : qβ ∈ V := hqβ ▸ mem_rankSlice_of_subset
          (hzf.zfRestrict_mem (hVsub _ hqV) (hVsub _ hβV)) zfRestrict_subset hqV
        have hprV : pr ∈ V := hpr ▸ pairName_mem_rankSlice_of_card hzf hωθ hθ heV hσV hτV
        have hforM := (hasForcesMem_iff_forcesMem hzf hPβM hleβM
          (hVsub _ hprV) hleDβM).mp hfor
        exact ⟨σ, hσV, hβσ, Pβ, hPβV, leβ, hleβV, Qβ, hQβV, leDotβ, hleDβV, hst,
          qβ, hqβV, hqβ, ∅, heV, rfl, pr, hprV, hpr,
          (hasForcesMem_rankSlice_iff hM hωθ hθ hPβV hleβV hprV hleDβV).mpr hforM⟩
      · rintro ⟨q, hq, p, hp, rfl, hord⟩
        have hpV : p ∈ V := hVtr Pα hPαV hp
        refine ⟨q, hq, p, hp, rfl, fun β _ τ _ hβτ ↦ ?_⟩
        have hβV := pfa_pairL_mem hVtc (hVtr p hpV hβτ)
        have hτV := pfa_pairR_mem hVtc (hVtr p hpV hβτ)
        obtain ⟨σ, hσV, hβσ, Pβ, hPβV, leβ, hleβV, Qβ, hQβV, leDotβ, hleDβV, hst,
          qβ, hqβV, hqβ, _, _, rfl, pr, hprV, hpr, hfor⟩ := hord β hβV τ hτV hβτ
        have hforM := (hasForcesMem_rankSlice_iff hM hωθ hθ hPβV hleβV hprV hleDβV).mp hfor
        exact ⟨σ, hVsub _ hσV, hβσ, Pβ, hVsub _ hPβV, leβ, hVsub _ hleβV,
          Qβ, hVsub _ hQβV, leDotβ, hVsub _ hleDβV, hst,
          qβ, hVsub _ hqβV, hqβ, ∅, hrud.empty_mem, rfl, pr, hVsub _ hprV, hpr,
          (hasForcesMem_iff_forcesMem hzf (hVsub _ hPβV) (hVsub _ hleβV)
            (hVsub _ hprV) (hVsub _ hleDβV)).mpr hforM⟩
  · -- Stage branch (0 / successor / limit)
    rcases hcase with ⟨hα0, ht⟩ | ⟨β, hβα, hαsucc, hsucc⟩ | ⟨h0α, hlimα, hlim⟩
    · exact .inl ⟨hα0, (hasTrivStage_rankSlice_iff hM hωθ hθ).mpr
        ((hasTrivStage_iff_eq_of_isZFModel hzf).mp ht)⟩
    · right; left
      have hακ : α ∈ κ.toZFSet := by
        rcases ZFSet.mem_insert_iff.mp hαd with rfl | h
        · obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβα
          have hlimκ := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
          have hlt : δ + 1 < κ := by
            simpa [Order.succ_eq_add_one] using hlimκ.succ_lt hδκ
          have hmem : (δ + 1).toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
          rw [Ordinal.toZFSet_add_one, ← hαsucc] at hmem
          exact (ZFSet.mem_irrefl κ.toZFSet hmem).elim
        · exact h
      have hstF : IsStageAt F α Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
      obtain ⟨hPαK, hleαK, hQαK, hleDαK⟩ := hRankLt α hακ
      rw [csPoset_of_isStageAt hF.1 hstF] at hPαK
      rw [csLe_of_isStageAt hF.1 hstF] at hleαK
      rw [csStageQ_of_isStageAt hF.1 hstF] at hQαK
      rw [csStageLe_of_isStageAt hF.1 hstF] at hleDαK
      have hβκ : β ∈ κ.toZFSet := (ZFSet.isOrdinal_toZFSet κ).isTransitive α hακ hβα
      obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβκ
      have hδord := ZFSet.isOrdinal_toZFSet δ
      have hδM := hzf.ord_mem_of_lt hδκ hκ.2.1.1
      have hδK : δ.toZFSet ∈ rankSlice M κ := ord_mem_rankSlice hδM hδκ
      obtain ⟨u, _, rfl, μ, _, hμEq, K, hKM, hK, enum, henumM, henum, hQ, hleD⟩ := hsucc
      have hμ' : μ = colSliceSet om1 δ.toZFSet :=
        hμEq.trans (colSliceSet_eq_succIter hom1 hδord).symm
      subst hμ'
      have hμM := colSliceSet_mem_of_isOrdinal hzf hom1 hδord (mem_rankSlice_iff.mp hom1V).2 hδM
      have hKEq : K = nameSlice M Pα (colSliceOrd om1 δ.toZFSet) :=
        (hasNameSlice_iff_eq hzf hPαM hμM).mp hK
      subst hKEq
      have hcolLt := colSliceOrd_lt_kappa hzf hκ hom1V hδK hom1 hδord
      have hKV := hsubV (hM.nameSlice_mem_rankSlice_of_isModelSupercompact hκ hPαK hcolLt)
      have henumEq : enum = csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet)) :=
        (hasCSColEnum_iff_eq htr hEM henumM
          (fun _ hw ↦ htr.mem_of_mem (hzf.csColEnum_mem hEM hKM) hw)).mp henum
      subst henumEq
      have hQEq : Qα = csColQ E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet)) :=
        (hasCSColQ_iff_eq htr hEM hQαM
          (fun _ hξ ↦ htr.mem_of_mem (hzf.csColQ_mem hEM hKM) hξ)).mp hQ
      have henumPf : ZFSet.IsZFPartialFunc
          (csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet))) :=
        csColEnum_isZFPartialFunc hEpf hEord
      have hleDEq : leDotα = forcedCollapseLe M Pα leα om1 δ.toZFSet Qα
          (csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet))) :=
        (isClassForcedCollapseLe_iff_eq hzf hPαM hleαM (mem_rankSlice_iff.mp hom1V).2
          hδM hQαM hleDotαM hom1 hδord henumPf).mp hleD
      obtain ⟨hQV', henumV', _⟩ := hM.csCol_mem_rankSlice_of_isModelSupercompact hκ hEM hEBij
        (hM.nameSlice_mem_rankSlice_of_isModelSupercompact hκ hPαK hcolLt)
      have huV := hsubV (union_mem_rankSlice hzf hom1V hδK)
      have hμV : colSliceSet om1 δ.toZFSet ∈ V := by
        rw [colSliceSet_eq_succIter hom1 hδord]
        exact hsubV (succIter_mem_rankSlice_of_card hzf hκ.1 hκ.2.1
          (union_mem_rankSlice hzf hom1V hδK) 8)
      refine ⟨δ.toZFSet, hβα, hαsucc, om1 ∪ δ.toZFSet, huV, rfl,
        colSliceSet om1 δ.toZFSet, hμV, colSliceSet_eq_succIter hom1 hδord,
        nameSlice M Pα (colSliceOrd om1 δ.toZFSet), hKV,
        (hasNameSlice_rankSlice_iff hM hωθ hθ hPαV hμV hKV).mpr rfl,
        csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet)), hsubV henumV',
        (hasCSColEnum_iff_eq hVtc hEθ (hsubV henumV')
          (fun _ hw ↦ hVtr _ (hsubV henumV') hw)).mpr rfl,
        (hasCSColQ_iff_eq hVtc hEθ hQαV
          (fun _ hξ ↦ hVtr _ (hsubV hQV') hξ)).mpr hQEq,
        (isClassForcedCollapseLe_rankSlice_iff hM hωθ hθ hPαV hleαV (hsubV hom1V) (hsubV hδK)
          hQαV hleDotαV hKV hom1 hδord henumPf).mpr hleDEq⟩
    · right; right
      refine ⟨h0α, hlimα, ?_⟩
      -- Equivalence of `IsClassForcedProper` for any `(Q', leDot')` booked at `α` by `ℓ`
      have hFPiff : ∀ Q' leDot', ZFSet.pair α (ZFSet.pair Q' leDot') ∈ ℓ →
          (IsClassForcedProper (setClass V) Pα leα Q' leDot' ↔
            IsClassForcedProper M Pα leα Q' leDot') := fun Q' leDot' hmem ↦ by
        have hακ : α ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (hℓFunc.1 hmem)).1
        have hpairK : ZFSet.pair Q' leDot' ∈ rankSlice M κ :=
          (ZFSet.pair_mem_prod.mp (hℓFunc.1 hmem)).2
        have hKtc := setClass_isTransitiveClass (rankSlice_isTransitive htr κ)
        have hQ'K : Q' ∈ rankSlice M κ := pfa_pairL_mem hKtc hpairK
        have hle'K : leDot' ∈ rankSlice M κ := pfa_pairR_mem hKtc hpairK
        have hQ'V := hsubV hQ'K; have hle'V := hsubV hle'K
        by_cases hQ'ord : Q'.IsOrdinal
        · have hstF : IsStageAt F α Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
          obtain ⟨hPαK, _, _, _⟩ := hRankLt α hακ
          rw [csPoset_of_isStageAt hF.1 hstF] at hPαK
          have hpsLt : properSliceOrd Q' < κ := by
            have hpsV : properSliceSet Q' ∈ rankSlice M κ := by
              rw [properSliceSet_eq_succIter hQ'ord]
              exact succIter_mem_rankSlice_of_card hzf hκ.1 hκ.2.1
                (union_mem_rankSlice hzf hQ'K (ord_mem_rankSlice hzf.pfa_omega0_mem hκ.1)) 10
            have hrk := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpsV).1
            change ((properSliceOrd Q').toZFSet).rank < κ at hrk
            rw [Ordinal.rank_toZFSet] at hrk
            exact hrk
          have hKV : nameSlice M Pα (properSliceOrd Q') ∈ V :=
            hsubV (hM.nameSlice_mem_rankSlice_of_isModelSupercompact hκ hPαK hpsLt)
          rw [isClassForcedProper_rankSlice_iff hM hωθ hθ hPαV hleαV hQ'V hle'V hKV,
            isClassForcedProper_iff_isForcedProper hzf hPαM hleαM (hVsub _ hQ'V) (hVsub _ hle'V)]
        · exact ⟨fun h ↦ (hQ'ord h.1).elim, fun h ↦ (hQ'ord h.1).elim⟩
      rcases hlim with ⟨hmem, hfp⟩ | ⟨hnone, ht⟩
      · exact .inl ⟨hmem, (hFPiff Qα leDotα hmem).mpr hfp⟩
      · refine .inr ⟨fun ⟨Q', hQ'V, leDot', hle'V, hmem, hfp⟩ ↦
          hnone ⟨Q', hVsub _ hQ'V, leDot', hVsub _ hle'V, hmem, (hFPiff Q' leDot' hmem).mp hfp⟩,
          (hasTrivStage_rankSlice_iff hM hωθ hθ).mpr
            ((hasTrivStage_iff_eq_of_isZFModel hzf).mp ht)⟩

end RankSliceAbsoluteness

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section UltrapowerTransfer

/-- Under any supercompact ultrapower embedding `j : rankSlice M θ → uc.N`, the image `j(F)`
satisfies `IsClassCSIter` inside `setClass uc.N`. -/
theorem UltCollapse.isClassCSIter_jApp {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {om1 E ℓ F : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hℓθ : ℓ ∈ rankSlice M θ) (hFθ : F ∈ rankSlice M θ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    IsClassCSIter (setClass uc.N) om1 (uc.jApp E) (uc.jApp ℓ)
      (uc.jApp κ.toZFSet) (uc.jApp F) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hsubV : rankSlice M κ ⊆ rankSlice M θ := rankSlice_subset_of_le hκθ.le
  have hκV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hom1Eq : uc.jApp om1 = om1 :=
    uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU (hzf.pfa_rSlice_mem hθ.1)
      (rankSlice_isTransitive htr θ) hom1V (hsubV hom1V)
  have hFR := hF.to_rankSlice hM hκ hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hFθ
  have hJ := (uc.elementary_rankSlice hM hU hωθ hθ uDef_isClassCSIter
    ![⟨om1, hsubV hom1V⟩, ⟨E, hEθ⟩, ⟨ℓ, hℓθ⟩, ⟨κ.toZFSet, hκV⟩, ⟨F, hFθ⟩]).mp hFR
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hom1Eq] using hJ

/-- The initial segment `(j(F)) ↾ κ` of the transferred iteration equals `F ↾ κ`. -/
theorem UltCollapse.jApp_csIter_restrict_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {om1 E ℓ F : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hFθ : F ∈ rankSlice M θ) (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    ZFSet.zfRestrict (uc.jApp F) κ.toZFSet = ZFSet.zfRestrict F κ.toZFSet := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hVθM := hzf.pfa_rSlice_mem hθ.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hempθ := empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  have hκV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hVκV : rankSlice M κ ∈ rankSlice M θ := by
    have hrk : (rankSlice M κ).rank ≤ κ := ZFSet.subset_vonNeumann.mp fun x hx ↦
      (mem_rankSlice_iff.mp hx).1
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt hκθ),
      hzf.pfa_rSlice_mem hκ.2.1.1⟩
  let φ := ZFSet.zfRestrict F κ.toZFSet
  have hφFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) φ :=
    hF.restrict_kappa_isFunc hM hκ hom1V (mem_rankSlice_iff.mp hEθ).2
      (mem_rankSlice_iff.mp hFθ).2 hom1 hEBij hℓFunc
  have hφθ : φ ∈ rankSlice M θ :=
    mem_rankSlice_of_subset (hzf.zfRestrict_mem (mem_rankSlice_iff.mp hFθ).2 hκ.2.1.1)
      zfRestrict_subset hFθ
  have hjφRes : ZFSet.zfRestrict (uc.jApp φ) κ.toZFSet = φ :=
    uc.jApp_restrict_kappa_eq hM hκ hU hVθM hVθtr hempθ hκV hVκV hφθ hφFunc
  have hjφEq : uc.jApp φ = ZFSet.zfRestrict (uc.jApp F) (uc.jApp κ.toZFSet) := by
    have h1 := (uc.elementary_rankSlice hM hU hωθ hθ uDef_isRestrict
      ![⟨F, hFθ⟩, ⟨κ.toZFSet, hκV⟩, ⟨φ, hφθ⟩]).mp rfl
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h1
  have hκMem : κ.toZFSet ∈ uc.jApp κ.toZFSet :=
    uc.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκV
  have hjκOrd : (uc.jApp κ.toZFSet).IsOrdinal :=
    uc.jApp_isOrdinal hM hU hVθM hVθtr hempθ hκV (ZFSet.isOrdinal_toZFSet κ)
  have hκSub : κ.toZFSet ⊆ uc.jApp κ.toZFSet := fun _ hz ↦ hjκOrd.isTransitive _ hκMem hz
  change ZFSet.zfRestrict (uc.jApp F) κ.toZFSet = φ
  rw [← hjφRes, hjφEq, zfRestrict_zfRestrict hκSub]

/-- At stage `κ`, the transferred iteration `j(F)` has the exact same forcing poset
`(csPoset F κ, csLe F κ)` as `F`. -/
theorem UltCollapse.jApp_csPoset_kappa_eq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {om1 E ℓ F : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hℓθ : ℓ ∈ rankSlice M θ) (hFθ : F ∈ rankSlice M θ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    csPoset (uc.jApp F) κ.toZFSet = csPoset F κ.toZFSet ∧
    csLe (uc.jApp F) κ.toZFSet = csLe F κ.toZFSet := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hVθM := hzf.pfa_rSlice_mem hθ.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hsubV : rankSlice M κ ⊆ rankSlice M θ := rankSlice_subset_of_le hκθ.le
  have hκV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hNsub : ∀ z ∈ uc.N, z ∈ M := fun _ hz ↦ htr.mem_of_mem uc.hNM hz
  have hVκsubN : ∀ x ∈ rankSlice M κ, x ∈ uc.N := fun x hx ↦ by
    rw [← uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr hx (hsubV hx)]
    exact uc.jApp_mem_N (hsubV hx)
  have hJF := uc.isClassCSIter_jApp hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF
  have hRes := uc.jApp_csIter_restrict_kappa hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hFθ hF
  have hκMem : κ.toZFSet ∈ uc.jApp κ.toZFSet :=
    uc.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκV
  have hκA : κ.toZFSet ∈ insert (uc.jApp κ.toZFSet) (uc.jApp κ.toZFSet) :=
    ZFSet.mem_insert_iff.mpr (.inr hκMem)
  have hPosN := hJF.hasCSPoset_at hκA
  rw [hRes] at hPosN
  obtain ⟨hP'N, hle'N, _, _⟩ := hJF.stage_mem hκA
  have hEM := (mem_rankSlice_iff.mp hEθ).2
  have hFM := (mem_rankSlice_iff.mp hFθ).2
  have hPκsubK : csPoset F κ.toZFSet ⊆ rankSlice M κ :=
    hF.csPoset_kappa_subset_rankSlice hM hκ hom1V hEM hFM hom1 hEBij hℓFunc
  have hκSelf : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert κ.toZFSet κ.toZFSet
  have hRankLt : ∀ β ∈ κ.toZFSet,
      csPoset F β ∈ rankSlice M κ ∧ csLe F β ∈ rankSlice M κ ∧
      csStageQ F β ∈ rankSlice M κ ∧ csStageLe F β ∈ rankSlice M κ := fun β hβ ↦ by
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    obtain ⟨h1, h2, h3, h4, _, _⟩ :=
      hF.mem_rankSlice_of_isModelSupercompact hM hκ hom1V hEM hFM hom1 hEBij hℓFunc δ hδκ
    exact ⟨h1, h2, h3, h4⟩
  have hSpaceEq : ∀ β ∈ κ.toZFSet,
      ordNameSpace (setClass uc.N) (csPoset F β) (csStageQ F β) =
      ordNameSpace M (csPoset F β) (csStageQ F β) := fun β hβ ↦ by
    obtain ⟨hPβK, _, hQβK, _⟩ := hRankLt β hβ
    have hSK := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPβK hQβK
    ext x
    rw [mem_ordNameSpace_iff, mem_ordNameSpace_iff, mem_setClass_iff]
    exact ⟨fun ⟨hsub, hxN⟩ ↦ ⟨hsub, hNsub x hxN⟩,
      fun ⟨hsub, hxM⟩ ↦ ⟨hsub, hVκsubN x (rankSlice_isTransitive htr κ _ hSK
        (mem_ordNameSpace_iff.mpr ⟨hsub, hxM⟩))⟩⟩
  have hPeq : csPoset (uc.jApp F) κ.toZFSet = csPoset F κ.toZFSet := by
    ext p
    constructor
    · intro hp'
      have hpN : p ∈ uc.N := uc.hNtr _ hP'N hp'
      obtain ⟨hpf, ⟨d, _, rfl, hsub, hcnt⟩, hcoord⟩ := (hPosN.1 p hpN).mp hp'
      refine (hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκSelf).mpr
        ⟨hNsub p hpN, hpf, hsub, ?_, fun β σ hβσ ↦ ?_⟩
      · obtain ⟨_, om, _, rfl, f, hfN, hfInj⟩ := hcnt
        exact ⟨hzf.zfDom_mem (hNsub p hpN), f, hNsub f hfN, hfInj⟩
      · have hβN := pfa_pairL_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβσ)
        have hσN := pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβσ)
        obtain ⟨Pβ, hPβN, leβ, hleβN, Qβ, hQβN, leDotβ, _, hst,
          ⟨S, hSN, hS, hσS⟩, _, _, rfl, c, hcN, hc, hfor⟩ := hcoord β hβN σ hσN hβσ
        obtain ⟨hstF, hβκ⟩ := isStageAt_zfRestrict_iff.mp hst
        have hEqP := csPoset_of_isStageAt hF.1 hstF
        have hEqle := csLe_of_isStageAt hF.1 hstF
        have hEqQ := csStageQ_of_isStageAt hF.1 hstF
        subst hEqP; subst hEqle; subst hEqQ
        obtain ⟨hPβK, _, hQβK, _⟩ := hRankLt β hβκ
        have hSK := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPβK hQβK
        have hBaseN : ordNameBase (csPoset F β) (csStageQ F β) ∈ uc.N :=
          hVκsubN _ (rankSlice_isTransitive htr κ _ hSK
            (mem_ordNameSpace_iff.mpr ⟨fun _ hz ↦ hz,
              hzf.ordNameBase_mem (hNsub _ hPβN) (hNsub _ hQβN)⟩))
        have hSEq := (uc.hasOrdNameSpace_N_iff hM hU hωθ hθ hQβN hSN hBaseN).mp hS
        rw [hSpaceEq β hβκ] at hSEq
        have hcEq := ((uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hQβN).2 c).mp hc
        have hforM := (uc.hasForcesMem_N_iff hM hU hωθ hθ hPβN hleβN hσN hcN).mp hfor
        exact ⟨hβκ, hSEq ▸ hσS, hcEq ▸ hforM⟩
    · intro hp
      have hpK : p ∈ rankSlice M κ := hPκsubK hp
      have hpN : p ∈ uc.N := hVκsubN p hpK
      obtain ⟨_, hpf, hsub, hcnt, hcoord⟩ :=
        (hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκSelf).mp hp
      refine (hPosN.1 p hpN).mpr ⟨hpf, ?_, fun β _ σ _ hβσ ↦ ?_⟩
      · have hdK : ZFSet.pfaDm p ∈ rankSlice M κ := zfDom_mem_rankSlice hzf hpK
        have hcntK := (isClassCountable_rankSlice_iff hzf hκ.1 hκ.2.1 hdK).mpr hcnt
        obtain ⟨_, om, homK, rfl, f, hfK, hfInj⟩ := hcntK
        exact ⟨ZFSet.pfaDm p, hVκsubN _ hdK, rfl, hsub,
          hVκsubN _ hdK, Ordinal.omega0.toZFSet, hVκsubN _ homK, rfl, f, hVκsubN _ hfK, hfInj⟩
      · obtain ⟨hβκ, hσS, hfor⟩ := hcoord β σ hβσ
        obtain ⟨hPβK, hleβK, hQβK, hleDβK⟩ := hRankLt β hβκ
        have hPβN := hVκsubN _ hPβK; have hleβN := hVκsubN _ hleβK
        have hQβN := hVκsubN _ hQβK; have hleDβN := hVκsubN _ hleDβK
        have hσN : σ ∈ uc.N :=
          pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβσ)
        have hSK := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPβK hQβK
        have hSN := hVκsubN _ hSK
        have hBaseN : ordNameBase (csPoset F β) (csStageQ F β) ∈ uc.N :=
          hVκsubN _ (rankSlice_isTransitive htr κ _ hSK
            (mem_ordNameSpace_iff.mpr ⟨fun _ hz ↦ hz,
              hzf.ordNameBase_mem (hNsub _ hPβN) (hNsub _ hQβN)⟩))
        have heN : (∅ : ZFSet.{u}) ∈ uc.N :=
          hVκsubN ∅ (empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hκ.1))
        obtain ⟨hcN, hcIff⟩ := uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ hQβN
        refine ⟨csPoset F β, hPβN, csLe F β, hleβN, csStageQ F β, hQβN,
          csStageLe F β, hleDβN,
          isStageAt_zfRestrict_iff.mpr
            ⟨hF.isStageAt_self (ZFSet.mem_insert_iff.mpr (.inr hβκ)), hβκ⟩,
          ⟨ordNameSpace M (csPoset F β) (csStageQ F β), hSN,
            (uc.hasOrdNameSpace_N_iff hM hU hωθ hθ hQβN hSN hBaseN).mpr (hSpaceEq β hβκ).symm,
            hσS⟩,
          ∅, heN, rfl, ZFSet.checkName ∅ (csStageQ F β), hcN, (hcIff _).mpr rfl,
          (uc.hasForcesMem_N_iff hM hU hωθ hθ hPβN hleβN hσN hcN).mpr hfor⟩
  refine ⟨hPeq, ?_⟩
  ext w
  constructor
  · intro hw'
    have hwN : w ∈ uc.N := uc.hNtr _ hle'N hw'
    obtain ⟨q, hq', p, hp', rfl, hord⟩ := (hPosN.2 w hwN).mp hw'
    rw [hPeq] at hq' hp'
    refine (hF.pair_mem_csLe_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκSelf).mpr
      ⟨hq', hp', fun β τ hβτ ↦ ?_⟩
    have hpN : p ∈ uc.N := hVκsubN p (hPκsubK hp')
    have hβN := pfa_pairL_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβτ)
    have hτN := pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβτ)
    obtain ⟨σ, _, hβσ, Pβ, hPβN, leβ, hleβN, Qβ, _, leDotβ, hleDβN, hst,
      qβ, _, hqβ, _, _, rfl, pr, hprN, hpr, hfor⟩ := hord β hβN τ hτN hβτ
    obtain ⟨hstF, _⟩ := isStageAt_zfRestrict_iff.mp hst
    have hEqP := csPoset_of_isStageAt hF.1 hstF
    have hEqle := csLe_of_isStageAt hF.1 hstF
    have hEqleD := csStageLe_of_isStageAt hF.1 hstF
    subst hEqP; subst hEqle; subst hEqleD
    have hforM := (uc.hasForcesMem_N_iff hM hU hωθ hθ hPβN hleβN hprN hleDβN).mp hfor
    exact ⟨σ, hβσ, hqβ ▸ hpr ▸ hforM⟩
  · intro hw
    obtain ⟨q, _, p, _, hwEq, _⟩ :=
      ((hF.hasCSPoset_at hκSelf).2 w (htr.mem_of_mem (hF.stage_mem hκSelf).2.1 hw)).mp hw
    subst hwEq
    obtain ⟨hq, hp, hord⟩ :=
      (hF.pair_mem_csLe_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκSelf).mp hw
    have hqK := hPκsubK hq; have hpK := hPκsubK hp
    have hwN := hVκsubN _ (pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 hqK hpK)
    refine (hPosN.2 _ hwN).mpr ⟨q, hPeq ▸ hq, p, hPeq ▸ hp, rfl, fun β _ τ _ hβτ ↦ ?_⟩
    obtain ⟨σ, hβσ, hfor⟩ := hord β τ hβτ
    have hβκ : β ∈ κ.toZFSet :=
      ((hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκSelf).mp hp).2.2.1
        (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hβτ⟩)
    obtain ⟨hPβK, hleβK, hQβK, hleDβK⟩ := hRankLt β hβκ
    have hKtc := setClass_isTransitiveClass (rankSlice_isTransitive htr κ)
    have hσK : σ ∈ rankSlice M κ := pfa_pairR_mem hKtc (rankSlice_isTransitive htr κ _ hqK hβσ)
    have hτK : τ ∈ rankSlice M κ := pfa_pairR_mem hKtc (rankSlice_isTransitive htr κ _ hpK hβτ)
    have heK : (∅ : ZFSet.{u}) ∈ rankSlice M κ :=
      empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hκ.1)
    have hqβK : ZFSet.zfRestrict q β ∈ rankSlice M κ :=
      mem_rankSlice_of_subset
        (hzf.zfRestrict_mem (mem_rankSlice_iff.mp hqK).2 (htr.mem_of_mem hκ.2.1.1 hβκ))
        zfRestrict_subset hqK
    have hprK : ZFSet.pfaPairN ∅ σ τ ∈ rankSlice M κ :=
      pairName_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 heK hσK hτK
    exact ⟨σ, hVκsubN _ hσK, hβσ, csPoset F β, hVκsubN _ hPβK, csLe F β, hVκsubN _ hleβK,
      csStageQ F β, hVκsubN _ hQβK, csStageLe F β, hVκsubN _ hleDβK,
      isStageAt_zfRestrict_iff.mpr
        ⟨hF.isStageAt_self (ZFSet.mem_insert_iff.mpr (.inr hβκ)), hβκ⟩,
      ZFSet.zfRestrict q β, hVκsubN _ hqβK, rfl, ∅, hVκsubN _ heK, rfl,
      ZFSet.pfaPairN ∅ σ τ, hVκsubN _ hprK, rfl,
      (uc.hasForcesMem_N_iff hM hU hωθ hθ (hVκsubN _ hPβK) (hVκsubN _ hleβK)
        (hVκsubN _ hprK) (hVκsubN _ hleDβK)).mpr hfor⟩

/-- If `j(ℓ)` books `(Q, leDot)` at stage `κ` and `(Q, leDot)` is forced proper over `uc.N`,
then stage `κ` of the transferred iteration `j(F)` has iterand `(Q, leDot)`. -/
theorem UltCollapse.jApp_csStage_kappa_eq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hκ : M.IsModelSupercompact κ) (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκθ : κ < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {om1 E ℓ F Q leDot : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hEθ : E ∈ rankSlice M θ) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hℓθ : ℓ ∈ rankSlice M θ) (hFθ : F ∈ rankSlice M θ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F)
    (hℓHit : ZFSet.pair κ.toZFSet (ZFSet.pair Q leDot) ∈ uc.jApp ℓ)
    (hFPN : IsClassForcedProper (setClass uc.N)
      (csPoset F κ.toZFSet) (csLe F κ.toZFSet) Q leDot) :
    csStageQ (uc.jApp F) κ.toZFSet = Q ∧ csStageLe (uc.jApp F) κ.toZFSet = leDot := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hVθM := hzf.pfa_rSlice_mem hθ.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hempθ := empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  have hκV : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 hκθ
  have hVκV : rankSlice M κ ∈ rankSlice M θ := by
    have hrk : (rankSlice M κ).rank ≤ κ := ZFSet.subset_vonNeumann.mp fun x hx ↦
      (mem_rankSlice_iff.mp hx).1
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hrk.trans_lt hκθ),
      hzf.pfa_rSlice_mem hκ.2.1.1⟩
  have hJF := uc.isClassCSIter_jApp hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF
  obtain ⟨hPeq, hleeq⟩ :=
    uc.jApp_csPoset_kappa_eq hM hκ hU hκθ hθ hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF
  have hκMem : κ.toZFSet ∈ uc.jApp κ.toZFSet :=
    uc.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκV
  have hκA : κ.toZFSet ∈ insert (uc.jApp κ.toZFSet) (uc.jApp κ.toZFSet) :=
    ZFSet.mem_insert_iff.mpr (.inr hκMem)
  obtain ⟨hpair, P', _, le', _, Q', _, leD', _, hy, _, hcase⟩ := hJF.step_at hκA
  have hst : IsStageAt (uc.jApp F) κ.toZFSet P' le' Q' leD' := isStageAt_iff.mpr (hy ▸ hpair)
  have hP'eq : P' = csPoset F κ.toZFSet :=
    (csPoset_of_isStageAt hJF.1 hst).symm.trans hPeq
  have hle'eq : le' = csLe F κ.toZFSet :=
    (csLe_of_isStageAt hJF.1 hst).symm.trans hleeq
  have hQ'eq : csStageQ (uc.jApp F) κ.toZFSet = Q' := csStageQ_of_isStageAt hJF.1 hst
  have hleD'eq : csStageLe (uc.jApp F) κ.toZFSet = leD' := csStageLe_of_isStageAt hJF.1 hst
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hκ.1)
  have hjℓFunc := uc.jApp_isFunc hM hU hVθM hVθtr hempθ hκV hVκV hℓθ hℓFunc
  rcases hcase with ⟨h0, _⟩ | ⟨β, hβκ, hsucc, _⟩ | ⟨_, _, hlim⟩
  · exact (ZFSet.notMem_empty ∅ (h0 ▸ h0κ)).elim
  · obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβκ
    have hlimκ := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
    have hlt : δ + 1 < κ := by
      simpa [Order.succ_eq_add_one] using hlimκ.succ_lt hδκ
    have hmem : (δ + 1).toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
    rw [Ordinal.toZFSet_add_one, ← hsucc] at hmem
    exact (ZFSet.mem_irrefl κ.toZFSet hmem).elim
  · rcases hlim with ⟨hmem, _⟩ | ⟨hnone, _⟩
    · have hEq := hjℓFunc.isZFPartialFunc.2 κ.toZFSet _ _ hmem hℓHit
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hQ'eq, hleD'eq⟩
    · have hNtc := setClass_isTransitiveClass uc.hNtr
      have hvN := pfa_pairR_mem hNtc (uc.hNtr _ (uc.jApp_mem_N hℓθ) hℓHit)
      exact (hnone ⟨Q, pfa_pairL_mem hNtc hvN, leDot, pfa_pairR_mem hNtc hvN, hℓHit,
        hP'eq.symm ▸ hle'eq.symm ▸ hFPN⟩).elim

end UltrapowerTransfer

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

section ChainCondition

/-- The length-`κ` countable-support iteration `csPoset F κ` satisfies the `κ`-chain condition
in `M` whenever `κ` is `M`-supercompact. -/
theorem IsClassCSIter.hasModelChainCondition {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {om1 E ℓ F : ZFSet.{u}} (hom1V : om1 ∈ rankSlice M κ) (hom1 : om1.IsOrdinal)
    (hEM : E ∈ M) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓM : ℓ ∈ M) (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    M.HasModelChainCondition (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hEpf : ZFSet.IsZFPartialFunc E := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
    exact ZFSet.isOrdinal_toZFSet γ
  have hPos := hF.isZFForcingPoset_and_isNamePoset hM (mem_rankSlice_iff.mp hom1V).2
    hEM hFM hom1 (ZFSet.isOrdinal_toZFSet κ) hEpf hEord
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert κ.toZFSet κ.toZFSet
  obtain ⟨hPκM, hleκM, _, _⟩ := hF.stage_mem hκA
  refine ⟨(hPos κ.toZFSet hκA).1, hPκM, hleκM, hrud.empty_mem, hκ.2.1, ?_⟩
  intro A hAM hAsub hAnti
  by_contra hno
  -- `A` has `M`-cardinality `≥ κ`, giving an injection `f : κ → A` in `M`.
  have hcardGe : κ ≤ M.modelCard A := by
    by_contra hlt
    have hlt' : M.modelCard A < κ := lt_of_not_ge hlt
    have hAcard := hM.isInnerModelCardinal_modelCard hAM
    have hAeq : M.modelCard (M.modelCard A).toZFSet = M.modelCard A :=
      hM.modelCard_toZFSet_of_isInnerModelCardinal hAcard
    obtain ⟨e, heM, heInj⟩ :=
      (hM.modelCard_le_iff_exists_injection hAM hAcard.1).mp hAeq.ge
    exact hno ⟨M.modelCard A, hlt', e, heM, heInj⟩
  have hκcard : M.modelCard κ.toZFSet = κ :=
    hM.modelCard_toZFSet_of_isInnerModelCardinal hκ.2.1
  obtain ⟨f, hfM, hfInj⟩ :=
    (hM.modelCard_le_iff_exists_injection hκ.2.1.1 hAM).mp (hκcard.le.trans hcardGe)
  have hfFuncP : ZFSet.IsFunc κ.toZFSet (csPoset F κ.toZFSet) f :=
    ⟨fun w hw ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfInj.1.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hAsub hb⟩,
      hfInj.1.2⟩
  -- Pick a `(κ, κ)`-supercompact measure and a cardinal `θ > κ` capturing all parameters.
  obtain ⟨Psub, U, hU⟩ := hκ.exists_measure le_rfl hκ.2.1
  let big : ZFSet.{u} := {E, ℓ, F, f, A, csPoset F κ.toZFSet, κ.toZFSet}
  have hbigM : big ∈ M := hrud.insert_mem hEM (hrud.insert_mem hℓM (hrud.insert_mem hFM
    (hrud.insert_mem hfM (hrud.insert_mem hAM (hrud.insert_mem hPκM
      (hrud.singleton_mem hκ.2.1.1))))))
  let μ := max κ big.rank
  have hμM : μ.toZFSet ∈ M := by
    dsimp only [μ]
    rcases le_total κ big.rank with h | h
    · rw [max_eq_right h]; exact hzf.pfa_rank_mem hbigM
    · rw [max_eq_left h]; exact hκ.2.1.1
  obtain ⟨hμlt, hθCard, _⟩ := hzf.pfa_ordSucc_spec hμM
  let θ := M.innerModelOrdSucc μ
  have hκθ : κ < θ := (le_max_left _ _).trans_lt hμlt
  have hωθ : Ordinal.omega0 < θ := hκ.1.trans hκθ
  have hmemθ : ∀ x ∈ big, x ∈ rankSlice M θ := fun x hx ↦
    mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr
          ((ZFSet.rank_lt_of_mem hx).trans ((le_max_right _ _).trans_lt hμlt)),
        htr.mem_of_mem hbigM hx⟩
  have hEθ : E ∈ rankSlice M θ := hmemθ E (by simp [big])
  have hℓθ : ℓ ∈ rankSlice M θ := hmemθ ℓ (by simp [big])
  have hFθ : F ∈ rankSlice M θ := hmemθ F (by simp [big])
  have hfθ : f ∈ rankSlice M θ := hmemθ f (by simp [big])
  have hPκθ : csPoset F κ.toZFSet ∈ rankSlice M θ := hmemθ _ (by simp [big])
  have hκθV : κ.toZFSet ∈ rankSlice M θ := hmemθ _ (by simp [big])
  have hVθM := hzf.pfa_rSlice_mem hθCard.1
  have hVθtr := rankSlice_isTransitive htr θ
  have hempθ := empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  obtain ⟨uc⟩ := exists_ultCollapse hM
    (isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure hzf hU) hVθM hVθtr hempθ
  have hNsub : ∀ z ∈ uc.N, z ∈ M := fun _ hz ↦ htr.mem_of_mem uc.hNM hz
  have hsubV : rankSlice M κ ⊆ rankSlice M θ := rankSlice_subset_of_le hκθ.le
  -- Transfer `F` and `f` to `uc.N`, and inspect `p := (j(f))(κ)`.
  have hJF := uc.isClassCSIter_jApp hM hκ hU hκθ hθCard hom1V hom1 hEBij hEθ hℓFunc hℓθ hFθ hF
  have hRes := uc.jApp_csIter_restrict_kappa hM hκ hU hκθ hθCard hom1V hom1 hEBij hEθ hℓFunc hFθ hF
  have hjfFunc := uc.jApp_isFunc hM hU hVθM hVθtr hempθ hκθV hPκθ hfθ hfFuncP
  have hκMem : κ.toZFSet ∈ uc.jApp κ.toZFSet := uc.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκθV
  let p := ZFSet.zfApp (uc.jApp f) κ.toZFSet
  have hpMem : p ∈ uc.jApp (csPoset F κ.toZFSet) := zfApp_mem_of_isFunc hjfFunc hκMem
  have hpairJf : ZFSet.pair κ.toZFSet p ∈ uc.jApp f := pair_zfApp_mem_of_isFunc hjfFunc hκMem
  -- Identify `j(csPoset F κ) = csPoset (j(F)) (j(κ))`.
  have hStJ : IsStageAt (uc.jApp F) (uc.jApp κ.toZFSet)
      (uc.jApp (csPoset F κ.toZFSet)) (uc.jApp (csLe F κ.toZFSet))
      (uc.jApp (csStageQ F κ.toZFSet)) (uc.jApp (csStageLe F κ.toZFSet)) := by
    have hVtc := setClass_isTransitiveClass hVθtr
    have hFκ := hF.isStageAt_self hκA
    have hvθ := pfa_pairR_mem hVtc (hVθtr F hFθ hFκ)
    have h1 := (uc.elementary_rankSlice hM hU hωθ hθCard uDef_isStageAt
      ![⟨F, hFθ⟩, ⟨κ.toZFSet, hκθV⟩, ⟨csPoset F κ.toZFSet, hPκθ⟩,
        ⟨csLe F κ.toZFSet, pfa_pairR_mem hVtc (pfa_pairL_mem hVtc hvθ)⟩,
        ⟨csStageQ F κ.toZFSet, pfa_pairL_mem hVtc (pfa_pairR_mem hVtc hvθ)⟩,
        ⟨csStageLe F κ.toZFSet, pfa_pairR_mem hVtc (pfa_pairR_mem hVtc hvθ)⟩]).mp hFκ
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h1
  have hjPκEq : uc.jApp (csPoset F κ.toZFSet) = csPoset (uc.jApp F) (uc.jApp κ.toZFSet) :=
    (csPoset_of_isStageAt hJF.1 hStJ).symm
  have hpPos : p ∈ csPoset (uc.jApp F) (uc.jApp κ.toZFSet) := hjPκEq ▸ hpMem
  have hpN : p ∈ uc.N := uc.hNtr _ (uc.jApp_mem_N hPκθ) hpMem
  have hPosJκ := hJF.hasCSPoset_at (ZFSet.mem_insert (uc.jApp κ.toZFSet) (uc.jApp κ.toZFSet))
  obtain ⟨hppf, ⟨dp, hdpN, hdpEq, _, hdpCnt⟩, hpcoord⟩ := (hPosJκ.1 p hpN).mp hpPos
  -- Restrict `p` to `κ`: `r := p ↾ κ ∈ csPoset F κ ⊆ rankSlice M κ` has bounded domain `< γ < κ`.
  let r := ZFSet.zfRestrict p κ.toZFSet
  have hdpCntM : M.IsModelCountable dp := by
    obtain ⟨_, om, _, rfl, g, hgN, hgInj⟩ := hdpCnt
    exact ⟨hNsub dp hdpN, g, hNsub g hgN, hgInj⟩
  have hrM : r ∈ M := hzf.zfRestrict_mem (hNsub p hpN) hκ.2.1.1
  have hrdomSub : ZFSet.pfaDm r ⊆ κ.toZFSet := fun _ hz ↦ (ZFSet.mem_inter.mp
    (zfDom_zfRestrict ▸ hz)).2
  have hrdomCnt : M.IsModelCountable (ZFSet.pfaDm r) :=
    hzf.isModelCountable_of_subset (hzf.zfDom_mem hrM) hdpCntM
      (fun _ hz ↦ hdpEq ▸ (ZFSet.mem_inter.mp (zfDom_zfRestrict ▸ hz)).1)
  have hRankLt : ∀ β ∈ κ.toZFSet,
      csPoset F β ∈ rankSlice M κ ∧ csLe F β ∈ rankSlice M κ ∧
      csStageQ F β ∈ rankSlice M κ ∧ csStageLe F β ∈ rankSlice M κ := fun β hβ ↦ by
    obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    obtain ⟨h1, h2, h3, h4, _, _⟩ :=
      hF.mem_rankSlice_of_isModelSupercompact hM hκ hom1V hEM hFM hom1 hEBij hℓFunc δ hδκ
    exact ⟨h1, h2, h3, h4⟩
  have hrPκ : r ∈ csPoset F κ.toZFSet := by
    refine (hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκA).mpr
      ⟨hrM, zfRestrict_isZFPartialFunc hppf, hrdomSub, hrdomCnt, fun β σ hβσ ↦ ?_⟩
    obtain ⟨hβσp, hβκ⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hβσ
    have hβN := pfa_pairL_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβσp)
    have hσN := pfa_pairR_mem (setClass_isTransitiveClass uc.hNtr) (uc.hNtr p hpN hβσp)
    obtain ⟨Pβ, hPβN, leβ, hleβN, Qβ, hQβN, leDotβ, _, hst,
      ⟨S, hSN, hS, hσS⟩, _, _, rfl, c, hcN, hc, hfor⟩ := hpcoord β hβN σ hσN hβσp
    obtain ⟨hstJF, _⟩ := isStageAt_zfRestrict_iff.mp hst
    have hstRes : IsStageAt (ZFSet.zfRestrict (uc.jApp F) κ.toZFSet) β Pβ leβ Qβ leDotβ :=
      isStageAt_zfRestrict_iff.mpr ⟨hstJF, hβκ⟩
    rw [hRes] at hstRes
    obtain ⟨hstF, _⟩ := isStageAt_zfRestrict_iff.mp hstRes
    have hEqP := csPoset_of_isStageAt hF.1 hstF
    have hEqle := csLe_of_isStageAt hF.1 hstF
    have hEqQ := csStageQ_of_isStageAt hF.1 hstF
    subst hEqP; subst hEqle; subst hEqQ
    obtain ⟨hPβK, _, hQβK, _⟩ := hRankLt β hβκ
    have hSK := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPβK hQβK
    have hBaseN : ordNameBase (csPoset F β) (csStageQ F β) ∈ uc.N := by
      have hBaseK := rankSlice_isTransitive htr κ _ hSK
        (mem_ordNameSpace_iff.mpr ⟨fun _ hz ↦ hz,
          hzf.ordNameBase_mem (hNsub _ hPβN) (hNsub _ hQβN)⟩)
      rw [← uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr hBaseK (hsubV hBaseK)]
      exact uc.jApp_mem_N (hsubV hBaseK)
    have hSEq := (uc.hasOrdNameSpace_N_iff hM hU hωθ hθCard hQβN hSN hBaseN).mp hS
    have hσSpace : σ ∈ ordNameSpace M (csPoset F β) (csStageQ F β) := by
      rw [hSEq, mem_ordNameSpace_iff] at hσS
      exact mem_ordNameSpace_iff.mpr ⟨hσS.1, hNsub _ hσS.2⟩
    have hcEq := ((uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθCard hQβN).2 c).mp hc
    have hforM := (uc.hasForcesMem_N_iff hM hU hωθ hθCard hPβN hleβN hσN hcN).mp hfor
    exact ⟨hβκ, hσSpace, hcEq ▸ hforM⟩
  have hrK : r ∈ rankSlice M κ :=
    hF.csPoset_kappa_subset_rankSlice hM hκ hom1V hEM hFM hom1 hEBij hℓFunc hrPκ
  have hjrEq : uc.jApp r = r :=
    uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr hrK (hsubV hrK)
  obtain ⟨γ, hγκ, hrγ⟩ := hF.exists_lt_mem_csPoset_of_mem_kappa hM hκ hFM hrPκ
  have hrdomγ : ZFSet.pfaDm r ⊆ γ.toZFSet :=
    ((hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ)
      (ZFSet.mem_insert_iff.mpr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ)))).mp hrγ).2.2.1
  -- Reflection lemma: for any `γ ≤ δ < κ`, some `α > δ` below `κ` satisfies `(f α) ↾ δ = r`.
  have hExDef : UniformDef IsTransitiveClass.{u} 4 fun C xs ↦
      ∃ α ∈ (xs 0).1, (xs 2).1 ∈ α ∧ ∃ q ∈ C,
        ZFSet.pair α q ∈ (xs 1).1 ∧ ZFSet.zfRestrict q (xs 2).1 = (xs 3).1 :=
    UniformDef.congr (fun C htrC xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨α, hα, hδα, q, hqC, hpair, hres⟩ ↦
          ⟨⟨α, htrC.mem_of_mem (xs 0).2 hα⟩, hα, hδα, ⟨q, hqC⟩, hpair, hres.symm⟩,
        fun ⟨α, hα, hδα, q, hpair, hres⟩ ↦ ⟨α.1, hα, hδα, q.1, q.2, hpair, hres.symm⟩⟩) <|
      UniformDef.ex <| (UniformDef.of_mem 0 1).and <| (UniformDef.of_mem 3 0).and <|
        UniformDef.ex <| (uDef_pairMem.relabel ![1, 0, 3]).and (uDef_isRestrict.relabel ![0, 4, 5])
  have hRefl : ∀ δ : Ordinal.{u}, γ ≤ δ → δ < κ →
      ∃ α ∈ κ.toZFSet, δ.toZFSet ∈ α ∧ ZFSet.zfRestrict (ZFSet.zfApp f α) δ.toZFSet = r := by
    intro δ hγδ hδκ
    have hδM := hzf.ord_mem_of_lt hδκ hκ.2.1.1
    have hδK : δ.toZFSet ∈ rankSlice M κ := ord_mem_rankSlice hδM hδκ
    have hjδEq : uc.jApp δ.toZFSet = δ.toZFSet :=
      uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVθM hVθtr hδK (hsubV hδK)
    have hpResδ : ZFSet.zfRestrict p δ.toZFSet = r := by
      ext w
      rw [ZFSet.mem_zfRestrict_iff, ZFSet.mem_zfRestrict_iff]
      constructor
      · rintro ⟨hwp, ξ, hξδ, b, rfl⟩
        obtain ⟨ζ, hζδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξδ
        exact ⟨hwp, ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hζδ.trans hδκ), b, rfl⟩
      · rintro ⟨hwp, ξ, hξκ, b, rfl⟩
        have hξr : ξ ∈ ZFSet.pfaDm r := ZFSet.pfa_mem_dom_i.mpr
          ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hwp, hξκ⟩⟩
        have hξγ := hrdomγ hξr
        obtain ⟨ζ, hζγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξγ
        exact ⟨hwp, ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hζγ.trans_le hγδ), b, rfl⟩
    have hNwit : ∃ α ∈ uc.jApp κ.toZFSet, uc.jApp δ.toZFSet ∈ α ∧ ∃ q ∈ setClass uc.N,
        ZFSet.pair α q ∈ uc.jApp f ∧ ZFSet.zfRestrict q (uc.jApp δ.toZFSet) = uc.jApp r :=
      ⟨κ.toZFSet, hκMem, by rw [hjδEq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hδκ,
        p, hpN, hpairJf, by rw [hjδEq, hjrEq]; exact hpResδ⟩
    have hVwit := (uc.elementary_rankSlice hM hU hωθ hθCard hExDef
      ![⟨κ.toZFSet, hκθV⟩, ⟨f, hfθ⟩, ⟨δ.toZFSet, hsubV hδK⟩, ⟨r, hsubV hrK⟩]).mpr
      (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hNwit)
    obtain ⟨α, hακ, hδα, q, _, hpair, hres⟩ := hVwit
    have hqEq : ZFSet.zfApp f α = q :=
      ZFSet.zfApp_eq_of_pair_mem hfInj.1.isZFPartialFunc hpair
    exact ⟨α, hακ, hδα, hqEq ▸ hres⟩
  -- Pick two distinct indices `α₁ < α₂` below `κ` whose conditions agree on overlap!
  obtain ⟨α₁, hα₁κ, _, hp₁Res⟩ := hRefl γ le_rfl hγκ
  let p₁ := ZFSet.zfApp f α₁
  have hp₁A : p₁ ∈ A := zfApp_mem_of_isFunc hfInj.1 hα₁κ
  have hp₁P : p₁ ∈ csPoset F κ.toZFSet := hAsub hp₁A
  obtain ⟨δ₁, hδ₁κ, hp₁δ₁⟩ := hF.exists_lt_mem_csPoset_of_mem_kappa hM hκ hFM hp₁P
  have hp₁dom : ZFSet.pfaDm p₁ ⊆ δ₁.toZFSet :=
    ((hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ)
      (ZFSet.mem_insert_iff.mpr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ₁κ)))).mp
        hp₁δ₁).2.2.1
  obtain ⟨η₁, hη₁κ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα₁κ
  have hlimκ := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
  have hη₁s : η₁ + 1 < κ := by simpa [Order.succ_eq_add_one] using hlimκ.succ_lt hη₁κ
  let δ := max γ (max (η₁ + 1) δ₁)
  have hδκ : δ < κ := max_lt hγκ (max_lt hη₁s hδ₁κ)
  obtain ⟨α₂, hα₂κ, hδα₂, hp₂Res⟩ := hRefl δ (le_max_left _ _) hδκ
  let p₂ := ZFSet.zfApp f α₂
  have hp₂A : p₂ ∈ A := zfApp_mem_of_isFunc hfInj.1 hα₂κ
  have hp₂P : p₂ ∈ csPoset F κ.toZFSet := hAsub hp₂A
  have hneα : η₁.toZFSet ≠ α₂ := by
    intro hEq
    obtain ⟨η₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα₂κ
    have hη₁δ : η₁ < δ := (Order.lt_succ η₁).trans_le
      (by rw [Order.succ_eq_add_one]; exact (le_max_left (η₁ + 1) δ₁).trans (le_max_right γ _))
    have hδη₂ : δ < η₂ := Ordinal.toZFSet_mem_toZFSet_iff.mp hδα₂
    have hη₁eq : η₁ = η₂ := Ordinal.toZFSet_injective hEq
    exact (hη₁δ.trans hδη₂).ne hη₁eq
  have hnep : p₁ ≠ p₂ := fun hEq ↦ hneα
    (hfInj.2 η₁.toZFSet hα₁κ α₂ hα₂κ p₁ (pair_zfApp_mem_of_isFunc hfInj.1 hα₁κ)
      (hEq ▸ pair_zfApp_mem_of_isFunc hfInj.1 hα₂κ))
  have hAgree : ∀ ξ ∈ ZFSet.pfaDm p₁, ξ ∈ ZFSet.pfaDm p₂ →
      ZFSet.zfApp p₁ ξ = ZFSet.zfApp p₂ ξ := by
    intro ξ hξ₁ hξ₂
    have h1 := ZFSet.pair_zfApp_mem hξ₁
    have h2 := ZFSet.pair_zfApp_mem hξ₂
    have hξδ₁ : ξ ∈ δ₁.toZFSet := hp₁dom hξ₁
    obtain ⟨ζ, hζδ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξδ₁
    have hζδ : ζ.toZFSet ∈ δ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (hζδ₁.trans_le ((le_max_right (η₁ + 1) δ₁).trans (le_max_right γ _)))
    have h2r : ZFSet.pair ζ.toZFSet (ZFSet.zfApp p₂ ζ.toZFSet) ∈ r :=
      hp₂Res ▸ ZFSet.pair_mem_zfRestrict_iff.mpr ⟨h2, hζδ⟩
    have hζγ : ζ.toZFSet ∈ γ.toZFSet := hrdomγ (ZFSet.pfa_mem_dom_i.mpr ⟨_, h2r⟩)
    have h1r : ZFSet.pair ζ.toZFSet (ZFSet.zfApp p₁ ζ.toZFSet) ∈ r :=
      hp₁Res ▸ ZFSet.pair_mem_zfRestrict_iff.mpr ⟨h1, hζγ⟩
    exact (zfRestrict_isZFPartialFunc hppf).2 ζ.toZFSet _ _ h1r h2r
  have huP := hF.union_mem_csPoset_of_agree hM hFM (ZFSet.isOrdinal_toZFSet κ) hκA hp₁P hp₂P hAgree
  have hu1 := hF.union_pair_mem_csLe_left hM hFM (ZFSet.isOrdinal_toZFSet κ) hPos hκA
    hp₁P hp₂P hAgree
  have hu2 := hF.union_pair_mem_csLe_right hM hFM (ZFSet.isOrdinal_toZFSet κ) hPos hκA
    hp₁P hp₂P hAgree
  exact hAnti p₁ hp₁A p₂ hp₂A hnep ⟨p₁ ∪ p₂, huP, hu1, hu2⟩

end ChainCondition

end ZFClass
