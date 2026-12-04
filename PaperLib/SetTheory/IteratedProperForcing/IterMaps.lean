module

public import PaperLib.SetTheory.IteratedProperForcing.SuccStep
public import PaperLib.SetTheory.IteratedProperForcing.IterTransfer

/-!
# Iteration Dense Sets, Stage Properness, and Skolem Witness Maps

Defines `limProjDense` for the limit master-condition step, proves `csStageQ_isOrdinal` and
`isForcedProper_stage`, and constructs inside `M` all bounding sets, Skolem witness choice
functions (`hDotMap`, `wDotMap`, `decWitMap`, `witMemMap`, `limWitMap`), and deterministic
operation graphs (`csPosetMap`, `sUnionMap`, `succMap`, `projDenseMap`, `decideOrdMap`,
`projWitMap`, `limProjMap`) used by `IterClub.lean` to build the closure club.
-/

@[expose] public section

universe u

namespace ZFClass

section IterMaps

/-- Dense subset of `P_α` witnessing existence of an extension `d ∈ D` below `p` compatible with
`s` at stage `α`, or ruling out all extensions doing so. -/
noncomputable def limProjDense (F α β p D : ZFSet.{u}) : ZFSet.{u} :=
  (csPoset F α).sep fun s ↦
    (∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
      ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) ∨
    (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
      ∀ d ∈ D, ZFSet.pair d p ∈ csLe F β →
        ZFSet.pair s' (ZFSet.zfRestrict d α) ∉ csLe F α)

@[simp]
theorem mem_limProjDense_iff {F α β p D s : ZFSet.{u}} :
    s ∈ limProjDense F α β p D ↔
      s ∈ csPoset F α ∧
        ((∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
            ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) ∨
         (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
            ∀ d ∈ D, ZFSet.pair d p ∈ csLe F β →
              ZFSet.pair s' (ZFSet.zfRestrict d α) ∉ csLe F α)) :=
  ZFSet.mem_sep

theorem IsClassCSIter.limProjDense_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β p D : ZFSet.{u}} (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hpM : p ∈ M) (hDM : D ∈ M) :
    limProjDense F α β p D ∈ M := by
  let htr := hM.isTransitiveClass
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  obtain ⟨hPαM, hleαM, _, _⟩ := hF.stage_mem hα
  obtain ⟨_, hleβM, _, _⟩ := hF.stage_mem hβ
  have hWit : ModelDef M 1 fun xs ↦
      ∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
        ZFSet.pair (xs 0).1 (ZFSet.zfRestrict d α) ∈ csLe F α :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨d, hdD, hdp, hsd⟩
        have hdM := htr.mem_of_mem hDM hdD
        exact ⟨⟨d, hdM⟩, ⟨ZFSet.zfRestrict d α, hM.zfRestrict_mem hdM hαM⟩, hdD, hdp, rfl, hsd⟩
      · rintro ⟨d, rd, hdD, hdp, hrd, hsd⟩
        exact ⟨d.1, hdD, hdp, hrd ▸ hsd⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 1 ⟨D, hDM⟩).and <|
        (((mDef_pairMem_const htr ⟨csLe F β, hleβM⟩ 1 0).fix ⟨p, hpM⟩).relabel ![1]).and <|
        ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨α, hαM⟩).relabel
          ![1, 0]).and <|
        (mDef_pairMem_const htr ⟨csLe F α, hleαM⟩ 2 0)
  have hNo : ModelDef M 1 fun xs ↦
      ∀ s' ∈ csPoset F α, ZFSet.pair s' (xs 0).1 ∈ csLe F α →
        ∀ d ∈ D, ZFSet.pair d p ∈ csLe F β →
          ZFSet.pair s' (ZFSet.zfRestrict d α) ∉ csLe F α :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h s' hs'P hs's ⟨d, hdD, hdp, hs'd⟩
        exact h s'.1 hs'P hs's d hdD hdp hs'd
      · intro h s' hs'P hs's d hdD hdp hs'd
        exact h ⟨s', htr.mem_of_mem hPαM hs'P⟩ hs'P hs's ⟨d, hdD, hdp, hs'd⟩) <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨csPoset F α, hPαM⟩).imp <|
        (mDef_pairMem_const htr ⟨csLe F α, hleαM⟩ 0 1).imp <| (hWit.relabel ![0]).not
  exact (hWit.or hNo).sep_mem htr hM.satisfiesComprehension hPαM

theorem limProjDense_isDense {F α β p D one : ZFSet.{u}}
    (hPα : ZFSet.IsZFForcingPoset (csPoset F α) (csLe F α) one) :
    IsModelDenseSubset (csPoset F α) (csLe F α) (limProjDense F α β p D) := by
  refine isModelDenseSubset_iff.mpr ⟨ZFSet.sep_subset, fun q hq ↦ ?_⟩
  by_cases h : ∃ s' ∈ csPoset F α, ZFSet.pair s' q ∈ csLe F α ∧
      ∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
        ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α
  · obtain ⟨s', hs'P, hs'q, hex⟩ := h
    exact ⟨s', mem_limProjDense_iff.mpr ⟨hs'P, .inl hex⟩, hs'q⟩
  · refine ⟨q, mem_limProjDense_iff.mpr ⟨hq, .inr fun s' hs'P hs'q d hdD hdp hs'd ↦
      h ⟨s', hs'P, hs'q, d, hdD, hdp, hs'd⟩⟩, hPα.2.2.1 q hq⟩

/-- If `csPoset F α` is `M`-proper at stage `α < κ`, then the stage-`α` iterand
`(csStageQ F α, csStageLe F α)` is `IsForcedProper` over `(csPoset F α, csLe F α)`. -/
theorem IsClassCSIter.isForcedProper_stage {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F α : ZFSet.{u}}
    (hEM : E ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F)
    (hα : α ∈ κ.toZFSet)
    (hProp : M.IsModelProper (csPoset F α) (csLe F α) ∅) :
    IsForcedProper M (csPoset F α) (csLe F α) (csStageQ F α) (csStageLe F α) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact (ZFSet.isOrdinal_toZFSet κ).mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hom1 : M.modelOmegaOne.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have hom1V : M.modelOmegaOne.toZFSet ∈ rankSlice M κ := by
    have hω1lt : M.modelOmegaOne < κ := hM.modelOmegaOne_lt_of_isModelSupercompact hκ
    exact ord_mem_rankSlice hzf.pfa_omegaOne_spec.2.1.1 hω1lt
  have hαA : α ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hα)
  obtain ⟨hpair, Pα, hPαM, leα, hleαM, Qα, hQαM, leDotα, hleDotαM, hy, _, hcase⟩ :=
    hF.step_at hαA
  have hst : IsStageAt F α Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
  rw [csPoset_of_isStageAt hF.1 hst, csLe_of_isStageAt hF.1 hst] at hProp
  rw [csPoset_of_isStageAt hF.1 hst, csLe_of_isStageAt hF.1 hst,
    csStageQ_of_isStageAt hF.1 hst, csStageLe_of_isStageAt hF.1 hst]
  have h1Ord : (1 : Ordinal.{u}).toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet 1
  have h01 : (∅ : ZFSet.{u}) ∈ (1 : Ordinal.{u}).toZFSet := by
    rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one
  rcases hcase with ⟨_, htriv⟩ | ⟨β, hβα, hαEq, _⟩ | ⟨_, _, hlim⟩
  · obtain ⟨rfl, rfl⟩ := (hasTrivStage_iff_eq_of_isZFModel hzf).mp htriv
    exact hM.isForcedProper_trivNameLe hProp.1 hPαM hleαM hQαM h1Ord h01
  · obtain ⟨βOrd, hβlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
      ((ZFSet.isOrdinal_toZFSet κ).isTransitive α hα hβα)
    have hαEq' : α = (βOrd + 1).toZFSet := hαEq.trans (Ordinal.toZFSet_add_one βOrd).symm
    have hβ1lt : βOrd + 1 < κ := Ordinal.toZFSet_mem_toZFSet_iff.mp (hαEq' ▸ hα)
    have hspec := hF.succ_stage_spec hM hκ hom1V hEM hFM hom1 hEBij hℓFunc hβ1lt
    dsimp only at hspec
    rw [← hαEq', csPoset_of_isStageAt hF.1 hst, csLe_of_isStageAt hF.1 hst,
      csStageQ_of_isStageAt hF.1 hst, csStageLe_of_isStageAt hF.1 hst] at hspec
    obtain ⟨hQEq, hleEq, hCov⟩ := hspec
    have hβM : βOrd.toZFSet ∈ M := hzf.ord_mem_of_lt hβlt hκ.2.1.1
    have hβIsOrd : βOrd.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet βOrd
    have hKM : nameSlice M Pα (colSliceOrd M.modelOmegaOne.toZFSet βOrd.toZFSet) ∈ M :=
      hzf.nameSlice_mem hPαM (colSliceSet_mem_of_isOrdinal hzf hom1 hβIsOrd
        hzf.pfa_omegaOne_spec.2.1.1 hβM)
    have henumM := hzf.csColEnum_mem hEM hKM
    have henumPf := csColEnum_isZFPartialFunc
      (K := nameSlice M Pα (colSliceOrd M.modelOmegaOne.toZFSet βOrd.toZFSet)) hEpf hEord
    have hQOrd : ZFSet.IsOrdinal
        (csColQ E (nameSlice M Pα (colSliceOrd M.modelOmegaOne.toZFSet βOrd.toZFSet))) :=
      csColQ_isOrdinal hEord
    have heQ : (∅ : ZFSet.{u}) ∈
        csColQ E (nameSlice M Pα (colSliceOrd M.modelOmegaOne.toZFSet βOrd.toZFSet)) :=
      mem_csColQ_iff.mpr (.inl rfl)
    rw [hQEq, hleEq]
    exact hM.isForcedProper_forcedCollapseLe hProp hβM hβIsOrd (hQEq ▸ hQαM) hQOrd heQ
      henumM henumPf hCov
  · rcases hlim with ⟨_, hfp⟩ | ⟨_, htriv⟩
    · exact (isClassForcedProper_iff_isForcedProper hzf hPαM hleαM hQαM hleDotαM).mp hfp
    · obtain ⟨rfl, rfl⟩ := (hasTrivStage_iff_eq_of_isZFModel hzf).mp htriv
      exact hM.isForcedProper_trivNameLe hProp.1 hPαM hleαM hQαM h1Ord h01

/-! ### Reusable `ModelDef`, Function, and Choice Combinators -/

theorem mDef_on_pair {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ModelDef M 3 fun xs ↦ R (xs 0).1 (xs 1).1 (xs 2).1) :
    ModelDef M 2 fun xs ↦ ∃ a b, (xs 0).1 = ZFSet.pair a b ∧ R a b (xs 1).1 :=
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, hw, hr⟩ ↦
        ⟨⟨a, pfa_pairL_mem htr (hw ▸ (xs 0).2)⟩, ⟨b, pfa_pairR_mem htr (hw ▸ (xs 0).2)⟩, hw, hr⟩,
      fun ⟨a, b, hw, hr⟩ ↦ ⟨a.1, b.1, hw, hr⟩⟩) <|
    ModelDef.ex <| ModelDef.ex <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hR.relabel ![1, 0, 3])

theorem mDef_on_pair_pred {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1) :
    ModelDef M 1 fun xs ↦ ∃ a b, (xs 0).1 = ZFSet.pair a b ∧ R a b :=
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, hw, hr⟩ ↦
        ⟨⟨a, pfa_pairL_mem htr (hw ▸ (xs 0).2)⟩, ⟨b, pfa_pairR_mem htr (hw ▸ (xs 0).2)⟩, hw, hr⟩,
      fun ⟨a, b, hw, hr⟩ ↦ ⟨a.1, b.1, hw, hr⟩⟩) <|
    ModelDef.ex <| ModelDef.ex <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hR.relabel ![1, 0])

theorem exists_choice_default {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {D B : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hDM : D ∈ M) (hBM : B ∈ M)
    (hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1) :
    ∃ g ∈ M, ZFSet.IsFunc D (insert ∅ B) g ∧
      ∀ x ∈ D, (∃ y ∈ B, R x y) → ZFSet.zfApp g x ∈ B ∧ R x (ZFSet.zfApp g x) := by
  let htr := hM.isZFModel.isTransitiveClass; let hrud := hM.isZFModel.isRudimentaryClosed
  have hEx : ModelDef M 1 fun xs ↦ ∃ y ∈ B, R (xs 0).1 y :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨y, hyB, hr⟩ ↦ ⟨⟨y, htr.mem_of_mem hBM hyB⟩, hyB, hr⟩,
        fun ⟨y, hyB, hr⟩ ↦ ⟨y.1, hyB, hr⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨B, hBM⟩).and (hRdef.relabel ![1, 0])
  have hR'def : ModelDef M 2 fun xs ↦
      ((xs 1).1 ∈ B ∧ R (xs 0).1 (xs 1).1) ∨
      ((¬ ∃ y ∈ B, R (xs 0).1 y) ∧ (xs 1).1 = ∅) :=
    ((ModelDef.of_mem_const 1 ⟨B, hBM⟩).and hRdef).or <|
      (hEx.relabel ![0]).not.and ((uDef_isEmpty.toModelDef htr).relabel ![1])
  have hR'tot : ∀ x ∈ D, ∃ y ∈ insert ∅ B,
      (y ∈ B ∧ R x y) ∨ ((¬ ∃ y' ∈ B, R x y') ∧ y = ∅) := fun x _ ↦ by
    by_cases h : ∃ y ∈ B, R x y
    · obtain ⟨y, hyB, hr⟩ := h
      exact ⟨y, ZFSet.mem_insert_iff.mpr (.inr hyB), .inl ⟨hyB, hr⟩⟩
    · exact ⟨∅, ZFSet.mem_insert ∅ B, .inr ⟨h, rfl⟩⟩
  obtain ⟨g, hgM, hgFunc, hgSpec⟩ :=
    hM.pfa_exists_choice hDM (hrud.insert_mem hrud.empty_mem hBM) hR'def hR'tot
  refine ⟨g, hgM, hgFunc, fun x hxD hex ↦ ?_⟩
  rcases hgSpec x hxD (ZFSet.zfApp g x) (pair_zfApp_mem_of_isFunc hgFunc hxD) with h | ⟨hno, _⟩
  · exact h
  · exact (hno hex).elim

theorem exists_func_on_dom {M : ZFClass.{u}} (hM : M.IsZFModel)
    {D B : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hDM : D ∈ M) (hBM : B ∈ M)
    (hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1)
    (hUniq : ∀ x ∈ D, ∃! y, y ∈ B ∧ R x y) :
    ∃ g ∈ M, ZFSet.IsFunc D B g ∧ ∀ x ∈ D, ∀ y ∈ B, ZFSet.pair x y ∈ g ↔ R x y := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let g := (D.prod B).sep fun w ↦ ∃ a b, w = ZFSet.pair a b ∧ R a b
  have hgM : g ∈ M :=
    (mDef_on_pair_pred htr hRdef).sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hDM hBM)
  have hmem : ∀ x ∈ D, ∀ y ∈ B, ZFSet.pair x y ∈ g ↔ R x y := fun x hx y hy ↦ by
    simp only [g, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    exact ⟨fun ⟨_, a, b, hEq, hr⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact hr,
      fun hr ↦ ⟨⟨hx, hy⟩, x, y, rfl, hr⟩⟩
  have hgFunc : ZFSet.IsFunc D B g := by
    refine ⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩
    obtain ⟨y, ⟨hyB, hxy⟩, huniq⟩ := hUniq x hx
    exact ⟨y, (hmem x hx y hyB).mpr hxy, fun y' hy' ↦ by
      have hy'B := (ZFSet.pair_mem_prod.mp (ZFSet.sep_subset hy')).2
      exact huniq y' ⟨hy'B, (hmem x hx y' hy'B).mp hy'⟩⟩
  exact ⟨g, hgM, hgFunc, hmem⟩

theorem exists_func_replacement {M : ZFClass.{u}} (hM : M.IsZFModel)
    {D : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hDM : D ∈ M) (hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1)
    (hUniq : ∀ x ∈ D, ∃! y, y ∈ M ∧ R x y) :
    ∃ g ∈ M, ZFSet.IsFunc D (ZFSet.pfaRn g) g ∧
      ∀ x ∈ D, ∀ y ∈ M, ZFSet.pair x y ∈ g ↔ R x y := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Ppair : M → M → Prop := fun x z ↦ ∃ y, R x.1 y ∧ z.1 = ZFSet.pair x.1 y
  have hPdef : ModelDef M 2 fun xs ↦ Ppair (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Ppair, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨y, hr, hEq⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (hEq ▸ (xs 1).2)⟩, hr, hEq⟩,
        fun ⟨y, hr, hEq⟩ ↦ ⟨y.1, hr, hEq⟩⟩) <|
      ModelDef.ex <| (hRdef.relabel ![1, 0]).and ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])
  obtain ⟨g, hgM, hgSpec⟩ := hPdef.replacement hM.satisfiesReplacement hDM fun x hxD ↦ by
    obtain ⟨y, ⟨hyM, hry⟩, huniq⟩ := hUniq x.1 hxD
    refine ⟨⟨ZFSet.pair x.1 y, hrud.pair_mem x.2 hyM⟩, ⟨y, hry, rfl⟩, ?_⟩
    rintro z ⟨y', hry', hzEq⟩
    have hy'M := pfa_pairR_mem htr (hzEq ▸ z.2)
    exact Subtype.ext (hzEq.trans (congrArg (ZFSet.pair x.1) (huniq y' ⟨hy'M, hry'⟩)))
  have hpair : ∀ x ∈ D, ∀ y ∈ M, ZFSet.pair x y ∈ g ↔ R x y := fun x hxD y hyM ↦ by
    rw [hgSpec]
    constructor
    · rintro ⟨_, a, _, y', hry', hEq⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hry'
    · intro hry
      exact ⟨hrud.pair_mem (htr.mem_of_mem hDM hxD) hyM, ⟨x, htr.mem_of_mem hDM hxD⟩, hxD,
        y, hry, rfl⟩
  have hgFunc : ZFSet.IsFunc D (ZFSet.pfaRn g) g := by
    refine ⟨fun w hw ↦ ?_, fun x hxD ↦ ?_⟩
    · obtain ⟨_, a, haD, y, _, rfl⟩ := (hgSpec w).mp hw
      exact ZFSet.pair_mem_prod.mpr ⟨haD, ZFSet.pfa_mem_ran_i.mpr ⟨a.1, hw⟩⟩
    · obtain ⟨y, ⟨hyM, hry⟩, huniq⟩ := hUniq x hxD
      refine ⟨y, (hpair x hxD y hyM).mpr hry, fun y' hy' ↦ ?_⟩
      have hy'M := pfa_pairR_mem htr (htr.mem_of_mem hgM hy')
      exact huniq y' ⟨hy'M, (hpair x hxD y' hy'M).mp hy'⟩
  exact ⟨g, hgM, hgFunc, hpair⟩

private theorem mDef_stage_ex {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {F : ZFSet.{u}} (hFM : F ∈ M) {k : ℕ}
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → (Fin (k + 1) → M) → Prop}
    (hR : ModelDef M (k + 5) fun xs ↦
      R (xs ⟨0, by omega⟩).1 (xs ⟨1, by omega⟩).1 (xs ⟨2, by omega⟩).1 (xs ⟨3, by omega⟩).1
        (fun i ↦ xs i.succ.succ.succ.succ)) :
    ModelDef M (k + 1) fun xs ↦
      ∃ P le Q leDot, IsStageAt F (xs 0).1 P le Q leDot ∧ R P le Q leDot xs := by
  have hstM : ModelDef M 5 fun ys ↦
      IsStageAt F (ys 0).1 (ys 1).1 (ys 2).1 (ys 3).1 (ys 4).1 :=
    (uDef_isStageAt.toModelDef htr).fix ⟨F, hFM⟩
  refine ModelDef.congr (fun xs ↦ ?_) <|
    ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
      (hstM.relabel (fun j : Fin 5 ↦ match j.1 with
        | 0 => ⟨4, by omega⟩
        | 1 => ⟨3, by omega⟩
        | 2 => ⟨2, by omega⟩
        | 3 => ⟨1, by omega⟩
        | _ => ⟨0, by omega⟩)).and <|
      (hR.relabel (fun j : Fin (k + 5) ↦
        if hj : j.1 < 4 then ⟨3 - j.1, by omega⟩ else j))
  have htail : ∀ (a b c d : M) (i : Fin (k + 1)),
      Matrix.vecCons d (Matrix.vecCons c (Matrix.vecCons b (Matrix.vecCons a xs)))
        i.succ.succ.succ.succ = xs i := fun _ _ _ _ _ ↦ rfl
  have hge4 : ∀ i : Fin (k + 1), ¬ i.1 + 1 + 1 + 1 + 1 < 4 := fun _ ↦ by omega
  constructor
  · rintro ⟨P, le, Q, leDot, hst, hr⟩
    have hpairM := htr.mem_of_mem hFM (isStageAt_iff.mp hst)
    have hR2 := pfa_pairR_mem htr hpairM
    have hL2 := pfa_pairL_mem htr hR2; have hRR := pfa_pairR_mem htr hR2
    refine ⟨⟨P, pfa_pairL_mem htr hL2⟩, ⟨le, pfa_pairR_mem htr hL2⟩,
      ⟨Q, pfa_pairL_mem htr hRR⟩, ⟨leDot, pfa_pairR_mem htr hRR⟩, hst, ?_⟩
    simpa [Function.comp_apply, htail, hge4] using hr
  · rintro ⟨P, le, Q, leDot, hst, hr⟩
    exact ⟨P.1, le.1, Q.1, leDot.1, hst, by simpa [Function.comp_apply, htail, hge4] using hr⟩

private theorem stage_ex_iff {M : ZFClass.{u}} {om1 E ℓ κSet F α : ZFSet.{u}}
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} :
    (∃ P le Q leDot, IsStageAt F α P le Q leDot ∧ R P le Q leDot) ↔
      R (csPoset F α) (csLe F α) (csStageQ F α) (csStageLe F α) := by
  constructor
  · rintro ⟨P, le, Q, leDot, hst, hr⟩
    rw [csPoset_of_isStageAt hF.1 hst, csLe_of_isStageAt hF.1 hst,
      csStageQ_of_isStageAt hF.1 hst, csStageLe_of_isStageAt hF.1 hst]
    exact hr
  · intro hr
    exact ⟨csPoset F α, csLe F α, csStageQ F α, csStageLe F α, hF.isStageAt_self hα, hr⟩

/-! ### Shared Core `ModelDef` Predicates for Decision, Projection, and Limit Witnesses -/

private theorem mDef_decCore {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ModelDef M 6 fun xs ↦ (xs 5).1 ∈ (xs 2).1 ∧
      ForcesEq (xs 0).1 (xs 1).1 (xs 4).1 (xs 3).1 (ZFSet.checkName ∅ (xs 5).1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ModelDef.congr (fun xs ↦ ?_) <|
    (ModelDef.of_mem 5 2).and <| ModelDef.ex <|
      ((uDef_hasCheckName.toModelDef htr).relabel ![6, 0]).and <|
      ((uDef_hasForcesEq.toModelDef htr).relabel ![1, 2, 5, 4, 0])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hEq
    have hcaM := hM.pfa_check_mem hrud.empty_mem (xs 5).2
    exact ⟨⟨ZFSet.checkName ∅ (xs 5).1, hcaM⟩, (hasCheckName_iff_eq hM (xs 5).2).mpr rfl,
      (hasForcesEq_iff_forcesEq hM (xs 0).2 (xs 1).2 (xs 3).2 hcaM).mpr hEq⟩
  · rintro ⟨ca, hca, hfeq⟩
    have hcaEq : ca.1 = ZFSet.checkName ∅ (xs 5).1 := (hasCheckName_iff_eq hM (xs 5).2).mp hca
    exact hcaEq ▸ (hasForcesEq_iff_forcesEq hM (xs 0).2 (xs 1).2 (xs 3).2 ca.2).mp hfeq

private theorem mDef_witCore {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ModelDef M 7 fun xs ↦
      ZFSet.pair (xs 5).1 (ZFSet.zfRestrict (xs 6).1 (xs 3).1) ∈ (xs 1).1 ∧
      ∀ τ, ZFSet.pair (xs 3).1 τ ∈ (xs 6).1 →
        ForcesMem (xs 0).1 (xs 1).1 (xs 5).1
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 4).1) τ) (xs 2).1 := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ModelDef.congr (fun xs ↦ ?_) <|
    ModelDef.ex <| ModelDef.ex <|
      ((uDef_isRestrict.toModelDef htr).relabel ![8, 5, 1]).and <|
      ((uDef_pairMem.toModelDef htr).relabel ![7, 1, 3]).and <|
      ((uDef_hasCheckName.toModelDef htr).relabel ![6, 0]).and <|
      ModelDef.all <| ((uDef_pairMem.toModelDef htr).relabel ![6, 0, 9]).imp <|
        ModelDef.ex <|
          (((uDef_isPairName.toModelDef htr).fix ⟨∅, hrud.empty_mem⟩).relabel ![2, 1, 0]).and <|
          ((uDef_hasForcesMem.toModelDef htr).relabel ![4, 5, 9, 0, 6])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hsd, hfor⟩
    have hrdM := hM.zfRestrict_mem (xs 6).2 (xs 3).2
    have hcaM := hM.pfa_check_mem hrud.empty_mem (xs 4).2
    refine ⟨⟨ZFSet.zfRestrict (xs 6).1 (xs 3).1, hrdM⟩, ⟨ZFSet.checkName ∅ (xs 4).1, hcaM⟩,
      rfl, hsd, (hasCheckName_iff_eq hM (xs 4).2).mpr rfl, fun τ hατ ↦ ?_⟩
    have hpnM := hrud.pfa_pairN_mem hrud.empty_mem hcaM τ.2
    exact ⟨⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 4).1) τ.1, hpnM⟩, rfl,
      (hasForcesMem_iff_forcesMem hM (xs 0).2 (xs 1).2 hpnM (xs 2).2).mpr (hfor τ.1 hατ)⟩
  · rintro ⟨rd, ca, hrd, hsd, hca, hfor⟩
    have hcaEq : ca.1 = ZFSet.checkName ∅ (xs 4).1 := (hasCheckName_iff_eq hM (xs 4).2).mp hca
    refine ⟨hrd ▸ hsd, fun τ hατ ↦ ?_⟩
    have hτM := pfa_pairR_mem htr (htr.mem_of_mem (xs 6).2 hατ)
    obtain ⟨pn, hpn, hfm⟩ := hfor ⟨τ, hτM⟩ hατ
    have hfm' := (hasForcesMem_iff_forcesMem hM (xs 0).2 (xs 1).2 pn.2 (xs 2).2).mp hfm
    rwa [hpn, hcaEq] at hfm'

private theorem mDef_limCore {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ModelDef M 6 fun xs ↦
      ZFSet.pair (xs 5).1 (xs 3).1 ∈ (xs 1).1 ∧
      ZFSet.pair (xs 4).1 (ZFSet.zfRestrict (xs 5).1 (xs 2).1) ∈ (xs 0).1 := by
  let htr := hM.isTransitiveClass
  refine ModelDef.congr (fun xs ↦ ?_) <|
    ((uDef_pairMem.toModelDef htr).relabel ![5, 3, 1]).and <|
    ModelDef.ex <|
      ((uDef_isRestrict.toModelDef htr).relabel ![6, 3, 0]).and <|
      ((uDef_pairMem.toModelDef htr).relabel ![5, 0, 1])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun hsd ↦ ⟨⟨ZFSet.zfRestrict (xs 5).1 (xs 2).1, hM.zfRestrict_mem (xs 5).2 (xs 2).2⟩,
      rfl, hsd⟩,
    fun ⟨rd, hrd, hsd⟩ ↦ hrd ▸ hsd⟩

/-! ### Bounding Unions and Iteration Skolem + Deterministic Maps -/

/-- Builds the bounding unions `QUnion`, `NameSlice1Union`, `ClubSliceUnion`, the 5 Skolem
choice functions, and the 7 deterministic operation graphs in `M`. -/
theorem IsClassCSIter.exists_iter_maps {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F : ZFSet.{u}}
    (hEM : E ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F) :
    let A := insert κ.toZFSet κ.toZFSet
    let Pκ := csPoset F κ.toZFSet
    let PPκ := M.powersetM Pκ
    ∃ QUnion ∈ M, ∃ NS1Union ∈ M, ∃ ClubUnion ∈ M,
      (∀ γ ∈ A, csStageQ F γ ⊆ QUnion) ∧
      (∀ α ∈ κ.toZFSet, nameSlice M (csPoset F α) ((csStageQ F α).rank + 1) ⊆ NS1Union) ∧
      (∀ α ∈ κ.toZFSet, nameSlice M (csPoset F α) (properSliceOrd (csStageQ F α)) ⊆ ClubUnion) ∧
      ∃ hDotMap ∈ M, ZFSet.IsFunc κ.toZFSet (insert ∅ ClubUnion) hDotMap ∧
      (∀ α ∈ κ.toZFSet, M.IsModelProper (csPoset F α) (csLe F α) ∅ →
        PfaForces M (csPoset F α) (csLe F α) ∅ fClubSurj
          ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α,
            ZFSet.checkName ∅ Ordinal.omega0.toZFSet, ZFSet.zfApp hDotMap α] default) ∧
      ∃ wDotMap ∈ M,
        ZFSet.IsFunc ((κ.toZFSet.prod (M.finSubsetsM NS1Union)).prod Ordinal.omega0.toZFSet)
          (insert ∅ NS1Union) wDotMap ∧
      (∀ α ∈ κ.toZFSet, ∀ t ∈ M.finSubsetsM NS1Union, ∀ n : ℕ,
        (∃ w ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1),
          PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
            ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
              ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, ZFSet.zfApp hDotMap α, w] default) →
        let w := ZFSet.zfApp wDotMap (ZFSet.pair (ZFSet.pair α t) (n : Ordinal.{u}).toZFSet)
        w ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1) ∧
        PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
          ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, ZFSet.zfApp hDotMap α, w] default) ∧
      ∃ decWitMap ∈ M,
        ZFSet.IsFunc ((κ.toZFSet.prod NS1Union).prod Pκ) (insert ∅ QUnion) decWitMap ∧
      (∀ α ∈ κ.toZFSet, ∀ τ ∈ NS1Union, ∀ s ∈ csPoset F α,
        (∃ a ∈ csStageQ F α, ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) →
        let a := ZFSet.zfApp decWitMap (ZFSet.pair (ZFSet.pair α τ) s)
        a ∈ csStageQ F α ∧ ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) ∧
      ∃ witMemMap ∈ M,
        ZFSet.IsFunc (((κ.toZFSet.prod PPκ).prod QUnion).prod Pκ) (insert ∅ Pκ) witMemMap ∧
      (∀ α ∈ κ.toZFSet, ∀ D ∈ PPκ, ∀ a ∈ QUnion, ∀ s ∈ csPoset F α,
        (∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
          ∀ τ, ZFSet.pair α τ ∈ d →
            ForcesMem (csPoset F α) (csLe F α) s
              (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) →
        let d := ZFSet.zfApp witMemMap (ZFSet.pair (ZFSet.pair (ZFSet.pair α D) a) s)
        d ∈ D ∧ ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) s
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) ∧
      ∃ limWitMap ∈ M,
        ZFSet.IsFunc ((((A.prod A).prod Pκ).prod PPκ).prod Pκ) (insert ∅ Pκ) limWitMap ∧
      (∀ α ∈ A, ∀ β ∈ A, ∀ p ∈ Pκ, ∀ D ∈ PPκ, ∀ s ∈ Pκ,
        (∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
          ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) →
        let d := ZFSet.zfApp limWitMap
          (ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair α β) p) D) s)
        d ∈ D ∧ ZFSet.pair d p ∈ csLe F β ∧
        ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) ∧
      ∃ csPosetMap ∈ M, ZFSet.IsFunc A PPκ csPosetMap ∧
      (∀ γ ∈ A, ZFSet.zfApp csPosetMap γ = csPoset F γ) ∧
      ∃ sUnionMap ∈ M, ZFSet.IsFunc A A sUnionMap ∧
      (∀ γ ∈ A, ZFSet.zfApp sUnionMap γ = ZFSet.sUnion γ) ∧
      ∃ succMap ∈ M, ZFSet.IsFunc κ.toZFSet A succMap ∧
      (∀ α ∈ κ.toZFSet, ZFSet.zfApp succMap α = insert α α) ∧
      ∃ projDenseMap ∈ M,
        ZFSet.IsFunc (κ.toZFSet.prod PPκ) (ZFSet.pfaRn projDenseMap) projDenseMap ∧
      (∀ α ∈ κ.toZFSet, ∀ D ∈ PPκ,
        ZFSet.zfApp projDenseMap (ZFSet.pair α D) = projDenseName F α D) ∧
      ∃ decideOrdMap ∈ M, ZFSet.IsFunc (κ.toZFSet.prod NS1Union) PPκ decideOrdMap ∧
      (∀ α ∈ κ.toZFSet, ∀ τ ∈ NS1Union,
        ZFSet.zfApp decideOrdMap (ZFSet.pair α τ) =
          decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ) ∧
      ∃ projWitMap ∈ M, ZFSet.IsFunc ((κ.toZFSet.prod PPκ).prod QUnion) PPκ projWitMap ∧
      (∀ α ∈ κ.toZFSet, ∀ D ∈ PPκ, ∀ a ∈ QUnion,
        ZFSet.zfApp projWitMap (ZFSet.pair (ZFSet.pair α D) a) = projWitDense F α D a) ∧
      ∃ limProjMap ∈ M, ZFSet.IsFunc (((A.prod A).prod Pκ).prod PPκ) PPκ limProjMap ∧
      (∀ α ∈ A, ∀ β ∈ A, ∀ p ∈ Pκ, ∀ D ∈ PPκ,
        ZFSet.zfApp limProjMap (ZFSet.pair (ZFSet.pair (ZFSet.pair α β) p) D) =
          limProjDense F α β p D) := by
  intro A Pκ PPκ
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  have hAord : A.IsOrdinal := by
    rw [show A = (κ + 1).toZFSet from (Ordinal.toZFSet_add_one κ).symm]
    exact ZFSet.isOrdinal_toZFSet _
  have hκM : κ.toZFSet ∈ M := hκ.2.1.1
  have hAM : A ∈ M := hrud.insert_mem hκM hκM
  have hκA : κ.toZFSet ∈ A := ZFSet.mem_insert κ.toZFSet κ.toZFSet
  have hκSubA : ∀ α ∈ κ.toZFSet, α ∈ A := fun _ h ↦ ZFSet.mem_insert_iff.mpr (.inr h)
  have hPκM : Pκ ∈ M := (hF.stage_mem hκA).1
  have hPPκM : PPκ ∈ M := hzf.powersetM_mem hPκM
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hQOrd : ∀ γ ∈ A, (csStageQ F γ).IsOrdinal := fun γ hγ ↦
    hF.csStageQ_isOrdinal hzf hEM hEord hγ
  have hPos : ∀ γ ∈ A,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ) :=
    hF.isZFForcingPoset_and_isNamePoset hM hzf.pfa_omegaOne_spec.2.1.1 hEM hFM
      (ZFSet.isOrdinal_toZFSet _) hκOrd hEpf hEord
  have hPsubκ : ∀ γ ∈ A, csPoset F γ ⊆ Pκ := fun γ hγ ↦ by
    have hγSub : γ ⊆ κ.toZFSet := by
      rcases ZFSet.mem_insert_iff.mp hγ with rfl | h
      · exact fun _ hx ↦ hx
      · exact fun _ hx ↦ hκOrd.isTransitive γ h hx
    exact fun _ hx ↦ hF.csPoset_mono hzf hFM hκOrd hγ hκA hγSub hx
  -- 1. Bounding unions: QUnion, NS1Union, ClubUnion
  let RQ : ZFSet.{u} → ZFSet.{u} → Prop := fun a y ↦
    ∃ P le Q leDot, IsStageAt F a P le Q leDot ∧ y = Q
  have hQdef : ModelDef M 2 fun xs ↦ RQ (xs 0).1 (xs 1).1 :=
    mDef_stage_ex htr hFM (k := 1)
      (ModelDef.congr (fun _ ↦ Subtype.ext_iff.symm) (ModelDef.of_eq (5 : Fin 6) 2))
  obtain ⟨gQ, hgQM, hgQFunc, hgQMem⟩ := exists_func_replacement hzf hAM hQdef fun γ hγ ↦ by
    refine ⟨csStageQ F γ, ⟨(hF.stage_mem hγ).2.2.1, (stage_ex_iff hF hγ).mpr rfl⟩, ?_⟩
    rintro y ⟨_, h⟩; exact (stage_ex_iff hF hγ).mp h
  let QUnion := ZFSet.sUnion (ZFSet.pfaRn gQ)
  have hQUnionM : QUnion ∈ M := hrud.sUnion_mem (hzf.zfRan_mem hgQM)
  have hQUnionSub : ∀ γ ∈ A, csStageQ F γ ⊆ QUnion := fun γ hγ z hz ↦
    ZFSet.mem_sUnion.mpr ⟨csStageQ F γ, ZFSet.pfa_mem_ran_i.mpr ⟨γ,
      (hgQMem γ hγ _ (hF.stage_mem hγ).2.2.1).mpr ((stage_ex_iff hF hγ).mpr rfl)⟩, hz⟩
  let RNS1 : ZFSet.{u} → ZFSet.{u} → Prop := fun a y ↦
    ∃ P le Q leDot, IsStageAt F a P le Q leDot ∧ ∃ Q1, Q1 = insert Q Q ∧ M.HasNameSlice P Q1 y
  have hNS1def : ModelDef M 2 fun xs ↦ RNS1 (xs 0).1 (xs 1).1 :=
    mDef_stage_ex htr hFM (k := 1) <| ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨Q1, hQ1, hNS⟩ ↦ ⟨⟨Q1, hQ1 ▸ hrud.insert_mem (xs 2).2 (xs 2).2⟩, hQ1, hNS⟩,
        fun ⟨Q1, hQ1, hNS⟩ ↦ ⟨Q1.1, hQ1, hNS⟩⟩) <|
      ModelDef.ex <| ((uDef_isInsert.toModelDef htr).relabel ![3, 3, 0]).and
        ((uDef_hasNameSlice.toModelDef htr).relabel ![1, 0, 6])
  obtain ⟨gNS1, hgNS1M, _, hgNS1Mem⟩ := exists_func_replacement hzf hκM hNS1def fun α hα ↦ by
    have hαA := hκSubA α hα
    obtain ⟨hPαM, _, hQαM, _⟩ := hF.stage_mem hαA
    have hQ1Eq : ((csStageQ F α).rank + 1).toZFSet = insert (csStageQ F α) (csStageQ F α) := by
      rw [Ordinal.toZFSet_add_one, (hQOrd α hαA).toZFSet_rank_eq]
    have hQ1M : ((csStageQ F α).rank + 1).toZFSet ∈ M := hQ1Eq.symm ▸ hrud.insert_mem hQαM hQαM
    refine ⟨nameSlice M (csPoset F α) ((csStageQ F α).rank + 1),
      ⟨hzf.nameSlice_mem hPαM hQ1M, (stage_ex_iff hF hαA).mpr
        ⟨insert (csStageQ F α) (csStageQ F α), rfl,
         hQ1Eq ▸ (hasNameSlice_iff_eq hzf hPαM hQ1M).mpr rfl⟩⟩, ?_⟩
    rintro y ⟨_, hy⟩
    obtain ⟨Q1, rfl, hNS⟩ := (stage_ex_iff hF hαA).mp hy
    exact (hasNameSlice_iff_eq hzf hPαM hQ1M).mp (hQ1Eq.symm ▸ hNS)
  let NS1Union := ZFSet.sUnion (ZFSet.pfaRn gNS1)
  have hNS1M : NS1Union ∈ M := hrud.sUnion_mem (hzf.zfRan_mem hgNS1M)
  have hNS1Sub : ∀ α ∈ κ.toZFSet,
      nameSlice M (csPoset F α) ((csStageQ F α).rank + 1) ⊆ NS1Union := fun α hα z hz ↦ by
    have hαA := hκSubA α hα
    obtain ⟨hPαM, _, hQαM, _⟩ := hF.stage_mem hαA
    have hQ1Eq : ((csStageQ F α).rank + 1).toZFSet = insert (csStageQ F α) (csStageQ F α) := by
      rw [Ordinal.toZFSet_add_one, (hQOrd α hαA).toZFSet_rank_eq]
    have hQ1M : ((csStageQ F α).rank + 1).toZFSet ∈ M := hQ1Eq.symm ▸ hrud.insert_mem hQαM hQαM
    exact ZFSet.mem_sUnion.mpr ⟨_, ZFSet.pfa_mem_ran_i.mpr ⟨α,
      (hgNS1Mem α hα _ (hzf.nameSlice_mem hPαM hQ1M)).mpr ((stage_ex_iff hF hαA).mpr
        ⟨_, rfl, hQ1Eq ▸ (hasNameSlice_iff_eq hzf hPαM hQ1M).mpr rfl⟩)⟩, hz⟩
  let RClSl : ZFSet.{u} → ZFSet.{u} → Prop := fun a y ↦
    ∃ P le Q leDot, IsStageAt F a P le Q leDot ∧
      ∃ u μ, u = Q ∪ Ordinal.omega0.toZFSet ∧ μ = succIter 10 u ∧ M.HasNameSlice P μ y
  have hClSlDef : ModelDef M 2 fun xs ↦ RClSl (xs 0).1 (xs 1).1 :=
    mDef_stage_ex htr hFM (k := 1) <| ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨u, μ, hu, hμ, hNS⟩
        have huM := hu ▸ hrud.union_mem (xs 2).2 hωM
        exact ⟨⟨u, huM⟩, ⟨μ, hμ ▸ hrud.succIter_mem 10 huM⟩, hu, hμ, hNS⟩
      · rintro ⟨u, μ, hu, hμ, hNS⟩; exact ⟨u.1, μ.1, hu, hμ, hNS⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((((uDef_isUnion.toModelDef htr).relabel ![1, 0, 2]).fix
          ⟨Ordinal.omega0.toZFSet, hωM⟩).relabel ![4, 1]).and <|
        (((uDef_succIter 10).toModelDef htr).relabel ![1, 0]).and <|
        ((uDef_hasNameSlice.toModelDef htr).relabel ![2, 0, 7])
  obtain ⟨gCl, hgClM, _, hgClMem⟩ := exists_func_replacement hzf hκM hClSlDef fun α hα ↦ by
    have hαA := hκSubA α hα
    obtain ⟨hPαM, _, hQαM, _⟩ := hF.stage_mem hαA
    have hsEq : (properSliceOrd (csStageQ F α)).toZFSet =
        succIter 10 (csStageQ F α ∪ Ordinal.omega0.toZFSet) :=
      properSliceSet_eq_succIter (hQOrd α hαA)
    have hsM : (properSliceOrd (csStageQ F α)).toZFSet ∈ M :=
      hsEq.symm ▸ hrud.succIter_mem 10 (hrud.union_mem hQαM hωM)
    refine ⟨nameSlice M (csPoset F α) (properSliceOrd (csStageQ F α)),
      ⟨hzf.nameSlice_mem hPαM hsM, (stage_ex_iff hF hαA).mpr
        ⟨_, _, rfl, rfl, hsEq ▸ (hasNameSlice_iff_eq hzf hPαM hsM).mpr rfl⟩⟩, ?_⟩
    rintro y ⟨_, hy⟩
    obtain ⟨_, _, rfl, rfl, hNS⟩ := (stage_ex_iff hF hαA).mp hy
    exact (hasNameSlice_iff_eq hzf hPαM hsM).mp (hsEq.symm ▸ hNS)
  let ClubUnion := ZFSet.sUnion (ZFSet.pfaRn gCl)
  have hClubM : ClubUnion ∈ M := hrud.sUnion_mem (hzf.zfRan_mem hgClM)
  have hClubSub : ∀ α ∈ κ.toZFSet,
      nameSlice M (csPoset F α) (properSliceOrd (csStageQ F α)) ⊆ ClubUnion := fun α hα z hz ↦ by
    have hαA := hκSubA α hα
    obtain ⟨hPαM, _, hQαM, _⟩ := hF.stage_mem hαA
    have hsEq : (properSliceOrd (csStageQ F α)).toZFSet =
        succIter 10 (csStageQ F α ∪ Ordinal.omega0.toZFSet) :=
      properSliceSet_eq_succIter (hQOrd α hαA)
    have hsM : (properSliceOrd (csStageQ F α)).toZFSet ∈ M :=
      hsEq.symm ▸ hrud.succIter_mem 10 (hrud.union_mem hQαM hωM)
    exact ZFSet.mem_sUnion.mpr ⟨_, ZFSet.pfa_mem_ran_i.mpr ⟨α,
      (hgClMem α hα _ (hzf.nameSlice_mem hPαM hsM)).mpr ((stage_ex_iff hF hαA).mpr
        ⟨_, _, rfl, rfl, hsEq ▸ (hasNameSlice_iff_eq hzf hPαM hsM).mpr rfl⟩)⟩, hz⟩
  -- 2. Skolem map 1: hDotMap
  have hcωM : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem hωM
  have hClubFor : ModelDef M 6 fun xs ↦
      PfaForces M (xs 0).1 (xs 1).1 ∅ fClubSurj
        ![(xs 2).1, (xs 3).1, (xs 4).1, (xs 5).1] default :=
    ModelDef.congr (fun xs ↦ by
      refine iff_of_eq (congrArg (fun v ↦ PfaForces M _ _ _ fClubSurj v default) ?_)
      funext i; fin_cases i <;> rfl) <|
      (((uDef_forces_formula fClubSurj).toModelDef hzf).relabel
        ![1, 2, 0, 3, 4, 5, 6]).fix ⟨∅, hrud.empty_mem⟩
  let RhDot : ZFSet.{u} → ZFSet.{u} → Prop := fun a y ↦
    ∃ P le Q leDot, IsStageAt F a P le Q leDot ∧
      ∃ u μ K cQ, u = Q ∪ Ordinal.omega0.toZFSet ∧ μ = succIter 10 u ∧
        M.HasNameSlice P μ K ∧ y ∈ K ∧ HasCheckName M Q cQ ∧
        PfaForces M P le ∅ fClubSurj
          ![cQ, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, y] default
  have hhDotDef : ModelDef M 2 fun xs ↦ RhDot (xs 0).1 (xs 1).1 :=
    mDef_stage_ex htr hFM (k := 1) <| ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨u, μ, K, cQ, hu, hμ, hNS, hhK, hcQ, hfor⟩
        have huM := hu ▸ hrud.union_mem (xs 2).2 hωM
        have hμM := hμ ▸ hrud.succIter_mem 10 huM
        have hKM := hNS.2.2.1
        have hcQM := (hasCheckName_iff_eq hzf (xs 2).2).mp hcQ ▸
          hzf.pfa_check_mem hrud.empty_mem (xs 2).2
        exact ⟨⟨u, huM⟩, ⟨μ, hμM⟩, ⟨K, hKM⟩, ⟨cQ, hcQM⟩, hu, hμ, hNS, hhK, hcQ, hfor⟩
      · rintro ⟨u, μ, K, cQ, hu, hμ, hNS, hhK, hcQ, hfor⟩
        exact ⟨u.1, μ.1, K.1, cQ.1, hu, hμ, hNS, hhK, hcQ, hfor⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((((uDef_isUnion.toModelDef htr).relabel ![1, 0, 2]).fix
          ⟨Ordinal.omega0.toZFSet, hωM⟩).relabel ![6, 3]).and <|
        (((uDef_succIter 10).toModelDef htr).relabel ![3, 2]).and <|
        ((uDef_hasNameSlice.toModelDef htr).relabel ![4, 2, 1]).and <|
        (ModelDef.of_mem 9 1).and <|
        ((uDef_hasCheckName.toModelDef htr).relabel ![6, 0]).and <|
        (((hClubFor.relabel ![1, 2, 3, 4, 0, 5]).fix
          ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcωM⟩).relabel ![4, 5, 0, 7, 9])
  obtain ⟨hDotMap, hhDotMapM, hhDotFunc, hhDotSpec⟩ :=
    exists_choice_default hM hκM hClubM hhDotDef
  have hhDotProp : ∀ α ∈ κ.toZFSet, M.IsModelProper (csPoset F α) (csLe F α) ∅ →
      PfaForces M (csPoset F α) (csLe F α) ∅ fClubSurj
        ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α,
          ZFSet.checkName ∅ Ordinal.omega0.toZFSet, ZFSet.zfApp hDotMap α] default := by
    intro α hα hProp
    have hαA := hκSubA α hα
    obtain ⟨hPαM, hleαM, hQαM, hleDotαM⟩ := hF.stage_mem hαA
    have hFP := hF.isForcedProper_stage hM hκ hEM hFM hEBij hℓFunc hα hProp
    obtain ⟨h, hhK, hhFor⟩ :=
      hFP.exists_clubSurjName hM (hPos α hαA).1 hPαM hleαM hQαM (hQOrd α hαA) hleDotαM
    have hsEq : (properSliceOrd (csStageQ F α)).toZFSet =
        succIter 10 (csStageQ F α ∪ Ordinal.omega0.toZFSet) :=
      properSliceSet_eq_succIter (hQOrd α hαA)
    have hsM : (properSliceOrd (csStageQ F α)).toZFSet ∈ M :=
      hsEq.symm ▸ hrud.succIter_mem 10 (hrud.union_mem hQαM hωM)
    have hEx : ∃ y ∈ ClubUnion, RhDot α y :=
      ⟨h, hClubSub α hα hhK, (stage_ex_iff hF hαA).mpr
        ⟨_, _, _, _, rfl, rfl, hsEq ▸ (hasNameSlice_iff_eq hzf hPαM hsM).mpr rfl,
         hhK, (hasCheckName_iff_eq hzf hQαM).mpr rfl, hhFor⟩⟩
    obtain ⟨_, hSpec⟩ := hhDotSpec α hα hEx
    obtain ⟨_, _, _, cQ, _, _, _, _, hcQ, hFor⟩ := (stage_ex_iff hF hαA).mp hSpec
    rwa [(hasCheckName_iff_eq hzf hQαM).mp hcQ] at hFor
  -- 3. Skolem map 2: wDotMap
  let FinNS1 := M.finSubsetsM NS1Union
  have hFinNS1M : FinNS1 ∈ M := hzf.finSubsetsM_mem hNS1M
  have hSing0M : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ M := hrud.singleton_mem hrud.empty_mem
  have hAppFor : ModelDef M 7 fun xs ↦
      PfaForces M (xs 0).1 (xs 1).1 ∅ fAppValEq
        ![(xs 2).1, (xs 3).1, (xs 4).1, (xs 5).1, (xs 6).1] default :=
    ModelDef.congr (fun xs ↦ by
      refine iff_of_eq (congrArg (fun v ↦ PfaForces M _ _ _ fAppValEq v default) ?_)
      funext i; fin_cases i <;> rfl) <|
      (((uDef_forces_formula fAppValEq).toModelDef hzf).relabel
        ![1, 2, 0, 3, 4, 5, 6, 7]).fix ⟨∅, hrud.empty_mem⟩
  have hwInner : ModelDef M 4 fun xs ↦
      ∃ P le Q leDot, IsStageAt F (xs 0).1 P le Q leDot ∧
        ∃ Q1 K cQ sDot cN hDot, Q1 = insert Q Q ∧ M.HasNameSlice P Q1 K ∧
          (xs 3).1 ∈ K ∧ HasCheckName M Q cQ ∧ sDot = (xs 1).1.prod {∅} ∧
          HasCheckName M (xs 2).1 cN ∧ ZFSet.pair (xs 0).1 hDot ∈ hDotMap ∧
          PfaForces M P le ∅ fAppValEq ![cQ, sDot, cN, hDot, (xs 3).1] default :=
    mDef_stage_ex htr hFM (k := 3) <| ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨Q1, K, cQ, sDot, cN, hDot, hQ1, hNS, hwK, hcQ, hsD, hcN, hhd, hfor⟩
        refine ⟨⟨Q1, hQ1 ▸ hrud.insert_mem (xs 2).2 (xs 2).2⟩, ⟨K, hNS.2.2.1⟩,
          ⟨cQ, (hasCheckName_iff_eq hzf (xs 2).2).mp hcQ ▸
            hzf.pfa_check_mem hrud.empty_mem (xs 2).2⟩,
          ⟨sDot, hsD ▸ hrud.prod_mem (xs 5).2 hSing0M⟩,
          ⟨cN, (hasCheckName_iff_eq hzf (xs 6).2).mp hcN ▸
            hzf.pfa_check_mem hrud.empty_mem (xs 6).2⟩,
          ⟨hDot, pfa_pairR_mem htr (htr.mem_of_mem hhDotMapM hhd)⟩,
          hQ1, hNS, hwK, hcQ, hsD, hcN, hhd, hfor⟩
      · rintro ⟨Q1, K, cQ, sDot, cN, hDot, h⟩
        exact ⟨Q1.1, K.1, cQ.1, sDot.1, cN.1, hDot.1, h⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isInsert.toModelDef htr).relabel ![8, 8, 5]).and <|
        ((uDef_hasNameSlice.toModelDef htr).relabel ![6, 5, 4]).and <|
        (ModelDef.of_mem 13 4).and <|
        ((uDef_hasCheckName.toModelDef htr).relabel ![8, 3]).and <|
        ((((uDef_isProd.toModelDef htr).relabel ![1, 0, 2]).fix ⟨{∅}, hSing0M⟩).relabel
          ![11, 2]).and <|
        ((uDef_hasCheckName.toModelDef htr).relabel ![12, 1]).and <|
        (mDef_pairMem_const htr ⟨hDotMap, hhDotMapM⟩ 10 0).and <|
        (hAppFor.relabel ![6, 7, 3, 2, 1, 0, 13])
  let Rw3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun p0 n y ↦
    ∃ α t, p0 = ZFSet.pair α t ∧
      ∃ P le Q leDot, IsStageAt F α P le Q leDot ∧
        ∃ Q1 K cQ sDot cN hDot, Q1 = insert Q Q ∧ M.HasNameSlice P Q1 K ∧
          y ∈ K ∧ HasCheckName M Q cQ ∧ sDot = t.prod {∅} ∧
          HasCheckName M n cN ∧ ZFSet.pair α hDot ∈ hDotMap ∧
          PfaForces M P le ∅ fAppValEq ![cQ, sDot, cN, hDot, y] default
  let Rw2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ p0 n, w = ZFSet.pair p0 n ∧ Rw3 p0 n y
  have hwDotDef : ModelDef M 2 fun xs ↦ Rw2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := Rw3) <| ModelDef.congr (fun xs ↦ by
      simp only [Rw3, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨α, t, hEq, h⟩ ↦
          ⟨⟨α, pfa_pairL_mem htr (hEq ▸ (xs 0).2)⟩, ⟨t, pfa_pairR_mem htr (hEq ▸ (xs 0).2)⟩,
            hEq, h⟩,
        fun ⟨α, t, hEq, h⟩ ↦ ⟨α.1, t.1, hEq, h⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hwInner.relabel ![1, 0, 3, 4])
  obtain ⟨wDotMap, hwDotMapM, hwDotFunc, hwDotSpec⟩ := exists_choice_default hM
    (hrud.prod_mem (hrud.prod_mem hκM hFinNS1M) hωM) hNS1M hwDotDef
  have hwDotProp : ∀ α ∈ κ.toZFSet, ∀ t ∈ FinNS1, ∀ n : ℕ,
      (∃ w ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1),
        PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
          ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, ZFSet.zfApp hDotMap α, w] default) →
      let w := ZFSet.zfApp wDotMap (ZFSet.pair (ZFSet.pair α t) (n : Ordinal.{u}).toZFSet)
      w ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1) ∧
      PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
        ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
          ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, ZFSet.zfApp hDotMap α, w] default := by
    intro α hα t ht n ⟨w₀, hw₀K, hw₀For⟩
    have hαA := hκSubA α hα
    obtain ⟨hPαM, _, hQαM, _⟩ := hF.stage_mem hαA
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hnM : (n : Ordinal.{u}).toZFSet ∈ M := htr.mem_of_mem hωM hnω
    have hQ1Eq : ((csStageQ F α).rank + 1).toZFSet = insert (csStageQ F α) (csStageQ F α) := by
      rw [Ordinal.toZFSet_add_one, (hQOrd α hαA).toZFSet_rank_eq]
    have hQ1M : ((csStageQ F α).rank + 1).toZFSet ∈ M := hQ1Eq.symm ▸ hrud.insert_mem hQαM hQαM
    have hdom : ZFSet.pair (ZFSet.pair α t) (n : Ordinal.{u}).toZFSet ∈
        (κ.toZFSet.prod FinNS1).prod Ordinal.omega0.toZFSet :=
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, ht⟩, hnω⟩
    obtain ⟨_, _, hEq1, _, _, hEq2, hSt⟩ := (hwDotSpec _ hdom ⟨w₀, hNS1Sub α hα hw₀K,
      ZFSet.pair α t, (n : Ordinal.{u}).toZFSet, rfl, α, t, rfl, (stage_ex_iff hF hαA).mpr
        ⟨_, _, _, _, _, _, rfl, hQ1Eq ▸ (hasNameSlice_iff_eq hzf hPαM hQ1M).mpr rfl, hw₀K,
         (hasCheckName_iff_eq hzf hQαM).mpr rfl, rfl, (hasCheckName_iff_eq hzf hnM).mpr rfl,
         pair_zfApp_mem_of_isFunc hhDotFunc hα, hw₀For⟩⟩).2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq2
    obtain ⟨_, K, cQ, sDot, cN, hDot, rfl, hNS, hwK, hcQ, rfl, hcN, hhd, hFor⟩ :=
      (stage_ex_iff hF hαA).mp hSt
    have hKEq := (hasNameSlice_iff_eq hzf hPαM hQ1M).mp (hQ1Eq.symm ▸ hNS)
    have hcQEq := (hasCheckName_iff_eq hzf hQαM).mp hcQ
    have hcNEq := (hasCheckName_iff_eq hzf hnM).mp hcN
    have hhdEq := (ZFSet.zfApp_eq_of_pair_mem hhDotFunc.isZFPartialFunc hhd).symm
    rw [hKEq] at hwK
    rw [hcQEq, hcNEq, hhdEq] at hFor
    exact ⟨hwK, hFor⟩
  -- 4. Skolem map 3: decWitMap
  have hDecInner : ModelDef M 4 fun xs ↦
      ∃ P le Q leDot, IsStageAt F (xs 0).1 P le Q leDot ∧
        (xs 2).1 ∈ P ∧ (xs 3).1 ∈ Q ∧
        ForcesEq P le (xs 2).1 (xs 1).1 (ZFSet.checkName ∅ (xs 3).1) :=
    mDef_stage_ex htr hFM (k := 3) <|
      (ModelDef.of_mem 6 0).and ((mDef_decCore hzf).relabel ![0, 1, 2, 5, 6, 7])
  let RDec3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun p0 s y ↦
    ∃ α τ, p0 = ZFSet.pair α τ ∧ ∃ P le Q leDot, IsStageAt F α P le Q leDot ∧
      s ∈ P ∧ y ∈ Q ∧ ForcesEq P le s τ (ZFSet.checkName ∅ y)
  let RDec2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ p0 s, w = ZFSet.pair p0 s ∧ RDec3 p0 s y
  have hDecWitDef : ModelDef M 2 fun xs ↦ RDec2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RDec3) <| ModelDef.congr (fun xs ↦ by
      simp only [RDec3, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨α, τ, hEq, h⟩ ↦
          ⟨⟨α, pfa_pairL_mem htr (hEq ▸ (xs 0).2)⟩, ⟨τ, pfa_pairR_mem htr (hEq ▸ (xs 0).2)⟩,
            hEq, h⟩,
        fun ⟨α, τ, hEq, h⟩ ↦ ⟨α.1, τ.1, hEq, h⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hDecInner.relabel ![1, 0, 3, 4])
  obtain ⟨decWitMap, hdecWitM, hdecWitFunc, hdecWitSpec⟩ := exists_choice_default hM
    (hrud.prod_mem (hrud.prod_mem hκM hNS1M) hPκM) hQUnionM hDecWitDef
  have hdecWitProp : ∀ α ∈ κ.toZFSet, ∀ τ ∈ NS1Union, ∀ s ∈ csPoset F α,
      (∃ a ∈ csStageQ F α, ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) →
      let a := ZFSet.zfApp decWitMap (ZFSet.pair (ZFSet.pair α τ) s)
      a ∈ csStageQ F α ∧ ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a) := by
    intro α hα τ hτ s hs ⟨a₀, ha₀Q, ha₀Eq⟩
    have hαA := hκSubA α hα
    have hdom := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hτ⟩, hPsubκ α hαA hs⟩
    obtain ⟨_, _, hEq1, _, _, hEq2, hSt⟩ := (hdecWitSpec _ hdom ⟨a₀, hQUnionSub α hαA ha₀Q,
      ZFSet.pair α τ, s, rfl, α, τ, rfl, (stage_ex_iff hF hαA).mpr ⟨hs, ha₀Q, ha₀Eq⟩⟩).2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq2
    exact ((stage_ex_iff hF hαA).mp hSt).2
  -- 5. Skolem map 4: witMemMap
  have hWitInner : ModelDef M 5 fun xs ↦
      ∃ P le Q leDot, IsStageAt F (xs 0).1 P le Q leDot ∧
        (xs 3).1 ∈ P ∧ (xs 4).1 ∈ (xs 1).1 ∧
        ZFSet.pair (xs 3).1 (ZFSet.zfRestrict (xs 4).1 (xs 0).1) ∈ le ∧
        ∀ τ, ZFSet.pair (xs 0).1 τ ∈ (xs 4).1 →
          ForcesMem P le (xs 3).1 (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 2).1) τ) leDot :=
    mDef_stage_ex htr hFM (k := 4) <|
      (ModelDef.of_mem 7 0).and <| (ModelDef.of_mem 8 5).and <|
        ((mDef_witCore hzf).relabel ![0, 1, 3, 4, 6, 7, 8])
  let RWit3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun p0 s y ↦
    ∃ p1 a, p0 = ZFSet.pair p1 a ∧ ∃ α D, p1 = ZFSet.pair α D ∧
      ∃ P le Q leDot, IsStageAt F α P le Q leDot ∧ s ∈ P ∧ y ∈ D ∧
        ZFSet.pair s (ZFSet.zfRestrict y α) ∈ le ∧
        ∀ τ, ZFSet.pair α τ ∈ y →
          ForcesMem P le s (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) leDot
  let RWit2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ p0 s, w = ZFSet.pair p0 s ∧ RWit3 p0 s y
  have hWitMemDef : ModelDef M 2 fun xs ↦ RWit2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RWit3) <| ModelDef.congr (fun xs ↦ by
      simp only [RWit3, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨p1, a, h1, α, D, h2, h⟩ ↦
          ⟨⟨p1, pfa_pairL_mem htr (h1 ▸ (xs 0).2)⟩, ⟨a, pfa_pairR_mem htr (h1 ▸ (xs 0).2)⟩, h1,
           ⟨α, pfa_pairL_mem htr (h2 ▸ pfa_pairL_mem htr (h1 ▸ (xs 0).2))⟩,
           ⟨D, pfa_pairR_mem htr (h2 ▸ pfa_pairL_mem htr (h1 ▸ (xs 0).2))⟩, h2, h⟩,
        fun ⟨p1, a, h1, α, D, h2, h⟩ ↦ ⟨p1.1, a.1, h1, α.1, D.1, h2, h⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
          (hWitInner.relabel ![1, 0, 2, 5, 6])
  obtain ⟨witMemMap, hwitMemM, hwitMemFunc, hwitMemSpec⟩ := exists_choice_default hM
    (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem hκM hPPκM) hQUnionM) hPκM) hPκM hWitMemDef
  have hwitMemProp : ∀ α ∈ κ.toZFSet, ∀ D ∈ PPκ, ∀ a ∈ QUnion, ∀ s ∈ csPoset F α,
      (∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) s
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) →
      let d := ZFSet.zfApp witMemMap (ZFSet.pair (ZFSet.pair (ZFSet.pair α D) a) s)
      d ∈ D ∧ ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
      ∀ τ, ZFSet.pair α τ ∈ d →
        ForcesMem (csPoset F α) (csLe F α) s
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α) := by
    intro α hα D hD a ha s hs ⟨d₀, hd₀D, hd₀r, hd₀f⟩
    have hαA := hκSubA α hα
    have hDsub := (mem_powersetM_iff.mp hD).1
    have hdom := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hD⟩, ha⟩, hPsubκ α hαA hs⟩
    obtain ⟨_, _, h1, _, _, h2, _, _, h3, hSt⟩ := (hwitMemSpec _ hdom ⟨d₀, hDsub hd₀D,
      _, s, rfl, _, a, rfl, α, D, rfl, (stage_ex_iff hF hαA).mpr ⟨hs, hd₀D, hd₀r, hd₀f⟩⟩).2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h3
    exact ((stage_ex_iff hF hαA).mp hSt).2
  -- 6. Skolem map 5: limWitMap
  have hLimInner : ModelDef M 6 fun xs ↦
      ∃ Pα leα Qα leDotα, IsStageAt F (xs 0).1 Pα leα Qα leDotα ∧
        ∃ Pβ leβ Qβ leDotβ, IsStageAt F (xs 1).1 Pβ leβ Qβ leDotβ ∧
          (xs 5).1 ∈ (xs 3).1 ∧ ZFSet.pair (xs 5).1 (xs 2).1 ∈ leβ ∧
          ZFSet.pair (xs 4).1 (ZFSet.zfRestrict (xs 5).1 (xs 0).1) ∈ leα := by
    have hInner2 : ModelDef M 9 fun ys ↦
        ∃ Pβ leβ Qβ leDotβ, IsStageAt F (ys 0).1 Pβ leβ Qβ leDotβ ∧
          (ys 8).1 ∈ (ys 6).1 ∧ ZFSet.pair (ys 8).1 (ys 5).1 ∈ leβ ∧
          ZFSet.pair (ys 7).1 (ZFSet.zfRestrict (ys 8).1 (ys 4).1) ∈ (ys 2).1 :=
      mDef_stage_ex htr hFM (k := 8) <|
        (ModelDef.of_mem 12 10).and <|
          ((mDef_limCore hzf).relabel ![6, 1, 8, 9, 11, 12])
    exact mDef_stage_ex htr hFM (k := 5) <| hInner2.relabel ![5, 0, 1, 2, 4, 6, 7, 8, 9]
  let RLim3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun p0 s y ↦
    ∃ p1 D, p0 = ZFSet.pair p1 D ∧ ∃ p2 p, p1 = ZFSet.pair p2 p ∧ ∃ α β, p2 = ZFSet.pair α β ∧
      ∃ Pα leα Qα leDotα, IsStageAt F α Pα leα Qα leDotα ∧
        ∃ Pβ leβ Qβ leDotβ, IsStageAt F β Pβ leβ Qβ leDotβ ∧
          y ∈ D ∧ ZFSet.pair y p ∈ leβ ∧ ZFSet.pair s (ZFSet.zfRestrict y α) ∈ leα
  let RLim2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ p0 s, w = ZFSet.pair p0 s ∧ RLim3 p0 s y
  have hLimWitDef : ModelDef M 2 fun xs ↦ RLim2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RLim3) <| ModelDef.congr (fun xs ↦ by
      simp only [RLim3, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨p1, D, h1, p2, p, h2, α, β, h3, h⟩
        have hp1M := pfa_pairL_mem htr (h1 ▸ (xs 0).2)
        have hp2M := pfa_pairL_mem htr (h2 ▸ hp1M)
        exact ⟨⟨p1, hp1M⟩, ⟨D, pfa_pairR_mem htr (h1 ▸ (xs 0).2)⟩, h1,
          ⟨p2, hp2M⟩, ⟨p, pfa_pairR_mem htr (h2 ▸ hp1M)⟩, h2,
          ⟨α, pfa_pairL_mem htr (h3 ▸ hp2M)⟩, ⟨β, pfa_pairR_mem htr (h3 ▸ hp2M)⟩, h3, h⟩
      · rintro ⟨p1, D, h1, p2, p, h2, α, β, h3, h⟩
        exact ⟨p1.1, D.1, h1, p2.1, p.1, h2, α.1, β.1, h3, h⟩) <|
      ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
          ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
            (hLimInner.relabel ![1, 0, 2, 4, 7, 8])
  obtain ⟨limWitMap, hlimWitM, hlimWitFunc, hlimWitSpec⟩ := exists_choice_default hM
    (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem hAM hAM) hPκM) hPPκM) hPκM)
    hPκM hLimWitDef
  have hlimWitProp : ∀ α ∈ A, ∀ β ∈ A, ∀ p ∈ Pκ, ∀ D ∈ PPκ, ∀ s ∈ Pκ,
      (∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
        ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) →
      let d := ZFSet.zfApp limWitMap
        (ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair α β) p) D) s)
      d ∈ D ∧ ZFSet.pair d p ∈ csLe F β ∧
      ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α := by
    intro α hα β hβ p hp D hD s hs ⟨d₀, hd₀D, hd₀p, hd₀s⟩
    have hDsub := (mem_powersetM_iff.mp hD).1
    have hdom := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hβ⟩, hp⟩, hD⟩, hs⟩
    obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, _, h4, hSt⟩ :=
      (hlimWitSpec _ hdom ⟨d₀, hDsub hd₀D, _, s, rfl, _, D, rfl, _, p, rfl, α, β, rfl,
        (stage_ex_iff hF hα).mpr ((stage_ex_iff hF hβ).mpr ⟨hd₀D, hd₀p, hd₀s⟩)⟩).2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h3
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h4
    exact (stage_ex_iff hF hβ).mp ((stage_ex_iff hF hα).mp hSt)
  -- 7. Deterministic maps: csPosetMap, sUnionMap, succMap
  let RP : ZFSet.{u} → ZFSet.{u} → Prop := fun a y ↦
    ∃ P le Q leDot, IsStageAt F a P le Q leDot ∧ y = P
  have hPdef : ModelDef M 2 fun xs ↦ RP (xs 0).1 (xs 1).1 :=
    mDef_stage_ex htr hFM (k := 1)
      (ModelDef.congr (fun _ ↦ Subtype.ext_iff.symm) (ModelDef.of_eq (5 : Fin 6) 0))
  obtain ⟨csPosetMap, hcsPMapM, hcsPMapFunc, hcsPMapMem⟩ :=
    exists_func_on_dom hzf hAM hPPκM hPdef fun γ hγ ↦ by
      refine ⟨csPoset F γ,
        ⟨mem_powersetM_iff.mpr ⟨hPsubκ γ hγ, (hF.stage_mem hγ).1⟩, (stage_ex_iff hF hγ).mpr rfl⟩,
        fun y ⟨_, hy⟩ ↦ (stage_ex_iff hF hγ).mp hy⟩
  have hcsPMapApp : ∀ γ ∈ A, ZFSet.zfApp csPosetMap γ = csPoset F γ := fun γ hγ ↦
    ZFSet.zfApp_eq_of_pair_mem hcsPMapFunc.isZFPartialFunc
      ((hcsPMapMem γ hγ _ (mem_powersetM_iff.mpr ⟨hPsubκ γ hγ, (hF.stage_mem hγ).1⟩)).mpr
        ((stage_ex_iff hF hγ).mpr rfl))
  obtain ⟨sUnionMap, hsUMapM, hsUMapFunc, hsUMapMem⟩ :=
    exists_func_on_dom hzf hAM hAM (R := fun a y ↦ y = ZFSet.sUnion a)
      ((uDef_isSUnion.toModelDef htr).relabel ![0, 1]) fun γ hγ ↦ by
      have hγOrd := hAord.mem hγ
      have hsuA : ZFSet.sUnion γ ∈ A := by
        rcases ord_zero_succ_or_limit hγOrd with rfl | ⟨δ, hδγ, rfl⟩ | ⟨_, hlim⟩
        · rw [ZFSet.sUnion_empty]
          rcases ZFSet.mem_insert_iff.mp hγ with h0 | h0
          · exact h0 ▸ hκA
          · exact ZFSet.mem_insert_iff.mpr (.inr h0)
        · have hEq : ZFSet.sUnion (insert δ δ) = δ := by
            ext z; rw [ZFSet.mem_sUnion]; constructor
            · rintro ⟨w, hw, hzw⟩
              rcases ZFSet.mem_insert_iff.mp hw with rfl | hwδ
              · exact hzw
              · exact (hγOrd.mem hδγ).isTransitive w hwδ hzw
            · intro hz; exact ⟨δ, ZFSet.mem_insert δ δ, hz⟩
          rw [hEq]; exact hAord.isTransitive _ hγ hδγ
        · have hEq : ZFSet.sUnion γ = γ := by
            ext z; rw [ZFSet.mem_sUnion]; constructor
            · rintro ⟨w, hw, hzw⟩; exact hγOrd.isTransitive w hw hzw
            · intro hz; exact ⟨insert z z, hlim z hz, ZFSet.mem_insert z z⟩
          rw [hEq]; exact hγ
      exact ⟨ZFSet.sUnion γ, ⟨hsuA, rfl⟩, fun y ⟨_, hy⟩ ↦ hy⟩
  have hsUMapApp : ∀ γ ∈ A, ZFSet.zfApp sUnionMap γ = ZFSet.sUnion γ := fun γ hγ ↦ by
    obtain ⟨y, hy, _⟩ := hsUMapFunc.2 γ hγ
    have hyA := (ZFSet.pair_mem_prod.mp (hsUMapFunc.1 hy)).2
    have hEq := (hsUMapMem γ hγ y hyA).mp hy
    exact hEq ▸ ZFSet.zfApp_eq_of_pair_mem hsUMapFunc.isZFPartialFunc hy
  obtain ⟨succMap, hsuccMapM, hsuccMapFunc, hsuccMapMem⟩ :=
    exists_func_on_dom hzf hκM hAM (R := fun a y ↦ y = insert a a)
      ((uDef_isInsert.toModelDef htr).relabel ![0, 0, 1]) fun α hα ↦ by
      have hα1A : insert α α ∈ A := by
        obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
        rw [← Ordinal.toZFSet_add_one]
        have hle : β + 1 ≤ κ := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hβκ
        rw [ZFSet.mem_insert_iff]
        rcases eq_or_lt_of_le hle with h | h
        · exact .inl (congrArg Ordinal.toZFSet h)
        · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
      exact ⟨insert α α, ⟨hα1A, rfl⟩, fun y ⟨_, hy⟩ ↦ hy⟩
  have hsuccMapApp : ∀ α ∈ κ.toZFSet, ZFSet.zfApp succMap α = insert α α := fun α hα ↦ by
    obtain ⟨y, hy, _⟩ := hsuccMapFunc.2 α hα
    have hyA := (ZFSet.pair_mem_prod.mp (hsuccMapFunc.1 hy)).2
    have hEq := (hsuccMapMem α hα y hyA).mp hy
    exact hEq ▸ ZFSet.zfApp_eq_of_pair_mem hsuccMapFunc.isZFPartialFunc hy
  -- 8. Deterministic dense-set maps: projDenseMap, decideOrdMap, projWitMap, limProjMap
  have hProjElem : ModelDef M 7 fun xs ↦
      ∃ a ∈ (xs 2).1, ∃ r ∈ (xs 0).1,
        (xs 6).1 = ZFSet.pair (ZFSet.checkName ∅ a) r ∧
        ∃ d ∈ (xs 5).1, ZFSet.pair r (ZFSet.zfRestrict d (xs 4).1) ∈ (xs 1).1 ∧
          ∀ τ, ZFSet.pair (xs 4).1 τ ∈ d →
            ForcesMem (xs 0).1 (xs 1).1 r (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (xs 3).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, haQ, r, hrP, hz, d, hdD, hcor⟩
        have haM := htr.mem_of_mem (xs 2).2 haQ
        exact ⟨⟨a, haM⟩, haQ, ⟨r, htr.mem_of_mem (xs 0).2 hrP⟩, hrP,
          ⟨ZFSet.checkName ∅ a, hzf.pfa_check_mem hrud.empty_mem haM⟩,
          (hasCheckName_iff_eq hzf haM).mpr rfl, hz,
          ⟨d, htr.mem_of_mem (xs 5).2 hdD⟩, hdD, hcor⟩
      · rintro ⟨a, haQ, r, hrP, ca, hca, hz, d, hdD, hcor⟩
        have hcaEq := (hasCheckName_iff_eq hzf a.2).mp hca
        exact ⟨a.1, haQ, r.1, hrP, hcaEq ▸ hz, d.1, hdD, hcor⟩) <|
      ModelDef.ex <| (ModelDef.of_mem 0 3).and <|
      ModelDef.ex <| (ModelDef.of_mem 0 2).and <|
      ModelDef.ex <| ((uDef_hasCheckName.toModelDef htr).relabel ![2, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![0, 1, 9]).and <|
      ModelDef.ex <| (ModelDef.of_mem 0 9).and <|
        ((mDef_witCore hzf).relabel ![4, 5, 7, 8, 3, 2, 0])
  let RProj3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun α D y ↦
    ∃ P le Q leDot, IsStageAt F α P le Q leDot ∧
      ∀ z, z ∈ y ↔ ∃ a ∈ Q, ∃ r ∈ P,
        z = ZFSet.pair (ZFSet.checkName ∅ a) r ∧
        ∃ d ∈ D, ZFSet.pair r (ZFSet.zfRestrict d α) ∈ le ∧
          ∀ τ, ZFSet.pair α τ ∈ d →
            ForcesMem P le r (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) leDot
  let RProj2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ α D, w = ZFSet.pair α D ∧ RProj3 α D y
  have hProjDef : ModelDef M 2 fun xs ↦ RProj2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RProj3) <| mDef_stage_ex htr hFM (k := 2) <|
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h z; exact h z.1
        · intro h z
          constructor
          · intro hz; exact (h ⟨z, htr.mem_of_mem (xs 6).2 hz⟩).mp hz
          · intro hex
            obtain ⟨a, haQ, r, hrP, hzEq, hrest⟩ := hex
            have hzM := hrud.pair_mem (hzf.pfa_check_mem hrud.empty_mem
              (htr.mem_of_mem (xs 2).2 haQ)) (htr.mem_of_mem (xs 0).2 hrP)
            exact (h ⟨z, hzEq ▸ hzM⟩).mpr ⟨a, haQ, r, hrP, hzEq, hrest⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 7).iff (hProjElem.relabel ![1, 2, 3, 4, 5, 6, 0])
  have hProjIff : ∀ α D z, z ∈ projDenseName F α D ↔ ∃ a ∈ csStageQ F α, ∃ r ∈ csPoset F α,
      z = ZFSet.pair (ZFSet.checkName ∅ a) r ∧
      ∃ d ∈ D, ZFSet.pair r (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d → ForcesMem (csPoset F α) (csLe F α) r
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α) := fun α D z ↦ by
    rw [mem_projDenseName_iff]
    exact ⟨fun ⟨a, r, hz, haQ, hrP, h⟩ ↦ ⟨a, haQ, r, hrP, hz, h⟩,
      fun ⟨a, haQ, r, hrP, hz, h⟩ ↦ ⟨a, r, hz, haQ, hrP, h⟩⟩
  obtain ⟨projDenseMap, hprojDMapM, hprojDMapFunc, hprojDMapMem⟩ :=
    exists_func_replacement hzf (hrud.prod_mem hκM hPPκM) hProjDef fun w hw ↦ by
      obtain ⟨α, hα, D, hD, rfl⟩ := ZFSet.mem_prod.mp hw
      have hαA := hκSubA α hα
      have hDM := (mem_powersetM_iff.mp hD).2
      refine ⟨projDenseName F α D,
        ⟨hF.projDenseName_mem hzf hFM hαA hDM, α, D, rfl,
          (stage_ex_iff hF hαA).mpr (hProjIff α D)⟩, ?_⟩
      rintro Y ⟨_, α', D', hEq, hSt⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hY := (stage_ex_iff hF hαA).mp hSt
      exact ZFSet.ext fun z ↦ (hY z).trans (hProjIff α D z).symm
  have hprojDMapApp : ∀ α ∈ κ.toZFSet, ∀ D ∈ PPκ,
      ZFSet.zfApp projDenseMap (ZFSet.pair α D) = projDenseName F α D := fun α hα D hD ↦ by
    have hαA := hκSubA α hα
    have hDM := (mem_powersetM_iff.mp hD).2
    have hmem := (hprojDMapMem _ (ZFSet.pair_mem_prod.mpr ⟨hα, hD⟩) _
      (hF.projDenseName_mem hzf hFM hαA hDM)).mpr
      ⟨α, D, rfl, (stage_ex_iff hF hαA).mpr (hProjIff α D)⟩
    exact ZFSet.zfApp_eq_of_pair_mem hprojDMapFunc.isZFPartialFunc hmem
  have hDecEx : ModelDef M 5 fun xs ↦
      ∃ a ∈ (xs 2).1, ForcesEq (xs 0).1 (xs 1).1 (xs 4).1 (xs 3).1 (ZFSet.checkName ∅ a) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨a, haQ, hEq⟩ ↦ ⟨⟨a, htr.mem_of_mem (xs 2).2 haQ⟩, haQ, hEq⟩,
        fun ⟨a, haQ, hEq⟩ ↦ ⟨a.1, haQ, hEq⟩⟩) <|
      ModelDef.ex ((mDef_decCore hzf).relabel ![1, 2, 3, 4, 5, 0])
  let RDecD3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun α τ y ↦
    ∃ P le Q leDot, IsStageAt F α P le Q leDot ∧
      ∀ s, s ∈ y ↔ s ∈ P ∧
        ((∃ a ∈ Q, ForcesEq P le s τ (ZFSet.checkName ∅ a)) ∨
         (∀ s' ∈ P, ZFSet.pair s' s ∈ le →
           ¬ ∃ a ∈ Q, ForcesEq P le s' τ (ZFSet.checkName ∅ a)))
  let RDecD2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ α τ, w = ZFSet.pair α τ ∧ RDecD3 α τ y
  have hDecDenseDef : ModelDef M 2 fun xs ↦ RDecD2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RDecD3) <| mDef_stage_ex htr hFM (k := 2) <|
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h s
          have h1 := h s.1
          exact ⟨fun hs ↦ ⟨(h1.mp hs).1, (h1.mp hs).2.imp id fun hno s' hs'P hs's ↦
              hno s'.1 hs'P hs's⟩,
            fun ⟨hsP, hor⟩ ↦ h1.mpr ⟨hsP, hor.imp id fun hno s' hs'P hs's ↦
              hno ⟨s', htr.mem_of_mem (xs 0).2 hs'P⟩ hs'P hs's⟩⟩
        · intro h s
          constructor
          · intro hs
            have h1 := (h ⟨s, htr.mem_of_mem (xs 6).2 hs⟩).mp hs
            exact ⟨h1.1, h1.2.imp id fun hno s' hs'P hs's ↦
              hno ⟨s', htr.mem_of_mem (xs 0).2 hs'P⟩ hs'P hs's⟩
          · rintro ⟨hsP, hor⟩
            exact (h ⟨s, htr.mem_of_mem (xs 0).2 hsP⟩).mpr
              ⟨hsP, hor.imp id fun hno s' hs'P hs's ↦ hno s'.1 hs'P hs's⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 7).iff <|
          (ModelDef.of_mem 0 1).and <| (hDecEx.relabel ![1, 2, 3, 6, 0]).or <|
            ModelDef.all <| (ModelDef.of_mem 0 2).imp <|
              ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 3]).imp <|
                (hDecEx.relabel ![2, 3, 4, 7, 0]).not
  obtain ⟨decideOrdMap, hdecOMapM, hdecOMapFunc, hdecOMapMem⟩ :=
    exists_func_on_dom hzf (hrud.prod_mem hκM hNS1M) hPPκM hDecDenseDef fun w hw ↦ by
      obtain ⟨α, hα, τ, hτ, rfl⟩ := ZFSet.mem_prod.mp hw
      have hαA := hκSubA α hα
      obtain ⟨hPαM, hleαM, hQαM, _⟩ := hF.stage_mem hαA
      have hτM := htr.mem_of_mem hNS1M hτ
      have hDM := hzf.decideOrdDense_mem hPαM hleαM hQαM hτM
      have hIff : ∀ s, s ∈ decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ ↔
          s ∈ csPoset F α ∧ ((∃ a ∈ csStageQ F α,
              ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) ∨
            (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
              ¬ ∃ a ∈ csStageQ F α,
                ForcesEq (csPoset F α) (csLe F α) s' τ (ZFSet.checkName ∅ a))) := fun s ↦ by
        rw [mem_decideOrdDense_iff]
        refine and_congr_right fun _ ↦ or_congr_right ?_
        constructor
        · intro h s' hs'P hs's ⟨a, haQ, hEq⟩; exact h s' hs'P hs's a haQ hEq
        · intro h s' hs'P hs's a haQ hEq; exact h s' hs'P hs's ⟨a, haQ, hEq⟩
      refine ⟨decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ,
        ⟨mem_powersetM_iff.mpr ⟨fun z hz ↦ hPsubκ α hαA (ZFSet.sep_subset hz), hDM⟩,
         α, τ, rfl, (stage_ex_iff hF hαA).mpr hIff⟩, ?_⟩
      rintro Y ⟨_, α', τ', hEq, hSt⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ZFSet.ext fun s ↦ ((stage_ex_iff hF hαA).mp hSt s).trans (hIff s).symm
  have hdecOMapApp : ∀ α ∈ κ.toZFSet, ∀ τ ∈ NS1Union,
      ZFSet.zfApp decideOrdMap (ZFSet.pair α τ) =
        decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ := fun α hα τ hτ ↦ by
    have hαA := hκSubA α hα
    obtain ⟨hPαM, hleαM, hQαM, _⟩ := hF.stage_mem hαA
    have hPH : decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ ∈ PPκ :=
      mem_powersetM_iff.mpr ⟨fun z hz ↦ hPsubκ α hαA (ZFSet.sep_subset hz),
        hzf.decideOrdDense_mem hPαM hleαM hQαM (htr.mem_of_mem hNS1M hτ)⟩
    have hmem := (hdecOMapMem _ (ZFSet.pair_mem_prod.mpr ⟨hα, hτ⟩) _ hPH).mpr
      ⟨α, τ, rfl, (stage_ex_iff hF hαA).mpr fun s ↦ by
        rw [mem_decideOrdDense_iff]
        refine and_congr_right fun _ ↦ or_congr_right
          ⟨fun h s' hs'P hs's ⟨a, haQ, hEq⟩ ↦ h s' hs'P hs's a haQ hEq,
           fun h s' hs'P hs's a haQ hEq ↦ h s' hs'P hs's ⟨a, haQ, hEq⟩⟩⟩
    exact ZFSet.zfApp_eq_of_pair_mem hdecOMapFunc.isZFPartialFunc hmem
  have hWitEx : ModelDef M 7 fun xs ↦
      ∃ d ∈ (xs 4).1, ZFSet.pair (xs 6).1 (ZFSet.zfRestrict d (xs 3).1) ∈ (xs 1).1 ∧
        ∀ τ, ZFSet.pair (xs 3).1 τ ∈ d →
          ForcesMem (xs 0).1 (xs 1).1 (xs 6).1
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 5).1) τ) (xs 2).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨d, hdD, hc⟩ ↦ ⟨⟨d, htr.mem_of_mem (xs 4).2 hdD⟩, hdD, hc⟩,
        fun ⟨d, hdD, hc⟩ ↦ ⟨d.1, hdD, hc⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem 0 5).and ((mDef_witCore hzf).relabel ![1, 2, 3, 4, 6, 7, 0])
  have hProjWitInner : ModelDef M 4 fun xs ↦
      ∃ P le Q leDot, IsStageAt F (xs 0).1 P le Q leDot ∧
        ∀ s, s ∈ (xs 3).1 ↔ s ∈ P ∧
          ((∃ d ∈ (xs 1).1, ZFSet.pair s (ZFSet.zfRestrict d (xs 0).1) ∈ le ∧
              ∀ τ, ZFSet.pair (xs 0).1 τ ∈ d →
                ForcesMem P le s (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 2).1) τ) leDot) ∨
           (∀ s' ∈ P, ZFSet.pair s' s ∈ le →
              ¬ ∃ d ∈ (xs 1).1, ZFSet.pair s' (ZFSet.zfRestrict d (xs 0).1) ∈ le ∧
                ∀ τ, ZFSet.pair (xs 0).1 τ ∈ d →
                  ForcesMem P le s' (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (xs 2).1) τ) leDot)) :=
    mDef_stage_ex htr hFM (k := 3) <|
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h s
          have h1 := h s.1
          exact ⟨fun hs ↦ ⟨(h1.mp hs).1, (h1.mp hs).2.imp id fun hno s' hs'P hs's ↦
              hno s'.1 hs'P hs's⟩,
            fun ⟨hsP, hor⟩ ↦ h1.mpr ⟨hsP, hor.imp id fun hno s' hs'P hs's ↦
              hno ⟨s', htr.mem_of_mem (xs 0).2 hs'P⟩ hs'P hs's⟩⟩
        · intro h s
          constructor
          · intro hs
            have h1 := (h ⟨s, htr.mem_of_mem (xs 7).2 hs⟩).mp hs
            exact ⟨h1.1, h1.2.imp id fun hno s' hs'P hs's ↦
              hno ⟨s', htr.mem_of_mem (xs 0).2 hs'P⟩ hs'P hs's⟩
          · rintro ⟨hsP, hor⟩
            exact (h ⟨s, htr.mem_of_mem (xs 0).2 hsP⟩).mpr
              ⟨hsP, hor.imp id fun hno s' hs'P hs's ↦ hno s'.1 hs'P hs's⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 8).iff <|
          (ModelDef.of_mem 0 1).and <| (hWitEx.relabel ![1, 2, 4, 5, 6, 7, 0]).or <|
            ModelDef.all <| (ModelDef.of_mem 0 2).imp <|
              ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 3]).imp <|
                (hWitEx.relabel ![2, 3, 5, 6, 7, 8, 0]).not
  let RProjW3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun p0 a y ↦
    ∃ α D, p0 = ZFSet.pair α D ∧
      ∃ P le Q leDot, IsStageAt F α P le Q leDot ∧
        ∀ s, s ∈ y ↔ s ∈ P ∧
          ((∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ le ∧
              ∀ τ, ZFSet.pair α τ ∈ d →
                ForcesMem P le s (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) leDot) ∨
           (∀ s' ∈ P, ZFSet.pair s' s ∈ le →
              ¬ ∃ d ∈ D, ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ le ∧
                ∀ τ, ZFSet.pair α τ ∈ d →
                  ForcesMem P le s' (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) leDot))
  let RProjW2 : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun w y ↦ ∃ p0 a, w = ZFSet.pair p0 a ∧ RProjW3 p0 a y
  have hProjWitDef : ModelDef M 2 fun xs ↦ RProjW2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RProjW3) <| ModelDef.congr (fun xs ↦ by
      simp only [RProjW3, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨α, D, hEq, h⟩ ↦
          ⟨⟨α, pfa_pairL_mem htr (hEq ▸ (xs 0).2)⟩, ⟨D, pfa_pairR_mem htr (hEq ▸ (xs 0).2)⟩,
            hEq, h⟩,
        fun ⟨α, D, hEq, h⟩ ↦ ⟨α.1, D.1, hEq, h⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hProjWitInner.relabel ![1, 0, 3, 4])
  have hPWiff : ∀ α D a s, s ∈ projWitDense F α D a ↔
      s ∈ csPoset F α ∧
        ((∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
            ∀ τ, ZFSet.pair α τ ∈ d →
              ForcesMem (csPoset F α) (csLe F α) s
                (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) ∨
         (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
            ¬ ∃ d ∈ D, ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α ∧
              ∀ τ, ZFSet.pair α τ ∈ d →
                ForcesMem (csPoset F α) (csLe F α) s'
                  (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α))) := fun α D a s ↦ by
    rw [mem_projWitDense_iff]
    refine and_congr_right fun _ ↦ or_congr_right ?_
    constructor
    · intro h s' hs'P hs's ⟨d, hdD, hs'd, hfor⟩
      obtain ⟨τ, hατ, hnot⟩ := h s' hs'P hs's d hdD hs'd
      exact hnot (hfor τ hατ)
    · intro h s' hs'P hs's d hdD hs'd
      by_contra hAll
      refine h s' hs'P hs's ⟨d, hdD, hs'd, fun τ hατ ↦ ?_⟩
      by_contra hnot; exact hAll ⟨τ, hατ, hnot⟩
  obtain ⟨projWitMap, hprojWMapM, hprojWMapFunc, hprojWMapMem⟩ := exists_func_on_dom hzf
    (hrud.prod_mem (hrud.prod_mem hκM hPPκM) hQUnionM) hPPκM hProjWitDef fun w hw ↦ by
      obtain ⟨p0, hp0, a, ha, rfl⟩ := ZFSet.mem_prod.mp hw
      obtain ⟨α, hα, D, hD, rfl⟩ := ZFSet.mem_prod.mp hp0
      have hαA := hκSubA α hα
      have hPH : projWitDense F α D a ∈ PPκ := mem_powersetM_iff.mpr
        ⟨fun z hz ↦ hPsubκ α hαA (ZFSet.sep_subset hz),
         hF.projWitDense_mem hzf hFM hαA (mem_powersetM_iff.mp hD).2 (htr.mem_of_mem hQUnionM ha)⟩
      refine ⟨projWitDense F α D a,
        ⟨hPH, _, a, rfl, α, D, rfl, (stage_ex_iff hF hαA).mpr (hPWiff α D a)⟩, ?_⟩
      rintro Y ⟨_, _, _, h1, _, _, h2, hSt⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
      exact ZFSet.ext fun s ↦ ((stage_ex_iff hF hαA).mp hSt s).trans (hPWiff α D a s).symm
  have hprojWMapApp : ∀ α ∈ κ.toZFSet, ∀ D ∈ PPκ, ∀ a ∈ QUnion,
      ZFSet.zfApp projWitMap (ZFSet.pair (ZFSet.pair α D) a) = projWitDense F α D a := by
    intro α hα D hD a ha
    have hαA := hκSubA α hα
    have hPH : projWitDense F α D a ∈ PPκ := mem_powersetM_iff.mpr
      ⟨fun z hz ↦ hPsubκ α hαA (ZFSet.sep_subset hz),
       hF.projWitDense_mem hzf hFM hαA (mem_powersetM_iff.mp hD).2 (htr.mem_of_mem hQUnionM ha)⟩
    have hmem := (hprojWMapMem _ (ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hD⟩, ha⟩) _ hPH).mpr
      ⟨_, a, rfl, α, D, rfl, (stage_ex_iff hF hαA).mpr (hPWiff α D a)⟩
    exact ZFSet.zfApp_eq_of_pair_mem hprojWMapFunc.isZFPartialFunc hmem
  have hLimEx : ModelDef M 6 fun xs ↦
      ∃ d ∈ (xs 4).1, ZFSet.pair d (xs 3).1 ∈ (xs 1).1 ∧
        ZFSet.pair (xs 5).1 (ZFSet.zfRestrict d (xs 2).1) ∈ (xs 0).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨d, hdD, hc⟩ ↦ ⟨⟨d, htr.mem_of_mem (xs 4).2 hdD⟩, hdD, hc⟩,
        fun ⟨d, hdD, hc⟩ ↦ ⟨d.1, hdD, hc⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem 0 5).and ((mDef_limCore hzf).relabel ![1, 2, 3, 4, 6, 0])
  have hLimProjInner : ModelDef M 5 fun xs ↦
      ∃ Pα leα Qα leDotα, IsStageAt F (xs 0).1 Pα leα Qα leDotα ∧
        ∃ Pβ leβ Qβ leDotβ, IsStageAt F (xs 1).1 Pβ leβ Qβ leDotβ ∧
          ∀ s, s ∈ (xs 4).1 ↔ s ∈ Pα ∧
            ((∃ d ∈ (xs 3).1, ZFSet.pair d (xs 2).1 ∈ leβ ∧
                ZFSet.pair s (ZFSet.zfRestrict d (xs 0).1) ∈ leα) ∨
             (∀ s' ∈ Pα, ZFSet.pair s' s ∈ leα →
                ¬ ∃ d ∈ (xs 3).1, ZFSet.pair d (xs 2).1 ∈ leβ ∧
                  ZFSet.pair s' (ZFSet.zfRestrict d (xs 0).1) ∈ leα)) := by
    have hInner2 : ModelDef M 8 fun ys ↦
        ∃ Pβ leβ Qβ leDotβ, IsStageAt F (ys 0).1 Pβ leβ Qβ leDotβ ∧
          ∀ s, s ∈ (ys 7).1 ↔ s ∈ (ys 1).1 ∧
            ((∃ d ∈ (ys 6).1, ZFSet.pair d (ys 5).1 ∈ leβ ∧
                ZFSet.pair s (ZFSet.zfRestrict d (ys 4).1) ∈ (ys 2).1) ∨
             (∀ s' ∈ (ys 1).1, ZFSet.pair s' s ∈ (ys 2).1 →
                ¬ ∃ d ∈ (ys 6).1, ZFSet.pair d (ys 5).1 ∈ leβ ∧
                  ZFSet.pair s' (ZFSet.zfRestrict d (ys 4).1) ∈ (ys 2).1)) :=
      mDef_stage_ex htr hFM (k := 7) <| ModelDef.congr (fun ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · intro h s
          have h1 := h s.1
          exact ⟨fun hs ↦ ⟨(h1.mp hs).1, (h1.mp hs).2.imp id fun hno s' hs'P hs's ↦
              hno s'.1 hs'P hs's⟩,
            fun ⟨hsP, hor⟩ ↦ h1.mpr ⟨hsP, hor.imp id fun hno s' hs'P hs's ↦
              hno ⟨s', htr.mem_of_mem (ys 5).2 hs'P⟩ hs'P hs's⟩⟩
        · intro h s
          constructor
          · intro hs
            have h1 := (h ⟨s, htr.mem_of_mem (ys 11).2 hs⟩).mp hs
            exact ⟨h1.1, h1.2.imp id fun hno s' hs'P hs's ↦
              hno ⟨s', htr.mem_of_mem (ys 5).2 hs'P⟩ hs'P hs's⟩
          · rintro ⟨hsP, hor⟩
            exact (h ⟨s, htr.mem_of_mem (ys 5).2 hsP⟩).mpr
              ⟨hsP, hor.imp id fun hno s' hs'P hs's ↦ hno s'.1 hs'P hs's⟩) <|
        ModelDef.all <| (ModelDef.of_mem 0 12).iff <|
          (ModelDef.of_mem 0 6).and <| (hLimEx.relabel ![7, 2, 9, 10, 11, 0]).or <|
            ModelDef.all <| (ModelDef.of_mem 0 7).imp <|
              ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 8]).imp <|
                (hLimEx.relabel ![8, 3, 10, 11, 12, 0]).not
    exact mDef_stage_ex htr hFM (k := 4) <| hInner2.relabel ![5, 0, 1, 2, 4, 6, 7, 8]
  let RLimP3 : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun p0 D y ↦
    ∃ p1 p, p0 = ZFSet.pair p1 p ∧ ∃ α β, p1 = ZFSet.pair α β ∧
      ∃ Pα leα Qα leDotα, IsStageAt F α Pα leα Qα leDotα ∧
        ∃ Pβ leβ Qβ leDotβ, IsStageAt F β Pβ leβ Qβ leDotβ ∧
          ∀ s, s ∈ y ↔ s ∈ Pα ∧
            ((∃ d ∈ D, ZFSet.pair d p ∈ leβ ∧
                ZFSet.pair s (ZFSet.zfRestrict d α) ∈ leα) ∨
             (∀ s' ∈ Pα, ZFSet.pair s' s ∈ leα →
                ¬ ∃ d ∈ D, ZFSet.pair d p ∈ leβ ∧
                  ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ leα))
  let RLimP2 : ZFSet.{u} → ZFSet.{u} → Prop := fun w y ↦ ∃ p0 D, w = ZFSet.pair p0 D ∧ RLimP3 p0 D y
  have hLimProjDef : ModelDef M 2 fun xs ↦ RLimP2 (xs 0).1 (xs 1).1 :=
    mDef_on_pair htr (R := RLimP3) <| ModelDef.congr (fun xs ↦ by
      simp only [RLimP3, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨p1, p, h1, α, β, h2, h⟩
        have hp1M := pfa_pairL_mem htr (h1 ▸ (xs 0).2)
        exact ⟨⟨p1, hp1M⟩, ⟨p, pfa_pairR_mem htr (h1 ▸ (xs 0).2)⟩, h1,
          ⟨α, pfa_pairL_mem htr (h2 ▸ hp1M)⟩, ⟨β, pfa_pairR_mem htr (h2 ▸ hp1M)⟩, h2, h⟩
      · rintro ⟨p1, p, h1, α, β, h2, h⟩; exact ⟨p1.1, p.1, h1, α.1, β.1, h2, h⟩) <|
      ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
          (hLimProjInner.relabel ![1, 0, 2, 5, 6])
  have hLPiff : ∀ α β p D s, s ∈ limProjDense F α β p D ↔
      s ∈ csPoset F α ∧
        ((∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
            ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α) ∨
         (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
            ¬ ∃ d ∈ D, ZFSet.pair d p ∈ csLe F β ∧
              ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α)) := fun α β p D s ↦ by
    rw [mem_limProjDense_iff]
    refine and_congr_right fun _ ↦ or_congr_right ?_
    exact ⟨fun h s' hs'P hs's ⟨d, hdD, hdp, hs'd⟩ ↦ h s' hs'P hs's d hdD hdp hs'd,
      fun h s' hs'P hs's d hdD hdp hs'd ↦ h s' hs'P hs's ⟨d, hdD, hdp, hs'd⟩⟩
  obtain ⟨limProjMap, hlimPMapM, hlimPMapFunc, hlimPMapMem⟩ := exists_func_on_dom hzf
    (hrud.prod_mem (hrud.prod_mem (hrud.prod_mem hAM hAM) hPκM) hPPκM) hPPκM hLimProjDef
    fun w hw ↦ by
      obtain ⟨p0, hp0, D, hD, rfl⟩ := ZFSet.mem_prod.mp hw
      obtain ⟨p1, hp1, p, hp, rfl⟩ := ZFSet.mem_prod.mp hp0
      obtain ⟨α, hα, β, hβ, rfl⟩ := ZFSet.mem_prod.mp hp1
      have hPH : limProjDense F α β p D ∈ PPκ := mem_powersetM_iff.mpr
        ⟨fun z hz ↦ hPsubκ α hα (ZFSet.sep_subset hz),
         hF.limProjDense_mem hzf hFM hα hβ (htr.mem_of_mem hPκM hp) (mem_powersetM_iff.mp hD).2⟩
      refine ⟨limProjDense F α β p D,
        ⟨hPH, _, D, rfl, _, p, rfl, α, β, rfl,
          (stage_ex_iff hF hα).mpr ((stage_ex_iff hF hβ).mpr (hLPiff α β p D))⟩, ?_⟩
      rintro Y ⟨_, _, _, h1, _, _, h2, _, _, h3, hSt⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h3
      exact ZFSet.ext fun s ↦
        ((stage_ex_iff hF hβ).mp ((stage_ex_iff hF hα).mp hSt) s).trans (hLPiff α β p D s).symm
  have hlimPMapApp : ∀ α ∈ A, ∀ β ∈ A, ∀ p ∈ Pκ, ∀ D ∈ PPκ,
      ZFSet.zfApp limProjMap (ZFSet.pair (ZFSet.pair (ZFSet.pair α β) p) D) =
        limProjDense F α β p D := by
    intro α hα β hβ p hp D hD
    have hPH : limProjDense F α β p D ∈ PPκ := mem_powersetM_iff.mpr
      ⟨fun z hz ↦ hPsubκ α hα (ZFSet.sep_subset hz),
       hF.limProjDense_mem hzf hFM hα hβ (htr.mem_of_mem hPκM hp) (mem_powersetM_iff.mp hD).2⟩
    have hmem := (hlimPMapMem _ (ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hα, hβ⟩, hp⟩, hD⟩) _ hPH).mpr
      ⟨_, D, rfl, _, p, rfl, α, β, rfl,
        (stage_ex_iff hF hα).mpr ((stage_ex_iff hF hβ).mpr (hLPiff α β p D))⟩
    exact ZFSet.zfApp_eq_of_pair_mem hlimPMapFunc.isZFPartialFunc hmem
  exact ⟨QUnion, hQUnionM, NS1Union, hNS1M, ClubUnion, hClubM,
    hQUnionSub, hNS1Sub, hClubSub,
    hDotMap, hhDotMapM, hhDotFunc, hhDotProp,
    wDotMap, hwDotMapM, hwDotFunc, hwDotProp,
    decWitMap, hdecWitM, hdecWitFunc, hdecWitProp,
    witMemMap, hwitMemM, hwitMemFunc, hwitMemProp,
    limWitMap, hlimWitM, hlimWitFunc, hlimWitProp,
    csPosetMap, hcsPMapM, hcsPMapFunc, hcsPMapApp,
    sUnionMap, hsUMapM, hsUMapFunc, hsUMapApp,
    succMap, hsuccMapM, hsuccMapFunc, hsuccMapApp,
    projDenseMap, hprojDMapM, hprojDMapFunc, hprojDMapApp,
    decideOrdMap, hdecOMapM, hdecOMapFunc, hdecOMapApp,
    projWitMap, hprojWMapM, hprojWMapFunc, hprojWMapApp,
    limProjMap, hlimPMapM, hlimPMapFunc, hlimPMapApp⟩

end IterMaps

end ZFClass
