module

public import PaperLib.SetTheory.IteratedProperForcing.IterStage

/-!
# Countable-Support Proper Forcing Iteration: Construction

This module constructs the length-`κ` countable-support forcing iteration inside any transitive
`ZF`/`ZFC` model `M` and proves that every stage produces a valid forcing poset and name poset:

1. **Pair projections, stage accessors, and `IsClassCSIter`**:
   - `zfFst`, `zfSnd`, `csPoset`, `csLe`, `csStageQ`, `csStageLe`
   - `IsClassCSIter` and its `UniformDef IsTransitiveClass` witness `uDef_isClassCSIter`
2. **Concrete step poset and transfinite recursion**:
   - `csCoordSpace`, `csPosetOf`, `csLeOf`, membership in `M`, `hasCSPoset_iff_eq`
   - `IsZFModel.existsUnique_hasCSIterStep`, `IsZFModel.exists_csIter`, `IsZFModel.csIter_unique`
3. **Forcing poset and name poset verification**:
   - `IsClassCSIter.mem_csPoset_iff`, `IsClassCSIter.pair_mem_csLe_iff`
   - `IsClassCSIter.zfRestrict_mem_csPoset`, `IsClassCSIter.zfRestrict_pair_mem_csLe`
   - `IsClassCSIter.isZFForcingPoset_and_isNamePoset`
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. Pair Projections, Stage Accessors, and `IsClassCSIter` -/

section CSIterDef

/-- First projection of a Kuratowski ordered pair (defaulting to `∅` on non-pairs). -/
noncomputable def zfFst (w : ZFSet.{u}) : ZFSet.{u} :=
  @Classical.epsilon ZFSet.{u} ⟨∅⟩ fun a ↦ ∃ b, w = ZFSet.pair a b

/-- Second projection of a Kuratowski ordered pair (defaulting to `∅` on non-pairs). -/
noncomputable def zfSnd (w : ZFSet.{u}) : ZFSet.{u} :=
  @Classical.epsilon ZFSet.{u} ⟨∅⟩ fun b ↦ ∃ a, w = ZFSet.pair a b

@[simp]
theorem zfFst_pair (a b : ZFSet.{u}) : zfFst (ZFSet.pair a b) = a := by
  have hex : ∃ a', ∃ b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  obtain ⟨_, hb'⟩ := Classical.epsilon_spec hex
  exact (ZFSet.pair_injective hb').1.symm

@[simp]
theorem zfSnd_pair (a b : ZFSet.{u}) : zfSnd (ZFSet.pair a b) = b := by
  have hex : ∃ b', ∃ a', ZFSet.pair a b = ZFSet.pair a' b' := ⟨b, a, rfl⟩
  obtain ⟨_, ha'⟩ := Classical.epsilon_spec hex
  exact (ZFSet.pair_injective ha').2.symm

/-- Carrier `P_α` of stage `α` in a countable-support iteration table `F`. -/
noncomputable def csPoset (F α : ZFSet.{u}) : ZFSet.{u} :=
  zfFst (zfFst (ZFSet.zfApp F α))

/-- Order `le_α` of stage `α` in a countable-support iteration table `F`. -/
noncomputable def csLe (F α : ZFSet.{u}) : ZFSet.{u} :=
  zfSnd (zfFst (ZFSet.zfApp F α))

/-- Iterand carrier `Q_α` of stage `α` in a countable-support iteration table `F`. -/
noncomputable def csStageQ (F α : ZFSet.{u}) : ZFSet.{u} :=
  zfFst (zfSnd (ZFSet.zfApp F α))

/-- Iterand name order `leDot_α` of stage `α` in a countable-support iteration table `F`. -/
noncomputable def csStageLe (F α : ZFSet.{u}) : ZFSet.{u} :=
  zfSnd (zfSnd (ZFSet.zfApp F α))

theorem csPoset_of_isStageAt {F α Pα leα Qα leDotα : ZFSet.{u}}
    (hpf : ZFSet.IsZFPartialFunc F) (hst : IsStageAt F α Pα leα Qα leDotα) :
    csPoset F α = Pα := by
  rw [csPoset, ZFSet.zfApp_eq_of_pair_mem hpf hst, zfFst_pair, zfFst_pair]

theorem csLe_of_isStageAt {F α Pα leα Qα leDotα : ZFSet.{u}}
    (hpf : ZFSet.IsZFPartialFunc F) (hst : IsStageAt F α Pα leα Qα leDotα) :
    csLe F α = leα := by
  rw [csLe, ZFSet.zfApp_eq_of_pair_mem hpf hst, zfFst_pair, zfSnd_pair]

theorem csStageQ_of_isStageAt {F α Pα leα Qα leDotα : ZFSet.{u}}
    (hpf : ZFSet.IsZFPartialFunc F) (hst : IsStageAt F α Pα leα Qα leDotα) :
    csStageQ F α = Qα := by
  rw [csStageQ, ZFSet.zfApp_eq_of_pair_mem hpf hst, zfSnd_pair, zfFst_pair]

theorem csStageLe_of_isStageAt {F α Pα leα Qα leDotα : ZFSet.{u}}
    (hpf : ZFSet.IsZFPartialFunc F) (hst : IsStageAt F α Pα leα Qα leDotα) :
    csStageLe F α = leDotα := by
  rw [csStageLe, ZFSet.zfApp_eq_of_pair_mem hpf hst, zfSnd_pair, zfSnd_pair]

/-- Transitive-class predicate asserting `F` is the length-`κSet` countable-support iteration
table (defined on `insert κSet κSet`, i.e., all ordinals `α ≤ κSet`). -/
def IsClassCSIter (C : ZFClass.{u}) (om1 E ℓ κSet F : ZFSet.{u}) : Prop :=
  ZFSet.IsZFPartialFunc F ∧
  ∃ d ∈ C, d = insert κSet κSet ∧ d = ZFSet.pfaDm F ∧
    ∀ α ∈ d, ∃ h ∈ C, h = ZFSet.zfRestrict F α ∧
      ∃ y ∈ C, ZFSet.pair α y ∈ F ∧
      HasCSIterStep C om1 E ℓ α h y

@[simp]
theorem isClassCSIter_iff {C : ZFClass.{u}} {om1 E ℓ κSet F : ZFSet.{u}} :
    IsClassCSIter C om1 E ℓ κSet F ↔
      ZFSet.IsZFPartialFunc F ∧
      ∃ d ∈ C, d = insert κSet κSet ∧ d = ZFSet.pfaDm F ∧
        ∀ α ∈ d, ∃ h ∈ C, h = ZFSet.zfRestrict F α ∧
          ∃ y ∈ C, ZFSet.pair α y ∈ F ∧
          HasCSIterStep C om1 E ℓ α h y := Iff.rfl

theorem uDef_isClassCSIter :
    UniformDef IsTransitiveClass.{u} 5
      (fun C xs ↦ IsClassCSIter C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    (uDef_isPartialFunc.relabel ![4]).and <|
    UniformDef.ex <|
      (uDef_isInsert.relabel ![4, 4, 0]).and <|
      (uDef_isDom.relabel ![5, 0]).and <|
      UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
        UniformDef.ex <| (uDef_isRestrict.relabel ![7, 1, 0]).and <|
        UniformDef.ex <| (uDef_pairMem.relabel ![2, 0, 8]).and <|
          (uDef_hasCSIterStep.relabel ![4, 5, 6, 2, 1, 0])
  simp only [isClassCSIter_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨d, hdC, hd1, hd2, hall⟩
    refine ⟨⟨d, hdC⟩, hd1, hd2, fun α hα ↦ ?_⟩
    obtain ⟨h, hhC, hh, y, hyC, hy, hst⟩ := hall α.1 hα
    exact ⟨⟨h, hhC⟩, hh, ⟨y, hyC⟩, hy, hst⟩
  · rintro ⟨d, hd1, hd2, hall⟩
    refine ⟨d.1, d.2, hd1, hd2, fun α hα ↦ ?_⟩
    obtain ⟨h, hh, y, hy, hst⟩ := hall ⟨α, htr.mem_of_mem d.2 hα⟩ hα
    exact ⟨h.1, h.2, hh, y.1, y.2, hy, hst⟩

theorem IsClassCSIter.zfDom_eq {C : ZFClass.{u}} {om1 E ℓ κSet F : ZFSet.{u}}
    (hF : IsClassCSIter C om1 E ℓ κSet F) :
    ZFSet.pfaDm F = insert κSet κSet := by
  obtain ⟨_, _, _, hd1, hd2, _⟩ := hF
  exact hd2.symm.trans hd1

theorem IsClassCSIter.step_at {C : ZFClass.{u}} {om1 E ℓ κSet F α : ZFSet.{u}}
    (hF : IsClassCSIter C om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet) :
    ZFSet.pair α (ZFSet.zfApp F α) ∈ F ∧
      HasCSIterStep C om1 E ℓ α (ZFSet.zfRestrict F α) (ZFSet.zfApp F α) := by
  obtain ⟨hpf, d, _, rfl, _, hall⟩ := hF
  obtain ⟨h, _, rfl, y, _, hy, hst⟩ := hall α hα
  have hyEq : y = ZFSet.zfApp F α := (ZFSet.zfApp_eq_of_pair_mem hpf hy).symm
  exact ⟨hyEq ▸ hy, hyEq ▸ hst⟩

theorem IsClassCSIter.isStageAt_self {C : ZFClass.{u}} {om1 E ℓ κSet F α : ZFSet.{u}}
    (hF : IsClassCSIter C om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet) :
    IsStageAt F α (csPoset F α) (csLe F α) (csStageQ F α) (csStageLe F α) := by
  obtain ⟨hpair, Pα, _, leα, _, Qα, _, leDotα, _, hy, _, _⟩ := hF.step_at hα
  have h1 : IsStageAt F α Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
  rw [csPoset_of_isStageAt hF.1 h1, csLe_of_isStageAt hF.1 h1,
    csStageQ_of_isStageAt hF.1 h1, csStageLe_of_isStageAt hF.1 h1]
  exact h1

theorem IsClassCSIter.stage_mem {C : ZFClass.{u}} {om1 E ℓ κSet F α : ZFSet.{u}}
    (hF : IsClassCSIter C om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet) :
    csPoset F α ∈ C ∧ csLe F α ∈ C ∧ csStageQ F α ∈ C ∧ csStageLe F α ∈ C := by
  obtain ⟨hpair, Pα, hP, leα, hle, Qα, hQ, leDotα, hleD, hy, _, _⟩ := hF.step_at hα
  have h1 : IsStageAt F α Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
  rw [csPoset_of_isStageAt hF.1 h1, csLe_of_isStageAt hF.1 h1,
    csStageQ_of_isStageAt hF.1 h1, csStageLe_of_isStageAt hF.1 h1]
  exact ⟨hP, hle, hQ, hleD⟩

theorem IsClassCSIter.hasCSPoset_at {C : ZFClass.{u}} {om1 E ℓ κSet F α : ZFSet.{u}}
    (hF : IsClassCSIter C om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet) :
    HasCSPoset C α (ZFSet.zfRestrict F α) (csPoset F α) (csLe F α) := by
  obtain ⟨hpair, Pα, _, leα, _, Qα, _, leDotα, _, hy, hpos, _⟩ := hF.step_at hα
  have h1 : IsStageAt F α Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
  rw [csPoset_of_isStageAt hF.1 h1, csLe_of_isStageAt hF.1 h1]
  exact hpos

theorem isStageAt_zfRestrict_iff {F α β Pβ leβ Qβ leDotβ : ZFSet.{u}} :
    IsStageAt (ZFSet.zfRestrict F α) β Pβ leβ Qβ leDotβ ↔
      IsStageAt F β Pβ leβ Qβ leDotβ ∧ β ∈ α :=
  ZFSet.pair_mem_zfRestrict_iff

theorem IsClassCSIter.isStageAt_restrict_iff {C : ZFClass.{u}}
    {om1 E ℓ κSet F α β Pβ leβ Qβ leDotβ : ZFSet.{u}}
    (hF : IsClassCSIter C om1 E ℓ κSet F) (hαSub : α ⊆ insert κSet κSet) :
    IsStageAt (ZFSet.zfRestrict F α) β Pβ leβ Qβ leDotβ ↔
      β ∈ α ∧ Pβ = csPoset F β ∧ leβ = csLe F β ∧ Qβ = csStageQ F β ∧
        leDotβ = csStageLe F β := by
  rw [isStageAt_zfRestrict_iff]
  constructor
  · rintro ⟨hst, hβα⟩
    exact ⟨hβα, (csPoset_of_isStageAt hF.1 hst).symm, (csLe_of_isStageAt hF.1 hst).symm,
      (csStageQ_of_isStageAt hF.1 hst).symm, (csStageLe_of_isStageAt hF.1 hst).symm⟩
  · rintro ⟨hβα, rfl, rfl, rfl, rfl⟩
    exact ⟨hF.isStageAt_self (hαSub hβα), hβα⟩

end CSIterDef

/-! ### 2. Concrete Step Poset and Construction by Well-Founded Recursion -/

section CSIterConstruct

/-- Ambient coordinate space
`⋃_{h(β) = ((Pβ, leβ), (Qβ, leDotβ))} ({β} × ordNameSpace M Pβ Qβ)`
for carving out `csPosetOf M α h` by Comprehension. -/
noncomputable def csCoordSpace (M : ZFClass.{u}) (h : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun w : h ↦
    @ite _ (∃ β Pβ leβ Qβ leDotβ,
        w.1 = ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ leβ) (ZFSet.pair Qβ leDotβ)))
      (Classical.dec _)
      (({zfFst w.1} : ZFSet.{u}).prod
        (ordNameSpace M (zfFst (zfFst (zfSnd w.1))) (zfFst (zfSnd (zfSnd w.1))))) ∅

@[simp]
theorem mem_csCoordSpace_iff {M : ZFClass.{u}} {h z : ZFSet.{u}} :
    z ∈ csCoordSpace M h ↔
      ∃ β Pβ leβ Qβ leDotβ σ,
        IsStageAt h β Pβ leβ Qβ leDotβ ∧ σ ∈ ordNameSpace M Pβ Qβ ∧
          z = ZFSet.pair β σ := by
  simp only [csCoordSpace, ZFSet.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨w, hwh, hz⟩
    split_ifs at hz with hw
    · obtain ⟨β, Pβ, leβ, Qβ, leDotβ, rfl⟩ := hw
      simp only [zfFst_pair, zfSnd_pair, ZFSet.mem_prod, ZFSet.mem_singleton] at hz
      obtain ⟨a, ha, σ, hσ, rfl⟩ := hz
      rw [ha]
      exact ⟨β, Pβ, leβ, Qβ, leDotβ, σ, isStageAt_iff.mpr hwh, hσ, rfl⟩
    · exact (ZFSet.notMem_empty z hz).elim
  · rintro ⟨β, Pβ, leβ, Qβ, leDotβ, σ, hst, hσ, rfl⟩
    refine ⟨ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ leβ) (ZFSet.pair Qβ leDotβ)), hst, ?_⟩
    have hex : ∃ β' P' le' Q' leD',
        ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ leβ) (ZFSet.pair Qβ leDotβ)) =
          ZFSet.pair β' (ZFSet.pair (ZFSet.pair P' le') (ZFSet.pair Q' leD')) :=
      ⟨β, Pβ, leβ, Qβ, leDotβ, rfl⟩
    simp only [hex, ↓reduceIte, zfFst_pair, zfSnd_pair]
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hσ⟩

theorem IsZFModel.csCoordSpace_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {h : ZFSet.{u}}
    (hhM : h ∈ M) : csCoordSpace M h ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hTagDef : ModelDef M 6 fun xs ↦
      (xs 0).1 = ZFSet.pair (xs 1).1
        (ZFSet.pair (ZFSet.pair (xs 2).1 (xs 3).1) (ZFSet.pair (xs 4).1 (xs 5).1)) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro hw
        have hp1 := hrud.pair_mem (xs 2).2 (xs 3).2
        have hp2 := hrud.pair_mem (xs 4).2 (xs 5).2
        exact ⟨⟨_, hp1⟩, rfl, ⟨_, hp2⟩, rfl, ⟨_, hrud.pair_mem hp1 hp2⟩, rfl, hw⟩
      · rintro ⟨a, ha, b, hb, c, hc, hw⟩
        rw [hw, hc, ha, hb]) <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![3, 4, 0]).and <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![6, 7, 0]).and <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![4, 0, 3])
  have hHit : ModelDef M 2 fun xs ↦
      ∃ β Pβ leβ Qβ leDotβ : M,
        (xs 0).1 = ZFSet.pair β.1
          (ZFSet.pair (ZFSet.pair Pβ.1 leβ.1) (ZFSet.pair Qβ.1 leDotβ.1)) ∧
        ∃ S : M, HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧ (xs 1).1 = ({β.1} : ZFSet.{u}).prod S.1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨β, Pβ, leβ, Qβ, leDotβ, hw, S, hS, hY⟩
        exact ⟨β, Pβ, leβ, Qβ, leDotβ, hw, S, hS, ⟨{β.1}, hrud.singleton_mem β.2⟩,
          (ZFSet.pair_eq_singleton β.1).symm, hY⟩
      · rintro ⟨β, Pβ, leβ, Qβ, leDotβ, hw, S, hS, s, hs, hY⟩
        rw [ZFSet.pair_eq_singleton] at hs
        exact ⟨β, Pβ, leβ, Qβ, leDotβ, hw, S, hS, hs ▸ hY⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (hTagDef.relabel ![5, 4, 3, 2, 1, 0]).and <|
        ModelDef.ex <| ((uDef_hasOrdNameSpace.toModelDef htr).relabel ![4, 2, 0]).and <|
        ModelDef.ex <| ((uDef_isUpair.toModelDef htr).relabel ![6, 6, 0]).and <|
          ((uDef_isProd.toModelDef htr).relabel ![0, 1, 8])
  have hExTag : ModelDef M 1 fun xs ↦
      ∃ β Pβ leβ Qβ leDotβ : M,
        (xs 0).1 = ZFSet.pair β.1
          (ZFSet.pair (ZFSet.pair Pβ.1 leβ.1) (ZFSet.pair Qβ.1 leDotβ.1)) :=
    ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
      (hTagDef.relabel ![5, 4, 3, 2, 1, 0])
  let R : M → M → Prop := fun w Y ↦
    (∃ β Pβ leβ Qβ leDotβ : M,
      w.1 = ZFSet.pair β.1
        (ZFSet.pair (ZFSet.pair Pβ.1 leβ.1) (ZFSet.pair Qβ.1 leDotβ.1)) ∧
      ∃ S : M, HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧ Y.1 = ({β.1} : ZFSet.{u}).prod S.1) ∨
    ((¬ ∃ β Pβ leβ Qβ leDotβ : M,
      w.1 = ZFSet.pair β.1
        (ZFSet.pair (ZFSet.pair Pβ.1 leβ.1) (ZFSet.pair Qβ.1 leDotβ.1))) ∧ Y.1 = ∅)
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0) (xs 1) :=
    hHit.or ((hExTag.relabel ![0]).not.and ((uDef_isEmpty.toModelDef htr).relabel ![1]))
  obtain ⟨Img, hImgM, hImgSpec⟩ :=
    ModelDef.replacement (R := R) hM.satisfiesReplacement hhM hRdef fun w _ ↦ by
      by_cases hex : ∃ β Pβ leβ Qβ leDotβ : M,
          w.1 = ZFSet.pair β.1
            (ZFSet.pair (ZFSet.pair Pβ.1 leβ.1) (ZFSet.pair Qβ.1 leDotβ.1))
      · obtain ⟨β, Pβ, leβ, Qβ, leDotβ, hw⟩ := hex
        have hSM : ordNameSpace M Pβ.1 Qβ.1 ∈ M := hM.ordNameSpace_mem Pβ.2 Qβ.2
        have hYM : ({β.1} : ZFSet.{u}).prod (ordNameSpace M Pβ.1 Qβ.1) ∈ M :=
          hrud.prod_mem (hrud.singleton_mem β.2) hSM
        refine ⟨⟨_, hYM⟩, .inl ⟨β, Pβ, leβ, Qβ, leDotβ, hw, ⟨_, hSM⟩,
          (hasOrdNameSpace_iff_eq hM Pβ.2 Qβ.2 hSM).mpr rfl, rfl⟩, fun Y hY ↦ ?_⟩
        rcases hY with ⟨β', P', le', Q', leD', hw', S', hS', hYeq⟩ | ⟨hno, _⟩
        · have hEq := hw.symm.trans hw'
          obtain ⟨hβEq, hvEq⟩ := ZFSet.pair_injective hEq
          obtain ⟨hpEq, hqEq⟩ := ZFSet.pair_injective hvEq
          obtain ⟨hPEq, _⟩ := ZFSet.pair_injective hpEq
          obtain ⟨hQEq, _⟩ := ZFSet.pair_injective hqEq
          have hS'Eq : S'.1 = ordNameSpace M Pβ.1 Qβ.1 := by
            rw [← hPEq, ← hQEq] at hS'
            exact (hasOrdNameSpace_iff_eq hM Pβ.2 Qβ.2 S'.2).mp hS'
          exact Subtype.ext (by rw [hYeq, ← hβEq, hS'Eq])
        · exact (hno ⟨β, Pβ, leβ, Qβ, leDotβ, hw⟩).elim
      · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨hex, rfl⟩, fun Y hY ↦ ?_⟩
        rcases hY with ⟨β, Pβ, leβ, Qβ, leDotβ, hw, _⟩ | ⟨_, hYeq⟩
        · exact (hex ⟨β, Pβ, leβ, Qβ, leDotβ, hw⟩).elim
        · exact Subtype.ext hYeq
  have hEq : csCoordSpace M h = ZFSet.sUnion Img := by
    ext z
    rw [mem_csCoordSpace_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨β, Pβ, leβ, Qβ, leDotβ, σ, hst, hσ, rfl⟩
      have hwM : ZFSet.pair β
          (ZFSet.pair (ZFSet.pair Pβ leβ) (ZFSet.pair Qβ leDotβ)) ∈ M :=
        htr.mem_of_mem hhM hst
      have hβM : β ∈ M := pfa_pairL_mem htr hwM
      have hvM := pfa_pairR_mem htr hwM
      have hPM := pfa_pairL_mem htr (pfa_pairL_mem htr hvM)
      have hleM := pfa_pairR_mem htr (pfa_pairL_mem htr hvM)
      have hQM := pfa_pairL_mem htr (pfa_pairR_mem htr hvM)
      have hleDM := pfa_pairR_mem htr (pfa_pairR_mem htr hvM)
      have hSM := hM.ordNameSpace_mem hPM hQM
      have hYM := hrud.prod_mem (hrud.singleton_mem hβM) hSM
      refine ⟨({β} : ZFSet.{u}).prod (ordNameSpace M Pβ Qβ),
        (hImgSpec _).mpr ⟨hYM, ⟨_, hwM⟩, hst, .inl
          ⟨⟨β, hβM⟩, ⟨Pβ, hPM⟩, ⟨leβ, hleM⟩, ⟨Qβ, hQM⟩, ⟨leDotβ, hleDM⟩,
            rfl, ⟨_, hSM⟩, (hasOrdNameSpace_iff_eq hM hPM hQM hSM).mpr rfl, rfl⟩⟩,
        ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hσ⟩⟩
    · rintro ⟨Y, hYImg, hzY⟩
      obtain ⟨_, w, hwh, hR⟩ := (hImgSpec Y).mp hYImg
      rcases hR with ⟨β, Pβ, leβ, Qβ, leDotβ, hw, S, hS, hYeq⟩ | ⟨_, hYeq⟩
      · dsimp only at hYeq
        rw [hYeq] at hzY
        obtain ⟨a, ha, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp hzY
        rw [ZFSet.mem_singleton.mp ha]
        rw [(hasOrdNameSpace_iff_eq hM Pβ.2 Qβ.2 S.2).mp hS] at hσ
        exact ⟨β.1, Pβ.1, leβ.1, Qβ.1, leDotβ.1, σ,
          isStageAt_iff.mpr (hw ▸ hwh), hσ, rfl⟩
      · dsimp only at hYeq; rw [hYeq] at hzY; exact (ZFSet.notMem_empty z hzY).elim
  rw [hEq]
  exact hrud.sUnion_mem hImgM

/-- Explicit carrier `csPosetOf M α h` of the countable-support iteration poset of length `α`
built from previous-stage table `h`. -/
noncomputable def csPosetOf (M : ZFClass.{u}) (α h : ZFSet.{u}) : ZFSet.{u} :=
  (M.powersetM (csCoordSpace M h)).sep fun p ↦
    ZFSet.IsZFPartialFunc p ∧ ZFSet.pfaDm p ⊆ α ∧ M.IsModelCountable (ZFSet.pfaDm p) ∧
    ∀ β σ, ZFSet.pair β σ ∈ p →
      ∃ Pβ leβ Qβ leDotβ,
        IsStageAt h β Pβ leβ Qβ leDotβ ∧
        σ ∈ ordNameSpace M Pβ Qβ ∧
        ForcesMem Pβ leβ ∅ σ (ZFSet.checkName ∅ Qβ)

/-- Explicit order `csLeOf M α h` of the countable-support iteration poset of length `α`
built from previous-stage table `h`. -/
noncomputable def csLeOf (M : ZFClass.{u}) (α h : ZFSet.{u}) : ZFSet.{u} :=
  ((csPosetOf M α h).prod (csPosetOf M α h)).sep fun w ↦
    ∃ q ∈ csPosetOf M α h, ∃ p ∈ csPosetOf M α h, w = ZFSet.pair q p ∧
      ∀ β τ, ZFSet.pair β τ ∈ p →
        ∃ σ, ZFSet.pair β σ ∈ q ∧
        ∃ Pβ leβ Qβ leDotβ,
          IsStageAt h β Pβ leβ Qβ leDotβ ∧
          ForcesMem Pβ leβ (ZFSet.zfRestrict q β) (ZFSet.pfaPairN ∅ σ τ) leDotβ

@[simp]
theorem mem_csPosetOf_iff {M : ZFClass.{u}} {α h p : ZFSet.{u}} :
    p ∈ csPosetOf M α h ↔
      p ∈ M ∧ ZFSet.IsZFPartialFunc p ∧ ZFSet.pfaDm p ⊆ α ∧
      M.IsModelCountable (ZFSet.pfaDm p) ∧
      ∀ β σ, ZFSet.pair β σ ∈ p →
        ∃ Pβ leβ Qβ leDotβ,
          IsStageAt h β Pβ leβ Qβ leDotβ ∧
          σ ∈ ordNameSpace M Pβ Qβ ∧
          ForcesMem Pβ leβ ∅ σ (ZFSet.checkName ∅ Qβ) := by
  simp only [csPosetOf, ZFSet.mem_sep, mem_powersetM_iff]
  constructor
  · rintro ⟨⟨_, hpM⟩, h1, h2, h3, h4⟩
    exact ⟨hpM, h1, h2, h3, h4⟩
  · rintro ⟨hpM, hpf, hdom, hcnt, hcoord⟩
    refine ⟨⟨fun z hz ↦ ?_, hpM⟩, hpf, hdom, hcnt, hcoord⟩
    obtain ⟨β, σ, rfl⟩ := hpf.1 z hz
    obtain ⟨Pβ, leβ, Qβ, leDotβ, hst, hσ, _⟩ := hcoord β σ hz
    exact mem_csCoordSpace_iff.mpr ⟨β, Pβ, leβ, Qβ, leDotβ, σ, hst, hσ, rfl⟩

@[simp]
theorem mem_csLeOf_iff {M : ZFClass.{u}} {α h w : ZFSet.{u}} :
    w ∈ csLeOf M α h ↔
      ∃ q ∈ csPosetOf M α h, ∃ p ∈ csPosetOf M α h, w = ZFSet.pair q p ∧
        ∀ β τ, ZFSet.pair β τ ∈ p →
          ∃ σ, ZFSet.pair β σ ∈ q ∧
          ∃ Pβ leβ Qβ leDotβ,
            IsStageAt h β Pβ leβ Qβ leDotβ ∧
            ForcesMem Pβ leβ (ZFSet.zfRestrict q β) (ZFSet.pfaPairN ∅ σ τ) leDotβ := by
  simp only [csLeOf, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨q, hq, p, hp, rfl, hord⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩, q, hq, p, hp, rfl, hord⟩

theorem IsZFModel.csPosetOf_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {α h : ZFSet.{u}}
    (hαM : α ∈ M) (hhM : h ∈ M) : csPosetOf M α h ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hBaseM : M.powersetM (csCoordSpace M h) ∈ M := hM.powersetM_mem (hM.csCoordSpace_mem hhM)
  have hSubα : ModelDef M 1 fun xs ↦ (xs 0).1 ⊆ α := by
    refine ModelDef.congr (fun xs ↦ ?_) <|
      ModelDef.all ((ModelDef.of_mem 0 1).imp (ModelDef.of_mem_const 0 ⟨α, hαM⟩))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h z hz ↦ h hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (xs 0).2 hz⟩ hz⟩
  have hStageH : ModelDef M 5 fun xs ↦
      IsStageAt h (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 :=
    (uDef_isStageAt.toModelDef htr).fix ⟨h, hhM⟩
  have hPdef : ModelDef M 1 fun xs ↦
      ZFSet.IsZFPartialFunc (xs 0).1 ∧ ZFSet.pfaDm (xs 0).1 ⊆ α ∧
      M.IsModelCountable (ZFSet.pfaDm (xs 0).1) ∧
      ∀ β σ, ZFSet.pair β σ ∈ (xs 0).1 →
        ∃ Pβ leβ Qβ leDotβ,
          IsStageAt h β Pβ leβ Qβ leDotβ ∧
          σ ∈ ordNameSpace M Pβ Qβ ∧
          ForcesMem Pβ leβ ∅ σ (ZFSet.checkName ∅ Qβ) := by
    refine ModelDef.congr (fun xs ↦ ?_) <|
      ((uDef_isPartialFunc.toModelDef htr).relabel ![0]).and <|
      (ModelDef.ex <| ((uDef_isDom.toModelDef htr).relabel ![1, 0]).and <|
        ((hSubα.relabel ![0]).and
          ((uDef_isClassCountable.toModelDef htr).relabel ![0]))).and <|
      ModelDef.all <| ModelDef.all <|
        ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).imp <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          (hStageH.relabel ![5, 3, 2, 1, 0]).and <|
          (ModelDef.ex <| ((uDef_hasOrdNameSpace.toModelDef htr).relabel ![4, 2, 0]).and
            (ModelDef.of_mem 5 0)).and <|
          ModelDef.ex <| ((uDef_isEmpty.toModelDef htr).relabel ![0]).and <|
          ModelDef.ex <| ((uDef_hasCheckName.toModelDef htr).relabel ![3, 0]).and <|
            ((uDef_hasForcesMem.toModelDef htr).relabel ![5, 4, 1, 6, 0])
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨hpf, hdom, hcnt, hcoord⟩
      refine ⟨hpf, ⟨⟨_, hM.zfDom_mem (xs 0).2⟩, rfl, hdom,
        (isClassCountable_iff_isModelCountable hM).mpr hcnt⟩, fun β σ hβσ ↦ ?_⟩
      obtain ⟨Pβ, leβ, Qβ, leDotβ, hst, hσS, hfor⟩ := hcoord β.1 σ.1 hβσ
      have hvM := pfa_pairR_mem htr (htr.mem_of_mem hhM hst)
      have hPM := pfa_pairL_mem htr (pfa_pairL_mem htr hvM)
      have hleM := pfa_pairR_mem htr (pfa_pairL_mem htr hvM)
      have hQM := pfa_pairL_mem htr (pfa_pairR_mem htr hvM)
      have hleDM := pfa_pairR_mem htr (pfa_pairR_mem htr hvM)
      have hSM := hM.ordNameSpace_mem hPM hQM
      have hcM := hM.pfa_check_mem hrud.empty_mem hQM
      exact ⟨⟨Pβ, hPM⟩, ⟨leβ, hleM⟩, ⟨Qβ, hQM⟩, ⟨leDotβ, hleDM⟩, hst,
        ⟨⟨_, hSM⟩, (hasOrdNameSpace_iff_eq hM hPM hQM hSM).mpr rfl, hσS⟩,
        ⟨∅, hrud.empty_mem⟩, rfl, ⟨_, hcM⟩, (hasCheckName_iff_eq hM hQM).mpr rfl,
        (hasForcesMem_iff_forcesMem hM hPM hleM σ.2 hcM).mpr hfor⟩
    · rintro ⟨hpf, ⟨d, hd, hdom, hcnt⟩, hcoord⟩
      rw [hd] at hdom hcnt
      refine ⟨hpf, hdom, (isClassCountable_iff_isModelCountable hM).mp hcnt,
        fun β σ hβσ ↦ ?_⟩
      have hβM := pfa_pairL_mem htr (htr.mem_of_mem (xs 0).2 hβσ)
      have hσM := pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 hβσ)
      obtain ⟨Pβ, leβ, Qβ, leDotβ, hst, ⟨S, hS, hσS⟩, e, he, c, hc, hfor⟩ :=
        hcoord ⟨β, hβM⟩ ⟨σ, hσM⟩ hβσ
      rw [(hasOrdNameSpace_iff_eq hM Pβ.2 Qβ.2 S.2).mp hS] at hσS
      rw [he] at hfor
      rw [(hasCheckName_iff_eq hM Qβ.2).mp hc] at hfor
      exact ⟨Pβ.1, leβ.1, Qβ.1, leDotβ.1, hst, hσS,
        (hasForcesMem_iff_forcesMem hM Pβ.2 leβ.2 hσM
          (hM.pfa_check_mem hrud.empty_mem Qβ.2)).mp hfor⟩
  exact hPdef.sep_mem htr hM.satisfiesComprehension hBaseM

theorem IsZFModel.csLeOf_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {α h : ZFSet.{u}}
    (hαM : α ∈ M) (hhM : h ∈ M) : csLeOf M α h ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hPM : csPosetOf M α h ∈ M := hM.csPosetOf_mem hαM hhM
  have hStageH : ModelDef M 5 fun xs ↦
      IsStageAt h (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 :=
    (uDef_isStageAt.toModelDef htr).fix ⟨h, hhM⟩
  have hLdef : ModelDef M 1 fun xs ↦
      ∃ q ∈ csPosetOf M α h, ∃ p ∈ csPosetOf M α h, (xs 0).1 = ZFSet.pair q p ∧
        ∀ β τ, ZFSet.pair β τ ∈ p →
          ∃ σ, ZFSet.pair β σ ∈ q ∧
          ∃ Pβ leβ Qβ leDotβ,
            IsStageAt h β Pβ leβ Qβ leDotβ ∧
            ForcesMem Pβ leβ (ZFSet.zfRestrict q β) (ZFSet.pfaPairN ∅ σ τ) leDotβ := by
    refine ModelDef.congr (fun xs ↦ ?_) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨_, hPM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨_, hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all <| ModelDef.all <|
        ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).imp <|
        ModelDef.ex <| ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 4]).and <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          (hStageH.relabel ![6, 3, 2, 1, 0]).and <|
          ModelDef.ex <| ((uDef_isRestrict.toModelDef htr).relabel ![9, 7, 0]).and <|
          ModelDef.ex <| ((uDef_isEmpty.toModelDef htr).relabel ![0]).and <|
          ModelDef.ex <| ((uDef_isPairName.toModelDef htr).relabel ![1, 7, 8, 0]).and <|
            ((uDef_hasForcesMem.toModelDef htr).relabel ![6, 5, 2, 0, 3])
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨q, hq, p, hp, hw, hord⟩
      have hqM := htr.mem_of_mem hPM hq
      have hpM := htr.mem_of_mem hPM hp
      refine ⟨⟨q, hqM⟩, hq, ⟨p, hpM⟩, hp, hw, fun β τ hβτ ↦ ?_⟩
      obtain ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst, hfor⟩ := hord β.1 τ.1 hβτ
      have hσM := pfa_pairR_mem htr (htr.mem_of_mem hqM hβσ)
      have hvM := pfa_pairR_mem htr (htr.mem_of_mem hhM hst)
      have hPM' := pfa_pairL_mem htr (pfa_pairL_mem htr hvM)
      have hleM' := pfa_pairR_mem htr (pfa_pairL_mem htr hvM)
      have hQM' := pfa_pairL_mem htr (pfa_pairR_mem htr hvM)
      have hleDM' := pfa_pairR_mem htr (pfa_pairR_mem htr hvM)
      have hprM := hrud.pfa_pairN_mem hrud.empty_mem hσM τ.2
      exact ⟨⟨σ, hσM⟩, hβσ, ⟨Pβ, hPM'⟩, ⟨leβ, hleM'⟩, ⟨Qβ, hQM'⟩,
        ⟨leDotβ, hleDM'⟩, hst, ⟨_, hM.zfRestrict_mem hqM β.2⟩, rfl,
        ⟨∅, hrud.empty_mem⟩, rfl, ⟨_, hprM⟩, rfl,
        (hasForcesMem_iff_forcesMem hM hPM' hleM' hprM hleDM').mpr hfor⟩
    · rintro ⟨q, hq, p, hp, hw, hord⟩
      refine ⟨q.1, hq, p.1, hp, hw, fun β τ hβτ ↦ ?_⟩
      have hβM := pfa_pairL_mem htr (htr.mem_of_mem p.2 hβτ)
      have hτM := pfa_pairR_mem htr (htr.mem_of_mem p.2 hβτ)
      obtain ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst, qβ, hqβ, e, he, pr, hpr, hfor⟩ :=
        hord ⟨β, hβM⟩ ⟨τ, hτM⟩ hβτ
      rw [hqβ, hpr, he] at hfor
      exact ⟨σ.1, hβσ, Pβ.1, leβ.1, Qβ.1, leDotβ.1, hst,
        (hasForcesMem_iff_forcesMem hM Pβ.2 leβ.2
          (hrud.pfa_pairN_mem hrud.empty_mem σ.2 hτM) leDotβ.2).mp hfor⟩
  exact hLdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hPM hPM)

theorem hasCSPoset_iff_eq {M : ZFClass.{u}} (hM : M.IsZFModel) {α h Pα leα : ZFSet.{u}}
    (hhM : h ∈ M) (hPM : Pα ∈ M) (hleM : leα ∈ M) :
    HasCSPoset M α h Pα leα ↔ Pα = csPosetOf M α h ∧ leα = csLeOf M α h := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hCondIff : ∀ p ∈ M,
      (ZFSet.IsZFPartialFunc p ∧
        (∃ d ∈ M, d = ZFSet.pfaDm p ∧ d ⊆ α ∧ IsClassCountable M d) ∧
        ∀ β ∈ M, ∀ σ ∈ M, ZFSet.pair β σ ∈ p →
          ∃ Pβ ∈ M, ∃ leβ ∈ M, ∃ Qβ ∈ M, ∃ leDotβ ∈ M,
            IsStageAt h β Pβ leβ Qβ leDotβ ∧
            (∃ S ∈ M, HasOrdNameSpace M Pβ Qβ S ∧ σ ∈ S) ∧
            ∃ e ∈ M, e = ∅ ∧ ∃ c ∈ M, HasCheckName M Qβ c ∧
              HasForcesMem M Pβ leβ e σ c) ↔ p ∈ csPosetOf M α h := fun p hpM ↦ by
    rw [mem_csPosetOf_iff]
    constructor
    · rintro ⟨hpf, ⟨d, _, rfl, hdom, hcnt⟩, hcoord⟩
      refine ⟨hpM, hpf, hdom, (isClassCountable_iff_isModelCountable hM).mp hcnt,
        fun β σ hβσ ↦ ?_⟩
      have hβM := pfa_pairL_mem htr (htr.mem_of_mem hpM hβσ)
      have hσM := pfa_pairR_mem htr (htr.mem_of_mem hpM hβσ)
      obtain ⟨Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, _, hst, ⟨S, hSM, hS, hσS⟩,
        _, _, rfl, c, _, hc, hfor⟩ := hcoord β hβM σ hσM hβσ
      rw [(hasOrdNameSpace_iff_eq hM hPβ hQβ hSM).mp hS] at hσS
      rw [(hasCheckName_iff_eq hM hQβ).mp hc] at hfor
      exact ⟨Pβ, leβ, Qβ, leDotβ, hst, hσS,
        (hasForcesMem_iff_forcesMem hM hPβ hleβ hσM
          (hM.pfa_check_mem hrud.empty_mem hQβ)).mp hfor⟩
    · rintro ⟨_, hpf, hdom, hcnt, hcoord⟩
      refine ⟨hpf, ⟨_, hM.zfDom_mem hpM, rfl, hdom,
        (isClassCountable_iff_isModelCountable hM).mpr hcnt⟩, fun β _ σ hσM hβσ ↦ ?_⟩
      obtain ⟨Pβ, leβ, Qβ, leDotβ, hst, hσS, hfor⟩ := hcoord β σ hβσ
      have hvM := pfa_pairR_mem htr (htr.mem_of_mem hhM hst)
      have hPβ := pfa_pairL_mem htr (pfa_pairL_mem htr hvM)
      have hleβ := pfa_pairR_mem htr (pfa_pairL_mem htr hvM)
      have hQβ := pfa_pairL_mem htr (pfa_pairR_mem htr hvM)
      have hleDβ := pfa_pairR_mem htr (pfa_pairR_mem htr hvM)
      have hSM := hM.ordNameSpace_mem hPβ hQβ
      have hcM := hM.pfa_check_mem hrud.empty_mem hQβ
      exact ⟨Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, hleDβ, hst,
        ⟨_, hSM, (hasOrdNameSpace_iff_eq hM hPβ hQβ hSM).mpr rfl, hσS⟩,
        ∅, hrud.empty_mem, rfl, _, hcM, (hasCheckName_iff_eq hM hQβ).mpr rfl,
        (hasForcesMem_iff_forcesMem hM hPβ hleβ hσM hcM).mpr hfor⟩
  have hOrdIff : ∀ w : ZFSet.{u},
      (∃ q ∈ csPosetOf M α h, ∃ p ∈ csPosetOf M α h, w = ZFSet.pair q p ∧
        ∀ β ∈ M, ∀ τ ∈ M, ZFSet.pair β τ ∈ p →
          ∃ σ ∈ M, ZFSet.pair β σ ∈ q ∧
          ∃ Pβ ∈ M, ∃ leβ ∈ M, ∃ Qβ ∈ M, ∃ leDotβ ∈ M,
            IsStageAt h β Pβ leβ Qβ leDotβ ∧
            ∃ qβ ∈ M, qβ = ZFSet.zfRestrict q β ∧
            ∃ e ∈ M, e = ∅ ∧ ∃ pr ∈ M, pr = ZFSet.pfaPairN e σ τ ∧
              HasForcesMem M Pβ leβ qβ pr leDotβ) ↔ w ∈ csLeOf M α h := fun w ↦ by
    rw [mem_csLeOf_iff]
    constructor
    · rintro ⟨q, hq, p, hp, hw, hord⟩
      refine ⟨q, hq, p, hp, hw, fun β τ hβτ ↦ ?_⟩
      have hpM := (mem_csPosetOf_iff.mp hp).1
      have hβM := pfa_pairL_mem htr (htr.mem_of_mem hpM hβτ)
      have hτM := pfa_pairR_mem htr (htr.mem_of_mem hpM hβτ)
      obtain ⟨σ, _, hβσ, Pβ, hPβ, leβ, hleβ, Qβ, _, leDotβ, hleDβ, hst,
        _, _, rfl, _, _, rfl, _, hprM, rfl, hfor⟩ := hord β hβM τ hτM hβτ
      exact ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst,
        (hasForcesMem_iff_forcesMem hM hPβ hleβ hprM hleDβ).mp hfor⟩
    · rintro ⟨q, hq, p, hp, hw, hord⟩
      have hqM := (mem_csPosetOf_iff.mp hq).1
      refine ⟨q, hq, p, hp, hw, fun β hβM τ hτM hβτ ↦ ?_⟩
      obtain ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst, hfor⟩ := hord β τ hβτ
      have hσM := pfa_pairR_mem htr (htr.mem_of_mem hqM hβσ)
      have hvM := pfa_pairR_mem htr (htr.mem_of_mem hhM hst)
      have hPβ := pfa_pairL_mem htr (pfa_pairL_mem htr hvM)
      have hleβ := pfa_pairR_mem htr (pfa_pairL_mem htr hvM)
      have hQβ := pfa_pairL_mem htr (pfa_pairR_mem htr hvM)
      have hleDβ := pfa_pairR_mem htr (pfa_pairR_mem htr hvM)
      have hprM := hrud.pfa_pairN_mem hrud.empty_mem hσM hτM
      exact ⟨σ, hσM, hβσ, Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, hleDβ, hst,
        _, hM.zfRestrict_mem hqM hβM, rfl, ∅, hrud.empty_mem, rfl, _, hprM, rfl,
        (hasForcesMem_iff_forcesMem hM hPβ hleβ hprM hleDβ).mpr hfor⟩
  rw [hasCSPoset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hPeq : Pα = csPosetOf M α h := by
      ext p
      exact ⟨fun hp ↦
          (hCondIff p (htr.mem_of_mem hPM hp)).mp ((h1 p (htr.mem_of_mem hPM hp)).mp hp),
        fun hp ↦ (h1 p (mem_csPosetOf_iff.mp hp).1).mpr
          ((hCondIff p (mem_csPosetOf_iff.mp hp).1).mpr hp)⟩
    refine ⟨hPeq, ?_⟩
    subst hPeq
    ext w
    exact ⟨fun hw ↦ (hOrdIff w).mp ((h2 w (htr.mem_of_mem hleM hw)).mp hw),
      fun hw ↦ by
        obtain ⟨q, hq, p, hp, rfl, _⟩ := mem_csLeOf_iff.mp hw
        have hwM := hrud.pair_mem (mem_csPosetOf_iff.mp hq).1 (mem_csPosetOf_iff.mp hp).1
        exact (h2 _ hwM).mpr ((hOrdIff _).mpr hw)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun p hpM ↦ (hCondIff p hpM).symm, fun w _ ↦ (hOrdIff w).symm⟩

/-- Every ordinal `α` is either zero, a successor `insert β β`, or a nonzero limit ordinal. -/
theorem ord_zero_succ_or_limit {α : ZFSet.{u}} (hα : α.IsOrdinal) :
    α = ∅ ∨ (∃ β ∈ α, α = insert β β) ∨
      ((∅ : ZFSet.{u}) ∈ α ∧ ∀ β ∈ α, insert β β ∈ α) := by
  rw [← hα.toZFSet_rank_eq]
  rcases eq_zero_or_pos α.rank with h0 | hpos
  · exact .inl (by rw [h0, Ordinal.toZFSet_zero])
  · by_cases hs : ∃ γ : Ordinal.{u}, α.rank = γ + 1
    · obtain ⟨γ, hγ⟩ := hs
      refine .inr (.inl ⟨γ.toZFSet, ?_, ?_⟩)
      · rw [hγ]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ γ)
      · rw [hγ, Ordinal.toZFSet_add_one]
    · refine .inr (.inr ⟨?_, fun β hβ ↦ ?_⟩)
      · rw [← Ordinal.toZFSet_zero]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hpos
      · obtain ⟨γ, hγα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        rw [← Ordinal.toZFSet_add_one]
        have hne : γ + 1 ≠ α.rank := fun hEq ↦ hs ⟨γ, hEq.symm⟩
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (lt_of_le_of_ne (Order.succ_le_of_lt hγα) hne)

/-- Convenience characterization of `HasTrivStage` on any transitive `ZF`-model `M`. -/
theorem hasTrivStage_iff_eq_of_isZFModel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {Q leD : ZFSet.{u}} :
    HasTrivStage M Q leD ↔
      Q = (1 : Ordinal.{u}).toZFSet ∧ leD = trivNameLe (1 : Ordinal.{u}).toZFSet :=
  hasTrivStage_iff_eq hM.isRudimentaryClosed.empty_mem
    (hM.isRudimentaryClosed.pair_mem hM.isRudimentaryClosed.empty_mem
      hM.isRudimentaryClosed.empty_mem)
    (hM.pfa_check_mem hM.isRudimentaryClosed.empty_mem
      (hM.isRudimentaryClosed.pair_mem hM.isRudimentaryClosed.empty_mem
        hM.isRudimentaryClosed.empty_mem))
    (hM.isRudimentaryClosed.pair_mem
      (hM.pfa_check_mem hM.isRudimentaryClosed.empty_mem
        (hM.isRudimentaryClosed.pair_mem hM.isRudimentaryClosed.empty_mem
          hM.isRudimentaryClosed.empty_mem))
      hM.isRudimentaryClosed.empty_mem)
    (fun _ _ ↦ hasCheckName_iff_eq hM
      (hM.isRudimentaryClosed.pair_mem hM.isRudimentaryClosed.empty_mem
        hM.isRudimentaryClosed.empty_mem))

theorem IsZFModel.existsUnique_hasCSIterStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ α h : ZFSet.{u}} (hom1M : om1 ∈ M) (hEM : E ∈ M)
    (hαM : α ∈ M) (hhM : h ∈ M) (hom1 : om1.IsOrdinal) (hα : α.IsOrdinal)
    (hEpf : ZFSet.IsZFPartialFunc E) (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal)
    (hℓpf : ZFSet.IsZFPartialFunc ℓ) :
    ∃! y : M, HasCSIterStep M om1 E ℓ α h y.1 := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let Pα := csPosetOf M α h; let leα := csLeOf M α h
  have hPM : Pα ∈ M := hM.csPosetOf_mem hαM hhM
  have hleM : leα ∈ M := hM.csLeOf_mem hαM hhM
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M := by
    have h01 : (1 : Ordinal.{u}).toZFSet = {∅} := by
      rw [← zero_add (1 : Ordinal.{u}), Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      ext x; simp
    rw [h01]; exact hrud.singleton_mem hrud.empty_mem
  have hTrivM : trivNameLe (1 : Ordinal.{u}).toZFSet ∈ M := hM.trivNameLe_mem h1M
  have hNotBoth : ∀ β ∈ α, α = insert β β → ¬ ∀ γ ∈ α, insert γ γ ∈ α :=
    fun β hβα heq hall ↦ ZFSet.mem_irrefl α (heq ▸ hall β hβα)
  have hmk : ∀ Q leD : ZFSet.{u}, Q ∈ M → leD ∈ M →
      (∀ Q' leD' : ZFSet.{u}, Q' ∈ M → leD' ∈ M →
        (((α = ∅ ∧ HasTrivStage M Q' leD') ∨
          (∃ β ∈ α, α = insert β β ∧ HasCSSuccStage M om1 E Pα leα β Q' leD') ∨
          ((∅ : ZFSet.{u}) ∈ α ∧ (∀ β ∈ α, insert β β ∈ α) ∧
            HasCSLimitStage M ℓ α Pα leα Q' leD')) ↔ Q' = Q ∧ leD' = leD)) →
      ∃! y : M, HasCSIterStep M om1 E ℓ α h y.1 := by
    intro Q leD hQM hleDM huniq
    refine ⟨⟨ZFSet.pair (ZFSet.pair Pα leα) (ZFSet.pair Q leD),
        hrud.pair_mem (hrud.pair_mem hPM hleM) (hrud.pair_mem hQM hleDM)⟩,
      ⟨Pα, hPM, leα, hleM, Q, hQM, leD, hleDM, rfl,
        (hasCSPoset_iff_eq hM hhM hPM hleM).mpr ⟨rfl, rfl⟩,
        (huniq Q leD hQM hleDM).mpr ⟨rfl, rfl⟩⟩, ?_⟩
    rintro y ⟨P', hP', le', hle', Q', hQ', leD', hleD', hy, hpos, hcase⟩
    obtain ⟨rfl, rfl⟩ := (hasCSPoset_iff_eq hM hhM hP' hle').mp hpos
    obtain ⟨rfl, rfl⟩ := (huniq Q' leD' hQ' hleD').mp hcase
    exact Subtype.ext hy
  rcases ord_zero_succ_or_limit hα with rfl | ⟨β, hβα, hαeq⟩ | ⟨heα, hallα⟩
  · refine hmk _ _ h1M hTrivM fun Q' leD' _ _ ↦ ?_
    constructor
    · rintro (⟨_, ht⟩ | ⟨β, hβ, _⟩ | ⟨he, _⟩)
      · exact (hasTrivStage_iff_eq_of_isZFModel hM).mp ht
      · exact (ZFSet.notMem_empty β hβ).elim
      · exact (ZFSet.notMem_empty ∅ he).elim
    · rintro ⟨rfl, rfl⟩
      exact .inl ⟨rfl, (hasTrivStage_iff_eq_of_isZFModel hM).mpr ⟨rfl, rfl⟩⟩
  · have hβM : β ∈ M := htr.mem_of_mem hαM hβα
    have hβord : β.IsOrdinal := hα.mem hβα
    have hμM : colSliceSet om1 β ∈ M := colSliceSet_mem_of_isOrdinal hM hom1 hβord hom1M hβM
    let K := nameSlice M Pα (colSliceOrd om1 β)
    have hKM : K ∈ M := hM.nameSlice_mem hPM hμM
    let enum := csColEnum E K
    let Q := csColQ E K
    have henumM : enum ∈ M := hM.csColEnum_mem hEM hKM
    have hQM : Q ∈ M := hM.csColQ_mem hEM hKM
    have henumPf : ZFSet.IsZFPartialFunc enum := csColEnum_isZFPartialFunc hEpf hEord
    let leD := forcedCollapseLe M Pα leα om1 β Q enum
    have hleDM : leD ∈ M :=
      hM.forcedCollapseLe_mem hPM hleM hom1M hβM hQM henumM hom1 hβord henumPf
    refine hmk Q leD hQM hleDM fun Q' leD' hQ'M hleD'M ↦ ?_
    constructor
    · rintro (⟨h0, _⟩ | ⟨β', hβ'α, hαeq', hst⟩ | ⟨_, hall, _⟩)
      · exact (ZFSet.notMem_empty β (h0 ▸ hβα)).elim
      · have hβEq : β' = β :=
          ord_succ_injective (hα.mem hβ'α) hβord (hαeq'.symm.trans hαeq)
        subst hβEq
        obtain ⟨u, _, rfl, μ, _, hμEq, K', _, hK', en', hen'M, hen', hQ', hle'⟩ := hst
        have hμ' : μ = colSliceSet om1 β' :=
          hμEq.trans (colSliceSet_eq_succIter hom1 hβord).symm
        subst hμ'
        have hK'Eq : K' = K := (hasNameSlice_iff_eq hM hPM hμM).mp hK'
        subst hK'Eq
        have hen'Eq : en' = enum :=
          (hasCSColEnum_iff_eq htr hEM hen'M fun w hw ↦ htr.mem_of_mem henumM hw).mp hen'
        subst hen'Eq
        have hQ'Eq : Q' = Q :=
          (hasCSColQ_iff_eq htr hEM hQ'M fun ξ hξ ↦ htr.mem_of_mem hQM hξ).mp hQ'
        subst hQ'Eq
        exact ⟨rfl,
          (isClassForcedCollapseLe_iff_eq hM hPM hleM hom1M hβM hQM hleD'M
            hom1 hβord henumPf).mp hle'⟩
      · exact (hNotBoth β hβα hαeq hall).elim
    · rintro ⟨rfl, rfl⟩
      refine .inr (.inl ⟨β, hβα, hαeq, om1 ∪ β, hrud.union_mem hom1M hβM, rfl,
        colSliceSet om1 β, hμM, colSliceSet_eq_succIter hom1 hβord,
        K, hKM, (hasNameSlice_iff_eq hM hPM hμM).mpr rfl, enum, henumM,
        (hasCSColEnum_iff_eq htr hEM henumM fun w hw ↦ htr.mem_of_mem henumM hw).mpr rfl,
        (hasCSColQ_iff_eq htr hEM hQM fun ξ hξ ↦ htr.mem_of_mem hQM hξ).mpr rfl,
        (isClassForcedCollapseLe_iff_eq hM hPM hleM hom1M hβM hQM hleDM hom1 hβord henumPf).mpr
          rfl⟩)
  · by_cases hhit : ∃ Q₀ ∈ M, ∃ leD₀ ∈ M,
        ZFSet.pair α (ZFSet.pair Q₀ leD₀) ∈ ℓ ∧
        IsClassForcedProper M Pα leα Q₀ leD₀
    · obtain ⟨Q₀, hQ₀M, leD₀, hleD₀M, hℓmem, hfp₀⟩ := hhit
      refine hmk Q₀ leD₀ hQ₀M hleD₀M fun Q' leD' hQ'M hleD'M ↦ ?_
      constructor
      · rintro (⟨h0, _⟩ | ⟨β, hβα, hαeq, _⟩ | ⟨_, _, hlim⟩)
        · exact (ZFSet.notMem_empty ∅ (h0 ▸ heα)).elim
        · exact (hNotBoth β hβα hαeq hallα).elim
        · rcases hlim with ⟨hℓ', _⟩ | ⟨hno, _⟩
          · exact ZFSet.pair_injective (hℓpf.2 α _ _ hℓ' hℓmem)
          · exact (hno ⟨Q₀, hQ₀M, leD₀, hleD₀M, hℓmem, hfp₀⟩).elim
      · rintro ⟨rfl, rfl⟩
        exact .inr (.inr ⟨heα, hallα, .inl ⟨hℓmem, hfp₀⟩⟩)
    · refine hmk _ _ h1M hTrivM fun Q' leD' hQ'M hleD'M ↦ ?_
      constructor
      · rintro (⟨h0, _⟩ | ⟨β, hβα, hαeq, _⟩ | ⟨_, _, hlim⟩)
        · exact (ZFSet.notMem_empty ∅ (h0 ▸ heα)).elim
        · exact (hNotBoth β hβα hαeq hallα).elim
        · rcases hlim with ⟨hℓ', hfp'⟩ | ⟨_, ht⟩
          · exact (hhit ⟨Q', hQ'M, leD', hleD'M, hℓ', hfp'⟩).elim
          · exact (hasTrivStage_iff_eq_of_isZFModel hM).mp ht
      · rintro ⟨rfl, rfl⟩
        exact .inr (.inr ⟨heα, hallα,
          .inr ⟨hhit, (hasTrivStage_iff_eq_of_isZFModel hM).mpr ⟨rfl, rfl⟩⟩⟩)

/-- **Existence of the Countable-Support Iteration** inside any transitive `ZF` model `M`. -/
theorem IsZFModel.exists_csIter {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet : ZFSet.{u}} (hom1M : om1 ∈ M) (hEM : E ∈ M) (hℓM : ℓ ∈ M)
    (hκM : κSet ∈ M) (hom1 : om1.IsOrdinal) (hκOrd : κSet.IsOrdinal)
    (hEpf : ZFSet.IsZFPartialFunc E) (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal)
    (hℓpf : ZFSet.IsZFPartialFunc ℓ) :
    ∃ F ∈ M, IsClassCSIter M om1 E ℓ κSet F := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let A := insert κSet κSet
  have hAM : A ∈ M := hrud.insert_mem hκM hκM
  have hAord : A.IsOrdinal := by
    dsimp only [A]
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  let Erel := ZFSet.epsRel A
  have hErelM : Erel ∈ M := hM.epsRel_mem hAM
  have hwf : IsModelWellFounded M A Erel :=
    isModelWellFounded_of_wellFounded M (ZFSet.wellFounded_epsRel A)
  have hGdef : ModelDef M 3 fun xs ↦
      HasCSIterStep M om1 E ℓ (xs 0).1 (xs 1).1 (xs 2).1 :=
    (((uDef_hasCSIterStep.toModelDef htr).fix ⟨om1, hom1M⟩).fix ⟨E, hEM⟩).fix
      ⟨ℓ, hℓM⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFstep⟩ := hM.exists_wfRec hAM hErelM hwf hGdef
    fun a ha h _ _ ↦ hM.existsUnique_hasCSIterStep hom1M hEM a.2 h.2 hom1
      (hAord.mem ha) hEpf hEord hℓpf
  have hpred : ∀ α ∈ A, ZFSet.predRel A Erel α = α := fun α hα ↦ by
    ext β
    rw [ZFSet.mem_predRel_iff, ZFSet.pair_mem_epsRel_iff]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h,
      fun h ↦ ⟨hAord.isTransitive α hα h, hAord.isTransitive α hα h, hα, h⟩⟩
  refine ⟨F, hFM, hFpf, A, hAM, rfl, hFdom.symm, fun α hα ↦ ?_⟩
  have hαM := htr.mem_of_mem hAM hα
  have hst := hFstep ⟨α, hαM⟩ hα
  dsimp only at hst
  rw [hpred α hα] at hst
  exact ⟨ZFSet.zfRestrict F α, hM.zfRestrict_mem hFM hαM, rfl,
    ZFSet.zfApp F α, hM.zfApp_mem hFM, ZFSet.pair_zfApp_mem (hFdom.symm ▸ hα), hst⟩

/-- Uniqueness of the countable-support iteration table in `M`. -/
theorem IsZFModel.csIter_unique {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F₁ F₂ : ZFSet.{u}} (hom1M : om1 ∈ M) (hEM : E ∈ M)
    (hκM : κSet ∈ M) (hF₁M : F₁ ∈ M) (hF₂M : F₂ ∈ M) (hom1 : om1.IsOrdinal)
    (hκOrd : κSet.IsOrdinal) (hEpf : ZFSet.IsZFPartialFunc E)
    (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal) (hℓpf : ZFSet.IsZFPartialFunc ℓ)
    (hF₁ : IsClassCSIter M om1 E ℓ κSet F₁) (hF₂ : IsClassCSIter M om1 E ℓ κSet F₂) :
    F₁ = F₂ := by
  let htr := hM.isTransitiveClass
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hagree : ∀ γ : Ordinal.{u}, γ.toZFSet ∈ insert κSet κSet →
      ZFSet.zfApp F₁ γ.toZFSet = ZFSet.zfApp F₂ γ.toZFSet := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hγ
      have hγM := htr.mem_of_mem (hM.isRudimentaryClosed.insert_mem hκM hκM) hγ
      have hres : ZFSet.zfRestrict F₁ γ.toZFSet = ZFSet.zfRestrict F₂ γ.toZFSet := by
        ext w
        simp only [ZFSet.mem_zfRestrict_iff]
        constructor
        · rintro ⟨hw, β, hβγ, y, rfl⟩
          obtain ⟨δ, hδγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβγ
          have hδA : δ.toZFSet ∈ insert κSet κSet := hAord.isTransitive _ hγ hβγ
          have hy : y = ZFSet.zfApp F₁ δ.toZFSet := (ZFSet.zfApp_eq_of_pair_mem hF₁.1 hw).symm
          rw [hy, ih δ hδγ hδA]
          exact ⟨ZFSet.pair_zfApp_mem (hF₂.zfDom_eq.symm ▸ hδA), δ.toZFSet, hβγ, _, rfl⟩
        · rintro ⟨hw, β, hβγ, y, rfl⟩
          obtain ⟨δ, hδγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβγ
          have hδA : δ.toZFSet ∈ insert κSet κSet := hAord.isTransitive _ hγ hβγ
          have hy : y = ZFSet.zfApp F₂ δ.toZFSet := (ZFSet.zfApp_eq_of_pair_mem hF₂.1 hw).symm
          rw [hy, ← ih δ hδγ hδA]
          exact ⟨ZFSet.pair_zfApp_mem (hF₁.zfDom_eq.symm ▸ hδA), δ.toZFSet, hβγ, _, rfl⟩
      have hst₁ := (hF₁.step_at hγ).2
      have hst₂ := (hF₂.step_at hγ).2
      rw [← hres] at hst₂
      obtain ⟨_, _, huniq⟩ := hM.existsUnique_hasCSIterStep hom1M hEM hγM
        (hM.zfRestrict_mem hF₁M hγM) hom1 (ZFSet.isOrdinal_toZFSet γ) hEpf hEord hℓpf
      have h1 := huniq ⟨ZFSet.zfApp F₁ γ.toZFSet, hM.zfApp_mem hF₁M⟩ hst₁
      have h2 := huniq ⟨ZFSet.zfApp F₂ γ.toZFSet, hM.zfApp_mem hF₂M⟩ hst₂
      exact congrArg Subtype.val (h1.trans h2.symm)
  ext w
  constructor
  · intro hw
    obtain ⟨α, y, rfl⟩ := hF₁.1.1 w hw
    have hα : α ∈ insert κSet κSet := hF₁.zfDom_eq ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩
    have hαOrd := hAord.mem hα
    have hy : y = ZFSet.zfApp F₁ α := (ZFSet.zfApp_eq_of_pair_mem hF₁.1 hw).symm
    rw [hy, ← hαOrd.toZFSet_rank_eq, hagree α.rank (hαOrd.toZFSet_rank_eq.symm ▸ hα),
      hαOrd.toZFSet_rank_eq]
    exact ZFSet.pair_zfApp_mem (hF₂.zfDom_eq.symm ▸ hα)
  · intro hw
    obtain ⟨α, y, rfl⟩ := hF₂.1.1 w hw
    have hα : α ∈ insert κSet κSet := hF₂.zfDom_eq ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩
    have hαOrd := hAord.mem hα
    have hy : y = ZFSet.zfApp F₂ α := (ZFSet.zfApp_eq_of_pair_mem hF₂.1 hw).symm
    rw [hy, ← hαOrd.toZFSet_rank_eq, ← hagree α.rank (hαOrd.toZFSet_rank_eq.symm ▸ hα),
      hαOrd.toZFSet_rank_eq]
    exact ZFSet.pair_zfApp_mem (hF₁.zfDom_eq.symm ▸ hα)

end CSIterConstruct

/-! ### 3. Forcing Poset and Name Poset Verification -/

section CSIterPoset

/-- Any subset in `M` of an `M`-countable set is `M`-countable (pure `ZF`). -/
theorem IsZFModel.isModelCountable_of_subset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (haM : a ∈ M) (hbCnt : M.IsModelCountable b) (hab : a ⊆ b) :
    M.IsModelCountable a := by
  obtain ⟨_, f, hfM, ⟨hfSub, hfTot⟩, hfInj⟩ := hbCnt
  refine ⟨haM, ZFSet.zfRestrict f a, hM.zfRestrict_mem hfM haM,
    ⟨⟨fun w hw ↦ ?_, fun x hx ↦ ?_⟩,
     fun x₁ hx₁ x₂ hx₂ y h1 h2 ↦
      hfInj x₁ (hab hx₁) x₂ (hab hx₂) y
        (ZFSet.pair_mem_zfRestrict_iff.mp h1).1 (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩⟩
  · obtain ⟨hfw, x, hxa, y, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
    exact ZFSet.pair_mem_prod.mpr ⟨hxa, (ZFSet.pair_mem_prod.mp (hfSub hfw)).2⟩
  · obtain ⟨y, hy, huniq⟩ := hfTot x (hab hx)
    exact ⟨y, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hy, hx⟩,
      fun y' hy' ↦ huniq y' (ZFSet.pair_mem_zfRestrict_iff.mp hy').1⟩

theorem IsClassCSIter.mem_csPoset_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet) :
    p ∈ csPoset F α ↔
      p ∈ M ∧ ZFSet.IsZFPartialFunc p ∧ ZFSet.pfaDm p ⊆ α ∧
      M.IsModelCountable (ZFSet.pfaDm p) ∧
      ∀ β σ, ZFSet.pair β σ ∈ p →
        β ∈ α ∧ σ ∈ ordNameSpace M (csPoset F β) (csStageQ F β) ∧
        ForcesMem (csPoset F β) (csLe F β) ∅ σ (ZFSet.checkName ∅ (csStageQ F β)) := by
  let htr := hM.isTransitiveClass
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hαSub : α ⊆ insert κSet κSet := fun _ hz ↦ hAord.isTransitive α hα hz
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  have hst := hF.stage_mem hα
  have hEq := (hasCSPoset_iff_eq hM (hM.zfRestrict_mem hFM hαM) hst.1 hst.2.1).mp
    (hF.hasCSPoset_at hα)
  rw [hEq.1, mem_csPosetOf_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun β σ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨Pβ, leβ, Qβ, leDotβ, hst', hσ, hfor⟩
    obtain ⟨hβα, rfl, rfl, rfl, rfl⟩ := (hF.isStageAt_restrict_iff hαSub).mp hst'
    exact ⟨hβα, hσ, hfor⟩
  · rintro ⟨hβα, hσ, hfor⟩
    exact ⟨csPoset F β, csLe F β, csStageQ F β, csStageLe F β,
      (hF.isStageAt_restrict_iff hαSub).mpr ⟨hβα, rfl, rfl, rfl, rfl⟩, hσ, hfor⟩

theorem IsClassCSIter.pair_mem_csLe_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α q p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet) :
    ZFSet.pair q p ∈ csLe F α ↔
      q ∈ csPoset F α ∧ p ∈ csPoset F α ∧
      ∀ β τ, ZFSet.pair β τ ∈ p →
        ∃ σ, ZFSet.pair β σ ∈ q ∧
          ForcesMem (csPoset F β) (csLe F β) (ZFSet.zfRestrict q β)
            (ZFSet.pfaPairN ∅ σ τ) (csStageLe F β) := by
  let htr := hM.isTransitiveClass
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hαSub : α ⊆ insert κSet κSet := fun _ hz ↦ hAord.isTransitive α hα hz
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  have hst := hF.stage_mem hα
  have hEq := (hasCSPoset_iff_eq hM (hM.zfRestrict_mem hFM hαM) hst.1 hst.2.1).mp
    (hF.hasCSPoset_at hα)
  rw [hEq.2, mem_csLeOf_iff]
  constructor
  · rintro ⟨q', hq', p', hp', hpair, hord⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpair
    refine ⟨hEq.1 ▸ hq', hEq.1 ▸ hp', fun β τ hβτ ↦ ?_⟩
    obtain ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst', hfor⟩ := hord β τ hβτ
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := (hF.isStageAt_restrict_iff hαSub).mp hst'
    exact ⟨σ, hβσ, hfor⟩
  · rintro ⟨hq, hp, hord⟩
    refine ⟨q, hEq.1.symm ▸ hq, p, hEq.1.symm ▸ hp, rfl, fun β τ hβτ ↦ ?_⟩
    obtain ⟨σ, hβσ, hfor⟩ := hord β τ hβτ
    have hβα : β ∈ α := ((hF.mem_csPoset_iff hM hFM hκOrd hα).mp hp).2.2.1
      (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hβτ⟩)
    exact ⟨σ, hβσ, csPoset F β, csLe F β, csStageQ F β, csStageLe F β,
      (hF.isStageAt_restrict_iff hαSub).mpr ⟨hβα, rfl, rfl, rfl, rfl⟩, hfor⟩

theorem IsClassCSIter.zfRestrict_mem_csPoset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hβ : β ∈ insert κSet κSet) (hp : p ∈ csPoset F β) :
    ZFSet.zfRestrict p α ∈ csPoset F α := by
  let htr := hM.isTransitiveClass
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  obtain ⟨hpM, hpf, _, hcnt, hcoord⟩ := (hF.mem_csPoset_iff hM hFM hκOrd hβ).mp hp
  refine (hF.mem_csPoset_iff hM hFM hκOrd hα).mpr
    ⟨hM.zfRestrict_mem hpM hαM, zfRestrict_isZFPartialFunc hpf, ?_, ?_, fun γ σ hγσ ↦ ?_⟩
  · intro γ hγ; rw [zfDom_zfRestrict] at hγ; exact (ZFSet.mem_inter.mp hγ).2
  · have hsub : ZFSet.pfaDm (ZFSet.zfRestrict p α) ⊆ ZFSet.pfaDm p := fun γ hγ ↦ by
      rw [zfDom_zfRestrict] at hγ; exact (ZFSet.mem_inter.mp hγ).1
    exact hM.isModelCountable_of_subset (hM.zfDom_mem (hM.zfRestrict_mem hpM hαM)) hcnt hsub
  · obtain ⟨hγp, hγα⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hγσ
    exact ⟨hγα, (hcoord γ σ hγp).2⟩

theorem IsClassCSIter.zfRestrict_pair_mem_csLe {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β q p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hβ : β ∈ insert κSet κSet) (hqp : ZFSet.pair q p ∈ csLe F β) :
    ZFSet.pair (ZFSet.zfRestrict q α) (ZFSet.zfRestrict p α) ∈ csLe F α := by
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  obtain ⟨hq, hp, hord⟩ := (hF.pair_mem_csLe_iff hM hFM hκOrd hβ).mp hqp
  refine (hF.pair_mem_csLe_iff hM hFM hκOrd hα).mpr
    ⟨hF.zfRestrict_mem_csPoset hM hFM hκOrd hα hβ hq,
     hF.zfRestrict_mem_csPoset hM hFM hκOrd hα hβ hp, fun γ τ hγτ ↦ ?_⟩
  obtain ⟨hγp, hγα⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hγτ
  obtain ⟨σ, hγq, hfor⟩ := hord γ τ hγp
  have hγSub : γ ⊆ α := fun _ hz ↦ (hAord.mem hα).isTransitive γ hγα hz
  refine ⟨σ, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hγq, hγα⟩, ?_⟩
  rw [zfRestrict_zfRestrict hγSub]
  exact hfor

/-- Every stage `α ≤ κSet` of `IsClassCSIter` in a `ZFC` model `M` yields a valid forcing poset
`(csPoset F α, csLe F α, ∅)` and a valid name poset `(csStageQ F α, csStageLe F α)`. -/
theorem IsClassCSIter.isZFForcingPoset_and_isNamePoset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F : ZFSet.{u}} (hom1M : om1 ∈ M) (hEM : E ∈ M) (hFM : F ∈ M)
    (hom1 : om1.IsOrdinal) (hκOrd : κSet.IsOrdinal)
    (hEpf : ZFSet.IsZFPartialFunc E) (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) :
    ∀ α ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F α) (csLe F α) ∅ ∧
      IsNamePoset (csPoset F α) (csLe F α) (csStageQ F α) (csStageLe F α) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hMain : ∀ γ : Ordinal.{u}, γ.toZFSet ∈ insert κSet κSet →
      ZFSet.IsZFForcingPoset (csPoset F γ.toZFSet) (csLe F γ.toZFSet) ∅ ∧
      IsNamePoset (csPoset F γ.toZFSet) (csLe F γ.toZFSet)
        (csStageQ F γ.toZFSet) (csStageLe F γ.toZFSet) := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hγ
      have hγSub : γ.toZFSet ⊆ insert κSet κSet := fun _ hz ↦ hAord.isTransitive _ hγ hz
      have hIH : ∀ β ∈ γ.toZFSet,
          ZFSet.IsZFForcingPoset (csPoset F β) (csLe F β) ∅ ∧
          IsNamePoset (csPoset F β) (csLe F β) (csStageQ F β) (csStageLe F β) :=
        fun β hβ ↦ by
          obtain ⟨δ, hδγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
          exact ih δ hδγ (hγSub hβ)
      have hEmpty : (∅ : ZFSet.{u}) ∈ csPoset F γ.toZFSet := by
        have hd : ZFSet.pfaDm (∅ : ZFSet.{u}) = ∅ := by
          ext x; simp [ZFSet.pfa_mem_dom_i]
        refine (hF.mem_csPoset_iff hzf hFM hκOrd hγ).mpr
          ⟨hrud.empty_mem, ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim,
            fun _ _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
           by rw [hd]; exact fun _ h ↦ (ZFSet.notMem_empty _ h).elim, ?_,
           fun _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
        rw [hd]
        exact ⟨hrud.empty_mem, ∅, hrud.empty_mem,
          ⟨⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim,
            fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
           fun _ _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩⟩
      have hPos : ZFSet.IsZFForcingPoset (csPoset F γ.toZFSet) (csLe F γ.toZFSet) ∅ := by
        refine ⟨hEmpty, ?_, ?_, ?_, ?_⟩
        · intro w hw
          obtain ⟨q, p, hq, hp, rfl⟩ : ∃ q p, q ∈ csPoset F γ.toZFSet ∧
              p ∈ csPoset F γ.toZFSet ∧ w = ZFSet.pair q p := by
            have hst := hF.stage_mem hγ
            have hγM := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hγ)
            have hEq := (hasCSPoset_iff_eq hzf (hzf.zfRestrict_mem hFM hγM) hst.1 hst.2.1).mp
              (hF.hasCSPoset_at hγ)
            rw [hEq.2, mem_csLeOf_iff] at hw
            obtain ⟨q, hq, p, hp, rfl, _⟩ := hw
            exact ⟨q, p, hEq.1 ▸ hq, hEq.1 ▸ hp, rfl⟩
          exact ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩
        · intro p hp
          refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hγ).mpr ⟨hp, hp, fun β τ hβτ ↦ ?_⟩
          obtain ⟨hβγ, _, hfor⟩ :=
            ((hF.mem_csPoset_iff hzf hFM hκOrd hγ).mp hp).2.2.2.2 β τ hβτ
          obtain ⟨hPβ, hQβ⟩ := hIH β hβγ
          have hpβ := hF.zfRestrict_mem_csPoset hzf hFM hκOrd (hγSub hβγ) hγ hp
          exact ⟨τ, hβτ,
            hQβ.forcesMem_refl hPβ (ForcesMem.mono hPβ hpβ (hPβ.2.2.2.2 _ hpβ) hfor)⟩
        · intro r hr q hq p hp hrq hqp
          refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hγ).mpr ⟨hr, hp, fun β τ hβτ ↦ ?_⟩
          obtain ⟨ρ, hβρ, hfor2⟩ :=
            ((hF.pair_mem_csLe_iff hzf hFM hκOrd hγ).mp hqp).2.2 β τ hβτ
          obtain ⟨σ, hβσ, hfor1⟩ :=
            ((hF.pair_mem_csLe_iff hzf hFM hκOrd hγ).mp hrq).2.2 β ρ hβρ
          have hβγ := ((hF.mem_csPoset_iff hzf hFM hκOrd hγ).mp hp).2.2.2.2 β τ hβτ |>.1
          obtain ⟨hPβ, hQβ⟩ := hIH β hβγ
          have hrβ := hF.zfRestrict_mem_csPoset hzf hFM hκOrd (hγSub hβγ) hγ hr
          have hrqβ := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd (hγSub hβγ) hγ hrq
          have hσQ := ForcesMem.mono hPβ hrβ (hPβ.2.2.2.2 _ hrβ)
            (((hF.mem_csPoset_iff hzf hFM hκOrd hγ).mp hr).2.2.2.2 β σ hβσ).2.2
          have hρQ := ForcesMem.mono hPβ hrβ (hPβ.2.2.2.2 _ hrβ)
            (((hF.mem_csPoset_iff hzf hFM hκOrd hγ).mp hq).2.2.2.2 β ρ hβρ).2.2
          have hτQ := ForcesMem.mono hPβ hrβ (hPβ.2.2.2.2 _ hrβ)
            (((hF.mem_csPoset_iff hzf hFM hκOrd hγ).mp hp).2.2.2.2 β τ hβτ).2.2
          exact ⟨σ, hβσ,
            hQβ.forcesMem_trans hPβ hσQ hρQ hτQ hfor1 (ForcesMem.mono hPβ hrβ hrqβ hfor2)⟩
        · intro p hp
          exact (hF.pair_mem_csLe_iff hzf hFM hκOrd hγ).mpr
            ⟨hp, hEmpty, fun _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
      refine ⟨hPos, ?_⟩
      obtain ⟨hpair, Pα, hPα, leα, hleα, Qα, hQα, leDotα, hleDα, hy, _, hcase⟩ :=
        hF.step_at hγ
      have hst : IsStageAt F γ.toZFSet Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
      rw [csPoset_of_isStageAt hF.1 hst, csLe_of_isStageAt hF.1 hst] at hPos ⊢
      rw [csStageQ_of_isStageAt hF.1 hst, csStageLe_of_isStageAt hF.1 hst]
      have hTriv : HasTrivStage M Qα leDotα → IsNamePoset Pα leα Qα leDotα := fun ht ↦ by
        obtain ⟨rfl, rfl⟩ := (hasTrivStage_iff_eq_of_isZFModel hzf).mp ht
        refine isNamePoset_trivNameLe hPos ?_
        rw [← Ordinal.toZFSet_zero]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one
      rcases hcase with ⟨_, ht⟩ | ⟨β, hβγ, _, hsucc⟩ | ⟨_, _, hlim⟩
      · exact hTriv ht
      · obtain ⟨u, _, rfl, μ, _, hμEq, K, hKM, hK, enum, henumM, henum, hQ, hleD⟩ := hsucc
        have hβord := (ZFSet.isOrdinal_toZFSet γ).mem hβγ
        have hβM := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hγSub hβγ)
        have hμM := colSliceSet_mem_of_isOrdinal hzf hom1 hβord hom1M hβM
        have hμ' : μ = colSliceSet om1 β :=
          hμEq.trans (colSliceSet_eq_succIter hom1 hβord).symm
        subst hμ'
        have hKEq : K = nameSlice M Pα (colSliceOrd om1 β) :=
          (hasNameSlice_iff_eq hzf hPα hμM).mp hK
        subst hKEq
        have henumEq : enum = csColEnum E (nameSlice M Pα (colSliceOrd om1 β)) :=
          (hasCSColEnum_iff_eq htr hEM henumM
            fun w hw ↦ htr.mem_of_mem (hzf.csColEnum_mem hEM hKM) hw).mp henum
        subst henumEq
        have hQEq : Qα = csColQ E (nameSlice M Pα (colSliceOrd om1 β)) :=
          (hasCSColQ_iff_eq htr hEM hQα
            fun ξ hξ ↦ htr.mem_of_mem (hzf.csColQ_mem hEM hKM) hξ).mp hQ
        subst hQEq
        have henumPf :
            ZFSet.IsZFPartialFunc (csColEnum E (nameSlice M Pα (colSliceOrd om1 β))) :=
          csColEnum_isZFPartialFunc hEpf hEord
        have hleDEq : leDotα = forcedCollapseLe M Pα leα om1 β
            (csColQ E (nameSlice M Pα (colSliceOrd om1 β)))
            (csColEnum E (nameSlice M Pα (colSliceOrd om1 β))) :=
          (isClassForcedCollapseLe_iff_eq hzf hPα hleα hom1M hβM hQα hleDα
            hom1 hβord henumPf).mp hleD
        rw [hleDEq]
        exact hM.isNamePoset_forcedCollapseLe hPos hPα hleα hom1M hβM hom1 hβord
          (empty_mem_csColQ _ _)
      · rcases hlim with ⟨_, hfp⟩ | ⟨_, ht⟩
        · exact ((isClassForcedProper_iff_isForcedProper hzf hPα hleα hQα hleDα).mp hfp).2.1
        · exact hTriv ht
  intro α hα
  have hαOrd := hAord.mem hα
  rw [← hαOrd.toZFSet_rank_eq]
  exact hMain α.rank (hαOrd.toZFSet_rank_eq.symm ▸ hα)

end CSIterPoset

end ZFClass
