module

public import PaperLib.SetTheory.IteratedProperForcing.SuccMaster

/-!
# Successor-Stage Master Condition Extension

This module completes the successor step of Shelah's countable-support properness preservation
theorem by combining `SuccMaster.exists_master_ordName` and `SuccMaster.exists_gen_witness_below`
with two dense sets in `P_α`:

- `decideOrdDense`: decides whether a `P_α`-name `τ` equals `checkName ∅ a` for some `a ∈ Q_α`.
- `projWitDense`: witnesses membership of `checkName ∅ a` in `projDenseName F α D` via a condition
  `d ∈ D`.
- `IsClassCSIter.exists_succ_master_cond`: given a countable model `X ∈ M` closed under the
  successor-stage Skolem operations, `p ∈ P_{α+1}`, and an `(X, P_α)`-generic `q₀ ≤ p ↾ α`,
  builds an `(X, P_{α+1})`-generic master condition `q ≤ p` with `q ↾ α = q₀` and
  `pfaDm q \ α ⊆ X`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

section SuccStep

private lemma insert_self_isOrdinal {κSet : ZFSet.{u}} (hκOrd : κSet.IsOrdinal) :
    (insert κSet κSet).IsOrdinal := by
  rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
  exact ZFSet.isOrdinal_toZFSet _

/-- Dense subset of `pSet` deciding whether a `P`-name `τ` equals `checkName ∅ a` for some
`a ∈ Q`. -/
noncomputable def decideOrdDense (pSet leSet Q τ : ZFSet.{u}) : ZFSet.{u} :=
  pSet.sep fun s ↦
    (∃ a ∈ Q, ForcesEq pSet leSet s τ (ZFSet.checkName ∅ a)) ∨
    (∀ s' ∈ pSet, ZFSet.pair s' s ∈ leSet →
      ∀ a ∈ Q, ¬ ForcesEq pSet leSet s' τ (ZFSet.checkName ∅ a))

@[simp]
theorem mem_decideOrdDense_iff {pSet leSet Q τ s : ZFSet.{u}} :
    s ∈ decideOrdDense pSet leSet Q τ ↔
      s ∈ pSet ∧
        ((∃ a ∈ Q, ForcesEq pSet leSet s τ (ZFSet.checkName ∅ a)) ∨
         (∀ s' ∈ pSet, ZFSet.pair s' s ∈ leSet →
           ∀ a ∈ Q, ¬ ForcesEq pSet leSet s' τ (ZFSet.checkName ∅ a))) :=
  ZFSet.mem_sep

theorem IsZFModel.decideOrdDense_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet Q τ : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hQM : Q ∈ M) (hτM : τ ∈ M) :
    decideOrdDense pSet leSet Q τ ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hFeq : ModelDef M 2 fun xs ↦ ForcesEq pSet leSet (xs 0).1 τ (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ((((uDef_forcesEq.toModelDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
        ![1, 0, 2]).fix ⟨τ, hτM⟩
  have hDec : ModelDef M 1 fun xs ↦
      ∃ a ∈ Q, ForcesEq pSet leSet (xs 0).1 τ (ZFSet.checkName ∅ a) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, haQ, hEq⟩
        have haM := htr.mem_of_mem hQM haQ
        exact ⟨⟨a, haM⟩, ⟨ZFSet.checkName ∅ a, hM.pfa_check_mem hrud.empty_mem haM⟩,
          haQ, (hasCheckName_iff_eq hM haM).mpr rfl, hEq⟩
      · rintro ⟨a, c, haQ, hc, hEq⟩
        have hcEq : c.1 = ZFSet.checkName ∅ a.1 := (hasCheckName_iff_eq hM a.2).mp hc
        exact ⟨a.1, haQ, hcEq ▸ hEq⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 1 ⟨Q, hQM⟩).and <|
        ((uDef_hasCheckName.toModelDef htr).relabel ![1, 0]).and <|
        (hFeq.relabel ![2, 0])
  have hNo : ModelDef M 1 fun xs ↦
      ∀ s' ∈ pSet, ZFSet.pair s' (xs 0).1 ∈ leSet →
        ∀ a ∈ Q, ¬ ForcesEq pSet leSet s' τ (ZFSet.checkName ∅ a) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h s' hs'P hs's ⟨a, haQ, hEq⟩
        exact h s'.1 hs'P hs's a haQ hEq
      · intro h s' hs'P hs's a haQ hEq
        exact h ⟨s', htr.mem_of_mem hpM hs'P⟩ hs'P hs's ⟨a, haQ, hEq⟩) <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).imp <|
        (mDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).imp <| (hDec.relabel ![0]).not
  exact (hDec.or hNo).sep_mem htr hM.satisfiesComprehension hpM

theorem decideOrdDense_isDense {pSet leSet one Q τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) :
    IsModelDenseSubset pSet leSet (decideOrdDense pSet leSet Q τ) := by
  refine isModelDenseSubset_iff.mpr ⟨ZFSet.sep_subset, fun q hq ↦ ?_⟩
  by_cases h : ∃ s' ∈ pSet, ZFSet.pair s' q ∈ leSet ∧
      ∃ a ∈ Q, ForcesEq pSet leSet s' τ (ZFSet.checkName ∅ a)
  · obtain ⟨s', hs'P, hs'q, ha⟩ := h
    exact ⟨s', mem_decideOrdDense_iff.mpr ⟨hs'P, .inl ha⟩, hs'q⟩
  · refine ⟨q, mem_decideOrdDense_iff.mpr ⟨hq, .inr fun s' hs'P hs'q a haQ hEq ↦
      h ⟨s', hs'P, hs'q, a, haQ, hEq⟩⟩, hP.2.2.1 q hq⟩

/-- Dense subset of `P_α` witnessing membership of `checkName ∅ a` in `projDenseName F α D`,
or ruling out all extensions doing so. -/
noncomputable def projWitDense (F α D a : ZFSet.{u}) : ZFSet.{u} :=
  (csPoset F α).sep fun s ↦
    (∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
      ∀ τ, ZFSet.pair α τ ∈ d →
        ForcesMem (csPoset F α) (csLe F α) s
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) ∨
    (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
      ∀ d ∈ D, ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α →
        ∃ τ, ZFSet.pair α τ ∈ d ∧
          ¬ ForcesMem (csPoset F α) (csLe F α) s'
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α))

@[simp]
theorem mem_projWitDense_iff {F α D a s : ZFSet.{u}} :
    s ∈ projWitDense F α D a ↔
      s ∈ csPoset F α ∧
        ((∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
            ∀ τ, ZFSet.pair α τ ∈ d →
              ForcesMem (csPoset F α) (csLe F α) s
                (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) ∨
         (∀ s' ∈ csPoset F α, ZFSet.pair s' s ∈ csLe F α →
            ∀ d ∈ D, ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α →
              ∃ τ, ZFSet.pair α τ ∈ d ∧
                ¬ ForcesMem (csPoset F α) (csLe F α) s'
                  (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α))) :=
  ZFSet.mem_sep

theorem IsClassCSIter.projWitDense_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α D a : ZFSet.{u}} (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα : α ∈ insert κSet κSet) (hDM : D ∈ M) (haM : a ∈ M) :
    projWitDense F α D a ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  obtain ⟨hPM, hleM, _, hleDotM⟩ := hF.stage_mem hα
  have hcaM : ZFSet.checkName ∅ a ∈ M := hM.pfa_check_mem hrud.empty_mem haM
  have hWit : ModelDef M 1 fun xs ↦
      ∃ d ∈ D, ZFSet.pair (xs 0).1 (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) (xs 0).1
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨d, hdD, hsrd, hfor⟩
        have hdM := htr.mem_of_mem hDM hdD
        refine ⟨⟨d, hdM⟩, ⟨ZFSet.zfRestrict d α, hM.zfRestrict_mem hdM hαM⟩,
          hdD, rfl, hsrd, fun τ hατ ↦ ?_⟩
        have hpnM := hrud.pfa_pairN_mem hrud.empty_mem hcaM τ.2
        exact ⟨⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ.1, hpnM⟩, rfl,
          (hasForcesMem_iff_forcesMem hM hPM hleM hpnM hleDotM).mpr (hfor τ.1 hατ)⟩
      · rintro ⟨d, rd, hdD, hrd, hsrd, hfor⟩
        refine ⟨d.1, hdD, hrd ▸ hsrd, fun τ hατ ↦ ?_⟩
        have hτM := pfa_pairR_mem htr (htr.mem_of_mem d.2 hατ)
        obtain ⟨pn, hpnEq, hfm⟩ := hfor ⟨τ, hτM⟩ hατ
        exact (hasForcesMem_iff_forcesMem hM hPM hleM (hpnEq ▸ pn.2) hleDotM).mp
          (hpnEq ▸ hfm)) <|
      ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 1 ⟨D, hDM⟩).and <|
        ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨α, hαM⟩).relabel
          ![1, 0]).and <|
        (mDef_pairMem_const htr ⟨csLe F α, hleM⟩ 2 0).and <|
        ModelDef.all <|
          (((uDef_pairMem.toModelDef htr).fix ⟨α, hαM⟩).relabel ![0, 2]).imp <|
          ModelDef.ex <|
            ((((uDef_isPairName.toModelDef htr).fix ⟨∅, hrud.empty_mem⟩).fix
              ⟨ZFSet.checkName ∅ a, hcaM⟩).relabel ![1, 0]).and <|
            (((((uDef_hasForcesMem.toModelDef htr).fix ⟨csPoset F α, hPM⟩).fix
              ⟨csLe F α, hleM⟩).relabel ![1, 2, 0]).fix
                ⟨csStageLe F α, hleDotM⟩).relabel ![4, 0]
  have hNo : ModelDef M 1 fun xs ↦
      ∀ s' ∈ csPoset F α, ZFSet.pair s' (xs 0).1 ∈ csLe F α →
        ∀ d ∈ D, ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α →
          ∃ τ, ZFSet.pair α τ ∈ d ∧
            ¬ ForcesMem (csPoset F α) (csLe F α) s'
              (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h s' hs'P hs's ⟨d, hdD, hs'd, hfor⟩
        obtain ⟨τ, hατ, hnot⟩ := h s'.1 hs'P hs's d hdD hs'd
        exact hnot (hfor τ hατ)
      · intro h s' hs'P hs's d hdD hs'd
        by_contra hAll
        refine h ⟨s', htr.mem_of_mem hPM hs'P⟩ hs'P hs's ⟨d, hdD, hs'd, fun τ hατ ↦ ?_⟩
        by_contra hnot
        exact hAll ⟨τ, hατ, hnot⟩) <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨csPoset F α, hPM⟩).imp <|
        (mDef_pairMem_const htr ⟨csLe F α, hleM⟩ 0 1).imp <| (hWit.relabel ![0]).not
  exact (hWit.or hNo).sep_mem htr hM.satisfiesComprehension hPM

theorem projWitDense_isDense {F α D a : ZFSet.{u}}
    (hPα : ZFSet.IsZFForcingPoset (csPoset F α) (csLe F α) ∅) :
    IsModelDenseSubset (csPoset F α) (csLe F α) (projWitDense F α D a) := by
  refine isModelDenseSubset_iff.mpr ⟨ZFSet.sep_subset, fun q hq ↦ ?_⟩
  by_cases h : ∃ s' ∈ csPoset F α, ZFSet.pair s' q ∈ csLe F α ∧
      ∃ d ∈ D, ZFSet.pair s' (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) s'
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)
  · obtain ⟨s', hs'P, hs'q, hd⟩ := h
    exact ⟨s', mem_projWitDense_iff.mpr ⟨hs'P, .inl hd⟩, hs'q⟩
  · refine ⟨q, mem_projWitDense_iff.mpr ⟨hq, .inr fun s' hs'P hs'q d hdD hs'd ↦ ?_⟩, hPα.2.2.1 q hq⟩
    by_contra hAll
    refine h ⟨s', hs'P, hs'q, d, hdD, hs'd, fun τ hατ ↦ ?_⟩
    by_contra hnot
    exact hAll ⟨τ, hατ, hnot⟩

/-- **Successor-stage master condition extension**: given a countable set `X ∈ M` closed under
the stage-`α` Skolem operations, a Kueker club surjection name `hDot`, a condition
`p ∈ csPoset F (insert α α)` with `α`-coordinate in `X`, and an `(X, P_α)`-generic condition
`q₀ ≤ p ↾ α`, extends `q₀` to an `(X, P_{α+1})`-generic condition `q ≤ p` with `q ↾ α = q₀` and
`pfaDm q \ α ⊆ X`. -/
theorem IsClassCSIter.exists_succ_master_cond {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α X hDot p q₀ : ZFSet.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hQOrd : ∀ γ ∈ insert κSet κSet, (csStageQ F γ).IsOrdinal)
    (hα : α ∈ κSet) (hXcnt : M.IsModelCountable X) (hαX : α ∈ X)
    (hCheck0X : ZFSet.checkName ∅ ∅ ∈ X) (hhDotM : hDot ∈ M)
    (hClub : PfaForces M (csPoset F α) (csLe F α) ∅ fClubSurj
      ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α,
        ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot] default)
    (hAppCl : ∀ t ∈ finSubsetsM M (X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α)),
      ∀ n : ℕ, ∃ w ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
        PfaForces M (csPoset F α) (csLe F α) ∅ fAppValEq
          ![ZFSet.checkName ∅ (csStageQ F α), t.prod {∅},
            ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, hDot, w] default)
    (hProjX : ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
      projDenseName F α D ∈ X)
    (hDecX : ∀ τ ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
      decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ ∈ X)
    (hDecWit : ∀ τ ∈ X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α),
      ∀ s ∈ X ∩ csPoset F α,
        (∃ a ∈ csStageQ F α, ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a)) →
        ∃ a ∈ X ∩ csStageQ F α, ForcesEq (csPoset F α) (csLe F α) s τ (ZFSet.checkName ∅ a))
    (hWitX : ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
      ∀ a ∈ X ∩ csStageQ F α, projWitDense F α D a ∈ X)
    (hWitMem : ∀ D ∈ X, IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D →
      ∀ a ∈ X ∩ csStageQ F α, ∀ s ∈ X ∩ csPoset F α,
        (∃ d ∈ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
          ∀ τ, ZFSet.pair α τ ∈ d →
            ForcesMem (csPoset F α) (csLe F α) s
              (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)) →
        ∃ d ∈ X ∩ D, ZFSet.pair s (ZFSet.zfRestrict d α) ∈ csLe F α ∧
          ∀ τ, ZFSet.pair α τ ∈ d →
            ForcesMem (csPoset F α) (csLe F α) s
              (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α))
    (hp : p ∈ csPoset F (insert α α))
    (hRanp : ∀ τ, ZFSet.pair α τ ∈ p → τ ∈ X)
    (hq₀ : q₀ ∈ csPoset F α)
    (hq₀p : ZFSet.pair q₀ (ZFSet.zfRestrict p α) ∈ csLe F α)
    (hq₀Gen : IsModelGenericCond (csPoset F α) (csLe F α) X q₀) :
    ∃ q ∈ csPoset F (insert α α),
      ZFSet.zfRestrict q α = q₀ ∧
      (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ X) ∧
      ZFSet.pair q p ∈ csLe F (insert α α) ∧
      IsModelGenericCond (csPoset F (insert α α)) (csLe F (insert α α)) X q := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hAord := insert_self_isOrdinal hκOrd
  have hαA : α ∈ insert κSet κSet := ZFSet.mem_insert_iff.mpr (.inr hα)
  have hα1A : insert α α ∈ insert κSet κSet := by
    have hαOrd := hκOrd.mem hα
    have hlt : α.rank < κSet.rank :=
      Ordinal.toZFSet_mem_toZFSet_iff.mp (by rwa [hαOrd.toZFSet_rank_eq, hκOrd.toZFSet_rank_eq])
    have hle : α.rank + 1 ≤ κSet.rank := by
      rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hlt
    rw [ZFSet.mem_insert_iff]
    rcases eq_or_lt_of_le hle with heq | hlt'
    · left
      rw [← hκOrd.toZFSet_rank_eq, ← heq, Ordinal.toZFSet_add_one, hαOrd.toZFSet_rank_eq]
    · right
      have hm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt'
      rwa [Ordinal.toZFSet_add_one, hαOrd.toZFSet_rank_eq, hκOrd.toZFSet_rank_eq] at hm
  obtain ⟨hPM, hleM, hQM, hleDotM⟩ := hF.stage_mem hαA
  obtain ⟨hPα, hQα⟩ := hPos α hαA
  have hQαOrd := hQOrd α hαA
  have heQ : (∅ : ZFSet.{u}) ∈ csStageQ F α := hQα.1
  let Xbase := X ∩ inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α)
  have hInBM : inBaseNames M (csPoset F α) (csLe F α) (csStageQ F α) ∈ M :=
    hzf.inBaseNames_mem hPM hleM hQM hQαOrd
  have hXbM : Xbase ∈ M := hrud.inter_mem hXcnt.1 hInBM
  have hXbCnt : M.IsModelCountable Xbase :=
    hM.isModelCountable_subset hXbM hXcnt fun _ h ↦ (ZFSet.mem_inter.mp h).1
  have hXbInBase : ∀ τ ∈ Xbase, PfaForces M (csPoset F α) (csLe F α) ∅ fInBase0
      ![ZFSet.checkName ∅ (csStageQ F α), τ] default := fun τ hτ ↦
    (mem_inBaseNames_iff.mp (ZFSet.mem_inter.mp hτ).2).2
  obtain ⟨_, hppf, _, _, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα1A).mp hp
  obtain ⟨aDot, haXb, haQ, haEqP⟩ :
      ∃ aDot, aDot ∈ Xbase ∧
        ForcesMem (csPoset F α) (csLe F α) ∅ aDot (ZFSet.checkName ∅ (csStageQ F α)) ∧
        ∀ τ, ZFSet.pair α τ ∈ p → τ = aDot := by
    by_cases h : ∃ τ, ZFSet.pair α τ ∈ p
    · obtain ⟨a, hαa⟩ := h
      obtain ⟨_, haOrd, haQ⟩ := hpcoord α a hαa
      have haM : a ∈ M := (mem_ordNameSpace_iff.mp haOrd).2
      refine ⟨a, ZFSet.mem_inter.mpr ⟨hRanp a hαa, mem_inBaseNames_iff.mpr
        ⟨hzf.ordNameSpace_subset_nameSlice hPα.1 hQM haOrd,
         hM.forces_inBase_of_forcesMem hPα hPM hleM hQM haM haQ⟩⟩,
        haQ, fun τ hατ ↦ hppf.2 α τ a hατ hαa⟩
    · have hc0Ord : ZFSet.checkName ∅ ∅ ∈ ordNameSpace M (csPoset F α) (csStageQ F α) :=
        checkName_mem_ordNameSpace hzf hPα.1 hQαOrd hQM heQ
      have hc0M : ZFSet.checkName ∅ ∅ ∈ M := (mem_ordNameSpace_iff.mp hc0Ord).2
      have hc0Q : ForcesMem (csPoset F α) (csLe F α) ∅
          (ZFSet.checkName ∅ ∅) (ZFSet.checkName ∅ (csStageQ F α)) :=
        (forcesMem_checkName_iff hPα hPα.1).mpr heQ
      refine ⟨ZFSet.checkName ∅ ∅, ZFSet.mem_inter.mpr ⟨hCheck0X, mem_inBaseNames_iff.mpr
        ⟨hzf.ordNameSpace_subset_nameSlice hPα.1 hQM hc0Ord,
         hM.forces_inBase_of_forcesMem hPα hPM hleM hQM hc0M hc0Q⟩⟩,
        hc0Q, fun τ hατ ↦ (h ⟨τ, hατ⟩).elim⟩
  obtain ⟨σ, hσOrd, hσQ, hσa, hσGen⟩ :=
    hM.exists_master_ordName hPα hPM hleM hQM hQαOrd heQ hleDotM hhDotM
      hXbCnt hXbInBase hAppCl haXb haQ hClub
  have hσM : σ ∈ M := (mem_ordNameSpace_iff.mp hσOrd).2
  let q := iterSnoc q₀ α σ
  obtain ⟨_, hq₀pf, hq₀dom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hq₀
  have hqP : q ∈ csPoset F (insert α α) :=
    hF.iterSnoc_mem_csPoset hM hFM hκOrd hα1A hq₀ hσOrd hσQ
  have hqRes : ZFSet.zfRestrict q α = q₀ := by
    change ZFSet.zfRestrict (iterSnoc q₀ α σ) α = q₀
    rw [zfRestrict_iterSnoc_eq (ZFSet.mem_irrefl α),
      zfRestrict_eq_self_of_zfDom_subset hq₀pf hq₀dom]
  have hqDom : ∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ X := fun ξ hξ hξα ↦ by
    change ξ ∈ ZFSet.pfaDm (iterSnoc q₀ α σ) at hξ
    rw [zfDom_iterSnoc, ZFSet.mem_insert_iff] at hξ
    rcases hξ with rfl | h
    · exact hαX
    · exact (hξα (ZFSet.mem_inter.mp h).2).elim
  have hqp : ZFSet.pair q p ∈ csLe F (insert α α) := by
    refine hF.iterSnoc_pair_mem_csLe hM hFM hκOrd hα1A hq₀ hσOrd hσQ hp hq₀p fun τ hατ ↦ ?_
    rw [haEqP τ hατ]
    exact ForcesMem.mono hPα hq₀ (hPα.2.2.2.2 q₀ hq₀) hσa
  refine ⟨q, hqP, hqRes, hqDom, hqp, isModelGenericCond_iff.mpr fun D hDX hD r hr hrq ↦ ?_⟩
  have hDM : D ∈ M := htr.mem_of_mem hXcnt.1 hDX
  have hDsub : D ⊆ csPoset F (insert α α) := (isModelDenseSubset_iff.mp hD).1
  obtain ⟨_, hrpf, _, _, hrcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα1A).mp hr
  obtain ⟨_, _, hrqord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hα1A).mp hrq
  obtain ⟨τ_r, hατr, hτrLe⟩ := hrqord α σ (pair_mem_iterSnoc_iff.mpr (.inl ⟨rfl, rfl⟩))
  let r₀ := ZFSet.zfRestrict r α
  have hr₀P : r₀ ∈ csPoset F α := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hα1A hr
  have hr₀q₀ : ZFSet.pair r₀ q₀ ∈ csLe F α := by
    rw [← hqRes]; exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hα1A hrq
  obtain ⟨_, hτrOrd, hτrQ0⟩ := hrcoord α τ_r hατr
  have hτrM : τ_r ∈ M := (mem_ordNameSpace_iff.mp hτrOrd).2
  have hτrQ : ForcesMem (csPoset F α) (csLe F α) r₀ τ_r (ZFSet.checkName ∅ (csStageQ F α)) :=
    ForcesMem.mono hPα hr₀P (hPα.2.2.2.2 r₀ hr₀P) hτrQ0
  let Ddot := projDenseName F α D
  obtain ⟨hDdotInB, hDdotDense⟩ :=
    hF.projDenseName_forces_dense hM hFM hκOrd hPos hQOrd hα1A hDM hD
  have hDdotXb : Ddot ∈ Xbase :=
    ZFSet.mem_inter.mpr ⟨hProjX D hDX hD, mem_inBaseNames_iff.mpr
      ⟨hF.projDenseName_mem_nameSlice hzf hFM hPα hαA hDM, hDdotInB⟩⟩
  obtain ⟨u₁, hu₁P, hu₁r₀, τ, hτXb, c, hcQ, hτQ, hτD, hcτr, hcτ⟩ :=
    hM.exists_gen_witness_below hPα hPM hleM hQM hleDotM hXbM hDdotXb hσM hr₀P hτrM
      hDdotDense hσGen hτrQ hτrLe
  have hu₁q₀ : ZFSet.pair u₁ q₀ ∈ csLe F α := hPα.2.2.2.1 u₁ hu₁P r₀ hr₀P q₀ hq₀ hu₁r₀ hr₀q₀
  obtain ⟨s₁, hs₁E, hs₁X, u₂, hu₂P, hu₂u₁, hu₂s₁⟩ :=
    (isModelGenericCond_iff.mp hq₀Gen)
      (decideOrdDense (csPoset F α) (csLe F α) (csStageQ F α) τ)
      (hDecX τ hτXb) (decideOrdDense_isDense hPα) u₁ hu₁P hu₁q₀
  obtain ⟨hs₁P, hs₁Or⟩ := mem_decideOrdDense_iff.mp hs₁E
  have hs₁Dec : ∃ a ∈ csStageQ F α,
      ForcesEq (csPoset F α) (csLe F α) s₁ τ (ZFSet.checkName ∅ a) := by
    rcases hs₁Or with h | hNo
    · exact h
    · have hτQu₂ := ForcesMem.mono hPα hu₂P hu₂u₁ hτQ
      obtain ⟨v, hvP, hvu₂, a', ha'Q, hEq⟩ :=
        forcesMem_checkName_left hτQu₂ u₂ hu₂P (hPα.2.2.1 u₂ hu₂P)
      exact (hNo v hvP (hPα.2.2.2.1 v hvP u₂ hu₂P s₁ hs₁P hvu₂ hu₂s₁) a' ha'Q hEq).elim
  obtain ⟨a, haXQ, hs₁τa⟩ := hDecWit τ hτXb s₁ (ZFSet.mem_inter.mpr ⟨hs₁X, hs₁P⟩) hs₁Dec
  have hτa : ForcesEq (csPoset F α) (csLe F α) u₂ τ (ZFSet.checkName ∅ a) :=
    ForcesEq.mono hPα hu₂P hu₂s₁ hs₁τa
  have hu₂q₀ : ZFSet.pair u₂ q₀ ∈ csLe F α := hPα.2.2.2.1 u₂ hu₂P u₁ hu₁P q₀ hq₀ hu₂u₁ hu₁q₀
  obtain ⟨s₂, hs₂E, hs₂X, u₃, hu₃P, hu₃u₂, hu₃s₂⟩ :=
    (isModelGenericCond_iff.mp hq₀Gen)
      (projWitDense F α D a) (hWitX D hDX hD a haXQ) (projWitDense_isDense hPα) u₂ hu₂P hu₂q₀
  obtain ⟨hs₂P, hs₂Or⟩ := mem_projWitDense_iff.mp hs₂E
  have hu₃u₁ : ZFSet.pair u₃ u₁ ∈ csLe F α := hPα.2.2.2.1 u₃ hu₃P u₂ hu₂P u₁ hu₁P hu₃u₂ hu₂u₁
  have hs₂Wit : ∃ d ∈ D, ZFSet.pair s₂ (ZFSet.zfRestrict d α) ∈ csLe F α ∧
      ∀ ρ, ZFSet.pair α ρ ∈ d →
        ForcesMem (csPoset F α) (csLe F α) s₂
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) ρ) (csStageLe F α) := by
    rcases hs₂Or with h | hNo
    · exact h
    · have hτDu₃ := ForcesMem.mono hPα hu₃P hu₃u₁ hτD
      obtain ⟨v, hvP, hvu₃, π', t', hπ't', _, hvt', hvEq⟩ :=
        (forcesMem_iff.mp hτDu₃).2 u₃ hu₃P (hPα.2.2.1 u₃ hu₃P)
      obtain ⟨a', r', hpairEq, _, hr'P, d', hd'D, hr'd', hr'for⟩ :=
        mem_projDenseName_iff.mp hπ't'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpairEq
      have hvs₂ : ZFSet.pair v s₂ ∈ csLe F α := hPα.2.2.2.1 v hvP u₃ hu₃P s₂ hs₂P hvu₃ hu₃s₂
      have hvd' : ZFSet.pair v (ZFSet.zfRestrict d' α) ∈ csLe F α :=
        hPα.2.2.2.1 v hvP t' hr'P _ (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hα1A (hDsub hd'D))
          hvt' hr'd'
      obtain ⟨ρ, hαρ, hnot⟩ := hNo v hvP hvs₂ d' hd'D hvd'
      have hvu₂ : ZFSet.pair v u₂ ∈ csLe F α := hPα.2.2.2.1 v hvP u₃ hu₃P u₂ hu₂P hvu₃ hu₃u₂
      have haa' : ForcesEq (csPoset F α) (csLe F α) v
          (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ a') :=
        (ForcesEq.mono hPα hvP hvu₂ hτa).symm.trans hPα hvEq
      exact (hnot (ForcesMem.congr_left hPα
        (forcesEq_pairName hPα haa'.symm (forcesEq_refl hPα hvP))
        (ForcesMem.mono hPα hvP hvt' (hr'for ρ hαρ)))).elim
  obtain ⟨d, hdXD, hs₂d, hs₂for⟩ :=
    hWitMem D hDX hD a haXQ s₂ (ZFSet.mem_inter.mpr ⟨hs₂X, hs₂P⟩) hs₂Wit
  have hdD : d ∈ D := (ZFSet.mem_inter.mp hdXD).2
  have hdP : d ∈ csPoset F (insert α α) := hDsub hdD
  have hccOrd : ZFSet.checkName ∅ c ∈ ordNameSpace M (csPoset F α) (csStageQ F α) :=
    checkName_mem_ordNameSpace hzf hPα.1 hQαOrd hQM hcQ
  have hccQ0 : ForcesMem (csPoset F α) (csLe F α) ∅
      (ZFSet.checkName ∅ c) (ZFSet.checkName ∅ (csStageQ F α)) :=
    (forcesMem_checkName_iff hPα hPα.1).mpr hcQ
  let w := iterSnoc u₃ α (ZFSet.checkName ∅ c)
  have hwP : w ∈ csPoset F (insert α α) :=
    hF.iterSnoc_mem_csPoset hM hFM hκOrd hα1A hu₃P hccOrd hccQ0
  have hu₃r₀ : ZFSet.pair u₃ r₀ ∈ csLe F α := hPα.2.2.2.1 u₃ hu₃P u₁ hu₁P r₀ hr₀P hu₃u₁ hu₁r₀
  have hwr : ZFSet.pair w r ∈ csLe F (insert α α) := by
    refine hF.iterSnoc_pair_mem_csLe hM hFM hκOrd hα1A hu₃P hccOrd hccQ0 hr hu₃r₀ fun ρ hαρ ↦ ?_
    have hρEq : ρ = τ_r := hrpf.2 α ρ τ_r hαρ hατr
    rw [hρEq]
    exact ForcesMem.mono hPα hu₃P hu₃u₁ hcτr
  have hu₃dα : ZFSet.pair u₃ (ZFSet.zfRestrict d α) ∈ csLe F α :=
    hPα.2.2.2.1 u₃ hu₃P s₂ hs₂P _ (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hα1A hdP)
      hu₃s₂ hs₂d
  have hwd : ZFSet.pair w d ∈ csLe F (insert α α) := by
    obtain ⟨_, _, _, _, hdcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα1A).mp hdP
    refine hF.iterSnoc_pair_mem_csLe hM hFM hκOrd hα1A hu₃P hccOrd hccQ0 hdP hu₃dα fun ρ hαρ ↦ ?_
    have hcQu₃ := (forcesMem_checkName_iff hPα hu₃P).mpr hcQ
    have haQu₃ := (forcesMem_checkName_iff hPα hu₃P).mpr (ZFSet.mem_inter.mp haXQ).2
    have hρQu₃ := ForcesMem.mono hPα hu₃P (hPα.2.2.2.2 u₃ hu₃P) (hdcoord α ρ hαρ).2.2
    have hca : ForcesMem (csPoset F α) (csLe F α) u₃
        (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c) (ZFSet.checkName ∅ a)) (csStageLe F α) :=
      ForcesMem.congr_left hPα
        (forcesEq_pairName hPα (forcesEq_refl hPα hu₃P) (ForcesEq.mono hPα hu₃P hu₃u₂ hτa))
        (ForcesMem.mono hPα hu₃P hu₃u₁ hcτ)
    have haρ : ForcesMem (csPoset F α) (csLe F α) u₃
        (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) ρ) (csStageLe F α) :=
      ForcesMem.mono hPα hu₃P hu₃s₂ (hs₂for ρ hαρ)
    exact hQα.forcesMem_trans hPα hcQu₃ haQu₃ hρQu₃ hca haρ
  exact ⟨d, hdD, (ZFSet.mem_inter.mp hdXD).1, w, hwP, hwr, hwd⟩

end SuccStep

end ZFClass
