module

public import PaperLib.SetTheory.IteratedProperForcing.ClubSurj

/-!
# Successor-Stage Master Conditions for Countable-Support Iterations

This module proves the successor-stage master condition extension lemma for Shelah's
countable-support properness preservation theorem:

1. **Projected dense names and generic witnesses**:
   - `projDenseName`: projects a dense subset `D ⊆ P_{α+1}` to a `P_α`-name for a dense subset
     of `(Q_α, leDot_α)`.
   - `IsZFCModel.forces_dense_and_inBase_of_checkName_sub` and
     `IsClassCSIter.projDenseName_forces_dense`.
   - `IsZFCModel.exists_gen_witness_below`: extracts ground-model witnesses in `Xbase` from
     a forced `(Xname, Q)`-generic condition.
2. **Base names and master ordinal names**:
   - `inBaseNames`: ground-model set of `P`-names in `nameSlice M P (Q.rank + 1)` forced to lie
     in `properBase Q`.
   - `IsZFCModel.exists_master_ordName`: builds an ordinal name `σ ∈ ordNameSpace M P Q` forced
     to extend `aDot` and be `(Xbase × {∅}, Q)`-generic from a Kueker club surjection `hDot`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

/-! ### 1. Projected Dense Names and Generic Witnesses -/

section ProjDense

/-- Free-variable `Formula (Fin 2)` form of `fInBase`. -/
abbrev fInBase0 : Language.set.Formula (Fin 2) := fInBase (fVar 0) (fVar 1)

/-- Free-variable `Formula (Fin 3)` form of `fIsDense`. -/
abbrev fIsDense0 : Language.set.Formula (Fin 3) := fIsDense (fVar 0) (fVar 1) (fVar 2)

/-- Free-variable `Formula (Fin 4)` form of `fIsGenCond`. -/
abbrev fIsGenCond0 : Language.set.Formula (Fin 4) :=
  fIsGenCond (fVar 0) (fVar 1) (fVar 2) (fVar 3)

/-- Projects a subset `D ⊆ P_{α+1}` to a `P_α`-name for a subset of `Q_α`:
`⟨check a, r⟩ ∈ projDenseName F α D` iff `a ∈ Q_α`, `r ∈ P_α`, and some `d ∈ D` has
`r ≤ d ↾ α` and `r ⊩ check a ≤ τ` whenever `⟨α, τ⟩ ∈ d`. -/
noncomputable def projDenseName (F α D : ZFSet.{u}) : ZFSet.{u} :=
  (ordNameBase (csPoset F α) (csStageQ F α)).sep fun z ↦
    ∃ a r : ZFSet.{u}, z = ZFSet.pair (ZFSet.checkName ∅ a) r ∧
      a ∈ csStageQ F α ∧ r ∈ csPoset F α ∧
      ∃ d ∈ D, ZFSet.pair r (ZFSet.zfRestrict d α) ∈ csLe F α ∧
        ∀ τ, ZFSet.pair α τ ∈ d →
          ForcesMem (csPoset F α) (csLe F α) r
            (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α)

@[simp]
theorem mem_projDenseName_iff {F α D z : ZFSet.{u}} :
    z ∈ projDenseName F α D ↔
      ∃ a r : ZFSet.{u}, z = ZFSet.pair (ZFSet.checkName ∅ a) r ∧
        a ∈ csStageQ F α ∧ r ∈ csPoset F α ∧
        ∃ d ∈ D, ZFSet.pair r (ZFSet.zfRestrict d α) ∈ csLe F α ∧
          ∀ τ, ZFSet.pair α τ ∈ d →
            ForcesMem (csPoset F α) (csLe F α) r
              (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α) := by
  simp only [projDenseName, ZFSet.mem_sep, mem_ordNameBase_iff, and_iff_right_iff_imp]
  rintro ⟨a, r, rfl, ha, hr, _⟩
  exact ⟨a, ha, r, hr, rfl⟩

theorem IsClassCSIter.projDenseName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α D : ZFSet.{u}} (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα : α ∈ insert κSet κSet) (hDM : D ∈ M) :
    projDenseName F α D ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  obtain ⟨hPM, hleM, hQM, hleDotM⟩ := hF.stage_mem hα
  have hBaseM : ordNameBase (csPoset F α) (csStageQ F α) ∈ M :=
    hM.ordNameBase_mem hPM hQM
  have hDef : ModelDef M 1 fun xs ↦
      ∃ a r : ZFSet.{u}, (xs 0).1 = ZFSet.pair (ZFSet.checkName ∅ a) r ∧
        a ∈ csStageQ F α ∧ r ∈ csPoset F α ∧
        ∃ d ∈ D, ZFSet.pair r (ZFSet.zfRestrict d α) ∈ csLe F α ∧
          ∀ τ, ZFSet.pair α τ ∈ d →
            ForcesMem (csPoset F α) (csLe F α) r
              (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) (csStageLe F α) := by
    refine ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, r, hzEq, haQ, hrP, d, hdD, hrl, hfor⟩
        have haM := htr.mem_of_mem hQM haQ
        have hrM := htr.mem_of_mem hPM hrP
        have hdM := htr.mem_of_mem hDM hdD
        have hcaM := hM.pfa_check_mem hrud.empty_mem haM
        have hrdM := hM.zfRestrict_mem hdM hαM
        refine ⟨⟨a, haM⟩, ⟨r, hrM⟩, ⟨ZFSet.checkName ∅ a, hcaM⟩,
          (hasCheckName_iff_eq hM haM).mpr rfl, hzEq, haQ, hrP, ⟨d, hdM⟩, hdD,
          ⟨ZFSet.zfRestrict d α, hrdM⟩, rfl, hrl, fun τ hατ ↦ ?_⟩
        have hpnM := hrud.pfa_pairN_mem hrud.empty_mem hcaM τ.2
        exact ⟨⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ.1, hpnM⟩, rfl,
          (hasForcesMem_iff_forcesMem hM hPM hleM hpnM hleDotM).mpr (hfor τ.1 hατ)⟩
      · rintro ⟨a, r, ca, hca, hzEq, haQ, hrP, d, hdD, rd, hrd, hrl, hfor⟩
        have hcaEq : ca.1 = ZFSet.checkName ∅ a.1 := (hasCheckName_iff_eq hM a.2).mp hca
        refine ⟨a.1, r.1, hcaEq ▸ hzEq, haQ, hrP, d.1, hdD, hrd ▸ hrl, fun τ hατ ↦ ?_⟩
        have hτM := pfa_pairR_mem htr (htr.mem_of_mem d.2 hατ)
        obtain ⟨pn, hpnEq, hfm⟩ := hfor ⟨τ, hτM⟩ hατ
        rw [hcaEq] at hpnEq
        exact (hasForcesMem_iff_forcesMem hM hPM hleM (hpnEq ▸ pn.2) hleDotM).mp
          (hpnEq ▸ hfm)) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_hasCheckName.toModelDef htr).relabel ![2, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![0, 1, 3]).and <|
        (ModelDef.of_mem_const 2 ⟨csStageQ F α, hQM⟩).and <|
        (ModelDef.of_mem_const 1 ⟨csPoset F α, hPM⟩).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨D, hDM⟩).and <|
          ModelDef.ex <|
            ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨α, hαM⟩).relabel
              ![1, 0]).and <|
            (mDef_pairMem_const htr ⟨csLe F α, hleM⟩ 3 0).and <|
            ModelDef.all <|
              (((uDef_pairMem.toModelDef htr).fix ⟨α, hαM⟩).relabel ![0, 2]).imp <|
              ModelDef.ex <|
                (((uDef_isPairName.toModelDef htr).fix ⟨∅, hrud.empty_mem⟩).relabel
                  ![4, 1, 0]).and <|
                (((((uDef_hasForcesMem.toModelDef htr).fix ⟨csPoset F α, hPM⟩).fix
                  ⟨csLe F α, hleM⟩).relabel ![1, 2, 0]).fix
                    ⟨csStageLe F α, hleDotM⟩).relabel ![5, 0]
  exact hDef.sep_mem htr hM.satisfiesComprehension hBaseM

theorem IsClassCSIter.projDenseName_mem_nameSlice {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α D : ZFSet.{u}} (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ZFSet.IsZFForcingPoset (csPoset F α) (csLe F α) ∅)
    (hα : α ∈ insert κSet κSet) (hDM : D ∈ M) :
    projDenseName F α D ∈ nameSlice M (csPoset F α) ((csStageQ F α).rank + 1) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨_, _, hQM, _⟩ := hF.stage_mem hα
  refine mem_nameSlice_add_one_iff.mpr ⟨hF.projDenseName_mem hM hFM hα hDM, fun z hz ↦ ?_⟩
  obtain ⟨a, r, rfl, haQ, hrP, _⟩ := mem_projDenseName_iff.mp hz
  exact ZFSet.pair_mem_prod.mpr
    ⟨hM.checkName_mem_nameSlice hPos.1 hrud.empty_mem a (htr.mem_of_mem hQM haQ)
      (ZFSet.rank_lt_of_mem haQ), hrP⟩

theorem IsZFModel.ordNameSpace_subset_nameSlice {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet Q : ZFSet.{u}} (heP : (∅ : ZFSet.{u}) ∈ pSet) (hQM : Q ∈ M) :
    ordNameSpace M pSet Q ⊆ nameSlice M pSet (Q.rank + 1) := fun σ hσ ↦ by
  obtain ⟨hsub, hσM⟩ := mem_ordNameSpace_iff.mp hσ
  refine mem_nameSlice_add_one_iff.mpr ⟨hσM, fun z hz ↦ ?_⟩
  obtain ⟨a, haQ, r, hrP, rfl⟩ := mem_ordNameBase_iff.mp (hsub hz)
  exact ZFSet.pair_mem_prod.mpr
    ⟨hM.checkName_mem_nameSlice heP hM.isRudimentaryClosed.empty_mem a
      (hM.isTransitiveClass.mem_of_mem hQM haQ) (ZFSet.rank_lt_of_mem haQ), hrP⟩

/-- If `∅ ⊩ τ ∈ check Q`, then `∅ ⊩ fInBase (check Q) τ`. -/
theorem IsZFCModel.forces_inBase_of_forcesMem {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q τ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hτM : τ ∈ M)
    (hfor : ForcesMem pSet leSet ∅ τ (ZFSet.checkName ∅ Q)) :
    PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, τ] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  let tuple : Fin 5 → M := ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩,
    ⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨τ, hτM⟩]
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let pre : Fin 5 → M₀ := fun idx ↦
    ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
  have hpre : ∀ idx, j (pre idx).1 = (tuple idx).1 := fun idx ↦
    (Classical.choose_spec (hcov idx)).2
  have hje : j ∅ = ∅ :=
    isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
  have hP₀ : ZFSet.IsZFForcingPoset (pre 0).1 (pre 1).1 ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
      (by simpa [tuple, hpre 0, hpre 1, hje] using hP)
  have hfor₀ : ForcesMem (pre 0).1 (pre 1).1 ∅ (pre 4).1 (pre 3).1 :=
    (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (pre 4).2 (pre 3).2).mp <|
      (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩, pre 4, pre 3]).mpr
        (by simpa [tuple, hpre 0, hpre 1, hje, hpre 4, hpre 3] using
          (hasForcesMem_iff_forcesMem hzf hpM hleM hτM hcQM).mpr hfor)
  let v₀ : Fin 2 → M₀ := ![pre 3, pre 4]
  have hFor₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fInBase0 (fun i ↦ (v₀ i).1) default := by
    refine forces_of_dense hP₀ hP₀.1 fun q hq _ ↦ ?_
    obtain ⟨G₀, hqG, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hq
    have htrN := genericExtension_isTransitiveClass htr₀ (G := G₀)
    have hmem : ZFSet.nameVal G₀ (pre 4).1 ∈ ZFSet.nameVal G₀ (pre 3).1 :=
      (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ (pre 4).2 (pre 3).2).mpr
        ⟨∅, hG₀.2.1, hfor₀⟩
    have hReal : fInBase0.Realize (M := M₀.genericExtension G₀)
        (fun i ↦ ⟨ZFSet.nameVal G₀ (v₀ i).1, ⟨(v₀ i).1, (v₀ i).2, rfl⟩⟩) :=
      (realize_fInBase htrN _ _ _ _).mpr (.inl hmem)
    obtain ⟨r₀, hr₀G, hForR₀⟩ :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₀ fInBase0).mp hReal
    obtain ⟨r', hr'G, hr'q, hr'r₀⟩ := hG₀.2.2.2.1 q hqG r₀ hr₀G
    exact ⟨r', hG₀.1 r' hr'G, hr'q, hForR₀.mono hP₀ (hG₀.1 r' hr'G) hr'r₀⟩
  have hjv : (fun i : Fin 2 ↦ j (v₀ i).1) = ![ZFSet.checkName ∅ Q, τ] := by
    funext i; fin_cases i
    · exact hpre 3
    · exact hpre 4
  have hM' := (forces_formula_elem_iff hzf₀ hzf hj fInBase0
    (pre 0) (pre 1) ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩ v₀).mp hFor₀
  simpa [tuple, hpre 0, hpre 1, hje, hjv] using hM'

private theorem uDef_checkNameSub :
    UniformDef IsTransitiveClass.{u} 3 fun C xs ↦
      ∀ z ∈ (xs 2).1, ∃ a ∈ (xs 1).1, ∃ ca ∈ C, HasCheckName C a ca ∧
        ∃ r ∈ (xs 0).1, z = ZFSet.pair ca r :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h z hz
      obtain ⟨a, ha, ca, hcaC, hca, r, hr, hzEq⟩ := h z.1 hz
      exact ⟨⟨a, htr.mem_of_mem (xs 1).2 ha⟩, ha, ⟨ca, hcaC⟩, hca,
        ⟨r, htr.mem_of_mem (xs 0).2 hr⟩, hr, hzEq⟩
    · intro h z hz
      obtain ⟨a, ha, ca, hca, r, hr, hzEq⟩ := h ⟨z, htr.mem_of_mem (xs 2).2 hz⟩ hz
      exact ⟨a.1, ha, ca.1, ca.2, hca, r.1, hr, hzEq⟩) <|
    UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
      UniformDef.ex <| (uDef_hasCheckName.relabel ![1, 0]).and <|
      UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
        uDef_isPair.relabel ![1, 0, 3]

private theorem uDef_denseStep :
    UniformDef IsTransitiveClass.{u} 5 fun C xs ↦
      ∀ b ∈ (xs 2).1, ∀ r ∈ (xs 0).1, ∃ u ∈ (xs 0).1, ZFSet.pair u r ∈ (xs 1).1 ∧
        ∃ a ∈ (xs 2).1, ∃ ca cb pn : ZFSet.{u},
          ca ∈ C ∧ cb ∈ C ∧ pn ∈ C ∧
          HasCheckName C a ca ∧ HasCheckName C b cb ∧ pn = ZFSet.pfaPairN ∅ ca cb ∧
          HasForcesMem C (xs 0).1 (xs 1).1 u pn (xs 3).1 ∧
          HasForcesMem C (xs 0).1 (xs 1).1 u ca (xs 4).1 :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h b hb r hr
      obtain ⟨u, hu, hur, a, ha, ca, cb, pn, hcaC, hcbC, hpnC, hca, hcb, hpn, hf1, hf2⟩ :=
        h b.1 hb r.1 hr
      have heC : (∅ : ZFSet.{u}) ∈ C := by
        have h1 : ZFSet.pair (ZFSet.singletonName ∅ ca) ∅ ∈ pn := by
          rw [hpn]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        exact pfa_pairR_mem htr (htr.mem_of_mem hpnC h1)
      exact ⟨⟨u, htr.mem_of_mem (xs 0).2 hu⟩, hu, hur,
        ⟨a, htr.mem_of_mem (xs 2).2 ha⟩, ha,
        ⟨∅, heC⟩, rfl, ⟨ca, hcaC⟩, ⟨cb, hcbC⟩, ⟨pn, hpnC⟩,
        hca, hcb, hpn, hf1, hf2⟩
    · intro h b hb r hr
      obtain ⟨u, hu, hur, a, ha, e, he, ca, cb, pn, hca, hcb, hpn, hf1, hf2⟩ :=
        h ⟨b, htr.mem_of_mem (xs 2).2 hb⟩ hb ⟨r, htr.mem_of_mem (xs 0).2 hr⟩ hr
      exact ⟨u.1, hu, hur, a.1, ha, ca.1, cb.1, pn.1, ca.2, cb.2, pn.2,
        hca, hcb, he ▸ hpn, hf1, hf2⟩) <|
    UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
    UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
    UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
    (uDef_pairMem.relabel ![0, 1, 4]).and <|
    UniformDef.ex <| (UniformDef.of_mem 0 6).and <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
    UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
      (uDef_hasCheckName.relabel ![4, 2]).and <|
      (uDef_hasCheckName.relabel ![7, 1]).and <|
      (uDef_isPairName.relabel ![3, 2, 1, 0]).and <|
      (uDef_hasForcesMem.relabel ![8, 9, 5, 0, 11]).and <|
      uDef_hasForcesMem.relabel ![8, 9, 5, 2, 12]

/-- A name `Ddot ⊆ ordNameBase P Q` satisfying the dense-step property is forced by `∅` to lie
in `properBase Q` and be a dense subset of `(Q, leDot)`. -/
theorem IsZFCModel.forces_dense_and_inBase_of_checkName_sub {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot Ddot : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M)
    (hDdotM : Ddot ∈ M)
    (hsub : ∀ z ∈ Ddot, ∃ a ∈ Q, ∃ r ∈ pSet, z = ZFSet.pair (ZFSet.checkName ∅ a) r)
    (hdense_step : ∀ b ∈ Q, ∀ r ∈ pSet, ∃ u ∈ pSet, ZFSet.pair u r ∈ leSet ∧
      ∃ a ∈ Q,
        ForcesMem pSet leSet u (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b))
          leDot ∧
        ForcesMem pSet leSet u (ZFSet.checkName ∅ a) Ddot) :
    PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, Ddot] default ∧
    PfaForces M pSet leSet ∅ fIsDense0 ![ZFSet.checkName ∅ Q, leDot, Ddot] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  let tuple : Fin 6 → M :=
    ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩,
      ⟨Ddot, hDdotM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩]
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let pre : Fin 6 → M₀ := fun idx ↦
    ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
  have hpre0 : j (pre 0).1 = pSet := (Classical.choose_spec (hcov 0)).2
  have hpre1 : j (pre 1).1 = leSet := (Classical.choose_spec (hcov 1)).2
  have hpre2 : j (pre 2).1 = Q := (Classical.choose_spec (hcov 2)).2
  have hpre3 : j (pre 3).1 = leDot := (Classical.choose_spec (hcov 3)).2
  have hpre4 : j (pre 4).1 = Ddot := (Classical.choose_spec (hcov 4)).2
  have hpre5 : j (pre 5).1 = ZFSet.checkName ∅ Q := (Classical.choose_spec (hcov 5)).2
  have hje : j ∅ = ∅ :=
    isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
  have hP₀ : ZFSet.IsZFForcingPoset (pre 0).1 (pre 1).1 ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
      (by simpa [hpre0, hpre1, hje] using hP)
  have hcQ₀ : (pre 5).1 = ZFSet.checkName ∅ (pre 2).1 :=
    (hasCheckName_iff_eq hzf₀ (pre 2).2).mp <|
      (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 5]).mpr
        (by simpa [hpre2, hpre5] using (hasCheckName_iff_eq hzf hQM).mpr rfl)
  have hsub₀ : ∀ z ∈ (pre 4).1, ∃ a ∈ (pre 2).1, ∃ r ∈ (pre 0).1,
      z = ZFSet.pair (ZFSet.checkName ∅ a) r := by
    have h := (uDef_checkNameSub.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 2, pre 4]).mpr (by
        intro z hz
        simp only [Matrix.cons_val, hpre4] at hz
        obtain ⟨a, ha, r, hr, rfl⟩ := hsub z hz
        have haM := htr.mem_of_mem hQM ha
        exact ⟨a, by simpa [hpre2] using ha, ZFSet.checkName ∅ a,
          hzf.pfa_check_mem hrud.empty_mem haM,
          (hasCheckName_iff_eq hzf haM).mpr rfl, r, by simpa [hpre0] using hr, rfl⟩)
    intro z hz
    obtain ⟨a, ha, ca, _, hca, r, hr, rfl⟩ := h z hz
    exact ⟨a, ha, r, hr, by rw [hca.eq]⟩
  have hstep₀ : ∀ b ∈ (pre 2).1, ∀ r ∈ (pre 0).1,
      ∃ u ∈ (pre 0).1, ZFSet.pair u r ∈ (pre 1).1 ∧
      ∃ a ∈ (pre 2).1,
        ForcesMem (pre 0).1 (pre 1).1 u
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b)) (pre 3).1 ∧
        ForcesMem (pre 0).1 (pre 1).1 u (ZFSet.checkName ∅ a) (pre 4).1 := by
    have h := (uDef_denseStep.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, pre 2, pre 3, pre 4]).mpr (by
        intro b hb r hr
        simp only [Matrix.cons_val_zero, Matrix.cons_val, hpre2, hpre0] at hb hr
        obtain ⟨u, hu, hur, a, ha, hf1, hf2⟩ := hdense_step b hb r hr
        have haM := htr.mem_of_mem hQM ha
        have hbM := htr.mem_of_mem hQM hb
        have hcaM := hzf.pfa_check_mem hrud.empty_mem haM
        have hcbM := hzf.pfa_check_mem hrud.empty_mem hbM
        have hpnM := hrud.pfa_pairN_mem hrud.empty_mem hcaM hcbM
        exact ⟨u, by simpa [hpre0] using hu, by simpa [hpre1] using hur, a,
          by simpa [hpre2] using ha, ZFSet.checkName ∅ a, ZFSet.checkName ∅ b,
          ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b), hcaM, hcbM, hpnM,
          (hasCheckName_iff_eq hzf haM).mpr rfl, (hasCheckName_iff_eq hzf hbM).mpr rfl, rfl,
          by simpa [hpre0, hpre1, hpre3] using
            (hasForcesMem_iff_forcesMem hzf hpM hleM hpnM hleDotM).mpr hf1,
          by simpa [hpre0, hpre1, hpre4] using
            (hasForcesMem_iff_forcesMem hzf hpM hleM hcaM hDdotM).mpr hf2⟩)
    intro b hb r hr
    obtain ⟨u, hu, hur, a, ha, ca, cb, pn, hcaM, hcbM, hpnM, hca, hcb, hpn, hf1, hf2⟩ :=
      h b hb r hr
    have hcaEq := hca.eq; have hcbEq := hcb.eq
    rw [hcaEq, hcbEq] at hpn
    refine ⟨u, hu, hur, a, ha, ?_, ?_⟩
    · exact (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (hpn ▸ hpnM) (pre 3).2).mp
        (hpn ▸ hf1)
    · exact (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (hcaEq ▸ hcaM) (pre 4).2).mp
        (hcaEq ▸ hf2)
  have hExt : ∀ G₀ : Set ZFSet.{u}, M₀.IsGenericFilter (pre 0).1 (pre 1).1 ∅ G₀ →
      ZFSet.nameVal G₀ (pre 4).1 ⊆ (pre 2).1 ∧
      IsModelDenseSubset (pre 2).1
        (ZFSet.nameVal G₀ (pre 3).1) (ZFSet.nameVal G₀ (pre 4).1) := by
    intro G₀ hG₀
    have hDsub : ZFSet.nameVal G₀ (pre 4).1 ⊆ (pre 2).1 := fun y hy ↦ by
      obtain ⟨π, r, _, hpair, hyEq⟩ := ZFSet.mem_nameVal_iff.mp hy
      obtain ⟨a, ha, r', _, hEq⟩ := hsub₀ _ hpair
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
      rw [← hyEq, ZFSet.nameVal_checkName hG₀.2.1]; exact ha
    refine ⟨hDsub, isModelDenseSubset_iff.mpr ⟨hDsub, fun b hb ↦ ?_⟩⟩
    have hbM := htr₀.mem_of_mem (pre 2).2 hb
    let Eb := (pre 0).1.sep fun u ↦
      ∃ a ∈ (pre 2).1,
        ForcesMem (pre 0).1 (pre 1).1 u
          (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b)) (pre 3).1 ∧
        ForcesMem (pre 0).1 (pre 1).1 u (ZFSet.checkName ∅ a) (pre 4).1
    have hcbM := hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem hbM
    have hEbM : Eb ∈ M₀ :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨a, ha, hf1, hf2⟩
          have haM := htr₀.mem_of_mem (pre 2).2 ha
          have hcaM := hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem haM
          have hpnM := hzf₀.isRudimentaryClosed.pfa_pairN_mem hzf₀.isRudimentaryClosed.empty_mem
            hcaM hcbM
          exact ⟨⟨a, haM⟩, ha, ⟨ZFSet.checkName ∅ a, hcaM⟩,
            ⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b), hpnM⟩,
            (hasCheckName_iff_eq hzf₀ haM).mpr rfl, rfl,
            (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 hpnM (pre 3).2).mpr hf1,
            (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 hcaM (pre 4).2).mpr hf2⟩
        · rintro ⟨a, ha, ca, pn, hca, hpn, hf1, hf2⟩
          have hcaEq := hca.eq
          rw [hcaEq] at hpn
          exact ⟨a.1, ha,
            (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (hpn ▸ pn.2) (pre 3).2).mp
              (hpn ▸ hf1),
            (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (hcaEq ▸ ca.2) (pre 4).2).mp
              (hcaEq ▸ hf2)⟩) <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 (pre 2)).and <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_hasCheckName.toModelDef htr₀).relabel ![2, 1]).and <|
          ((((uDef_isPairName.toModelDef htr₀).fix
            ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩).relabel
            ![1, 0, 2]).fix ⟨ZFSet.checkName ∅ b, hcbM⟩).relabel ![1, 0] |>.and <|
          (((((uDef_hasForcesMem.toModelDef htr₀).fix (pre 0)).fix (pre 1)).relabel
            ![1, 2, 0]).fix (pre 3)).relabel ![3, 0] |>.and <|
          (((((uDef_hasForcesMem.toModelDef htr₀).fix (pre 0)).fix (pre 1)).relabel
            ![1, 2, 0]).fix (pre 4)).relabel ![3, 1]).sep_mem
        htr₀ hzf₀.satisfiesComprehension (pre 0).2
    have hEbDense : IsModelDenseSubset (pre 0).1 (pre 1).1 Eb :=
      isModelDenseSubset_iff.mpr ⟨ZFSet.sep_subset, fun r hr ↦ by
        obtain ⟨u, hu, hur, a, ha, hf1, hf2⟩ := hstep₀ b hb r hr
        exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, a, ha, hf1, hf2⟩, hur⟩⟩
    obtain ⟨u, huG, huEb⟩ := hG₀.2.2.2.2 Eb hEbM
      (isModelDenseSubset_iff.mp hEbDense).1 (isModelDenseSubset_iff.mp hEbDense).2
    obtain ⟨_, a, ha, hf1, hf2⟩ := ZFSet.mem_sep.mp huEb
    have haM := htr₀.mem_of_mem (pre 2).2 ha
    have hcaM := hzf₀.pfa_check_mem hzf₀.isRudimentaryClosed.empty_mem haM
    have hpnM :=
      hzf₀.isRudimentaryClosed.pfa_pairN_mem hzf₀.isRudimentaryClosed.empty_mem hcaM hcbM
    have haD : a ∈ ZFSet.nameVal G₀ (pre 4).1 := by
      have h := (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ hcaM (pre 4).2).mpr
        ⟨u, huG, hf2⟩
      rw [ZFSet.nameVal_checkName hG₀.2.1] at h; exact h
    have hab : ZFSet.pair a b ∈ ZFSet.nameVal G₀ (pre 3).1 := by
      have h := (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ hpnM (pre 3).2).mpr
        ⟨u, huG, hf1⟩
      rw [ZFSet.pfaVal_pairName hG₀.2.1, ZFSet.nameVal_checkName hG₀.2.1,
        ZFSet.nameVal_checkName hG₀.2.1] at h
      exact h
    exact ⟨a, haD, hab⟩
  constructor
  · let v₁ : Fin 2 → M₀ := ![pre 5, pre 4]
    have hFor₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fInBase0 (fun i ↦ (v₁ i).1) default := by
      refine forces_of_dense hP₀ hP₀.1 fun q hq _ ↦ ?_
      obtain ⟨G₀, hqG, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hq
      have htrN := genericExtension_isTransitiveClass htr₀ (G := G₀)
      have hReal : fInBase0.Realize (M := M₀.genericExtension G₀)
          (fun i ↦ ⟨ZFSet.nameVal G₀ (v₁ i).1, ⟨(v₁ i).1, (v₁ i).2, rfl⟩⟩) :=
        (realize_fInBase htrN _ _ _ _).mpr (.inr <| by
          simpa [v₁, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] using (hExt G₀ hG₀).1)
      obtain ⟨r₀, hr₀G, hForR₀⟩ :=
        (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₁ fInBase0).mp hReal
      obtain ⟨r', hr'G, hr'q, hr'r₀⟩ := hG₀.2.2.2.1 q hqG r₀ hr₀G
      exact ⟨r', hG₀.1 r' hr'G, hr'q, hForR₀.mono hP₀ (hG₀.1 r' hr'G) hr'r₀⟩
    have hjv : (fun i : Fin 2 ↦ j (v₁ i).1) = ![ZFSet.checkName ∅ Q, Ddot] := by
      funext i; fin_cases i
      · exact hpre5
      · exact hpre4
    have hM' := (forces_formula_elem_iff hzf₀ hzf hj fInBase0
      (pre 0) (pre 1) ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩ v₁).mp hFor₀
    simpa only [hpre0, hpre1, hje, hjv] using hM'
  · let v₂ : Fin 3 → M₀ := ![pre 5, pre 3, pre 4]
    have hFor₀ :
        PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fIsDense0 (fun i ↦ (v₂ i).1) default := by
      refine forces_of_dense hP₀ hP₀.1 fun q hq _ ↦ ?_
      obtain ⟨G₀, hqG, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hq
      have htrN := genericExtension_isTransitiveClass htr₀ (G := G₀)
      have hReal : fIsDense0.Realize (M := M₀.genericExtension G₀)
          (fun i ↦ ⟨ZFSet.nameVal G₀ (v₂ i).1, ⟨(v₂ i).1, (v₂ i).2, rfl⟩⟩) :=
        (realize_fIsDense htrN _ _ _ _ _).mpr (by
          simpa [v₂, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] using (hExt G₀ hG₀).2)
      obtain ⟨r₀, hr₀G, hForR₀⟩ :=
        (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₂ fIsDense0).mp hReal
      obtain ⟨r', hr'G, hr'q, hr'r₀⟩ := hG₀.2.2.2.1 q hqG r₀ hr₀G
      exact ⟨r', hG₀.1 r' hr'G, hr'q, hForR₀.mono hP₀ (hG₀.1 r' hr'G) hr'r₀⟩
    have hjv : (fun i : Fin 3 ↦ j (v₂ i).1) = ![ZFSet.checkName ∅ Q, leDot, Ddot] := by
      funext i; fin_cases i
      · exact hpre5
      · exact hpre3
      · exact hpre4
    have hM' := (forces_formula_elem_iff hzf₀ hzf hj fIsDense0
      (pre 0) (pre 1) ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩ v₂).mp hFor₀
    simpa only [hpre0, hpre1, hje, hjv] using hM'

/-- For any dense `D ⊆ P_{α+1}` in `M`, `projDenseName F α D` is forced by `∅` to lie in
`properBase Q_α` and be a dense subset of `(Q_α, leDot_α)`. -/
theorem IsClassCSIter.projDenseName_forces_dense {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α D : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hQOrd : ∀ γ ∈ insert κSet κSet, (csStageQ F γ).IsOrdinal)
    (hα1 : insert α α ∈ insert κSet κSet) (hDM : D ∈ M)
    (hDense : IsModelDenseSubset (csPoset F (insert α α)) (csLe F (insert α α)) D) :
    PfaForces M (csPoset F α) (csLe F α) ∅ fInBase0
      ![ZFSet.checkName ∅ (csStageQ F α), projDenseName F α D] default ∧
    PfaForces M (csPoset F α) (csLe F α) ∅ fIsDense0
      ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α, projDenseName F α D] default := by
  let hzf := hM.isZFModel
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hα : α ∈ insert κSet κSet := hAord.isTransitive _ hα1 (ZFSet.mem_insert α α)
  obtain ⟨hPα, hQα⟩ := hPos α hα
  obtain ⟨hPM, hleM, hQM, hleDotM⟩ := hF.stage_mem hα
  refine hM.forces_dense_and_inBase_of_checkName_sub hPα hPM hleM hQM hleDotM
    (hF.projDenseName_mem hzf hFM hα hDM) (fun z hz ↦ ?_) (fun b hb r hr ↦ ?_)
  · obtain ⟨a, r, rfl, haQ, hrP, _⟩ := mem_projDenseName_iff.mp hz
    exact ⟨a, haQ, r, hrP, rfl⟩
  · let r' := iterSnoc r α (ZFSet.checkName ∅ b)
    have hcbS : ZFSet.checkName ∅ b ∈ ordNameSpace M (csPoset F α) (csStageQ F α) :=
      checkName_mem_ordNameSpace hzf hPα.1 (hQOrd α hα) hQM hb
    have hcbFor : ForcesMem (csPoset F α) (csLe F α) ∅ (ZFSet.checkName ∅ b)
        (ZFSet.checkName ∅ (csStageQ F α)) :=
      (forcesMem_checkName_iff hPα hPα.1).mpr hb
    have hr'P : r' ∈ csPoset F (insert α α) :=
      hF.iterSnoc_mem_csPoset hM hFM hκOrd hα1 hr hcbS hcbFor
    obtain ⟨d, hdD, hdr'⟩ := (isModelDenseSubset_iff.mp hDense).2 r' hr'P
    have hdP : d ∈ csPoset F (insert α α) := (isModelDenseSubset_iff.mp hDense).1 hdD
    have huP : ZFSet.zfRestrict d α ∈ csPoset F α :=
      hF.zfRestrict_mem_csPoset hzf hFM hκOrd hα hα1 hdP
    obtain ⟨_, hrpf, hrdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hr
    have hr'Res : ZFSet.zfRestrict r' α = r := by
      rw [zfRestrict_iterSnoc_eq (ZFSet.mem_irrefl α),
        zfRestrict_eq_self_of_zfDom_subset hrpf hrdom]
    have hur : ZFSet.pair (ZFSet.zfRestrict d α) r ∈ csLe F α := by
      rw [← hr'Res]
      exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hα hα1 hdr'
    obtain ⟨_, hdpf, _, _, hdcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα1).mp hdP
    obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hα1).mp hdr'
    obtain ⟨τ, hατ, hτb⟩ :=
      hord α (ZFSet.checkName ∅ b) (pair_mem_iterSnoc_iff.mpr (.inl ⟨rfl, rfl⟩))
    have hτQ := ForcesMem.mono hPα huP (hPα.2.2.2.2 _ huP) (hdcoord α τ hατ).2.2
    obtain ⟨u, huP', huLe, π', s', hπ's', hs'P, hus', hEq⟩ :=
      (forcesMem_iff.mp hτQ).2 _ huP (hPα.2.2.1 _ huP)
    obtain ⟨a, haQ, hpairEq⟩ := ZFSet.pfa_mem_check_iff.mp hπ's'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpairEq
    have huLeR : ZFSet.pair u r ∈ csLe F α := hPα.2.2.2.1 u huP' _ huP r hr huLe hur
    have hab : ForcesMem (csPoset F α) (csLe F α) u
        (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b)) (csStageLe F α) :=
      ForcesMem.congr_left hPα (forcesEq_pairName hPα hEq (forcesEq_refl hPα huP'))
        (ForcesMem.mono hPα huP' huLe hτb)
    have haMem : ZFSet.pair (ZFSet.checkName ∅ a) u ∈ projDenseName F α D := by
      refine mem_projDenseName_iff.mpr
        ⟨a, u, rfl, haQ, huP', d, hdD, huLe, fun τ' hατ' ↦ ?_⟩
      have hτ'Eq : τ' = τ := hdpf.2 α τ' τ hατ' hατ
      rw [hτ'Eq]
      have haQ' := (forcesMem_checkName_iff hPα huP').mpr haQ
      exact ForcesMem.congr_left hPα
        (forcesEq_pairName hPα (forcesEq_refl hPα huP') hEq.symm)
        (hQα.forcesMem_refl hPα haQ')
    exact ⟨u, huP', huLeR, a, haQ, hab,
      forcesMem_of_pair_mem hPα huP' huP' (hPα.2.2.1 u huP') haMem⟩

/-- Given `σ` forced by `∅` to be `(Xbase × {∅}, Q)`-generic, dense `Ddot ∈ Xbase`, and
`r₀ ∈ P` forcing `τ_r ∈ Q` and `τ_r ≤ σ`, extracts `u₁ ≤ r₀`, `τ ∈ Xbase`, and `c ∈ Q` with
`u₁` forcing `τ ∈ Q`, `τ ∈ Ddot`, `c ≤ τ_r`, and `c ≤ τ`. -/
theorem IsZFCModel.exists_gen_witness_below {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot Xbase Ddot σ r₀ τ_r : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M)
    (hXbM : Xbase ∈ M) (hDdotXb : Ddot ∈ Xbase) (hσM : σ ∈ M)
    (hr₀ : r₀ ∈ pSet) (hτrM : τ_r ∈ M)
    (hDdense : PfaForces M pSet leSet ∅ fIsDense0 ![ZFSet.checkName ∅ Q, leDot, Ddot] default)
    (hσGen : PfaForces M pSet leSet ∅ fIsGenCond0
      ![ZFSet.checkName ∅ Q, leDot, Xbase.prod {∅}, σ] default)
    (hτrQ : ForcesMem pSet leSet r₀ τ_r (ZFSet.checkName ∅ Q))
    (hτrLe : ForcesMem pSet leSet r₀ (ZFSet.pfaPairN ∅ τ_r σ) leDot) :
    ∃ u₁ ∈ pSet, ZFSet.pair u₁ r₀ ∈ leSet ∧ ∃ τ ∈ Xbase, ∃ c ∈ Q,
      ForcesMem pSet leSet u₁ τ (ZFSet.checkName ∅ Q) ∧
      ForcesMem pSet leSet u₁ τ Ddot ∧
      ForcesMem pSet leSet u₁ (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c) τ_r) leDot ∧
      ForcesMem pSet leSet u₁ (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c) τ) leDot := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hDdotM : Ddot ∈ M := htr.mem_of_mem hXbM hDdotXb
  have hr₀M : r₀ ∈ M := htr.mem_of_mem hpM hr₀
  have hXnameM : Xbase.prod {∅} ∈ M := hrud.prod_mem hXbM (hrud.singleton_mem hrud.empty_mem)
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hpnM : ZFSet.pfaPairN ∅ τ_r σ ∈ M := hrud.pfa_pairN_mem hrud.empty_mem hτrM hσM
  let tuple : Fin 13 → M :=
    ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩,
      ⟨Xbase, hXbM⟩, ⟨Xbase.prod {∅}, hXnameM⟩, ⟨Ddot, hDdotM⟩, ⟨σ, hσM⟩,
      ⟨r₀, hr₀M⟩, ⟨τ_r, hτrM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩,
      ⟨ZFSet.pfaPairN ∅ τ_r σ, hpnM⟩,
      ⟨({∅} : ZFSet.{u}), hrud.singleton_mem hrud.empty_mem⟩]
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let hrud₀ := hzf₀.isRudimentaryClosed
  let pre : Fin 13 → M₀ := fun idx ↦
    ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
  have hpre0 : j (pre 0).1 = pSet := (Classical.choose_spec (hcov 0)).2
  have hpre1 : j (pre 1).1 = leSet := (Classical.choose_spec (hcov 1)).2
  have hpre2 : j (pre 2).1 = Q := (Classical.choose_spec (hcov 2)).2
  have hpre3 : j (pre 3).1 = leDot := (Classical.choose_spec (hcov 3)).2
  have hpre4 : j (pre 4).1 = Xbase := (Classical.choose_spec (hcov 4)).2
  have hpre5 : j (pre 5).1 = Xbase.prod {∅} := (Classical.choose_spec (hcov 5)).2
  have hpre6 : j (pre 6).1 = Ddot := (Classical.choose_spec (hcov 6)).2
  have hpre7 : j (pre 7).1 = σ := (Classical.choose_spec (hcov 7)).2
  have hpre8 : j (pre 8).1 = r₀ := (Classical.choose_spec (hcov 8)).2
  have hpre9 : j (pre 9).1 = τ_r := (Classical.choose_spec (hcov 9)).2
  have hpre10 : j (pre 10).1 = ZFSet.checkName ∅ Q := (Classical.choose_spec (hcov 10)).2
  have hpre11 : j (pre 11).1 = ZFSet.pfaPairN ∅ τ_r σ := (Classical.choose_spec (hcov 11)).2
  have hpre12 : j (pre 12).1 = ({∅} : ZFSet.{u}) := (Classical.choose_spec (hcov 12)).2
  have hje : j ∅ = ∅ := isElementaryEmbedding_empty htr₀ htr hj hrud₀.empty_mem
  have hP₀ : ZFSet.IsZFForcingPoset (pre 0).1 (pre 1).1 ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨∅, hrud₀.empty_mem⟩]).mpr (by simpa [hpre0, hpre1, hje] using hP)
  have hr₀' : (pre 8).1 ∈ (pre 0).1 :=
    ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 8, pre 0]).mpr
      (by simpa [hpre8, hpre0] using hr₀)
  have hDdotXb₀ : (pre 6).1 ∈ (pre 4).1 :=
    ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 6, pre 4]).mpr
      (by simpa [hpre6, hpre4] using hDdotXb)
  have hsing₀ : (pre 12).1 = ({∅} : ZFSet.{u}) := by
    have h := (uDef_isUpair.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨∅, hrud₀.empty_mem⟩, ⟨∅, hrud₀.empty_mem⟩, pre 12]).mpr
      (by simp [hje, hpre12])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [h]; ext z; simp
  have hXn₀ : (pre 5).1 = (pre 4).1.prod {∅} := by
    rw [← hsing₀]
    exact (uDef_isProd.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 4, pre 12, pre 5]).mpr
      (by simp [hpre4, hpre12, hpre5])
  have hcQ₀ : (pre 10).1 = ZFSet.checkName ∅ (pre 2).1 :=
    (hasCheckName_iff_eq hzf₀ (pre 2).2).mp <|
      (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 10]).mpr
        (by simpa [hpre2, hpre10] using (hasCheckName_iff_eq hzf hQM).mpr rfl)
  have hpn₀ : (pre 11).1 = ZFSet.pfaPairN ∅ (pre 9).1 (pre 7).1 :=
    (uDef_isPairName.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨∅, hrud₀.empty_mem⟩, pre 9, pre 7, pre 11]).mpr
      (by simp [hje, hpre9, hpre7, hpre11])
  have hDdense₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fIsDense0
      (fun i : Fin 3 ↦ ((![pre 10, pre 3, pre 6] : Fin 3 → M₀) i).1) default :=
    (forces_formula_elem_iff hzf₀ hzf hj fIsDense0
      (pre 0) (pre 1) ⟨∅, hrud₀.empty_mem⟩ ![pre 10, pre 3, pre 6]).mpr (by
        have hjv : (fun i : Fin 3 ↦ j ((![pre 10, pre 3, pre 6] : Fin 3 → M₀) i).1) =
            ![ZFSet.checkName ∅ Q, leDot, Ddot] := by
          funext i; fin_cases i
          · exact hpre10
          · exact hpre3
          · exact hpre6
        simpa only [hpre0, hpre1, hje, hjv] using hDdense)
  have hσGen₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fIsGenCond0
      (fun i : Fin 4 ↦ ((![pre 10, pre 3, pre 5, pre 7] : Fin 4 → M₀) i).1) default :=
    (forces_formula_elem_iff hzf₀ hzf hj fIsGenCond0
      (pre 0) (pre 1) ⟨∅, hrud₀.empty_mem⟩ ![pre 10, pre 3, pre 5, pre 7]).mpr (by
        have hjv : (fun i : Fin 4 ↦ j ((![pre 10, pre 3, pre 5, pre 7] : Fin 4 → M₀) i).1) =
            ![ZFSet.checkName ∅ Q, leDot, Xbase.prod {∅}, σ] := by
          funext i; fin_cases i
          · exact hpre10
          · exact hpre3
          · exact hpre5
          · exact hpre7
        simpa only [hpre0, hpre1, hje, hjv] using hσGen)
  have hτrQ₀ : ForcesMem (pre 0).1 (pre 1).1 (pre 8).1 (pre 9).1 (pre 10).1 :=
    (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (pre 9).2 (pre 10).2).mp <|
      (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, pre 8, pre 9, pre 10]).mpr
        (by simpa [hpre0, hpre1, hpre8, hpre9, hpre10] using
          (hasForcesMem_iff_forcesMem hzf hpM hleM hτrM hcQM).mpr hτrQ)
  have hτrLe₀ : ForcesMem (pre 0).1 (pre 1).1 (pre 8).1 (pre 11).1 (pre 3).1 :=
    (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (pre 11).2 (pre 3).2).mp <|
      (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, pre 8, pre 11, pre 3]).mpr
        (by simpa [hpre0, hpre1, hpre8, hpre11, hpre3] using
          (hasForcesMem_iff_forcesMem hzf hpM hleM hpnM hleDotM).mpr hτrLe)
  obtain ⟨G₀, hr₀G, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hr₀'
  have htrN := genericExtension_isTransitiveClass htr₀ (G := G₀)
  have hDenseN : IsModelDenseSubset (pre 2).1 (ZFSet.nameVal G₀ (pre 3).1)
      (ZFSet.nameVal G₀ (pre 6).1) := by
    have h := (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀
      ![pre 10, pre 3, pre 6] fIsDense0).mpr ⟨∅, hG₀.2.1, hDdense₀⟩
    simpa [hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] using (realize_fIsDense htrN _ _ _ _ _).mp h
  have hGenN : IsModelGenericCond (pre 2).1 (ZFSet.nameVal G₀ (pre 3).1)
      (ZFSet.nameVal G₀ (pre 5).1) (ZFSet.nameVal G₀ (pre 7).1) := by
    have h := (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀
      ![pre 10, pre 3, pre 5, pre 7] fIsGenCond0).mpr ⟨∅, hG₀.2.1, hσGen₀⟩
    simpa [hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] using
      (realize_fIsGenCond htrN _ _ _ _ _ _).mp h
  have hDdotXn : ZFSet.nameVal G₀ (pre 6).1 ∈ ZFSet.nameVal G₀ (pre 5).1 := by
    rw [hXn₀]
    exact ZFSet.mem_nameVal_iff.mpr ⟨(pre 6).1, ∅, hG₀.2.1,
      ZFSet.pair_mem_prod.mpr ⟨hDdotXb₀, ZFSet.mem_singleton.mpr rfl⟩, rfl⟩
  have hτrQ_N : ZFSet.nameVal G₀ (pre 9).1 ∈ (pre 2).1 := by
    have h := (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ (pre 9).2 (pre 10).2).mpr
      ⟨(pre 8).1, hr₀G, hτrQ₀⟩
    rw [hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] at h; exact h
  have hτrLe_N : ZFSet.pair (ZFSet.nameVal G₀ (pre 9).1) (ZFSet.nameVal G₀ (pre 7).1) ∈
      ZFSet.nameVal G₀ (pre 3).1 := by
    have h := (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ (pre 11).2 (pre 3).2).mpr
      ⟨(pre 8).1, hr₀G, hτrLe₀⟩
    rw [hpn₀, ZFSet.pfaVal_pairName hG₀.2.1] at h; exact h
  obtain ⟨y, hyD, hyX, c₀, hc₀Q, hc₀τr, hc₀y⟩ :=
    (isModelGenericCond_iff.mp hGenN) _ hDdotXn hDenseN _ hτrQ_N hτrLe_N
  rw [hXn₀] at hyX
  obtain ⟨τ₀, _, _, hτ₀pair, hyEq⟩ := ZFSet.mem_nameVal_iff.mp hyX
  have hτ₀Xb : τ₀ ∈ (pre 4).1 := (ZFSet.pair_mem_prod.mp hτ₀pair).1
  have hτ₀M : τ₀ ∈ M₀ := htr₀.mem_of_mem (pre 4).2 hτ₀Xb
  have hc₀M : c₀ ∈ M₀ := htr₀.mem_of_mem (pre 2).2 hc₀Q
  have hcc₀M : ZFSet.checkName ∅ c₀ ∈ M₀ := hzf₀.pfa_check_mem hrud₀.empty_mem hc₀M
  have hpn1M : ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c₀) (pre 9).1 ∈ M₀ :=
    hrud₀.pfa_pairN_mem hrud₀.empty_mem hcc₀M (pre 9).2
  have hpn2M : ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c₀) τ₀ ∈ M₀ :=
    hrud₀.pfa_pairN_mem hrud₀.empty_mem hcc₀M hτ₀M
  obtain ⟨p₁, hp₁G, hf₁⟩ :=
    (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ hτ₀M (pre 10).2).mp (by
      rw [hcQ₀, ZFSet.nameVal_checkName hG₀.2.1, hyEq]
      exact (isModelDenseSubset_iff.mp hDenseN).1 hyD)
  obtain ⟨p₂, hp₂G, hf₂⟩ :=
    (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ hτ₀M (pre 6).2).mp
      (hyEq.symm ▸ hyD)
  obtain ⟨p₃, hp₃G, hf₃⟩ :=
    (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ hpn1M (pre 3).2).mp (by
      rw [ZFSet.pfaVal_pairName hG₀.2.1, ZFSet.nameVal_checkName hG₀.2.1]; exact hc₀τr)
  obtain ⟨p₄, hp₄G, hf₄⟩ :=
    (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ hpn2M (pre 3).2).mp (by
      rw [ZFSet.pfaVal_pairName hG₀.2.1, ZFSet.nameVal_checkName hG₀.2.1, hyEq]
      exact hc₀y)
  obtain ⟨q₁, hq₁G, hq₁r₀, hq₁p₁⟩ := hG₀.2.2.2.1 (pre 8).1 hr₀G p₁ hp₁G
  obtain ⟨q₂, hq₂G, hq₂q₁, hq₂p₂⟩ := hG₀.2.2.2.1 q₁ hq₁G p₂ hp₂G
  obtain ⟨q₃, hq₃G, hq₃q₂, hq₃p₃⟩ := hG₀.2.2.2.1 q₂ hq₂G p₃ hp₃G
  obtain ⟨u₀, hu₀G, hu₀q₃, hu₀p₄⟩ := hG₀.2.2.2.1 q₃ hq₃G p₄ hp₄G
  have hu₀P : u₀ ∈ (pre 0).1 := hG₀.1 u₀ hu₀G
  have hu₀M : u₀ ∈ M₀ := htr₀.mem_of_mem (pre 0).2 hu₀P
  have hq₁P := hG₀.1 q₁ hq₁G
  have hq₂P := hG₀.1 q₂ hq₂G
  have hq₃P := hG₀.1 q₃ hq₃G
  have hu₀q₂ : ZFSet.pair u₀ q₂ ∈ (pre 1).1 :=
    hP₀.2.2.2.1 u₀ hu₀P q₃ hq₃P q₂ hq₂P hu₀q₃ hq₃q₂
  have hu₀q₁ : ZFSet.pair u₀ q₁ ∈ (pre 1).1 :=
    hP₀.2.2.2.1 u₀ hu₀P q₂ hq₂P q₁ hq₁P hu₀q₂ hq₂q₁
  have hu₀r₀ : ZFSet.pair u₀ (pre 8).1 ∈ (pre 1).1 :=
    hP₀.2.2.2.1 u₀ hu₀P q₁ hq₁P (pre 8).1 hr₀' hu₀q₁ hq₁r₀
  have hu₀p₁ : ZFSet.pair u₀ p₁ ∈ (pre 1).1 :=
    hP₀.2.2.2.1 u₀ hu₀P q₁ hq₁P p₁ (hG₀.1 p₁ hp₁G) hu₀q₁ hq₁p₁
  have hu₀p₂ : ZFSet.pair u₀ p₂ ∈ (pre 1).1 :=
    hP₀.2.2.2.1 u₀ hu₀P q₂ hq₂P p₂ (hG₀.1 p₂ hp₂G) hu₀q₂ hq₂p₂
  have hu₀p₃ : ZFSet.pair u₀ p₃ ∈ (pre 1).1 :=
    hP₀.2.2.2.1 u₀ hu₀P q₃ hq₃P p₃ (hG₀.1 p₃ hp₃G) hu₀q₃ hq₃p₃
  have hjuP : j u₀ ∈ pSet := by
    have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨u₀, hu₀M⟩, pre 0]).mp hu₀P
    simpa [hpre0] using h
  have hjur₀ : ZFSet.pair (j u₀) r₀ ∈ leSet := by
    have h := (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨u₀, hu₀M⟩, pre 8, pre 1]).mp hu₀r₀
    simpa [hpre8, hpre1] using h
  have hjτXb : j τ₀ ∈ Xbase := by
    have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨τ₀, hτ₀M⟩, pre 4]).mp hτ₀Xb
    simpa [hpre4] using h
  have hjcQ : j c₀ ∈ Q := by
    have h := ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨c₀, hc₀M⟩, pre 2]).mp hc₀Q
    simpa [hpre2] using h
  have hjcc₀ : j (ZFSet.checkName ∅ c₀) = ZFSet.checkName ∅ (j c₀) :=
    (hasCheckName_iff_eq hzf (hj.1 c₀ hc₀M)).mp <|
      (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨c₀, hc₀M⟩, ⟨ZFSet.checkName ∅ c₀, hcc₀M⟩]).mp
          ((hasCheckName_iff_eq hzf₀ hc₀M).mpr rfl)
  have hjpn1 : j (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c₀) (pre 9).1) =
      ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (j c₀)) τ_r := by
    have h := (uDef_isPairName.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨∅, hrud₀.empty_mem⟩, ⟨ZFSet.checkName ∅ c₀, hcc₀M⟩, pre 9,
        ⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c₀) (pre 9).1, hpn1M⟩]).mp rfl
    simpa [hje, hjcc₀, hpre9] using h
  have hjpn2 : j (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c₀) τ₀) =
      ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (j c₀)) (j τ₀) := by
    have h := (uDef_isPairName.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨∅, hrud₀.empty_mem⟩, ⟨ZFSet.checkName ∅ c₀, hcc₀M⟩, ⟨τ₀, hτ₀M⟩,
        ⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ c₀) τ₀, hpn2M⟩]).mp rfl
    simpa [hje, hjcc₀] using h
  refine ⟨j u₀, hjuP, hjur₀, j τ₀, hjτXb, j c₀, hjcQ, ?_, ?_, ?_, ?_⟩
  · have h := (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨u₀, hu₀M⟩, ⟨τ₀, hτ₀M⟩, pre 10]).mp
      ((hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 hτ₀M (pre 10).2).mpr
        (ForcesMem.mono hP₀ hu₀P hu₀p₁ hf₁))
    exact (hasForcesMem_iff_forcesMem hzf hpM hleM (hj.1 τ₀ hτ₀M) hcQM).mp
      (by simpa [hpre0, hpre1, hpre10] using h)
  · have h := (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨u₀, hu₀M⟩, ⟨τ₀, hτ₀M⟩, pre 6]).mp
      ((hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 hτ₀M (pre 6).2).mpr
        (ForcesMem.mono hP₀ hu₀P hu₀p₂ hf₂))
    exact (hasForcesMem_iff_forcesMem hzf hpM hleM (hj.1 τ₀ hτ₀M) hDdotM).mp
      (by simpa [hpre0, hpre1, hpre6] using h)
  · have h := (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨u₀, hu₀M⟩, ⟨_, hpn1M⟩, pre 3]).mp
      ((hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 hpn1M (pre 3).2).mpr
        (ForcesMem.mono hP₀ hu₀P hu₀p₃ hf₃))
    exact (hasForcesMem_iff_forcesMem hzf hpM hleM (hjpn1 ▸ hj.1 _ hpn1M) hleDotM).mp
      (by simpa [hpre0, hpre1, hjpn1, hpre3] using h)
  · have h := (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre 0, pre 1, ⟨u₀, hu₀M⟩, ⟨_, hpn2M⟩, pre 3]).mp
      ((hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 hpn2M (pre 3).2).mpr
        (ForcesMem.mono hP₀ hu₀P hu₀p₄ hf₄))
    exact (hasForcesMem_iff_forcesMem hzf hpM hleM (hjpn2 ▸ hj.1 _ hpn2M) hleDotM).mp
      (by simpa [hpre0, hpre1, hjpn2, hpre3] using h)

end ProjDense

/-! ### 2. Base Names and Master Ordinal Names -/

section MasterOrdName

/-- Ground-model set of `P`-names in `nameSlice M pSet (Q.rank + 1)` forced by `∅` to lie in
`properBase Q`. -/
noncomputable def inBaseNames (M : ZFClass.{u}) (pSet leSet Q : ZFSet.{u}) : ZFSet.{u} :=
  (nameSlice M pSet (Q.rank + 1)).sep fun τ ↦
    PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, τ] default

@[simp]
theorem mem_inBaseNames_iff {M : ZFClass.{u}} {pSet leSet Q τ : ZFSet.{u}} :
    τ ∈ inBaseNames M pSet leSet Q ↔
      τ ∈ nameSlice M pSet (Q.rank + 1) ∧
      PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, τ] default :=
  ZFSet.mem_sep

theorem IsZFModel.inBaseNames_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet Q : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hQM : Q ∈ M) (hQ : Q.IsOrdinal) :
    inBaseNames M pSet leSet Q ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hQ1Eq : (Q.rank + 1).toZFSet = insert Q Q := by
    rw [Ordinal.toZFSet_add_one, hQ.toZFSet_rank_eq]
  have hQ1M : (Q.rank + 1).toZFSet ∈ M := hQ1Eq.symm ▸ hrud.insert_mem hQM hQM
  have hKM : nameSlice M pSet (Q.rank + 1) ∈ M := hM.nameSlice_mem hpM hQ1M
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hM.pfa_check_mem hrud.empty_mem hQM
  have hFor : ModelDef M 1 fun xs ↦
      PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, (xs 0).1] default :=
    ModelDef.congr (fun xs ↦ by
      have hv : (fun i : Fin 2 ↦
          ((Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩
            (Matrix.vecCons ⟨∅, hrud.empty_mem⟩
              (Matrix.vecCons ⟨ZFSet.checkName ∅ Q, hcQM⟩ xs)))) ⟨3 + i.1, by omega⟩).1) =
          ![ZFSet.checkName ∅ Q, (xs 0).1] := by
        funext i; fin_cases i <;> rfl
      exact iff_of_eq (congrArg (fun f ↦ PfaForces M pSet leSet ∅ fInBase0 f default) hv.symm)) <|
      (((((uDef_forces_formula fInBase0).toModelDef hM).fix ⟨pSet, hpM⟩).fix
        ⟨leSet, hleM⟩).fix ⟨∅, hrud.empty_mem⟩).fix ⟨ZFSet.checkName ∅ Q, hcQM⟩
  exact hFor.sep_mem htr hM.satisfiesComprehension hKM

private lemma mem_nameVal_prod_singleton {G : Set ZFSet.{u}} {A w : ZFSet.{u}}
    (heG : (∅ : ZFSet.{u}) ∈ G) :
    w ∈ ZFSet.nameVal G (A.prod {∅}) ↔ ∃ τ ∈ A, ZFSet.nameVal G τ = w := by
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨τ, _, _, hpair, rfl⟩
    exact ⟨τ, (ZFSet.pair_mem_prod.mp hpair).1, rfl⟩
  · rintro ⟨τ, hτA, rfl⟩
    exact ⟨τ, ∅, heG, ZFSet.pair_mem_prod.mpr ⟨hτA, ZFSet.mem_singleton.mpr rfl⟩, rfl⟩

private lemma elem_mem_mp {M₀ M : ZFClass.{u}} (htr₀ : M₀.IsTransitiveClass)
    (htr : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}} (hj : IsElementaryEmbedding M₀ M j)
    (a b : M₀) (h : a.1 ∈ b.1) : j a.1 ∈ j b.1 :=
  ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
    |>.iff_of_isElementaryEmbedding htr₀ htr hj ![a, b]).mp h

private lemma elem_pairMem_mp {M₀ M : ZFClass.{u}} (htr₀ : M₀.IsTransitiveClass)
    (htr : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}} (hj : IsElementaryEmbedding M₀ M j)
    (a b c : M₀) (h : ZFSet.pair a.1 b.1 ∈ c.1) : ZFSet.pair (j a.1) (j b.1) ∈ j c.1 :=
  (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj ![a, b, c]).mp h

private lemma exists_collapse_poset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {n : ℕ} (tuple : Fin n → M) (iP iLe iU : Fin n)
    (hP : ZFSet.IsZFForcingPoset (tuple iP).1 (tuple iLe).1 ∅)
    (hu : (tuple iU).1 ∈ (tuple iP).1) :
    ∃ (M₀ : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}) (pre : Fin n → M₀),
      Set.Countable M₀ ∧ M₀.IsZFCModel ∧ IsElementaryEmbedding M₀ M j ∧
      (∀ idx, j (pre idx).1 = (tuple idx).1) ∧ j ∅ = ∅ ∧
      ZFSet.IsZFForcingPoset (pre iP).1 (pre iLe).1 ∅ ∧
      (pre iU).1 ∈ (pre iP).1 := by
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let htr := hM.isZFModel.isTransitiveClass
  let pre : Fin n → M₀ := fun idx ↦
    ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
  have hpre : ∀ idx, j (pre idx).1 = (tuple idx).1 := fun idx ↦
    (Classical.choose_spec (hcov idx)).2
  have hje : j ∅ = ∅ :=
    isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
  have hP₀ : ZFSet.IsZFForcingPoset (pre iP).1 (pre iLe).1 ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pre iP, pre iLe, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
      (by simpa [hpre iP, hpre iLe, hje] using hP)
  have hu₀ : (pre iU).1 ∈ (pre iP).1 :=
    ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre iU, pre iP]).mpr
      (by simpa [hpre iU, hpre iP] using hu)
  exact ⟨M₀, j, pre, hM₀cnt, hM₀, hj, hpre, hje, hP₀, hu₀⟩

private lemma isElementaryEmbedding_natCast {M₀ M : ZFClass.{u}} (htr₀ : M₀.IsTransitiveClass)
    (htr : M.IsTransitiveClass) (hrud₀ : M₀.IsRudimentaryClosed)
    {j : ZFSet.{u} → ZFSet.{u}} (hj : IsElementaryEmbedding M₀ M j) (n : ℕ) :
    j (n : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet := by
  have hje : j ∅ = ∅ := isElementaryEmbedding_empty htr₀ htr hj hrud₀.empty_mem
  have h := (uDef_succIter n |>.iff_of_isElementaryEmbedding htr₀ htr hj
    ![⟨∅, hrud₀.empty_mem⟩,
      ⟨(n : Ordinal.{u}).toZFSet, hrud₀.natCast_toZFSet_mem n⟩]).mp
    (natCast_toZFSet_eq_succIter n)
  simpa [hje, ← natCast_toZFSet_eq_succIter n] using h

private lemma isElementaryEmbedding_checkName {M₀ M : ZFClass.{u}} (hM₀ : M₀.IsZFModel)
    (hM : M.IsZFModel) {j : ZFSet.{u} → ZFSet.{u}} (hj : IsElementaryEmbedding M₀ M j)
    {x : ZFSet.{u}} (hx : x ∈ M₀) :
    j (ZFSet.checkName ∅ x) = ZFSet.checkName ∅ (j x) :=
  (hasCheckName_iff_eq hM (hj.1 x hx)).mp <|
    (uDef_hasCheckName.iff_of_isElementaryEmbedding hM₀.isTransitiveClass hM.isTransitiveClass hj
      ![⟨x, hx⟩,
        ⟨ZFSet.checkName ∅ x, hM₀.pfa_check_mem hM₀.isRudimentaryClosed.empty_mem hx⟩]).mp
      ((hasCheckName_iff_eq hM₀ hx).mpr rfl)

theorem IsZFModel.insert_mem_finSubsetsM {M : ZFClass.{u}} (hM : M.IsZFModel)
    {H s x : ZFSet.{u}} (hs : s ∈ finSubsetsM M H) (hxH : x ∈ H) (hxM : x ∈ M) :
    insert x s ∈ finSubsetsM M H := by
  by_cases hxs : x ∈ s
  · have hEq : insert x s = s := by
      ext w; simp only [ZFSet.mem_insert_iff]; exact ⟨fun h ↦ h.elim (· ▸ hxs) id, .inr⟩
    rw [hEq]; exact hs
  · let hrud := hM.isRudimentaryClosed
    obtain ⟨hsM, hsH, n, f, hfM, hfInj⟩ := mem_finSubsetsM_iff.mp hs
    let nSet := (n : Ordinal.{u}).toZFSet
    let g := insert (ZFSet.pair x nSet) f
    have hgM : g ∈ M := hrud.insert_mem (hrud.pair_mem hxM (hrud.natCast_toZFSet_mem n)) hfM
    have hsub : insert x s ⊆ H := fun w hw ↦
      (ZFSet.mem_insert_iff.mp hw).elim (· ▸ hxH) (fun h ↦ hsH h)
    refine mem_finSubsetsM_iff.mpr
      ⟨hrud.insert_mem hxM hsM, hsub, n + 1, g, hgM, ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      rcases ZFSet.mem_insert_iff.mp hw with rfl | hwf
      · exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), mem_natCast_succ_toZFSet_iff.mpr (.inr rfl)⟩
      · obtain ⟨a, has, b, hbn, rfl⟩ := ZFSet.mem_prod.mp (hfInj.1.1 hwf)
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_insert_iff.mpr (.inr has), mem_natCast_succ_toZFSet_iff.mpr (.inl hbn)⟩
    · intro a ha
      rcases ZFSet.mem_insert_iff.mp ha with rfl | has
      · refine ⟨nSet, ZFSet.mem_insert_iff.mpr (.inl rfl), fun b hb ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hb with hEq | hbf
        · exact (ZFSet.pair_injective hEq).2
        · exact (hxs (ZFSet.pair_mem_prod.mp (hfInj.1.1 hbf)).1).elim
      · obtain ⟨b, hab, huniq⟩ := hfInj.1.2 a has
        refine ⟨b, ZFSet.mem_insert_iff.mpr (.inr hab), fun b' hb' ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hb' with hEq | hbf
        · exact (hxs ((ZFSet.pair_injective hEq).1 ▸ has)).elim
        · exact huniq b' hbf
    · intro a₁ _ a₂ _ b h1 h2
      rcases ZFSet.mem_insert_iff.mp h1 with h1Eq | h1f <;>
        rcases ZFSet.mem_insert_iff.mp h2 with h2Eq | h2f
      · exact (ZFSet.pair_injective h1Eq).1.trans (ZFSet.pair_injective h2Eq).1.symm
      · have hb : b = nSet := (ZFSet.pair_injective h1Eq).2
        have hbn : b ∈ nSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 h2f)).2
        exact (ZFSet.mem_irrefl nSet (hb ▸ hbn)).elim
      · have hb : b = nSet := (ZFSet.pair_injective h2Eq).2
        have hbn : b ∈ nSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 h1f)).2
        exact (ZFSet.mem_irrefl nSet (hb ▸ hbn)).elim
      · exact hfInj.2 a₁ (ZFSet.pair_mem_prod.mp (hfInj.1.1 h1f)).1
          a₂ (ZFSet.pair_mem_prod.mp (hfInj.1.1 h2f)).1 b h1f h2f

private lemma exists_fin_name_lift {M₀ : ZFClass.{u}} (hM₀ : M₀.IsZFModel)
    {G₀ : Set ZFSet.{u}} (heG : (∅ : ZFSet.{u}) ∈ G₀)
    (hNG : (M₀.genericExtension G₀).IsZFModel)
    {Xbase₀ : ZFSet.{u}} (hXbM : Xbase₀ ∈ M₀) :
    ∀ n : ℕ, ∀ s ∈ M₀.genericExtension G₀,
      s ⊆ ZFSet.nameVal G₀ (Xbase₀.prod {∅}) →
      (∃ f ∈ M₀.genericExtension G₀, ZFSet.IsZFInjection s (n : Ordinal.{u}).toZFSet f) →
      ∃ t ∈ finSubsetsM M₀ Xbase₀, ZFSet.nameVal G₀ (t.prod {∅}) = s := by
  let htr₀ := hM₀.isTransitiveClass; let hrud₀ := hM₀.isRudimentaryClosed
  have hempty : (∅ : ZFSet.{u}) ∈ finSubsetsM M₀ Xbase₀ :=
    mem_finSubsetsM_iff.mpr ⟨hrud₀.empty_mem, fun _ h ↦ (ZFSet.notMem_empty _ h).elim,
      0, ∅, hrud₀.empty_mem,
      ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
  have hvalEmpty : ZFSet.nameVal G₀ ((∅ : ZFSet.{u}).prod {∅}) = ∅ := by
    ext w; rw [mem_nameVal_prod_singleton heG]
    exact ⟨fun ⟨_, h, _⟩ ↦ (ZFSet.notMem_empty _ h).elim,
      fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
  intro n
  induction n with
  | zero =>
    intro s _ _ ⟨f, _, hfInj⟩
    have hsEq : s = ∅ := by
      ext x
      refine ⟨fun hx ↦ ?_, fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
      obtain ⟨y, hy, _⟩ := hfInj.1.2 x hx
      have hy0 : y ∈ (0 : Ordinal.{u}).toZFSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hy)).2
      rw [Ordinal.toZFSet_zero] at hy0
      exact (ZFSet.notMem_empty _ hy0).elim
    exact ⟨∅, hempty, hvalEmpty.trans hsEq.symm⟩
  | succ n ih =>
    intro s hsN hsSub ⟨f, hfN, hfInj⟩
    by_cases hsEmpty : s = ∅
    · exact ⟨∅, hempty, hvalEmpty.trans hsEmpty.symm⟩
    · obtain ⟨x, hxs⟩ : ∃ x, x ∈ s := by
        by_contra h
        exact hsEmpty (by
          ext z
          exact ⟨fun hz ↦ (h ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty _ hz).elim⟩)
      obtain ⟨g, hgN, hgInj⟩ := hNG.isZFInjection_sdiff_singleton hsN hxs hfN hfInj
      have hxN : x ∈ M₀.genericExtension G₀ := hNG.isTransitiveClass.mem_of_mem hsN hxs
      have hsxN : s \ {x} ∈ M₀.genericExtension G₀ :=
        hNG.isRudimentaryClosed.sdiff_mem hsN (hNG.isRudimentaryClosed.singleton_mem hxN)
      obtain ⟨t, htFin, htVal⟩ :=
        ih (s \ {x}) hsxN (fun _ hw ↦ hsSub (ZFSet.mem_sdiff.mp hw).1) ⟨g, hgN, hgInj⟩
      obtain ⟨τ, hτXb, hτVal⟩ := (mem_nameVal_prod_singleton heG).mp (hsSub hxs)
      refine ⟨insert τ t,
        hM₀.insert_mem_finSubsetsM htFin hτXb (htr₀.mem_of_mem hXbM hτXb), ?_⟩
      ext w
      rw [mem_nameVal_prod_singleton heG]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        rcases ZFSet.mem_insert_iff.mp hσ with rfl | hσt
        · exact hτVal ▸ hxs
        · have hw : ZFSet.nameVal G₀ σ ∈ ZFSet.nameVal G₀ (t.prod {∅}) :=
            (mem_nameVal_prod_singleton heG).mpr ⟨σ, hσt, rfl⟩
          rw [htVal] at hw
          exact (ZFSet.mem_sdiff.mp hw).1
      · intro hws
        by_cases hwx : w = x
        · exact ⟨τ, ZFSet.mem_insert_iff.mpr (.inl rfl), hτVal.trans hwx.symm⟩
        · have hwsx : w ∈ s \ {x} :=
            ZFSet.mem_sdiff.mpr ⟨hws, fun h ↦ hwx (ZFSet.mem_singleton.mp h)⟩
          rw [← htVal, mem_nameVal_prod_singleton heG] at hwsx
          obtain ⟨σ, hσt, hσVal⟩ := hwsx
          exact ⟨σ, ZFSet.mem_insert_iff.mpr (.inr hσt), hσVal⟩

/-- Unpacks `∅ ⊩ fMasterWit (check Q) leDot Xname aDot σ` into its three forcing
consequences. -/
theorem IsZFCModel.forces_fMasterWit_elim {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot Xname aDot σ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hleDotM : leDot ∈ M)
    (hXnM : Xname ∈ M) (haM : aDot ∈ M) (hσM : σ ∈ M)
    (hfor : PfaForces M pSet leSet ∅ fMasterWit
      ![ZFSet.checkName ∅ Q, leDot, Xname, aDot, σ] default) :
    ForcesMem pSet leSet ∅ σ (ZFSet.checkName ∅ Q) ∧
    ForcesMem pSet leSet ∅ (ZFSet.pfaPairN ∅ σ aDot) leDot ∧
    PfaForces M pSet leSet ∅ fIsGenCond0 ![ZFSet.checkName ∅ Q, leDot, Xname, σ] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hpnM : ZFSet.pfaPairN ∅ σ aDot ∈ M := hrud.pfa_pairN_mem hrud.empty_mem hσM haM
  have hstep : ∀ u ∈ pSet, ∃ r ∈ pSet, ZFSet.pair r u ∈ leSet ∧
      ForcesMem pSet leSet r σ (ZFSet.checkName ∅ Q) ∧
      ForcesMem pSet leSet r (ZFSet.pfaPairN ∅ σ aDot) leDot ∧
      PfaForces M pSet leSet r fIsGenCond0 ![ZFSet.checkName ∅ Q, leDot, Xname, σ] default := by
    intro u hu
    let tuple : Fin 9 → M :=
      ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨leDot, hleDotM⟩,
        ⟨Xname, hXnM⟩, ⟨aDot, haM⟩, ⟨σ, hσM⟩, ⟨ZFSet.pfaPairN ∅ σ aDot, hpnM⟩,
        ⟨u, htr.mem_of_mem hpM hu⟩]
    obtain ⟨M₀, j, pre, hM₀cnt, hM₀, hj, hpre, hje, hP₀, hu₀⟩ :=
      exists_collapse_poset hM tuple 0 1 8 hP hu
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    let hrud₀ := hzf₀.isRudimentaryClosed
    have hpn₀ : (pre 7).1 = ZFSet.pfaPairN ∅ (pre 6).1 (pre 5).1 :=
      (uDef_isPairName.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨∅, hrud₀.empty_mem⟩, pre 6, pre 5, pre 7]).mpr
        (by simp [tuple, hje, hpre 6, hpre 5, hpre 7])
    let v₀ : Fin 5 → M₀ := ![pre 2, pre 3, pre 4, pre 5, pre 6]
    have hfor₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fMasterWit (fun i ↦ (v₀ i).1) default :=
      (forces_formula_elem_iff hzf₀ hzf hj fMasterWit (pre 0) (pre 1)
        ⟨∅, hrud₀.empty_mem⟩ v₀).mpr (by
          have hv : (fun i : Fin 5 ↦ j (v₀ i).1) =
              ![ZFSet.checkName ∅ Q, leDot, Xname, aDot, σ] := by
            funext i; fin_cases i <;> simp [v₀, tuple, hpre]
          simpa [tuple, hpre 0, hpre 1, hje, hv] using hfor)
    obtain ⟨G₀, hu₀G, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hu₀
    have htrN := (genericExtension_isZFCModel hM₀ hP₀ (pre 0).2 (pre 1).2 hG₀).isZFModel
      |>.isTransitiveClass
    have hReal :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₀ fMasterWit).mpr
        ⟨∅, hG₀.2.1, hfor₀⟩
    obtain ⟨h1, h2, h3⟩ := (realize_fMasterWit htrN _).mp hReal
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    obtain ⟨p₁, hp₁G, hf₁⟩ :=
      (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ (pre 6).2 (pre 2).2).mp h1
    obtain ⟨p₂, hp₂G, hf₂⟩ :=
      (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ (pre 7).2 (pre 3).2).mp (by
        rw [hpn₀, ZFSet.pfaVal_pairName hG₀.2.1]; exact h2)
    let w₀ : Fin 4 → M₀ := ![pre 2, pre 3, pre 4, pre 6]
    have h3Real : fIsGenCond0.Realize (M := M₀.genericExtension G₀)
        (fun i ↦ ⟨ZFSet.nameVal G₀ (w₀ i).1, ⟨(w₀ i).1, (w₀ i).2, rfl⟩⟩) := by
      rw [Formula.Realize, fIsGenCond0, realize_fIsGenCond htrN]
      simpa [w₀] using h3
    obtain ⟨p₃, hp₃G, hf₃⟩ :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ w₀ fIsGenCond0).mp h3Real
    obtain ⟨q₁, hq₁G, hq₁u, hq₁p₁⟩ := hG₀.2.2.2.1 (pre 8).1 hu₀G p₁ hp₁G
    obtain ⟨q₂, hq₂G, hq₂q₁, hq₂p₂⟩ := hG₀.2.2.2.1 q₁ hq₁G p₂ hp₂G
    obtain ⟨r₀, hr₀G, hr₀q₂, hr₀p₃⟩ := hG₀.2.2.2.1 q₂ hq₂G p₃ hp₃G
    have hr₀P : r₀ ∈ (pre 0).1 := hG₀.1 r₀ hr₀G
    have hr₀M : r₀ ∈ M₀ := htr₀.mem_of_mem (pre 0).2 hr₀P
    have hq₁P := hG₀.1 q₁ hq₁G; have hq₂P := hG₀.1 q₂ hq₂G
    have hr₀q₁ := hP₀.2.2.2.1 r₀ hr₀P q₂ hq₂P q₁ hq₁P hr₀q₂ hq₂q₁
    have hr₀u := hP₀.2.2.2.1 r₀ hr₀P q₁ hq₁P (pre 8).1 hu₀ hr₀q₁ hq₁u
    have hr₀p₁ :=
      hP₀.2.2.2.1 r₀ hr₀P q₁ hq₁P p₁ (hG₀.1 p₁ hp₁G) hr₀q₁ hq₁p₁
    have hr₀p₂ :=
      hP₀.2.2.2.1 r₀ hr₀P q₂ hq₂P p₂ (hG₀.1 p₂ hp₂G) hr₀q₂ hq₂p₂
    have hjrP : j r₀ ∈ pSet := by
      simpa [tuple, hpre 0] using elem_mem_mp htr₀ htr hj ⟨r₀, hr₀M⟩ (pre 0) hr₀P
    have hjru : ZFSet.pair (j r₀) u ∈ leSet := by
      simpa [tuple, hpre 8, hpre 1] using
        elem_pairMem_mp htr₀ htr hj ⟨r₀, hr₀M⟩ (pre 8) (pre 1) hr₀u
    refine ⟨j r₀, hjrP, hjru, ?_, ?_, ?_⟩
    · have h := (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, ⟨r₀, hr₀M⟩, pre 6, pre 2]).mp
        ((hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (pre 6).2 (pre 2).2).mpr
          (ForcesMem.mono hP₀ hr₀P hr₀p₁ hf₁))
      exact (hasForcesMem_iff_forcesMem hzf hpM hleM hσM hcQM).mp
        (by simpa [tuple, hpre 0, hpre 1, hpre 6, hpre 2] using h)
    · have h := (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 1, ⟨r₀, hr₀M⟩, pre 7, pre 3]).mp
        ((hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (pre 7).2 (pre 3).2).mpr
          (ForcesMem.mono hP₀ hr₀P hr₀p₂ hf₂))
      exact (hasForcesMem_iff_forcesMem hzf hpM hleM hpnM hleDotM).mp
        (by simpa [tuple, hpre 0, hpre 1, hpre 7, hpre 3] using h)
    · have h := (forces_formula_elem_iff hzf₀ hzf hj fIsGenCond0 (pre 0) (pre 1)
        ⟨r₀, hr₀M⟩ w₀).mp (hf₃.mono hP₀ hr₀P hr₀p₃)
      have hw : (fun i : Fin 4 ↦ j (w₀ i).1) = ![ZFSet.checkName ∅ Q, leDot, Xname, σ] := by
        funext i; fin_cases i <;> simp [w₀, tuple, hpre]
      simpa [tuple, hpre 0, hpre 1, hw] using h
  refine ⟨forcesMem_of_dense hP hP.1 fun u hu _ ↦ ?_,
    forcesMem_of_dense hP hP.1 fun u hu _ ↦ ?_,
    forces_of_dense hP hP.1 fun u hu _ ↦ ?_⟩
  · obtain ⟨r, hr, hru, h1, _, _⟩ := hstep u hu; exact ⟨r, hr, hru, h1⟩
  · obtain ⟨r, hr, hru, _, h2, _⟩ := hstep u hu; exact ⟨r, hr, hru, h2⟩
  · obtain ⟨r, hr, hru, _, _, h3⟩ := hstep u hu; exact ⟨r, hr, hru, h3⟩

/-- Any name forced by `∅` to satisfy `fAppValEq` is forced by `∅` to satisfy `fInBase0`. -/
theorem IsZFCModel.forces_fInBase_of_fAppValEq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q sDot cN hDot wDot : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hsM : sDot ∈ M)
    (hcNM : cN ∈ M) (hhM : hDot ∈ M) (hwM : wDot ∈ M)
    (hfor : PfaForces M pSet leSet ∅ fAppValEq
      ![ZFSet.checkName ∅ Q, sDot, cN, hDot, wDot] default) :
    PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, wDot] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  refine forces_of_dense hP hP.1 fun u hu _ ↦ ?_
  let tuple : Fin 8 → M :=
    ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨sDot, hsM⟩,
      ⟨cN, hcNM⟩, ⟨hDot, hhM⟩, ⟨wDot, hwM⟩, ⟨u, htr.mem_of_mem hpM hu⟩]
  obtain ⟨M₀, j, pre, hM₀cnt, hM₀, hj, hpre, hje, hP₀, hu₀⟩ :=
    exists_collapse_poset hM tuple 0 1 7 hP hu
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let hrud₀ := hzf₀.isRudimentaryClosed
  let v₀ : Fin 5 → M₀ := ![pre 2, pre 3, pre 4, pre 5, pre 6]
  have hfor₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fAppValEq (fun i ↦ (v₀ i).1) default :=
    (forces_formula_elem_iff hzf₀ hzf hj fAppValEq (pre 0) (pre 1)
      ⟨∅, hrud₀.empty_mem⟩ v₀).mpr (by
        have hv : (fun i : Fin 5 ↦ j (v₀ i).1) =
            ![ZFSet.checkName ∅ Q, sDot, cN, hDot, wDot] := by
          funext i; fin_cases i <;> simp [v₀, tuple, hpre]
        simpa [tuple, hpre 0, hpre 1, hje, hv] using hfor)
  obtain ⟨G₀, hu₀G, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hu₀
  have htrN := (genericExtension_isZFCModel hM₀ hP₀ (pre 0).2 (pre 1).2 hG₀).isZFModel
    |>.isTransitiveClass
  have hReal := (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ v₀ fAppValEq).mpr
    ⟨∅, hG₀.2.1, hfor₀⟩
  have hInB := ((realize_fAppValEq htrN _).mp hReal).1
  simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val] at hInB
  let w₀ : Fin 2 → M₀ := ![pre 2, pre 6]
  have hwReal : fInBase0.Realize (M := M₀.genericExtension G₀)
      (fun i ↦ ⟨ZFSet.nameVal G₀ (w₀ i).1, ⟨(w₀ i).1, (w₀ i).2, rfl⟩⟩) := by
    rw [Formula.Realize, fInBase0, realize_fInBase htrN]; simpa [w₀] using hInB
  obtain ⟨p₁, hp₁G, hf₁⟩ :=
    (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ w₀ fInBase0).mp hwReal
  obtain ⟨r₀, hr₀G, hr₀u, hr₀p₁⟩ := hG₀.2.2.2.1 (pre 7).1 hu₀G p₁ hp₁G
  have hr₀P : r₀ ∈ (pre 0).1 := hG₀.1 r₀ hr₀G
  have hr₀M : r₀ ∈ M₀ := htr₀.mem_of_mem (pre 0).2 hr₀P
  have hjrP : j r₀ ∈ pSet := by
    simpa [tuple, hpre 0] using elem_mem_mp htr₀ htr hj ⟨r₀, hr₀M⟩ (pre 0) hr₀P
  have hjru : ZFSet.pair (j r₀) u ∈ leSet := by
    simpa [tuple, hpre 7, hpre 1] using
      elem_pairMem_mp htr₀ htr hj ⟨r₀, hr₀M⟩ (pre 7) (pre 1) hr₀u
  have hForM :=
    (forces_formula_elem_iff hzf₀ hzf hj fInBase0 (pre 0) (pre 1) ⟨r₀, hr₀M⟩ w₀).mp
      (hf₁.mono hP₀ hr₀P hr₀p₁)
  have hw : (fun i : Fin 2 ↦ j (w₀ i).1) = ![ZFSet.checkName ∅ Q, wDot] := by
    funext i; fin_cases i <;> simp [w₀, tuple, hpre]
  exact ⟨j r₀, hjrP, hjru, by simpa [tuple, hpre 0, hpre 1, hw] using hForM⟩

private theorem uDef_exists_appValEq_mem :
    UniformDef IsZFModel.{u} 8 fun M args ↦
      ∃ w : M, w.1 ∈ (args 7).1 ∧
        PfaForces M (args 0).1 (args 1).1 (args 2).1 fAppValEq
          ![(args 3).1, (args 4).1, (args 5).1, (args 6).1, w.1] default :=
  UniformDef.congr (fun _ _ xs ↦ by
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
    have hv : (fun i : Fin 5 ↦
        ((Matrix.vecCons w xs ∘ (![1, 2, 3, 4, 5, 6, 7, 0] : Fin 8 → Fin 9))
          ⟨3 + i.1, by omega⟩).1) =
        ![(xs 3).1, (xs 4).1, (xs 5).1, (xs 6).1, w.1] := by
      funext i; fin_cases i <;> rfl
    exact iff_of_eq (congrArg (fun f ↦ PfaForces _ _ _ _ fAppValEq f default) hv.symm)) <|
    UniformDef.ex <|
      (UniformDef.of_mem (0 : Fin 9) 8).and <|
      (uDef_forces_formula fAppValEq).relabel ![1, 2, 3, 4, 5, 6, 7, 0]

/-- Given a Kueker club surjection name `hDot`, a countable set `Xbase ∈ M` of base names closed
under `hDot`-application witnesses, and `aDot ∈ Xbase` forced into `Q`, constructs a canonical
ordinal name `σ ∈ ordNameSpace M pSet Q` forced by `∅` to lie in `Q`, extend `aDot`, and be
`(Xbase × {∅}, Q)`-generic. -/
theorem IsZFCModel.exists_master_ordName {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q leDot hDot Xbase aDot : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (heQ : (∅ : ZFSet.{u}) ∈ Q) (hleDotM : leDot ∈ M) (hhDotM : hDot ∈ M)
    (hXbCnt : M.IsModelCountable Xbase)
    (hXbInBase : ∀ τ ∈ Xbase,
      PfaForces M pSet leSet ∅ fInBase0 ![ZFSet.checkName ∅ Q, τ] default)
    (hXbClosed : ∀ t ∈ finSubsetsM M Xbase, ∀ n : ℕ,
      ∃ w ∈ Xbase, PfaForces M pSet leSet ∅ fAppValEq
        ![ZFSet.checkName ∅ Q, t.prod {∅}, ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet,
          hDot, w] default)
    (haXb : aDot ∈ Xbase) (haQ : ForcesMem pSet leSet ∅ aDot (ZFSet.checkName ∅ Q))
    (hClub : PfaForces M pSet leSet ∅ fClubSurj
      ![ZFSet.checkName ∅ Q, leDot, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot] default) :
    ∃ σ ∈ ordNameSpace M pSet Q,
      ForcesMem pSet leSet ∅ σ (ZFSet.checkName ∅ Q) ∧
      ForcesMem pSet leSet ∅ (ZFSet.pfaPairN ∅ σ aDot) leDot ∧
      PfaForces M pSet leSet ∅ fIsGenCond0
        ![ZFSet.checkName ∅ Q, leDot, Xbase.prod {∅}, σ] default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hXbM, gXb, hgXbM, hgXbInj⟩ := hXbCnt
  have haM : aDot ∈ M := htr.mem_of_mem hXbM haXb
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hQrkM : Q.rank.toZFSet ∈ M := by rw [hQ.toZFSet_rank_eq]; exact hQM
  have hQ1Eq : (Q.rank + 1).toZFSet = insert Q Q := by
    rw [Ordinal.toZFSet_add_one, hQ.toZFSet_rank_eq]
  have hQ1M : (Q.rank + 1).toZFSet ∈ M := hQ1Eq.symm ▸ hrud.insert_mem hQM hQM
  have hKM : nameSlice M pSet (Q.rank + 1) ∈ M := hzf.nameSlice_mem hpM hQ1M
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hcωM : ZFSet.checkName ∅ Ordinal.omega0.toZFSet ∈ M :=
    hzf.pfa_check_mem hrud.empty_mem hωM
  have hsingM : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem hrud.empty_mem
  have hXnM : Xbase.prod {∅} ∈ M := hrud.prod_mem hXbM hsingM
  let v : Fin 4 → M := ![⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨leDot, hleDotM⟩,
    ⟨Xbase.prod {∅}, hXnM⟩, ⟨aDot, haM⟩]
  have hdense : ∀ u ∈ pSet, ∃ r ∈ pSet, ZFSet.pair r u ∈ leSet ∧
      ∃ σ₀ ∈ nameSlice M pSet (Q.rank + 1),
        PfaForces M pSet leSet r fMasterWitBd (fun a ↦ (v a).1) ![σ₀] := by
    intro u hu
    let tuple : Fin 16 → M :=
      ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩,
        ⟨hDot, hhDotM⟩, ⟨Xbase, hXbM⟩, ⟨Xbase.prod {∅}, hXnM⟩, ⟨aDot, haM⟩,
        ⟨u, htr.mem_of_mem hpM hu⟩, ⟨Ordinal.omega0.toZFSet, hωM⟩,
        ⟨insert Q Q, hrud.insert_mem hQM hQM⟩, ⟨nameSlice M pSet (Q.rank + 1), hKM⟩,
        ⟨ZFSet.checkName ∅ Q, hcQM⟩, ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hcωM⟩,
        ⟨({∅} : ZFSet.{u}), hsingM⟩, ⟨gXb, hgXbM⟩]
    obtain ⟨M₀, j, pre, hM₀cnt, hM₀, hj, hpre, hje, hP₀, hu₀⟩ :=
      exists_collapse_poset hM tuple 0 1 8 hP hu
    let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
    let hrud₀ := hzf₀.isRudimentaryClosed
    have hQ₀Ord : (pre 2).1.IsOrdinal :=
      (uDef_isOrd.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2]).mpr
        (by simpa [tuple, hpre 2] using hQ)
    have hω₀ : (pre 9).1 = Ordinal.omega0.toZFSet :=
      (uDef_isOmega.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 9]).mpr
        (by simpa [tuple] using hpre 9)
    have hQ₀1 : (pre 10).1 = ((pre 2).1.rank + 1).toZFSet := by
      rw [Ordinal.toZFSet_add_one, hQ₀Ord.toZFSet_rank_eq]
      exact (uDef_isInsert.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 2, pre 10]).mpr
        (by simp [tuple, hpre 2, hpre 10])
    have hK₀ : (pre 11).1 = nameSlice M₀ (pre 0).1 ((pre 2).1.rank + 1) := by
      have hNS0 : M.HasNameSlice pSet (insert Q Q) (nameSlice M pSet (Q.rank + 1)) :=
        hQ1Eq ▸ (hasNameSlice_iff_eq hzf hpM hQ1M).mpr rfl
      have hNS := (uDef_hasNameSlice.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 0, pre 10, pre 11]).mpr (by simpa [tuple, hpre 0, hpre 10, hpre 11] using hNS0)
      have hEq := hNS.eq htr₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hEq
      rw [hQ₀1, Ordinal.rank_toZFSet] at hEq
      exact hEq
    have hcQ₀ : (pre 12).1 = ZFSet.checkName ∅ (pre 2).1 :=
      (hasCheckName_iff_eq hzf₀ (pre 2).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 2, pre 12]).mpr
          (by simpa [tuple, hpre 2, hpre 12] using (hasCheckName_iff_eq hzf hQM).mpr rfl)
    have hcω₀ : (pre 13).1 = ZFSet.checkName ∅ Ordinal.omega0.toZFSet := by
      have hc := (hasCheckName_iff_eq hzf₀ (pre 9).2).mp <|
        (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 9, pre 13]).mpr
          (by simpa [tuple, hpre 9, hpre 13] using (hasCheckName_iff_eq hzf hωM).mpr rfl)
      exact hω₀ ▸ hc
    have hsing₀ : (pre 14).1 = ({∅} : ZFSet.{u}) := by
      have h := (uDef_isInsert.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨∅, hrud₀.empty_mem⟩, ⟨∅, hrud₀.empty_mem⟩, pre 14]).mpr
        (by simp [tuple, hje, hpre 14])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      rw [h]; ext w; simp
    have hXn₀ : (pre 6).1 = (pre 5).1.prod {∅} := by
      have h := (uDef_isProd.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 5, pre 14, pre 6]).mpr (by simp [tuple, hpre 5, hpre 14, hpre 6])
      exact hsing₀ ▸ h
    have haXb₀ : (pre 7).1 ∈ (pre 5).1 :=
      ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
        |>.iff_of_isElementaryEmbedding htr₀ htr hj ![pre 7, pre 5]).mpr
        (by simpa [tuple, hpre 7, hpre 5] using haXb)
    have hgXb₀ : ZFSet.IsZFInjection (pre 5).1 Ordinal.omega0.toZFSet (pre 15).1 := by
      have h := (uDef_isInj.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pre 5, pre 9, pre 15]).mpr (by simpa [tuple, hpre 5, hpre 9, hpre 15] using hgXbInj)
      exact hω₀ ▸ h
    have haQ₀ : ForcesMem (pre 0).1 (pre 1).1 ∅ (pre 7).1 (pre 12).1 :=
      (hasForcesMem_iff_forcesMem hzf₀ (pre 0).2 (pre 1).2 (pre 7).2 (pre 12).2).mp <|
        (uDef_hasForcesMem.iff_of_isElementaryEmbedding htr₀ htr hj
          ![pre 0, pre 1, ⟨∅, hrud₀.empty_mem⟩, pre 7, pre 12]).mpr
          (by
            simpa [tuple, hpre 0, hpre 1, hje, hpre 7, hpre 12] using
              (hasForcesMem_iff_forcesMem hzf hpM hleM haM hcQM).mpr haQ)
    let vc₀ : Fin 4 → M₀ := ![pre 12, pre 3, pre 13, pre 4]
    have hClub₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fClubSurj (fun i ↦ (vc₀ i).1) default :=
      (forces_formula_elem_iff hzf₀ hzf hj fClubSurj (pre 0) (pre 1)
        ⟨∅, hrud₀.empty_mem⟩ vc₀).mpr (by
          have hv : (fun i : Fin 4 ↦ j (vc₀ i).1) =
              ![ZFSet.checkName ∅ Q, leDot,
                ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot] := by
            funext i; fin_cases i <;> simp [vc₀, tuple, hpre]
          simpa [tuple, hpre 0, hpre 1, hje, hv] using hClub)
    obtain ⟨G₀, hu₀G, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hu₀
    have hN : (M₀.genericExtension G₀).IsZFCModel :=
      genericExtension_isZFCModel hM₀ hP₀ (pre 0).2 (pre 1).2 hG₀
    let htrN := hN.isZFModel.isTransitiveClass
    have hClubReal :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ vc₀ fClubSurj).mpr
        ⟨∅, hG₀.2.1, hClub₀⟩
    have hClubN := (realize_fClubSurj htrN _ (by
      simp [vc₀, hcω₀, ZFSet.nameVal_checkName hG₀.2.1])).mp hClubReal
    simp only [vc₀, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hClubN
    let Y := ZFSet.nameVal G₀ (pre 6).1
    have hYN : Y ∈ M₀.genericExtension G₀ := ⟨(pre 6).1, (pre 6).2, rfl⟩
    have hYmem : ∀ z, z ∈ Y ↔ ∃ τ ∈ (pre 5).1, ZFSet.nameVal G₀ τ = z := fun z ↦ by
      change z ∈ ZFSet.nameVal G₀ (pre 6).1 ↔ _; rw [hXn₀]
      exact mem_nameVal_prod_singleton hG₀.2.1
    have hYInBase : ∀ z ∈ Y, z ∈ (pre 2).1 ∨ z ⊆ (pre 2).1 := fun z hz ↦ by
      obtain ⟨τ₀, hτ₀Xb, rfl⟩ := (hYmem z).mp hz
      have hτ₀M : τ₀ ∈ M₀ := htr₀.mem_of_mem (pre 5).2 hτ₀Xb
      have hjτXb : j τ₀ ∈ Xbase := by
        simpa [tuple, hpre 5] using elem_mem_mp htr₀ htr hj ⟨τ₀, hτ₀M⟩ (pre 5) hτ₀Xb
      let w₂ : Fin 2 → M₀ := ![pre 12, ⟨τ₀, hτ₀M⟩]
      have hf₀ : PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fInBase0 (fun i ↦ (w₂ i).1) default :=
        (forces_formula_elem_iff hzf₀ hzf hj fInBase0 (pre 0) (pre 1) ⟨∅, hrud₀.empty_mem⟩
          w₂).mpr (by
            have hv : (fun i : Fin 2 ↦ j (w₂ i).1) = ![ZFSet.checkName ∅ Q, j τ₀] := by
              funext i; fin_cases i <;> simp [w₂, tuple, hpre]
            simpa [tuple, hpre 0, hpre 1, hje, hv] using hXbInBase (j τ₀) hjτXb)
      have hR := (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀
        w₂ fInBase0).mpr ⟨∅, hG₀.2.1, hf₀⟩
      rw [Formula.Realize, fInBase0, realize_fInBase htrN] at hR
      simpa [w₂, hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] using hR
    have hYCnt : ∃ f ∈ M₀.genericExtension G₀,
        ZFSet.IsZFInjection Y Ordinal.omega0.toZFSet f := by
      have hsub := pfa_subset_genExt hzf₀ hrud₀.empty_mem hG₀
      have hXb₀CntN : (M₀.genericExtension G₀).IsModelCountable (pre 5).1 :=
        ⟨hsub (pre 5).2, (pre 15).1, hsub (pre 15).2, hgXb₀⟩
      obtain ⟨evalName, hevalM, hevalSpec⟩ :=
        hzf₀.exists_nameVal_map hrud₀.empty_mem (pre 5).2
      let ev := ZFSet.nameVal G₀ evalName
      have hevN : ev ∈ M₀.genericExtension G₀ := ⟨evalName, hevalM, rfl⟩
      have hevFunc : ZFSet.IsFunc (pre 5).1 Y ev := by
        refine ⟨fun w hw ↦ ?_, fun τ hτ ↦ ?_⟩
        · obtain ⟨τ, hτ, rfl⟩ := (hevalSpec G₀ hG₀.2.1 w).mp hw
          exact ZFSet.pair_mem_prod.mpr ⟨hτ, (hYmem _).mpr ⟨τ, hτ, rfl⟩⟩
        · refine ⟨ZFSet.nameVal G₀ τ,
            (hevalSpec G₀ hG₀.2.1 _).mpr ⟨τ, hτ, rfl⟩, fun y hy ↦ ?_⟩
          obtain ⟨τ', _, hEq⟩ := (hevalSpec G₀ hG₀.2.1 _).mp hy
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          rfl
      have hRanEq : ZFSet.pfaRn ev = Y := by
        ext y
        rw [ZFSet.pfa_mem_ran_i, hYmem]
        constructor
        · rintro ⟨τ, hτy⟩
          obtain ⟨τ', hτ', hEq⟩ := (hevalSpec G₀ hG₀.2.1 _).mp hτy
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact ⟨τ, hτ', rfl⟩
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨τ, (hevalSpec G₀ hG₀.2.1 _).mpr ⟨τ, hτ, rfl⟩⟩
      exact (hRanEq ▸ hN.isModelCountable_zfRan_of_isFunc hXb₀CntN hevN hevFunc).2
    have hYCl : ∀ s ∈ M₀.genericExtension G₀, s ⊆ Y →
        (∃ k : ℕ, ∃ f ∈ M₀.genericExtension G₀,
          ZFSet.IsZFInjection s (k : Ordinal.{u}).toZFSet f) →
        ∀ m ∈ Ordinal.omega0.toZFSet, ∀ z ∈ M₀.genericExtension G₀,
          ZFSet.pair (ZFSet.pair s m) z ∈ ZFSet.nameVal G₀ (pre 4).1 → z ∈ Y := by
      intro s hsN hsY ⟨k, f, hfN, hfInj⟩ m hmω z hzN hpair
      obtain ⟨t₀, ht₀Fin, ht₀Val⟩ :=
        exists_fin_name_lift hzf₀ hG₀.2.1 hN.isZFModel (pre 5).2
          k s hsN (by simpa [Y, hXn₀] using hsY) ⟨f, hfN, hfInj⟩
      obtain ⟨ht₀M, ht₀Sub, r, fr, hfrM, hfrInj⟩ := mem_finSubsetsM_iff.mp ht₀Fin
      obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
      have hjtFin : j t₀ ∈ finSubsetsM M Xbase := by
        refine mem_finSubsetsM_iff.mpr ⟨hj.1 t₀ ht₀M, ?_, r, j fr, hj.1 fr hfrM, ?_⟩
        · have h := (uDef_sub.iff_of_isElementaryEmbedding htr₀ htr hj
            ![⟨t₀, ht₀M⟩, pre 5]).mp ht₀Sub
          simpa [tuple, hpre 5] using h
        · have h := (uDef_isInj.iff_of_isElementaryEmbedding htr₀ htr hj
            ![⟨t₀, ht₀M⟩, ⟨(r : Ordinal.{u}).toZFSet, hrud₀.natCast_toZFSet_mem r⟩,
              ⟨fr, hfrM⟩]).mp hfrInj
          simpa [isElementaryEmbedding_natCast htr₀ htr hrud₀ hj r] using h
      obtain ⟨w, hwXb, hwFor⟩ := hXbClosed (j t₀) hjtFin n
      have ht₀pM : t₀.prod {∅} ∈ M₀ := hrud₀.prod_mem ht₀M (hsing₀ ▸ (pre 14).2)
      have hjtp : j (t₀.prod {∅}) = (j t₀).prod {∅} := by
        have h := (uDef_isProd.iff_of_isElementaryEmbedding htr₀ htr hj
          ![⟨t₀, ht₀M⟩, pre 14, ⟨t₀.prod {∅}, ht₀pM⟩]).mp (hsing₀.symm ▸ rfl)
        simpa [tuple, hpre 14] using h
      have hn₀M : (n : Ordinal.{u}).toZFSet ∈ M₀ := hrud₀.natCast_toZFSet_mem n
      have hcn₀M : ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet ∈ M₀ :=
        hzf₀.pfa_check_mem hrud₀.empty_mem hn₀M
      have hjcn : j (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) =
          ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet := by
        rw [isElementaryEmbedding_checkName hzf₀ hzf hj hn₀M,
          isElementaryEmbedding_natCast htr₀ htr hrud₀ hj n]
      obtain ⟨w₀, hw₀Xb, hw₀For⟩ :=
        (uDef_exists_appValEq_mem.iff_of_isElementaryEmbedding hzf₀ hzf hj
          ![pre 0, pre 1, ⟨∅, hrud₀.empty_mem⟩, pre 12, ⟨t₀.prod {∅}, ht₀pM⟩,
            ⟨ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, hcn₀M⟩, pre 4, pre 5]).mpr (by
              refine ⟨⟨w, htr.mem_of_mem hXbM hwXb⟩, ?_, ?_⟩
              · simpa [tuple, hpre 5] using hwXb
              · simpa [tuple, hpre 0, hpre 1, hje, hpre 12, hjtp, hjcn, hpre 4] using hwFor)
      let va₀ : Fin 5 → M₀ := ![pre 12, ⟨t₀.prod {∅}, ht₀pM⟩,
        ⟨ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, hcn₀M⟩, pre 4, w₀]
      have hva : (fun i : Fin 5 ↦ (va₀ i).1) = ![(pre 12).1, t₀.prod {∅},
          ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet, (pre 4).1, w₀.1] := by
        funext i; fin_cases i <;> rfl
      have hw₀For' :
          PfaForces M₀ (pre 0).1 (pre 1).1 ∅ fAppValEq (fun i ↦ (va₀ i).1) default := by
        rw [hva]; simpa using hw₀For
      have hAppReal :=
        (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ va₀ fAppValEq).mpr
          ⟨∅, hG₀.2.1, hw₀For'⟩
      have hAppEq := ((realize_fAppValEq htrN _).mp hAppReal).2
      simp only [va₀, ht₀Val, ZFSet.nameVal_checkName hG₀.2.1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hAppEq
      have hzEq : z = ZFSet.nameVal G₀ w₀.1 := hAppEq z hzN hpair
      exact (hYmem z).mpr ⟨w₀.1, hw₀Xb, hzEq.symm⟩
    have haY : ZFSet.nameVal G₀ (pre 7).1 ∈ Y := (hYmem _).mpr ⟨(pre 7).1, haXb₀, rfl⟩
    have haQ₀N : ZFSet.nameVal G₀ (pre 7).1 ∈ (pre 2).1 := by
      have h :=
        (pfaMem_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ (pre 7).2 (pre 12).2).mpr
          ⟨∅, hG₀.2.1, haQ₀⟩
      rwa [hcQ₀, ZFSet.nameVal_checkName hG₀.2.1] at h
    obtain ⟨b, hbQ₀, hba, hbGen⟩ :=
      hClubN.2.2 Y hYN hYInBase hYCnt hYCl (ZFSet.nameVal G₀ (pre 7).1) haY haQ₀N
    have hbM₀ : b ∈ M₀ := htr₀.mem_of_mem (pre 2).2 hbQ₀
    let σ₀ := ZFSet.checkName ∅ b
    have hσ₀K : σ₀ ∈ nameSlice M₀ (pre 0).1 ((pre 2).1.rank + 1) :=
      hzf₀.checkName_mem_nameSlice hP₀.1 hrud₀.empty_mem b hbM₀
        ((ZFSet.rank_lt_of_mem hbQ₀).trans (lt_add_of_pos_right _ zero_lt_one))
    have hσ₀M : σ₀ ∈ M₀ := hzf₀.pfa_check_mem hrud₀.empty_mem hbM₀
    let vm₀ : Fin 5 → M₀ := ![pre 12, pre 3, pre 6, pre 7, ⟨σ₀, hσ₀M⟩]
    have hmReal : fMasterWit.Realize (M := M₀.genericExtension G₀)
        (fun i ↦ ⟨ZFSet.nameVal G₀ (vm₀ i).1, ⟨(vm₀ i).1, (vm₀ i).2, rfl⟩⟩) := by
      rw [realize_fMasterWit htrN]
      simp only [vm₀, hcQ₀, σ₀, ZFSet.nameVal_checkName hG₀.2.1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hbQ₀, hba, hbGen⟩
    obtain ⟨r₀, hr₀G, hr₀For⟩ :=
      (forces_formula_truth_iff hzf₀ hP₀ (pre 0).2 (pre 1).2 hG₀ vm₀ fMasterWit).mp hmReal
    obtain ⟨r', hr'G, hr'u, hr'r₀⟩ := hG₀.2.2.2.1 (pre 8).1 hu₀G r₀ hr₀G
    have hr'P : r' ∈ (pre 0).1 := hG₀.1 r' hr'G
    have hr'M : r' ∈ M₀ := htr₀.mem_of_mem (pre 0).2 hr'P
    have hForM := (forces_formula_elem_iff hzf₀ hzf hj fMasterWit (pre 0) (pre 1)
      ⟨r', hr'M⟩ vm₀).mp (hr₀For.mono hP₀ hr'P hr'r₀)
    have hjrP : j r' ∈ pSet := by
      simpa [tuple, hpre 0] using elem_mem_mp htr₀ htr hj ⟨r', hr'M⟩ (pre 0) hr'P
    have hjru : ZFSet.pair (j r') u ∈ leSet := by
      simpa [tuple, hpre 8, hpre 1] using
        elem_pairMem_mp htr₀ htr hj ⟨r', hr'M⟩ (pre 8) (pre 1) hr'u
    have hjσK : j σ₀ ∈ nameSlice M pSet (Q.rank + 1) := by
      simpa [tuple, hpre 11] using
        elem_mem_mp htr₀ htr hj ⟨σ₀, hσ₀M⟩ (pre 11) (hK₀.symm ▸ hσ₀K)
    have hvm : (fun i : Fin 5 ↦ j (vm₀ i).1) = Fin.snoc (fun a ↦ (v a).1) (j σ₀) := by
      funext i; fin_cases i
      · exact hpre 12
      · exact hpre 3
      · exact hpre 6
      · exact hpre 7
      · rfl
    have hForM' : PfaForces M pSet leSet (j r') fMasterWit
        (Fin.snoc (fun a ↦ (v a).1) (j σ₀)) default := by
      simpa [tuple, hpre 0, hpre 1, hvm] using hForM
    exact ⟨j r', hjrP, hjru, j σ₀, hjσK,
      (forces_unbindZero_one_iff fMasterWitBd _ _).mp hForM'⟩
  obtain ⟨σ', hσ'K, hFor'⟩ :=
    hM.exists_nameSlice_succ_witness hP hpM hleM hQrkM v fMasterWitBd hdense
  have hsnoc : Fin.snoc (fun a ↦ (v a).1) σ' =
      ![ZFSet.checkName ∅ Q, leDot, Xbase.prod {∅}, aDot, σ'] := by
    funext i; fin_cases i <;> rfl
  have hFor'' : PfaForces M pSet leSet ∅ fMasterWit
      ![ZFSet.checkName ∅ Q, leDot, Xbase.prod {∅}, aDot, σ'] default :=
    hsnoc ▸ (forces_unbindZero_one_iff fMasterWitBd _ _).mpr hFor'
  have hσ'M : σ' ∈ M := (mem_nameSlice_add_one_iff.mp hσ'K).1
  obtain ⟨hσ'Q, hσ'a, hσ'Gen⟩ :=
    hM.forces_fMasterWit_elim hP hpM hleM hQM hleDotM hXnM haM hσ'M hFor''
  obtain ⟨σ, hσOrd, hσQ, hEq⟩ :=
    hM.exists_ordName_mixing hP hpM hleM hQM hQ heQ hP.1 hσ'M hσ'Q
  refine ⟨σ, hσOrd, hσQ, ?_, ?_⟩
  · exact ForcesMem.congr_left hP
      (forcesEq_pairName hP hEq.symm (forcesEq_refl hP hP.1)) hσ'a
  · refine PfaForces.congr_eq hP (fun i ↦ ?_) (fun i ↦ Fin.elim0 i) hσ'Gen
    fin_cases i
    · exact forcesEq_refl hP hP.1
    · exact forcesEq_refl hP hP.1
    · exact forcesEq_refl hP hP.1
    · exact hEq.symm

end MasterOrdName

end ZFClass
