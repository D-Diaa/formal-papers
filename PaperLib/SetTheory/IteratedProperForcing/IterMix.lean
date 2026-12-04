module

public import PaperLib.SetTheory.IteratedProperForcing.IterTransfer

/-!
# Name-Slice Mixing and Coordinatewise Iteration Mixing

This module provides the two mixing tools required for Shelah's countable-support proper forcing
iteration preservation theorem:

1. **Name-slice mixing (`mixName`) and Maximal Principle inside `nameSlice`**:
   - `ZFClass.mixName`, `ZFClass.mem_mixName_iff`, `ZFClass.IsZFModel.mixName_mem`,
     `ZFClass.IsZFModel.mixName_mem_nameSlice_succ`, `ZFClass.forcesEq_mixName_of_pair`.
   - `ZFClass.IsZFCModel.exists_nameSlice_succ_witness`: any densely witnessed forcing predicate on
     `nameSlice M pSet (δ + 1)` admits a single global witness in `nameSlice M pSet (δ + 1)`.
2. **Choice-free coordinatewise iteration mixing (`iterMixCoord`, `IsClassCSIter.exists_iterMix`)**:
   - Given an antichain `A` below `q₀ ∈ P_α`, a countable target support `S ⊆ β \ α`, and
     extensions `w(s) ∈ P_β` (`s ∈ A`) restricting to `s` on `α` with `pfaDm (w s) \ α ⊆ S`,
     constructs a single mixed condition `q ∈ P_β` with `zfRestrict q α = q₀` and
     `pfaDm q \ α ⊆ S`, together with canonical extensions `w'(s) ≤ w(s), q` and the exact
     refinement property `r ≤ q → r ↾ α ≤ s → r ≤ w(s) ∧ r ≤ w'(s)`.
   - `ZFClass.IsClassCSIter.isModelGenericCond_of_iterMix`: if `A` is maximal below `q₀` and every
     `w(s)` is `(X, P_β)`-generic, then the mixed condition `q` is `(X, P_β)`-generic.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. Name-Slice Mixing and Bounded Maximal Principle -/

section NameSliceMix

/-- Explicit mixing of a partial function `f : A → Name` over an antichain `A` of `(pSet, leSet)`,
retaining only pairs `(π, r)` with `π` appearing in `ran(f ↾ A)` and `r ∈ pSet` below both
`a ∈ A` and a condition `s` witnessing `⟨π, s⟩ ∈ f(a)`. -/
noncomputable def mixName (pSet leSet A f : ZFSet.{u}) : ZFSet.{u} :=
  ((ZFSet.pfaDm (ZFSet.sUnion (ZFSet.pfaRn (ZFSet.zfRestrict f A)))).prod pSet).sep fun z ↦
    ∃ π r : ZFSet.{u}, z = ZFSet.pair π r ∧
      ∃ a ∈ A, ∃ σ s : ZFSet.{u}, ZFSet.pair a σ ∈ f ∧ ZFSet.pair π s ∈ σ ∧
        ZFSet.pair r a ∈ leSet ∧ ZFSet.pair r s ∈ leSet

@[simp]
theorem mem_mixName_iff {pSet leSet A f z : ZFSet.{u}} :
    z ∈ mixName pSet leSet A f ↔
      ∃ π r : ZFSet.{u}, z = ZFSet.pair π r ∧ r ∈ pSet ∧
        ∃ a ∈ A, ∃ σ s : ZFSet.{u}, ZFSet.pair a σ ∈ f ∧ ZFSet.pair π s ∈ σ ∧
          ZFSet.pair r a ∈ leSet ∧ ZFSet.pair r s ∈ leSet := by
  rw [mixName, ZFSet.mem_sep, ZFSet.mem_prod]
  constructor
  · rintro ⟨⟨_, _, r', hr', hEq'⟩, π, r, hEq, a, ha, σ, s, haf, hπs, hra, hrs⟩
    obtain ⟨_, rfl⟩ := ZFSet.pair_injective (hEq.symm.trans hEq')
    exact ⟨π, r, hEq, hr', a, ha, σ, s, haf, hπs, hra, hrs⟩
  · rintro ⟨π, r, rfl, hr, a, ha, σ, s, haf, hπs, hra, hrs⟩
    have hπDom : π ∈ ZFSet.pfaDm (ZFSet.sUnion (ZFSet.pfaRn (ZFSet.zfRestrict f A))) :=
      ZFSet.pfa_mem_dom_i.mpr ⟨s, ZFSet.mem_sUnion.mpr ⟨σ, ZFSet.pfa_mem_ran_i.mpr
        ⟨a, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨haf, ha⟩⟩, hπs⟩⟩
    exact ⟨⟨π, hπDom, r, hr, rfl⟩, π, r, rfl, a, ha, σ, s, haf, hπs, hra, hrs⟩

theorem IsZFModel.mixName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet A f : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hAM : A ∈ M) (hfM : f ∈ M) : mixName pSet leSet A f ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hUM : ZFSet.pfaDm (ZFSet.sUnion (ZFSet.pfaRn (ZFSet.zfRestrict f A))) ∈ M :=
    hM.zfDom_mem (hrud.sUnion_mem (hM.zfRan_mem (hM.zfRestrict_mem hfM hAM)))
  exact (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨π, r, hz, a, ha, σ, s, haf, hπs, hra, hrs⟩
      have hπM : π ∈ M := pfa_pairL_mem htr (hz ▸ (xs 0).2)
      have hrM : r ∈ M := pfa_pairR_mem htr (hz ▸ (xs 0).2)
      have haM : a ∈ M := htr.mem_of_mem hAM ha
      have hσM : σ ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hfM haf)
      have hsM : s ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hσM hπs)
      exact ⟨⟨π, hπM⟩, ⟨r, hrM⟩, hz, ⟨a, haM⟩, ha, ⟨σ, hσM⟩, ⟨s, hsM⟩, haf, hπs, hra, hrs⟩
    · rintro ⟨π, r, hz, a, ha, σ, s, haf, hπs, hra, hrs⟩
      exact ⟨π.1, r.1, hz, a.1, ha, σ.1, s.1, haf, hπs, hra, hrs⟩) <|
    ModelDef.ex <| ModelDef.ex <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| ModelDef.ex <|
        (mDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and <|
        (uDef_pairMem.toModelDef htr |>.relabel ![4, 0, 1]).and <|
        (mDef_pairMem_const htr ⟨leSet, hleM⟩ 3 2).and <|
        (mDef_pairMem_const htr ⟨leSet, hleM⟩ 3 0)).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hUM hpM)

theorem IsZFModel.mixName_mem_nameSlice_succ {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet A f : ZFSet.{u}} {δ : Ordinal.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hAM : A ∈ M) (hfM : f ∈ M)
    (hRan : ∀ a ∈ A, ∀ σ, ZFSet.pair a σ ∈ f → σ ∈ nameSlice M pSet (δ + 1)) :
    mixName pSet leSet A f ∈ nameSlice M pSet (δ + 1) := by
  refine mem_nameSlice_add_one_iff.mpr ⟨hM.mixName_mem hpM hleM hAM hfM, fun z hz ↦ ?_⟩
  obtain ⟨π, r, rfl, hr, a, ha, σ, s, haf, hπs, _, _⟩ := mem_mixName_iff.mp hz
  have hsub := (mem_nameSlice_add_one_iff.mp (hRan a ha σ haf)).2
  exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hsub hπs)).1, hr⟩

theorem forcesEq_mixName_of_pair {pSet leSet one A f a σ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hA : IsModelAntichain pSet leSet A) (hf : ZFSet.IsZFPartialFunc f)
    (ha : a ∈ A) (haf : ZFSet.pair a σ ∈ f) :
    ForcesEq pSet leSet a (mixName pSet leSet A f) σ := by
  have hap : a ∈ pSet := hA.1 ha
  refine ⟨forcesSub_iff.mpr ⟨hap, fun π r hπr hr q hq hqa hqr ↦ ?_⟩,
    forcesSub_iff.mpr ⟨hap, fun π s hπs hs q hq hqa hqs ↦ ?_⟩⟩
  · obtain ⟨π', r', hEq, _, a', ha', σ', s', ha'f, hπ's', hr'a', hr's'⟩ := mem_mixName_iff.mp hπr
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hqa' : ZFSet.pair q a' ∈ leSet := hP.2.2.2.1 q hq r hr a' (hA.1 ha') hqr hr'a'
    have haEq : a' = a := by
      by_contra hne
      exact hA.2 a' ha' a ha hne ⟨hA.1 ha', hap, q, hq, hqa', hqa⟩
    have hσEq : σ' = σ := hf.2 a σ' σ (haEq ▸ ha'f) haf
    have hs'p : s' ∈ pSet := (ZFSet.pair_mem_prod.mp (hP.2.1 hr's')).2
    have hqs' : ZFSet.pair q s' ∈ leSet := hP.2.2.2.1 q hq r hr s' hs'p hqr hr's'
    exact ⟨q, hq, hP.2.2.1 q hq, π, s', hσEq ▸ hπ's', hs'p, hqs',
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩
  · have hmem : ZFSet.pair π q ∈ mixName pSet leSet A f :=
      mem_mixName_iff.mpr ⟨π, q, rfl, hq, a, ha, σ, s, haf, hπs, hqa, hqs⟩
    exact ⟨q, hq, hP.2.2.1 q hq, π, q, hmem, hq, hP.2.2.1 q hq,
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩

/-- **Bounded Maximal Principle inside `nameSlice`**: if a forcing predicate `φ` in one bound
variable is densely witnessed by names in `nameSlice M pSet (δ + 1)`, then there exists a single
global witness `τ ∈ nameSlice M pSet (δ + 1)` forced by `∅`. -/
theorem IsZFCModel.exists_nameSlice_succ_witness {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet : ZFSet.{u}} {δ : Ordinal.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hδM : δ.toZFSet ∈ M) {α : Type*} (v : α → M) (φ : Language.set.BoundedFormula α 1)
    (hdense : ∀ u ∈ pSet, ∃ r ∈ pSet, ZFSet.pair r u ∈ leSet ∧
      ∃ σ ∈ nameSlice M pSet (δ + 1),
        PfaForces M pSet leSet r φ (fun a ↦ (v a).1) ![σ]) :
    ∃ τ ∈ nameSlice M pSet (δ + 1),
      PfaForces M pSet leSet ∅ φ (fun a ↦ (v a).1) ![τ] := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let K := nameSlice M pSet (δ + 1)
  have hKM : K ∈ M := hzf.nameSlice_mem hpM (hzf.succ_ord_mem hδM)
  have hFdef : ModelDef M 2 fun ys ↦
      PfaForces M pSet leSet (ys 0).1 φ (fun a ↦ (v a).1) ![(ys 1).1] :=
    ModelDef.congr (fun ys ↦ by
      refine iff_of_eq (congrArg (PfaForces M pSet leSet (ys 0).1 φ (fun a ↦ (v a).1)) ?_)
      funext i; fin_cases i; rfl) (mDef_forces hzf hpM hleM v φ)
  let D := pSet.sep fun r ↦ ∃ σ ∈ K, PfaForces M pSet leSet r φ (fun a ↦ (v a).1) ![σ]
  have hDM : D ∈ M :=
    (ModelDef.congr (fun ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨σ, hσ, hf⟩ ↦ ⟨⟨σ, htr.mem_of_mem hKM hσ⟩, hσ, hf⟩,
        fun ⟨σ, hσ, hf⟩ ↦ ⟨σ.1, hσ, hf⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨K, hKM⟩).and (hFdef.relabel ![1, 0])).sep_mem
      htr hzf.satisfiesComprehension hpM
  obtain ⟨A, hAM, hAD, hAanti, hAmax⟩ :=
    hM.exists_maxAntichain_subset hP hpM hleM hDM ZFSet.sep_subset
  have htot : ∀ a ∈ A, ∃ σ ∈ K, PfaForces M pSet leSet a φ (fun b ↦ (v b).1) ![σ] :=
    fun a ha ↦ (ZFSet.mem_sep.mp (hAD ha)).2
  obtain ⟨f, hfM, hfFunc, hfSpec⟩ := hM.pfa_exists_choice hAM hKM hFdef htot
  let τ := mixName pSet leSet A f
  have hτK : τ ∈ K := hzf.mixName_mem_nameSlice_succ hpM hleM hAM hfM fun a ha σ haf ↦
    (ZFSet.pair_mem_prod.mp (hfFunc.1 haf)).2
  refine ⟨τ, hτK, forces_of_dense hP hP.1 fun u hu _ ↦ ?_⟩
  obtain ⟨r, hr, hru, σ₀, hσ₀K, hrfor⟩ := hdense u hu
  have hrD : r ∈ D := ZFSet.mem_sep.mpr ⟨hr, σ₀, hσ₀K, hrfor⟩
  obtain ⟨a, haA, _, _, s, hs, hsr, hsa⟩ := hAmax r hrD
  obtain ⟨σ, haσ, _⟩ := hfFunc.2 a haA
  have hEq : ForcesEq pSet leSet s σ τ := (ForcesEq.mono hP hs hsa
    (forcesEq_mixName_of_pair hP hAanti hfFunc.isZFPartialFunc haA haσ)).symm
  have hsfor : PfaForces M pSet leSet s φ (fun b ↦ (v b).1) ![τ] :=
    (PfaForces.mono hP hs hsa (hfSpec a haA σ haσ)).congr_eq hP
      (fun b ↦ forcesEq_refl hP hs) (fun i ↦ by fin_cases i; exact hEq)
  exact ⟨s, hs, hP.2.2.2.1 s hs r hr u hu hsr hru, hsfor⟩

end NameSliceMix

/-! ### 2. Choice-Free Coordinatewise Iteration Mixing -/

section CoordIterMix

/-- Over any `M.IsZFModel`, `HasCheckName M x c` characterizes `c = ZFSet.checkName ∅ x`. -/
theorem IsZFModel.hasCheckName_iff_eq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x c : ZFSet.{u}} (hxM : x ∈ M) :
    HasCheckName M x c ↔ c = ZFSet.checkName (∅ : ZFSet.{u}) x := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ⟨fun h ↦ h.eq, fun hEq ↦ ?_⟩
  subst hEq
  let T := ZFSet.trcl ({x} : ZFSet.{u})
  have hTM : T ∈ M := hM.trcl_mem (hrud.singleton_mem hxM)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl _
  have hxT : x ∈ T := ZFSet.subset_trcl _ (ZFSet.mem_singleton.mpr rfl)
  obtain ⟨f, hfM, hfpf, hfdom, hfval⟩ := hM.exists_checkName_func hrud.empty_mem hTM
  refine hasCheckName_iff.mpr ⟨T, hTM, f, hfM, hTtr, hxT, hfpf, hfdom, fun a haT y hay ↦ ?_,
    hfval x hxT⟩
  have hyEq : y = ZFSet.checkName ∅ a := hfpf.2 a y _ hay (hfval a haT)
  subst hyEq
  refine ⟨fun z hz ↦ ?_, fun b hba w hbw ↦ ?_⟩
  · obtain ⟨b, hba, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hz
    exact ⟨b, hba, ZFSet.checkName ∅ b, hfval b (hTtr a haT hba), rfl⟩
  · have hwEq : w = ZFSet.checkName ∅ b := hfpf.2 b w _ hbw (hfval b (hTtr a haT hba))
    exact ⟨ZFSet.pair w ∅, ZFSet.pfa_mem_check_iff.mpr ⟨b, hba, hwEq ▸ rfl⟩, rfl⟩

/-- Canonical choice-free mixed coordinate name at stage `ξ` over an antichain `A` and family
`w : A → P_β`. -/
noncomputable def iterMixCoord (F A w ξ : ZFSet.{u}) : ZFSet.{u} :=
  (ordNameBase (csPoset F ξ) (csStageQ F ξ)).sep fun z ↦
    ∃ γ ∈ csStageQ F ξ, ∃ u ∈ csPoset F ξ,
      z = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) γ) u ∧
      ∃ s ∈ A, ∃ ws, ZFSet.pair s ws ∈ w ∧
        ZFSet.pair u (ZFSet.zfRestrict ws ξ) ∈ csLe F ξ ∧
        ∃ τ, ZFSet.pair ξ τ ∈ ws ∧
          ForcesMem (csPoset F ξ) (csLe F ξ) u (ZFSet.checkName (∅ : ZFSet.{u}) γ) τ

@[simp]
theorem mem_iterMixCoord_iff {F A w ξ z : ZFSet.{u}} :
    z ∈ iterMixCoord F A w ξ ↔
      ∃ γ ∈ csStageQ F ξ, ∃ u ∈ csPoset F ξ,
        z = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) γ) u ∧
        ∃ s ∈ A, ∃ ws, ZFSet.pair s ws ∈ w ∧
          ZFSet.pair u (ZFSet.zfRestrict ws ξ) ∈ csLe F ξ ∧
          ∃ τ, ZFSet.pair ξ τ ∈ ws ∧
            ForcesMem (csPoset F ξ) (csLe F ξ) u (ZFSet.checkName (∅ : ZFSet.{u}) γ) τ := by
  rw [iterMixCoord, ZFSet.mem_sep, mem_ordNameBase_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨γ, hγ, u, hu, hz, hrest⟩
    exact ⟨⟨γ, hγ, u, hu, hz⟩, γ, hγ, u, hu, hz, hrest⟩

private theorem mDef_iterMixCoordElem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {F A w : ZFSet.{u}} (hFM : F ∈ M) (hAM : A ∈ M) (hwM : w ∈ M) :
    ModelDef M 2 fun xs ↦
      ∃ Pξ leξ Qξ leDotξ,
        IsStageAt F (xs 0).1 Pξ leξ Qξ leDotξ ∧
        ∃ γ ∈ Qξ, ∃ u ∈ Pξ,
          (xs 1).1 = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) γ) u ∧
          ∃ s ∈ A, ∃ ws, ZFSet.pair s ws ∈ w ∧
            ZFSet.pair u (ZFSet.zfRestrict ws (xs 0).1) ∈ leξ ∧
            ∃ τ, ZFSet.pair (xs 0).1 τ ∈ ws ∧
              ForcesMem Pξ leξ u (ZFSet.checkName (∅ : ZFSet.{u}) γ) τ := by
  let htr := hM.isTransitiveClass
  have hStageDef : ModelDef M 5 fun ys ↦
      IsStageAt F (ys 0).1 (ys 1).1 (ys 2).1 (ys 3).1 (ys 4).1 :=
    (uDef_isStageAt.toModelDef htr).fix ⟨F, hFM⟩
  -- Indices under 10 quantifiers (0..9) + 2 free (10 = ξ, 11 = z):
  -- 9 = Pξ, 8 = leξ, 7 = Qξ, 6 = leDotξ, 5 = γ, 4 = c, 3 = u, 2 = s, 1 = ws, 0 = wres,
  -- inner 0 = τ (shifting all by +1).
  refine ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨Pξ, leξ, Qξ, leDotξ, hst, γ, hγ, u, hu, hz, s, hs, ws, hsw, hule, τ, hξτ, hfm⟩
      have hstM : ZFSet.pair (ZFSet.pair Pξ leξ) (ZFSet.pair Qξ leDotξ) ∈ M :=
        pfa_pairR_mem htr (htr.mem_of_mem hFM hst)
      have hPξM : Pξ ∈ M := pfa_pairL_mem htr (pfa_pairL_mem htr hstM)
      have hleξM : leξ ∈ M := pfa_pairR_mem htr (pfa_pairL_mem htr hstM)
      have hQξM : Qξ ∈ M := pfa_pairL_mem htr (pfa_pairR_mem htr hstM)
      have hleDotξM : leDotξ ∈ M := pfa_pairR_mem htr (pfa_pairR_mem htr hstM)
      have hγM : γ ∈ M := htr.mem_of_mem hQξM hγ
      have hcM : ZFSet.checkName ∅ γ ∈ M :=
        hM.pfa_check_mem hM.isRudimentaryClosed.empty_mem hγM
      have huM : u ∈ M := htr.mem_of_mem hPξM hu
      have hsM : s ∈ M := htr.mem_of_mem hAM hs
      have hwsM : ws ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hwM hsw)
      have hwresM : ZFSet.zfRestrict ws (xs 0).1 ∈ M := hM.zfRestrict_mem hwsM (xs 0).2
      have hτM : τ ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hwsM hξτ)
      exact ⟨⟨Pξ, hPξM⟩, ⟨leξ, hleξM⟩, ⟨Qξ, hQξM⟩, ⟨leDotξ, hleDotξM⟩, hst,
        ⟨γ, hγM⟩, hγ, ⟨ZFSet.checkName ∅ γ, hcM⟩, (hM.hasCheckName_iff_eq hγM).mpr rfl,
        ⟨u, huM⟩, hu, hz, ⟨s, hsM⟩, hs, ⟨ws, hwsM⟩, hsw,
        ⟨ZFSet.zfRestrict ws (xs 0).1, hwresM⟩, rfl, hule, ⟨τ, hτM⟩, hξτ, hfm⟩
    · rintro ⟨Pξ, leξ, Qξ, leDotξ, hst, γ, hγ, c, hc, u, hu, hz, s, hs, ws, hsw, wres, hwres,
        hule, τ, hξτ, hfm⟩
      have hcEq : c.1 = ZFSet.checkName ∅ γ.1 := (hM.hasCheckName_iff_eq γ.2).mp hc
      rw [hcEq] at hz hfm
      exact ⟨Pξ.1, leξ.1, Qξ.1, leDotξ.1, hst, γ.1, hγ, u.1, hu, hz, s.1, hs, ws.1, hsw,
        hwres ▸ hule, τ.1, hξτ, hfm⟩) <|
    ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
      (hStageDef.relabel ![4, 3, 2, 1, 0]).and <|
      ModelDef.ex <| (ModelDef.of_mem 0 2).and <|
      ModelDef.ex <| ((uDef_hasCheckName.toModelDef htr).relabel ![1, 0]).and <|
      ModelDef.ex <| (ModelDef.of_mem 0 6).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 8]).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨w, hwM⟩ 1 0).and <|
      ModelDef.ex <| ((uDef_isRestrict.toModelDef htr).relabel ![1, 10, 0]).and <|
      ((uDef_pairMem.toModelDef htr).relabel ![3, 0, 8]).and <|
      ModelDef.ex <| ((uDef_pairMem.toModelDef htr).relabel ![11, 0, 2]).and <|
        ((uDef_forcesMem.toModelDef hM).relabel ![10, 9, 4, 5, 0])

private theorem IsClassCSIter.iterMixCoord_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F A w ξ : ZFSet.{u}} (hFM : F ∈ M) (hAM : A ∈ M) (hwM : w ∈ M)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hξ : ξ ∈ insert κSet κSet) :
    iterMixCoord F A w ξ ∈ M := by
  let htr := hM.isTransitiveClass
  have hξM : ξ ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hξ)
  obtain ⟨hPξM, _, hQξM, _⟩ := hF.stage_mem hξ
  have hstξ : IsStageAt F ξ (csPoset F ξ) (csLe F ξ) (csStageQ F ξ) (csStageLe F ξ) :=
    hF.isStageAt_self hξ
  have hEq : iterMixCoord F A w ξ =
      (ordNameBase (csPoset F ξ) (csStageQ F ξ)).sep fun z ↦
        ∃ Pξ leξ Qξ leDotξ,
          IsStageAt F ξ Pξ leξ Qξ leDotξ ∧
          ∃ γ ∈ Qξ, ∃ u ∈ Pξ,
            z = ZFSet.pair (ZFSet.checkName ∅ γ) u ∧
            ∃ s ∈ A, ∃ ws, ZFSet.pair s ws ∈ w ∧
              ZFSet.pair u (ZFSet.zfRestrict ws ξ) ∈ leξ ∧
              ∃ τ, ZFSet.pair ξ τ ∈ ws ∧
                ForcesMem Pξ leξ u (ZFSet.checkName ∅ γ) τ := by
    ext z
    rw [iterMixCoord, ZFSet.mem_sep, ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, _, _, _, hstξ, h⟩, ?_⟩
    rintro ⟨Pξ, leξ, Qξ, leDotξ, hst, h⟩
    have h1 := csPoset_of_isStageAt hF.1 hst
    have h2 := csLe_of_isStageAt hF.1 hst
    have h3 := csStageQ_of_isStageAt hF.1 hst
    have h4 := csStageLe_of_isStageAt hF.1 hst
    subst h1; subst h2; subst h3; subst h4; exact h
  rw [hEq]
  exact ((mDef_iterMixCoordElem hM hFM hAM hwM).fix ⟨ξ, hξM⟩).sep_mem
    htr hM.satisfiesComprehension (hM.ordNameBase_mem hPξM hQξM)

private theorem iterMixCoord_forcesEq_of_pair {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β A w ξ s ws τ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hξβ : ξ ∈ β) (hαξ : α ⊆ ξ)
    (hAanti : IsModelAntichain (csPoset F α) (csLe F α) A)
    (hwFunc : ZFSet.IsFunc A (csPoset F β) w) (hwRes : ∀ s' ∈ A, ∀ ws', ZFSet.pair s' ws' ∈ w →
      ZFSet.zfRestrict ws' α = s')
    (hsA : s ∈ A) (hsw : ZFSet.pair s ws ∈ w) (hξτ : ZFSet.pair ξ τ ∈ ws) :
    ForcesEq (csPoset F ξ) (csLe F ξ) (ZFSet.zfRestrict ws ξ) (iterMixCoord F A w ξ) τ := by
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ hξβ
  have hPξ := (hPos ξ hξA).1
  have hwsP : ws ∈ csPoset F β := (ZFSet.pair_mem_prod.mp (hwFunc.1 hsw)).2
  have hwsResP : ZFSet.zfRestrict ws ξ ∈ csPoset F ξ :=
    hF.zfRestrict_mem_csPoset hM hFM hκOrd hξA hβ hwsP
  obtain ⟨_, hwspf, _, _, hwscoord⟩ := (hF.mem_csPoset_iff hM hFM hκOrd hβ).mp hwsP
  have hτSpace : τ ∈ ordNameSpace M (csPoset F ξ) (csStageQ F ξ) := (hwscoord ξ τ hξτ).2.1
  refine ⟨forcesSub_iff.mpr ⟨hwsResP, fun π u hπu hu q hq hqw hqu ↦ ?_⟩,
    forcesSub_iff.mpr ⟨hwsResP, fun π v hπv hv q hq hqw hqv ↦ ?_⟩⟩
  · obtain ⟨γ, hγQ, u', _, hEq, s', hs'A, ws', hs'w, hu'w', τ', hξτ', hfm⟩ :=
      mem_iterMixCoord_iff.mp hπu
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hqw' : ZFSet.pair q (ZFSet.zfRestrict ws' ξ) ∈ csLe F ξ :=
      hPξ.2.2.2.1 q hq u hu _ (hF.zfRestrict_mem_csPoset hM hFM hκOrd hξA hβ
        (ZFSet.pair_mem_prod.mp (hwFunc.1 hs'w)).2) hqu hu'w'
    have hqαs : ZFSet.pair (ZFSet.zfRestrict q α) s ∈ csLe F α := by
      have h1 := hF.zfRestrict_pair_mem_csLe hM hFM hκOrd hα hξA hqw
      rw [zfRestrict_zfRestrict hαξ, hwRes s hsA ws hsw] at h1
      exact h1
    have hqαs' : ZFSet.pair (ZFSet.zfRestrict q α) s' ∈ csLe F α := by
      have h1 := hF.zfRestrict_pair_mem_csLe hM hFM hκOrd hα hξA hqw'
      rw [zfRestrict_zfRestrict hαξ, hwRes s' hs'A ws' hs'w] at h1
      exact h1
    have hsEq : s' = s := by
      by_contra hne
      exact hAanti.2 s' hs'A s hsA hne ⟨hAanti.1 hs'A, hAanti.1 hsA, ZFSet.zfRestrict q α,
        hF.zfRestrict_mem_csPoset hM hFM hκOrd hα hξA hq, hqαs', hqαs⟩
    have hwsEq : ws' = ws := hwFunc.isZFPartialFunc.2 s ws' ws (hsEq ▸ hs'w) hsw
    have hτEq : τ' = τ := hwspf.2 ξ τ' τ (hwsEq ▸ hξτ') hξτ
    have hqfm : ForcesMem (csPoset F ξ) (csLe F ξ) q (ZFSet.checkName ∅ γ) τ :=
      ForcesMem.mono hPξ hq hqu (hτEq ▸ hfm)
    obtain ⟨r, hr, hrq, π', s₀, hπ's₀, hs₀, hrs₀, hEqπ⟩ :=
      (forcesMem_iff.mp hqfm).2 q hq (hPξ.2.2.1 q hq)
    exact ⟨r, hr, hrq, π', s₀, hπ's₀, hs₀, hrs₀, hEqπ⟩
  · obtain ⟨γ, hγQ, _, _, hEq⟩ :=
      mem_ordNameBase_iff.mp ((mem_ordNameSpace_iff.mp hτSpace).1 hπv)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hqfm : ForcesMem (csPoset F ξ) (csLe F ξ) q (ZFSet.checkName ∅ γ) τ :=
      forcesMem_of_pair_mem hPξ hq hv hqv hπv
    have hmem : ZFSet.pair (ZFSet.checkName ∅ γ) q ∈ iterMixCoord F A w ξ :=
      mem_iterMixCoord_iff.mpr
        ⟨γ, hγQ, q, hq, rfl, s, hsA, ws, hsw, hqw, τ, hξτ, hqfm⟩
    exact ⟨q, hq, hPξ.2.2.1 q hq, ZFSet.checkName ∅ γ, q, hmem, hq, hPξ.2.2.1 q hq,
      forcesEq_refl hPξ hq⟩

private theorem iterMixCoord_forcesEq_empty {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F β A w ξ r : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hβ : β ∈ insert κSet κSet) (hξβ : ξ ∈ β)
    (hwFunc : ZFSet.IsFunc A (csPoset F β) w)
    (hr : r ∈ csPoset F ξ)
    (hno : ∀ s ∈ A, ∀ ws, ZFSet.pair s ws ∈ w →
      IsModelCompat (csPoset F ξ) (csLe F ξ) r (ZFSet.zfRestrict ws ξ) →
      ξ ∉ ZFSet.pfaDm ws) :
    ForcesEq (csPoset F ξ) (csLe F ξ) r (iterMixCoord F A w ξ) ∅ := by
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ hξβ
  have hPξ := (hPos ξ hξA).1
  refine ⟨forcesSub_iff.mpr ⟨hr, fun π u hπu hu q hq hqr hqu ↦ ?_⟩,
    forcesSub_iff.mpr ⟨hr, fun π s hπs ↦ (ZFSet.notMem_empty _ hπs).elim⟩⟩
  obtain ⟨_, _, u', _, hEq, s, hsA, ws, hsw, hu'w, τ, hξτ, _⟩ := mem_iterMixCoord_iff.mp hπu
  obtain ⟨_, rfl⟩ := ZFSet.pair_injective hEq
  have hwsResP : ZFSet.zfRestrict ws ξ ∈ csPoset F ξ :=
    hF.zfRestrict_mem_csPoset hM hFM hκOrd hξA hβ (ZFSet.pair_mem_prod.mp (hwFunc.1 hsw)).2
  have hqw : ZFSet.pair q (ZFSet.zfRestrict ws ξ) ∈ csLe F ξ :=
    hPξ.2.2.2.1 q hq u hu _ hwsResP hqu hu'w
  exact (hno s hsA ws hsw ⟨hr, hwsResP, q, hq, hqr, hqw⟩
    (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hξτ⟩)).elim

private theorem iterMixCoord_forcesMem_checkName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β A w ξ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hξβ : ξ ∈ β) (hαξ : α ⊆ ξ)
    (hAanti : IsModelAntichain (csPoset F α) (csLe F α) A)
    (hwFunc : ZFSet.IsFunc A (csPoset F β) w)
    (hwRes : ∀ s ∈ A, ∀ ws, ZFSet.pair s ws ∈ w → ZFSet.zfRestrict ws α = s) :
    ForcesMem (csPoset F ξ) (csLe F ξ) ∅ (iterMixCoord F A w ξ)
      (ZFSet.checkName ∅ (csStageQ F ξ)) := by
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ hξβ
  obtain ⟨hPξ, hQξ⟩ := hPos ξ hξA
  have hcheck0 : ZFSet.checkName (∅ : ZFSet.{u}) ∅ = ∅ := by
    ext z; simp [ZFSet.pfa_mem_check_iff]
  refine forcesMem_of_dense hPξ hPξ.1 fun r hr _ ↦ ?_
  by_cases hex : ∃ s ∈ A, ∃ ws, ZFSet.pair s ws ∈ w ∧
      IsModelCompat (csPoset F ξ) (csLe F ξ) r (ZFSet.zfRestrict ws ξ) ∧
      ξ ∈ ZFSet.pfaDm ws
  · obtain ⟨s, hsA, ws, hsw, ⟨_, _, u, hu, hur, huw⟩, hξdom⟩ := hex
    obtain ⟨τ, hξτ⟩ := ZFSet.pfa_mem_dom_i.mp hξdom
    have hEq := ForcesEq.mono hPξ hu huw
      (iterMixCoord_forcesEq_of_pair hM hFM hκOrd hF hPos hα hβ hξβ hαξ hAanti hwFunc hwRes
        hsA hsw hξτ)
    have hwsP : ws ∈ csPoset F β := (ZFSet.pair_mem_prod.mp (hwFunc.1 hsw)).2
    have hτQ := ForcesMem.mono hPξ hu (hPξ.2.2.2.2 u hu)
      (((hF.mem_csPoset_iff hM hFM hκOrd hβ).mp hwsP).2.2.2.2 ξ τ hξτ).2.2
    exact ⟨u, hu, hur, ForcesMem.congr_left hPξ hEq.symm hτQ⟩
  · have hno : ∀ s ∈ A, ∀ ws, ZFSet.pair s ws ∈ w →
        IsModelCompat (csPoset F ξ) (csLe F ξ) r (ZFSet.zfRestrict ws ξ) →
        ξ ∉ ZFSet.pfaDm ws := fun s hsA ws hsw hc hdom ↦ hex ⟨s, hsA, ws, hsw, hc, hdom⟩
    have hEq := iterMixCoord_forcesEq_empty hM hFM hκOrd hF hPos hβ hξβ hwFunc hr hno
    have h0Q : ForcesMem (csPoset F ξ) (csLe F ξ) r ∅ (ZFSet.checkName ∅ (csStageQ F ξ)) := by
      have h := (forcesMem_checkName_iff hPξ hr).mpr hQξ.1
      rw [hcheck0] at h; exact h
    exact ⟨r, hr, hPξ.2.2.1 r hr, ForcesMem.congr_left hPξ hEq.symm h0Q⟩

/-- **Coordinatewise Iteration Mixing Lemma**: given an antichain `A` below `q₀ ∈ P_α`, a
countable support `S ⊆ β \ α`, and a function `w : A → P_β` with `zfRestrict (w s) α = s` and
`pfaDm (w s) \ α ⊆ S`, builds a mixed condition `q ∈ P_β` extending `q₀` with support inside
`pfaDm q₀ ∪ S` and canonical extensions `w'(s) ≤ w(s), q` such that every `r ≤ q` with
`zfRestrict r α ≤ s` automatically extends both `w(s)` and `w'(s)`. -/
theorem IsClassCSIter.exists_iterMix {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β q₀ S A w : ZFSet.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hQOrd : ∀ γ ∈ insert κSet κSet, (csStageQ F γ).IsOrdinal)
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hαβ : α ⊆ β)
    (hq₀ : q₀ ∈ csPoset F α) (hScnt : M.IsModelCountable S)
    (hSsub : ∀ ξ ∈ S, ξ ∈ β ∧ ξ ∉ α)
    (hAM : A ∈ M) (hAanti : IsModelAntichain (csPoset F α) (csLe F α) A)
    (hAq₀ : ∀ s ∈ A, ZFSet.pair s q₀ ∈ csLe F α)
    (hwM : w ∈ M) (hwFunc : ZFSet.IsFunc A (csPoset F β) w)
    (hwRes : ∀ s ∈ A, ZFSet.zfRestrict (ZFSet.zfApp w s) α = s)
    (hwDom : ∀ s ∈ A, ∀ ξ ∈ ZFSet.pfaDm (ZFSet.zfApp w s), ξ ∉ α → ξ ∈ S) :
    ∃ q ∈ csPoset F β,
      ZFSet.zfRestrict q α = q₀ ∧
      (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ S) ∧
      (∀ s ∈ A, ∃ w' ∈ csPoset F β,
        ZFSet.zfRestrict w' α = s ∧
        (∀ ξ ∈ ZFSet.pfaDm w', ξ ∉ α → ξ ∈ S) ∧
        ZFSet.pair w' (ZFSet.zfApp w s) ∈ csLe F β ∧
        ZFSet.pair w' q ∈ csLe F β ∧
        ∀ r ∈ csPoset F β, ZFSet.pair r q ∈ csLe F β →
          ZFSet.pair (ZFSet.zfRestrict r α) s ∈ csLe F α →
          ZFSet.pair r (ZFSet.zfApp w s) ∈ csLe F β ∧ ZFSet.pair r w' ∈ csLe F β) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hAord : (insert κSet κSet).IsOrdinal := by
    rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  have hαOrd : α.IsOrdinal := hAord.mem hα
  have hαsubξ : ∀ ξ ∈ S, α ⊆ ξ := fun ξ hξS ↦ by
    have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub ξ hξS).1
    have hξOrd : ξ.IsOrdinal := hAord.mem hξA
    rcases lt_trichotomy α.rank ξ.rank with h1 | h2 | h3
    · have hαξ : α ∈ ξ := by
        rw [← hαOrd.toZFSet_rank_eq, ← hξOrd.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h1
      exact fun _ hz ↦ hξOrd.isTransitive α hαξ hz
    · have hEq : α = ξ := by
        rw [← hαOrd.toZFSet_rank_eq, ← hξOrd.toZFSet_rank_eq, h2]
      rw [hEq]
    · have hξα : ξ ∈ α := by
        rw [← hαOrd.toZFSet_rank_eq, ← hξOrd.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h3
      exact ((hSsub ξ hξS).2 hξα).elim
  have hwRes' : ∀ s ∈ A, ∀ ws, ZFSet.pair s ws ∈ w → ZFSet.zfRestrict ws α = s :=
    fun s hsA ws hsw ↦ by
      rw [← ZFSet.zfApp_eq_of_pair_mem hwFunc.isZFPartialFunc hsw]
      exact hwRes s hsA
  -- Construct `qTail = { ⟨ξ, iterMixCoord F A w ξ⟩ | ξ ∈ S } ∈ M` via Replacement.
  have hElemDef := mDef_iterMixCoordElem hzf hFM hAM hwM
  have hCoordDef : ModelDef M 2 fun xs ↦ (xs 0).1 ∈ S ∧ (xs 1).1 = iterMixCoord F A w (xs 0).1 := by
    refine ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun hξS ↦ ?_
      have hξA : (xs 0).1 ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub _ hξS).1
      have hstξ := hF.isStageAt_self hξA
      constructor
      · intro hEq z
        rw [hEq, mem_iterMixCoord_iff]
        refine ⟨fun h ↦ ⟨_, _, _, _, hstξ, h⟩, ?_⟩
        rintro ⟨Pξ, leξ, Qξ, leDotξ, hst, h⟩
        rw [← csPoset_of_isStageAt hF.1 hst, ← csLe_of_isStageAt hF.1 hst,
          ← csStageQ_of_isStageAt hF.1 hst] at h
        exact h
      · intro hiff
        refine ZFSet.ext fun z ↦ ?_
        rw [mem_iterMixCoord_iff]
        constructor
        · intro hz
          obtain ⟨Pξ, leξ, Qξ, leDotξ, hst, h⟩ := (hiff ⟨z, htr.mem_of_mem (xs 1).2 hz⟩).mp hz
          rw [← csPoset_of_isStageAt hF.1 hst, ← csLe_of_isStageAt hF.1 hst,
            ← csStageQ_of_isStageAt hF.1 hst] at h
          exact h
        · intro h
          have hzM : z ∈ M := htr.mem_of_mem (hF.iterMixCoord_mem hzf hFM hAM hwM hξA)
            (mem_iterMixCoord_iff.mpr h)
          exact (hiff ⟨z, hzM⟩).mpr ⟨_, _, _, _, hstξ, h⟩) <|
      (ModelDef.of_mem_const 0 ⟨S, hScnt.1⟩).and <|
        ModelDef.all <| (ModelDef.of_mem 0 2).iff (hElemDef.relabel ![1, 0])
  let Rpair : M → M → Prop := fun x y ↦
    x.1 ∈ S ∧ y.1 = ZFSet.pair x.1 (iterMixCoord F A w x.1)
  have hPairDef : ModelDef M 2 fun xs ↦ Rpair (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Rpair, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨hξS, hEq⟩
        have hξA : (xs 0).1 ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub _ hξS).1
        exact ⟨⟨iterMixCoord F A w (xs 0).1, hF.iterMixCoord_mem hzf hFM hAM hwM hξA⟩,
          ⟨hξS, rfl⟩, hEq⟩
      · rintro ⟨σ, ⟨hξS, hσEq⟩, hEq⟩
        exact ⟨hξS, hσEq ▸ hEq⟩) <|
      ModelDef.ex <| (hCoordDef.relabel ![1, 0]).and
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])
  obtain ⟨qTail, hqTailM, hqTailSpec⟩ :=
    hPairDef.replacement hzf.satisfiesReplacement hScnt.1 fun x hxS ↦ by
      have hξA : x.1 ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub x.1 hxS).1
      have hσM := hF.iterMixCoord_mem hzf hFM hAM hwM hξA
      exact ⟨⟨ZFSet.pair x.1 (iterMixCoord F A w x.1), hrud.pair_mem x.2 hσM⟩,
        ⟨hxS, rfl⟩, fun y hy ↦ Subtype.ext hy.2⟩
  have hqTailMem : ∀ z, z ∈ qTail ↔ ∃ ξ ∈ S, z = ZFSet.pair ξ (iterMixCoord F A w ξ) := fun z ↦ by
    constructor
    · intro hz
      obtain ⟨_, x, hxS, _, hEq⟩ := (hqTailSpec z).mp hz
      exact ⟨x.1, hxS, hEq⟩
    · rintro ⟨ξ, hξS, rfl⟩
      have hξM := htr.mem_of_mem hScnt.1 hξS
      have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub ξ hξS).1
      have hσM := hF.iterMixCoord_mem hzf hFM hAM hwM hξA
      exact (hqTailSpec _).mpr ⟨hrud.pair_mem hξM hσM, ⟨ξ, hξM⟩, hξS, hξS, rfl⟩
  let q := q₀ ∪ qTail
  obtain ⟨hq₀M, hq₀pf, hq₀dom, hq₀cnt, hq₀coord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hq₀
  have hqpf : ZFSet.IsZFPartialFunc q := by
    refine ⟨fun z hz ↦ ?_, fun x y₁ y₂ h1 h2 ↦ ?_⟩
    · rcases ZFSet.mem_union.mp hz with h | h
      · exact hq₀pf.1 z h
      · obtain ⟨ξ, _, rfl⟩ := (hqTailMem z).mp h
        exact ⟨ξ, iterMixCoord F A w ξ, rfl⟩
    · rcases ZFSet.mem_union.mp h1 with h1 | h1 <;> rcases ZFSet.mem_union.mp h2 with h2 | h2
      · exact hq₀pf.2 x y₁ y₂ h1 h2
      · obtain ⟨ξ, hξS, hEq⟩ := (hqTailMem _).mp h2
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
        exact ((hSsub x hξS).2 (hq₀dom (ZFSet.pfa_mem_dom_i.mpr ⟨y₁, h1⟩))).elim
      · obtain ⟨ξ, hξS, hEq⟩ := (hqTailMem _).mp h1
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
        exact ((hSsub x hξS).2 (hq₀dom (ZFSet.pfa_mem_dom_i.mpr ⟨y₂, h2⟩))).elim
      · obtain ⟨ξ₁, _, hEq1⟩ := (hqTailMem _).mp h1
        obtain ⟨ξ₂, _, hEq2⟩ := (hqTailMem _).mp h2
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq2
        rfl
  have hqdomEq : ZFSet.pfaDm q = ZFSet.pfaDm q₀ ∪ S := by
    ext ξ
    simp only [ZFSet.pfa_mem_dom_i, ZFSet.mem_union, q]
    constructor
    · rintro ⟨σ, h | h⟩
      · exact .inl ⟨σ, h⟩
      · obtain ⟨ξ', hξ'S, hEq⟩ := (hqTailMem _).mp h
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
        exact .inr hξ'S
    · rintro (⟨σ, h⟩ | hξS)
      · exact ⟨σ, .inl h⟩
      · exact ⟨iterMixCoord F A w ξ, .inr ((hqTailMem _).mpr ⟨ξ, hξS, rfl⟩)⟩
  have hqP : q ∈ csPoset F β := by
    refine (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mpr
      ⟨hrud.union_mem hq₀M hqTailM, hqpf, fun ξ hξ ↦ ?_,
       hqdomEq ▸ hM.pfa_countable_union hq₀cnt hScnt, fun ξ σ hξσ ↦ ?_⟩
    · rw [hqdomEq] at hξ
      rcases ZFSet.mem_union.mp hξ with h | h
      · exact hαβ (hq₀dom h)
      · exact (hSsub ξ h).1
    · rcases ZFSet.mem_union.mp hξσ with h | h
      · exact ⟨hαβ (hq₀coord ξ σ h).1, (hq₀coord ξ σ h).2⟩
      · obtain ⟨ξ', hξ'S, hEq⟩ := (hqTailMem _).mp h
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub ξ hξ'S).1
        refine ⟨(hSsub ξ hξ'S).1, mem_ordNameSpace_iff.mpr
          ⟨ZFSet.sep_subset, hF.iterMixCoord_mem hzf hFM hAM hwM hξA⟩,
          iterMixCoord_forcesMem_checkName hzf hFM hκOrd hF hPos hα hβ (hSsub ξ hξ'S).1
            (hαsubξ ξ hξ'S) hAanti hwFunc hwRes'⟩
  have hqRes : ZFSet.zfRestrict q α = q₀ := by
    ext z
    rw [ZFSet.mem_zfRestrict_iff]
    constructor
    · rintro ⟨hzq, ξ, hξα, σ, rfl⟩
      rcases ZFSet.mem_union.mp hzq with h | h
      · exact h
      · obtain ⟨ξ', hξ'S, hEq⟩ := (hqTailMem _).mp h
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
        exact ((hSsub ξ hξ'S).2 hξα).elim
    · intro hz
      obtain ⟨ξ, σ, rfl⟩ := hq₀pf.1 z hz
      exact ⟨ZFSet.mem_union.mpr (.inl hz), ξ, hq₀dom (ZFSet.pfa_mem_dom_i.mpr ⟨σ, hz⟩), σ, rfl⟩
  have hqDomSub : ∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ S := fun ξ hξ hξα ↦ by
    rw [hqdomEq] at hξ
    rcases ZFSet.mem_union.mp hξ with h | h
    · exact (hξα (hq₀dom h)).elim
    · exact h
  have hcheck0 : ZFSet.checkName (∅ : ZFSet.{u}) ∅ = ∅ := by
    ext z; simp [ZFSet.pfa_mem_check_iff]
  refine ⟨q, hqP, hqRes, hqDomSub, fun s hsA ↦ ?_⟩
  let ws := ZFSet.zfApp w s
  obtain ⟨ws₀, hsw₀, _⟩ := hwFunc.2 s hsA
  have hwsEq : ws = ws₀ := ZFSet.zfApp_eq_of_pair_mem hwFunc.isZFPartialFunc hsw₀
  have hsw : ZFSet.pair s ws ∈ w := hwsEq ▸ hsw₀
  have hwsP : ws ∈ csPoset F β := (ZFSet.pair_mem_prod.mp (hwFunc.1 hsw)).2
  obtain ⟨hwsM, hwspf, hwsdom, hwscnt, hwscoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hwsP
  let pad := (S \ ZFSet.pfaDm ws).prod {∅}
  have hpadM : pad ∈ M :=
    hrud.prod_mem (hrud.sdiff_mem hScnt.1 (hzf.zfDom_mem hwsM)) (hrud.singleton_mem hrud.empty_mem)
  let w' := ws ∪ pad
  have hw'pf : ZFSet.IsZFPartialFunc w' := by
    refine ⟨fun z hz ↦ ?_, fun x y₁ y₂ h1 h2 ↦ ?_⟩
    · rcases ZFSet.mem_union.mp hz with h | h
      · exact hwspf.1 z h
      · obtain ⟨ξ, _, b, _, rfl⟩ := ZFSet.mem_prod.mp h
        exact ⟨ξ, b, rfl⟩
    · rcases ZFSet.mem_union.mp h1 with h1 | h1 <;> rcases ZFSet.mem_union.mp h2 with h2 | h2
      · exact hwspf.2 x y₁ y₂ h1 h2
      · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp h2).1).2
          (ZFSet.pfa_mem_dom_i.mpr ⟨y₁, h1⟩)).elim
      · exact ((ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp h1).1).2
          (ZFSet.pfa_mem_dom_i.mpr ⟨y₂, h2⟩)).elim
      · exact (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp h1).2).trans
          (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp h2).2).symm
  have hw'domEq : ZFSet.pfaDm w' = ZFSet.pfaDm ws ∪ S := by
    ext ξ
    simp only [ZFSet.pfa_mem_dom_i, ZFSet.mem_union, w', pad]
    constructor
    · rintro ⟨σ, h | h⟩
      · exact .inl ⟨σ, h⟩
      · exact .inr (ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp h).1).1
    · rintro (⟨σ, h⟩ | hξS)
      · exact ⟨σ, .inl h⟩
      · by_cases hdom : ξ ∈ ZFSet.pfaDm ws
        · obtain ⟨σ, h⟩ := ZFSet.pfa_mem_dom_i.mp hdom
          exact ⟨σ, .inl h⟩
        · exact ⟨∅, .inr (ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.mem_sdiff.mpr ⟨hξS, hdom⟩, ZFSet.mem_singleton.mpr rfl⟩)⟩
  have hw'P : w' ∈ csPoset F β := by
    refine (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mpr
      ⟨hrud.union_mem hwsM hpadM, hw'pf, fun ξ hξ ↦ ?_,
       hw'domEq ▸ hM.pfa_countable_union hwscnt hScnt, fun ξ σ hξσ ↦ ?_⟩
    · rw [hw'domEq] at hξ
      rcases ZFSet.mem_union.mp hξ with h | h
      · exact hwsdom h
      · exact (hSsub ξ h).1
    · rcases ZFSet.mem_union.mp hξσ with h | h
      · exact hwscoord ξ σ h
      · obtain ⟨hξsd, hσ0⟩ := ZFSet.pair_mem_prod.mp h
        have hξS := (ZFSet.mem_sdiff.mp hξsd).1
        have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub ξ hξS).1
        rw [ZFSet.mem_singleton.mp hσ0]
        obtain ⟨hPξ, hQξ⟩ := hPos ξ hξA
        refine ⟨(hSsub ξ hξS).1, ?_, ?_⟩
        · have hcn := checkName_mem_ordNameSpace hzf hPξ.1 (hQOrd ξ hξA)
            (hF.stage_mem hξA).2.2.1 hQξ.1
          rw [hcheck0] at hcn; exact hcn
        · have hf0 := (forcesMem_checkName_iff hPξ hPξ.1).mpr hQξ.1
          rw [hcheck0] at hf0; exact hf0
  have hw'Res : ZFSet.zfRestrict w' α = s := by
    rw [← hwRes s hsA]
    ext z
    simp only [ZFSet.mem_zfRestrict_iff, ZFSet.mem_union, w', pad]
    constructor
    · rintro ⟨h | h, ξ, hξα, σ, rfl⟩
      · exact ⟨h, ξ, hξα, σ, rfl⟩
      · exact ((hSsub ξ (ZFSet.mem_sdiff.mp (ZFSet.pair_mem_prod.mp h).1).1).2 hξα).elim
    · rintro ⟨h, ξ, hξα, σ, rfl⟩
      exact ⟨.inl h, ξ, hξα, σ, rfl⟩
  have hw'DomSub : ∀ ξ ∈ ZFSet.pfaDm w', ξ ∉ α → ξ ∈ S := fun ξ hξ hξα ↦ by
    rw [hw'domEq] at hξ
    rcases ZFSet.mem_union.mp hξ with h | h
    · exact hwDom s hsA ξ h hξα
    · exact h
  have hw'LeWs : ZFSet.pair w' ws ∈ csLe F β :=
    hF.pair_mem_csLe_of_subset hzf hFM hκOrd hPos hβ hw'P hwsP
      (fun _ h ↦ ZFSet.mem_union.mpr (.inl h))
  have hw'LeQ : ZFSet.pair w' q ∈ csLe F β := by
    refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mpr ⟨hw'P, hqP, fun ξ σ hξσ ↦ ?_⟩
    rcases ZFSet.mem_union.mp hξσ with h | h
    · obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hα).mp (hAq₀ s hsA)
      obtain ⟨τ, hξs, hfor⟩ := hord ξ σ h
      have hξα : ξ ∈ α := (hq₀coord ξ σ h).1
      have hξsubα : ξ ⊆ α := fun _ hz ↦ hαOrd.isTransitive ξ hξα hz
      have hξw' : ZFSet.pair ξ τ ∈ w' := (ZFSet.pair_mem_zfRestrict_iff.mp (hw'Res ▸ hξs)).1
      refine ⟨τ, hξw', ?_⟩
      rw [← zfRestrict_zfRestrict hξsubα, hw'Res]
      exact hfor
    · obtain ⟨ξ', hξ'S, hEq⟩ := (hqTailMem _).mp h
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub ξ hξ'S).1
      obtain ⟨hPξ, hQξ⟩ := hPos ξ hξA
      have hw'ResP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hξA hβ hw'P
      have hw'ResLe := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hξA hβ hw'LeWs
      by_cases hdom : ξ ∈ ZFSet.pfaDm ws
      · obtain ⟨τ, hξτ⟩ := ZFSet.pfa_mem_dom_i.mp hdom
        have hEq := ForcesEq.mono hPξ hw'ResP hw'ResLe
          (iterMixCoord_forcesEq_of_pair hzf hFM hκOrd hF hPos hα hβ (hSsub ξ hξ'S).1
            (hαsubξ ξ hξ'S) hAanti hwFunc hwRes' hsA hsw hξτ)
        have hτQ := ForcesMem.mono hPξ hw'ResP (hPξ.2.2.2.2 _ hw'ResP) (hwscoord ξ τ hξτ).2.2
        exact ⟨τ, ZFSet.mem_union.mpr (.inl hξτ),
          ForcesMem.congr_left hPξ (forcesEq_pairName hPξ (forcesEq_refl hPξ hw'ResP) hEq.symm)
            (hQξ.forcesMem_refl hPξ hτQ)⟩
      · have hξ0 : ZFSet.pair ξ ∅ ∈ w' := ZFSet.mem_union.mpr
          (.inr (ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.mem_sdiff.mpr ⟨hξ'S, hdom⟩, ZFSet.mem_singleton.mpr rfl⟩))
        have hno : ∀ s' ∈ A, ∀ ws', ZFSet.pair s' ws' ∈ w →
            IsModelCompat (csPoset F ξ) (csLe F ξ) (ZFSet.zfRestrict ws ξ)
              (ZFSet.zfRestrict ws' ξ) → ξ ∉ ZFSet.pfaDm ws' := by
          intro s' hs'A ws' hs'w ⟨_, _, u, hu, huw, huw'⟩
          have huαs : ZFSet.pair (ZFSet.zfRestrict u α) s ∈ csLe F α := by
            have h1 := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hα hξA huw
            rw [zfRestrict_zfRestrict (hαsubξ ξ hξ'S), hwRes' s hsA ws hsw] at h1
            exact h1
          have huαs' : ZFSet.pair (ZFSet.zfRestrict u α) s' ∈ csLe F α := by
            have h1 := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hα hξA huw'
            rw [zfRestrict_zfRestrict (hαsubξ ξ hξ'S), hwRes' s' hs'A ws' hs'w] at h1
            exact h1
          have hsEq : s' = s := by
            by_contra hne
            exact hAanti.2 s' hs'A s hsA hne ⟨hAanti.1 hs'A, hAanti.1 hsA, ZFSet.zfRestrict u α,
              hF.zfRestrict_mem_csPoset hzf hFM hκOrd hα hξA hu, huαs', huαs⟩
          have hws'Eq : ws' = ws := hwFunc.isZFPartialFunc.2 s ws' ws (hsEq ▸ hs'w) hsw
          exact hws'Eq ▸ hdom
        have hEq := ForcesEq.mono hPξ hw'ResP hw'ResLe
          (iterMixCoord_forcesEq_empty hzf hFM hκOrd hF hPos hβ (hSsub ξ hξ'S).1 hwFunc
            (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hξA hβ hwsP) hno)
        have h0Q : ForcesMem (csPoset F ξ) (csLe F ξ) (ZFSet.zfRestrict w' ξ) ∅
            (ZFSet.checkName ∅ (csStageQ F ξ)) := by
          have h := (forcesMem_checkName_iff hPξ hw'ResP).mpr hQξ.1
          rw [hcheck0] at h; exact h
        exact ⟨∅, hξ0,
          ForcesMem.congr_left hPξ (forcesEq_pairName hPξ (forcesEq_refl hPξ hw'ResP) hEq.symm)
            (hQξ.forcesMem_refl hPξ h0Q)⟩
  -- Refinement property: `r ≤ q ∧ r ↾ α ≤ s → r ≤ ws ∧ r ≤ w'`.
  refine ⟨w', hw'P, hw'Res, hw'DomSub, hw'LeWs, hw'LeQ, fun r hrP hrq hrαs ↦ ?_⟩
  have hSubLe : ∀ η, η ⊆ β → η ∈ insert κSet κSet →
      ZFSet.pair (ZFSet.zfRestrict r η) (ZFSet.zfRestrict ws η) ∈ csLe F η := by
    intro η
    induction η using ZFSet.inductionOn with
    | h η ih =>
      intro hηβ hηA
      have hrη := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hηA hβ hrP
      have hwsη := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hηA hβ hwsP
      have hrqη := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hηA hβ hrq
      refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hηA).mpr ⟨hrη, hwsη, fun ξ τ hξτ ↦ ?_⟩
      obtain ⟨hξτws, hξη⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hξτ
      have hξSubη : ξ ⊆ η := fun _ hz ↦ (hAord.mem hηA).isTransitive ξ hξη hz
      have hξβ : ξ ∈ β := hηβ hξη
      have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ hξβ
      by_cases hξα : ξ ∈ α
      · obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hα).mp hrαs
        have hξs : ZFSet.pair ξ τ ∈ s := by
          rw [← hwRes s hsA]; exact ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hξτws, hξα⟩
        obtain ⟨σ, hξrα, hfor⟩ := hord ξ τ hξs
        have hξsubα : ξ ⊆ α := fun _ hz ↦ hαOrd.isTransitive ξ hξα hz
        refine ⟨σ, ZFSet.pair_mem_zfRestrict_iff.mpr
          ⟨(ZFSet.pair_mem_zfRestrict_iff.mp hξrα).1, hξη⟩, ?_⟩
        rw [zfRestrict_zfRestrict hξSubη]
        rw [zfRestrict_zfRestrict hξsubα] at hfor
        exact hfor
      · have hξS : ξ ∈ S := hwDom s hsA ξ (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hξτws⟩) hξα
        have hξq : ZFSet.pair ξ (iterMixCoord F A w ξ) ∈ ZFSet.zfRestrict q η :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨ZFSet.mem_union.mpr (.inr ((hqTailMem _).mpr ⟨ξ, hξS, rfl⟩)), hξη⟩
        obtain ⟨_, _, hordq⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hηA).mp hrqη
        obtain ⟨σ, hξrη, hforq⟩ := hordq ξ (iterMixCoord F A w ξ) hξq
        have hrξLe : ZFSet.pair (ZFSet.zfRestrict r ξ) (ZFSet.zfRestrict ws ξ) ∈ csLe F ξ :=
          ih ξ hξη (fun _ hz ↦ hηβ (hξSubη hz)) hξA
        have hPξ := (hPos ξ hξA).1
        have hrξP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hξA hβ hrP
        have hEq := ForcesEq.mono hPξ hrξP hrξLe
          (iterMixCoord_forcesEq_of_pair hzf hFM hκOrd hF hPos hα hβ hξβ (hαsubξ ξ hξS)
            hAanti hwFunc hwRes' hsA hsw hξτws)
        rw [zfRestrict_zfRestrict hξSubη] at hforq
        refine ⟨σ, hξrη, ?_⟩
        rw [zfRestrict_zfRestrict hξSubη]
        exact ForcesMem.congr_left hPξ (forcesEq_pairName hPξ (forcesEq_refl hPξ hrξP) hEq) hforq
  have hrLeWs : ZFSet.pair r ws ∈ csLe F β := by
    obtain ⟨_, hrpf, hrdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hrP
    have h1 := hSubLe β (fun _ hz ↦ hz) hβ
    rw [zfRestrict_eq_self_of_zfDom_subset hrpf hrdom,
      zfRestrict_eq_self_of_zfDom_subset hwspf hwsdom] at h1
    exact h1
  refine ⟨hrLeWs, (hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mpr ⟨hrP, hw'P, fun ξ τ hξτ ↦ ?_⟩⟩
  rcases ZFSet.mem_union.mp hξτ with h | h
  · exact ((hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mp hrLeWs).2.2 ξ τ h
  · obtain ⟨hξsd, hτ0⟩ := ZFSet.pair_mem_prod.mp h
    have hξS := (ZFSet.mem_sdiff.mp hξsd).1
    have hξA : ξ ∈ insert κSet κSet := hAord.isTransitive β hβ (hSsub ξ hξS).1
    rw [ZFSet.mem_singleton.mp hτ0]
    obtain ⟨hPξ, hQξ⟩ := hPos ξ hξA
    have hξq : ZFSet.pair ξ (iterMixCoord F A w ξ) ∈ q :=
      ZFSet.mem_union.mpr (.inr ((hqTailMem _).mpr ⟨ξ, hξS, rfl⟩))
    obtain ⟨σ, hξr, _⟩ := ((hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mp hrq).2.2 ξ _ hξq
    have hrξP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hξA hβ hrP
    have hσQ := ForcesMem.mono hPξ hrξP (hPξ.2.2.2.2 _ hrξP)
      (((hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hrP).2.2.2.2 ξ σ hξr).2.2
    have htop := hQξ.forcesMem_top hPξ hσQ
    rw [hcheck0] at htop
    exact ⟨σ, hξr, htop⟩

/-- Genericity preservation under coordinatewise iteration mixing: if `A` is maximal below `q₀`
and every `w(s)` (`s ∈ A`) is `(X, P_β)`-generic, then `q` is `(X, P_β)`-generic. -/
theorem IsClassCSIter.isModelGenericCond_of_iterMix {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β q₀ q A w X : ZFSet.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hαβ : α ⊆ β)
    (hqRes : ZFSet.zfRestrict q α = q₀)
    (hAmax : ∀ r ∈ csPoset F α, ZFSet.pair r q₀ ∈ csLe F α →
      ∃ s ∈ A, IsModelCompat (csPoset F α) (csLe F α) r s)
    (hRef : ∀ s ∈ A, ∀ r ∈ csPoset F β, ZFSet.pair r q ∈ csLe F β →
      ZFSet.pair (ZFSet.zfRestrict r α) s ∈ csLe F α →
      ZFSet.pair r (ZFSet.zfApp w s) ∈ csLe F β)
    (hGen : ∀ s ∈ A, IsModelGenericCond (csPoset F β) (csLe F β) X (ZFSet.zfApp w s)) :
    IsModelGenericCond (csPoset F β) (csLe F β) X q := by
  let hzf := hM.isZFModel
  have hPβ := (hPos β hβ).1
  refine isModelGenericCond_iff.mpr fun D hDX hD r hr hrq ↦ ?_
  have hrαP : ZFSet.zfRestrict r α ∈ csPoset F α :=
    hF.zfRestrict_mem_csPoset hzf hFM hκOrd hα hβ hr
  have hrαq₀ : ZFSet.pair (ZFSet.zfRestrict r α) q₀ ∈ csLe F α := by
    rw [← hqRes]
    exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hα hβ hrq
  obtain ⟨s, hsA, _, _, t, htP, htrα, hts⟩ := hAmax _ hrαP hrαq₀
  let r' := iterPatch t r α
  have hr'P : r' ∈ csPoset F β := hF.iterPatch_mem_csPoset hM hFM hκOrd hα hβ hαβ htP hr
  have hr'r : ZFSet.pair r' r ∈ csLe F β :=
    hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hα hβ hαβ htP hr htrα
  have hr'q : ZFSet.pair r' q ∈ csLe F β :=
    hPβ.2.2.2.1 r' hr'P r hr q ((hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mp hrq).2.1 hr'r hrq
  obtain ⟨_, htpf, htdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp htP
  have hr'αs : ZFSet.pair (ZFSet.zfRestrict r' α) s ∈ csLe F α := by
    rw [zfRestrict_iterPatch_eq htpf htdom]
    exact hts
  have hr'ws : ZFSet.pair r' (ZFSet.zfApp w s) ∈ csLe F β := hRef s hsA r' hr'P hr'q hr'αs
  obtain ⟨d, hdD, hdX, u, huP, hur', hud⟩ :=
    (isModelGenericCond_iff.mp (hGen s hsA)) D hDX hD r' hr'P hr'ws
  exact ⟨d, hdD, hdX, u, huP, hPβ.2.2.2.1 u huP r' hr'P r hr hur' hr'r, hud⟩

end CoordIterMix

end ZFClass
