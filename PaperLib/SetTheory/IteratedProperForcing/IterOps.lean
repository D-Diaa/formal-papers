module

public import PaperLib.SetTheory.IteratedProperForcing.IterBounds

/-!
# Countable-Support Iteration Condition Operations and Stage Factoring

This module establishes the operational toolkit for the Baumgartner–Shelah countable-support
iteration `(csPoset F α, csLe F α, ∅)` constructed in `CountableIter`:

1. **Monotonicity and condition operations**:
   - `IsClassCSIter.csPoset_mono`, `IsClassCSIter.csLe_mono`,
     `IsClassCSIter.pair_mem_csLe_of_zfRestrict`.
   - `IsClassCSIter.iterPatch_mem_csPoset`, `IsClassCSIter.iterPatch_pair_mem_csLe`,
     `IsClassCSIter.iterPatch_pair_mem_csLe_left`.
   - `IsClassCSIter.iterSnoc_mem_csPoset`, `IsClassCSIter.iterSnoc_pair_mem_csLe`.
   - `IsClassCSIter.iterOverwrite_mem_csPoset`, `IsClassCSIter.iterOverwrite_pair_mem_csLe`,
     `zfRestrict_iterOverwrite_self`.
   - `IsClassCSIter.union_mem_csPoset_of_agree`, `IsClassCSIter.union_pair_mem_csLe_left`,
     `IsClassCSIter.union_pair_mem_csLe_right`.
   - `IsClassCSIter.sUnion_chain_mem_csPoset`, `IsClassCSIter.sUnion_chain_pair_mem_csLe`,
     `zfRestrict_sUnion_chain_eq` (countable `⊆`-increasing chains in `M`).
2. **Stage factoring of generic filters**:
   - `IsZFModel.exists_cleanName`: restriction of any name in `M` to a subposet `P ∈ M`.
   - `iterFilter`: restriction `G ∩ csPoset F α`, with `iterFilter_isGenericFilter` and
     `genericExtension_iterFilter_subset`.
   - `iterStageGenericName`: explicit `P_κ`-name in `M` for the stage-`α` generic filter
     `H_α` over `M[G_α]`, with `iterStageGenericName_mem` and
     `iterStageGeneric_isGenericFilter`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. Monotonicity, Condition Operations, and Countable Chains -/

section ConditionOps

private theorem insert_self_isOrdinal {κSet : ZFSet.{u}} (hκOrd : κSet.IsOrdinal) :
    (insert κSet κSet).IsOrdinal := by
  rw [← hκOrd.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
  exact ZFSet.isOrdinal_toZFSet _

theorem zfRestrict_iterOverwrite_self {p α σ : ZFSet.{u}} :
    ZFSet.zfRestrict (iterOverwrite p α σ) α = ZFSet.zfRestrict p α := by
  ext w
  simp only [ZFSet.mem_zfRestrict_iff]
  constructor
  · rintro ⟨hw, γ, hγα, τ, rfl⟩
    rcases pair_mem_iterOverwrite_iff.mp hw with ⟨hEq, _⟩ | ⟨hγp, _⟩
    · exact (ZFSet.mem_irrefl α (hEq ▸ hγα)).elim
    · exact ⟨hγp, γ, hγα, τ, rfl⟩
  · rintro ⟨hw, γ, hγα, τ, rfl⟩
    have hne : γ ≠ α := fun hEq ↦ ZFSet.mem_irrefl α (hEq ▸ hγα)
    exact ⟨pair_mem_iterOverwrite_iff.mpr (.inr ⟨hw, hne⟩), γ, hγα, τ, rfl⟩

theorem IsClassCSIter.csPoset_mono {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hβ : β ∈ insert κSet κSet) (hsub : α ⊆ β) (hp : p ∈ csPoset F α) :
    p ∈ csPoset F β := by
  obtain ⟨hpM, hpf, hdom, hcnt, hcoord⟩ := (hF.mem_csPoset_iff hM hFM hκOrd hα).mp hp
  exact (hF.mem_csPoset_iff hM hFM hκOrd hβ).mpr
    ⟨hpM, hpf, fun _ h ↦ hsub (hdom h), hcnt, fun γ σ hγσ ↦
      ⟨hsub (hcoord γ σ hγσ).1, (hcoord γ σ hγσ).2⟩⟩

theorem IsClassCSIter.csLe_mono {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β q p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hβ : β ∈ insert κSet κSet) (hsub : α ⊆ β) (hqp : ZFSet.pair q p ∈ csLe F α) :
    ZFSet.pair q p ∈ csLe F β := by
  obtain ⟨hq, hp, hord⟩ := (hF.pair_mem_csLe_iff hM hFM hκOrd hα).mp hqp
  exact (hF.pair_mem_csLe_iff hM hFM hκOrd hβ).mpr
    ⟨hF.csPoset_mono hM hFM hκOrd hα hβ hsub hq,
     hF.csPoset_mono hM hFM hκOrd hα hβ hsub hp, hord⟩

theorem IsClassCSIter.pair_mem_csLe_of_zfRestrict {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α β q p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hβ : β ∈ insert κSet κSet) (hsub : α ⊆ β)
    (hq : q ∈ csPoset F β) (hp : p ∈ csPoset F α)
    (hqp : ZFSet.pair (ZFSet.zfRestrict q α) p ∈ csLe F α) :
    ZFSet.pair q p ∈ csLe F β := by
  have hαOrd := (insert_self_isOrdinal hκOrd).mem hα
  obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hM hFM hκOrd hα).mp hqp
  refine (hF.pair_mem_csLe_iff hM hFM hκOrd hβ).mpr
    ⟨hq, hF.csPoset_mono hM hFM hκOrd hα hβ hsub hp, fun γ τ hγτ ↦ ?_⟩
  obtain ⟨σ, hγq, hfor⟩ := hord γ τ hγτ
  obtain ⟨hγq', hγα⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hγq
  have hγSub : γ ⊆ α := fun _ hz ↦ hαOrd.isTransitive γ hγα hz
  rw [zfRestrict_zfRestrict hγSub] at hfor
  exact ⟨σ, hγq', hfor⟩

theorem IsClassCSIter.iterPatch_mem_csPoset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β r p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hβ : β ∈ insert κSet κSet) (hsub : α ⊆ β)
    (hr : r ∈ csPoset F α) (hp : p ∈ csPoset F β) :
    iterPatch r p α ∈ csPoset F β := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hαM : α ∈ M := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  obtain ⟨hrM, hrpf, hrdom, hrcnt, hrcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hr
  obtain ⟨hpM, hppf, hpdom, hpcnt, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hp
  refine (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mpr
    ⟨hzf.iterPatch_mem hrM hpM hαM, iterPatch_isZFPartialFunc hrpf hppf hrdom, ?_, ?_,
     fun γ σ hγσ ↦ ?_⟩
  · intro γ hγ
    rw [zfDom_iterPatch] at hγ
    rcases ZFSet.mem_union.mp hγ with h | h
    · exact hsub (hrdom h)
    · exact hpdom (ZFSet.mem_sdiff.mp h).1
  · rw [zfDom_iterPatch]
    exact hM.pfa_countable_union hrcnt
      (hzf.isModelCountable_of_subset
        (hzf.isRudimentaryClosed.sdiff_mem (hzf.zfDom_mem hpM) hαM)
        hpcnt fun _ h ↦ (ZFSet.mem_sdiff.mp h).1)
  · rcases pair_mem_iterPatch_iff.mp hγσ with h | ⟨h, _⟩
    · exact ⟨hsub (hrcoord γ σ h).1, (hrcoord γ σ h).2⟩
    · exact hpcoord γ σ h

theorem IsClassCSIter.iterPatch_pair_mem_csLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β r p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hsub : α ⊆ β)
    (hr : r ∈ csPoset F α) (hp : p ∈ csPoset F β)
    (hrp : ZFSet.pair r (ZFSet.zfRestrict p α) ∈ csLe F α) :
    ZFSet.pair (iterPatch r p α) p ∈ csLe F β := by
  let hzf := hM.isZFModel
  have hAord := insert_self_isOrdinal hκOrd
  have hαOrd := hAord.mem hα
  have hβSub : β ⊆ insert κSet κSet := fun _ hz ↦ hAord.isTransitive β hβ hz
  have hq := hF.iterPatch_mem_csPoset hM hFM hκOrd hα hβ hsub hr hp
  obtain ⟨_, hrpf, hrdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hr
  obtain ⟨_, _, _, _, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hp
  obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hα).mp hrp
  refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mpr ⟨hq, hp, fun γ τ hγτ ↦ ?_⟩
  by_cases hγα : γ ∈ α
  · obtain ⟨σ, hγr, hfor⟩ :=
      hord γ τ (ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hγτ, hγα⟩)
    have hγSub : γ ⊆ α := fun _ hz ↦ hαOrd.isTransitive γ hγα hz
    refine ⟨σ, pair_mem_iterPatch_iff.mpr (.inl hγr), ?_⟩
    rw [← zfRestrict_zfRestrict hγSub, zfRestrict_iterPatch_eq hrpf hrdom]
    exact hfor
  · have hγβ : γ ∈ β := (hpcoord γ τ hγτ).1
    obtain ⟨hPγ, hQγ⟩ := hPos γ (hβSub hγβ)
    have hqγ := hF.zfRestrict_mem_csPoset hzf hFM hκOrd (hβSub hγβ) hβ hq
    have hτQ := ForcesMem.mono hPγ hqγ (hPγ.2.2.2.2 _ hqγ) (hpcoord γ τ hγτ).2.2
    exact ⟨τ, pair_mem_iterPatch_iff.mpr (.inr ⟨hγτ, hγα⟩),
      hQγ.forcesMem_refl hPγ hτQ⟩

theorem IsClassCSIter.iterPatch_pair_mem_csLe_left {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β r p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPα : ZFSet.IsZFForcingPoset (csPoset F α) (csLe F α) ∅)
    (hα : α ∈ insert κSet κSet) (hβ : β ∈ insert κSet κSet) (hsub : α ⊆ β)
    (hr : r ∈ csPoset F α) (hp : p ∈ csPoset F β) :
    ZFSet.pair (iterPatch r p α) r ∈ csLe F β := by
  let hzf := hM.isZFModel
  obtain ⟨_, hrpf, hrdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hr
  refine hF.pair_mem_csLe_of_zfRestrict hzf hFM hκOrd hα hβ hsub
    (hF.iterPatch_mem_csPoset hM hFM hκOrd hα hβ hsub hr hp) hr ?_
  rw [zfRestrict_iterPatch_eq hrpf hrdom]
  exact hPα.2.2.1 r hr

theorem IsClassCSIter.iterSnoc_mem_csPoset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α r σ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα1 : insert α α ∈ insert κSet κSet) (hr : r ∈ csPoset F α)
    (hσ : σ ∈ ordNameSpace M (csPoset F α) (csStageQ F α))
    (hfor : ForcesMem (csPoset F α) (csLe F α) ∅ σ (ZFSet.checkName ∅ (csStageQ F α))) :
    iterSnoc r α σ ∈ csPoset F (insert α α) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hAord := insert_self_isOrdinal hκOrd
  have hα : α ∈ insert κSet κSet := hAord.isTransitive _ hα1 (ZFSet.mem_insert α α)
  have hαM : α ∈ M := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  have hσM : σ ∈ M := (mem_ordNameSpace_iff.mp hσ).2
  obtain ⟨hrM, hrpf, hrdom, hrcnt, hrcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hr
  refine (hF.mem_csPoset_iff hzf hFM hκOrd hα1).mpr
    ⟨hzf.iterSnoc_mem hrM hαM hσM, iterSnoc_isZFPartialFunc hrpf (ZFSet.mem_irrefl α), ?_, ?_,
     fun γ τ hγτ ↦ ?_⟩
  · intro γ hγ
    rw [zfDom_iterSnoc, ZFSet.mem_insert_iff] at hγ
    rcases hγ with hEq | h
    · rw [hEq]; exact ZFSet.mem_insert α α
    · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_inter.mp h).2)
  · rw [zfDom_iterSnoc]
    have hEq : insert α (ZFSet.pfaDm r ∩ α) =
        ({α} : ZFSet.{u}) ∪ (ZFSet.pfaDm r ∩ α) := by
      ext x; simp [ZFSet.mem_union, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    rw [hEq]
    exact hM.pfa_countable_union (hM.isModelCountable_singleton hαM)
      (hzf.isModelCountable_of_subset
        (hzf.isRudimentaryClosed.inter_mem (hzf.zfDom_mem hrM) hαM)
        hrcnt fun _ h ↦ (ZFSet.mem_inter.mp h).1)
  · rcases pair_mem_iterSnoc_iff.mp hγτ with ⟨h1, h2⟩ | ⟨hγr, hγα⟩
    · rw [h1, h2]; exact ⟨ZFSet.mem_insert α α, hσ, hfor⟩
    · exact ⟨ZFSet.mem_insert_iff.mpr (.inr hγα), (hrcoord γ τ hγr).2⟩

theorem IsClassCSIter.iterSnoc_pair_mem_csLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α r σ p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα1 : insert α α ∈ insert κSet κSet) (hr : r ∈ csPoset F α)
    (hσ : σ ∈ ordNameSpace M (csPoset F α) (csStageQ F α))
    (hfor : ForcesMem (csPoset F α) (csLe F α) ∅ σ (ZFSet.checkName ∅ (csStageQ F α)))
    (hp : p ∈ csPoset F (insert α α))
    (hrp : ZFSet.pair r (ZFSet.zfRestrict p α) ∈ csLe F α)
    (hαle : ∀ τ, ZFSet.pair α τ ∈ p →
      ForcesMem (csPoset F α) (csLe F α) r (ZFSet.pfaPairN ∅ σ τ) (csStageLe F α)) :
    ZFSet.pair (iterSnoc r α σ) p ∈ csLe F (insert α α) := by
  let hzf := hM.isZFModel
  have hAord := insert_self_isOrdinal hκOrd
  have hα : α ∈ insert κSet κSet := hAord.isTransitive _ hα1 (ZFSet.mem_insert α α)
  have hαOrd := hAord.mem hα
  obtain ⟨_, hrpf, hrdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hr
  obtain ⟨_, _, _, _, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα1).mp hp
  obtain ⟨_, _, hord⟩ := (hF.pair_mem_csLe_iff hzf hFM hκOrd hα).mp hrp
  have hresEq : ZFSet.zfRestrict (iterSnoc r α σ) α = r := by
    rw [zfRestrict_iterSnoc_eq (ZFSet.mem_irrefl α), zfRestrict_eq_self_of_zfDom_subset hrpf hrdom]
  refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hα1).mpr
    ⟨hF.iterSnoc_mem_csPoset hM hFM hκOrd hα1 hr hσ hfor, hp, fun γ τ hγτ ↦ ?_⟩
  rcases ZFSet.mem_insert_iff.mp (hpcoord γ τ hγτ).1 with rfl | hγα
  · refine ⟨σ, pair_mem_iterSnoc_iff.mpr (.inl ⟨rfl, rfl⟩), ?_⟩
    rw [hresEq]
    exact hαle τ hγτ
  · obtain ⟨σ', hγr, hfor'⟩ :=
      hord γ τ (ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hγτ, hγα⟩)
    have hγSub : γ ⊆ α := fun _ hz ↦ hαOrd.isTransitive γ hγα hz
    refine ⟨σ', pair_mem_iterSnoc_iff.mpr (.inr ⟨hγr, hγα⟩), ?_⟩
    rw [← zfRestrict_zfRestrict hγSub, hresEq]
    exact hfor'

theorem IsClassCSIter.iterOverwrite_mem_csPoset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β p σ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hβ : β ∈ insert κSet κSet) (hαβ : α ∈ β) (hp : p ∈ csPoset F β)
    (hσ : σ ∈ ordNameSpace M (csPoset F α) (csStageQ F α))
    (hfor : ForcesMem (csPoset F α) (csLe F α) ∅ σ (ZFSet.checkName ∅ (csStageQ F α))) :
    iterOverwrite p α σ ∈ csPoset F β := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hAord := insert_self_isOrdinal hκOrd
  have hα : α ∈ insert κSet κSet := hAord.isTransitive β hβ hαβ
  have hαM : α ∈ M := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  have hσM : σ ∈ M := (mem_ordNameSpace_iff.mp hσ).2
  obtain ⟨hpM, hppf, hpdom, hpcnt, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hp
  refine (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mpr
    ⟨hzf.iterOverwrite_mem hpM hαM hσM, iterOverwrite_isZFPartialFunc hppf, ?_, ?_,
     fun γ τ hγτ ↦ ?_⟩
  · intro γ hγ
    rw [zfDom_iterOverwrite, ZFSet.mem_insert_iff] at hγ
    rcases hγ with hEq | h
    · rw [hEq]; exact hαβ
    · exact hpdom h
  · rw [zfDom_iterOverwrite]
    have hEq : insert α (ZFSet.pfaDm p) = ({α} : ZFSet.{u}) ∪ ZFSet.pfaDm p := by
      ext x; simp [ZFSet.mem_union, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    rw [hEq]
    exact hM.pfa_countable_union (hM.isModelCountable_singleton hαM) hpcnt
  · rcases pair_mem_iterOverwrite_iff.mp hγτ with ⟨h1, h2⟩ | ⟨hγp, _⟩
    · rw [h1, h2]; exact ⟨hαβ, hσ, hfor⟩
    · exact hpcoord γ τ hγp

theorem IsClassCSIter.iterOverwrite_pair_mem_csLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α β p σ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hβ : β ∈ insert κSet κSet) (hαβ : α ∈ β) (hp : p ∈ csPoset F β)
    (hσ : σ ∈ ordNameSpace M (csPoset F α) (csStageQ F α))
    (hfor : ForcesMem (csPoset F α) (csLe F α) ∅ σ (ZFSet.checkName ∅ (csStageQ F α)))
    (hαle : ∀ τ, ZFSet.pair α τ ∈ p →
      ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
        (ZFSet.pfaPairN ∅ σ τ) (csStageLe F α)) :
    ZFSet.pair (iterOverwrite p α σ) p ∈ csLe F β := by
  let hzf := hM.isZFModel
  have hAord := insert_self_isOrdinal hκOrd
  have hβSub : β ⊆ insert κSet κSet := fun _ hz ↦ hAord.isTransitive β hβ hz
  have hq := hF.iterOverwrite_mem_csPoset hM hFM hκOrd hβ hαβ hp hσ hfor
  obtain ⟨_, _, _, _, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hp
  refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hβ).mpr ⟨hq, hp, fun γ τ hγτ ↦ ?_⟩
  by_cases hγα : γ = α
  · subst hγα
    refine ⟨σ, pair_mem_iterOverwrite_iff.mpr (.inl ⟨rfl, rfl⟩), ?_⟩
    rw [zfRestrict_iterOverwrite_self]
    exact hαle τ hγτ
  · have hγβ : γ ∈ β := (hpcoord γ τ hγτ).1
    obtain ⟨hPγ, hQγ⟩ := hPos γ (hβSub hγβ)
    have hqγ := hF.zfRestrict_mem_csPoset hzf hFM hκOrd (hβSub hγβ) hβ hq
    have hτQ := ForcesMem.mono hPγ hqγ (hPγ.2.2.2.2 _ hqγ) (hpcoord γ τ hγτ).2.2
    exact ⟨τ, pair_mem_iterOverwrite_iff.mpr (.inr ⟨hγτ, hγα⟩),
      hQγ.forcesMem_refl hPγ hτQ⟩

theorem IsClassCSIter.union_mem_csPoset_of_agree {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α p₁ p₂ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hα : α ∈ insert κSet κSet)
    (hp₁ : p₁ ∈ csPoset F α) (hp₂ : p₂ ∈ csPoset F α)
    (hagree : ∀ ξ ∈ ZFSet.pfaDm p₁, ξ ∈ ZFSet.pfaDm p₂ →
      ZFSet.zfApp p₁ ξ = ZFSet.zfApp p₂ ξ) :
    p₁ ∪ p₂ ∈ csPoset F α := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  obtain ⟨h1M, h1pf, h1dom, h1cnt, h1c⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hp₁
  obtain ⟨h2M, h2pf, h2dom, h2cnt, h2c⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hp₂
  refine (hF.mem_csPoset_iff hzf hFM hκOrd hα).mpr
    ⟨hrud.union_mem h1M h2M, union_isZFPartialFunc_of_agree h1pf h2pf hagree, ?_, ?_,
     fun γ σ hγσ ↦ (ZFSet.mem_union.mp hγσ).elim (h1c γ σ) (h2c γ σ)⟩
  · intro γ hγ
    rw [zfDom_union] at hγ
    exact (ZFSet.mem_union.mp hγ).elim (fun h ↦ h1dom h) (fun h ↦ h2dom h)
  · rw [zfDom_union]
    exact hM.pfa_countable_union h1cnt h2cnt

theorem IsClassCSIter.pair_mem_csLe_of_subset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α q p : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet)
    (hq : q ∈ csPoset F α) (hp : p ∈ csPoset F α) (hsub : p ⊆ q) :
    ZFSet.pair q p ∈ csLe F α := by
  have hAord := insert_self_isOrdinal hκOrd
  have hαSub : α ⊆ insert κSet κSet := fun _ hz ↦ hAord.isTransitive α hα hz
  obtain ⟨_, _, _, _, hpcoord⟩ := (hF.mem_csPoset_iff hM hFM hκOrd hα).mp hp
  refine (hF.pair_mem_csLe_iff hM hFM hκOrd hα).mpr ⟨hq, hp, fun γ τ hγτ ↦ ?_⟩
  have hγα : γ ∈ α := (hpcoord γ τ hγτ).1
  obtain ⟨hPγ, hQγ⟩ := hPos γ (hαSub hγα)
  have hqγ := hF.zfRestrict_mem_csPoset hM hFM hκOrd (hαSub hγα) hα hq
  have hτQ := ForcesMem.mono hPγ hqγ (hPγ.2.2.2.2 _ hqγ) (hpcoord γ τ hγτ).2.2
  exact ⟨τ, hsub hγτ, hQγ.forcesMem_refl hPγ hτQ⟩

theorem IsClassCSIter.union_pair_mem_csLe_left {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α p₁ p₂ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet)
    (hp₁ : p₁ ∈ csPoset F α) (hp₂ : p₂ ∈ csPoset F α)
    (hagree : ∀ ξ ∈ ZFSet.pfaDm p₁, ξ ∈ ZFSet.pfaDm p₂ →
      ZFSet.zfApp p₁ ξ = ZFSet.zfApp p₂ ξ) :
    ZFSet.pair (p₁ ∪ p₂) p₁ ∈ csLe F α :=
  hF.pair_mem_csLe_of_subset hM.isZFModel hFM hκOrd hPos hα
    (hF.union_mem_csPoset_of_agree hM hFM hκOrd hα hp₁ hp₂ hagree) hp₁
    fun _ h ↦ ZFSet.mem_union.mpr (.inl h)

theorem IsClassCSIter.union_pair_mem_csLe_right {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α p₁ p₂ : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet)
    (hp₁ : p₁ ∈ csPoset F α) (hp₂ : p₂ ∈ csPoset F α)
    (hagree : ∀ ξ ∈ ZFSet.pfaDm p₁, ξ ∈ ZFSet.pfaDm p₂ →
      ZFSet.zfApp p₁ ξ = ZFSet.zfApp p₂ ξ) :
    ZFSet.pair (p₁ ∪ p₂) p₂ ∈ csLe F α :=
  hF.pair_mem_csLe_of_subset hM.isZFModel hFM hκOrd hPos hα
    (hF.union_mem_csPoset_of_agree hM hFM hκOrd hα hp₁ hp₂ hagree) hp₂
    fun _ h ↦ ZFSet.mem_union.mpr (.inr h)

/-- An `M`-set `A` has `M.IsModelCountable A` iff `M.modelCard A ≤ ω`. -/
theorem IsZFCModel.isModelCountable_of_modelCard_le_omega0 {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hle : M.modelCard A ≤ Ordinal.omega0) :
    M.IsModelCountable A := by
  let hzf := hM.isZFModel
  obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hAM
  have hcM := (hM.isInnerModelCardinal_modelCard hAM).1
  let eInv := ZFSet.pfaIv A (M.modelCard A).toZFSet e
  have heInvM := hzf.pfaInv_mem hAM hcM heM
  have heInv := ZFSet.pfaIv_isZFBij heBij
  have hsub : (M.modelCard A).toZFSet ⊆ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_subset_toZFSet_iff.mpr hle
  refine ⟨hAM, eInv, heInvM, ⟨fun w hw ↦ ?_, heInv.1.2⟩, heInv.2.1⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (heInv.1.1 hw)
  exact ZFSet.pair_mem_prod.mpr ⟨ha, hsub hb⟩

/-- Union of a `⊆`-increasing `ω`-chain in `csPoset F β` lies in `csPoset F β`. -/
theorem IsClassCSIter.sUnion_chain_mem_csPoset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F β qSeq : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hβ : β ∈ insert κSet κSet)
    (hqSeqM : qSeq ∈ M) (hqSeqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (csPoset F β) qSeq)
    (hchain : ∀ m ∈ Ordinal.omega0.toZFSet, ∀ n ∈ Ordinal.omega0.toZFSet, m ∈ n →
      ZFSet.zfApp qSeq m ⊆ ZFSet.zfApp qSeq n) :
    ZFSet.sUnion (ZFSet.pfaRn qSeq) ∈ csPoset F β := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hRanM : ZFSet.pfaRn qSeq ∈ M := hzf.zfRan_mem hqSeqM
  have hqM : ZFSet.sUnion (ZFSet.pfaRn qSeq) ∈ M := hrud.sUnion_mem hRanM
  have hMemRan : ∀ x ∈ ZFSet.pfaRn qSeq,
      ∃ n ∈ Ordinal.omega0.toZFSet, x = ZFSet.zfApp qSeq n := fun x hx ↦ by
    obtain ⟨n, hnx⟩ := ZFSet.pfa_mem_ran_i.mp hx
    have hnω : n ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (hqSeqFunc.1 hnx)).1
    exact ⟨n, hnω, (ZFSet.zfApp_eq_of_pair_mem hqSeqFunc.isZFPartialFunc hnx).symm⟩
  have hSubP : ∀ x ∈ ZFSet.pfaRn qSeq, x ∈ csPoset F β := fun x hx ↦ by
    obtain ⟨n, hnx⟩ := ZFSet.pfa_mem_ran_i.mp hx
    exact (ZFSet.pair_mem_prod.mp (hqSeqFunc.1 hnx)).2
  have hpf : ZFSet.IsZFPartialFunc (ZFSet.sUnion (ZFSet.pfaRn qSeq)) := by
    refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
    · obtain ⟨q, hqR, hwg⟩ := ZFSet.mem_sUnion.mp hw
      exact ((hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp (hSubP q hqR)).2.1.1 w hwg
    · obtain ⟨q₁, hq₁R, h1q⟩ := ZFSet.mem_sUnion.mp h1
      obtain ⟨q₂, hq₂R, h2q⟩ := ZFSet.mem_sUnion.mp h2
      obtain ⟨n₁, hn₁ω, rfl⟩ := hMemRan q₁ hq₁R
      obtain ⟨n₂, hn₂ω, rfl⟩ := hMemRan q₂ hq₂R
      obtain ⟨δ₁, hδ₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn₁ω
      obtain ⟨δ₂, hδ₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn₂ω
      obtain ⟨k₁, rfl⟩ := Ordinal.lt_omega0.mp hδ₁
      obtain ⟨k₂, rfl⟩ := Ordinal.lt_omega0.mp hδ₂
      have hpfAt : ∀ k : ℕ,
          ZFSet.IsZFPartialFunc (ZFSet.zfApp qSeq (k : Ordinal.{u}).toZFSet) := fun k ↦
        ((hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp (zfApp_mem_of_isFunc hqSeqFunc
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)))).2.1
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have h12 : ZFSet.zfApp qSeq (k₁ : Ordinal.{u}).toZFSet ⊆
            ZFSet.zfApp qSeq (k₂ : Ordinal.{u}).toZFSet :=
          hchain _ hn₁ω _ hn₂ω (by
            rw [Ordinal.toZFSet_mem_toZFSet_iff]; exact_mod_cast hlt)
        exact (hpfAt k₂).2 a b₁ b₂ (h12 h1q) h2q
      · exact (hpfAt k₁).2 a b₁ b₂ h1q h2q
      · have h21 : ZFSet.zfApp qSeq (k₂ : Ordinal.{u}).toZFSet ⊆
            ZFSet.zfApp qSeq (k₁ : Ordinal.{u}).toZFSet :=
          hchain _ hn₂ω _ hn₁ω (by
            rw [Ordinal.toZFSet_mem_toZFSet_iff]; exact_mod_cast hgt)
        exact (hpfAt k₁).2 a b₁ b₂ h1q (h21 h2q)
  have hDomSub : ZFSet.pfaDm (ZFSet.sUnion (ZFSet.pfaRn qSeq)) ⊆ β := fun γ hγ ↦ by
    obtain ⟨σ, hγσ⟩ := ZFSet.pfa_mem_dom_i.mp hγ
    obtain ⟨q, hqR, hγq⟩ := ZFSet.mem_sUnion.mp hγσ
    exact ((hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp (hSubP q hqR)).2.2.1
      (ZFSet.pfa_mem_dom_i.mpr ⟨σ, hγq⟩)
  have hDomCnt : M.IsModelCountable (ZFSet.pfaDm (ZFSet.sUnion (ZFSet.pfaRn qSeq))) := by
    let D := (M.powersetM β).sep fun d ↦ ∃ q ∈ ZFSet.pfaRn qSeq, d = ZFSet.pfaDm q
    have hDM : D ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun ⟨q, hq, hd⟩ ↦ ⟨⟨q, htr.mem_of_mem hRanM hq⟩, hq, hd⟩,
          fun ⟨q, hq, hd⟩ ↦ ⟨q.1, hq, hd⟩⟩) <|
        ModelDef.ex ((ModelDef.of_mem_const 0 ⟨ZFSet.pfaRn qSeq, hRanM⟩).and
          ((uDef_isDom.toModelDef htr).relabel ![0, 1]))).sep_mem htr
        hzf.satisfiesComprehension (hzf.powersetM_mem
          (htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hβ)))
    have hDomEq : ZFSet.pfaDm (ZFSet.sUnion (ZFSet.pfaRn qSeq)) = ZFSet.sUnion D := by
      ext γ
      rw [ZFSet.pfa_mem_dom_i, ZFSet.mem_sUnion]
      constructor
      · rintro ⟨σ, hγσ⟩
        obtain ⟨q, hqR, hγq⟩ := ZFSet.mem_sUnion.mp hγσ
        have hqP := hSubP q hqR
        obtain ⟨hqM', _, hqdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp hqP
        exact ⟨ZFSet.pfaDm q, ZFSet.mem_sep.mpr
          ⟨mem_powersetM_iff.mpr ⟨hqdom, hzf.zfDom_mem hqM'⟩, q, hqR, rfl⟩,
          ZFSet.pfa_mem_dom_i.mpr ⟨σ, hγq⟩⟩
      · rintro ⟨d, hdD, hγd⟩
        obtain ⟨_, q, hqR, rfl⟩ := ZFSet.mem_sep.mp hdD
        obtain ⟨σ, hγq⟩ := ZFSet.pfa_mem_dom_i.mp hγd
        exact ⟨σ, ZFSet.mem_sUnion.mpr ⟨q, hqR, hγq⟩⟩
    have hDCard : M.modelCard D ≤ Ordinal.omega0 := by
      let g := (Ordinal.omega0.toZFSet.prod D).sep fun w ↦
        ∃ n q : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.pair n.1 q.1 ∈ qSeq ∧
          w = ZFSet.pair n.1 (ZFSet.pfaDm q.1)
      have hgM : g ∈ M :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨n, q, hn, hnq, hw⟩
            exact ⟨n, q, hn, hnq, ⟨ZFSet.pfaDm q.1, hzf.zfDom_mem q.2⟩, rfl, hw⟩
          · rintro ⟨n, q, hn, hnq, d, hd, hw⟩
            exact ⟨n, q, hn, hnq, hd ▸ hw⟩) <|
          ModelDef.ex <| ModelDef.ex <|
            (ModelDef.of_mem_const 1 ⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩).and <|
            (mDef_pairMem_const htr ⟨qSeq, hqSeqM⟩ 1 0).and <|
            ModelDef.ex (((uDef_isDom.toModelDef htr).relabel ![1, 0]).and
              ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]))).sep_mem htr
          hzf.satisfiesComprehension (hrud.prod_mem hzf.pfa_omega0_mem hDM)
      have hgFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet D g := by
        refine ⟨fun _ hw ↦ (ZFSet.mem_sep.mp hw).1, fun n hn ↦ ?_⟩
        obtain ⟨q, hnq, huniq⟩ := hqSeqFunc.2 n hn
        have hqR : q ∈ ZFSet.pfaRn qSeq := ZFSet.pfa_mem_ran_i.mpr ⟨n, hnq⟩
        obtain ⟨hqM', _, hqdom, _, _⟩ :=
          (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp (hSubP q hqR)
        have hdD : ZFSet.pfaDm q ∈ D := ZFSet.mem_sep.mpr
          ⟨mem_powersetM_iff.mpr ⟨hqdom, hzf.zfDom_mem hqM'⟩, q, hqR, rfl⟩
        refine ⟨ZFSet.pfaDm q, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hdD⟩,
          ⟨n, htr.mem_of_mem hzf.pfa_omega0_mem hn⟩, ⟨q, hqM'⟩, hn, hnq, rfl⟩, ?_⟩
        intro d' hd'
        obtain ⟨_, n', q', _, hnq', hEq⟩ := ZFSet.mem_sep.mp hd'
        obtain ⟨hnEq, hdEq⟩ := ZFSet.pair_injective hEq
        rw [hdEq, huniq q'.1 (hnEq ▸ hnq')]
      have hgSurj : ∀ d ∈ D, ∃ n ∈ Ordinal.omega0.toZFSet, ZFSet.pair n d ∈ g := by
        intro d hdD
        obtain ⟨_, q, hqR, rfl⟩ := ZFSet.mem_sep.mp hdD
        obtain ⟨n, hnq⟩ := ZFSet.pfa_mem_ran_i.mp hqR
        have hnω : n ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (hqSeqFunc.1 hnq)).1
        exact ⟨n, hnω, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hdD⟩,
          ⟨n, htr.mem_of_mem hzf.pfa_omega0_mem hnω⟩,
          ⟨q, htr.mem_of_mem hRanM hqR⟩, hnω, hnq, rfl⟩⟩
      exact (hM.modelCard_le_of_surjection hzf.pfa_omega0_mem hDM hgM hgFunc hgSurj).trans
        (hM.modelCard_toZFSet_le hzf.pfa_omega0_mem)
    have hMemCard : ∀ d ∈ D, M.modelCard d ≤ Ordinal.omega0 := fun d hdD ↦ by
      obtain ⟨_, q, hqR, rfl⟩ := ZFSet.mem_sep.mp hdD
      obtain ⟨hdM, e, heM, heInj⟩ :=
        ((hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp (hSubP q hqR)).2.2.2.1
      exact ((hM.modelCard_le_iff_exists_injection hdM hzf.pfa_omega0_mem).mpr
        ⟨e, heM, heInj⟩).trans (hM.modelCard_toZFSet_le hzf.pfa_omega0_mem)
    rw [hDomEq]
    exact hM.isModelCountable_of_modelCard_le_omega0 (hrud.sUnion_mem hDM)
      (hM.modelCard_sUnion_le hDM le_rfl hM.isInnerModelCardinal_omega0 hDCard hMemCard)
  refine (hF.mem_csPoset_iff hzf hFM hκOrd hβ).mpr
    ⟨hqM, hpf, hDomSub, hDomCnt, fun γ σ hγσ ↦ ?_⟩
  obtain ⟨q, hqR, hγq⟩ := ZFSet.mem_sUnion.mp hγσ
  exact ((hF.mem_csPoset_iff hzf hFM hκOrd hβ).mp (hSubP q hqR)).2.2.2.2 γ σ hγq

theorem IsClassCSIter.sUnion_chain_pair_mem_csLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F β qSeq n : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hβ : β ∈ insert κSet κSet) (hqSeqM : qSeq ∈ M)
    (hqSeqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (csPoset F β) qSeq)
    (hchain : ∀ m ∈ Ordinal.omega0.toZFSet, ∀ k ∈ Ordinal.omega0.toZFSet, m ∈ k →
      ZFSet.zfApp qSeq m ⊆ ZFSet.zfApp qSeq k)
    (hn : n ∈ Ordinal.omega0.toZFSet) :
    ZFSet.pair (ZFSet.sUnion (ZFSet.pfaRn qSeq)) (ZFSet.zfApp qSeq n) ∈ csLe F β :=
  hF.pair_mem_csLe_of_subset hM.isZFModel hFM hκOrd hPos hβ
    (hF.sUnion_chain_mem_csPoset hM hFM hκOrd hβ hqSeqM hqSeqFunc hchain)
    (zfApp_mem_of_isFunc hqSeqFunc hn)
    fun _ hw ↦ ZFSet.mem_sUnion.mpr ⟨ZFSet.zfApp qSeq n,
      ZFSet.pfa_mem_ran_i.mpr ⟨n, pair_zfApp_mem_of_isFunc hqSeqFunc hn⟩, hw⟩

theorem zfRestrict_sUnion_chain_eq {qSeq β₀ : ZFSet.{u}}
    (hqSeqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (ZFSet.pfaRn qSeq) qSeq)
    (hres : ∀ n ∈ Ordinal.omega0.toZFSet,
      ZFSet.zfRestrict (ZFSet.zfApp qSeq n) β₀ = ZFSet.zfApp qSeq (0 : Ordinal.{u}).toZFSet) :
    ZFSet.zfRestrict (ZFSet.sUnion (ZFSet.pfaRn qSeq)) β₀ =
      ZFSet.zfApp qSeq (0 : Ordinal.{u}).toZFSet := by
  have h0ω : (0 : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  ext w
  rw [ZFSet.mem_zfRestrict_iff]
  constructor
  · rintro ⟨hw, a, haβ, b, rfl⟩
    obtain ⟨q, hqR, hwg⟩ := ZFSet.mem_sUnion.mp hw
    obtain ⟨n, hnq⟩ := ZFSet.pfa_mem_ran_i.mp hqR
    have hnω : n ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (hqSeqFunc.1 hnq)).1
    have hqEq : q = ZFSet.zfApp qSeq n :=
      (ZFSet.zfApp_eq_of_pair_mem hqSeqFunc.isZFPartialFunc hnq).symm
    rw [← hres n hnω, ZFSet.pair_mem_zfRestrict_iff]
    exact ⟨hqEq ▸ hwg, haβ⟩
  · intro hw0
    have hres0 := hres (0 : Ordinal.{u}).toZFSet h0ω
    rw [← hres0] at hw0
    obtain ⟨hw0', a, haβ, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw0
    exact ⟨ZFSet.mem_sUnion.mpr ⟨ZFSet.zfApp qSeq (0 : Ordinal.{u}).toZFSet,
      ZFSet.pfa_mem_ran_i.mpr ⟨(0 : Ordinal.{u}).toZFSet,
        pair_zfApp_mem_of_isFunc hqSeqFunc h0ω⟩, hw0'⟩, a, haβ, b, rfl⟩

end ConditionOps

/-! ### 2. Stage Factoring of Generic Filters -/

section StageFactoring

/-- For any `P ∈ M` and name `τ ∈ M`, there exists a `P`-cleaned name `τ' ∈ M` with
`nameVal G τ' = nameVal (G ∩ P) τ` for every `G : Set ZFSet.{u}`. -/
theorem IsZFModel.exists_cleanName {M : ZFClass.{u}} (hM : M.IsZFModel) {P τ : ZFSet.{u}}
    (hPM : P ∈ M) (hτM : τ ∈ M) :
    ∃ τ' ∈ M, ∀ G : Set ZFSet.{u},
      ZFSet.nameVal G τ' = ZFSet.nameVal {p | p ∈ G ∧ p ∈ P} τ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let A := ZFSet.trcl {τ}
  have hAM : A ∈ M := hM.trcl_mem (hrud.singleton_mem hτM)
  let E := (A.prod A).sep fun w ↦
    ∃ u v p : M, w = ZFSet.pair u.1 v.1 ∧ ZFSet.pair u.1 p.1 ∈ v.1
  have hEM : E ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![2, 1, 3]).and
        ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 1])).sep_mem htr
      hM.satisfiesComprehension (hrud.prod_mem hAM hAM)
  have hsingMemPair : ∀ a b : ZFSet.{u}, ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := fun a b ↦ by
    change ({a} : ZFSet.{u}) ∈ ({{a}, {a, b}} : ZFSet.{u})
    exact ZFSet.mem_pair.mpr (.inl rfl)
  have hwfV : WellFounded (fun u v : A ↦ ZFSet.pair u.1 v.1 ∈ E) := by
    refine Subrelation.wf (r := InvImage (· < ·) (fun x : A ↦ x.1.rank)) ?_
      (InvImage.wf _ wellFounded_lt)
    intro u v huv
    obtain ⟨_, u', v', p', hEq, hmem⟩ := ZFSet.mem_sep.mp huv
    obtain ⟨huEq, hvEq⟩ := ZFSet.pair_injective hEq
    have h1 : u'.1.rank < (ZFSet.pair u'.1 p'.1).rank :=
      (ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans
        (ZFSet.rank_lt_of_mem (hsingMemPair u'.1 p'.1))
    change u.1.rank < v.1.rank
    rw [huEq, hvEq]
    exact h1.trans (ZFSet.rank_lt_of_mem hmem)
  let stepRel : M → M → M → Prop := fun a h y ↦
    y.1 = ((ZFSet.pfaRn h.1).prod P).sep fun w ↦
      ∃ π π' p : M, w = ZFSet.pair π'.1 p.1 ∧ ZFSet.pair π.1 π'.1 ∈ h.1 ∧
        ZFSet.pair π.1 p.1 ∈ a.1
  have hStepDef : ModelDef M 3 fun xs ↦ stepRel (xs 0) (xs 1) (xs 2) := by
    have hBody : ModelDef M 3 fun xs ↦
        ∃ π π' p : M, (xs 2).1 = ZFSet.pair π'.1 p.1 ∧ ZFSet.pair π.1 π'.1 ∈ (xs 1).1 ∧
          ZFSet.pair π.1 p.1 ∈ (xs 0).1 :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 5]).and <|
          ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 4]).and
            ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 3])
    refine ModelDef.congr (fun xs ↦ by
      simp only [stepRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro hy w
        rw [hy, ZFSet.mem_sep, ZFSet.mem_prod]
        constructor
        · rintro ⟨⟨a', ha', b', hb', hw⟩, hbody⟩
          obtain ⟨x, hxa'⟩ := ZFSet.pfa_mem_ran_i.mp ha'
          exact ⟨⟨⟨a', htr.mem_of_mem (hM.zfRan_mem (xs 1).2) ha'⟩,
            ⟨⟨x, pfa_pairL_mem htr (htr.mem_of_mem (xs 1).2 hxa')⟩, hxa'⟩,
            ⟨b', htr.mem_of_mem hPM hb'⟩, hb', hw⟩, hbody⟩
        · rintro ⟨⟨a', ⟨x, hxa'⟩, b', hb', hw⟩, hbody⟩
          exact ⟨⟨a'.1, ZFSet.pfa_mem_ran_i.mpr ⟨x.1, hxa'⟩, b'.1, hb', hw⟩, hbody⟩
      · intro hiff
        apply ZFSet.ext; intro w
        rw [ZFSet.mem_sep, ZFSet.mem_prod]
        constructor
        · intro hwy
          obtain ⟨⟨a', ⟨x, hxa'⟩, b', hb', hw⟩, hbody⟩ :=
            (hiff ⟨w, htr.mem_of_mem (xs 2).2 hwy⟩).mp hwy
          exact ⟨⟨a'.1, ZFSet.pfa_mem_ran_i.mpr ⟨x.1, hxa'⟩, b'.1, hb', hw⟩, hbody⟩
        · rintro ⟨⟨a', ha', b', hb', hw⟩, hbody⟩
          obtain ⟨x, hxa'⟩ := ZFSet.pfa_mem_ran_i.mp ha'
          have hwM : w ∈ M := hw ▸ hrud.pair_mem (htr.mem_of_mem (hM.zfRan_mem (xs 1).2) ha')
            (htr.mem_of_mem hPM hb')
          exact (hiff ⟨w, hwM⟩).mpr
            ⟨⟨⟨a', htr.mem_of_mem (hM.zfRan_mem (xs 1).2) ha'⟩,
              ⟨⟨x, pfa_pairL_mem htr (htr.mem_of_mem (xs 1).2 hxa')⟩, hxa'⟩,
              ⟨b', htr.mem_of_mem hPM hb'⟩, hb', hw⟩, hbody⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 3).iff <|
        (ModelDef.ex <|
          (ModelDef.ex ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 4])).and <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨P, hPM⟩).and
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])).and
        (hBody.relabel ![1, 2, 0])
  have htot : ∀ a : M, a.1 ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.1 →
      ZFSet.pfaDm h.1 = ZFSet.predRel A E a.1 → ∃! y : M, stepRel a h y := fun a _ h _ _ ↦ by
    let Psep : ZFSet.{u} → Prop := fun w ↦
      ∃ π π' p : M, w = ZFSet.pair π'.1 p.1 ∧ ZFSet.pair π.1 π'.1 ∈ h.1 ∧
        ZFSet.pair π.1 p.1 ∈ a.1
    have hSepDef : ModelDef M 1 fun xs ↦ Psep (xs 0).1 :=
      ModelDef.congr (fun xs ↦ by
        simp only [Psep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
          (mDef_pairMem_const (n := 4) htr h 2 1).and (mDef_pairMem_const (n := 4) htr a 2 0)
    have hyM := hSepDef.sep_mem htr hM.satisfiesComprehension
      (hrud.prod_mem (hM.zfRan_mem h.2) hPM)
    exact ⟨⟨_, hyM⟩, rfl, fun _ hy ↦ Subtype.ext hy⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFG⟩ :=
    hM.exists_wfRec hAM hEM (isModelWellFounded_of_wellFounded M hwfV) hStepDef htot
  have hτA : τ ∈ A := ZFSet.subset_trcl {τ} (ZFSet.mem_singleton.mpr rfl)
  refine ⟨ZFSet.zfApp F τ, hM.zfApp_mem hFM, fun G ↦ ?_⟩
  have hval : ∀ a : A, ZFSet.nameVal G (ZFSet.zfApp F a.1) =
      ZFSet.nameVal {p | p ∈ G ∧ p ∈ P} a.1 := by
    intro a
    induction a using hwfV.induction with
    | h a ih =>
      have hrec := hFG ⟨a.1, htr.mem_of_mem hAM a.2⟩ a.2
      change ZFSet.zfApp F a.1 = _ at hrec
      ext x
      rw [ZFSet.mem_nameVal_iff, ZFSet.mem_nameVal_iff]
      constructor
      · rintro ⟨π', p, hpG, hmem, rfl⟩
        rw [hrec, ZFSet.mem_sep, ZFSet.mem_prod] at hmem
        obtain ⟨⟨_, _, _, hpP, hEq1⟩, π, π'', p'', hEq2, hπh, hπa⟩ := hmem
        obtain ⟨hπEq, hpEq2⟩ := ZFSet.pair_injective hEq2
        obtain ⟨_, hpEq1⟩ := ZFSet.pair_injective hEq1
        have hpP' : p ∈ P := hpEq1 ▸ hpP
        obtain ⟨hπF, hπPred⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hπh
        obtain ⟨hπA, hπE⟩ := ZFSet.mem_predRel_iff.mp hπPred
        have hπ'Eq : π' = ZFSet.zfApp F π.1 := by
          rw [hπEq]
          exact (ZFSet.zfApp_eq_of_pair_mem hFpf hπF).symm
        exact ⟨π.1, p, ⟨hpG, hpP'⟩, hpEq2 ▸ hπa,
          by rw [hπ'Eq, ih ⟨π.1, hπA⟩ hπE]⟩
      · rintro ⟨π, p, ⟨hpG, hpP⟩, hπa, rfl⟩
        have haTr := ZFSet.isTransitive_trcl {τ}
        have hpairA : ZFSet.pair π p ∈ A := haTr a.1 a.2 hπa
        have hπA : π ∈ A := haTr {π} (haTr (ZFSet.pair π p) hpairA (hsingMemPair π p))
          (ZFSet.mem_singleton.mpr rfl)
        have hπE : ZFSet.pair π a.1 ∈ E := ZFSet.mem_sep.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨hπA, a.2⟩,
            ⟨π, htr.mem_of_mem hAM hπA⟩, ⟨a.1, htr.mem_of_mem hAM a.2⟩,
            ⟨p, htr.mem_of_mem hPM hpP⟩, rfl, hπa⟩
        have hπPred : π ∈ ZFSet.predRel A E a.1 := ZFSet.mem_predRel_iff.mpr ⟨hπA, hπE⟩
        have hπh : ZFSet.pair π (ZFSet.zfApp F π) ∈
            ZFSet.zfRestrict F (ZFSet.predRel A E a.1) :=
          ZFSet.pair_mem_zfRestrict_iff.mpr
            ⟨ZFSet.pair_zfApp_mem (hFdom.symm ▸ hπA), hπPred⟩
        refine ⟨ZFSet.zfApp F π, p, hpG, ?_, ih ⟨π, hπA⟩ hπE⟩
        rw [hrec, ZFSet.mem_sep]
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pfa_mem_ran_i.mpr ⟨π, hπh⟩, hpP⟩,
          ⟨π, htr.mem_of_mem hAM hπA⟩, ⟨ZFSet.zfApp F π, hM.zfApp_mem hFM⟩,
          ⟨p, htr.mem_of_mem hPM hpP⟩, rfl, hπh, hπa⟩
  exact hval ⟨τ, hτA⟩

/-- Restriction of a generic filter `G` on `csPoset F κSet` to stage `α ≤ κSet`. -/
def iterFilter (G : Set ZFSet.{u}) (F α : ZFSet.{u}) : Set ZFSet.{u} :=
  {p | p ∈ G ∧ p ∈ csPoset F α}

@[simp]
theorem mem_iterFilter_iff {G : Set ZFSet.{u}} {F α p : ZFSet.{u}} :
    p ∈ iterFilter G F α ↔ p ∈ G ∧ p ∈ csPoset F α := Iff.rfl

theorem IsClassCSIter.iterFilter_isGenericFilter {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hα : α ∈ insert κSet κSet) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (csPoset F κSet) (csLe F κSet) ∅ G) :
    M.IsGenericFilter (csPoset F α) (csLe F α) ∅ (iterFilter G F α) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hκA : κSet ∈ insert κSet κSet := ZFSet.mem_insert κSet κSet
  have hαSub : α ⊆ κSet := by
    rcases ZFSet.mem_insert_iff.mp hα with rfl | hακ
    · exact fun _ h ↦ h
    · exact fun _ hz ↦ hκOrd.isTransitive α hακ hz
  have hαM : α ∈ M := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  have hPα := (hPos α hα).1
  have hResMem : ∀ p ∈ G, ZFSet.zfRestrict p α ∈ iterFilter G F α := fun p hpG ↦ by
    have hp := hG.1 p hpG
    have hres := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hα hκA hp
    have hle : ZFSet.pair p (ZFSet.zfRestrict p α) ∈ csLe F κSet :=
      hF.pair_mem_csLe_of_zfRestrict hzf hFM hκOrd hα hκA hαSub hp hres (hPα.2.2.1 _ hres)
    exact ⟨hG.2.2.1 p hpG _ (hF.csPoset_mono hzf hFM hκOrd hα hκA hαSub hres) hle, hres⟩
  refine ⟨fun _ h ↦ h.2, ⟨hG.2.1, hPα.1⟩, fun q hq p hp hqp ↦ ?_,
    fun p₁ hp₁ p₂ hp₂ ↦ ?_, fun D hDM hDsub hDdense ↦ ?_⟩
  · exact ⟨hG.2.2.1 q hq.1 p (hF.csPoset_mono hzf hFM hκOrd hα hκA hαSub hp)
      (hF.csLe_mono hzf hFM hκOrd hα hκA hαSub hqp), hp⟩
  · obtain ⟨q, hqG, hq1, hq2⟩ := hG.2.2.2.1 p₁ hp₁.1 p₂ hp₂.1
    have h1pf := ((hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hp₁.2).2.1
    have h1dom := ((hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hp₁.2).2.2.1
    have h2pf := ((hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hp₂.2).2.1
    have h2dom := ((hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hp₂.2).2.2.1
    refine ⟨ZFSet.zfRestrict q α, hResMem q hqG, ?_, ?_⟩
    · rw [← zfRestrict_eq_self_of_zfDom_subset h1pf h1dom]
      exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hα hκA hq1
    · rw [← zfRestrict_eq_self_of_zfDom_subset h2pf h2dom]
      exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hα hκA hq2
  · let D' := (csPoset F κSet).sep fun p ↦ ZFSet.zfRestrict p α ∈ D
    have hD'M : D' ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h ↦ ⟨⟨ZFSet.zfRestrict (xs 0).1 α,
            hzf.zfRestrict_mem (xs 0).2 hαM⟩, rfl, h⟩,
          fun ⟨_, hr, h⟩ ↦ hr ▸ h⟩) <|
        ModelDef.ex (((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix
          ⟨α, hαM⟩).relabel ![1, 0]).and (ModelDef.of_mem_const 0 ⟨D, hDM⟩))).sep_mem htr
        hzf.satisfiesComprehension (hF.stage_mem hκA).1
    have hD'dense : ∀ p ∈ csPoset F κSet, ∃ d ∈ D', ZFSet.pair d p ∈ csLe F κSet := by
      intro p hp
      obtain ⟨r, hrD, hrle⟩ := hDdense (ZFSet.zfRestrict p α)
        (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hα hκA hp)
      have hrP := hDsub hrD
      obtain ⟨_, hrpf, hrdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hα).mp hrP
      refine ⟨iterPatch r p α, ZFSet.mem_sep.mpr
        ⟨hF.iterPatch_mem_csPoset hM hFM hκOrd hα hκA hαSub hrP hp, ?_⟩,
        hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hα hκA hαSub hrP hp hrle⟩
      rw [zfRestrict_iterPatch_eq hrpf hrdom]
      exact hrD
    obtain ⟨p, hpG, hpD'⟩ := hG.2.2.2.2 D' hD'M ZFSet.sep_subset hD'dense
    exact ⟨ZFSet.zfRestrict p α, hResMem p hpG, (ZFSet.mem_sep.mp hpD').2⟩

theorem IsClassCSIter.genericExtension_iterFilter_subset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α : ZFSet.{u}} (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα : α ∈ insert κSet κSet) (G : Set ZFSet.{u}) :
    M.genericExtension (iterFilter G F α) ⊆ M.genericExtension G := by
  rintro _ ⟨τ, hτM, rfl⟩
  obtain ⟨τ', hτ'M, hτ'Eq⟩ := hM.exists_cleanName (hF.stage_mem hα).1 hτM
  exact ⟨τ', hτ'M, hτ'Eq G⟩

/-- Explicit `csPoset F κSet`-name for the stage-`α` generic filter `H_α` over `M[G_α]`. -/
noncomputable def iterStageGenericName (F κSet α : ZFSet.{u}) : ZFSet.{u} :=
  ((ZFSet.iUnion fun a : csStageQ F α ↦ {ZFSet.checkName (∅ : ZFSet.{u}) a.1}).prod
    (csPoset F κSet)).sep fun w ↦
    ∃ a ∈ csStageQ F α, ∃ p ∈ csPoset F κSet,
      w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) a) p ∧
      ∃ σ, ZFSet.pair α σ ∈ p ∧
        ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
          (ZFSet.pfaPairN (∅ : ZFSet.{u}) σ (ZFSet.checkName (∅ : ZFSet.{u}) a))
          (csStageLe F α)

@[simp]
theorem mem_iterStageGenericName_iff {F κSet α w : ZFSet.{u}} :
    w ∈ iterStageGenericName F κSet α ↔
      ∃ a ∈ csStageQ F α, ∃ p ∈ csPoset F κSet,
        w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) a) p ∧
        ∃ σ, ZFSet.pair α σ ∈ p ∧
          ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
            (ZFSet.pfaPairN (∅ : ZFSet.{u}) σ (ZFSet.checkName (∅ : ZFSet.{u}) a))
            (csStageLe F α) := by
  simp only [iterStageGenericName, ZFSet.mem_sep, ZFSet.mem_prod, ZFSet.mem_iUnion,
    ZFSet.mem_singleton]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨a, ha, p, hp, rfl, h⟩
    exact ⟨⟨ZFSet.checkName ∅ a, ⟨⟨a, ha⟩, rfl⟩, p, hp, rfl⟩,
      a, ha, p, hp, rfl, h⟩

theorem IsClassCSIter.iterStageGenericName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α : ZFSet.{u}} (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hα : α ∈ insert κSet κSet) :
    iterStageGenericName F κSet α ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hκA : κSet ∈ insert κSet κSet := ZFSet.mem_insert κSet κSet
  have hαM : α ∈ M := htr.mem_of_mem (hM.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hα)
  have hPκM := (hF.stage_mem hκA).1
  obtain ⟨hPαM, hleαM, hQαM, hleDαM⟩ := hF.stage_mem hα
  have hBaseM : (ZFSet.iUnion fun a : csStageQ F α ↦
      {ZFSet.checkName (∅ : ZFSet.{u}) a.1}).prod (csPoset F κSet) ∈ M :=
    hM.ordNameBase_mem hPκM hQαM
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hM.exists_checkName_func hrud.empty_mem hQαM
  have hDef : ModelDef M 1 fun xs ↦
      ∃ a ∈ csStageQ F α, ∃ p ∈ csPoset F κSet,
        (xs 0).1 = ZFSet.pair (ZFSet.checkName ∅ a) p ∧
        ∃ σ, ZFSet.pair α σ ∈ p ∧
          ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
            (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) (csStageLe F α) := by
    refine ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, p, hp, hw, σ, hασ, hfor⟩
        have haM := htr.mem_of_mem hQαM ha
        have hpM := htr.mem_of_mem hPκM hp
        have hcM := hM.pfa_check_mem hrud.empty_mem haM
        have hσM := pfa_pairR_mem htr (htr.mem_of_mem hpM hασ)
        exact ⟨⟨a, haM⟩, ha, ⟨p, hpM⟩, hp, ⟨_, hcM⟩, hcfval a ha, hw, ⟨σ, hσM⟩, hασ,
          ⟨_, hM.zfRestrict_mem hpM hαM⟩, rfl,
          ⟨_, hrud.pfa_pairN_mem hrud.empty_mem hσM hcM⟩, rfl, hfor⟩
      · rintro ⟨a, ha, p, hp, c, hac, hw, σ, hασ, r, hr, pr, hpr, hfor⟩
        have hcEq : c.1 = ZFSet.checkName ∅ a.1 := hcfpf.2 a.1 c.1 _ hac (hcfval a.1 ha)
        rw [hcEq] at hw hpr
        exact ⟨a.1, ha, p.1, hp, hw, σ.1, hασ, hr ▸ hpr ▸ hfor⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨csStageQ F α, hQαM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨csPoset F κSet, hPκM⟩).and <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 2 0).and <|
        ((uDef_isPair.toModelDef htr).relabel ![0, 1, 3]).and <|
      ModelDef.ex <|
        ((((uDef_pairMem.toModelDef htr).fix ⟨α, hαM⟩)).relabel ![0, 2]).and <|
      ModelDef.ex <|
        (((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨α, hαM⟩)).relabel
          ![3, 0]).and <|
      ModelDef.ex <|
        (((uDef_isPairName.toModelDef htr).fix ⟨∅, hrud.empty_mem⟩).relabel ![2, 3, 0]).and <|
        ((((((uDef_forcesMem.toModelDef hM).fix ⟨csPoset F α, hPαM⟩).fix
          ⟨csLe F α, hleαM⟩).relabel ![1, 2, 0]).fix ⟨csStageLe F α, hleDαM⟩).relabel ![1, 0])
  exact hDef.sep_mem htr hM.satisfiesComprehension hBaseM

/-- Countable-reflection helper: if `r₀` forces `fIsDense` for `(Q, leDot, Ddot)` and
`r₁ ≤ r₀` forces `τ ∈ check Q`, then some `r₃ ≤ r₁` and `a ∈ Q` satisfy
`r₃ ⊩ check a ∈ Ddot` and `r₃ ⊩ pfaPairN ∅ (check a) τ ∈ leDot`. -/
private theorem exists_forces_dense_step {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {P le Q leDot Ddot r₀ r₁ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset P le ∅) (hPM : P ∈ M) (hleM : le ∈ M) (hQM : Q ∈ M)
    (hleDotM : leDot ∈ M) (hDdotM : Ddot ∈ M) (hr₀ : r₀ ∈ P) (hr₁ : r₁ ∈ P)
    (hr₁r₀ : ZFSet.pair r₁ r₀ ∈ le) (hτM : τ ∈ M)
    (hForDense : PfaForces M P le r₀
      (fIsDense (m := 0) (Term.var (Sum.inl (0 : Fin 3)))
        (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2)))
      ![ZFSet.checkName ∅ Q, leDot, Ddot] default)
    (hτQ : ForcesMem P le r₁ τ (ZFSet.checkName ∅ Q)) :
    ∃ r₃ ∈ P, ZFSet.pair r₃ r₁ ∈ le ∧ ∃ a ∈ Q,
      ForcesMem P le r₃ (ZFSet.checkName ∅ a) Ddot ∧
      ForcesMem P le r₃ (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) τ) leDot := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hcQM : ZFSet.checkName ∅ Q ∈ M := hzf.pfa_check_mem hrud.empty_mem hQM
  have hr₀M : r₀ ∈ M := htr.mem_of_mem hPM hr₀
  have hr₁M : r₁ ∈ M := htr.mem_of_mem hPM hr₁
  let tup : Fin 9 → M :=
    ![⟨P, hPM⟩, ⟨le, hleM⟩, ⟨Q, hQM⟩, ⟨ZFSet.checkName ∅ Q, hcQM⟩,
      ⟨leDot, hleDotM⟩, ⟨Ddot, hDdotM⟩, ⟨r₀, hr₀M⟩, ⟨r₁, hr₁M⟩, ⟨τ, hτM⟩]
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tup
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let hrud₀ := hzf₀.isRudimentaryClosed
  obtain ⟨P₀, hP₀M, hjP⟩ := hcov 0
  obtain ⟨le₀, hle₀M, hjle⟩ := hcov 1
  obtain ⟨Q₀, hQ₀M, hjQ⟩ := hcov 2
  obtain ⟨cQ₀, hcQ₀M, hjcQ⟩ := hcov 3
  obtain ⟨leD₀, hleD₀M, hjleD⟩ := hcov 4
  obtain ⟨D₀, hD₀M, hjD⟩ := hcov 5
  obtain ⟨r₀', hr₀'M, hjr₀⟩ := hcov 6
  obtain ⟨r₁', hr₁'M, hjr₁⟩ := hcov 7
  obtain ⟨τ₀, hτ₀M, hjτ⟩ := hcov 8
  simp only [tup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hjP hjle hjQ hjcQ hjleD hjD hjr₀ hjr₁ hjτ
  have hje : j ∅ = ∅ :=
    (uDef_isEmpty.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨∅, hrud₀.empty_mem⟩]).mp rfl
  have hP₀ : ZFSet.IsZFForcingPoset P₀ le₀ ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨∅, hrud₀.empty_mem⟩]).mpr
      (by simpa [hjP, hjle, hje] using hP)
  have hcQ₀Eq : cQ₀ = ZFSet.checkName ∅ Q₀ :=
    (hasCheckName_iff_eq hzf₀ hQ₀M).mp <|
      (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨Q₀, hQ₀M⟩, ⟨cQ₀, hcQ₀M⟩]).mpr
        (by simpa [hjQ, hjcQ] using (hasCheckName_iff_eq hzf hQM).mpr rfl)
  have hr₀'P : r₀' ∈ P₀ :=
    ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨r₀', hr₀'M⟩, ⟨P₀, hP₀M⟩]).mpr
      (by simpa [hjr₀, hjP] using hr₀)
  have hr₁'P : r₁' ∈ P₀ :=
    ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨r₁', hr₁'M⟩, ⟨P₀, hP₀M⟩]).mpr
      (by simpa [hjr₁, hjP] using hr₁)
  have hr₁r₀' : ZFSet.pair r₁' r₀' ∈ le₀ :=
    (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨r₁', hr₁'M⟩, ⟨r₀', hr₀'M⟩, ⟨le₀, hle₀M⟩]).mpr
      (by simpa [hjr₁, hjr₀, hjle] using hr₁r₀)
  have hτ₀Q : ForcesMem P₀ le₀ r₁' τ₀ (ZFSet.checkName ∅ Q₀) :=
    hcQ₀Eq ▸ (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨r₁', hr₁'M⟩, ⟨τ₀, hτ₀M⟩,
        ⟨cQ₀, hcQ₀M⟩]).mpr
      (by simpa [hjP, hjle, hjr₁, hjτ, hjcQ] using hτQ)
  let φDense : Language.set.Formula (Fin 3) :=
    fIsDense (m := 0) (Term.var (Sum.inl (0 : Fin 3)))
      (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2))
  have hForDense₀ :
      PfaForces M₀ P₀ le₀ r₀' φDense ![ZFSet.checkName ∅ Q₀, leD₀, D₀] default := by
    let args₀ : Fin (3 + 3) → M₀ :=
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨r₀', hr₀'M⟩,
        ⟨cQ₀, hcQ₀M⟩, ⟨leD₀, hleD₀M⟩, ⟨D₀, hD₀M⟩]
    have h1 := ((uDef_forces_formula φDense).iff_of_isElementaryEmbedding
      hzf₀ hzf hj args₀).mpr (by
        have hEq : (fun i : Fin 3 ↦ j (args₀ ⟨3 + i.1, by omega⟩).1) =
            ![ZFSet.checkName ∅ Q, leDot, Ddot] := by
          funext i; fin_cases i <;> simpa [args₀] using ‹_›
        simpa [args₀, hjP, hjle, hjr₀, hEq] using hForDense)
    have hEq0 : (fun i : Fin 3 ↦ (args₀ ⟨3 + i.1, by omega⟩).1) =
        ![ZFSet.checkName ∅ Q₀, leD₀, D₀] := by
      funext i; fin_cases i <;> simp [args₀, hcQ₀Eq]
    simpa [args₀, hEq0] using h1
  obtain ⟨G₀, hr₁G₀, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hr₁'P
  have hr₀G₀ : r₀' ∈ G₀ := hG₀.2.2.1 r₁' hr₁G₀ r₀' hr₀'P hr₁r₀'
  have hDenseVal :
      IsModelDenseSubset Q₀ (ZFSet.nameVal G₀ leD₀) (ZFSet.nameVal G₀ D₀) := by
    let v₀ : Fin 3 → M₀ :=
      ![⟨ZFSet.checkName ∅ Q₀, hcQ₀Eq ▸ hcQ₀M⟩, ⟨leD₀, hleD₀M⟩, ⟨D₀, hD₀M⟩]
    have hReal := (forces_formula_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ v₀ φDense).mpr
      ⟨r₀', hr₀G₀, hForDense₀⟩
    have hR := (realize_fIsDense (genericExtension_isTransitiveClass htr₀ G₀)
      (Term.var (Sum.inl (0 : Fin 3))) (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2))
      (fun i : Fin 3 ↦ ⟨ZFSet.nameVal G₀ (v₀ i).1, ⟨_, (v₀ i).2, rfl⟩⟩) default).mp hReal
    simpa [v₀, ZFSet.nameVal_checkName hG₀.2.1] using hR
  have hxQ₀ : ZFSet.nameVal G₀ τ₀ ∈ Q₀ := by
    rw [← ZFSet.nameVal_checkName hG₀.2.1 Q₀]
    exact (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hτ₀M (hcQ₀Eq ▸ hcQ₀M)).mpr
      ⟨r₁', hr₁G₀, hτ₀Q⟩
  obtain ⟨a₀, ha₀D, ha₀le⟩ := hDenseVal.2 (ZFSet.nameVal G₀ τ₀) hxQ₀
  have ha₀Q : a₀ ∈ Q₀ := hDenseVal.1 ha₀D
  have ha₀M : a₀ ∈ M₀ := htr₀.mem_of_mem hQ₀M ha₀Q
  have hca₀M : ZFSet.checkName ∅ a₀ ∈ M₀ := hzf₀.pfa_check_mem hrud₀.empty_mem ha₀M
  have hpnM : ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a₀) τ₀ ∈ M₀ :=
    hrud₀.pfa_pairN_mem hrud₀.empty_mem hca₀M hτ₀M
  obtain ⟨s₁, hs₁G₀, hs₁D⟩ :=
    (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hca₀M hD₀M).mp
      (by rw [ZFSet.nameVal_checkName hG₀.2.1]; exact ha₀D)
  obtain ⟨s₂, hs₂G₀, hs₂le⟩ :=
    (pfaMem_truth_iff hzf₀ hP₀ hP₀M hle₀M hG₀ hpnM hleD₀M).mp
      (by rw [ZFSet.pfaVal_pairName hG₀.2.1, ZFSet.nameVal_checkName hG₀.2.1]; exact ha₀le)
  obtain ⟨s₁₂, hs₁₂G₀, hs₁₂1, hs₁₂2⟩ :=
    hG₀.2.2.2.1 s₁ hs₁G₀ s₂ hs₂G₀
  obtain ⟨r₃₀, hr₃₀G₀, hr₃₀r₁, hr₃₀12⟩ :=
    hG₀.2.2.2.1 r₁' hr₁G₀ s₁₂ hs₁₂G₀
  have hr₃₀P : r₃₀ ∈ P₀ := hG₀.1 r₃₀ hr₃₀G₀
  have hr₃₀M : r₃₀ ∈ M₀ := htr₀.mem_of_mem hP₀M hr₃₀P
  have hr₃₀D : ForcesMem P₀ le₀ r₃₀ (ZFSet.checkName ∅ a₀) D₀ :=
    ForcesMem.mono hP₀ hr₃₀P
      (hP₀.2.2.2.1 r₃₀ hr₃₀P s₁₂ (hG₀.1 _ hs₁₂G₀) s₁
        (hG₀.1 _ hs₁G₀) hr₃₀12 hs₁₂1) hs₁D
  have hr₃₀le :
      ForcesMem P₀ le₀ r₃₀ (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a₀) τ₀) leD₀ :=
    ForcesMem.mono hP₀ hr₃₀P
      (hP₀.2.2.2.1 r₃₀ hr₃₀P s₁₂ (hG₀.1 _ hs₁₂G₀) s₂
        (hG₀.1 _ hs₂G₀) hr₃₀12 hs₁₂2) hs₂le
  have hjaQ : j a₀ ∈ Q :=
    hjQ ▸ ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨a₀, ha₀M⟩, ⟨Q₀, hQ₀M⟩]).mp ha₀Q
  have hjca : j (ZFSet.checkName ∅ a₀) = ZFSet.checkName ∅ (j a₀) :=
    (hasCheckName_iff_eq hzf (hj.1 a₀ ha₀M)).mp <|
      (uDef_hasCheckName.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨a₀, ha₀M⟩, ⟨ZFSet.checkName ∅ a₀, hca₀M⟩]).mp
        ((hasCheckName_iff_eq hzf₀ ha₀M).mpr rfl)
  have hjpn : j (ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a₀) τ₀) =
      ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ (j a₀)) τ := by
    have h1 := (uDef_isPairName.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨∅, hrud₀.empty_mem⟩, ⟨ZFSet.checkName ∅ a₀, hca₀M⟩, ⟨τ₀, hτ₀M⟩,
        ⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a₀) τ₀, hpnM⟩]).mp rfl
    simpa [hje, hjca, hjτ] using h1
  refine ⟨j r₃₀, ?_, ?_, j a₀, hjaQ, ?_, ?_⟩
  · exact hjP ▸ ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj
        ![⟨r₃₀, hr₃₀M⟩, ⟨P₀, hP₀M⟩]).mp hr₃₀P
  · have h1 := (uDef_pairMem.iff_of_isElementaryEmbedding htr₀ htr hj
      ![⟨r₃₀, hr₃₀M⟩, ⟨r₁', hr₁'M⟩, ⟨le₀, hle₀M⟩]).mp hr₃₀r₁
    simpa [hjr₁, hjle] using h1
  · have h1 := (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨r₃₀, hr₃₀M⟩,
        ⟨ZFSet.checkName ∅ a₀, hca₀M⟩, ⟨D₀, hD₀M⟩]).mp hr₃₀D
    simpa [hjP, hjle, hjca, hjD] using h1
  · have h1 := (uDef_forcesMem.iff_of_isElementaryEmbedding hzf₀ hzf hj
      ![⟨P₀, hP₀M⟩, ⟨le₀, hle₀M⟩, ⟨r₃₀, hr₃₀M⟩,
        ⟨ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a₀) τ₀, hpnM⟩,
        ⟨leD₀, hleD₀M⟩]).mp hr₃₀le
    simpa [hjP, hjle, hjpn, hjleD] using h1

/-- Every stage poset domain `csStageQ F α` is an ordinal when `E` has ordinal domain. -/
theorem IsClassCSIter.csStageQ_isOrdinal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F α : ZFSet.{u}} (hEM : E ∈ M)
    (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F) (hαA : α ∈ insert κSet κSet) :
    (csStageQ F α).IsOrdinal := by
  let htr := hM.isTransitiveClass
  obtain ⟨hpair, P', _, le', _, Q', hQ'M, leD', _, hy, _, hcase⟩ := hF.step_at hαA
  have hst : IsStageAt F α P' le' Q' leD' := isStageAt_iff.mpr (hy ▸ hpair)
  rw [csStageQ_of_isStageAt hF.1 hst]
  rcases hcase with ⟨_, ht⟩ | ⟨_, _, _, hsucc⟩ | ⟨_, _, hlim⟩
  · rw [((hasTrivStage_iff_eq_of_isZFModel hM).mp ht).1]
    exact ZFSet.isOrdinal_toZFSet 1
  · obtain ⟨_, _, _, _, _, _, K, hKM, _, _, _, _, hQ, _⟩ := hsucc
    rw [(hasCSColQ_iff_eq htr hEM hQ'M
      (fun _ hξ ↦ htr.mem_of_mem (hM.csColQ_mem hEM hKM) hξ)).mp hQ]
    exact csColQ_isOrdinal hEord
  · rcases hlim with ⟨_, hfp⟩ | ⟨_, ht⟩
    · exact hfp.1
    · rw [((hasTrivStage_iff_eq_of_isZFModel hM).mp ht).1]
      exact ZFSet.isOrdinal_toZFSet 1

/-- The evaluation of `iterStageGenericName F κSet α` under an `M`-generic filter `G` is
an `M[G_α]`-generic filter on `(csStageQ F α, nameVal G_α (csStageLe F α), ∅)`. -/
theorem IsClassCSIter.iterStageGeneric_isGenericFilter {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F α : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hακ : α ∈ κSet) (hQαOrd : (csStageQ F α).IsOrdinal) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (csPoset F κSet) (csLe F κSet) ∅ G) :
    (M.genericExtension (iterFilter G F α)).IsGenericFilter
      (csStageQ F α) (ZFSet.nameVal (iterFilter G F α) (csStageLe F α)) ∅
      {a | a ∈ ZFSet.nameVal G (iterStageGenericName F κSet α)} := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hκA : κSet ∈ insert κSet κSet := ZFSet.mem_insert κSet κSet
  have hαA : α ∈ insert κSet κSet := ZFSet.mem_insert_iff.mpr (.inr hακ)
  have hαSub : α ⊆ κSet := fun _ hz ↦ hκOrd.isTransitive α hακ hz
  have hαM : α ∈ M := htr.mem_of_mem (hzf.zfDom_mem hFM) (hF.zfDom_eq.symm ▸ hαA)
  obtain ⟨hPαM, hleαM, hQαM, hleDαM⟩ := hF.stage_mem hαA
  have hPκM := (hF.stage_mem hκA).1
  obtain ⟨hPα, hQα⟩ := hPos α hαA
  have hPκ := (hPos κSet hκA).1
  let Gα := iterFilter G F α
  have hGα : M.IsGenericFilter (csPoset F α) (csLe F α) ∅ Gα :=
    hF.iterFilter_isGenericFilter hM hFM hκOrd hPos hαA hG
  have hResGα : ∀ p ∈ G, ZFSet.zfRestrict p α ∈ Gα := fun p hpG ↦ by
    have hp := hG.1 p hpG
    have hres := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hκA hp
    have hle := hF.pair_mem_csLe_of_zfRestrict hzf hFM hκOrd hαA hκA hαSub hp hres
      (hPα.2.2.1 _ hres)
    exact ⟨hG.2.2.1 p hpG _ (hF.csPoset_mono hzf hFM hκOrd hαA hκA hαSub hres) hle, hres⟩
  have hHmem : ∀ a, a ∈ ZFSet.nameVal G (iterStageGenericName F κSet α) ↔
      a ∈ csStageQ F α ∧ ∃ p ∈ G, ∃ σ, ZFSet.pair α σ ∈ p ∧
        ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
          (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) (csStageLe F α) := by
    intro a
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨c, p, hpG, hmem, rfl⟩
      obtain ⟨a', ha'Q, p', _, hEq, σ, hασ, hfor⟩ := mem_iterStageGenericName_iff.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rw [ZFSet.nameVal_checkName hG.2.1]
      exact ⟨ha'Q, p, hpG, σ, hασ, hfor⟩
    · rintro ⟨haQ, p, hpG, σ, hασ, hfor⟩
      exact ⟨ZFSet.checkName ∅ a, p, hpG,
        mem_iterStageGenericName_iff.mpr ⟨a, haQ, p, hG.1 p hpG, rfl, σ, hασ, hfor⟩,
        ZFSet.nameVal_checkName hG.2.1 a⟩
  refine ⟨fun a ha ↦ ((hHmem a).mp ha).1, ?_, ?_, ?_, ?_⟩
  · -- `∅ ∈ H_α`: first meet the dense set `{p ∈ P_κ | α ∈ pfaDm p}`.
    let Dα := (csPoset F κSet).sep fun p ↦ α ∈ ZFSet.pfaDm p
    have hDαM : Dα ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h ↦ ⟨⟨ZFSet.pfaDm (xs 0).1, hzf.zfDom_mem (xs 0).2⟩, rfl, h⟩,
          fun ⟨_, hd, h⟩ ↦ hd ▸ h⟩) <|
        ModelDef.ex (((uDef_isDom.toModelDef htr).relabel ![1, 0]).and
          (ModelDef.of_const_mem ⟨α, hαM⟩ 0))).sep_mem htr hzf.satisfiesComprehension hPκM
    have hDαDense : ∀ p ∈ csPoset F κSet, ∃ d ∈ Dα, ZFSet.pair d p ∈ csLe F κSet := by
      intro p hp
      by_cases hαp : α ∈ ZFSet.pfaDm p
      · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, hαp⟩, hPκ.2.2.1 p hp⟩
      · have hσ := checkName_mem_ordNameSpace hzf hPα.1 hQαOrd hQαM hQα.1
        have hfor := (forcesMem_checkName_iff hPα hPα.1).mpr hQα.1
        refine ⟨iterOverwrite p α (ZFSet.checkName ∅ ∅),
          ZFSet.mem_sep.mpr ⟨hF.iterOverwrite_mem_csPoset hM hFM hκOrd hκA hακ hp hσ hfor,
            by rw [zfDom_iterOverwrite]; exact ZFSet.mem_insert α _⟩,
          hF.iterOverwrite_pair_mem_csLe hM hFM hκOrd hPos hκA hακ hp hσ hfor fun τ hατ ↦
            (hαp (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hατ⟩)).elim⟩
    obtain ⟨p, hpG, hpDα⟩ := hG.2.2.2.2 Dα hDαM ZFSet.sep_subset hDαDense
    obtain ⟨σ, hασ⟩ := ZFSet.pfa_mem_dom_i.mp (ZFSet.mem_sep.mp hpDα).2
    have hσQ := ForcesMem.mono hPα (hResGα p hpG).2 (hPα.2.2.2.2 _ (hResGα p hpG).2)
      (((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 p hpG)).2.2.2.2 α σ hασ).2.2
    exact (hHmem ∅).mpr ⟨hQα.1, p, hpG, σ, hασ, hQα.forcesMem_top hPα hσQ⟩
  · -- Upward closed in `(Q_α, nameVal G_α leDot_α)`.
    intro a ha b hbQ hab
    obtain ⟨haQ, p, hpG, σ, hασ, hfor1⟩ := (hHmem a).mp ha
    have haM := htr.mem_of_mem hQαM haQ
    have hbM := htr.mem_of_mem hQαM hbQ
    have hpairM : ZFSet.pfaPairN ∅ (ZFSet.checkName ∅ a) (ZFSet.checkName ∅ b) ∈ M :=
      hrud.pfa_pairN_mem hrud.empty_mem (hzf.pfa_check_mem hrud.empty_mem haM)
        (hzf.pfa_check_mem hrud.empty_mem hbM)
    obtain ⟨r, hrGα, hfor2⟩ :=
      (pfaMem_truth_iff hzf hPα hPαM hleαM hGα hpairM hleDαM).mp
        (by rw [ZFSet.pfaVal_pairName hGα.2.1, ZFSet.nameVal_checkName hGα.2.1,
          ZFSet.nameVal_checkName hGα.2.1]; exact hab)
    obtain ⟨q, hqG, hqp, hqr⟩ := hG.2.2.2.1 p hpG r hrGα.1
    obtain ⟨σ', hασ', hfor0⟩ :=
      ((hF.pair_mem_csLe_iff hzf hFM hκOrd hκA).mp hqp).2.2 α σ hασ
    have hqα := (hResGα q hqG).2
    have hqpα := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hκA hqp
    have hqrα : ZFSet.pair (ZFSet.zfRestrict q α) r ∈ csLe F α := by
      have hrpf := ((hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hrGα.2).2.1
      have hrdom := ((hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hrGα.2).2.2.1
      rw [← zfRestrict_eq_self_of_zfDom_subset hrpf hrdom]
      exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hκA hqr
    have hσ'Q := ForcesMem.mono hPα hqα (hPα.2.2.2.2 _ hqα)
      (((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 q hqG)).2.2.2.2 α σ' hασ').2.2
    have hσQ := ForcesMem.mono hPα hqα (hPα.2.2.2.2 _ hqα)
      (((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 p hpG)).2.2.2.2 α σ hασ).2.2
    have haQ' := (forcesMem_checkName_iff hPα hqα).mpr haQ
    have hbQ' := (forcesMem_checkName_iff hPα hqα).mpr hbQ
    have hstep1 :=
      hQα.forcesMem_trans hPα hσ'Q hσQ haQ' hfor0 (ForcesMem.mono hPα hqα hqpα hfor1)
    have hstep2 :=
      hQα.forcesMem_trans hPα hσ'Q haQ' hbQ' hstep1 (ForcesMem.mono hPα hqα hqrα hfor2)
    exact (hHmem b).mpr ⟨hbQ, q, hqG, σ', hασ', hstep2⟩
  · -- Directed in `(Q_α, nameVal G_α leDot_α)`.
    intro a₁ ha₁ a₂ ha₂
    obtain ⟨ha₁Q, p₁, hp₁G, σ₁, hασ₁, hfor1⟩ := (hHmem a₁).mp ha₁
    obtain ⟨ha₂Q, p₂, hp₂G, σ₂, hασ₂, hfor2⟩ := (hHmem a₂).mp ha₂
    obtain ⟨q, hqG, hqp₁, hqp₂⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    obtain ⟨σ, hασ, hq1⟩ :=
      ((hF.pair_mem_csLe_iff hzf hFM hκOrd hκA).mp hqp₁).2.2 α σ₁ hασ₁
    obtain ⟨σ', hασ', hq2⟩ :=
      ((hF.pair_mem_csLe_iff hzf hFM hκOrd hκA).mp hqp₂).2.2 α σ₂ hασ₂
    have hqpf := ((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 q hqG)).2.1
    have hσEq : σ' = σ := hqpf.2 α σ' σ hασ' hασ
    rw [hσEq] at hq2
    have hqα := hResGα q hqG
    have hσM : σ ∈ M := pfa_pairR_mem htr (htr.mem_of_mem
      (htr.mem_of_mem (hF.stage_mem hκA).1 (hG.1 q hqG)) hασ)
    have hσQ0 :=
      (((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 q hqG)).2.2.2.2 α σ hασ).2.2
    have hσQ := ForcesMem.mono hPα hqα.2 (hPα.2.2.2.2 _ hqα.2) hσQ0
    have hσ₁Q := ForcesMem.mono hPα hqα.2 (hPα.2.2.2.2 _ hqα.2)
      (((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 p₁ hp₁G)).2.2.2.2 α σ₁ hασ₁).2.2
    have hσ₂Q := ForcesMem.mono hPα hqα.2 (hPα.2.2.2.2 _ hqα.2)
      (((hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp (hG.1 p₂ hp₂G)).2.2.2.2 α σ₂ hασ₂).2.2
    have hqa1 := hQα.forcesMem_trans hPα hσQ hσ₁Q
      ((forcesMem_checkName_iff hPα hqα.2).mpr ha₁Q) hq1
      (ForcesMem.mono hPα hqα.2 (hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hκA hqp₁) hfor1)
    have hqa2 := hQα.forcesMem_trans hPα hσQ hσ₂Q
      ((forcesMem_checkName_iff hPα hqα.2).mpr ha₂Q) hq2
      (ForcesMem.mono hPα hqα.2 (hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hκA hqp₂) hfor2)
    let c := ZFSet.nameVal Gα σ
    have hcQ : c ∈ csStageQ F α := by
      rw [← ZFSet.nameVal_checkName hGα.2.1 (csStageQ F α)]
      exact (pfaMem_truth_iff hzf hPα hPαM hleαM hGα hσM
        (hzf.pfa_check_mem hrud.empty_mem hQαM)).mpr ⟨∅, hGα.2.1, hσQ0⟩
    have hcM := htr.mem_of_mem hQαM hcQ
    have hccM := hzf.pfa_check_mem hrud.empty_mem hcM
    obtain ⟨r, hrGα, hrEq⟩ := (pfaEq_truth_iff hzf hPα hPαM hleαM hGα hσM hccM).mp
      (ZFSet.nameVal_checkName hGα.2.1 c).symm
    obtain ⟨q', hq'G, hq'q, hq'r⟩ := hG.2.2.2.1 q hqG r hrGα.1
    obtain ⟨σ'', hασ'', hq'σ⟩ :=
      ((hF.pair_mem_csLe_iff hzf hFM hκOrd hκA).mp hq'q).2.2 α σ hασ
    have hq'α := (hResGα q' hq'G).2
    have hq'rα : ZFSet.pair (ZFSet.zfRestrict q' α) r ∈ csLe F α := by
      have hrpf := ((hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hrGα.2).2.1
      have hrdom := ((hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hrGα.2).2.2.1
      rw [← zfRestrict_eq_self_of_zfDom_subset hrpf hrdom]
      exact hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hαA hκA hq'r
    have hrEq' := ForcesEq.mono hPα hq'α hq'rα hrEq
    have hpairEq : ForcesEq (csPoset F α) (csLe F α) (ZFSet.zfRestrict q' α)
        (ZFSet.pfaPairN ∅ σ'' σ) (ZFSet.pfaPairN ∅ σ'' (ZFSet.checkName ∅ c)) :=
      forcesEq_pairName hPα (forcesEq_refl hPα hq'α) hrEq'
    have hca1 : ZFSet.pair c a₁ ∈ ZFSet.nameVal Gα (csStageLe F α) := by
      have h1 := (pfaMem_truth_iff hzf hPα hPαM hleαM hGα
        (hrud.pfa_pairN_mem hrud.empty_mem hσM (hzf.pfa_check_mem hrud.empty_mem
          (htr.mem_of_mem hQαM ha₁Q))) hleDαM).mpr ⟨ZFSet.zfRestrict q α, hqα, hqa1⟩
      rw [ZFSet.pfaVal_pairName hGα.2.1, ZFSet.nameVal_checkName hGα.2.1] at h1
      exact h1
    have hca2 : ZFSet.pair c a₂ ∈ ZFSet.nameVal Gα (csStageLe F α) := by
      have h1 := (pfaMem_truth_iff hzf hPα hPαM hleαM hGα
        (hrud.pfa_pairN_mem hrud.empty_mem hσM (hzf.pfa_check_mem hrud.empty_mem
          (htr.mem_of_mem hQαM ha₂Q))) hleDαM).mpr ⟨ZFSet.zfRestrict q α, hqα, hqa2⟩
      rw [ZFSet.pfaVal_pairName hGα.2.1, ZFSet.nameVal_checkName hGα.2.1] at h1
      exact h1
    exact ⟨c, (hHmem c).mpr ⟨hcQ, q', hq'G, σ'', hασ'',
      ForcesMem.congr_left hPα hpairEq hq'σ⟩, hca1, hca2⟩
  · -- Meets every dense `D ∈ M[G_α]` of `(Q_α, nameVal G_α leDot_α)`.
    intro D hDMG hDsub hDdense
    obtain ⟨Ddot, hDdotM, rfl⟩ := hDMG
    let φDense : Language.set.Formula (Fin 3) :=
      fIsDense (m := 0) (Term.var (Sum.inl (0 : Fin 3)))
        (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2))
    have hcQM := hzf.pfa_check_mem hrud.empty_mem hQαM
    let vM : Fin 3 → M :=
      ![⟨ZFSet.checkName ∅ (csStageQ F α), hcQM⟩,
        ⟨csStageLe F α, hleDαM⟩, ⟨Ddot, hDdotM⟩]
    have hReal : φDense.Realize
        (fun i : Fin 3 ↦ (⟨ZFSet.nameVal Gα (vM i).1,
          (mem_genericExtension_iff.mpr ⟨_, (vM i).2, rfl⟩)⟩ :
          M.genericExtension Gα)) := by
      have hR := (realize_fIsDense (genericExtension_isTransitiveClass htr Gα)
        (Term.var (Sum.inl (0 : Fin 3))) (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2))
        (fun i : Fin 3 ↦ ⟨ZFSet.nameVal Gα (vM i).1,
          mem_genericExtension_iff.mpr ⟨_, (vM i).2, rfl⟩⟩)
        (default : Fin 0 → M.genericExtension Gα)).mpr
      apply hR
      simpa [vM, ZFSet.nameVal_checkName hGα.2.1] using
        (⟨hDsub, hDdense⟩ : IsModelDenseSubset (csStageQ F α)
          (ZFSet.nameVal Gα (csStageLe F α)) (ZFSet.nameVal Gα Ddot))
    obtain ⟨r₀, hr₀Gα, hForDense⟩ :=
      (forces_formula_truth_iff hzf hPα hPαM hleαM hGα vM φDense).mp hReal
    have hForDense' : PfaForces M (csPoset F α) (csLe F α) r₀ φDense
        ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α, Ddot] default := by
      have hEqv : (fun a : Fin 3 ↦ (vM a).1) =
          ![ZFSet.checkName ∅ (csStageQ F α), csStageLe F α, Ddot] := by
        funext i; fin_cases i <;> rfl
      exact hEqv ▸ hForDense
    have hr₀M := htr.mem_of_mem hPαM hr₀Gα.2
    obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func hrud.empty_mem hQαM
    let E := (csPoset F κSet).sep fun p ↦
      ¬ IsModelCompat (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α) r₀ ∨
      ∃ a ∈ csStageQ F α, ∃ σ, ZFSet.pair α σ ∈ p ∧
        ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
          (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) (csStageLe F α) ∧
        ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α)
          (ZFSet.checkName ∅ a) Ddot
    have hEM : E ∈ M := by
      have hPart1 : ModelDef M 1 fun xs ↦
          ¬ IsModelCompat (csPoset F α) (csLe F α) (ZFSet.zfRestrict (xs 0).1 α) r₀ :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨fun h ↦ ⟨⟨ZFSet.zfRestrict (xs 0).1 α,
              hzf.zfRestrict_mem (xs 0).2 hαM⟩, rfl, h⟩,
            fun ⟨_, hr, h⟩ ↦ hr ▸ h⟩) <|
          ModelDef.ex <|
            (((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨α, hαM⟩)).relabel
              ![1, 0]).and <|
            ((((((uDef_isModelCompat.toModelDef htr).fix ⟨csPoset F α, hPαM⟩).fix
              ⟨csLe F α, hleαM⟩).relabel ![1, 0]).fix ⟨r₀, hr₀M⟩).not).relabel ![0]
      have hPart2 : ModelDef M 1 fun xs ↦
          ∃ a ∈ csStageQ F α, ∃ σ, ZFSet.pair α σ ∈ (xs 0).1 ∧
            ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict (xs 0).1 α)
              (ZFSet.pfaPairN ∅ σ (ZFSet.checkName ∅ a)) (csStageLe F α) ∧
            ForcesMem (csPoset F α) (csLe F α) (ZFSet.zfRestrict (xs 0).1 α)
              (ZFSet.checkName ∅ a) Ddot :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          constructor
          · rintro ⟨a, ha, σ, hασ, hf1, hf2⟩
            have haM := htr.mem_of_mem hQαM ha
            have hcM := hzf.pfa_check_mem hrud.empty_mem haM
            have hσM := pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 hασ)
            exact ⟨⟨a, haM⟩, ha, ⟨σ, hσM⟩, hασ, ⟨_, hcM⟩, hcfval a ha,
              ⟨_, hzf.zfRestrict_mem (xs 0).2 hαM⟩, rfl,
              ⟨_, hrud.pfa_pairN_mem hrud.empty_mem hσM hcM⟩, rfl, hf1, hf2⟩
          · rintro ⟨a, ha, σ, hασ, c, hac, r, hr, pr, hpr, hf1, hf2⟩
            have hcEq : c.1 = ZFSet.checkName ∅ a.1 := hcfpf.2 a.1 c.1 _ hac (hcfval a.1 ha)
            rw [hcEq] at hpr hf2
            exact ⟨a.1, ha, σ.1, hασ, hr ▸ hpr ▸ hf1, hr ▸ hf2⟩) <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨csStageQ F α, hQαM⟩).and <|
          ModelDef.ex <|
            ((((uDef_pairMem.toModelDef htr).fix ⟨α, hαM⟩)).relabel ![0, 2]).and <|
          ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 2 0).and <|
          ModelDef.ex <|
            (((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨α, hαM⟩)).relabel
              ![4, 0]).and <|
          ModelDef.ex <|
            (((uDef_isPairName.toModelDef htr).fix ⟨∅, hrud.empty_mem⟩).relabel
              ![3, 2, 0]).and <|
            ((((((uDef_forcesMem.toModelDef hzf).fix ⟨csPoset F α, hPαM⟩).fix
              ⟨csLe F α, hleαM⟩).relabel ![1, 2, 0]).fix
              ⟨csStageLe F α, hleDαM⟩).relabel ![1, 0]).and <|
            (((((uDef_forcesMem.toModelDef hzf).fix ⟨csPoset F α, hPαM⟩).fix
              ⟨csLe F α, hleαM⟩).relabel ![1, 2, 0]).fix ⟨Ddot, hDdotM⟩).relabel ![1, 2]
      exact (hPart1.or hPart2).sep_mem htr hzf.satisfiesComprehension hPκM
    have hEDense : ∀ p ∈ csPoset F κSet, ∃ d ∈ E, ZFSet.pair d p ∈ csLe F κSet := by
      intro p hp
      by_cases hcomp : IsModelCompat (csPoset F α) (csLe F α) (ZFSet.zfRestrict p α) r₀
      · obtain ⟨_, _, r₁, hr₁P, hr₁p, hr₁r₀⟩ := hcomp
        have hstep : ∀ τ ∈ M, ForcesMem (csPoset F α) (csLe F α) r₁ τ
              (ZFSet.checkName ∅ (csStageQ F α)) →
            (∀ τ', ZFSet.pair α τ' ∈ p → τ' = τ) →
            ∃ q ∈ E, ZFSet.pair q p ∈ csLe F κSet := fun τ hτM hτQ hαeq ↦ by
          obtain ⟨r₃, hr₃P, hr₃r₁, a, haQ, hfaD, hfale⟩ :=
            exists_forces_dense_step hM hPα hPαM hleαM hQαM hleDαM hDdotM
              hr₀Gα.2 hr₁P hr₁r₀ hτM hForDense' hτQ
          have hr₃p : ZFSet.pair r₃ (ZFSet.zfRestrict p α) ∈ csLe F α :=
            hPα.2.2.2.1 r₃ hr₃P r₁ hr₁P _
              (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hαA hκA hp) hr₃r₁ hr₁p
          let p' := iterPatch r₃ p α
          have hp' : p' ∈ csPoset F κSet :=
            hF.iterPatch_mem_csPoset hM hFM hκOrd hαA hκA hαSub hr₃P hp
          have hp'le : ZFSet.pair p' p ∈ csLe F κSet :=
            hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hαA hκA hαSub hr₃P hp hr₃p
          obtain ⟨_, hr₃pf, hr₃dom, _, _⟩ :=
            (hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hr₃P
          have hp'res : ZFSet.zfRestrict p' α = r₃ := zfRestrict_iterPatch_eq hr₃pf hr₃dom
          have hσ := checkName_mem_ordNameSpace hzf hPα.1 hQαOrd hQαM haQ
          have hfor := (forcesMem_checkName_iff hPα hPα.1).mpr haQ
          let q := iterOverwrite p' α (ZFSet.checkName ∅ a)
          have hqP : q ∈ csPoset F κSet :=
            hF.iterOverwrite_mem_csPoset hM hFM hκOrd hκA hακ hp' hσ hfor
          have hqle' : ZFSet.pair q p' ∈ csLe F κSet :=
            hF.iterOverwrite_pair_mem_csLe hM hFM hκOrd hPos hκA hακ hp' hσ hfor
              fun τ' hατ' ↦ by
                rw [hp'res]
                rcases pair_mem_iterPatch_iff.mp hατ' with h | ⟨hαp, _⟩
                · exact (ZFSet.mem_irrefl α (hr₃dom (ZFSet.pfa_mem_dom_i.mpr ⟨τ', h⟩))).elim
                · rw [hαeq τ' hαp]; exact hfale
          have hqres : ZFSet.zfRestrict q α = r₃ :=
            zfRestrict_iterOverwrite_self.trans hp'res
          have hqE : q ∈ E := ZFSet.mem_sep.mpr ⟨hqP, .inr ⟨a, haQ, ZFSet.checkName ∅ a,
            pair_mem_iterOverwrite_iff.mpr (.inl ⟨rfl, rfl⟩),
            hqres ▸ hQα.forcesMem_refl hPα ((forcesMem_checkName_iff hPα hr₃P).mpr haQ),
            hqres ▸ hfaD⟩⟩
          exact ⟨q, hqE, hPκ.2.2.2.1 q hqP p' hp' p hp hqle' hp'le⟩
        by_cases hαp : α ∈ ZFSet.pfaDm p
        · obtain ⟨τ, hατ⟩ := ZFSet.pfa_mem_dom_i.mp hαp
          obtain ⟨hpM, hppf, _, _, hpcoord⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hκA).mp hp
          exact hstep τ (pfa_pairR_mem htr (htr.mem_of_mem hpM hατ))
            (ForcesMem.mono hPα hr₁P (hPα.2.2.2.2 _ hr₁P) (hpcoord α τ hατ).2.2)
            fun τ' hατ' ↦ hppf.2 α τ' τ hατ' hατ
        · exact hstep (ZFSet.checkName ∅ ∅) (hzf.pfa_check_mem hrud.empty_mem hrud.empty_mem)
            ((forcesMem_checkName_iff hPα hr₁P).mpr hQα.1)
            fun τ' hατ' ↦ (hαp (ZFSet.pfa_mem_dom_i.mpr ⟨τ', hατ'⟩)).elim
      · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hcomp⟩, hPκ.2.2.1 p hp⟩
    obtain ⟨p, hpG, hpE⟩ := hG.2.2.2.2 E hEM ZFSet.sep_subset hEDense
    rcases (ZFSet.mem_sep.mp hpE).2 with hncomp | ⟨a, haQ, σ, hασ, hf1, hf2⟩
    · obtain ⟨r, hrGα, hr1, hr2⟩ :=
        hGα.2.2.2.1 (ZFSet.zfRestrict p α) (hResGα p hpG) r₀ hr₀Gα
      exact (hncomp ⟨(hResGα p hpG).2, hr₀Gα.2, r, hrGα.2, hr1, hr2⟩).elim
    · refine ⟨a, (hHmem a).mpr ⟨haQ, p, hpG, σ, hασ, hf1⟩, ?_⟩
      have haM := htr.mem_of_mem hQαM haQ
      have h1 := (pfaMem_truth_iff hzf hPα hPαM hleαM hGα
        (hzf.pfa_check_mem hrud.empty_mem haM) hDdotM).mpr
        ⟨ZFSet.zfRestrict p α, hResGα p hpG, hf2⟩
      rw [ZFSet.nameVal_checkName hGα.2.1] at h1
      exact h1

end StageFactoring

end ZFClass
