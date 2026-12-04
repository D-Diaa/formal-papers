module

public import PaperLib.SetTheory.IteratedProperForcing.CollapseProps

/-!
# Canonical Ordinal Name Spaces, Mixing, and Iteration Condition Operations

This module supplies the canonical ordinal-name space and condition-manipulation primitives used by
countable-support iterated proper forcing:

1. **Canonical ordinal name spaces (`ordNameBase`, `ordNameSpace`)**:
   - `ordNameBase pSet Q`: `(checkImage ∅ Q) × pSet`.
   - `ordNameSpace M pSet Q`: `M.powersetM (ordNameBase pSet Q)`.
   - `IsZFCModel.exists_ordName_mixing`: mixes any `P`-name `τ ∈ M` forced by `p₀` to lie in
     `checkName ∅ Q` into a canonical `σ ∈ ordNameSpace M pSet Q` globally forced in
     `checkName ∅ Q` and forced equal to `τ` below `p₀`.
   - `IsZFCModel.modelCard_ordNameSpace_lt_of_isModelSupercompact` and
     `IsZFCModel.ordNameSpace_mem_rankSlice_of_isModelSupercompact`.
2. **Transitive-class definability (`HasOrdNameSpace`)**:
   - `uDef_hasOrdNameSpace`, `hasOrdNameSpace_iff_eq`, `hasOrdNameSpace_rankSlice_iff`,
     `UltCollapse.hasOrdNameSpace_N_iff`.
3. **Pure partial-function condition primitives**:
   - `iterPatch r p α`, `iterSnoc r β σ`, `iterOverwrite p β σ`, and unions `p₁ ∪ p₂`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. Canonical Ordinal Name Space and Mixing Lemma -/

section OrdNameSpace

/-- Base product `{(checkName ∅ η, p) | η ∈ Q, p ∈ pSet}` for ordinal `P`-names. -/
noncomputable def ordNameBase (pSet Q : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.iUnion fun η : Q ↦ {ZFSet.checkName (∅ : ZFSet.{u}) η.1}).prod pSet

/-- Canonical ordinal `P`-name space inside `M`: all `M`-subsets of `ordNameBase pSet Q`. -/
noncomputable def ordNameSpace (M : ZFClass.{u}) (pSet Q : ZFSet.{u}) : ZFSet.{u} :=
  M.powersetM (ordNameBase pSet Q)

@[simp]
theorem mem_ordNameBase_iff {pSet Q w : ZFSet.{u}} :
    w ∈ ordNameBase pSet Q ↔
      ∃ η ∈ Q, ∃ p ∈ pSet, w = ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) η) p := by
  simp only [ordNameBase, ZFSet.mem_prod, ZFSet.mem_iUnion, ZFSet.mem_singleton]
  constructor
  · rintro ⟨a, ⟨⟨η, hη⟩, rfl⟩, p, hp, rfl⟩
    exact ⟨η, hη, p, hp, rfl⟩
  · rintro ⟨η, hη, p, hp, rfl⟩
    exact ⟨ZFSet.checkName ∅ η, ⟨⟨η, hη⟩, rfl⟩, p, hp, rfl⟩

@[simp]
theorem mem_ordNameSpace_iff {M : ZFClass.{u}} {pSet Q σ : ZFSet.{u}} :
    σ ∈ ordNameSpace M pSet Q ↔ σ ⊆ ordNameBase pSet Q ∧ σ ∈ M :=
  mem_powersetM_iff

theorem IsZFModel.ordNameBase_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet Q : ZFSet.{u}} (hpM : pSet ∈ M) (hQM : Q ∈ M) :
    ordNameBase pSet Q ∈ M := by
  let hrud := hM.isRudimentaryClosed
  obtain ⟨cf, hcfM, hcfpf, hcfdom, hcfval⟩ := hM.exists_checkName_func hrud.empty_mem hQM
  have hEq : ordNameBase pSet Q = (ZFSet.pfaRn cf).prod pSet := by
    ext w
    rw [mem_ordNameBase_iff, ZFSet.mem_prod]
    constructor
    · rintro ⟨η, hη, p, hp, rfl⟩
      exact ⟨ZFSet.checkName ∅ η,
        ZFSet.pfa_mem_ran_i.mpr ⟨η, hcfval η hη⟩, p, hp, rfl⟩
    · rintro ⟨c, hc, p, hp, rfl⟩
      obtain ⟨η, hηc⟩ := ZFSet.pfa_mem_ran_i.mp hc
      have hηQ : η ∈ Q := hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hηc⟩
      have hcEq : c = ZFSet.checkName ∅ η := hcfpf.2 η c _ hηc (hcfval η hηQ)
      exact ⟨η, hηQ, p, hp, hcEq ▸ rfl⟩
  exact hEq ▸ hrud.prod_mem (hM.zfRan_mem hcfM) hpM

theorem IsZFModel.ordNameSpace_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet Q : ZFSet.{u}} (hpM : pSet ∈ M) (hQM : Q ∈ M) :
    ordNameSpace M pSet Q ∈ M :=
  hM.powersetM_mem (hM.ordNameBase_mem hpM hQM)

theorem checkName_mem_ordNameSpace {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet Q η : ZFSet.{u}} (heP : (∅ : ZFSet.{u}) ∈ pSet)
    (hQ : Q.IsOrdinal) (hQM : Q ∈ M) (hη : η ∈ Q) :
    ZFSet.checkName (∅ : ZFSet.{u}) η ∈ ordNameSpace M pSet Q := by
  refine mem_ordNameSpace_iff.mpr ⟨fun w hw ↦ ?_,
    hM.pfa_check_mem hM.isRudimentaryClosed.empty_mem (hM.isTransitiveClass.mem_of_mem hQM hη)⟩
  obtain ⟨ξ, hξη, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hw
  exact mem_ordNameBase_iff.mpr ⟨ξ, hQ.isTransitive η hη hξη, ∅, heP, rfl⟩

theorem ordName_mem_ordNameSpace {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet Q A h : ZFSet.{u}} (hQ : Q.IsOrdinal) (hAM : A ∈ M) (hhM : h ∈ M)
    (hAsub : A ⊆ pSet) (hhFunc : ZFSet.IsFunc A Q h) :
    ordName (∅ : ZFSet.{u}) A h ∈ ordNameSpace M pSet Q := by
  refine mem_ordNameSpace_iff.mpr ⟨fun w hw ↦ ?_,
    hM.ordName_mem hM.isRudimentaryClosed.empty_mem hAM hhM⟩
  obtain ⟨a, haA, α, haα, η, hηα, rfl⟩ := mem_ordName_iff.mp hw
  have hαQ : α ∈ Q := (ZFSet.pair_mem_prod.mp (hhFunc.1 haα)).2
  exact mem_ordNameBase_iff.mpr ⟨η, hQ.isTransitive α hαQ hηα, a, hAsub haA, rfl⟩

theorem forcesMem_ordName_checkName {pSet leSet Q A h : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hA : IsModelMaxAntichain pSet leSet A) (hhFunc : ZFSet.IsFunc A Q h) :
    ForcesMem pSet leSet ∅ (ordName (∅ : ZFSet.{u}) A h) (ZFSet.checkName ∅ Q) := by
  refine forcesMem_of_dense hP hP.1 fun q hq _ ↦ ?_
  obtain ⟨a, haA, _, _, r, hr, hrq, hra⟩ := hA.2 q hq
  obtain ⟨α, haα, _⟩ := hhFunc.2 a haA
  have hαQ : α ∈ Q := (ZFSet.pair_mem_prod.mp (hhFunc.1 haα)).2
  have hEq : ForcesEq pSet leSet r (ordName ∅ A h) (ZFSet.checkName ∅ α) :=
    ForcesEq.mono hP hr hra (forcesEq_ordName_of_pair hP hA.1 hhFunc.isZFPartialFunc haA haα)
  have hmem : ForcesMem pSet leSet r (ZFSet.checkName ∅ α) (ZFSet.checkName ∅ Q) :=
    (forcesMem_checkName_iff hP hr).mpr hαQ
  exact ⟨r, hr, hrq, ForcesMem.congr_left hP hEq.symm hmem⟩

/-- **Ordinal-Name Mixing Lemma**: any `P`-name `τ ∈ M` forced by `p₀ ∈ pSet` to lie in
`checkName ∅ Q` (for an ordinal `Q` with `∅ ∈ Q`) can be replaced by a canonical name
`σ ∈ ordNameSpace M pSet Q` globally forced in `checkName ∅ Q` and forced equal to `τ`
below `p₀`. -/
theorem IsZFCModel.exists_ordName_mixing {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q p₀ τ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (heQ : (∅ : ZFSet.{u}) ∈ Q) (hp₀ : p₀ ∈ pSet) (hτM : τ ∈ M)
    (hfor : ForcesMem pSet leSet p₀ τ (ZFSet.checkName ∅ Q)) :
    ∃ σ ∈ ordNameSpace M pSet Q,
      ForcesMem pSet leSet ∅ σ (ZFSet.checkName ∅ Q) ∧
      ForcesEq pSet leSet p₀ σ τ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have heM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hpM hp₀
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func heM hQM
  have hFeq : ModelDef M 2 fun xs ↦ ForcesEq pSet leSet (xs 0).1 τ (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ((((uDef_forcesEq.toModelDef hzf).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
        ![1, 0, 2]).fix ⟨τ, hτM⟩
  have hLeP₀ : ModelDef M 1 fun xs ↦ ZFSet.pair (xs 0).1 p₀ ∈ leSet :=
    ((mDef_pairMem_const htr ⟨leSet, hleM⟩ 1 0).fix ⟨p₀, hp₀M⟩)
  have hCompP₀ : ModelDef M 1 fun xs ↦ IsModelCompat pSet leSet (xs 0).1 p₀ :=
    ((((uDef_isModelCompat.toModelDef htr).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
      ![1, 0]).fix ⟨p₀, hp₀M⟩
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun q α ↦
    (ZFSet.pair q p₀ ∈ leSet ∧
      ∃ c, ZFSet.pair α c ∈ cf ∧ ForcesEq pSet leSet q τ c) ∨
      (¬ IsModelCompat pSet leSet q p₀ ∧ α = ∅)
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).1 (xs 1).1 := by
    have h1 : ModelDef M 2 fun xs ↦
        ∃ c, ZFSet.pair (xs 1).1 c ∈ cf ∧ ForcesEq pSet leSet (xs 0).1 τ c :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        exact ⟨fun ⟨c, hαc, hf⟩ ↦
            ⟨⟨c, pfa_pairR_mem htr (htr.mem_of_mem hcfM hαc)⟩, hαc, hf⟩,
          fun ⟨c, hαc, hf⟩ ↦ ⟨c.1, hαc, hf⟩⟩) <|
        ModelDef.ex ((mDef_pairMem_const htr ⟨cf, hcfM⟩ 2 0).and (hFeq.relabel ![1, 0]))
    exact ((hLeP₀.relabel ![0]).and h1).or <|
      ((hCompP₀.relabel ![0]).not.and ((uDef_isEmpty.toModelDef htr).relabel ![1]))
  let D := pSet.sep fun q ↦ ∃ α ∈ Q, R q α
  have hDM : D ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨α, hα, hR⟩ ↦ ⟨⟨α, htr.mem_of_mem hQM hα⟩, hα, hR⟩,
        fun ⟨α, hα, hR⟩ ↦ ⟨α.1, hα, hR⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨Q, hQM⟩).and (hRdef.relabel ![1, 0]))).sep_mem
      htr hzf.satisfiesComprehension hpM
  obtain ⟨A, hAM, hAD, hAanti, hAmax⟩ :=
    hM.exists_maxAntichain_subset hP hpM hleM hDM ZFSet.sep_subset
  have hAfull : IsModelMaxAntichain pSet leSet A := by
    refine ⟨hAanti, fun p hp ↦ ?_⟩
    by_cases hcomp : IsModelCompat pSet leSet p p₀
    · obtain ⟨_, _, r₁, hr₁, hr₁p, hr₁p₀⟩ := hcomp
      obtain ⟨r₂, hr₂, hr₂r₁, α, hαQ, hEq⟩ :=
        forcesMem_checkName_left hfor r₁ hr₁ hr₁p₀
      have hr₂p₀ : ZFSet.pair r₂ p₀ ∈ leSet :=
        hP.2.2.2.1 r₂ hr₂ r₁ hr₁ p₀ hp₀ hr₂r₁ hr₁p₀
      have hr₂p : ZFSet.pair r₂ p ∈ leSet :=
        hP.2.2.2.1 r₂ hr₂ r₁ hr₁ p hp hr₂r₁ hr₁p
      have hr₂D : r₂ ∈ D := ZFSet.mem_sep.mpr
        ⟨hr₂, α, hαQ, .inl ⟨hr₂p₀, ZFSet.checkName ∅ α, hcfval α hαQ, hEq⟩⟩
      obtain ⟨a, haA, _, _, s, hs, hsr₂, hsa⟩ := hAmax r₂ hr₂D
      exact ⟨a, haA, hp, hAanti.1 haA, s, hs,
        hP.2.2.2.1 s hs r₂ hr₂ p hp hsr₂ hr₂p, hsa⟩
    · have hpD : p ∈ D := ZFSet.mem_sep.mpr ⟨hp, ∅, heQ, .inr ⟨hcomp, rfl⟩⟩
      exact hAmax p hpD
  have htot : ∀ a ∈ A, ∃ α ∈ Q, R a α := fun a haA ↦ (ZFSet.mem_sep.mp (hAD haA)).2
  obtain ⟨h, hhM, hhFunc, hhSpec⟩ := hM.pfa_exists_choice hAM hQM hRdef htot
  refine ⟨ordName ∅ A h, ordName_mem_ordNameSpace hzf hQ hAM hhM hAanti.1 hhFunc,
    forcesMem_ordName_checkName hP hAfull hhFunc,
    forcesEq_of_dense hP hp₀ fun q hq hqp₀ ↦ ?_⟩
  obtain ⟨a, haA, _, _, r, hr, hrq, hra⟩ := hAfull.2 q hq
  obtain ⟨α, haα, _⟩ := hhFunc.2 a haA
  have hαQ : α ∈ Q := (ZFSet.pair_mem_prod.mp (hhFunc.1 haα)).2
  have hrp₀ : ZFSet.pair r p₀ ∈ leSet := hP.2.2.2.1 r hr q hq p₀ hp₀ hrq hqp₀
  have hcomp : IsModelCompat pSet leSet a p₀ := ⟨hAanti.1 haA, hp₀, r, hr, hra, hrp₀⟩
  rcases hhSpec a haA α haα with ⟨_, c, hαc, haEq⟩ | ⟨hncomp, _⟩
  · have hcEq : c = ZFSet.checkName ∅ α := hcfpf.2 α c _ hαc (hcfval α hαQ)
    have h1 : ForcesEq pSet leSet r (ordName ∅ A h) (ZFSet.checkName ∅ α) :=
      ForcesEq.mono hP hr hra (forcesEq_ordName_of_pair hP hAanti hhFunc.isZFPartialFunc haA haα)
    have h2 : ForcesEq pSet leSet r τ (ZFSet.checkName ∅ α) :=
      ForcesEq.mono hP hr hra (hcEq ▸ haEq)
    exact ⟨r, hr, hrq, ForcesEq.trans hP h1 h2.symm⟩
  · exact (hncomp hcomp).elim

/-- For supercompact `κ` in `M`, if `|pSet|_M < κ` and `|Q|_M < κ`, then
`|ordNameSpace M pSet Q|_M < κ`. -/
theorem IsZFCModel.modelCard_ordNameSpace_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet Q : ZFSet.{u}} (hpM : pSet ∈ M) (hQM : Q ∈ M)
    (hpCard : M.modelCard pSet < κ) (hQCard : M.modelCard Q < κ) :
    M.modelCard (ordNameSpace M pSet Q) < κ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  obtain ⟨cf, hcfM, hcfpf, hcfdom, hcfval⟩ := hzf.exists_checkName_func hrud.empty_mem hQM
  let img := ZFSet.pfaRn cf
  have himgM : img ∈ M := hzf.zfRan_mem hcfM
  have hcfFunc : ZFSet.IsFunc Q img cf := by
    refine ⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x, y, rfl⟩ := hcfpf.1 w hw
      exact ZFSet.pair_mem_prod.mpr
        ⟨hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩, ZFSet.pfa_mem_ran_i.mpr ⟨x, hw⟩⟩
    · exact ⟨ZFSet.checkName ∅ a, hcfval a ha, fun y hy ↦ hcfpf.2 a y _ hy (hcfval a ha)⟩
  have himgCard : M.modelCard img ≤ M.modelCard Q :=
    hM.modelCard_le_of_surjection hQM himgM hcfM hcfFunc fun b hb ↦ by
      obtain ⟨a, hab⟩ := ZFSet.pfa_mem_ran_i.mp hb
      exact ⟨a, hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hab⟩, hab⟩
  have hBaseEq : ordNameBase pSet Q = img.prod pSet := by
    ext w
    rw [mem_ordNameBase_iff, ZFSet.mem_prod]
    constructor
    · rintro ⟨η, hη, p, hp, rfl⟩
      exact ⟨ZFSet.checkName ∅ η,
        ZFSet.pfa_mem_ran_i.mpr ⟨η, hcfval η hη⟩, p, hp, rfl⟩
    · rintro ⟨c, hc, p, hp, rfl⟩
      obtain ⟨η, hηc⟩ := ZFSet.pfa_mem_ran_i.mp hc
      have hηQ : η ∈ Q := hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hηc⟩
      have hcEq : c = ZFSet.checkName ∅ η := hcfpf.2 η c _ hηc (hcfval η hηQ)
      exact ⟨η, hηQ, p, hp, hcEq ▸ rfl⟩
  let μ := max Ordinal.omega0 (max (M.modelCard pSet) (M.modelCard Q))
  have hμlt : μ < κ := max_lt hκ.1 (max_lt hpCard hQCard)
  have hμCard : M.IsInnerModelCardinal μ := by
    have hωCard : M.IsInnerModelCardinal Ordinal.omega0 := hM.isInnerModelCardinal_omega0
    have hpC := hM.isInnerModelCardinal_modelCard hpM
    have hQC := hM.isInnerModelCardinal_modelCard hQM
    dsimp only [μ]
    rcases le_total (M.modelCard pSet) (M.modelCard Q) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total Ordinal.omega0 (M.modelCard Q) with h2 | h2
      · rwa [max_eq_right h2]
      · rwa [max_eq_left h2]
    · rw [max_eq_left h1]
      rcases le_total Ordinal.omega0 (M.modelCard pSet) with h2 | h2
      · rwa [max_eq_right h2]
      · rwa [max_eq_left h2]
  have hBaseCard : M.modelCard (ordNameBase pSet Q) ≤ μ := by
    rw [hBaseEq]
    exact hM.modelCard_prod_le himgM hpM (le_max_left _ _) hμCard
      (himgCard.trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_left _ _).trans (le_max_right _ _))
  have hPowLe : M.modelCard (ordNameSpace M pSet Q) ≤ M.modelCard (M.powersetM μ.toZFSet) :=
    hM.modelCard_powersetM_le_of_le (hzf.ordNameBase_mem hpM hQM) hμCard.1
      (by rwa [hM.modelCard_toZFSet_of_isInnerModelCardinal hμCard])
  exact hPowLe.trans_lt (hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hμlt)

/-- If `κ` is supercompact in `M` and `pSet, Q ∈ rankSlice M κ`, then
`ordNameSpace M pSet Q ∈ rankSlice M κ`. -/
theorem IsZFCModel.ordNameSpace_mem_rankSlice_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet Q : ZFSet.{u}} (hpV : pSet ∈ rankSlice M κ) (hQV : Q ∈ rankSlice M κ) :
    ordNameSpace M pSet Q ∈ rankSlice M κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVtr : (rankSlice M κ).IsTransitive := rankSlice_isTransitive htr κ
  have hpM : pSet ∈ M := (mem_rankSlice_iff.mp hpV).2
  have hQM : Q ∈ M := (mem_rankSlice_iff.mp hQV).2
  have hpCard : M.modelCard pSet < κ :=
    (hM.modelCard_le_of_subset hpM (hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hpM)) fun z hz ↦
      mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hz), htr.mem_of_mem hpM hz⟩).trans_lt
      (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpV).1))
  have hQCard : M.modelCard Q < κ :=
    (hM.modelCard_le_of_subset hQM (hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hQM)) fun z hz ↦
      mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hz), htr.mem_of_mem hQM hz⟩).trans_lt
      (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hQV).1))
  have hCard : M.modelCard (ordNameSpace M pSet Q) < κ :=
    hM.modelCard_ordNameSpace_lt_of_isModelSupercompact hκ hpM hQM hpCard hQCard
  have hBaseSub : ordNameBase pSet Q ⊆ rankSlice M κ := fun w hw ↦ by
    obtain ⟨η, hηQ, p, hpP, rfl⟩ := mem_ordNameBase_iff.mp hw
    have hcV : ZFSet.checkName ∅ η ∈ rankSlice M κ :=
      checkName_mem_rankSlice hM hκ.1 hκ.2.1 (hVtr Q hQV hηQ)
    have hpV' : p ∈ rankSlice M κ := hVtr pSet hpV hpP
    have hlim := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
    let γ := max (ZFSet.checkName (∅ : ZFSet.{u}) η).rank p.rank + 1
    have hγlt : γ < κ := hlim.succ_lt
      (max_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hcV).1)
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpV').1))
    have hγ2 : γ + 2 < κ := by
      have h1 : γ + 1 < κ := hlim.succ_lt hγlt
      have h2 : (γ + 1) + 1 < κ := hlim.succ_lt h1
      rwa [add_assoc, show (1 : Ordinal.{u}) + 1 = 2 from one_add_one_eq_two] at h2
    refine rankSlice_subset_of_le hγ2.le (pair_mem_rankSlice hzf ?_ ?_)
    · exact mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_left _ _)),
          (mem_rankSlice_iff.mp hcV).2⟩
    · exact mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_right _ _)),
          (mem_rankSlice_iff.mp hpV').2⟩
  have hBaseV : ordNameBase pSet Q ∈ rankSlice M κ := by
    have hBCard : M.modelCard (ordNameBase pSet Q) < κ :=
      (hM.cantor_modelCard_lt_powersetM (hzf.ordNameBase_mem hpM hQM)).trans hCard
    exact hM.mem_rankSlice_of_subset_of_modelCard_lt hκ (hzf.ordNameBase_mem hpM hQM)
      hBaseSub hBCard
  have hSpaceSub : ordNameSpace M pSet Q ⊆ rankSlice M κ := fun σ hσ ↦ by
    obtain ⟨hσSub, hσM⟩ := mem_ordNameSpace_iff.mp hσ
    have hBrk : (ordNameBase pSet Q).rank < κ :=
      ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hBaseV).1
    have hσrk : σ.rank ≤ (ordNameBase pSet Q).rank :=
      ZFSet.subset_vonNeumann.mp fun z hz ↦
        ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hσSub hz))
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hσrk.trans_lt hBrk), hσM⟩
  exact hM.mem_rankSlice_of_subset_of_modelCard_lt hκ (hzf.ordNameSpace_mem hpM hQM)
    hSpaceSub hCard

end OrdNameSpace

/-! ### 2. Transitive-Class Definability of `ordNameSpace` -/

section HasOrdNameSpace

/-- Transitive-class predicate asserting `S = ordNameSpace C pSet Q`. -/
def HasOrdNameSpace (C : ZFClass.{u}) (pSet Q S : ZFSet.{u}) : Prop :=
  ∃ B ∈ C,
    (∀ w ∈ C, w ∈ B ↔
      ∃ η ∈ Q, ∃ c ∈ C, HasCheckName C η c ∧ ∃ p ∈ pSet, w = ZFSet.pair c p) ∧
    ∀ x ∈ C, x ∈ S ↔ x ⊆ B

@[simp]
theorem hasOrdNameSpace_iff {C : ZFClass.{u}} {pSet Q S : ZFSet.{u}} :
    HasOrdNameSpace C pSet Q S ↔
      ∃ B ∈ C,
        (∀ w ∈ C, w ∈ B ↔
          ∃ η ∈ Q, ∃ c ∈ C, HasCheckName C η c ∧ ∃ p ∈ pSet, w = ZFSet.pair c p) ∧
        ∀ x ∈ C, x ∈ S ↔ x ⊆ B := Iff.rfl

theorem uDef_hasOrdNameSpace :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ HasOrdNameSpace C (xs 0).1 (xs 1).1 (xs 2).1) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    UniformDef.ex <|
      (UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
        UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
        UniformDef.ex <| (uDef_hasCheckName.relabel ![1, 0]).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
          (uDef_isPair.relabel ![1, 0, 3])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 4).iff (uDef_sub.relabel ![0, 1]))
  simp only [hasOrdNameSpace_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · rintro ⟨B, hBC, hB, hS⟩
    refine ⟨⟨B, hBC⟩, fun w ↦ (hB w.1 w.2).trans ?_, fun x ↦ hS x.1 x.2⟩
    constructor
    · rintro ⟨η, hη, c, hcC, hc, p, hp, hw⟩
      exact ⟨⟨η, htr.mem_of_mem (xs 1).2 hη⟩, hη, ⟨c, hcC⟩, hc,
        ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, hp, hw⟩
    · rintro ⟨η, hη, c, hc, p, hp, hw⟩
      exact ⟨η.1, hη, c.1, c.2, hc, p.1, hp, hw⟩
  · rintro ⟨B, hB, hS⟩
    refine ⟨B.1, B.2, fun w hw ↦ (hB ⟨w, hw⟩).trans ?_, fun x hx ↦ hS ⟨x, hx⟩⟩
    constructor
    · rintro ⟨η, hη, c, hc, p, hp, hw'⟩
      exact ⟨η.1, hη, c.1, c.2, hc, p.1, hp, hw'⟩
    · rintro ⟨η, hη, c, hcC, hc, p, hp, hw'⟩
      exact ⟨⟨η, htr.mem_of_mem (xs 1).2 hη⟩, hη, ⟨c, hcC⟩, hc,
        ⟨p, htr.mem_of_mem (xs 0).2 hp⟩, hp, hw'⟩

private theorem hasOrdNameSpace_iff_of_exact {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {pSet Q S : ZFSet.{u}} (hSM : S ∈ C)
    (hBaseC : ordNameBase pSet Q ∈ C)
    (hChkC : ∀ η ∈ Q, ZFSet.checkName ∅ η ∈ C)
    (hChkIff : ∀ η ∈ Q, ∀ c ∈ C, HasCheckName C η c ↔ c = ZFSet.checkName ∅ η) :
    HasOrdNameSpace C pSet Q S ↔ S = ordNameSpace C pSet Q := by
  constructor
  · rintro ⟨B, hBC, hB, hS⟩
    have hBeq : B = ordNameBase pSet Q := by
      ext w
      rw [mem_ordNameBase_iff]
      constructor
      · intro hwB
        obtain ⟨η, hηQ, c, hcC, hc, p, hpP, rfl⟩ := (hB w (htr.mem_of_mem hBC hwB)).mp hwB
        rw [(hChkIff η hηQ c hcC).mp hc]
        exact ⟨η, hηQ, p, hpP, rfl⟩
      · rintro ⟨η, hηQ, p, hpP, rfl⟩
        have hwC : ZFSet.pair (ZFSet.checkName ∅ η) p ∈ C :=
          htr.mem_of_mem hBaseC (mem_ordNameBase_iff.mpr ⟨η, hηQ, p, hpP, rfl⟩)
        exact (hB _ hwC).mpr
          ⟨η, hηQ, ZFSet.checkName ∅ η, hChkC η hηQ,
            (hChkIff η hηQ _ (hChkC η hηQ)).mpr rfl, p, hpP, rfl⟩
    subst hBeq
    ext x
    rw [mem_ordNameSpace_iff]
    constructor
    · intro hxS
      have hxC : x ∈ C := htr.mem_of_mem hSM hxS
      exact ⟨(hS x hxC).mp hxS, hxC⟩
    · rintro ⟨hxSub, hxC⟩
      exact (hS x hxC).mpr hxSub
  · rintro rfl
    refine ⟨ordNameBase pSet Q, hBaseC, fun w hwC ↦ ?_, fun x hxC ↦ ?_⟩
    · rw [mem_ordNameBase_iff]
      constructor
      · rintro ⟨η, hηQ, p, hpP, rfl⟩
        exact ⟨η, hηQ, ZFSet.checkName ∅ η, hChkC η hηQ,
          (hChkIff η hηQ _ (hChkC η hηQ)).mpr rfl, p, hpP, rfl⟩
      · rintro ⟨η, hηQ, c, hcC, hc, p, hpP, rfl⟩
        rw [(hChkIff η hηQ c hcC).mp hc]
        exact ⟨η, hηQ, p, hpP, rfl⟩
    · rw [mem_ordNameSpace_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxC⟩⟩

theorem hasOrdNameSpace_iff_eq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet Q S : ZFSet.{u}} (hpM : pSet ∈ M) (hQM : Q ∈ M) (hSM : S ∈ M) :
    HasOrdNameSpace M pSet Q S ↔ S = ordNameSpace M pSet Q :=
  hasOrdNameSpace_iff_of_exact hM.isTransitiveClass hSM (hM.ordNameBase_mem hpM hQM)
    (fun _ hη ↦ hM.pfa_check_mem hM.isRudimentaryClosed.empty_mem
      (hM.isTransitiveClass.mem_of_mem hQM hη))
    (fun _ hη _ _ ↦ hasCheckName_iff_eq hM (hM.isTransitiveClass.mem_of_mem hQM hη))

theorem hasOrdNameSpace_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet Q S : ZFSet.{u}} (hQθ : Q ∈ rankSlice M θ)
    (hSθ : S ∈ rankSlice M θ) (hBaseθ : ordNameBase pSet Q ∈ rankSlice M θ) :
    HasOrdNameSpace (setClass (rankSlice M θ)) pSet Q S ↔ S = ordNameSpace M pSet Q := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hEqSpace : ordNameSpace (setClass (rankSlice M θ)) pSet Q = ordNameSpace M pSet Q := by
    ext x
    rw [mem_ordNameSpace_iff, mem_ordNameSpace_iff, mem_setClass_iff]
    constructor
    · rintro ⟨hsub, hxθ⟩; exact ⟨hsub, (mem_rankSlice_iff.mp hxθ).2⟩
    · rintro ⟨hsub, hxM⟩
      have hBrk : (ordNameBase pSet Q).rank < θ :=
        ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hBaseθ).1
      have hxrk : x.rank ≤ (ordNameBase pSet Q).rank :=
        ZFSet.subset_vonNeumann.mp fun z hz ↦
          ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hsub hz))
      exact ⟨hsub, mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (hxrk.trans_lt hBrk), hxM⟩⟩
  rw [← hEqSpace]
  exact hasOrdNameSpace_iff_of_exact hVtr hSθ hBaseθ
    (fun _ hη ↦ checkName_mem_rankSlice hM hωθ hθ (hVtr Q hQθ hη))
    (fun _ hη _ _ ↦ hasCheckName_rankSlice_iff hM hωθ hθ (hVtr Q hQθ hη))

end HasOrdNameSpace

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section HasOrdNameSpace

theorem UltCollapse.hasOrdNameSpace_N_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet Q S : ZFSet.{u}} (hQN : Q ∈ uc.N) (hSN : S ∈ uc.N)
    (hBaseN : ordNameBase pSet Q ∈ uc.N) :
    HasOrdNameSpace (setClass uc.N) pSet Q S ↔ S = ordNameSpace (setClass uc.N) pSet Q :=
  hasOrdNameSpace_iff_of_exact uc.hNtr hSN hBaseN
    (fun _ hη ↦ (uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ
      (uc.hNtr Q hQN hη)).1)
    (fun _ hη _ _ ↦ (uc.checkName_mem_N_and_hasCheckName_iff hM hU hωθ hθ
      (uc.hNtr Q hQN hη)).2 _)

end HasOrdNameSpace

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

/-! ### 3. Pure Partial-Function Condition Operations -/

section ConditionOps

/-- Patch `p` below `α` with `r`: agrees with `r` on `dom r` and with `p` outside `α`. -/
noncomputable def iterPatch (r p α : ZFSet.{u}) : ZFSet.{u} :=
  r ∪ (p \ ZFSet.zfRestrict p α)

/-- Extend `r ↾ β` at coordinate `β` with value `σ`. -/
noncomputable def iterSnoc (r β σ : ZFSet.{u}) : ZFSet.{u} :=
  insert (ZFSet.pair β σ) (ZFSet.zfRestrict r β)

/-- Overwrite coordinate `β` of `p` with `σ` while keeping all other coordinates unchanged. -/
noncomputable def iterOverwrite (p β σ : ZFSet.{u}) : ZFSet.{u} :=
  insert (ZFSet.pair β σ) (p \ ZFSet.zfRestrict p {β})

@[simp]
theorem mem_iterPatch_iff {r p α w : ZFSet.{u}} :
    w ∈ iterPatch r p α ↔ w ∈ r ∨ (w ∈ p ∧ w ∉ ZFSet.zfRestrict p α) := by
  simp only [iterPatch, ZFSet.mem_union, ZFSet.mem_sdiff]

@[simp]
theorem mem_iterSnoc_iff {r β σ w : ZFSet.{u}} :
    w ∈ iterSnoc r β σ ↔ w = ZFSet.pair β σ ∨ w ∈ ZFSet.zfRestrict r β := by
  simp only [iterSnoc, ZFSet.mem_insert_iff]

@[simp]
theorem mem_iterOverwrite_iff {p β σ w : ZFSet.{u}} :
    w ∈ iterOverwrite p β σ ↔
      w = ZFSet.pair β σ ∨ (w ∈ p ∧ w ∉ ZFSet.zfRestrict p {β}) := by
  simp only [iterOverwrite, ZFSet.mem_insert_iff, ZFSet.mem_sdiff]

theorem pair_mem_iterPatch_iff {r p α ξ x : ZFSet.{u}} :
    ZFSet.pair ξ x ∈ iterPatch r p α ↔
      ZFSet.pair ξ x ∈ r ∨ (ZFSet.pair ξ x ∈ p ∧ ξ ∉ α) := by
  rw [mem_iterPatch_iff, ZFSet.pair_mem_zfRestrict_iff]
  constructor
  · rintro (h | ⟨hp, hnot⟩)
    · exact .inl h
    · exact .inr ⟨hp, fun hξ ↦ hnot ⟨hp, hξ⟩⟩
  · rintro (h | ⟨hp, hξ⟩)
    · exact .inl h
    · exact .inr ⟨hp, fun ⟨_, h⟩ ↦ hξ h⟩

theorem pair_mem_iterSnoc_iff {r β σ ξ x : ZFSet.{u}} :
    ZFSet.pair ξ x ∈ iterSnoc r β σ ↔
      (ξ = β ∧ x = σ) ∨ (ZFSet.pair ξ x ∈ r ∧ ξ ∈ β) := by
  rw [mem_iterSnoc_iff, ZFSet.pair_mem_zfRestrict_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ .inl (ZFSet.pair_injective heq)) .inr,
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl (by rw [h1, h2])) .inr⟩

theorem pair_mem_iterOverwrite_iff {p β σ ξ x : ZFSet.{u}} :
    ZFSet.pair ξ x ∈ iterOverwrite p β σ ↔
      (ξ = β ∧ x = σ) ∨ (ZFSet.pair ξ x ∈ p ∧ ξ ≠ β) := by
  rw [mem_iterOverwrite_iff, ZFSet.pair_mem_zfRestrict_iff, ZFSet.mem_singleton]
  constructor
  · rintro (h | ⟨hp, hnot⟩)
    · exact .inl (ZFSet.pair_injective h)
    · exact .inr ⟨hp, fun hξ ↦ hnot ⟨hp, hξ⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hp, hξ⟩)
    · exact .inl rfl
    · exact .inr ⟨hp, fun ⟨_, h⟩ ↦ hξ h⟩

theorem IsZFModel.iterPatch_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {r p α : ZFSet.{u}}
    (hrM : r ∈ M) (hpM : p ∈ M) (hαM : α ∈ M) : iterPatch r p α ∈ M :=
  hM.isRudimentaryClosed.union_mem hrM
    (hM.isRudimentaryClosed.sdiff_mem hpM (hM.zfRestrict_mem hpM hαM))

theorem IsZFModel.iterSnoc_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {r β σ : ZFSet.{u}}
    (hrM : r ∈ M) (hβM : β ∈ M) (hσM : σ ∈ M) : iterSnoc r β σ ∈ M :=
  hM.isRudimentaryClosed.insert_mem (hM.isRudimentaryClosed.pair_mem hβM hσM)
    (hM.zfRestrict_mem hrM hβM)

theorem IsZFModel.iterOverwrite_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {p β σ : ZFSet.{u}}
    (hpM : p ∈ M) (hβM : β ∈ M) (hσM : σ ∈ M) : iterOverwrite p β σ ∈ M :=
  hM.isRudimentaryClosed.insert_mem (hM.isRudimentaryClosed.pair_mem hβM hσM)
    (hM.isRudimentaryClosed.sdiff_mem hpM
      (hM.zfRestrict_mem hpM (hM.isRudimentaryClosed.singleton_mem hβM)))

theorem iterPatch_isZFPartialFunc {r p α : ZFSet.{u}}
    (hr : ZFSet.IsZFPartialFunc r) (hp : ZFSet.IsZFPartialFunc p)
    (hrdom : ZFSet.pfaDm r ⊆ α) : ZFSet.IsZFPartialFunc (iterPatch r p α) := by
  refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
  · rcases mem_iterPatch_iff.mp hw with h | ⟨h, _⟩
    · exact hr.1 w h
    · exact hp.1 w h
  · rcases pair_mem_iterPatch_iff.mp h1 with h1r | ⟨h1p, h1n⟩ <;>
      rcases pair_mem_iterPatch_iff.mp h2 with h2r | ⟨h2p, h2n⟩
    · exact hr.2 a b₁ b₂ h1r h2r
    · exact (h2n (hrdom (ZFSet.pfa_mem_dom_i.mpr ⟨b₁, h1r⟩))).elim
    · exact (h1n (hrdom (ZFSet.pfa_mem_dom_i.mpr ⟨b₂, h2r⟩))).elim
    · exact hp.2 a b₁ b₂ h1p h2p

theorem zfDom_iterPatch {r p α : ZFSet.{u}} :
    ZFSet.pfaDm (iterPatch r p α) = ZFSet.pfaDm r ∪ (ZFSet.pfaDm p \ α) := by
  ext ξ
  simp only [ZFSet.pfa_mem_dom_i, pair_mem_iterPatch_iff, ZFSet.mem_union, ZFSet.mem_sdiff]
  constructor
  · rintro ⟨x, hx | ⟨hx, hξ⟩⟩
    · exact .inl ⟨x, hx⟩
    · exact .inr ⟨⟨x, hx⟩, hξ⟩
  · rintro (⟨x, hx⟩ | ⟨⟨x, hx⟩, hξ⟩)
    · exact ⟨x, .inl hx⟩
    · exact ⟨x, .inr ⟨hx, hξ⟩⟩

theorem zfRestrict_iterPatch_eq {r p α : ZFSet.{u}} (hr : ZFSet.IsZFPartialFunc r)
    (hrdom : ZFSet.pfaDm r ⊆ α) :
    ZFSet.zfRestrict (iterPatch r p α) α = r := by
  ext w
  rw [ZFSet.mem_zfRestrict_iff]
  constructor
  · rintro ⟨hw, a, ha, b, rfl⟩
    rcases pair_mem_iterPatch_iff.mp hw with h | ⟨_, hna⟩
    · exact h
    · exact (hna ha).elim
  · intro hwr
    obtain ⟨a, b, rfl⟩ := hr.1 w hwr
    exact ⟨pair_mem_iterPatch_iff.mpr (.inl hwr), a,
      hrdom (ZFSet.pfa_mem_dom_i.mpr ⟨b, hwr⟩), b, rfl⟩

theorem zfApp_iterPatch_of_mem {r p α ξ : ZFSet.{u}}
    (hr : ZFSet.IsZFPartialFunc r) (hp : ZFSet.IsZFPartialFunc p)
    (hrdom : ZFSet.pfaDm r ⊆ α) (hξ : ξ ∈ ZFSet.pfaDm r) :
    ZFSet.zfApp (iterPatch r p α) ξ = ZFSet.zfApp r ξ :=
  ZFSet.zfApp_eq_of_pair_mem (iterPatch_isZFPartialFunc hr hp hrdom)
    (pair_mem_iterPatch_iff.mpr (.inl (ZFSet.pair_zfApp_mem hξ)))

theorem zfApp_iterPatch_of_notMem {r p α ξ : ZFSet.{u}}
    (hr : ZFSet.IsZFPartialFunc r) (hp : ZFSet.IsZFPartialFunc p)
    (hrdom : ZFSet.pfaDm r ⊆ α) (hξp : ξ ∈ ZFSet.pfaDm p) (hξα : ξ ∉ α) :
    ZFSet.zfApp (iterPatch r p α) ξ = ZFSet.zfApp p ξ :=
  ZFSet.zfApp_eq_of_pair_mem (iterPatch_isZFPartialFunc hr hp hrdom)
    (pair_mem_iterPatch_iff.mpr (.inr ⟨ZFSet.pair_zfApp_mem hξp, hξα⟩))

theorem iterSnoc_isZFPartialFunc {r β σ : ZFSet.{u}}
    (hr : ZFSet.IsZFPartialFunc r) (hβ : β ∉ β) :
    ZFSet.IsZFPartialFunc (iterSnoc r β σ) := by
  refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
  · rcases mem_iterSnoc_iff.mp hw with rfl | h
    · exact ⟨β, σ, rfl⟩
    · exact hr.1 w (ZFSet.mem_zfRestrict_iff.mp h).1
  · rcases pair_mem_iterSnoc_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨h1r, h1β⟩ <;>
      rcases pair_mem_iterSnoc_iff.mp h2 with ⟨hEq, rfl⟩ | ⟨h2r, h2β⟩
    · rfl
    · exact (hβ h2β).elim
    · exact (hβ (hEq ▸ h1β)).elim
    · exact hr.2 a b₁ b₂ h1r h2r

theorem zfDom_iterSnoc {r β σ : ZFSet.{u}} :
    ZFSet.pfaDm (iterSnoc r β σ) = insert β (ZFSet.pfaDm r ∩ β) := by
  ext ξ
  simp only [ZFSet.pfa_mem_dom_i, pair_mem_iterSnoc_iff, ZFSet.mem_insert_iff, ZFSet.mem_inter]
  constructor
  · rintro ⟨x, ⟨rfl, _⟩ | ⟨hx, hξβ⟩⟩
    · exact .inl rfl
    · exact .inr ⟨⟨x, hx⟩, hξβ⟩
  · rintro (rfl | ⟨⟨x, hx⟩, hξβ⟩)
    · exact ⟨σ, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, .inr ⟨hx, hξβ⟩⟩

theorem zfRestrict_iterSnoc_eq {r β σ : ZFSet.{u}} (hβ : β ∉ β) :
    ZFSet.zfRestrict (iterSnoc r β σ) β = ZFSet.zfRestrict r β := by
  ext w
  simp only [ZFSet.mem_zfRestrict_iff]
  constructor
  · rintro ⟨hw, a, haβ, b, rfl⟩
    rcases pair_mem_iterSnoc_iff.mp hw with ⟨rfl, _⟩ | ⟨har, _⟩
    · exact (hβ haβ).elim
    · exact ⟨har, a, haβ, b, rfl⟩
  · rintro ⟨hwr, a, haβ, b, rfl⟩
    exact ⟨pair_mem_iterSnoc_iff.mpr (.inr ⟨hwr, haβ⟩), a, haβ, b, rfl⟩

theorem zfApp_iterSnoc_self {r β σ : ZFSet.{u}}
    (hr : ZFSet.IsZFPartialFunc r) (hβ : β ∉ β) :
    ZFSet.zfApp (iterSnoc r β σ) β = σ :=
  ZFSet.zfApp_eq_of_pair_mem (iterSnoc_isZFPartialFunc hr hβ)
    (pair_mem_iterSnoc_iff.mpr (.inl ⟨rfl, rfl⟩))

theorem zfApp_iterSnoc_of_mem {r β σ ξ : ZFSet.{u}}
    (hr : ZFSet.IsZFPartialFunc r) (hβ : β ∉ β)
    (hξr : ξ ∈ ZFSet.pfaDm r) (hξβ : ξ ∈ β) :
    ZFSet.zfApp (iterSnoc r β σ) ξ = ZFSet.zfApp r ξ :=
  ZFSet.zfApp_eq_of_pair_mem (iterSnoc_isZFPartialFunc hr hβ)
    (pair_mem_iterSnoc_iff.mpr (.inr ⟨ZFSet.pair_zfApp_mem hξr, hξβ⟩))

theorem iterOverwrite_isZFPartialFunc {p β σ : ZFSet.{u}}
    (hp : ZFSet.IsZFPartialFunc p) : ZFSet.IsZFPartialFunc (iterOverwrite p β σ) := by
  refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
  · rcases mem_iterOverwrite_iff.mp hw with rfl | ⟨h, _⟩
    · exact ⟨β, σ, rfl⟩
    · exact hp.1 w h
  · rcases pair_mem_iterOverwrite_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨h1p, h1ne⟩ <;>
      rcases pair_mem_iterOverwrite_iff.mp h2 with ⟨hEq, rfl⟩ | ⟨h2p, h2ne⟩
    · rfl
    · exact (h2ne rfl).elim
    · exact (h1ne hEq).elim
    · exact hp.2 a b₁ b₂ h1p h2p

theorem zfDom_iterOverwrite {p β σ : ZFSet.{u}} :
    ZFSet.pfaDm (iterOverwrite p β σ) = insert β (ZFSet.pfaDm p) := by
  ext ξ
  simp only [ZFSet.pfa_mem_dom_i, pair_mem_iterOverwrite_iff, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨x, ⟨rfl, _⟩ | ⟨hx, _⟩⟩
    · exact .inl rfl
    · exact .inr ⟨x, hx⟩
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨σ, .inl ⟨rfl, rfl⟩⟩
    · by_cases hξ : ξ = β
      · subst hξ; exact ⟨σ, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨x, .inr ⟨hx, hξ⟩⟩

theorem zfApp_iterOverwrite_self {p β σ : ZFSet.{u}}
    (hp : ZFSet.IsZFPartialFunc p) : ZFSet.zfApp (iterOverwrite p β σ) β = σ :=
  ZFSet.zfApp_eq_of_pair_mem (iterOverwrite_isZFPartialFunc hp)
    (pair_mem_iterOverwrite_iff.mpr (.inl ⟨rfl, rfl⟩))

theorem zfApp_iterOverwrite_of_ne {p β σ ξ : ZFSet.{u}}
    (hp : ZFSet.IsZFPartialFunc p) (hξp : ξ ∈ ZFSet.pfaDm p) (hne : ξ ≠ β) :
    ZFSet.zfApp (iterOverwrite p β σ) ξ = ZFSet.zfApp p ξ :=
  ZFSet.zfApp_eq_of_pair_mem (iterOverwrite_isZFPartialFunc hp)
    (pair_mem_iterOverwrite_iff.mpr (.inr ⟨ZFSet.pair_zfApp_mem hξp, hne⟩))

theorem union_isZFPartialFunc_of_agree {p₁ p₂ : ZFSet.{u}}
    (hp₁ : ZFSet.IsZFPartialFunc p₁) (hp₂ : ZFSet.IsZFPartialFunc p₂)
    (hagree : ∀ ξ ∈ ZFSet.pfaDm p₁, ξ ∈ ZFSet.pfaDm p₂ →
      ZFSet.zfApp p₁ ξ = ZFSet.zfApp p₂ ξ) :
    ZFSet.IsZFPartialFunc (p₁ ∪ p₂) := by
  refine ⟨fun w hw ↦ (ZFSet.mem_union.mp hw).elim (hp₁.1 w) (hp₂.1 w),
    fun a b₁ b₂ h1 h2 ↦ ?_⟩
  rcases ZFSet.mem_union.mp h1 with h1₁ | h1₂ <;>
    rcases ZFSet.mem_union.mp h2 with h2₁ | h2₂
  · exact hp₁.2 a b₁ b₂ h1₁ h2₁
  · have ha₁ : a ∈ ZFSet.pfaDm p₁ := ZFSet.pfa_mem_dom_i.mpr ⟨b₁, h1₁⟩
    have ha₂ : a ∈ ZFSet.pfaDm p₂ := ZFSet.pfa_mem_dom_i.mpr ⟨b₂, h2₂⟩
    rw [← ZFSet.zfApp_eq_of_pair_mem hp₁ h1₁, ← ZFSet.zfApp_eq_of_pair_mem hp₂ h2₂]
    exact hagree a ha₁ ha₂
  · have ha₁ : a ∈ ZFSet.pfaDm p₁ := ZFSet.pfa_mem_dom_i.mpr ⟨b₂, h2₁⟩
    have ha₂ : a ∈ ZFSet.pfaDm p₂ := ZFSet.pfa_mem_dom_i.mpr ⟨b₁, h1₂⟩
    rw [← ZFSet.zfApp_eq_of_pair_mem hp₂ h1₂, ← ZFSet.zfApp_eq_of_pair_mem hp₁ h2₁]
    exact (hagree a ha₁ ha₂).symm
  · exact hp₂.2 a b₁ b₂ h1₂ h2₂

theorem zfDom_union {p₁ p₂ : ZFSet.{u}} :
    ZFSet.pfaDm (p₁ ∪ p₂) = ZFSet.pfaDm p₁ ∪ ZFSet.pfaDm p₂ := by
  ext ξ
  simp only [ZFSet.pfa_mem_dom_i, ZFSet.mem_union]
  exact ⟨fun ⟨x, hx⟩ ↦ hx.elim (fun h ↦ .inl ⟨x, h⟩) (fun h ↦ .inr ⟨x, h⟩),
    fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨x, .inl hx⟩)
      (fun ⟨x, hx⟩ ↦ ⟨x, .inr hx⟩)⟩

theorem zfRestrict_isZFPartialFunc {p A : ZFSet.{u}} (hp : ZFSet.IsZFPartialFunc p) :
    ZFSet.IsZFPartialFunc (ZFSet.zfRestrict p A) :=
  ⟨fun w hw ↦ hp.1 w (ZFSet.mem_zfRestrict_iff.mp hw).1,
   fun a b₁ b₂ h1 h2 ↦ hp.2 a b₁ b₂ (ZFSet.pair_mem_zfRestrict_iff.mp h1).1
     (ZFSet.pair_mem_zfRestrict_iff.mp h2).1⟩

theorem zfDom_zfRestrict {p A : ZFSet.{u}} :
    ZFSet.pfaDm (ZFSet.zfRestrict p A) = ZFSet.pfaDm p ∩ A := by
  ext ξ
  simp only [ZFSet.pfa_mem_dom_i, ZFSet.pair_mem_zfRestrict_iff, ZFSet.mem_inter]
  exact ⟨fun ⟨x, hx, hξ⟩ ↦ ⟨⟨x, hx⟩, hξ⟩,
    fun ⟨⟨x, hx⟩, hξ⟩ ↦ ⟨x, hx, hξ⟩⟩

theorem zfRestrict_eq_self_of_zfDom_subset {p A : ZFSet.{u}}
    (hp : ZFSet.IsZFPartialFunc p) (hsub : ZFSet.pfaDm p ⊆ A) :
    ZFSet.zfRestrict p A = p := by
  ext w
  rw [ZFSet.mem_zfRestrict_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hw
    obtain ⟨a, b, rfl⟩ := hp.1 w hw
    exact ⟨hw, a, hsub (ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩), b, rfl⟩

theorem zfRestrict_zfRestrict {p A B : ZFSet.{u}} (hsub : A ⊆ B) :
    ZFSet.zfRestrict (ZFSet.zfRestrict p B) A = ZFSet.zfRestrict p A := by
  ext w
  simp only [ZFSet.mem_zfRestrict_iff]
  constructor
  · rintro ⟨⟨hwp, _⟩, a, ha, b, rfl⟩
    exact ⟨hwp, a, ha, b, rfl⟩
  · rintro ⟨hwp, a, ha, b, rfl⟩
    exact ⟨⟨hwp, a, hsub ha, b, rfl⟩, a, ha, b, rfl⟩

theorem zfApp_zfRestrict {p A ξ : ZFSet.{u}} (hp : ZFSet.IsZFPartialFunc p)
    (hξp : ξ ∈ ZFSet.pfaDm p) (hξA : ξ ∈ A) :
    ZFSet.zfApp (ZFSet.zfRestrict p A) ξ = ZFSet.zfApp p ξ :=
  ZFSet.zfApp_eq_of_pair_mem (zfRestrict_isZFPartialFunc hp)
    (ZFSet.pair_mem_zfRestrict_iff.mpr ⟨ZFSet.pair_zfApp_mem hξp, hξA⟩)

end ConditionOps

end ZFClass
