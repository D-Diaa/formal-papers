module

public import PaperLib.SetTheory.IteratedProperForcing.OrdName

/-!
# Countable-Support Iteration Stages and Uniform Definability

This module supplies the stage-level constructions, supercompact cardinality/rank-slice bounds,
and transitive-class uniform definability predicates for the Baumgartner–Shelah countable-support
proper forcing iteration:

1. **Supercompact bounds**:
   - `IsZFCModel.exists_bound_lt_of_isInnerModelRegularCardinal`
   - `IsZFCModel.modelCard_sUnion_lt_of_isModelSupercompact`
   - `IsZFCModel.modelCard_nameSlice_lt_of_isModelSupercompact`
   - `IsZFCModel.nameSlice_mem_rankSlice_of_isModelSupercompact`
   - `IsZFCModel.exists_bijection_rankSlice_of_isModelSupercompact`
   - `isClassCountable_iff_isModelCountable`, `isClassCountable_rankSlice_iff`
2. **Successor collapse enumeration (`csColEnum`, `csColQ`)**:
   - Pullback enumeration and ordinal carrier for the successor collapse stages, with
     `CoversColNames` and supercompact `rankSlice M κ` closure.
3. **Uniform transitive-class stage predicates**:
   - `HasCSColEnum`, `HasCSColQ`, `HasTrivStage`, `IsStageAt`, `HasCSPoset`,
     `HasCSSuccStage`, `HasCSLimitStage`, `HasCSIterStep` and their `UniformDef IsTransitiveClass`
     witnesses and absoluteness characterizations.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. Supercompact Regularity, `sUnion`, `nameSlice`, and Countability Bounds -/

section SupercompactBounds

/-- In any transitive `ZFC` model `M`, if `κ` is `M`-regular and `A ⊆ κ` has `|A|_M < κ`,
then `A` is bounded below `κ`. -/
theorem IsZFCModel.exists_bound_lt_of_isInnerModelRegularCardinal {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hreg : M.IsInnerModelRegularCardinal κ)
    {A : ZFSet.{u}} (hAM : A ∈ M) (hACard : M.modelCard A < κ)
    (hAsub : A ⊆ κ.toZFSet) :
    ∃ δ < κ, A ⊆ δ.toZFSet := by
  set μ := M.modelCard A
  have hμlt : μ < κ := hACard
  obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hAM
  have heFunc : ZFSet.IsFunc μ.toZFSet κ.toZFSet e :=
    ⟨fun w hw ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (heBij.1.1 hw)
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hAsub hb⟩, heBij.1.2⟩
  by_contra! h
  refine hreg.2.2 μ hμlt ⟨e, heM, heFunc, fun x hx ↦ ?_⟩
  obtain ⟨δ, hδκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  have hnotSub : ¬ A ⊆ δ.toZFSet := h δ hδκ
  have hex : ∃ b ∈ A, b ∉ δ.toZFSet := by
    by_contra! hall
    exact hnotSub fun b hb ↦ hall b hb
  obtain ⟨b, hbA, hbnot⟩ := hex
  obtain ⟨a, haμ, hab⟩ := heBij.2.2 b hbA
  obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hAsub hbA)
  refine ⟨a, haμ, γ.toZFSet, hAsub hbA, hab, ?_⟩
  have hle : δ ≤ γ := not_lt.mp fun hlt ↦ hbnot (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  · exact .inl rfl

/-- For supercompact `κ` in `M`, the union of `< κ`-many sets each of `M`-cardinality `< κ`
has `M`-cardinality `< κ`. -/
theorem IsZFCModel.modelCard_sUnion_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {F : ZFSet.{u}} (hFM : F ∈ M) (hFCard : M.modelCard F < κ)
    (hmem : ∀ x ∈ F, M.modelCard x < κ) :
    M.modelCard (ZFSet.sUnion F) < κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hreg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  have hRdef : ModelDef M 2 fun xs ↦
      ∃ e : M, ZFSet.IsZFInjection (xs 0).1 (xs 1).1 e.1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.ex ((uDef_isInj.toModelDef htr).relabel ![1, 2, 0])
  have hRtot : ∀ x ∈ F, ∃ c ∈ κ.toZFSet, ∃ e : M, ZFSet.IsZFInjection x c e.1 := by
    intro x hxF
    have hxM : x ∈ M := htr.mem_of_mem hFM hxF
    set μ := M.modelCard x
    have hμlt : μ < κ := hmem x hxF
    have hμM : μ.toZFSet ∈ M := (hM.isInnerModelCardinal_modelCard hxM).1
    obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hxM
    let eInv := ZFSet.pfaIv x μ.toZFSet e
    have heInv := ZFSet.pfaIv_isZFBij heBij
    exact ⟨μ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hμlt,
      ⟨eInv, hzf.pfaInv_mem hxM hμM heM⟩, heInv.1, heInv.2.1⟩
  obtain ⟨g, hgM, hgFunc, hgR⟩ := hM.pfa_exists_choice hFM hκ.2.1.1 hRdef hRtot
  let Ran := ZFSet.pfaRn g
  have hRanM : Ran ∈ M := hzf.zfRan_mem hgM
  have hRanSub : Ran ⊆ κ.toZFSet := fun y hy ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.pfa_mem_ran_i.mp hy
    exact (ZFSet.pair_mem_prod.mp (hgFunc.1 hxy)).2
  have hRanCard : M.modelCard Ran < κ :=
    (hM.modelCard_le_of_surjection hFM hRanM hgM
      ⟨fun w hw ↦ by
        obtain ⟨x, y, rfl⟩ := hgFunc.isZFPartialFunc.1 w hw
        exact ZFSet.pair_mem_prod.mpr
          ⟨(ZFSet.pair_mem_prod.mp (hgFunc.1 hw)).1, ZFSet.pfa_mem_ran_i.mpr ⟨x, hw⟩⟩,
       hgFunc.2⟩
      fun y hy ↦ by
        obtain ⟨x, hxy⟩ := ZFSet.pfa_mem_ran_i.mp hy
        exact ⟨x, (ZFSet.pair_mem_prod.mp (hgFunc.1 hxy)).1, hxy⟩).trans_lt hFCard
  obtain ⟨δ₀, hδ₀κ, hRanBd⟩ :=
    hM.exists_bound_lt_of_isInnerModelRegularCardinal hreg hRanM hRanCard hRanSub
  let θ := max Ordinal.omega0 (max (M.modelCard F) δ₀)
  have hθlt : θ < κ := max_lt hκ.1 (max_lt hFCard hδ₀κ)
  have hθM : θ.toZFSet ∈ M := hzf.ord_mem_of_lt hθlt hκ.2.1.1
  let μ := M.innerModelOrdSucc θ
  obtain ⟨hθltμ, hμCard, hμmin⟩ := hzf.pfa_ordSucc_spec hθM
  have hμltκ : μ < κ := by
    have hpow := hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hθlt
    have hlt1 : M.modelCard θ.toZFSet < M.modelCard (M.powersetM θ.toZFSet) :=
      hM.cantor_modelCard_lt_powersetM hθM
    have hPcard : M.IsInnerModelCardinal (M.modelCard (M.powersetM θ.toZFSet)) :=
      hM.isInnerModelCardinal_modelCard (hzf.powersetM_mem hθM)
    have hθleP : θ < M.modelCard (M.powersetM θ.toZFSet) := by
      by_contra! hle
      have h2 : M.modelCard (M.powersetM θ.toZFSet) ≤ M.modelCard θ.toZFSet := by
        have hsub : (M.modelCard (M.powersetM θ.toZFSet)).toZFSet ⊆ θ.toZFSet :=
          Ordinal.toZFSet_subset_toZFSet_iff.mpr hle
        rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hPcard]
        exact hM.modelCard_le_of_subset hPcard.1 hθM hsub
      exact (hlt1.trans_le h2).false
    exact (hμmin _ hθleP hPcard).trans_lt hpow
  have hωleμ : Ordinal.omega0 ≤ μ := (le_max_left _ _).trans hθltμ.le
  have hFleμ : M.modelCard F ≤ μ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hθltμ.le
  have hmemμ : ∀ x ∈ F, M.modelCard x ≤ μ := by
    intro x hxF
    obtain ⟨c, hxc, _⟩ := hgFunc.2 x hxF
    have hcRan : c ∈ Ran := ZFSet.pfa_mem_ran_i.mpr ⟨x, hxc⟩
    obtain ⟨γ, hγδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hRanBd hcRan)
    obtain ⟨e, heInj⟩ := hgR x hxF γ.toZFSet hxc
    have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt (hγδ.trans hδ₀κ) hκ.2.1.1
    have hle1 : M.modelCard x ≤ M.modelCard γ.toZFSet :=
      (hM.modelCard_le_iff_exists_injection (htr.mem_of_mem hFM hxF) hγM).mpr ⟨e.1, e.2, heInj⟩
    have hle2 : M.modelCard γ.toZFSet ≤ γ := hM.modelCard_toZFSet_le hγM
    exact (hle1.trans hle2).trans
      ((hγδ.le.trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθltμ.le)
  exact (hM.modelCard_sUnion_le hFM hωleμ hμCard hFleμ hmemμ).trans_lt hμltκ

private theorem isInnerModelCardinal_max3 {M : ZFClass.{u}} {a b c : Ordinal.{u}}
    (ha : M.IsInnerModelCardinal a) (hb : M.IsInnerModelCardinal b)
    (hc : M.IsInnerModelCardinal c) :
    M.IsInnerModelCardinal (max a (max b c)) := by
  rcases le_total b c with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total a c with h2 | h2
    · rw [max_eq_right h2]; exact hc
    · rw [max_eq_left h2]; exact ha
  · rw [max_eq_left h1]
    rcases le_total a b with h2 | h2
    · rw [max_eq_right h2]; exact hb
    · rw [max_eq_left h2]; exact ha

/-- For supercompact `κ` in `M`, if `|pSet|_M < κ` and `α < κ`, then
`|nameSlice M pSet α|_M < κ`. -/
theorem IsZFCModel.modelCard_nameSlice_lt_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet : ZFSet.{u}} (hpM : pSet ∈ M) (hpCard : M.modelCard pSet < κ)
    {α : Ordinal.{u}} (hα : α < κ) :
    M.modelCard (nameSlice M pSet α) < κ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hα hκ.2.1.1
    have hNαM : nameSlice M pSet α ∈ M := hzf.nameSlice_mem hpM hαM
    rcases eq_zero_or_pos α with rfl | hαpos
    · rw [nameSlice_zero, hM.modelCard_empty]
      exact Ordinal.omega0_pos.trans hκ.1
    · by_cases hsucc : ∃ β : Ordinal.{u}, α = β + 1
      · obtain ⟨β, rfl⟩ := hsucc
        have hβlt : β < κ := (Order.lt_succ β).trans hα
        have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβlt hκ.2.1.1
        have hNβM : nameSlice M pSet β ∈ M := hzf.nameSlice_mem hpM hβM
        have hNβCard : M.modelCard (nameSlice M pSet β) < κ := ih β (Order.lt_succ β) hβlt
        have hSub : nameSlice M pSet (β + 1) ⊆ M.powersetM ((nameSlice M pSet β).prod pSet) :=
          fun τ hτ ↦
            let ⟨h1, h2⟩ := mem_nameSlice_add_one_iff.mp hτ
            mem_powersetM_iff.mpr ⟨h2, h1⟩
        have hProdM : (nameSlice M pSet β).prod pSet ∈ M := hrud.prod_mem hNβM hpM
        let μ := max Ordinal.omega0 (max (M.modelCard (nameSlice M pSet β)) (M.modelCard pSet))
        have hμlt : μ < κ := max_lt hκ.1 (max_lt hNβCard hpCard)
        have hμCard : M.IsInnerModelCardinal μ :=
          isInnerModelCardinal_max3 hM.isInnerModelCardinal_omega0
            (hM.isInnerModelCardinal_modelCard hNβM) (hM.isInnerModelCardinal_modelCard hpM)
        have hProdCard : M.modelCard ((nameSlice M pSet β).prod pSet) ≤ μ :=
          hM.modelCard_prod_le hNβM hpM (le_max_left _ _) hμCard
            ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_right _ _))
        have hle1 := hM.modelCard_le_of_subset hNαM (hzf.powersetM_mem hProdM) hSub
        have hle2 := hM.modelCard_powersetM_le_of_le hProdM hμCard.1
          (by rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hμCard]; exact hProdCard)
        exact (hle1.trans hle2).trans_lt
          (hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hμlt)
      · have hlim : ∀ β < α, β + 1 < α := fun β hβα ↦
          lt_of_le_of_ne (Order.succ_le_of_lt hβα) (fun hEq ↦ hsucc ⟨β, hEq.symm⟩)
        obtain ⟨F, hFM, hFpf, hFdom, hFval⟩ := hzf.exists_nameSlice_func hpM hαM
        let Ran := ZFSet.pfaRn F
        have hRanM : Ran ∈ M := hzf.zfRan_mem hFM
        have hRanCard : M.modelCard Ran < κ := by
          have hFFunc : ZFSet.IsFunc α.toZFSet Ran F :=
            ⟨fun w hw ↦ by
              obtain ⟨a, b, rfl⟩ := hFpf.1 w hw
              exact ZFSet.pair_mem_prod.mpr
                ⟨hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩,
                 ZFSet.pfa_mem_ran_i.mpr ⟨a, hw⟩⟩,
             fun a ha ↦ ⟨ZFSet.zfApp F a, ZFSet.pair_zfApp_mem (hFdom.symm ▸ ha),
               fun y hy ↦ hFpf.2 a y _ hy (ZFSet.pair_zfApp_mem (hFdom.symm ▸ ha))⟩⟩
          have h1 := hM.modelCard_le_of_surjection hαM hRanM hFM hFFunc fun y hy ↦ by
            obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
            exact ⟨a, hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hay⟩, hay⟩
          exact (h1.trans (hM.modelCard_toZFSet_le hαM)).trans_lt hα
        have hEq : nameSlice M pSet α = ZFSet.sUnion Ran := by
          ext τ
          rw [mem_nameSlice_iff, ZFSet.mem_sUnion]
          constructor
          · rintro ⟨hτM, β, hβα, hsub⟩
            refine ⟨nameSlice M pSet (β + 1),
              ZFSet.pfa_mem_ran_i.mpr ⟨(β + 1).toZFSet, ?_⟩,
              mem_nameSlice_add_one_iff.mpr ⟨hτM, hsub⟩⟩
            rw [← hFval (β + 1) (hlim β hβα)]
            exact ZFSet.pair_zfApp_mem
              (hFdom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlim β hβα))
          · rintro ⟨N, hNRan, hτN⟩
            obtain ⟨a, haN⟩ := ZFSet.pfa_mem_ran_i.mp hNRan
            obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
              (hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨N, haN⟩)
            have hNEq : N = nameSlice M pSet β := by
              rw [← hFval β hβα]
              exact (ZFSet.zfApp_eq_of_pair_mem hFpf haN).symm
            subst hNEq
            exact mem_nameSlice_iff.mp (nameSlice_subset_of_le hβα.le hτN)
        rw [hEq]
        refine hM.modelCard_sUnion_lt_of_isModelSupercompact hκ hRanM hRanCard fun N hNRan ↦ ?_
        obtain ⟨a, haN⟩ := ZFSet.pfa_mem_ran_i.mp hNRan
        obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
          (hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨N, haN⟩)
        have hNEq : N = nameSlice M pSet β := by
          rw [← hFval β hβα]
          exact (ZFSet.zfApp_eq_of_pair_mem hFpf haN).symm
        rw [hNEq]
        exact ih β hβα (hβα.trans hα)

/-- Helper: `rankSlice M θ` for an `M`-cardinal `θ > ω` is closed under `ZFSet.pair`. -/
theorem pair_mem_rankSlice_of_card {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M θ) (hb : b ∈ rankSlice M θ) :
    ZFSet.pair a b ∈ rankSlice M θ := by
  have hlim := hM.pfa_isSuccLim_card hωθ.le hθ
  obtain ⟨har, haM⟩ := mem_rankSlice_iff.mp ha
  obtain ⟨hbr, hbM⟩ := mem_rankSlice_iff.mp hb
  let γ := max a.rank b.rank + 1
  have hγθ : γ < θ :=
    hlim.succ_lt (max_lt (ZFSet.mem_vonNeumann.mp har) (ZFSet.mem_vonNeumann.mp hbr))
  have hγ2 : γ + 2 < θ := by
    have h1 : γ + 1 < θ := hlim.succ_lt hγθ
    have h2 : (γ + 1) + 1 < θ := hlim.succ_lt h1
    rw [add_assoc, show (1 : Ordinal.{u}) + 1 = 2 from one_add_one_eq_two] at h2
    exact h2
  exact rankSlice_subset_of_le hγ2.le (pair_mem_rankSlice hM
    (mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_left _ _)), haM⟩)
    (mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_right _ _)), hbM⟩))

/-- For supercompact `κ` in `M`, if `pSet ∈ rankSlice M κ` and `α < κ`, then
`nameSlice M pSet α ∈ rankSlice M κ`. -/
theorem IsZFCModel.nameSlice_mem_rankSlice_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet : ZFSet.{u}} (hpV : pSet ∈ rankSlice M κ) {α : Ordinal.{u}} (hα : α < κ) :
    nameSlice M pSet α ∈ rankSlice M κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVtr : (rankSlice M κ).IsTransitive := rankSlice_isTransitive htr κ
  have hpM : pSet ∈ M := (mem_rankSlice_iff.mp hpV).2
  have hpCard : M.modelCard pSet < κ :=
    (hM.modelCard_le_of_subset hpM (hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hpM)) fun z hz ↦
      mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hz), htr.mem_of_mem hpM hz⟩).trans_lt
      (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpV).1))
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hα hκ.2.1.1
    have hNαM : nameSlice M pSet α ∈ M := hzf.nameSlice_mem hpM hαM
    have hCard : M.modelCard (nameSlice M pSet α) < κ :=
      hM.modelCard_nameSlice_lt_of_isModelSupercompact hκ hpM hpCard hα
    refine hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hNαM (fun τ hτ ↦ ?_) hCard
    obtain ⟨hτM, β, hβα, hτSub⟩ := mem_nameSlice_iff.mp hτ
    have hNβV : nameSlice M pSet β ∈ rankSlice M κ := ih β hβα (hβα.trans hα)
    have hProdSub : (nameSlice M pSet β).prod pSet ⊆ rankSlice M κ := fun w hw ↦ by
      obtain ⟨σ, hσ, p, hp, rfl⟩ := ZFSet.mem_prod.mp hw
      exact pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 (hVtr _ hNβV hσ) (hVtr _ hpV hp)
    have hProdCard : M.modelCard ((nameSlice M pSet β).prod pSet) < κ := by
      have hNβCard :=
        hM.modelCard_nameSlice_lt_of_isModelSupercompact hκ hpM hpCard (hβα.trans hα)
      let μ := max Ordinal.omega0 (max (M.modelCard (nameSlice M pSet β)) (M.modelCard pSet))
      have hμlt : μ < κ := max_lt hκ.1 (max_lt hNβCard hpCard)
      have hμCard : M.IsInnerModelCardinal μ :=
        isInnerModelCardinal_max3 hM.isInnerModelCardinal_omega0
          (hM.isInnerModelCardinal_modelCard
            (hzf.nameSlice_mem hpM (hzf.ord_mem_of_lt (hβα.trans hα) hκ.2.1.1)))
          (hM.isInnerModelCardinal_modelCard hpM)
      exact (hM.modelCard_prod_le
        (hzf.nameSlice_mem hpM (hzf.ord_mem_of_lt (hβα.trans hα) hκ.2.1.1)) hpM
        (le_max_left _ _) hμCard ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hμlt
    have hProdM := hzf.isRudimentaryClosed.prod_mem
      (hzf.nameSlice_mem hpM (hzf.ord_mem_of_lt (hβα.trans hα) hκ.2.1.1)) hpM
    have hProdV : (nameSlice M pSet β).prod pSet ∈ rankSlice M κ :=
      hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hProdM hProdSub hProdCard
    have hPrk : ((nameSlice M pSet β).prod pSet).rank < κ :=
      ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hProdV).1
    have hτrk : τ.rank ≤ ((nameSlice M pSet β).prod pSet).rank :=
      ZFSet.subset_vonNeumann.mp fun z hz ↦
        ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (hτSub hz))
    exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hτrk.trans_lt hPrk), hτM⟩

/-- For supercompact `κ` in `M`, `rankSlice M κ` admits a bijection `E : κ ≃ rankSlice M κ`
in `M`. -/
theorem IsZFCModel.exists_bijection_rankSlice_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    ∃ E ∈ M, ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E := by
  obtain ⟨E, hEM, hEBij⟩ := hM.exists_bijection_modelCard (hM.isZFModel.pfa_rSlice_mem hκ.2.1.1)
  rw [hM.modelCard_rankSlice_kappa_eq hκ] at hEBij
  exact ⟨E, hEM, hEBij⟩

theorem isClassCountable_iff_isModelCountable {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x : ZFSet.{u}} :
    IsClassCountable M x ↔ M.IsModelCountable x := by
  rw [isClassCountable_iff, isModelCountable_iff]
  constructor
  · rintro ⟨hxM, _, _, rfl, f, hfM, hfInj⟩
    exact ⟨hxM, f, hfM, hfInj⟩
  · rintro ⟨hxM, f, hfM, hfInj⟩
    exact ⟨hxM, Ordinal.omega0.toZFSet, hM.pfa_omega0_mem, rfl, f, hfM, hfInj⟩

theorem isClassCountable_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {x : ZFSet.{u}} (hxθ : x ∈ rankSlice M θ) :
    IsClassCountable (setClass (rankSlice M θ)) x ↔ M.IsModelCountable x := by
  have hωR : Ordinal.omega0.toZFSet ∈ rankSlice M θ :=
    ord_mem_rankSlice hM.pfa_omega0_mem hωθ
  rw [isClassCountable_iff, isModelCountable_iff, mem_setClass_iff]
  constructor
  · rintro ⟨_, _, _, rfl, f, hfR, hfInj⟩
    exact ⟨(mem_rankSlice_iff.mp hxθ).2, f, (mem_rankSlice_iff.mp hfR).2, hfInj⟩
  · rintro ⟨_, f, hfM, hfInj⟩
    have hfR : f ∈ rankSlice M θ := by
      have hlim := hM.pfa_isSuccLim_card hωθ.le hθ
      have hxrk : x.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hxθ).1
      let γ := max x.rank Ordinal.omega0 + 1
      have hγlt : γ < θ := hlim.succ_lt (max_lt hxrk hωθ)
      have hγ2 : γ + 2 < θ := by
        have h1 : γ + 1 < θ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hγlt
        have h2 : γ + 1 + 1 < θ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt h1
        rw [add_assoc, show (1 : Ordinal.{u}) + 1 = 2 from one_add_one_eq_two] at h2
        exact h2
      have hγ3 : γ + 2 + 1 < θ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hγ2
      have hfrk : f.rank ≤ γ + 2 :=
        ZFSet.subset_vonNeumann.mp fun w hw ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfInj.1.1 hw)
          have haγ : a ∈ rankSlice M γ := mem_rankSlice_iff.mpr
            ⟨ZFSet.mem_vonNeumann.mpr
              ((ZFSet.rank_lt_of_mem ha).trans_le ((le_max_left _ _).trans (Order.le_succ _))),
             hM.isTransitiveClass.mem_of_mem (mem_rankSlice_iff.mp hxθ).2 ha⟩
          have hbγ : b ∈ rankSlice M γ := mem_rankSlice_iff.mpr
            ⟨ZFSet.mem_vonNeumann.mpr
              ((ZFSet.rank_lt_of_mem hb).trans_le
                ((by rw [Ordinal.rank_toZFSet]; exact le_max_right _ _ :
                  Ordinal.omega0.toZFSet.rank ≤ max x.rank Ordinal.omega0).trans
                  (Order.le_succ _))),
             hM.isTransitiveClass.mem_of_mem hM.pfa_omega0_mem hb⟩
          exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hM haγ hbγ)).1
      have h2lt : γ + 2 < γ + 2 + 1 := by
        rw [← Order.succ_eq_add_one]; exact Order.lt_succ (γ + 2)
      exact mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (hfrk.trans_lt (h2lt.trans hγ3)), hfM⟩
    exact ⟨hxθ, Ordinal.omega0.toZFSet, hωR, rfl, f, hfR, hfInj⟩

end SupercompactBounds

/-! ### 2. Successor Collapse Enumeration (`csColEnum`, `csColQ`) -/

section SuccessorCollapseEnum

/-- Shifted enumeration `{ pair (insert η η) τ | pair η τ ∈ E, τ ∈ K }` for successor
collapse stages (shifted by `+1` so `∅` is reserved as the top element). -/
noncomputable def csColEnum (E K : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun η : ZFSet.pfaDm E ↦
    ZFSet.iUnion fun τ : K ↦
      @ite _ (ZFSet.pair η.1 τ.1 ∈ E) (Classical.dec _)
        {ZFSet.pair (insert η.1 η.1) τ.1} ∅

/-- Ordinal carrier `insert ∅ (⋃_{pair η τ ∈ E, τ ∈ K} (η + 2))` for successor collapse
stages. -/
noncomputable def csColQ (E K : ZFSet.{u}) : ZFSet.{u} :=
  insert ∅ (ZFSet.iUnion fun η : ZFSet.pfaDm E ↦
    @ite _ (∃ τ ∈ K, ZFSet.pair η.1 τ ∈ E) (Classical.dec _)
      (insert (insert η.1 η.1) (insert η.1 η.1)) ∅)

@[simp]
theorem mem_csColEnum_iff {E K w : ZFSet.{u}} :
    w ∈ csColEnum E K ↔
      ∃ η, ∃ τ ∈ K, ZFSet.pair η τ ∈ E ∧ w = ZFSet.pair (insert η η) τ := by
  simp only [csColEnum, ZFSet.mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨η, _, τ, hτK, hw⟩
    split_ifs at hw with h
    · exact ⟨η, τ, hτK, h, ZFSet.mem_singleton.mp hw⟩
    · exact (ZFSet.notMem_empty w hw).elim
  · rintro ⟨η, τ, hτK, hE, rfl⟩
    refine ⟨η, ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩, τ, hτK, ?_⟩
    simp only [hE, ↓reduceIte, ZFSet.mem_singleton]

@[simp]
theorem mem_csColQ_iff {E K ξ : ZFSet.{u}} :
    ξ ∈ csColQ E K ↔
      ξ = ∅ ∨ ∃ η, ∃ τ ∈ K, ZFSet.pair η τ ∈ E ∧
        (ξ = insert η η ∨ ξ = η ∨ ξ ∈ η) := by
  simp only [csColQ, ZFSet.mem_insert_iff, ZFSet.mem_iUnion, Subtype.exists]
  constructor
  · rintro (rfl | ⟨η, _, hξ⟩)
    · exact .inl rfl
    · split_ifs at hξ with h
      · obtain ⟨τ, hτK, hE⟩ := h
        simp only [ZFSet.mem_insert_iff] at hξ
        exact .inr ⟨η, τ, hτK, hE, hξ⟩
      · exact (ZFSet.notMem_empty ξ hξ).elim
  · rintro (rfl | ⟨η, τ, hτK, hE, hξ⟩)
    · exact .inl rfl
    · refine .inr ⟨η, ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩, ?_⟩
      split_ifs with h
      · simpa only [ZFSet.mem_insert_iff] using hξ
      · exact (h ⟨τ, hτK, hE⟩).elim

theorem empty_mem_csColQ (E K : ZFSet.{u}) : (∅ : ZFSet.{u}) ∈ csColQ E K :=
  mem_csColQ_iff.mpr (.inl rfl)

theorem ord_succ_injective {η₁ η₂ : ZFSet.{u}}
    (h₁ : η₁.IsOrdinal) (h₂ : η₂.IsOrdinal)
    (heq : insert η₁ η₁ = insert η₂ η₂) : η₁ = η₂ := by
  rw [← h₁.toZFSet_rank_eq, ← h₂.toZFSet_rank_eq] at heq ⊢
  rw [← Ordinal.toZFSet_add_one, ← Ordinal.toZFSet_add_one] at heq
  have hord := Ordinal.toZFSet_injective heq
  exact congrArg Ordinal.toZFSet (Order.succ_injective hord)

theorem csColEnum_isZFPartialFunc {E K : ZFSet.{u}}
    (hEpf : ZFSet.IsZFPartialFunc E)
    (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal) :
    ZFSet.IsZFPartialFunc (csColEnum E K) := by
  refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
  · obtain ⟨η, τ, _, _, rfl⟩ := mem_csColEnum_iff.mp hw
    exact ⟨insert η η, τ, rfl⟩
  · obtain ⟨η₁, τ₁, _, hE1, hEq1⟩ := mem_csColEnum_iff.mp h1
    obtain ⟨η₂, τ₂, _, hE2, hEq2⟩ := mem_csColEnum_iff.mp h2
    obtain ⟨ha1, hb1⟩ := ZFSet.pair_injective hEq1
    obtain ⟨ha2, hb2⟩ := ZFSet.pair_injective hEq2
    have hη1 : η₁.IsOrdinal := hEord η₁ (ZFSet.pfa_mem_dom_i.mpr ⟨τ₁, hE1⟩)
    have hη2 : η₂.IsOrdinal := hEord η₂ (ZFSet.pfa_mem_dom_i.mpr ⟨τ₂, hE2⟩)
    have hηEq : η₁ = η₂ := ord_succ_injective hη1 hη2 (ha1.symm.trans ha2)
    subst hηEq
    rw [hb1, hb2]
    exact hEpf.2 η₁ τ₁ τ₂ hE1 hE2

theorem csColQ_isOrdinal {E K : ZFSet.{u}}
    (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal) :
    (csColQ E K).IsOrdinal := by
  have hmemOrd : ∀ ξ ∈ csColQ E K, ξ.IsOrdinal := by
    intro ξ hξ
    rcases mem_csColQ_iff.mp hξ with rfl | ⟨η, τ, _, hE, h1 | h2 | h3⟩
    · exact ZFSet.isOrdinal_empty
    · have hη := hEord η (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩)
      rw [h1, ← hη.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one]
      exact ZFSet.isOrdinal_toZFSet _
    · rw [h2]; exact hEord η (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩)
    · have hη := hEord η (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩)
      rw [← hη.toZFSet_rank_eq] at h3
      obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h3
      exact ZFSet.isOrdinal_toZFSet γ
  have htr : (csColQ E K).IsTransitive := by
    intro ξ hξ y hyξ
    rcases mem_csColQ_iff.mp hξ with rfl | ⟨η, τ, hτK, hE, h1 | h2 | hξη⟩
    · exact (ZFSet.notMem_empty y hyξ).elim
    · rw [h1] at hyξ
      rcases ZFSet.mem_insert_iff.mp hyξ with hyEq | hyη
      · exact mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inr (.inl hyEq)⟩)
      · exact mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inr (.inr hyη)⟩)
    · rw [h2] at hyξ
      exact mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inr (.inr hyξ)⟩)
    · have hη := hEord η (ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩)
      exact mem_csColQ_iff.mpr
        (.inr ⟨η, τ, hτK, hE, .inr (.inr (hη.isTransitive ξ hξη hyξ))⟩)
  exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
    ⟨htr, fun z hz ↦ (hmemOrd z hz).isTransitive⟩

theorem IsZFModel.csColEnum_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {E K : ZFSet.{u}} (hEM : E ∈ M) (hKM : K ∈ M) :
    csColEnum E K ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let domE := ZFSet.pfaDm E
  have hdomM : domE ∈ M := hM.zfDom_mem hEM
  have hSuccDef : ModelDef M 2 fun xs ↦ (xs 1).1 = insert (xs 0).1 (xs 0).1 :=
    (uDef_isInsert.toModelDef htr).relabel ![0, 0, 1]
  obtain ⟨S, hSM, hSspec⟩ := ModelDef.replacement (R := fun x y : M ↦ y.1 = insert x.1 x.1)
    hM.satisfiesReplacement hdomM hSuccDef
    fun x _ ↦ ⟨⟨insert x.1 x.1, hrud.insert_mem x.2 x.2⟩, rfl, fun _ h ↦ Subtype.ext h⟩
  have hBaseM : S.prod K ∈ M := hrud.prod_mem hSM hKM
  have hPdef : ModelDef M 1 fun xs ↦
      ∃ η τ : M, τ.1 ∈ K ∧ ZFSet.pair η.1 τ.1 ∈ E ∧
        (xs 0).1 = ZFSet.pair (insert η.1 η.1) τ.1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨η, τ, hτK, hE, hw⟩
        exact ⟨η, τ, ⟨insert η.1 η.1, hrud.insert_mem η.2 η.2⟩, hτK, hE, rfl, hw⟩
      · rintro ⟨η, τ, s, hτK, hE, hs, hw⟩
        exact ⟨η, τ, hτK, hE, hs ▸ hw⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 1 ⟨K, hKM⟩).and <|
        (mDef_pairMem_const htr ⟨E, hEM⟩ 2 1).and <|
        ((uDef_isInsert.toModelDef htr).relabel ![2, 2, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![0, 1, 3])
  have hEq : csColEnum E K = (S.prod K).sep fun w ↦
      ∃ η τ : M, τ.1 ∈ K ∧ ZFSet.pair η.1 τ.1 ∈ E ∧
        w = ZFSet.pair (insert η.1 η.1) τ.1 := by
    ext w
    rw [mem_csColEnum_iff, ZFSet.mem_sep]
    constructor
    · rintro ⟨η, τ, hτK, hE, rfl⟩
      have hηdom : η ∈ domE := ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩
      have hηM : η ∈ M := htr.mem_of_mem hdomM hηdom
      have hτM : τ ∈ M := htr.mem_of_mem hKM hτK
      refine ⟨ZFSet.pair_mem_prod.mpr
        ⟨(hSspec (insert η η)).mpr
          ⟨hrud.insert_mem hηM hηM, ⟨η, hηM⟩, hηdom, rfl⟩, hτK⟩,
        ⟨η, hηM⟩, ⟨τ, hτM⟩, hτK, hE, rfl⟩
    · rintro ⟨_, η, τ, hτK, hE, rfl⟩
      exact ⟨η.1, τ.1, hτK, hE, rfl⟩
  rw [hEq]
  exact hPdef.sep_mem htr hM.satisfiesComprehension hBaseM

theorem IsZFModel.csColQ_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {E K : ZFSet.{u}} (hEM : E ∈ M) (hKM : K ∈ M) :
    csColQ E K ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let domE := ZFSet.pfaDm E
  have hdomM : domE ∈ M := hM.zfDom_mem hEM
  have hActDef : ModelDef M 1 fun xs ↦
      ∃ τ : M, τ.1 ∈ K ∧ ZFSet.pair (xs 0).1 τ.1 ∈ E :=
    ModelDef.ex ((ModelDef.of_mem_const 0 ⟨K, hKM⟩).and
      (mDef_pairMem_const htr ⟨E, hEM⟩ 1 0))
  let A := domE.sep fun η ↦ ∃ τ : M, τ.1 ∈ K ∧ ZFSet.pair η τ.1 ∈ E
  have hAM : A ∈ M := hActDef.sep_mem htr hM.satisfiesComprehension hdomM
  have hFdef : ModelDef M 2 fun xs ↦
      (xs 1).1 = insert (insert (xs 0).1 (xs 0).1) (insert (xs 0).1 (xs 0).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨insert (xs 0).1 (xs 0).1,
          hrud.insert_mem (xs 0).2 (xs 0).2⟩, rfl, h⟩,
        fun ⟨s, hs, h⟩ ↦ hs ▸ h⟩) <|
      ModelDef.ex (((uDef_isInsert.toModelDef htr).relabel ![1, 1, 0]).and
        ((uDef_isInsert.toModelDef htr).relabel ![0, 0, 2]))
  obtain ⟨Img, hImgM, hImgSpec⟩ :=
    ModelDef.replacement (R := fun x y : M ↦ y.1 = insert (insert x.1 x.1) (insert x.1 x.1))
      hM.satisfiesReplacement hAM hFdef fun x _ ↦
        ⟨⟨insert (insert x.1 x.1) (insert x.1 x.1),
          hrud.insert_mem (hrud.insert_mem x.2 x.2) (hrud.insert_mem x.2 x.2)⟩,
          rfl, fun _ h ↦ Subtype.ext h⟩
  have hEq : csColQ E K = insert ∅ (ZFSet.sUnion Img) := by
    ext ξ
    rw [mem_csColQ_iff, ZFSet.mem_insert_iff, ZFSet.mem_sUnion]
    constructor
    · rintro (rfl | ⟨η, τ, hτK, hE, hξ⟩)
      · exact .inl rfl
      · have hηdom : η ∈ domE := ZFSet.pfa_mem_dom_i.mpr ⟨τ, hE⟩
        have hηM : η ∈ M := htr.mem_of_mem hdomM hηdom
        have hτM : τ ∈ M := htr.mem_of_mem hKM hτK
        have hηA : η ∈ A := ZFSet.mem_sep.mpr ⟨hηdom, ⟨τ, hτM⟩, hτK, hE⟩
        have hS2M : insert (insert η η) (insert η η) ∈ M :=
          hrud.insert_mem (hrud.insert_mem hηM hηM) (hrud.insert_mem hηM hηM)
        refine .inr ⟨insert (insert η η) (insert η η),
          (hImgSpec _).mpr ⟨hS2M, ⟨η, hηM⟩, hηA, rfl⟩, ?_⟩
        simpa only [ZFSet.mem_insert_iff] using hξ
    · rintro (rfl | ⟨S, hSImg, hξS⟩)
      · exact .inl rfl
      · obtain ⟨_, η, hηA, hSEq⟩ := (hImgSpec S).mp hSImg
        obtain ⟨_, τ, hτK, hE⟩ := ZFSet.mem_sep.mp hηA
        dsimp only at hSEq
        rw [hSEq] at hξS
        simp only [ZFSet.mem_insert_iff] at hξS
        exact .inr ⟨η.1, τ.1, hτK, hE, hξS⟩
  rw [hEq]
  exact hrud.insert_mem hrud.empty_mem (hrud.sUnion_mem hImgM)

/-- Whenever `K := nameSlice M pSet (colSliceOrd om1 β) ⊆ pfaRn E` and `E` is a partial function
on ordinals, `(csColQ E K, csColEnum E K)` satisfies `CoversColNames`. -/
theorem coversColNames_csCol {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet om1 β E : ZFSet.{u}} (hpM : pSet ∈ M) (hom1M : om1 ∈ M) (hβM : β ∈ M)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal)
    (hEpf : ZFSet.IsZFPartialFunc E) (hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal)
    (hSub : nameSlice M pSet (colSliceOrd om1 β) ⊆ ZFSet.pfaRn E) :
    CoversColNames M pSet om1 β
      (csColQ E (nameSlice M pSet (colSliceOrd om1 β)))
      (csColEnum E (nameSlice M pSet (colSliceOrd om1 β))) := by
  let K := nameSlice M pSet (colSliceOrd om1 β)
  have hKM : K ∈ M := hM.nameSlice_mem hpM (colSliceSet_mem_of_isOrdinal hM hom1 hβ hom1M hβM)
  have henumPf : ZFSet.IsZFPartialFunc (csColEnum E K) := csColEnum_isZFPartialFunc hEpf hEord
  refine (coversColNames_iff hM hpM hom1M hβM hom1 hβ henumPf).mpr fun τ hτK ↦ ?_
  obtain ⟨η, hητ⟩ := ZFSet.pfa_mem_ran_i.mp (hSub hτK)
  let a := insert η η
  have haQ : a ∈ csColQ E K := mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hητ, .inl rfl⟩)
  have hane : a ≠ ∅ := fun h ↦ ZFSet.notMem_empty η (h ▸ ZFSet.mem_insert η η)
  have hpair : ZFSet.pair a τ ∈ csColEnum E K :=
    mem_csColEnum_iff.mpr ⟨η, τ, hτK, hητ, rfl⟩
  refine ⟨a, haQ, ?_⟩
  have hca : τ = candApp K (csColEnum E K) a :=
    (isClassCandApp_iff hM.isTransitiveClass hKM henumPf hM.isRudimentaryClosed.empty_mem).mp
      ⟨hM.isTransitiveClass.mem_of_mem hKM hτK, .inl ⟨hane, hpair, hτK⟩⟩
  exact hca.symm

/-- For supercompact `κ` in `M`, a bijection `E : κ ≃ rankSlice M κ` in `M`, and
`K ∈ rankSlice M κ`, both `csColQ E K` and `csColEnum E K` lie in `rankSlice M κ` and have
`M`-cardinality `< κ`. -/
theorem IsZFCModel.csCol_mem_rankSlice_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {E K : ZFSet.{u}} (hEM : E ∈ M) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hKV : K ∈ rankSlice M κ) :
    csColQ E K ∈ rankSlice M κ ∧ csColEnum E K ∈ rankSlice M κ ∧
      M.modelCard (csColQ E K) < κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVtr : (rankSlice M κ).IsTransitive := rankSlice_isTransitive htr κ
  have hKM : K ∈ M := (mem_rankSlice_iff.mp hKV).2
  have hKCard : M.modelCard K < κ :=
    (hM.modelCard_le_of_subset hKM (hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hKM)) fun z hz ↦
      mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hz), htr.mem_of_mem hKM hz⟩).trans_lt
      (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hKV).1))
  have hreg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  have hlim := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
  let eInv := ZFSet.pfaIv (rankSlice M κ) κ.toZFSet E
  have heInvM : eInv ∈ M := hzf.pfaInv_mem (hzf.pfa_rSlice_mem hκ.2.1.1) hκ.2.1.1 hEM
  have heInvBij := ZFSet.pfaIv_isZFBij hEBij
  let A := ZFSet.pfaRn (ZFSet.zfRestrict eInv K)
  have hAM : A ∈ M := hzf.zfRan_mem (hzf.zfRestrict_mem heInvM hKM)
  have hAsub : A ⊆ κ.toZFSet := fun η hη ↦ by
    obtain ⟨τ, hτη⟩ := ZFSet.pfa_mem_ran_i.mp hη
    exact (ZFSet.pair_mem_prod.mp (heInvBij.1.1 (ZFSet.pair_mem_zfRestrict_iff.mp hτη).1)).2
  have hACard : M.modelCard A < κ := by
    have hRFunc : ZFSet.IsFunc K A (ZFSet.zfRestrict eInv K) :=
      ⟨fun w hw ↦ by
        obtain ⟨_, τ, hτK, η, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
        exact ZFSet.pair_mem_prod.mpr ⟨hτK, ZFSet.pfa_mem_ran_i.mpr ⟨τ, hw⟩⟩,
       fun τ hτK ↦ by
        obtain ⟨η, hτη, huniq⟩ := heInvBij.1.2 τ (hVtr K hKV hτK)
        exact ⟨η, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hτη, hτK⟩,
          fun y hy ↦ huniq y (ZFSet.pair_mem_zfRestrict_iff.mp hy).1⟩⟩
    exact (hM.modelCard_le_of_surjection hKM hAM (hzf.zfRestrict_mem heInvM hKM) hRFunc
      fun η hη ↦ by
        obtain ⟨τ, hτη⟩ := ZFSet.pfa_mem_ran_i.mp hη
        exact ⟨τ, (ZFSet.pair_mem_zfRestrict_iff.mp hτη).2, hτη⟩).trans_lt hKCard
  obtain ⟨δ, hδκ, hAbd⟩ :=
    hM.exists_bound_lt_of_isInnerModelRegularCardinal hreg hAM hACard hAsub
  have hδ2 : δ + 2 < κ := by
    have h1 : δ + 1 < κ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hδκ
    have h2 : δ + 1 + 1 < κ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt h1
    rw [add_assoc, show (1 : Ordinal.{u}) + 1 = 2 from one_add_one_eq_two] at h2
    exact h2
  have h02 : (0 : Ordinal.{u}) < 2 :=
    (zero_lt_one : (0 : Ordinal.{u}) < 1).trans
      (by rw [← one_add_one_eq_two, ← Order.succ_eq_add_one]; exact Order.lt_succ 1)
  have hδlt2 : δ < δ + 2 := lt_add_of_pos_right δ h02
  have hQsub : csColQ E K ⊆ (δ + 2).toZFSet := by
    intro ξ hξ
    rcases mem_csColQ_iff.mp hξ with rfl | ⟨η, τ, hτK, hE, hξCase⟩
    · rw [← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (zero_le.trans_lt hδlt2)
    · have hηA : η ∈ A := ZFSet.pfa_mem_ran_i.mpr
        ⟨τ, ZFSet.pair_mem_zfRestrict_iff.mpr
          ⟨ZFSet.pair_mem_zfInv_iff.mpr
            ⟨hVtr K hKV hτK, (ZFSet.pair_mem_prod.mp (hEBij.1.1 hE)).1, hE⟩, hτK⟩⟩
      obtain ⟨γ, hγδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hAbd hηA)
      rcases hξCase with rfl | rfl | hξγ
      · rw [← Ordinal.toZFSet_add_one]
        have hγ1 : γ + 1 ≤ δ := by
          rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hγδ
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ1.trans_lt hδlt2)
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγδ.trans hδlt2)
      · obtain ⟨ζ, hζγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξγ
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((hζγ.trans hγδ).trans hδlt2)
  have hQrk : (csColQ E K).rank ≤ δ + 2 :=
    ZFSet.subset_vonNeumann.mp fun z hz ↦ by
      obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hQsub hz)
      exact ZFSet.mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact hζ)
  have hQM : csColQ E K ∈ M := hzf.csColQ_mem hEM hKM
  have hQV : csColQ E K ∈ rankSlice M κ :=
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hQrk.trans_lt hδ2), hQM⟩
  have hQCard : M.modelCard (csColQ E K) < κ :=
    (hM.modelCard_le_of_subset hQM (hzf.ord_mem_of_lt hδ2 hκ.2.1.1) hQsub).trans_lt
      ((hM.modelCard_toZFSet_le (hzf.ord_mem_of_lt hδ2 hκ.2.1.1)).trans_lt hδ2)
  have hEnumM : csColEnum E K ∈ M := hzf.csColEnum_mem hEM hKM
  have hEnumSub : csColEnum E K ⊆ (csColQ E K).prod K := fun w hw ↦ by
    obtain ⟨η, τ, hτK, hE, rfl⟩ := mem_csColEnum_iff.mp hw
    exact ZFSet.pair_mem_prod.mpr
      ⟨mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inl rfl⟩), hτK⟩
  have hEnumV : csColEnum E K ∈ rankSlice M κ := by
    have hEsubV : csColEnum E K ⊆ rankSlice M κ := fun w hw ↦ by
      obtain ⟨a, haQ, τ, hτK, rfl⟩ := ZFSet.mem_prod.mp (hEnumSub hw)
      exact pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 (hVtr _ hQV haQ) (hVtr _ hKV hτK)
    let μ := max Ordinal.omega0 (max (M.modelCard (csColQ E K)) (M.modelCard K))
    have hμlt : μ < κ := max_lt hκ.1 (max_lt hQCard hKCard)
    have hμCard : M.IsInnerModelCardinal μ :=
      isInnerModelCardinal_max3 hM.isInnerModelCardinal_omega0
        (hM.isInnerModelCardinal_modelCard hQM) (hM.isInnerModelCardinal_modelCard hKM)
    have hECard : M.modelCard (csColEnum E K) < κ :=
      (hM.modelCard_le_of_subset hEnumM
        (hzf.isRudimentaryClosed.prod_mem hQM hKM) hEnumSub).trans_lt
        ((hM.modelCard_prod_le hQM hKM (le_max_left _ _) hμCard
          ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hμlt)
    exact hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hEnumM hEsubV hECard
  exact ⟨hQV, hEnumV, hQCard⟩

end SuccessorCollapseEnum

/-! ### 3. Transitive-Class Stage Predicates and Uniform Definability -/

section StageDefinability

/-- Transitive-class predicate asserting `enum = csColEnum E K`. -/
def HasCSColEnum (C : ZFClass.{u}) (E K enum : ZFSet.{u}) : Prop :=
  ∀ w ∈ C, w ∈ enum ↔
    ∃ η ∈ C, ∃ τ ∈ K, ZFSet.pair η τ ∈ E ∧ w = ZFSet.pair (insert η η) τ

@[simp]
theorem hasCSColEnum_iff {C : ZFClass.{u}} {E K enum : ZFSet.{u}} :
    HasCSColEnum C E K enum ↔
      ∀ w ∈ C, w ∈ enum ↔
        ∃ η ∈ C, ∃ τ ∈ K,
          ZFSet.pair η τ ∈ E ∧ w = ZFSet.pair (insert η η) τ := Iff.rfl

theorem uDef_hasCSColEnum :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ HasCSColEnum C (xs 0).1 (xs 1).1 (xs 2).1) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    UniformDef.all <| (UniformDef.of_mem 0 3).iff <|
      UniformDef.ex <| UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
      (uDef_pairMem.relabel ![1, 0, 3]).and <|
      UniformDef.ex <| (uDef_isInsert.relabel ![2, 2, 0]).and <|
        (uDef_isPair.relabel ![0, 1, 3])
  simp only [hasCSColEnum_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · intro h w
    rw [h w.1 w.2]
    constructor
    · rintro ⟨η, hηC, τ, hτK, hE, hw⟩
      have hsC : insert η η ∈ C := pfa_pairL_mem htr (hw ▸ w.2)
      exact ⟨⟨η, hηC⟩, ⟨τ, htr.mem_of_mem (xs 1).2 hτK⟩,
        hτK, hE, ⟨insert η η, hsC⟩, rfl, hw⟩
    · rintro ⟨η, τ, hτK, hE, s, hs, hw⟩
      exact ⟨η.1, η.2, τ.1, hτK, hE, hs ▸ hw⟩
  · intro h w hwC
    rw [h ⟨w, hwC⟩]
    constructor
    · rintro ⟨η, τ, hτK, hE, s, hs, hw⟩
      exact ⟨η.1, η.2, τ.1, hτK, hE, hs ▸ hw⟩
    · rintro ⟨η, hηC, τ, hτK, hE, hw⟩
      have hsC : insert η η ∈ C := pfa_pairL_mem htr (hw ▸ hwC)
      exact ⟨⟨η, hηC⟩, ⟨τ, htr.mem_of_mem (xs 1).2 hτK⟩,
        hτK, hE, ⟨insert η η, hsC⟩, rfl, hw⟩

theorem hasCSColEnum_iff_eq {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {E K enum : ZFSet.{u}} (hEC : E ∈ C) (henumC : enum ∈ C)
    (hSubC : ∀ w ∈ csColEnum E K, w ∈ C) :
    HasCSColEnum C E K enum ↔ enum = csColEnum E K := by
  constructor
  · intro h
    ext w
    rw [mem_csColEnum_iff]
    constructor
    · intro hw
      obtain ⟨η, _, τ, hτK, hE, rfl⟩ := (h w (htr.mem_of_mem henumC hw)).mp hw
      exact ⟨η, τ, hτK, hE, rfl⟩
    · rintro ⟨η, τ, hτK, hE, rfl⟩
      have hwC : ZFSet.pair (insert η η) τ ∈ C :=
        hSubC _ (mem_csColEnum_iff.mpr ⟨η, τ, hτK, hE, rfl⟩)
      have hηC : η ∈ C := pfa_pairL_mem htr (htr.mem_of_mem hEC hE)
      exact (h _ hwC).mpr ⟨η, hηC, τ, hτK, hE, rfl⟩
  · rintro rfl w hwC
    rw [mem_csColEnum_iff]
    exact ⟨fun ⟨η, τ, hτK, hE, hw⟩ ↦
        ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE), τ, hτK, hE, hw⟩,
      fun ⟨η, _, τ, hτK, hE, hw⟩ ↦ ⟨η, τ, hτK, hE, hw⟩⟩

/-- Transitive-class predicate asserting `Q = csColQ E K`. -/
def HasCSColQ (C : ZFClass.{u}) (E K Q : ZFSet.{u}) : Prop :=
  ∀ ξ ∈ C, ξ ∈ Q ↔
    ξ = ∅ ∨ ∃ η ∈ C, ∃ τ ∈ K, ZFSet.pair η τ ∈ E ∧
      (ξ ∈ η ∨ ξ = η ∨ ξ = insert η η)

@[simp]
theorem hasCSColQ_iff {C : ZFClass.{u}} {E K Q : ZFSet.{u}} :
    HasCSColQ C E K Q ↔
      ∀ ξ ∈ C, ξ ∈ Q ↔
        ξ = ∅ ∨ ∃ η ∈ C, ∃ τ ∈ K, ZFSet.pair η τ ∈ E ∧
          (ξ ∈ η ∨ ξ = η ∨ ξ = insert η η) := Iff.rfl

theorem uDef_hasCSColQ :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ HasCSColQ C (xs 0).1 (xs 1).1 (xs 2).1) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    UniformDef.all <| (UniformDef.of_mem 0 3).iff <|
      (uDef_isEmpty.relabel ![0]).or <|
      UniformDef.ex <| UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
      (uDef_pairMem.relabel ![1, 0, 3]).and <|
        ((UniformDef.of_mem 2 1).or <|
          (UniformDef.of_eq 2 1).or <|
          (uDef_isInsert.relabel ![1, 1, 2]))
  simp only [hasCSColQ_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · intro h ξ
    rw [h ξ.1 ξ.2]
    refine ⟨fun h1 ↦ h1.elim .inl fun ⟨η, hηC, τ, hτK, hE, hd⟩ ↦
        .inr ⟨⟨η, hηC⟩, ⟨τ, htr.mem_of_mem (xs 1).2 hτK⟩, hτK, hE, ?_⟩,
      fun h1 ↦ h1.elim .inl fun ⟨η, τ, hτK, hE, hd⟩ ↦
        .inr ⟨η.1, η.2, τ.1, hτK, hE, ?_⟩⟩
    · exact hd.elim .inl fun h' ↦
        h'.elim (fun heq ↦ .inr (.inl (Subtype.ext heq))) (.inr ∘ .inr)
    · exact hd.elim .inl fun h' ↦
        h'.elim (fun heq ↦ .inr (.inl (congrArg Subtype.val heq))) (.inr ∘ .inr)
  · intro h ξ hξC
    rw [h ⟨ξ, hξC⟩]
    refine ⟨fun h1 ↦ h1.elim .inl fun ⟨η, τ, hτK, hE, hd⟩ ↦
        .inr ⟨η.1, η.2, τ.1, hτK, hE, ?_⟩,
      fun h1 ↦ h1.elim .inl fun ⟨η, hηC, τ, hτK, hE, hd⟩ ↦
        .inr ⟨⟨η, hηC⟩, ⟨τ, htr.mem_of_mem (xs 1).2 hτK⟩, hτK, hE, ?_⟩⟩
    · exact hd.elim .inl fun h' ↦
        h'.elim (fun heq ↦ .inr (.inl (congrArg Subtype.val heq))) (.inr ∘ .inr)
    · exact hd.elim .inl fun h' ↦
        h'.elim (fun heq ↦ .inr (.inl (Subtype.ext heq))) (.inr ∘ .inr)

theorem hasCSColQ_iff_eq {C : ZFClass.{u}} (htr : C.IsTransitiveClass)
    {E K Q : ZFSet.{u}} (hEC : E ∈ C) (hQC : Q ∈ C)
    (hSubC : ∀ ξ ∈ csColQ E K, ξ ∈ C) :
    HasCSColQ C E K Q ↔ Q = csColQ E K := by
  constructor
  · intro h
    ext ξ
    rw [mem_csColQ_iff]
    constructor
    · intro hξ
      rcases (h ξ (htr.mem_of_mem hQC hξ)).mp hξ with
        rfl | ⟨η, _, τ, hτK, hE, h1 | h2 | h3⟩
      · exact .inl rfl
      · exact .inr ⟨η, τ, hτK, hE, .inr (.inr h1)⟩
      · exact .inr ⟨η, τ, hτK, hE, .inr (.inl h2)⟩
      · exact .inr ⟨η, τ, hτK, hE, .inl h3⟩
    · rintro (rfl | ⟨η, τ, hτK, hE, h1 | h2 | h3⟩)
      · exact (h ∅ (hSubC _ (empty_mem_csColQ E K))).mpr (.inl rfl)
      · have hξC := hSubC _ (mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inl h1⟩))
        exact (h ξ hξC).mpr (.inr ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE),
          τ, hτK, hE, .inr (.inr h1)⟩)
      · have hξC := hSubC _ (mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inr (.inl h2)⟩))
        exact (h ξ hξC).mpr (.inr ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE),
          τ, hτK, hE, .inr (.inl h2)⟩)
      · have hξC := hSubC _ (mem_csColQ_iff.mpr (.inr ⟨η, τ, hτK, hE, .inr (.inr h3)⟩))
        exact (h ξ hξC).mpr (.inr ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE),
          τ, hτK, hE, .inl h3⟩)
  · rintro rfl ξ _
    rw [mem_csColQ_iff]
    constructor
    · rintro (rfl | ⟨η, τ, hτK, hE, h1 | h2 | h3⟩)
      · exact .inl rfl
      · exact .inr
          ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE), τ, hτK, hE, .inr (.inr h1)⟩
      · exact .inr
          ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE), τ, hτK, hE, .inr (.inl h2)⟩
      · exact .inr
          ⟨η, pfa_pairL_mem htr (htr.mem_of_mem hEC hE), τ, hτK, hE, .inl h3⟩
    · rintro (rfl | ⟨η, _, τ, hτK, hE, h1 | h2 | h3⟩)
      · exact .inl rfl
      · exact .inr ⟨η, τ, hτK, hE, .inr (.inr h1)⟩
      · exact .inr ⟨η, τ, hτK, hE, .inr (.inl h2)⟩
      · exact .inr ⟨η, τ, hτK, hE, .inl h3⟩

/-- Transitive-class predicate asserting `(Q, leDot) = (1.toZFSet, trivNameLe 1.toZFSet)`. -/
def HasTrivStage (C : ZFClass.{u}) (Q leDot : ZFSet.{u}) : Prop :=
  ∃ e ∈ C, e = ∅ ∧ Q = {e} ∧
    ∃ ee ∈ C, ee = ZFSet.pair e e ∧
    ∃ c ∈ C, HasCheckName C ee c ∧
    ∃ w ∈ C, w = ZFSet.pair c e ∧ leDot = {w}

@[simp]
theorem hasTrivStage_iff {C : ZFClass.{u}} {Q leDot : ZFSet.{u}} :
    HasTrivStage C Q leDot ↔
      ∃ e ∈ C, e = ∅ ∧ Q = {e} ∧
        ∃ ee ∈ C, ee = ZFSet.pair e e ∧
        ∃ c ∈ C, HasCheckName C ee c ∧
        ∃ w ∈ C, w = ZFSet.pair c e ∧ leDot = {w} := Iff.rfl

private theorem toZFSet_one_eq : (1 : Ordinal.{u}).toZFSet = {(∅ : ZFSet.{u})} := by
  ext x
  simp only [Ordinal.mem_toZFSet_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have h0 : α ≤ 0 := Order.lt_succ_iff.mp (by rw [Order.succ_eq_add_one, zero_add]; exact hα)
    rw [nonpos_iff_eq_zero.mp h0, Ordinal.toZFSet_zero]
  · rintro rfl
    exact ⟨0, zero_lt_one, Ordinal.toZFSet_zero⟩

theorem trivNameLe_one_eq :
    trivNameLe (1 : Ordinal.{u}).toZFSet =
      {ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅)) ∅} := by
  ext w
  rw [mem_trivNameLe_iff, toZFSet_one_eq, ZFSet.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [ZFSet.mem_singleton.mp ha, ZFSet.mem_singleton.mp hb]
  · rintro rfl
    exact ⟨∅, ZFSet.mem_singleton.mpr rfl, ∅, ZFSet.mem_singleton.mpr rfl, rfl⟩

theorem uDef_hasTrivStage :
    UniformDef IsTransitiveClass.{u} 2
      (fun C xs ↦ HasTrivStage C (xs 0).1 (xs 1).1) := by
  refine UniformDef.congr (fun _ _ xs ↦ ?_) <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
      (uDef_isUpair.relabel ![0, 0, 1]).and <|
    UniformDef.ex <| (uDef_isPair.relabel ![1, 1, 0]).and <|
    UniformDef.ex <| (uDef_hasCheckName.relabel ![1, 0]).and <|
    UniformDef.ex <| (uDef_isPair.relabel ![1, 3, 0]).and <|
      (uDef_isUpair.relabel ![0, 0, 5])
  simp only [hasTrivStage_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hsing : ∀ a b : ZFSet.{u}, b = ({a, a} : ZFSet.{u}) ↔ b = {a} := fun a b ↦ by
    rw [ZFSet.pair_eq_singleton]
  constructor
  · rintro ⟨e, heC, he, hQ, ee, heeC, hee, c, hcC, hc, w, hwC, hw, hle⟩
    exact ⟨⟨e, heC⟩, he, (hsing e _).mpr hQ, ⟨ee, heeC⟩, hee, ⟨c, hcC⟩, hc,
      ⟨w, hwC⟩, hw, (hsing w _).mpr hle⟩
  · rintro ⟨e, he, hQ, ee, hee, c, hc, w, hw, hle⟩
    exact ⟨e.1, e.2, he, (hsing e.1 _).mp hQ, ee.1, ee.2, hee, c.1, c.2, hc,
      w.1, w.2, hw, (hsing w.1 _).mp hle⟩

theorem hasTrivStage_iff_eq {C : ZFClass.{u}} (heC : (∅ : ZFSet.{u}) ∈ C)
    (heeC : ZFSet.pair (∅ : ZFSet.{u}) ∅ ∈ C)
    (hcC : ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅) ∈ C)
    (hwC : ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅)) ∅ ∈ C)
    (hChkIff : ∀ c ∈ C, HasCheckName C (ZFSet.pair ∅ ∅) c ↔
      c = ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅))
    {Q leDot : ZFSet.{u}} :
    HasTrivStage C Q leDot ↔
      Q = (1 : Ordinal.{u}).toZFSet ∧ leDot = trivNameLe (1 : Ordinal.{u}).toZFSet := by
  rw [trivNameLe_one_eq, toZFSet_one_eq]
  constructor
  · rintro ⟨e, _, rfl, hQ, ee, _, rfl, c, hcC', hc, w, _, rfl, hle⟩
    rw [(hChkIff c hcC').mp hc] at hle
    exact ⟨hQ, hle⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨∅, heC, rfl, rfl, ZFSet.pair ∅ ∅, heeC, rfl,
      ZFSet.checkName ∅ (ZFSet.pair ∅ ∅), hcC, (hChkIff _ hcC).mpr rfl,
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair ∅ ∅)) ∅, hwC, rfl, rfl⟩

/-- Lookup predicate asserting `h(β) = ((Pβ, leβ), (Qβ, leDotβ))`. -/
def IsStageAt (h β Pβ leβ Qβ leDotβ : ZFSet.{u}) : Prop :=
  ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ leβ) (ZFSet.pair Qβ leDotβ)) ∈ h

@[simp]
theorem isStageAt_iff {h β Pβ leβ Qβ leDotβ : ZFSet.{u}} :
    IsStageAt h β Pβ leβ Qβ leDotβ ↔
      ZFSet.pair β (ZFSet.pair (ZFSet.pair Pβ leβ) (ZFSet.pair Qβ leDotβ)) ∈ h := Iff.rfl

theorem uDef_isStageAt :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ IsStageAt (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) := by
  refine UniformDef.congr (fun C htr xs ↦ ?_) <|
    UniformDef.ex <| (uDef_isPair.relabel ![3, 4, 0]).and <|
    UniformDef.ex <| (uDef_isPair.relabel ![6, 7, 0]).and <|
    UniformDef.ex <| (uDef_isPair.relabel ![2, 1, 0]).and <|
      (uDef_pairMem.relabel ![4, 0, 3])
  simp only [isStageAt_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · intro h
    have hvC : ZFSet.pair (ZFSet.pair (xs 2).1 (xs 3).1) (ZFSet.pair (xs 4).1 (xs 5).1) ∈ C :=
      pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 h)
    exact ⟨⟨_, pfa_pairL_mem htr hvC⟩, rfl,
      ⟨_, pfa_pairR_mem htr hvC⟩, rfl, ⟨_, hvC⟩, rfl, h⟩
  · rintro ⟨a, ha, b, hb, v, hv, h⟩
    rw [ha, hb] at hv
    exact hv ▸ h

/-- Transitive-class predicate asserting `(Pα, leα)` is the countable-support iteration poset
of length `α` built from the previous-stage table `h`. -/
def HasCSPoset (C : ZFClass.{u}) (α h Pα leα : ZFSet.{u}) : Prop :=
  (∀ p ∈ C, p ∈ Pα ↔
    ZFSet.IsZFPartialFunc p ∧
    (∃ d ∈ C, d = ZFSet.pfaDm p ∧ d ⊆ α ∧ IsClassCountable C d) ∧
    ∀ β ∈ C, ∀ σ ∈ C, ZFSet.pair β σ ∈ p →
      ∃ Pβ ∈ C, ∃ leβ ∈ C, ∃ Qβ ∈ C, ∃ leDotβ ∈ C,
        IsStageAt h β Pβ leβ Qβ leDotβ ∧
        (∃ S ∈ C, HasOrdNameSpace C Pβ Qβ S ∧ σ ∈ S) ∧
        ∃ e ∈ C, e = ∅ ∧ ∃ c ∈ C, HasCheckName C Qβ c ∧
          HasForcesMem C Pβ leβ e σ c) ∧
  (∀ w ∈ C, w ∈ leα ↔
    ∃ q ∈ Pα, ∃ p ∈ Pα, w = ZFSet.pair q p ∧
      ∀ β ∈ C, ∀ τ ∈ C, ZFSet.pair β τ ∈ p →
        ∃ σ ∈ C, ZFSet.pair β σ ∈ q ∧
        ∃ Pβ ∈ C, ∃ leβ ∈ C, ∃ Qβ ∈ C, ∃ leDotβ ∈ C,
          IsStageAt h β Pβ leβ Qβ leDotβ ∧
          ∃ qβ ∈ C, qβ = ZFSet.zfRestrict q β ∧
          ∃ e ∈ C, e = ∅ ∧
          ∃ pr ∈ C, pr = ZFSet.pfaPairN e σ τ ∧
          HasForcesMem C Pβ leβ qβ pr leDotβ)

@[simp]
theorem hasCSPoset_iff {C : ZFClass.{u}} {α h Pα leα : ZFSet.{u}} :
    HasCSPoset C α h Pα leα ↔
      (∀ p ∈ C, p ∈ Pα ↔
        ZFSet.IsZFPartialFunc p ∧
        (∃ d ∈ C, d = ZFSet.pfaDm p ∧ d ⊆ α ∧ IsClassCountable C d) ∧
        ∀ β ∈ C, ∀ σ ∈ C, ZFSet.pair β σ ∈ p →
          ∃ Pβ ∈ C, ∃ leβ ∈ C, ∃ Qβ ∈ C, ∃ leDotβ ∈ C,
            IsStageAt h β Pβ leβ Qβ leDotβ ∧
            (∃ S ∈ C, HasOrdNameSpace C Pβ Qβ S ∧ σ ∈ S) ∧
            ∃ e ∈ C, e = ∅ ∧ ∃ c ∈ C, HasCheckName C Qβ c ∧
              HasForcesMem C Pβ leβ e σ c) ∧
      (∀ w ∈ C, w ∈ leα ↔
        ∃ q ∈ Pα, ∃ p ∈ Pα, w = ZFSet.pair q p ∧
          ∀ β ∈ C, ∀ τ ∈ C, ZFSet.pair β τ ∈ p →
            ∃ σ ∈ C, ZFSet.pair β σ ∈ q ∧
            ∃ Pβ ∈ C, ∃ leβ ∈ C, ∃ Qβ ∈ C, ∃ leDotβ ∈ C,
              IsStageAt h β Pβ leβ Qβ leDotβ ∧
              ∃ qβ ∈ C, qβ = ZFSet.zfRestrict q β ∧
              ∃ e ∈ C, e = ∅ ∧
              ∃ pr ∈ C, pr = ZFSet.pfaPairN e σ τ ∧
              HasForcesMem C Pβ leβ qβ pr leDotβ) := Iff.rfl

theorem uDef_hasCSPoset :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ HasCSPoset C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  have h1 : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      ∀ p ∈ C, p ∈ (xs 2).1 ↔
        ZFSet.IsZFPartialFunc p ∧
        (∃ d ∈ C, d = ZFSet.pfaDm p ∧ d ⊆ (xs 0).1 ∧ IsClassCountable C d) ∧
        ∀ β ∈ C, ∀ σ ∈ C, ZFSet.pair β σ ∈ p →
          ∃ Pβ ∈ C, ∃ leβ ∈ C, ∃ Qβ ∈ C, ∃ leDotβ ∈ C,
            IsStageAt (xs 1).1 β Pβ leβ Qβ leDotβ ∧
            (∃ S ∈ C, HasOrdNameSpace C Pβ Qβ S ∧ σ ∈ S) ∧
            ∃ e ∈ C, e = ∅ ∧ ∃ c ∈ C, HasCheckName C Qβ c ∧
              HasForcesMem C Pβ leβ e σ c) := by
    refine UniformDef.congr (fun _ _ xs ↦ ?_) <|
      UniformDef.all <| (UniformDef.of_mem 0 3).iff <|
        (uDef_isPartialFunc.relabel ![0]).and <|
        (UniformDef.ex <| (uDef_isDom.relabel ![1, 0]).and <|
          (uDef_sub.relabel ![0, 2]).and (uDef_isClassCountable.relabel ![0])).and <|
        UniformDef.all <| UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 2]).imp <|
          UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
            (uDef_isStageAt.relabel ![8, 5, 3, 2, 1, 0]).and <|
            (UniformDef.ex <| (uDef_hasOrdNameSpace.relabel ![4, 2, 0]).and
              (UniformDef.of_mem 5 0)).and <|
            UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
            UniformDef.ex <| (uDef_hasCheckName.relabel ![3, 0]).and <|
              (uDef_hasForcesMem.relabel ![5, 4, 1, 6, 0])
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h p ↦ (h p.1 p.2).trans ?_, fun h p hp ↦ (h ⟨p, hp⟩).trans ?_⟩
    · constructor
      · rintro ⟨hpf, ⟨d, hdC, hd, hsub, hcnt⟩, hcoord⟩
        refine ⟨hpf, ⟨⟨d, hdC⟩, hd, hsub, hcnt⟩, fun β σ hβσ ↦ ?_⟩
        obtain ⟨Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, hleDotβ, hst, ⟨S, hSC, hS, hσS⟩,
          e, heC, he, c, hcC, hc, hfor⟩ := hcoord β.1 β.2 σ.1 σ.2 hβσ
        exact ⟨⟨Pβ, hPβ⟩, ⟨leβ, hleβ⟩, ⟨Qβ, hQβ⟩, ⟨leDotβ, hleDotβ⟩, hst,
          ⟨⟨S, hSC⟩, hS, hσS⟩, ⟨e, heC⟩, he, ⟨c, hcC⟩, hc, hfor⟩
      · rintro ⟨hpf, ⟨d, hd, hsub, hcnt⟩, hcoord⟩
        refine ⟨hpf, ⟨d.1, d.2, hd, hsub, hcnt⟩, fun β hβ σ hσ hβσ ↦ ?_⟩
        obtain ⟨Pβ, leβ, Qβ, leDotβ, hst, ⟨S, hS, hσS⟩, e, he, c, hc, hfor⟩ :=
          hcoord ⟨β, hβ⟩ ⟨σ, hσ⟩ hβσ
        exact ⟨Pβ.1, Pβ.2, leβ.1, leβ.2, Qβ.1, Qβ.2, leDotβ.1, leDotβ.2, hst,
          ⟨S.1, S.2, hS, hσS⟩, e.1, e.2, he, c.1, c.2, hc, hfor⟩
    · constructor
      · rintro ⟨hpf, ⟨d, hd, hsub, hcnt⟩, hcoord⟩
        refine ⟨hpf, ⟨d.1, d.2, hd, hsub, hcnt⟩, fun β hβ σ hσ hβσ ↦ ?_⟩
        obtain ⟨Pβ, leβ, Qβ, leDotβ, hst, ⟨S, hS, hσS⟩, e, he, c, hc, hfor⟩ :=
          hcoord ⟨β, hβ⟩ ⟨σ, hσ⟩ hβσ
        exact ⟨Pβ.1, Pβ.2, leβ.1, leβ.2, Qβ.1, Qβ.2, leDotβ.1, leDotβ.2, hst,
          ⟨S.1, S.2, hS, hσS⟩, e.1, e.2, he, c.1, c.2, hc, hfor⟩
      · rintro ⟨hpf, ⟨d, hdC, hd, hsub, hcnt⟩, hcoord⟩
        refine ⟨hpf, ⟨⟨d, hdC⟩, hd, hsub, hcnt⟩, fun β σ hβσ ↦ ?_⟩
        obtain ⟨Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, hleDotβ, hst, ⟨S, hSC, hS, hσS⟩,
          e, heC, he, c, hcC, hc, hfor⟩ := hcoord β.1 β.2 σ.1 σ.2 hβσ
        exact ⟨⟨Pβ, hPβ⟩, ⟨leβ, hleβ⟩, ⟨Qβ, hQβ⟩, ⟨leDotβ, hleDotβ⟩, hst,
          ⟨⟨S, hSC⟩, hS, hσS⟩, ⟨e, heC⟩, he, ⟨c, hcC⟩, hc, hfor⟩
  have h2 : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      ∀ w ∈ C, w ∈ (xs 3).1 ↔
        ∃ q ∈ (xs 2).1, ∃ p ∈ (xs 2).1, w = ZFSet.pair q p ∧
          ∀ β ∈ C, ∀ τ ∈ C, ZFSet.pair β τ ∈ p →
            ∃ σ ∈ C, ZFSet.pair β σ ∈ q ∧
            ∃ Pβ ∈ C, ∃ leβ ∈ C, ∃ Qβ ∈ C, ∃ leDotβ ∈ C,
              IsStageAt (xs 1).1 β Pβ leβ Qβ leDotβ ∧
              ∃ qβ ∈ C, qβ = ZFSet.zfRestrict q β ∧
              ∃ e ∈ C, e = ∅ ∧
              ∃ pr ∈ C, pr = ZFSet.pfaPairN e σ τ ∧
              HasForcesMem C Pβ leβ qβ pr leDotβ) := by
    refine UniformDef.congr (fun C htr xs ↦ ?_) <|
      UniformDef.all <| (UniformDef.of_mem 0 4).iff <|
        UniformDef.ex <| (UniformDef.of_mem 0 4).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
        (uDef_isPair.relabel ![1, 0, 2]).and <|
        UniformDef.all <| UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 2]).imp <|
          UniformDef.ex <| (uDef_pairMem.relabel ![2, 0, 4]).and <|
          UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
            (uDef_isStageAt.relabel ![11, 6, 3, 2, 1, 0]).and <|
            UniformDef.ex <| (uDef_isRestrict.relabel ![9, 7, 0]).and <|
            UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
            UniformDef.ex <| (uDef_isPairName.relabel ![1, 7, 8, 0]).and <|
              (uDef_hasForcesMem.relabel ![6, 5, 2, 0, 3])
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h w ↦ (h w.1 w.2).trans ?_, fun h w hw ↦ (h ⟨w, hw⟩).trans ?_⟩
    · constructor
      · rintro ⟨q, hq, p, hp, hw, hord⟩
        refine ⟨⟨q, htr.mem_of_mem (xs 2).2 hq⟩, hq,
          ⟨p, htr.mem_of_mem (xs 2).2 hp⟩, hp, hw, fun β τ hβτ ↦ ?_⟩
        obtain ⟨σ, hσ, hβσ, Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, hleDotβ, hst,
          qβ, hqβC, hqβ, e, heC, he, pr, hprC, hpr, hfor⟩ := hord β.1 β.2 τ.1 τ.2 hβτ
        exact ⟨⟨σ, hσ⟩, hβσ, ⟨Pβ, hPβ⟩, ⟨leβ, hleβ⟩, ⟨Qβ, hQβ⟩,
          ⟨leDotβ, hleDotβ⟩, hst, ⟨qβ, hqβC⟩, hqβ, ⟨e, heC⟩, he,
          ⟨pr, hprC⟩, hpr, hfor⟩
      · rintro ⟨q, hq, p, hp, hw, hord⟩
        refine ⟨q.1, hq, p.1, hp, hw, fun β hβ τ hτ hβτ ↦ ?_⟩
        obtain ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst, qβ, hqβ, e, he, pr, hpr, hfor⟩ :=
          hord ⟨β, hβ⟩ ⟨τ, hτ⟩ hβτ
        exact ⟨σ.1, σ.2, hβσ, Pβ.1, Pβ.2, leβ.1, leβ.2, Qβ.1, Qβ.2,
          leDotβ.1, leDotβ.2, hst, qβ.1, qβ.2, hqβ, e.1, e.2, he, pr.1, pr.2, hpr, hfor⟩
    · constructor
      · rintro ⟨q, hq, p, hp, hw, hord⟩
        refine ⟨q.1, hq, p.1, hp, hw, fun β hβ τ hτ hβτ ↦ ?_⟩
        obtain ⟨σ, hβσ, Pβ, leβ, Qβ, leDotβ, hst, qβ, hqβ, e, he, pr, hpr, hfor⟩ :=
          hord ⟨β, hβ⟩ ⟨τ, hτ⟩ hβτ
        exact ⟨σ.1, σ.2, hβσ, Pβ.1, Pβ.2, leβ.1, leβ.2, Qβ.1, Qβ.2,
          leDotβ.1, leDotβ.2, hst, qβ.1, qβ.2, hqβ, e.1, e.2, he, pr.1, pr.2, hpr, hfor⟩
      · rintro ⟨q, hq, p, hp, hw, hord⟩
        refine ⟨⟨q, htr.mem_of_mem (xs 2).2 hq⟩, hq,
          ⟨p, htr.mem_of_mem (xs 2).2 hp⟩, hp, hw, fun β τ hβτ ↦ ?_⟩
        obtain ⟨σ, hσ, hβσ, Pβ, hPβ, leβ, hleβ, Qβ, hQβ, leDotβ, hleDotβ, hst,
          qβ, hqβC, hqβ, e, heC, he, pr, hprC, hpr, hfor⟩ := hord β.1 β.2 τ.1 τ.2 hβτ
        exact ⟨⟨σ, hσ⟩, hβσ, ⟨Pβ, hPβ⟩, ⟨leβ, hleβ⟩, ⟨Qβ, hQβ⟩,
          ⟨leDotβ, hleDotβ⟩, hst, ⟨qβ, hqβC⟩, hqβ, ⟨e, heC⟩, he,
          ⟨pr, hprC⟩, hpr, hfor⟩
  exact UniformDef.congr (fun _ _ _ ↦ hasCSPoset_iff.symm) (h1.and h2)

/-- Transitive-class predicate for a successor stage `α = insert β β` (forced collapse
`Col(om1, β)`). -/
def HasCSSuccStage (C : ZFClass.{u}) (om1 E Pα leα β Qα leDotα : ZFSet.{u}) : Prop :=
  ∃ u ∈ C, u = om1 ∪ β ∧
  ∃ μ ∈ C, μ = succIter 8 u ∧
  ∃ K ∈ C, HasNameSlice C Pα μ K ∧
  ∃ enum ∈ C, HasCSColEnum C E K enum ∧
  HasCSColQ C E K Qα ∧
  IsClassForcedCollapseLe C Pα leα om1 β Qα enum leDotα

@[simp]
theorem hasCSSuccStage_iff {C : ZFClass.{u}} {om1 E Pα leα β Qα leDotα : ZFSet.{u}} :
    HasCSSuccStage C om1 E Pα leα β Qα leDotα ↔
      ∃ u ∈ C, u = om1 ∪ β ∧
      ∃ μ ∈ C, μ = succIter 8 u ∧
      ∃ K ∈ C, HasNameSlice C Pα μ K ∧
      ∃ enum ∈ C, HasCSColEnum C E K enum ∧
      HasCSColQ C E K Qα ∧
      IsClassForcedCollapseLe C Pα leα om1 β Qα enum leDotα := Iff.rfl

theorem uDef_hasCSSuccStage :
    UniformDef IsTransitiveClass.{u} 7
      (fun C xs ↦ HasCSSuccStage C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1
        (xs 5).1 (xs 6).1) := by
  refine UniformDef.congr (fun _ _ xs ↦ ?_) <|
    UniformDef.ex <| (uDef_isUnion.relabel ![1, 5, 0]).and <|
    UniformDef.ex <| ((uDef_succIter 8).relabel ![1, 0]).and <|
    UniformDef.ex <| (uDef_hasNameSlice.relabel ![5, 1, 0]).and <|
    UniformDef.ex <| (uDef_hasCSColEnum.relabel ![5, 1, 0]).and <|
      (uDef_hasCSColQ.relabel ![5, 1, 9]).and <|
      (uDef_isClassForcedCollapseLe.relabel ![6, 7, 4, 8, 9, 0, 10])
  simp only [hasCSSuccStage_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨u, huC, hu, μ, hμC, hμ, K, hKC, hK, enum, heC, hen, hQ, hle⟩ ↦
      ⟨⟨u, huC⟩, hu, ⟨μ, hμC⟩, hμ, ⟨K, hKC⟩, hK, ⟨enum, heC⟩, hen, hQ, hle⟩,
    fun ⟨u, hu, μ, hμ, K, hK, enum, hen, hQ, hle⟩ ↦
      ⟨u.1, u.2, hu, μ.1, μ.2, hμ, K.1, K.2, hK, enum.1, enum.2, hen, hQ, hle⟩⟩

/-- Transitive-class predicate for a nonzero limit stage `α` (Laver-booked forced-proper iterand,
falling back to the trivial stage). -/
def HasCSLimitStage (C : ZFClass.{u}) (ℓ α Pα leα Qα leDotα : ZFSet.{u}) : Prop :=
  (ZFSet.pair α (ZFSet.pair Qα leDotα) ∈ ℓ ∧
    IsClassForcedProper C Pα leα Qα leDotα) ∨
  ((¬ ∃ Q' ∈ C, ∃ leDot' ∈ C,
      ZFSet.pair α (ZFSet.pair Q' leDot') ∈ ℓ ∧
      IsClassForcedProper C Pα leα Q' leDot') ∧
    HasTrivStage C Qα leDotα)

@[simp]
theorem hasCSLimitStage_iff {C : ZFClass.{u}} {ℓ α Pα leα Qα leDotα : ZFSet.{u}} :
    HasCSLimitStage C ℓ α Pα leα Qα leDotα ↔
      (ZFSet.pair α (ZFSet.pair Qα leDotα) ∈ ℓ ∧
        IsClassForcedProper C Pα leα Qα leDotα) ∨
      ((¬ ∃ Q' ∈ C, ∃ leDot' ∈ C,
          ZFSet.pair α (ZFSet.pair Q' leDot') ∈ ℓ ∧
          IsClassForcedProper C Pα leα Q' leDot') ∧
        HasTrivStage C Qα leDotα) := Iff.rfl

theorem uDef_hasCSLimitStage :
    UniformDef IsTransitiveClass.{u} 6
      (fun C xs ↦ HasCSLimitStage C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) := by
  have hHit : UniformDef IsTransitiveClass.{u} 6
      (fun C xs ↦ ZFSet.pair (xs 1).1 (ZFSet.pair (xs 4).1 (xs 5).1) ∈ (xs 0).1 ∧
        IsClassForcedProper C (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨hmem, hfp⟩
        have hvC := pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 hmem)
        exact ⟨⟨⟨ZFSet.pair (xs 4).1 (xs 5).1, hvC⟩, rfl, hmem⟩, hfp⟩
      · rintro ⟨⟨v, hv, hmem⟩, hfp⟩
        exact ⟨hv ▸ hmem, hfp⟩) <|
      (UniformDef.ex ((uDef_isPair.relabel ![5, 6, 0]).and (uDef_pairMem.relabel ![2, 0, 1]))).and
        (uDef_isClassForcedProper.relabel ![2, 3, 4, 5])
  have hEx : UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ ∃ Q' ∈ C, ∃ leDot' ∈ C,
        ZFSet.pair (xs 1).1 (ZFSet.pair Q' leDot') ∈ (xs 0).1 ∧
        IsClassForcedProper C (xs 2).1 (xs 3).1 Q' leDot') :=
    UniformDef.congr (fun _ _ xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨Q', hQ', le', hle', h⟩ ↦ ⟨⟨Q', hQ'⟩, ⟨le', hle'⟩, h⟩,
        fun ⟨Q', le', h⟩ ↦ ⟨Q'.1, Q'.2, le'.1, le'.2, h⟩⟩) <|
      UniformDef.ex (UniformDef.ex (hHit.relabel ![2, 3, 4, 5, 1, 0]))
  exact UniformDef.congr (fun _ _ _ ↦ hasCSLimitStage_iff.symm) <|
    hHit.or ((hEx.relabel ![0, 1, 2, 3]).not.and (uDef_hasTrivStage.relabel ![4, 5]))

/-- Complete recursion step `HasCSIterStep C om1 E ℓ α h y` for the countable-support
iteration. -/
def HasCSIterStep (C : ZFClass.{u}) (om1 E ℓ α h y : ZFSet.{u}) : Prop :=
  ∃ Pα ∈ C, ∃ leα ∈ C, ∃ Qα ∈ C, ∃ leDotα ∈ C,
    y = ZFSet.pair (ZFSet.pair Pα leα) (ZFSet.pair Qα leDotα) ∧
    HasCSPoset C α h Pα leα ∧
    ((α = ∅ ∧ HasTrivStage C Qα leDotα) ∨
     (∃ β ∈ α, α = insert β β ∧ HasCSSuccStage C om1 E Pα leα β Qα leDotα) ∨
     ((∅ : ZFSet.{u}) ∈ α ∧ (∀ β ∈ α, insert β β ∈ α) ∧
       HasCSLimitStage C ℓ α Pα leα Qα leDotα))

@[simp]
theorem hasCSIterStep_iff {C : ZFClass.{u}} {om1 E ℓ α h y : ZFSet.{u}} :
    HasCSIterStep C om1 E ℓ α h y ↔
      ∃ Pα ∈ C, ∃ leα ∈ C, ∃ Qα ∈ C, ∃ leDotα ∈ C,
        y = ZFSet.pair (ZFSet.pair Pα leα) (ZFSet.pair Qα leDotα) ∧
        HasCSPoset C α h Pα leα ∧
        ((α = ∅ ∧ HasTrivStage C Qα leDotα) ∨
         (∃ β ∈ α, α = insert β β ∧ HasCSSuccStage C om1 E Pα leα β Qα leDotα) ∨
         ((∅ : ZFSet.{u}) ∈ α ∧ (∀ β ∈ α, insert β β ∈ α) ∧
           HasCSLimitStage C ℓ α Pα leα Qα leDotα)) := Iff.rfl

theorem uDef_hasCSIterStep :
    UniformDef IsTransitiveClass.{u} 6
      (fun C xs ↦ HasCSIterStep C (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) := by
  have hY : UniformDef IsTransitiveClass.{u} 5
      (fun _ xs ↦ (xs 4).1 = ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1)
        (ZFSet.pair (xs 2).1 (xs 3).1)) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h
        exact ⟨⟨_, pfa_pairL_mem htr (h ▸ (xs 4).2)⟩, rfl,
          ⟨_, pfa_pairR_mem htr (h ▸ (xs 4).2)⟩, rfl, h⟩
      · rintro ⟨a, ha, b, hb, h⟩; rw [h, ha, hb]) <|
      UniformDef.ex <| (uDef_isPair.relabel ![1, 2, 0]).and <|
      UniformDef.ex <| (uDef_isPair.relabel ![4, 5, 0]).and <|
        (uDef_isPair.relabel ![1, 0, 6])
  have hLimOrd : UniformDef IsTransitiveClass.{u} 1
      (fun _ xs ↦
        (∅ : ZFSet.{u}) ∈ (xs 0).1 ∧ ∀ β ∈ (xs 0).1, insert β β ∈ (xs 0).1) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨he, hall⟩
        refine ⟨⟨⟨∅, htr.mem_of_mem (xs 0).2 he⟩, rfl, he⟩, fun β hβ ↦ ?_⟩
        have hs : insert β.1 β.1 ∈ (xs 0).1 := hall β.1 hβ
        exact ⟨⟨insert β.1 β.1, htr.mem_of_mem (xs 0).2 hs⟩, rfl, hs⟩
      · rintro ⟨⟨e, he, hemem⟩, hall⟩
        refine ⟨he ▸ hemem, fun β hβ ↦ ?_⟩
        obtain ⟨s, hs, hsmem⟩ := hall ⟨β, htr.mem_of_mem (xs 0).2 hβ⟩ hβ
        exact hs ▸ hsmem) <|
      (UniformDef.ex ((uDef_isEmpty.relabel ![0]).and (UniformDef.of_mem 0 1))).and <|
        UniformDef.all ((UniformDef.of_mem 0 1).imp
          (UniformDef.ex ((uDef_isInsert.relabel ![1, 1, 0]).and (UniformDef.of_mem 0 2))))
  have hSuccCase : UniformDef IsTransitiveClass.{u} 7
      (fun C xs ↦ ∃ β ∈ (xs 2).1, (xs 2).1 = insert β β ∧
        HasCSSuccStage C (xs 0).1 (xs 1).1 (xs 3).1 (xs 4).1 β (xs 5).1 (xs 6).1) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨β, hβ, heq, hst⟩ ↦
          ⟨⟨β, htr.mem_of_mem (xs 2).2 hβ⟩, hβ, heq, hst⟩,
        fun ⟨β, hβ, heq, hst⟩ ↦ ⟨β.1, hβ, heq, hst⟩⟩) <|
      UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
        (uDef_isInsert.relabel ![0, 0, 3]).and
        (uDef_hasCSSuccStage.relabel ![1, 2, 4, 5, 0, 6, 7])
  refine UniformDef.congr (fun _ _ xs ↦ ?_) <|
    UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
      (hY.relabel ![3, 2, 1, 0, 9]).and <|
      (uDef_hasCSPoset.relabel ![7, 8, 3, 2]).and <|
      (((uDef_isEmpty.relabel ![7]).and (uDef_hasTrivStage.relabel ![1, 0])).or <|
       (hSuccCase.relabel ![4, 5, 7, 3, 2, 1, 0]).or <|
       ((hLimOrd.relabel ![7]).and (uDef_hasCSLimitStage.relabel ![6, 7, 3, 2, 1, 0])))
  simp only [hasCSIterStep_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨Pα, hP, leα, hle, Qα, hQ, leDotα, hleD, h1, h2, h3⟩ ↦
      ⟨⟨Pα, hP⟩, ⟨leα, hle⟩, ⟨Qα, hQ⟩, ⟨leDotα, hleD⟩, h1, h2,
        h3.elim .inl (fun h ↦ h.elim (.inr ∘ .inl)
          (fun ⟨h1', h2', h3'⟩ ↦ .inr (.inr ⟨⟨h1', h2'⟩, h3'⟩)))⟩,
    fun ⟨Pα, leα, Qα, leDotα, h1, h2, h3⟩ ↦
      ⟨Pα.1, Pα.2, leα.1, leα.2, Qα.1, Qα.2, leDotα.1, leDotα.2, h1, h2,
        h3.elim .inl (fun h ↦ h.elim (.inr ∘ .inl)
          (fun ⟨⟨h1', h2'⟩, h3'⟩ ↦ .inr (.inr ⟨h1', h2', h3'⟩)))⟩⟩

end StageDefinability

end ZFClass
