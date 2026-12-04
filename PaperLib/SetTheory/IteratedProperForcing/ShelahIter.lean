module

public import PaperLib.SetTheory.IteratedProperForcing.LimitStep

/-!
# Shelah's Preservation Theorem for Countable-Support Proper Iteration

By transfinite induction (`Ordinal.limitRecOn`) on `β ≤ κ`, proves simultaneously:
1. the master-condition extension property at stage `β` for every `IsIterClosed` countable
   submodel `X ∈ M` with `β ∈ X`, and
2. `M.IsModelProper (csPoset F β.toZFSet) (csLe F β.toZFSet) ∅`.

Exports `IsClassCSIter.isModelProper_stage` and `IsClassCSIter.isModelProper_kappa`.
-/

public section

universe u

namespace ZFClass

section ShelahIter

private theorem csPoset_empty_eq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F r : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (h0A : (∅ : ZFSet.{u}) ∈ insert κSet κSet) (hr : r ∈ csPoset F ∅) :
    r = ∅ := by
  obtain ⟨_, hpf, hdom, _, _⟩ := (hF.mem_csPoset_iff hM hFM hκOrd h0A).mp hr
  ext w
  refine ⟨fun hw ↦ ?_, fun h ↦ (ZFSet.notMem_empty w h).elim⟩
  obtain ⟨a, b, rfl⟩ := hpf.1 w hw
  exact (ZFSet.notMem_empty a (hdom (ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩))).elim

private theorem zfRestrict_empty_eq (p : ZFSet.{u}) : ZFSet.zfRestrict p ∅ = ∅ := by
  ext w
  refine ⟨fun hw ↦ ?_, fun h ↦ (ZFSet.notMem_empty w h).elim⟩
  obtain ⟨_, a, ha, _, _⟩ := ZFSet.mem_zfRestrict_iff.mp hw
  exact (ZFSet.notMem_empty a ha).elim

private theorem sUnion_insert_self_of_isOrdinal {γ : ZFSet.{u}} (hγ : γ.IsOrdinal) :
    ZFSet.sUnion (insert γ γ) = γ := by
  ext z
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨a, ha, hza⟩
    rcases ZFSet.mem_insert_iff.mp ha with rfl | hlt
    · exact hza
    · exact hγ.isTransitive a hlt hza
  · exact fun hz ↦ ⟨γ, ZFSet.mem_insert γ γ, hz⟩

private theorem ord_zero_mem_insert {κ : Ordinal.{u}} :
    (∅ : ZFSet.{u}) ∈ insert κ.toZFSet κ.toZFSet := by
  rw [← Ordinal.toZFSet_zero, ZFSet.mem_insert_iff]
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ κ) with h | h
  · exact .inl (congrArg Ordinal.toZFSet h)
  · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

private theorem mem_insert_of_le {β κ : Ordinal.{u}} (h : β ≤ κ) :
    β.toZFSet ∈ insert κ.toZFSet κ.toZFSet := by
  rw [ZFSet.mem_insert_iff]
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact .inl rfl
  · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

private theorem isModelGenericCond_empty {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F X : ZFSet.{u}} (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal)
    (hF : IsClassCSIter M om1 E ℓ κSet F)
    (h0A : (∅ : ZFSet.{u}) ∈ insert κSet κSet)
    (hPos0 : ZFSet.IsZFForcingPoset (csPoset F ∅) (csLe F ∅) ∅)
    (h0X : (∅ : ZFSet.{u}) ∈ X) :
    IsModelGenericCond (csPoset F ∅) (csLe F ∅) X ∅ := by
  refine isModelGenericCond_iff.mpr fun D _ hD r hrP _ ↦ ?_
  obtain ⟨d, hdD, _⟩ := (isModelDenseSubset_iff.mp hD).2 ∅ hPos0.1
  have hrEq : r = ∅ := csPoset_empty_eq hM hFM hκOrd hF h0A hrP
  have hdEq : d = ∅ := csPoset_empty_eq hM hFM hκOrd hF h0A (hD.1 hdD)
  refine ⟨d, hdD, hdEq.symm ▸ h0X, ∅, hPos0.1, hrEq.symm ▸ hPos0.2.2.1 ∅ hPos0.1,
    hdEq.symm ▸ hPos0.2.2.1 ∅ hPos0.1⟩

private theorem master_refl_case {M : ZFClass.{u}} (hM : M.IsZFModel)
    {om1 E ℓ κSet F X δS p q₀ : ZFSet.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hδA : δS ∈ insert κSet κSet) (hpP : p ∈ csPoset F δS) (hq₀P : q₀ ∈ csPoset F δS)
    (hq₀p : ZFSet.pair q₀ (ZFSet.zfRestrict p δS) ∈ csLe F δS)
    (hq₀Gen : IsModelGenericCond (csPoset F δS) (csLe F δS) X q₀) :
    ∃ q ∈ csPoset F δS,
      ZFSet.zfRestrict q δS = q₀ ∧
      (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ δS → ξ ∈ X) ∧
      ZFSet.pair q p ∈ csLe F δS ∧
      IsModelGenericCond (csPoset F δS) (csLe F δS) X q := by
  obtain ⟨_, hqpf, hqdom, _, _⟩ := (hF.mem_csPoset_iff hM hFM hκOrd hδA).mp hq₀P
  obtain ⟨_, hppf, hpdom, _, _⟩ := (hF.mem_csPoset_iff hM hFM hκOrd hδA).mp hpP
  exact ⟨q₀, hq₀P, zfRestrict_eq_self_of_zfDom_subset hqpf hqdom,
    fun ξ hξ hno ↦ (hno (hqdom hξ)).elim,
    zfRestrict_eq_self_of_zfDom_subset hppf hpdom ▸ hq₀p, hq₀Gen⟩

/-- **Shelah's Preservation Theorem for Countable-Support Iteration**:
For any `M`-supercompact cardinal `κ` and countable-support Laver-bookkeeping proper iteration
table `F` of length `κ`, every stage poset `P_β` (`β ≤ κ`) is `M`-proper. -/
theorem IsClassCSIter.isModelProper_stage {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F : ZFSet.{u}}
    (hEM : E ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F)
    {β : Ordinal.{u}} (hβκ : β ≤ κ) :
    M.IsModelProper (csPoset F β.toZFSet) (csLe F β.toZFSet) ∅ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hκOrd : κ.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet κ
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert _ _
  have h0A : (∅ : ZFSet.{u}) ∈ insert κ.toZFSet κ.toZFSet := ord_zero_mem_insert
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hQOrd : ∀ γ ∈ insert κ.toZFSet κ.toZFSet, (csStageQ F γ).IsOrdinal := fun γ hγ ↦
    hF.csStageQ_isOrdinal hzf hEM hEord hγ
  have hPos := hF.isZFForcingPoset_and_isNamePoset hM hzf.pfa_omegaOne_spec.2.1.1 hEM hFM
    (ZFSet.isOrdinal_toZFSet _) hκOrd hEpf hEord
  have hPsubκ : ∀ γ ∈ insert κ.toZFSet κ.toZFSet, csPoset F γ ⊆ csPoset F κ.toZFSet := by
    intro γ hγ
    have hγSub : γ ⊆ κ.toZFSet := by
      rcases ZFSet.mem_insert_iff.mp hγ with rfl | hlt
      · exact fun _ hx ↦ hx
      · exact fun _ hx ↦ hκOrd.isTransitive γ hlt hx
    exact fun _ hx ↦ hF.csPoset_mono hzf hFM hκOrd hγ hκA hγSub hx
  obtain ⟨hDotMap, _, H, hHM, _, hPκH, hPowPκH, hhDotM, hhDotClub, hClubAt⟩ :=
    hF.exists_iterClosure_club hM hκ hEM hFM hEBij hℓFunc
  let Master : Ordinal.{u} → Prop := fun δ ↦
    ∀ X ∈ M, δ.toZFSet ∈ X → IsIterClosed M κ.toZFSet F hDotMap X →
      ∀ α ∈ X, α ∈ insert δ.toZFSet δ.toZFSet →
        ∀ p ∈ X ∩ csPoset F δ.toZFSet, ∀ q₀ ∈ csPoset F α,
          ZFSet.pair q₀ (ZFSet.zfRestrict p α) ∈ csLe F α →
          IsModelGenericCond (csPoset F α) (csLe F α) X q₀ →
          ∃ q ∈ csPoset F δ.toZFSet,
            ZFSet.zfRestrict q α = q₀ ∧
            (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ X) ∧
            ZFSet.pair q p ∈ csLe F δ.toZFSet ∧
            IsModelGenericCond (csPoset F δ.toZFSet) (csLe F δ.toZFSet) X q
  have hProperOfMaster : ∀ δ ≤ κ, Master δ →
      M.IsModelProper (csPoset F δ.toZFSet) (csLe F δ.toZFSet) ∅ := by
    intro δ hδκ hMas
    have hδA : δ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := mem_insert_of_le hδκ
    obtain ⟨hPδM, hleδM, _, _⟩ := hF.stage_mem hδA
    obtain ⟨C, hCM, hCclub, hCspec⟩ := hClubAt δ.toZFSet hδA
    have hPropH : M.IsModelProperOn (csPoset F δ.toZFSet) (csLe F δ.toZFSet) H := by
      refine ⟨C, hCM, hCclub, fun X hXC p hpX hpP ↦ ?_⟩
      obtain ⟨hδX, hCl⟩ := hCspec X hXC
      have h0X : (∅ : ZFSet.{u}) ∈ X := (isIterClosed_iff.mp hCl).2.1
      have h0P : (∅ : ZFSet.{u}) ∈ csPoset F ∅ := (hPos ∅ h0A).1.1
      have h0le : ZFSet.pair ∅ (ZFSet.zfRestrict p ∅) ∈ csLe F ∅ := by
        rw [zfRestrict_empty_eq]; exact (hPos ∅ h0A).1.2.2.1 ∅ h0P
      have h0Gen := isModelGenericCond_empty hzf hFM hκOrd hF h0A (hPos ∅ h0A).1 h0X
      obtain ⟨q, hqP, _, _, hqp, hqGen⟩ :=
        hMas X (htr.mem_of_mem hCM hXC) hδX hCl ∅ h0X ord_zero_mem_insert
          p (ZFSet.mem_inter.mpr ⟨hpX, hpP⟩) ∅ h0P h0le h0Gen
      exact ⟨q, hqP, hqp, hqGen⟩
    have hPsubH : csPoset F δ.toZFSet ⊆ H := fun _ hx ↦ hPκH (hPsubκ δ.toZFSet hδA hx)
    have hPowSubH : M.powersetM (csPoset F δ.toZFSet) ⊆ H := fun s hs ↦ by
      obtain ⟨hsSub, hsM⟩ := mem_powersetM_iff.mp hs
      exact hPowPκH (mem_powersetM_iff.mpr ⟨fun _ hx ↦ hPsubκ δ.toZFSet hδA (hsSub hx), hsM⟩)
    have hPropBase := hM.isModelProperOn_transfer hPδM hHM (hzf.properBase_mem hPδM)
      hPsubH hPowSubH (subset_properBase M _) hPropH
    exact hM.isModelProper_iff_isModelProperOn_base.mpr
      ⟨(hPos δ.toZFSet hδA).1, hPδM, hleδM, hrud.empty_mem, hPropBase⟩
  have hMain : ∀ δ : Ordinal.{u}, δ ≤ κ →
      Master δ ∧ M.IsModelProper (csPoset F δ.toZFSet) (csLe F δ.toZFSet) ∅ := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro h0κ
      have hMas : Master 0 := by
        intro X _ _ _ α _ hα0 p hp q₀ hq₀P hq₀p hq₀Gen
        have hαEq : α = (0 : Ordinal.{u}).toZFSet := by
          rcases ZFSet.mem_insert_iff.mp hα0 with hEq | hlt
          · exact hEq
          · rw [Ordinal.toZFSet_zero] at hlt; exact (ZFSet.notMem_empty _ hlt).elim
        subst hαEq
        exact master_refl_case hzf hFM hκOrd hF (Ordinal.toZFSet_zero.symm ▸ h0A)
          (ZFSet.mem_inter.mp hp).2 hq₀P hq₀p hq₀Gen
      exact ⟨hMas, hProperOfMaster 0 h0κ hMas⟩
    | add_one γ ih =>
      intro hγ1κ
      have hγκ : γ < κ := Order.succ_le_iff.mp (by simpa [Order.succ_eq_add_one] using hγ1κ)
      obtain ⟨hMasγ, hPropγ⟩ := ih hγκ.le
      have hγMemκ : γ.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ
      have hγA : γ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hγMemκ)
      have hγ1Eq : (γ + 1).toZFSet = insert γ.toZFSet γ.toZFSet := Ordinal.toZFSet_add_one γ
      have hγ1A : (γ + 1).toZFSet ∈ insert κ.toZFSet κ.toZFSet := mem_insert_of_le hγ1κ
      have hMas : Master (γ + 1) := by
        intro X hXM hγ1X hCl α hαX hαIns p hpMem q₀ hq₀P hq₀p hq₀Gen
        obtain ⟨hpX, hpP⟩ := ZFSet.mem_inter.mp hpMem
        rcases ZFSet.mem_insert_iff.mp hαIns with rfl | hαlt
        · exact master_refl_case hzf hFM hκOrd hF hγ1A hpP hq₀P hq₀p hq₀Gen
        · have hCl' := isIterClosed_iff.mp hCl
          have hγX : γ.toZFSet ∈ X := by
            have hsu := (hCl'.2.2.2.2.2.2.1 _ hγ1X hγ1A).1
            rwa [hγ1Eq, sUnion_insert_self_of_isOrdinal (ZFSet.isOrdinal_toZFSet γ)] at hsu
          have hαInsγ : α ∈ insert γ.toZFSet γ.toZFSet := hγ1Eq ▸ hαlt
          have hαSubγ : α ⊆ γ.toZFSet := fun z hz ↦ by
            rcases ZFSet.mem_insert_iff.mp hαInsγ with rfl | hlt
            · exact hz
            · exact (ZFSet.isOrdinal_toZFSet γ).isTransitive α hlt hz
          have hpγX : ZFSet.zfRestrict p γ.toZFSet ∈ X :=
            hCl'.2.2.2.2.2.2.2.2.1 p hpX γ.toZFSet hγX
          have hpγP : ZFSet.zfRestrict p γ.toZFSet ∈ csPoset F γ.toZFSet :=
            hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hγ1A hpP
          have hq₀pγ : ZFSet.pair q₀ (ZFSet.zfRestrict (ZFSet.zfRestrict p γ.toZFSet) α) ∈
              csLe F α := by rwa [zfRestrict_zfRestrict hαSubγ]
          obtain ⟨q₁, hq₁P, hq₁Res, hq₁Dom, hq₁p, hq₁Gen⟩ :=
            hMasγ X hXM hγX hCl α hαX hαInsγ (ZFSet.zfRestrict p γ.toZFSet)
              (ZFSet.mem_inter.mpr ⟨hpγX, hpγP⟩) q₀ hq₀P hq₀pγ hq₀Gen
          have hClub := hhDotClub γ.toZFSet hγMemκ hPropγ
          obtain ⟨hPγM, hleγM, hQγM, hleDotγM⟩ := hF.stage_mem hγA
          have hAppCl : ∀ t ∈ finSubsetsM M (X ∩ inBaseNames M (csPoset F γ.toZFSet)
                (csLe F γ.toZFSet) (csStageQ F γ.toZFSet)),
              ∀ n : ℕ, ∃ w ∈ X ∩ inBaseNames M (csPoset F γ.toZFSet) (csLe F γ.toZFSet)
                (csStageQ F γ.toZFSet),
                PfaForces M (csPoset F γ.toZFSet) (csLe F γ.toZFSet) ∅ fAppValEq
                  ![ZFSet.checkName ∅ (csStageQ F γ.toZFSet), t.prod {∅},
                    ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet,
                    ZFSet.zfApp hDotMap γ.toZFSet, w] default := fun t ht n ↦ by
            have htM : t ∈ M := (mem_finSubsetsM_iff.mp ht).1
            have hsM : t.prod {∅} ∈ M := hrud.prod_mem htM (hrud.singleton_mem hrud.empty_mem)
            exact hCl'.2.2.2.2.2.2.2.2.2.1 γ.toZFSet hγX hγMemκ t ht n
              (hM.exists_clubSurjAppName (hPos γ.toZFSet hγA).1 hPγM hleγM hQγM
                (hQOrd γ.toZFSet hγA) hleDotγM (hhDotM γ.toZFSet hγMemκ) hsM n hClub)
          have hRanp : ∀ τ, ZFSet.pair γ.toZFSet τ ∈ p → τ ∈ X := fun τ hγτ ↦
            (hCl'.2.2.2.2.2.1 p hpX (hPsubκ _ hγ1A hpP)).2 (ZFSet.pfa_mem_ran_i.mpr ⟨_, hγτ⟩)
          have hClTail := hCl'.2.2.2.2.2.2.2.2.2.2
          obtain ⟨q, hqP, hqRes, hqDom, hqp, hqGen⟩ :=
            hF.exists_succ_master_cond hM hFM hκOrd hPos hQOrd hγMemκ hCl'.1 hγX hCl'.2.2.1
              (hhDotM γ.toZFSet hγMemκ) hClub hAppCl
              (hClTail.1 γ.toZFSet hγX hγMemκ)
              (hClTail.2.1 γ.toZFSet hγX hγMemκ)
              (hClTail.2.2.1 γ.toZFSet hγX hγMemκ)
              (hClTail.2.2.2.1 γ.toZFSet hγX hγMemκ)
              (hClTail.2.2.2.2.1 γ.toZFSet hγX hγMemκ)
              (hγ1Eq ▸ hpP) hRanp hq₁P hq₁p hq₁Gen
          refine ⟨q, hγ1Eq.symm ▸ hqP, ?_, ?_, hγ1Eq.symm ▸ hqp, hγ1Eq.symm ▸ hqGen⟩
          · rw [← zfRestrict_zfRestrict hαSubγ, hqRes, hq₁Res]
          · intro ξ hξ hna
            by_cases hξγ : ξ ∈ γ.toZFSet
            · obtain ⟨σ, hξσ⟩ := ZFSet.pfa_mem_dom_i.mp hξ
              exact hq₁Dom ξ (ZFSet.pfa_mem_dom_i.mpr ⟨σ,
                hqRes ▸ ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hξσ, hξγ⟩⟩) hna
            · exact hqDom ξ hξ hξγ
      exact ⟨hMas, hProperOfMaster (γ + 1) hγ1κ hMas⟩
    | limit δ hδLim ih =>
      intro hδκ
      have hδA : δ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := mem_insert_of_le hδκ
      have hMas : Master δ := by
        intro X hXM hδX hCl α hαX hαIns p hpMem q₀ hq₀P hq₀p hq₀Gen
        obtain ⟨hpX, hpP⟩ := ZFSet.mem_inter.mp hpMem
        rcases ZFSet.mem_insert_iff.mp hαIns with rfl | hαlt
        · exact master_refl_case hzf hFM hκOrd hF hδA hpP hq₀P hq₀p hq₀Gen
        · exact hF.exists_limit_master_cond hM hFM hκOrd hPos hQOrd hδA hδLim hXM hδX hCl
            (fun γ hγ hγX ↦ (ih γ hγ (hγ.le.trans hδκ)).1 X hXM hγX hCl)
            hαX hαlt hpX hpP hq₀P hq₀p hq₀Gen
      exact ⟨hMas, hProperOfMaster δ hδκ hMas⟩
  exact (hMain β hβκ).2

/-- The length-`κ` countable-support Laver-bookkeeping proper iteration `P_κ` is `M`-proper. -/
theorem IsClassCSIter.isModelProper_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {E ℓ F : ZFSet.{u}}
    (hEM : E ∈ M) (hFM : F ∈ M)
    (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M M.modelOmegaOne.toZFSet E ℓ κ.toZFSet F) :
    M.IsModelProper (csPoset F κ.toZFSet) (csLe F κ.toZFSet) ∅ :=
  hF.isModelProper_stage hM hκ hEM hFM hEBij hℓFunc le_rfl

end ShelahIter

end ZFClass
