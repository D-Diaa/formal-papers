module

public import PaperLib.SetTheory.IteratedProperForcing.LimitSeq

/-!
# Limit-Stage Master Condition Extension for Countable-Support Iteration

Proves `IsClassCSIter.exists_limit_master_cond`: at any nonzero limit ordinal `β ≤ κ` with an
`IsIterClosed` countable submodel `X ∈ M` containing `β`, assuming the master-condition induction
hypothesis at all stages `δ < β`, any `(X, P_α)`-generic condition `q₀ ≤ p ↾ α` (`α ∈ X ∩ β`,
`p ∈ X ∩ P_β`) extends to an `(X, P_β)`-generic condition `q ≤ p` with `q ↾ α = q₀` and
`pfaDm q \ α ⊆ X`.
-/

public section

universe u

namespace ZFClass

section LimitStep

private theorem ord_subset_insert_self {κSet βS : ZFSet.{u}} (hκOrd : κSet.IsOrdinal)
    (hβA : βS ∈ insert κSet κSet) : βS ⊆ insert κSet κSet :=
  fun _ hz ↦ (insert_self_isOrdinal hκOrd).isTransitive βS hβA hz

private theorem exists_least_nat {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hkn, hk⟩ := hlt; exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk ↦ hlt ⟨k, hkn, hk⟩⟩

/-- One-step existence theorem for the limit-stage `ω`-recursion: from a valid state
`(n, q, B, u)` at stage `β_n`, constructs a valid successor state `(n+1, q', B', u')` at
stage `β_{n+1}` satisfying `LimStepRel`. -/
private theorem limStep_exists {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F hDotMap X dSeq βSeq q B u : ZFSet.{u}} {β : Ordinal.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hQOrd : ∀ γ ∈ insert κSet κSet, (csStageQ F γ).IsOrdinal)
    (hβA : β.toZFSet ∈ insert κSet κSet) (hXM : X ∈ M) (hβX : β.toZFSet ∈ X)
    (hCl : IsIterClosed M κSet F hDotMap X)
    (hIH : ∀ δ < β, δ.toZFSet ∈ X → ∀ α' ∈ X, α' ∈ insert δ.toZFSet δ.toZFSet →
      ∀ p' ∈ X ∩ csPoset F δ.toZFSet, ∀ q' ∈ csPoset F α',
        ZFSet.pair q' (ZFSet.zfRestrict p' α') ∈ csLe F α' →
        IsModelGenericCond (csPoset F α') (csLe F α') X q' →
        ∃ q ∈ csPoset F δ.toZFSet,
          ZFSet.zfRestrict q α' = q' ∧
          (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α' → ξ ∈ X) ∧
          ZFSet.pair q p' ∈ csLe F δ.toZFSet ∧
          IsModelGenericCond (csPoset F δ.toZFSet) (csLe F δ.toZFSet) X q)
    (hdSeqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet
      (X.sep fun D ↦ IsModelDenseSubset (csPoset F β.toZFSet) (csLe F β.toZFSet) D) dSeq)
    (hβSeqFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet (X ∩ β.toZFSet) βSeq)
    (hβStep : ∀ n : ℕ, ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet ∈
      ZFSet.zfApp βSeq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
    (hβMono : ∀ m n : ℕ, m ≤ n →
      ZFSet.zfApp βSeq (m : Ordinal.{u}).toZFSet ⊆ ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet)
    (n : ℕ)
    (hqP : q ∈ csPoset F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet))
    (hqGen : IsModelGenericCond (csPoset F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet))
      (csLe F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet)) X q)
    (hBM : B ∈ M)
    (hBanti : IsModelAntichain (csPoset F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet))
      (csLe F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet)) B)
    (hBmax : ∀ r ∈ csPoset F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet),
      ZFSet.pair r q ∈ csLe F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet) →
      ∃ b ∈ B, IsModelCompat (csPoset F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet))
        (csLe F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet)) r b)
    (huM : u ∈ M) (huFunc : ZFSet.IsFunc B (X ∩ csPoset F β.toZFSet) u)
    (huLe : ∀ b ∈ B, ZFSet.pair b
      (ZFSet.zfRestrict (ZFSet.zfApp u b) (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet)) ∈
        csLe F (ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet)) :
    ∃ st' ∈ Ordinal.omega0.toZFSet.prod ((csPoset F β.toZFSet).prod
      ((M.powersetM (csPoset F β.toZFSet)).prod
        (M.powersetM ((csPoset F β.toZFSet).prod (X ∩ csPoset F β.toZFSet))))),
      LimStepRel M F βSeq dSeq X (csPoset F β.toZFSet) (csLe F β.toZFSet)
        (ZFSet.pair (n : Ordinal.{u}).toZFSet (ZFSet.pair q (ZFSet.pair B u))) st' := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let βS := β.toZFSet; let Pβ := csPoset F βS; let leβ := csLe F βS
  have hβOrd : βS.IsOrdinal := ZFSet.isOrdinal_toZFSet β
  have hβSubA := ord_subset_insert_self hκOrd hβA
  obtain ⟨hPβM, hleβM, _, _⟩ := hF.stage_mem hβA
  have hPβPos := (hPos βS hβA).1
  have hXPβM : X ∩ Pβ ∈ M := hrud.inter_mem hXM hPβM
  have hCl' := isIterClosed_iff.mp hCl
  have hXcnt := hCl'.1
  have hResCl := hCl'.2.2.2.2.2.2.2.2.1
  have hLimPDCl := hCl'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLimWitCl := hCl'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let γ := ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet
  let γ' := ZFSet.zfApp βSeq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
  let P := csPoset F γ; let le := csLe F γ
  let P' := csPoset F γ'; let le' := csLe F γ'
  have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
  have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
  have hγMem := zfApp_mem_of_isFunc hβSeqFunc hnω
  have hγ'Mem := zfApp_mem_of_isFunc hβSeqFunc hn1ω
  have hγX : γ ∈ X := (ZFSet.mem_inter.mp hγMem).1
  have hγβ : γ ∈ βS := (ZFSet.mem_inter.mp hγMem).2
  have hγA : γ ∈ insert κSet κSet := hβSubA hγβ
  have hγ'X : γ' ∈ X := (ZFSet.mem_inter.mp hγ'Mem).1
  have hγ'β : γ' ∈ βS := (ZFSet.mem_inter.mp hγ'Mem).2
  have hγ'A : γ' ∈ insert κSet κSet := hβSubA hγ'β
  have hγγ' : γ ∈ γ' := hβStep n
  have hγSubγ' : γ ⊆ γ' := hβMono n (n + 1) (Nat.le_succ n)
  have hγSubβ : γ ⊆ βS := fun _ hz ↦ hβOrd.isTransitive γ hγβ hz
  have hγ'Subβ : γ' ⊆ βS := fun _ hz ↦ hβOrd.isTransitive γ' hγ'β hz
  obtain ⟨hPM, hleM, _, _⟩ := hF.stage_mem hγA
  obtain ⟨hP'M, hle'M, _, _⟩ := hF.stage_mem hγ'A
  have hPPos := (hPos γ hγA).1
  have hP'Pos := (hPos γ' hγ'A).1
  have hγM : γ ∈ M := htr.mem_of_mem hXM hγX
  have hγ'M : γ' ∈ M := htr.mem_of_mem hXM hγ'X
  have hqM : q ∈ M := htr.mem_of_mem hPM hqP
  let D := ZFSet.zfApp dSeq (n : Ordinal.{u}).toZFSet
  obtain ⟨hDX, hDdense⟩ := ZFSet.mem_sep.mp (zfApp_mem_of_isFunc hdSeqFunc hnω)
  have hDM : D ∈ M := htr.mem_of_mem hXM hDX
  have hXDM : X ∩ D ∈ M := hrud.inter_mem hXM hDM
  -- D1: Define `Eset ⊆ P` dense below `q`
  let Eset := P.sep fun s ↦ ZFSet.pair s q ∈ le ∧ ∃ b ∈ B, ∃ ub ∈ X ∩ Pβ,
    ZFSet.pair b ub ∈ u ∧ ZFSet.pair s b ∈ le ∧
    ∃ d ∈ X ∩ D, ZFSet.pair d ub ∈ leβ ∧ ZFSet.pair s (ZFSet.zfRestrict d γ) ∈ le
  have hEM : Eset ∈ M :=
    (((mDef_pairMem_const htr ⟨le, hleM⟩ 1 0).fix ⟨q, hqM⟩).and (
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨b, hbB, ub, hub, hbu, hsb, d, hd, hdub, hsd⟩
        exact ⟨⟨b, htr.mem_of_mem hBM hbB⟩, hbB, ⟨ub, htr.mem_of_mem hXPβM hub⟩, hub, hbu, hsb,
          ⟨d, htr.mem_of_mem hXDM hd⟩, hd, hdub,
          ⟨_, hzf.zfRestrict_mem (htr.mem_of_mem hXDM hd) hγM⟩, rfl, hsd⟩
      · rintro ⟨b, hbB, ub, hub, hbu, hsb, d, hd, hdub, rd, hrd, hsd⟩
        exact ⟨b.1, hbB, ub.1, hub, hbu, hsb, d.1, hd, hdub, hrd ▸ hsd⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨B, hBM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨X ∩ Pβ, hXPβM⟩).and <|
        (mDef_pairMem_const htr ⟨u, huM⟩ 1 0).and <|
        (mDef_pairMem_const htr ⟨le, hleM⟩ 2 1).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨X ∩ D, hXDM⟩).and <|
          (mDef_pairMem_const htr ⟨leβ, hleβM⟩ 0 1).and <|
          ModelDef.ex <|
            ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨γ, hγM⟩).relabel
              ![1, 0]).and (mDef_pairMem_const htr ⟨le, hleM⟩ 4 0))).sep_mem htr
      hzf.satisfiesComprehension hPM
  have hEDense : ∀ r ∈ P, ZFSet.pair r q ∈ le → ∃ s ∈ Eset, ZFSet.pair s r ∈ le := by
    intro r hrP hrq
    obtain ⟨b, hbB, _, _, r₁, hr₁P, hr₁r, hr₁b⟩ := hBmax r hrP hrq
    have hr₁q : ZFSet.pair r₁ q ∈ le := hPPos.2.2.2.1 r₁ hr₁P r hrP q hqP hr₁r hrq
    let ub := ZFSet.zfApp u b
    have hubPair := pair_zfApp_mem_of_isFunc huFunc hbB
    have hubMem : ub ∈ X ∩ Pβ := (ZFSet.pair_mem_prod.mp (huFunc.1 hubPair)).2
    have hubP : ub ∈ Pβ := (ZFSet.mem_inter.mp hubMem).2
    have hLPX : limProjDense F γ βS ub D ∈ X :=
      hLimPDCl γ hγX hγA βS hβX hβA ub hubMem D hDX hDdense
    have hLPDense : IsModelDenseSubset P le (limProjDense F γ βS ub D) :=
      limProjDense_isDense hPPos
    obtain ⟨s₀, hs₀L, hs₀X, s, hsP, hsr₁, hss₀⟩ :=
      (isModelGenericCond_iff.mp hqGen) _ hLPX hLPDense r₁ hr₁P hr₁q
    obtain ⟨hs₀P, hbranch⟩ := mem_limProjDense_iff.mp hs₀L
    have hexD : ∃ d ∈ D, ZFSet.pair d ub ∈ leβ ∧
        ZFSet.pair s₀ (ZFSet.zfRestrict d γ) ∈ le := by
      rcases hbranch with hex | hno
      · exact hex
      · exfalso
        have hsub : ZFSet.pair s (ZFSet.zfRestrict ub γ) ∈ le :=
          hPPos.2.2.2.1 s hsP b (hBanti.1 hbB) _
            (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hβA hubP)
            (hPPos.2.2.2.1 s hsP r₁ hr₁P b (hBanti.1 hbB) hsr₁ hr₁b) (huLe b hbB)
        let w := iterPatch s ub γ
        have hwP : w ∈ Pβ := hF.iterPatch_mem_csPoset hM hFM hκOrd hγA hβA hγSubβ hsP hubP
        have hwub : ZFSet.pair w ub ∈ leβ :=
          hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hγA hβA hγSubβ hsP hubP hsub
        obtain ⟨d₀, hd₀D, hd₀w⟩ := (isModelDenseSubset_iff.mp hDdense).2 w hwP
        have hd₀P : d₀ ∈ Pβ := hDdense.1 hd₀D
        have hd₀ub : ZFSet.pair d₀ ub ∈ leβ :=
          hPβPos.2.2.2.1 d₀ hd₀P w hwP ub hubP hd₀w hwub
        have hd₀γP : ZFSet.zfRestrict d₀ γ ∈ P :=
          hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hβA hd₀P
        obtain ⟨_, hspf, hsdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hγA).mp hsP
        have hwRes : ZFSet.zfRestrict w γ = s := zfRestrict_iterPatch_eq hspf hsdom
        have hd₀γs : ZFSet.pair (ZFSet.zfRestrict d₀ γ) s ∈ le :=
          hwRes ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hγA hβA hd₀w
        have hd₀γs₀ : ZFSet.pair (ZFSet.zfRestrict d₀ γ) s₀ ∈ le :=
          hPPos.2.2.2.1 _ hd₀γP s hsP s₀ hs₀P hd₀γs hss₀
        exact hno _ hd₀γP hd₀γs₀ d₀ hd₀D hd₀ub (hPPos.2.2.1 _ hd₀γP)
    obtain ⟨d, hdXD, hdub, hs₀d⟩ := hLimWitCl γ hγX hγA βS hβX hβA ub hubMem D hDX hDdense s₀
      (ZFSet.mem_inter.mpr ⟨hs₀X, hs₀P⟩) hexD
    have hdP : d ∈ Pβ := hDdense.1 (ZFSet.mem_inter.mp hdXD).2
    have hsd : ZFSet.pair s (ZFSet.zfRestrict d γ) ∈ le :=
      hPPos.2.2.2.1 s hsP s₀ hs₀P _
        (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hβA hdP) hss₀ hs₀d
    have hsr : ZFSet.pair s r ∈ le := hPPos.2.2.2.1 s hsP r₁ hr₁P r hrP hsr₁ hr₁r
    have hsq : ZFSet.pair s q ∈ le := hPPos.2.2.2.1 s hsP r hrP q hqP hsr hrq
    have hsb : ZFSet.pair s b ∈ le :=
      hPPos.2.2.2.1 s hsP r₁ hr₁P b (hBanti.1 hbB) hsr₁ hr₁b
    exact ⟨s, ZFSet.mem_sep.mpr ⟨hsP, hsq, b, hbB, ub, hubMem, hubPair, hsb, d, hdXD,
      hdub, hsd⟩, hsr⟩
  -- D2: Maximal antichain `A ⊆ Eset` below `q`
  obtain ⟨A, hAM, hAE, hAanti, hAmaxE⟩ :=
    hM.exists_maxAntichain_subset hPPos hPM hleM hEM ZFSet.sep_subset
  have hAq : ∀ s ∈ A, ZFSet.pair s q ∈ le := fun s hsA ↦ (ZFSet.mem_sep.mp (hAE hsA)).2.1
  have hAmaxQ : ∀ r ∈ P, ZFSet.pair r q ∈ le → ∃ s ∈ A, IsModelCompat P le r s := by
    intro r hrP hrq
    obtain ⟨e, heE, her⟩ := hEDense r hrP hrq
    obtain ⟨s, hsA, _, _, t, htP, hte, hts⟩ := hAmaxE e heE
    exact ⟨s, hsA, hrP, hAanti.1 hsA, t, htP,
      hPPos.2.2.2.1 t htP e (ZFSet.sep_subset heE) r hrP hte her, hts⟩
  -- D3: Pick `(b(s), d(s))` for each `s ∈ A`
  let BD := B.prod (X ∩ D)
  have hBDM : BD ∈ M := hrud.prod_mem hBM hXDM
  let Rbd : ZFSet.{u} → ZFSet.{u} → Prop := fun s y ↦
    ∃ b d ub, y = ZFSet.pair b d ∧ b ∈ B ∧ d ∈ X ∩ D ∧ ub ∈ X ∩ Pβ ∧
      ZFSet.pair b ub ∈ u ∧ ZFSet.pair s b ∈ le ∧ ZFSet.pair d ub ∈ leβ ∧
      ZFSet.pair s (ZFSet.zfRestrict d γ) ∈ le
  have hRbdDef : ModelDef M 2 fun xs ↦ Rbd (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Rbd, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨b, d, ub, hy, hb, hd, hub, hbu, hsb, hdub, hsd⟩
        exact ⟨⟨b, htr.mem_of_mem hBM hb⟩, ⟨d, htr.mem_of_mem hXDM hd⟩,
          ⟨ub, htr.mem_of_mem hXPβM hub⟩, hy, hb, hd, hub, hbu, hsb, hdub,
          ⟨_, hzf.zfRestrict_mem (htr.mem_of_mem hXDM hd) hγM⟩, rfl, hsd⟩
      · rintro ⟨b, d, ub, hy, hb, hd, hub, hbu, hsb, hdub, rd, hrd, hsd⟩
        exact ⟨b.1, d.1, ub.1, hy, hb, hd, hub, hbu, hsb, hdub, hrd ▸ hsd⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![2, 1, 4]).and <|
        (ModelDef.of_mem_const 2 ⟨B, hBM⟩).and <|
        (ModelDef.of_mem_const 1 ⟨X ∩ D, hXDM⟩).and <|
        (ModelDef.of_mem_const 0 ⟨X ∩ Pβ, hXPβM⟩).and <|
        (mDef_pairMem_const htr ⟨u, huM⟩ 2 0).and <|
        (mDef_pairMem_const htr ⟨le, hleM⟩ 3 2).and <|
        (mDef_pairMem_const htr ⟨leβ, hleβM⟩ 1 0).and <|
        ModelDef.ex <|
          ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨γ, hγM⟩).relabel
            ![2, 0]).and (mDef_pairMem_const htr ⟨le, hleM⟩ 4 0)
  obtain ⟨bdMap, hbdM, hbdFunc, hbdSpec⟩ :=
    exists_choice_default hM hAM hBDM (R := Rbd) hRbdDef
  have hbdAt : ∀ s ∈ A, ∃ b d, ZFSet.zfApp bdMap s = ZFSet.pair b d ∧
      b ∈ B ∧ d ∈ X ∩ D ∧ ZFSet.pair s b ∈ le ∧
      ZFSet.pair d (ZFSet.zfApp u b) ∈ leβ ∧
      ZFSet.pair s (ZFSet.zfRestrict d γ) ∈ le := fun s hsA ↦ by
    obtain ⟨_, _, b₀, hb₀, ub₀, hub₀, hbu₀, hsb₀, d₀, hd₀, hdub₀, hsd₀⟩ :=
      ZFSet.mem_sep.mp (hAE hsA)
    obtain ⟨_, b, d, ub, hy, hb, hd, _, hbu, hsb, hdub, hsd⟩ :=
      hbdSpec s hsA ⟨ZFSet.pair b₀ d₀, ZFSet.pair_mem_prod.mpr ⟨hb₀, hd₀⟩,
        b₀, d₀, ub₀, rfl, hb₀, hd₀, hub₀, hbu₀, hsb₀, hdub₀, hsd₀⟩
    have hubEq : ub = ZFSet.zfApp u b :=
      (ZFSet.zfApp_eq_of_pair_mem huFunc.isZFPartialFunc hbu).symm
    exact ⟨b, d, hy, hb, hd, hsb, hubEq ▸ hdub, hsd⟩
  -- D4: Choose `w : A → P'` via IH at `γ' < β`
  let Rw : ZFSet.{u} → ZFSet.{u} → Prop := fun s w ↦
    w ∈ P' ∧ ZFSet.zfRestrict w γ = s ∧ (∀ ξ ∈ ZFSet.pfaDm w, ξ ∉ γ → ξ ∈ X) ∧
    IsModelGenericCond P' le' X w ∧
    ∃ b d, ZFSet.pair s (ZFSet.pair b d) ∈ bdMap ∧
      ZFSet.pair w (ZFSet.zfRestrict d γ') ∈ le'
  have hRwDef : ModelDef M 2 fun xs ↦ Rw (xs 0).1 (xs 1).1 :=
    (ModelDef.of_mem_const 1 ⟨P', hP'M⟩).and <|
    (((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨γ, hγM⟩).relabel
      ![1, 0]).congr (fun _ ↦ eq_comm)).and <|
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h dom hdom ξ hξ hng; exact h ξ.1 (hdom ▸ hξ) hng
      · intro h ξ hξ hng
        have hdomM := hzf.zfDom_mem (xs 1).2
        exact h ⟨_, hdomM⟩ rfl ⟨ξ, htr.mem_of_mem hdomM hξ⟩ hξ hng) <|
      ModelDef.all <| ((uDef_isDom.toModelDef htr).relabel ![2, 0]).imp <|
        ModelDef.all <| (ModelDef.of_mem 0 1).imp <|
          (ModelDef.of_mem_const 0 ⟨γ, hγM⟩).not.imp
            (ModelDef.of_mem_const 0 ⟨X, hXM⟩)).and <|
    ((((((mDef_isModelGenericCond htr).fix ⟨P', hP'M⟩).fix ⟨le', hle'M⟩).fix ⟨X, hXM⟩)).relabel
      ![1]).and <|
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨b, d, hbd, hwd⟩
        have hpM := pfa_pairR_mem htr (htr.mem_of_mem hbdM hbd)
        exact ⟨⟨b, pfa_pairL_mem htr hpM⟩, ⟨d, pfa_pairR_mem htr hpM⟩, ⟨_, hpM⟩, rfl, hbd,
          ⟨_, hzf.zfRestrict_mem (pfa_pairR_mem htr hpM) hγ'M⟩, rfl, hwd⟩
      · rintro ⟨b, d, p0, hp0, hbd, rd, hrd, hwd⟩
        exact ⟨b.1, d.1, hp0 ▸ hbd, hrd ▸ hwd⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and <|
        (mDef_pairMem_const htr ⟨bdMap, hbdM⟩ 3 0).and <|
        ModelDef.ex <|
          ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨γ', hγ'M⟩).relabel
            ![2, 0]).and (mDef_pairMem_const htr ⟨le', hle'M⟩ 5 0)
  obtain ⟨wMap, hwM, hwFunc0, hwSpec⟩ :=
    exists_choice_default hM hAM hP'M (R := Rw) hRwDef
  have hInsP' : insert ∅ P' = P' := by
    ext z; simp only [ZFSet.mem_insert_iff]
    exact ⟨fun h ↦ h.elim (fun hz ↦ hz ▸ hP'Pos.1) id, .inr⟩
  have hwFunc : ZFSet.IsFunc A P' wMap := hInsP' ▸ hwFunc0
  have hwAt : ∀ s ∈ A,
      ZFSet.zfApp wMap s ∈ P' ∧
      ZFSet.zfRestrict (ZFSet.zfApp wMap s) γ = s ∧
      (∀ ξ ∈ ZFSet.pfaDm (ZFSet.zfApp wMap s), ξ ∉ γ → ξ ∈ X) ∧
      IsModelGenericCond P' le' X (ZFSet.zfApp wMap s) ∧
      ∀ b d, ZFSet.pair s (ZFSet.pair b d) ∈ bdMap →
        ZFSet.pair (ZFSet.zfApp wMap s) (ZFSet.zfRestrict d γ') ∈ le' := fun s hsA ↦ by
    obtain ⟨b, d, hbdEq, _, hdXD, _, _, hsd⟩ := hbdAt s hsA
    have hbdPair : ZFSet.pair s (ZFSet.pair b d) ∈ bdMap :=
      hbdEq ▸ pair_zfApp_mem_of_isFunc hbdFunc hsA
    obtain ⟨δ', hδ'β, hγ'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hγ'β
    have hdX : d ∈ X := (ZFSet.mem_inter.mp hdXD).1
    have hdP : d ∈ Pβ := hDdense.1 (ZFSet.mem_inter.mp hdXD).2
    have hdγ'Mem : ZFSet.zfRestrict d γ' ∈ X ∩ csPoset F δ'.toZFSet := ZFSet.mem_inter.mpr
      ⟨hResCl d hdX γ' hγ'X, by
        rw [hγ'Eq]; exact hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγ'A hβA hdP⟩
    have hsP : s ∈ P := hAanti.1 hsA
    have hsGen : IsModelGenericCond P le X s := hqGen.mono hPPos hqP hsP (hAq s hsA)
    have hresEq : ZFSet.zfRestrict (ZFSet.zfRestrict d γ') γ = ZFSet.zfRestrict d γ :=
      zfRestrict_zfRestrict hγSubγ'
    obtain ⟨w₀, hw₀P, hw₀Res, hw₀Dom, hw₀d, hw₀Gen⟩ :=
      hIH δ' hδ'β (hγ'Eq.symm ▸ hγ'X) γ hγX (ZFSet.mem_insert_iff.mpr (.inr (hγ'Eq.symm ▸ hγγ')))
        (ZFSet.zfRestrict d γ') hdγ'Mem s hsP (hresEq.symm ▸ hsd) hsGen
    have hw₀P' : w₀ ∈ P' := by dsimp only [P']; rw [← hγ'Eq]; exact hw₀P
    have hw₀Gen' : IsModelGenericCond P' le' X w₀ := by
      dsimp only [P', le']; rw [← hγ'Eq]; exact hw₀Gen
    have hw₀d' : ZFSet.pair w₀ (ZFSet.zfRestrict d γ') ∈ le' := by
      change ZFSet.pair w₀ (ZFSet.zfRestrict d γ') ∈ csLe F γ'
      exact congrArg (csLe F) hγ'Eq ▸ hw₀d
    obtain ⟨_, hwP', hwRes, hwDom, hwGen, b', d', hbd', hwd'⟩ := hwSpec s hsA
      ⟨w₀, hw₀P', hw₀P', hw₀Res, hw₀Dom, hw₀Gen', b, d, hbdPair, hw₀d'⟩
    refine ⟨hwP', hwRes, hwDom, hwGen, fun b₁ d₁ hbd₁ ↦ ?_⟩
    have hEq1 := (ZFSet.zfApp_eq_of_pair_mem hbdFunc.isZFPartialFunc hbd₁).symm.trans
      (ZFSet.zfApp_eq_of_pair_mem hbdFunc.isZFPartialFunc hbd')
    obtain ⟨_, rfl⟩ := ZFSet.pair_injective hEq1
    exact hwd'
  -- D5: Mix `wMap` over `A` using `exists_iterMix`
  let Ssup := (X ∩ γ') \ γ
  have hSsupM : Ssup ∈ M := hrud.sdiff_mem (hrud.inter_mem hXM hγ'M) hγM
  have hSsupCnt : M.IsModelCountable Ssup :=
    hM.isModelCountable_subset hSsupM hXcnt fun _ h ↦
      (ZFSet.mem_inter.mp (ZFSet.mem_sdiff.mp h).1).1
  have hSsupSub : ∀ ξ ∈ Ssup, ξ ∈ γ' ∧ ξ ∉ γ := fun _ h ↦
    ⟨(ZFSet.mem_inter.mp (ZFSet.mem_sdiff.mp h).1).2, (ZFSet.mem_sdiff.mp h).2⟩
  obtain ⟨q', hq'P, hq'Res, hq'DomS, hMix⟩ :=
    hF.exists_iterMix hM hFM hκOrd hPos hQOrd hγA hγ'A hγSubγ' hqP hSsupCnt hSsupSub
      hAM hAanti hAq hwM hwFunc (fun s hsA ↦ (hwAt s hsA).2.1) (fun s hsA ξ hξ hng ↦
        ZFSet.mem_sdiff.mpr ⟨ZFSet.mem_inter.mpr ⟨(hwAt s hsA).2.2.1 ξ hξ hng,
          ((hF.mem_csPoset_iff hzf hFM hκOrd hγ'A).mp (hwAt s hsA).1).2.2.1 hξ⟩, hng⟩)
  have hq'Gen : IsModelGenericCond P' le' X q' :=
    hF.isModelGenericCond_of_iterMix hM hFM hκOrd hPos hγA hγ'A hγSubγ' hq'Res hAmaxQ
      (fun s hsA r hrP hrq' hrγs ↦ by
        obtain ⟨_, _, _, _, _, _, href⟩ := hMix s hsA
        exact (href r hrP hrq' hrγs).1)
      (fun s hsA ↦ (hwAt s hsA).2.2.2.1)
  -- D6: Choose canonical `w'(s)` for each `s ∈ A`, build `B'` and `u'`
  have hq'M : q' ∈ M := htr.mem_of_mem hP'M hq'P
  let Rw' : ZFSet.{u} → ZFSet.{u} → Prop := fun s w' ↦
    w' ∈ P' ∧ ZFSet.zfRestrict w' γ = s ∧
    (∃ ws, ZFSet.pair s ws ∈ wMap ∧ ZFSet.pair w' ws ∈ le') ∧
    ZFSet.pair w' q' ∈ le' ∧
    ∀ r ∈ P', ZFSet.pair r q' ∈ le' → ZFSet.pair (ZFSet.zfRestrict r γ) s ∈ le →
      ZFSet.pair r w' ∈ le'
  have hRw'Def : ModelDef M 2 fun xs ↦ Rw' (xs 0).1 (xs 1).1 :=
    (ModelDef.of_mem_const 1 ⟨P', hP'M⟩).and <|
    (((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨γ, hγM⟩).relabel
      ![1, 0]).congr (fun _ ↦ eq_comm)).and <|
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨ws, h1, h2⟩ ↦ ⟨⟨ws, pfa_pairR_mem htr (htr.mem_of_mem hwM h1)⟩, h1, h2⟩,
        fun ⟨ws, h1, h2⟩ ↦ ⟨ws.1, h1, h2⟩⟩) <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨wMap, hwM⟩ 1 0).and
        (mDef_pairMem_const htr ⟨le', hle'M⟩ 2 0)).and <|
    (((mDef_pairMem_const htr ⟨le', hle'M⟩ 1 0).fix ⟨q', hq'M⟩).relabel ![1]).and <|
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h r hr hrq rd hrd hrs; exact h r.1 hr hrq (hrd ▸ hrs)
      · intro h r hr hrq hrs
        exact h ⟨r, htr.mem_of_mem hP'M hr⟩ hr hrq
          ⟨_, hzf.zfRestrict_mem (htr.mem_of_mem hP'M hr) hγM⟩ rfl hrs) <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨P', hP'M⟩).imp <|
        (((mDef_pairMem_const htr ⟨le', hle'M⟩ 1 0).fix ⟨q', hq'M⟩).relabel ![0]).imp <|
        ModelDef.all <|
          ((((uDef_isRestrict.toModelDef htr).relabel ![1, 0, 2]).fix ⟨γ, hγM⟩).relabel
            ![1, 0]).imp <|
          (mDef_pairMem_const htr ⟨le, hleM⟩ 0 2).imp <|
            mDef_pairMem_const htr ⟨le', hle'M⟩ 1 3
  obtain ⟨w'Map, hw'M, hw'Func0, hw'Spec⟩ :=
    exists_choice_default hM hAM hP'M (R := Rw') hRw'Def
  have hw'Func : ZFSet.IsFunc A P' w'Map := hInsP' ▸ hw'Func0
  have hw'At : ∀ s ∈ A,
      ZFSet.zfApp w'Map s ∈ P' ∧ ZFSet.zfRestrict (ZFSet.zfApp w'Map s) γ = s ∧
      ZFSet.pair (ZFSet.zfApp w'Map s) (ZFSet.zfApp wMap s) ∈ le' ∧
      ZFSet.pair (ZFSet.zfApp w'Map s) q' ∈ le' ∧
      ∀ r ∈ P', ZFSet.pair r q' ∈ le' → ZFSet.pair (ZFSet.zfRestrict r γ) s ∈ le →
        ZFSet.pair r (ZFSet.zfApp w'Map s) ∈ le' := fun s hsA ↦ by
    obtain ⟨w₀', hw₀'P, hw₀'Res, _, hw₀'w, hw₀'q, hw₀'Ref⟩ := hMix s hsA
    have hwsPair := pair_zfApp_mem_of_isFunc hwFunc hsA
    obtain ⟨_, hw'P, hw'Res, ⟨ws, hsws, hw'ws⟩, hw'q, hw'Ref⟩ := hw'Spec s hsA
      ⟨w₀', hw₀'P, hw₀'P, hw₀'Res, ⟨_, hwsPair, hw₀'w⟩, hw₀'q,
        fun r hr hrq hrs ↦ (hw₀'Ref r hr hrq hrs).2⟩
    have hwsEq : ws = ZFSet.zfApp wMap s :=
      (ZFSet.zfApp_eq_of_pair_mem hwFunc.isZFPartialFunc hsws).symm
    exact ⟨hw'P, hw'Res, hwsEq ▸ hw'ws, hw'q, hw'Ref⟩
  let B' := ZFSet.pfaRn w'Map
  have hB'M : B' ∈ M := hzf.zfRan_mem hw'M
  have hB'Sub : B' ⊆ P' := fun b' hb' ↦ by
    obtain ⟨s, hsw'⟩ := ZFSet.pfa_mem_ran_i.mp hb'
    exact (ZFSet.pair_mem_prod.mp (hw'Func.1 hsw')).2
  have hB'Anti : IsModelAntichain P' le' B' := by
    refine isModelAntichain_iff.mpr ⟨hB'Sub, fun b₁ hb₁ b₂ hb₂ hne hcomp ↦ ?_⟩
    obtain ⟨s₁, hs₁w⟩ := ZFSet.pfa_mem_ran_i.mp hb₁
    obtain ⟨s₂, hs₂w⟩ := ZFSet.pfa_mem_ran_i.mp hb₂
    have hs₁A := (ZFSet.pair_mem_prod.mp (hw'Func.1 hs₁w)).1
    have hs₂A := (ZFSet.pair_mem_prod.mp (hw'Func.1 hs₂w)).1
    have hb₁Eq : b₁ = ZFSet.zfApp w'Map s₁ :=
      (ZFSet.zfApp_eq_of_pair_mem hw'Func.isZFPartialFunc hs₁w).symm
    have hb₂Eq : b₂ = ZFSet.zfApp w'Map s₂ :=
      (ZFSet.zfApp_eq_of_pair_mem hw'Func.isZFPartialFunc hs₂w).symm
    obtain ⟨_, _, r, hrP', hrb₁, hrb₂⟩ := hcomp
    have hrγP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hγ'A hrP'
    have hs₁Eq : ZFSet.zfRestrict b₁ γ = s₁ := hb₁Eq ▸ (hw'At s₁ hs₁A).2.1
    have hs₂Eq : ZFSet.zfRestrict b₂ γ = s₂ := hb₂Eq ▸ (hw'At s₂ hs₂A).2.1
    have hrγs₁ : ZFSet.pair (ZFSet.zfRestrict r γ) s₁ ∈ le :=
      hs₁Eq ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hγA hγ'A hrb₁
    have hrγs₂ : ZFSet.pair (ZFSet.zfRestrict r γ) s₂ ∈ le :=
      hs₂Eq ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hγA hγ'A hrb₂
    have hsEq : s₁ = s₂ := by
      by_contra hsne
      exact (isModelAntichain_iff.mp hAanti).2 s₁ hs₁A s₂ hs₂A hsne
        ⟨hAanti.1 hs₁A, hAanti.1 hs₂A, ZFSet.zfRestrict r γ, hrγP, hrγs₁, hrγs₂⟩
    exact hne (by rw [hb₁Eq, hb₂Eq, hsEq])
  have hB'q' : ∀ b' ∈ B', ZFSet.pair b' q' ∈ le' := fun b' hb' ↦ by
    obtain ⟨s, hsw'⟩ := ZFSet.pfa_mem_ran_i.mp hb'
    have hsA := (ZFSet.pair_mem_prod.mp (hw'Func.1 hsw')).1
    rw [← ZFSet.zfApp_eq_of_pair_mem hw'Func.isZFPartialFunc hsw']
    exact (hw'At s hsA).2.2.2.1
  have hB'Max : ∀ r ∈ P', ZFSet.pair r q' ∈ le' → ∃ b' ∈ B', IsModelCompat P' le' r b' := by
    intro r hrP' hrq'
    have hrγP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hγ'A hrP'
    have hrγq : ZFSet.pair (ZFSet.zfRestrict r γ) q ∈ le :=
      hq'Res ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hγA hγ'A hrq'
    obtain ⟨s, hsA, _, _, t, htP, htrγ, hts⟩ := hAmaxQ _ hrγP hrγq
    let r' := iterPatch t r γ
    have hr'P' := hF.iterPatch_mem_csPoset hM hFM hκOrd hγA hγ'A hγSubγ' htP hrP'
    have hr'r := hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hγA hγ'A hγSubγ' htP hrP' htrγ
    have hr'q' := hP'Pos.2.2.2.1 r' hr'P' r hrP' q' hq'P hr'r hrq'
    obtain ⟨_, htpf, htdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hγA).mp htP
    have hr'Res : ZFSet.zfRestrict r' γ = t := zfRestrict_iterPatch_eq htpf htdom
    have hr'w' := (hw'At s hsA).2.2.2.2 r' hr'P' hr'q' (hr'Res.symm ▸ hts)
    exact ⟨ZFSet.zfApp w'Map s, ZFSet.pfa_mem_ran_i.mpr ⟨s, pair_zfApp_mem_of_isFunc hw'Func hsA⟩,
      hrP', (hw'At s hsA).1, r', hr'P', hr'r, hr'w'⟩
  let u' := (B'.prod (X ∩ Pβ)).sep fun z ↦
    ∃ s ∈ A, ∃ w' b d, ZFSet.pair s w' ∈ w'Map ∧ ZFSet.pair s (ZFSet.pair b d) ∈ bdMap ∧
      z = ZFSet.pair w' d
  have hu'M : u' ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨s, hsA, w', b, d, h1, h2, hz⟩
        have hpM := pfa_pairR_mem htr (htr.mem_of_mem hbdM h2)
        exact ⟨⟨s, htr.mem_of_mem hAM hsA⟩, hsA,
          ⟨w', pfa_pairR_mem htr (htr.mem_of_mem hw'M h1)⟩,
          ⟨b, pfa_pairL_mem htr hpM⟩, ⟨d, pfa_pairR_mem htr hpM⟩,
          ⟨_, hpM⟩, h1, rfl, h2, hz⟩
      · rintro ⟨s, hsA, w', b, d, p0, h1, hp0, h2, hz⟩
        exact ⟨s.1, hsA, w'.1, b.1, d.1, h1, hp0 ▸ h2, hz⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (mDef_pairMem_const htr ⟨w'Map, hw'M⟩ 4 3).and <|
        ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and <|
        (mDef_pairMem_const htr ⟨bdMap, hbdM⟩ 4 0).and <|
        ((uDef_isPair.toModelDef htr).relabel ![3, 1, 5])).sep_mem htr
      hzf.satisfiesComprehension (hrud.prod_mem hB'M hXPβM)
  have hu'Func : ZFSet.IsFunc B' (X ∩ Pβ) u' := by
    refine ⟨ZFSet.sep_subset, fun b' hb' ↦ ?_⟩
    obtain ⟨s, hsw'⟩ := ZFSet.pfa_mem_ran_i.mp hb'
    have hsA := (ZFSet.pair_mem_prod.mp (hw'Func.1 hsw')).1
    obtain ⟨b, d, hbdEq, _, hdXD, _, _, _⟩ := hbdAt s hsA
    have hdMem : d ∈ X ∩ Pβ := ZFSet.mem_inter.mpr
      ⟨(ZFSet.mem_inter.mp hdXD).1, hDdense.1 (ZFSet.mem_inter.mp hdXD).2⟩
    have hbdP : ZFSet.pair s (ZFSet.pair b d) ∈ bdMap :=
      hbdEq ▸ pair_zfApp_mem_of_isFunc hbdFunc hsA
    refine ⟨d, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hb', hdMem⟩,
      s, hsA, b', b, d, hsw', hbdP, rfl⟩, fun d' hd' ↦ ?_⟩
    obtain ⟨_, s', hs'A, w'₁, b₁, d₁, hs'w', hs'bd, hEq⟩ := ZFSet.mem_sep.mp hd'
    obtain ⟨hb'Eq, hd'Eq⟩ := ZFSet.pair_injective hEq
    have hsEq : s' = s := by
      have h1 : ZFSet.zfRestrict b' γ = s := by
        rw [← ZFSet.zfApp_eq_of_pair_mem hw'Func.isZFPartialFunc hsw']; exact (hw'At s hsA).2.1
      have h2 : ZFSet.zfRestrict w'₁ γ = s' := by
        rw [← ZFSet.zfApp_eq_of_pair_mem hw'Func.isZFPartialFunc hs'w']; exact (hw'At s' hs'A).2.1
      rw [← h2, ← hb'Eq, h1]
    subst hsEq
    have hbdEq' := (ZFSet.zfApp_eq_of_pair_mem hbdFunc.isZFPartialFunc hs'bd).symm.trans
      (ZFSet.zfApp_eq_of_pair_mem hbdFunc.isZFPartialFunc hbdP)
    rw [hd'Eq, (ZFSet.pair_injective hbdEq').2]
  have hu'Prop : ∀ b' ∈ B', ∀ d ∈ X ∩ Pβ, ZFSet.pair b' d ∈ u' →
      ZFSet.pair b' (ZFSet.zfRestrict d γ') ∈ le' ∧ d ∈ D := by
    intro b' hb' d _ hbd'
    obtain ⟨_, s, hsA, w'₁, b₁, d₁, hsw', hsbd, hEq⟩ := ZFSet.mem_sep.mp hbd'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hw'Eq : ZFSet.zfApp w'Map s = b' :=
      ZFSet.zfApp_eq_of_pair_mem hw'Func.isZFPartialFunc hsw'
    obtain ⟨b₀, d₀, hbdEq0, _, hd₀XD, _, _, _⟩ := hbdAt s hsA
    have hEq0 : ZFSet.pair b₁ d = ZFSet.pair b₀ d₀ :=
      (ZFSet.zfApp_eq_of_pair_mem hbdFunc.isZFPartialFunc hsbd).symm.trans hbdEq0
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq0
    have hw'w := hw'Eq ▸ (hw'At s hsA).2.2.1
    have hwd := (hwAt s hsA).2.2.2.2 b₁ d hsbd
    have hd₁P : d ∈ Pβ := hDdense.1 (ZFSet.mem_inter.mp hd₀XD).2
    exact ⟨hP'Pos.2.2.2.1 b' (hw'Eq ▸ (hw'At s hsA).1) _ (hwAt s hsA).1 _
        (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγ'A hβA hd₁P) hw'w hwd,
      (ZFSet.mem_inter.mp hd₀XD).2⟩
  have hq'Pβ : q' ∈ Pβ := hF.csPoset_mono hzf hFM hκOrd hγ'A hβA hγ'Subβ hq'P
  have hB'PPβ : B' ∈ M.powersetM Pβ := mem_powersetM_iff.mpr
    ⟨fun z hz ↦ hF.csPoset_mono hzf hFM hκOrd hγ'A hβA hγ'Subβ (hB'Sub hz), hB'M⟩
  have hu'PPβ : u' ∈ M.powersetM (Pβ.prod (X ∩ Pβ)) := mem_powersetM_iff.mpr
    ⟨fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hu'Func.1 hz)
      exact ZFSet.pair_mem_prod.mpr
        ⟨hF.csPoset_mono hzf hFM hκOrd hγ'A hβA hγ'Subβ (hB'Sub ha), hb⟩, hu'M⟩
  have hAPPβ : A ∈ M.powersetM Pβ := mem_powersetM_iff.mpr
    ⟨fun z hz ↦ hF.csPoset_mono hzf hFM hκOrd hγA hβA hγSubβ (hAanti.1 hz), hAM⟩
  have hn1Eq : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
      insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := by
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
  refine ⟨ZFSet.pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet (ZFSet.pair q' (ZFSet.pair B' u')),
    ZFSet.pair_mem_prod.mpr ⟨hn1ω, ZFSet.pair_mem_prod.mpr ⟨hq'Pβ,
      ZFSet.pair_mem_prod.mpr ⟨hB'PPβ, hu'PPβ⟩⟩⟩,
    limStepRel_iff.mpr ⟨_, q, B, u, _, q', B', u', rfl, rfl, hnω, hn1Eq,
    γ, γ', D, P, le, P', le',
    pair_zfApp_mem_of_isFunc hβSeqFunc hnω, pair_zfApp_mem_of_isFunc hβSeqFunc hn1ω,
    pair_zfApp_mem_of_isFunc hdSeqFunc hnω,
    ⟨csStageQ F γ, csStageLe F γ, hF.isStageAt_self hγA⟩,
    ⟨csStageQ F γ', csStageLe F γ', hF.isStageAt_self hγ'A⟩,
    limStepCore_iff.mpr ⟨⟨hq'P, hq'Res, fun ξ hξ hng ↦
        (ZFSet.mem_inter.mp (ZFSet.mem_sdiff.mp (hq'DomS ξ hξ hng)).1).1, hq'Gen⟩,
    ⟨hB'Anti, hB'q', hB'Max⟩,
    ⟨hu'Func, hu'Prop⟩,
    ⟨A, hAPPβ, hAanti, hAq, hAmaxQ, fun s hsA ↦ ?_⟩⟩⟩⟩
  obtain ⟨b, d, hbdEq, hbB, hdXD, hsb, hdub, _⟩ := hbdAt s hsA
  have hbdP : ZFSet.pair s (ZFSet.pair b d) ∈ bdMap :=
    hbdEq ▸ pair_zfApp_mem_of_isFunc hbdFunc hsA
  have hw'Pair := pair_zfApp_mem_of_isFunc hw'Func hsA
  have hb'Mem : ZFSet.zfApp w'Map s ∈ B' := ZFSet.pfa_mem_ran_i.mpr ⟨s, hw'Pair⟩
  have hdMem : d ∈ X ∩ Pβ := ZFSet.mem_inter.mpr
    ⟨(ZFSet.mem_inter.mp hdXD).1, hDdense.1 (ZFSet.mem_inter.mp hdXD).2⟩
  have hu'Pair : ZFSet.pair (ZFSet.zfApp w'Map s) d ∈ u' := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨hb'Mem, hdMem⟩, s, hsA, _, b, d, hw'Pair, hbdP, rfl⟩
  refine ⟨ZFSet.zfApp w'Map s, hb'Mem, b, hbB, hsb, fun d' _ d₀ _ h1 h2 ↦ ?_,
    (hw'At s hsA).2.2.2.2⟩
  have hd'Eq : d' = d := (ZFSet.zfApp_eq_of_pair_mem hu'Func.isZFPartialFunc h1).symm.trans
    (ZFSet.zfApp_eq_of_pair_mem hu'Func.isZFPartialFunc hu'Pair)
  have hd₀Eq : d₀ = ZFSet.zfApp u b :=
    (ZFSet.zfApp_eq_of_pair_mem huFunc.isZFPartialFunc h2).symm
  rw [hd'Eq, hd₀Eq]
  exact hdub

/-- Key strengthening lemma at limit stage `β`: if `r ≤ q` in `P_β` and `r ↾ β_n ≤ b` for
`b ∈ B_n`, then `r ≤ u_n(b)` in `P_β`. -/
private theorem limit_keyClaim {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F hDotMap X q : ZFSet.{u}} {β : Ordinal.{u}}
    {βAt qAt BAt uAt : ℕ → ZFSet.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hβA : β.toZFSet ∈ insert κSet κSet) (hCl : IsIterClosed M κSet F hDotMap X)
    (hβMem : ∀ n : ℕ, βAt n ∈ X ∩ β.toZFSet)
    (hβMono : ∀ m n : ℕ, m ≤ n → βAt m ⊆ βAt n)
    (hβCofinal : ∀ γ ∈ X ∩ β.toZFSet, ∃ n : ℕ, γ ∈ βAt (n + 1))
    (hAtSpec : ∀ n : ℕ,
      qAt n ∈ csPoset F (βAt n) ∧
      IsModelAntichain (csPoset F (βAt n)) (csLe F (βAt n)) (BAt n) ∧
      (∀ b ∈ BAt n, ZFSet.pair b (qAt n) ∈ csLe F (βAt n)) ∧
      ZFSet.IsFunc (BAt n) (X ∩ csPoset F β.toZFSet) (uAt n) ∧
      (∀ b ∈ BAt n,
        ZFSet.pair b (ZFSet.zfRestrict (ZFSet.zfApp (uAt n) b) (βAt n)) ∈ csLe F (βAt n)))
    (hLink : ∀ n : ℕ, ∃ A ∈ M.powersetM (csPoset F β.toZFSet),
      (∀ r ∈ csPoset F (βAt n), ZFSet.pair r (qAt n) ∈ csLe F (βAt n) →
        ∃ s ∈ A, IsModelCompat (csPoset F (βAt n)) (csLe F (βAt n)) r s) ∧
      ∀ s ∈ A, ∃ b' ∈ BAt (n + 1), ∃ b ∈ BAt n,
        ZFSet.pair s b ∈ csLe F (βAt n) ∧
        ZFSet.pair (ZFSet.zfApp (uAt (n + 1)) b') (ZFSet.zfApp (uAt n) b) ∈
          csLe F β.toZFSet ∧
        ∀ r ∈ csPoset F (βAt (n + 1)), ZFSet.pair r (qAt (n + 1)) ∈ csLe F (βAt (n + 1)) →
          ZFSet.pair (ZFSet.zfRestrict r (βAt n)) s ∈ csLe F (βAt n) →
          ZFSet.pair r b' ∈ csLe F (βAt (n + 1)))
    (hqResAt : ∀ n : ℕ, ZFSet.zfRestrict q (βAt n) = qAt n)
    {n : ℕ} {b r : ZFSet.{u}} (hbB : b ∈ BAt n)
    (hrP : r ∈ csPoset F β.toZFSet) (hrq : ZFSet.pair r q ∈ csLe F β.toZFSet)
    (hrb : ZFSet.pair (ZFSet.zfRestrict r (βAt n)) b ∈ csLe F (βAt n)) :
    ZFSet.pair r (ZFSet.zfApp (uAt n) b) ∈ csLe F β.toZFSet := by
  let hzf := hM.isZFModel; let βS := β.toZFSet
  let Pβ := csPoset F βS; let leβ := csLe F βS
  have hβOrd : βS.IsOrdinal := ZFSet.isOrdinal_toZFSet β
  have hβSubA := ord_subset_insert_self hκOrd hβA
  have hβSubκ : βS ⊆ κSet := fun z hz ↦ by
    rcases ZFSet.mem_insert_iff.mp hβA with hEq | hlt
    · exact hEq ▸ hz
    · exact hκOrd.isTransitive βS hlt hz
  have hPβPos := (hPos βS hβA).1
  have hDomRan := (isIterClosed_iff.mp hCl).2.2.2.2.2.1
  have huPair := pair_zfApp_mem_of_isFunc (hAtSpec n).2.2.2.1 hbB
  let u := ZFSet.zfApp (uAt n) b
  have huMem : u ∈ X ∩ Pβ := (ZFSet.pair_mem_prod.mp ((hAtSpec n).2.2.2.1.1 huPair)).2
  have huX : u ∈ X := (ZFSet.mem_inter.mp huMem).1
  have huPβ : u ∈ Pβ := (ZFSet.mem_inter.mp huMem).2
  refine (hF.pair_mem_csLe_iff hzf hFM hκOrd hβA).mpr ⟨hrP, huPβ, fun γ τ hγτ ↦ ?_⟩
  have hγuDom : γ ∈ ZFSet.pfaDm u := ZFSet.pfa_mem_dom_i.mpr ⟨τ, hγτ⟩
  have hγβ : γ ∈ βS := ((hF.mem_csPoset_iff hzf hFM hκOrd hβA).mp huPβ).2.2.1 hγuDom
  have hγA : γ ∈ insert κSet κSet := hβSubA hγβ
  have hγX : γ ∈ X := (hDomRan u huX (hF.csPoset_mono hzf hFM hκOrd hβA
    (ZFSet.mem_insert κSet κSet) hβSubκ huPβ)).1 hγuDom
  by_cases hγβn : γ ∈ βAt n
  · have hβnA := hβSubA (ZFSet.mem_inter.mp (hβMem n)).2
    have hβnPos := (hPos (βAt n) hβnA).1
    have hru : ZFSet.pair (ZFSet.zfRestrict r (βAt n)) (ZFSet.zfRestrict u (βAt n)) ∈
        csLe F (βAt n) :=
      hβnPos.2.2.2.1 _ (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβnA hβA hrP)
        b ((hAtSpec n).2.1.1 hbB) _ (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβnA hβA huPβ)
        hrb ((hAtSpec n).2.2.2.2 b hbB)
    obtain ⟨σ, hγr, hfor⟩ := ((hF.pair_mem_csLe_iff hzf hFM hκOrd hβnA).mp hru).2.2 γ τ
      (ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hγτ, hγβn⟩)
    have hγSubβn : γ ⊆ βAt n :=
      fun _ hz ↦ (hβOrd.mem (ZFSet.mem_inter.mp (hβMem n)).2).isTransitive γ hγβn hz
    rw [zfRestrict_zfRestrict hγSubβn] at hfor
    exact ⟨σ, (ZFSet.pair_mem_zfRestrict_iff.mp hγr).1, hfor⟩
  · -- `γ ∉ βAt n`: find least `m = m' + 1 > n` with `γ ∈ βAt m`
    have hexM : ∃ k : ℕ, γ ∈ βAt k := by
      obtain ⟨k, hk⟩ := hβCofinal γ (ZFSet.mem_inter.mpr ⟨hγX, hγβ⟩)
      exact ⟨k + 1, hk⟩
    obtain ⟨m, hγm, hmMin⟩ := exists_least_nat hexM
    have hnm : n < m := by
      by_contra hle
      exact hγβn (hβMono m n (Nat.le_of_not_lt hle) hγm)
    let m' := m - 1
    have hmEq : m = m' + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))).symm
    have hnm' : n ≤ m' := by omega
    have hγnm' : γ ∉ βAt m' := hmMin m' (by omega)
    have hβm'Subγ : βAt m' ⊆ γ := by
      obtain ⟨ξ₁, _, hξ₁⟩ := Ordinal.mem_toZFSet_iff.mp hγβ
      obtain ⟨ξ₂, _, hξ₂⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.mem_inter.mp (hβMem m')).2
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
      · exact (hγnm' (hξ₁ ▸ hξ₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)).elim
      · rw [← hξ₁, ← hξ₂]
      · intro z hz
        rw [← hξ₂] at hz
        obtain ⟨ζ, hζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        exact hξ₁ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hζ.trans hgt)
    have hγSubβm : γ ⊆ βAt m := fun _ hz ↦
      (hβOrd.mem (ZFSet.mem_inter.mp (hβMem m)).2).isTransitive γ hγm hz
    have hStepDown : ∀ t ∈ csPoset F γ, ZFSet.pair t (ZFSet.zfRestrict r γ) ∈ csLe F γ →
        ∃ t' ∈ csPoset F γ, ZFSet.pair t' t ∈ csLe F γ ∧
        ∃ σ, ZFSet.pair γ σ ∈ r ∧
          ForcesMem (csPoset F γ) (csLe F γ) t' (ZFSet.pfaPairN ∅ σ τ) (csStageLe F γ) := by
      intro t htP htrγ
      have hPush : ∀ k : ℕ, n ≤ k → k ≤ m' →
          ∃ bk ∈ BAt k, ∃ tk ∈ csPoset F (βAt k),
            ZFSet.pair tk (ZFSet.zfRestrict t (βAt k)) ∈ csLe F (βAt k) ∧
            ZFSet.pair tk bk ∈ csLe F (βAt k) ∧
            ZFSet.pair (ZFSet.zfApp (uAt k) bk) u ∈ leβ := by
        intro k hnk hkm'
        induction k with
        | zero =>
          have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
          subst hn0
          have hβ0A := hβSubA (ZFSet.mem_inter.mp (hβMem 0)).2
          have hβ0Subγ := (hβMono 0 m' hkm').trans hβm'Subγ
          have ht0P := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβ0A hγA htP
          have ht0r := zfRestrict_zfRestrict hβ0Subγ ▸
            hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hβ0A hγA htrγ
          exact ⟨b, hbB, ZFSet.zfRestrict t (βAt 0), ht0P, (hPos _ hβ0A).1.2.2.1 _ ht0P,
            (hPos _ hβ0A).1.2.2.2.1 _ ht0P _
              (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβ0A hβA hrP) b
              ((hAtSpec 0).2.1.1 hbB) ht0r hrb, hPβPos.2.2.1 u huPβ⟩
        | succ k ih =>
          by_cases hnk' : n ≤ k
          · obtain ⟨bk, hbkB, tk, htkP, htkt, htkb, huk⟩ := ih hnk' (Nat.le_of_succ_le hkm')
            have hβkA := hβSubA (ZFSet.mem_inter.mp (hβMem k)).2
            have hβk1A := hβSubA (ZFSet.mem_inter.mp (hβMem (k + 1))).2
            have hβkSub1 := hβMono k (k + 1) (Nat.le_succ k)
            have hβk1Subγ := (hβMono (k + 1) m' hkm').trans hβm'Subγ
            have hβkPos := (hPos (βAt k) hβkA).1
            have hβk1Pos := (hPos (βAt (k + 1)) hβk1A).1
            have htkq : ZFSet.pair tk (qAt k) ∈ csLe F (βAt k) :=
              hβkPos.2.2.2.1 tk htkP bk ((hAtSpec k).2.1.1 hbkB) (qAt k) (hAtSpec k).1
                htkb ((hAtSpec k).2.2.1 bk hbkB)
            obtain ⟨A, _, hAmax, hALink⟩ := hLink k
            obtain ⟨s, hsA, _, hsP, tstar, htstarP, htstartk, htstars⟩ := hAmax tk htkP htkq
            obtain ⟨bk1, hbk1B, bstar, hbstarB, hsbstar, huk1, href⟩ := hALink s hsA
            have hbEq : bstar = bk := by
              by_contra hne
              exact (isModelAntichain_iff.mp (hAtSpec k).2.1).2 bstar hbstarB bk hbkB hne
                ⟨(hAtSpec k).2.1.1 hbstarB, (hAtSpec k).2.1.1 hbkB, tstar, htstarP,
                  hβkPos.2.2.2.1 tstar htstarP s hsP bstar ((hAtSpec k).2.1.1 hbstarB)
                    htstars hsbstar,
                  hβkPos.2.2.2.1 tstar htstarP tk htkP bk ((hAtSpec k).2.1.1 hbkB)
                    htstartk htkb⟩
            have ht1P := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβk1A hγA htP
            have htstart1 : ZFSet.pair tstar (ZFSet.zfRestrict (ZFSet.zfRestrict t (βAt (k + 1)))
                (βAt k)) ∈ csLe F (βAt k) := by
              rw [zfRestrict_zfRestrict hβkSub1]
              exact hβkPos.2.2.2.1 tstar htstarP tk htkP _
                (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβkA hγA htP) htstartk htkt
            let tk1 := iterPatch tstar (ZFSet.zfRestrict t (βAt (k + 1))) (βAt k)
            have htk1P := hF.iterPatch_mem_csPoset hM hFM hκOrd hβkA hβk1A hβkSub1 htstarP ht1P
            have htk1t := hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hβkA hβk1A hβkSub1
              htstarP ht1P htstart1
            have ht1r := zfRestrict_zfRestrict hβk1Subγ ▸
              hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hβk1A hγA htrγ
            have hr1q : ZFSet.pair (ZFSet.zfRestrict r (βAt (k + 1))) (qAt (k + 1)) ∈
                csLe F (βAt (k + 1)) :=
              hqResAt (k + 1) ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hβk1A hβA hrq
            have htk1q : ZFSet.pair tk1 (qAt (k + 1)) ∈ csLe F (βAt (k + 1)) :=
              hβk1Pos.2.2.2.1 tk1 htk1P _ ht1P (qAt (k + 1)) (hAtSpec (k + 1)).1 htk1t
                (hβk1Pos.2.2.2.1 _ ht1P _ (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβk1A hβA hrP)
                  (qAt (k + 1)) (hAtSpec (k + 1)).1 ht1r hr1q)
            obtain ⟨_, htsPf, htsDom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβkA).mp htstarP
            have htk1Res : ZFSet.zfRestrict tk1 (βAt k) = tstar :=
              zfRestrict_iterPatch_eq htsPf htsDom
            have htk1b := href tk1 htk1P htk1q (htk1Res.symm ▸ htstars)
            have huk1Pβ : ZFSet.zfApp (uAt (k + 1)) bk1 ∈ Pβ := (ZFSet.mem_inter.mp
              (ZFSet.pair_mem_prod.mp ((hAtSpec (k + 1)).2.2.2.1.1
                (pair_zfApp_mem_of_isFunc (hAtSpec (k + 1)).2.2.2.1 hbk1B))).2).2
            have hukPβ : ZFSet.zfApp (uAt k) bk ∈ Pβ := (ZFSet.mem_inter.mp
              (ZFSet.pair_mem_prod.mp ((hAtSpec k).2.2.2.1.1
                (pair_zfApp_mem_of_isFunc (hAtSpec k).2.2.2.1 hbkB))).2).2
            exact ⟨bk1, hbk1B, tk1, htk1P, htk1t, htk1b,
              hPβPos.2.2.2.1 _ huk1Pβ _ hukPβ u huPβ (hbEq ▸ huk1) huk⟩
          · have hEqn : n = k + 1 := by omega
            subst hEqn
            have hβnA := hβSubA (ZFSet.mem_inter.mp (hβMem (k + 1))).2
            have hβnSubγ := (hβMono (k + 1) m' hkm').trans hβm'Subγ
            have htnP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβnA hγA htP
            have htnr := zfRestrict_zfRestrict hβnSubγ ▸
              hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hβnA hγA htrγ
            exact ⟨b, hbB, ZFSet.zfRestrict t (βAt (k + 1)), htnP, (hPos _ hβnA).1.2.2.1 _ htnP,
              (hPos _ hβnA).1.2.2.2.1 _ htnP _
                (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβnA hβA hrP) b
                ((hAtSpec (k + 1)).2.1.1 hbB) htnr hrb, hPβPos.2.2.1 u huPβ⟩
      obtain ⟨bm', hbm'B, tm', htm'P, htm't, htm'b, hum'⟩ := hPush m' hnm' le_rfl
      have hβm'A := hβSubA (ZFSet.mem_inter.mp (hβMem m')).2
      have hβmA := hβSubA (ZFSet.mem_inter.mp (hβMem m)).2
      have hβm'Pos := (hPos (βAt m') hβm'A).1
      have hβmPos := (hPos (βAt m) hβmA).1
      have htm'q : ZFSet.pair tm' (qAt m') ∈ csLe F (βAt m') :=
        hβm'Pos.2.2.2.1 tm' htm'P bm' ((hAtSpec m').2.1.1 hbm'B) (qAt m') (hAtSpec m').1
          htm'b ((hAtSpec m').2.2.1 bm' hbm'B)
      obtain ⟨A, _, hAmax, hALink⟩ := hLink m'
      obtain ⟨s, hsA, _, hsP, tstar, htstarP, htstartm', htstars⟩ := hAmax tm' htm'P htm'q
      obtain ⟨bm, hbmB, bstar, hbstarB, hsbstar, hum, href⟩ := hALink s hsA
      have hbEq : bstar = bm' := by
        by_contra hne
        exact (isModelAntichain_iff.mp (hAtSpec m').2.1).2 bstar hbstarB bm' hbm'B hne
          ⟨(hAtSpec m').2.1.1 hbstarB, (hAtSpec m').2.1.1 hbm'B, tstar, htstarP,
            hβm'Pos.2.2.2.1 tstar htstarP s hsP bstar ((hAtSpec m').2.1.1 hbstarB)
              htstars hsbstar,
            hβm'Pos.2.2.2.1 tstar htstarP tm' htm'P bm' ((hAtSpec m').2.1.1 hbm'B)
              htstartm' htm'b⟩
      let um := ZFSet.zfApp (uAt (m' + 1)) bm
      have humPβ : um ∈ Pβ := (ZFSet.mem_inter.mp (ZFSet.pair_mem_prod.mp
        ((hAtSpec (m' + 1)).2.2.2.1.1
          (pair_zfApp_mem_of_isFunc (hAtSpec (m' + 1)).2.2.2.1 hbmB))).2).2
      have hum'Pβ : ZFSet.zfApp (uAt m') bm' ∈ Pβ := (ZFSet.mem_inter.mp (ZFSet.pair_mem_prod.mp
        ((hAtSpec m').2.2.2.1.1
          (pair_zfApp_mem_of_isFunc (hAtSpec m').2.2.2.1 hbm'B))).2).2
      have humu : ZFSet.pair um u ∈ leβ :=
        hPβPos.2.2.2.1 um humPβ _ hum'Pβ u huPβ (hbEq ▸ hum) hum'
      have htstart : ZFSet.pair tstar (ZFSet.zfRestrict t (βAt m')) ∈ csLe F (βAt m') :=
        hβm'Pos.2.2.2.1 tstar htstarP tm' htm'P _
          (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβm'A hγA htP) htstartm' htm't
      let t' := iterPatch tstar t (βAt m')
      have ht'P := hF.iterPatch_mem_csPoset hM hFM hκOrd hβm'A hγA hβm'Subγ htstarP htP
      have ht't := hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hβm'A hγA hβm'Subγ
        htstarP htP htstart
      have ht'rγ : ZFSet.pair t' (ZFSet.zfRestrict r γ) ∈ csLe F γ :=
        (hPos γ hγA).1.2.2.2.1 t' ht'P t htP _
          (hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hβA hrP) ht't htrγ
      let rβm := ZFSet.zfRestrict r (βAt m)
      have hrβmP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβmA hβA hrP
      have ht'rβm : ZFSet.pair t' (ZFSet.zfRestrict rβm γ) ∈ csLe F γ := by
        rw [zfRestrict_zfRestrict hγSubβm]; exact ht'rγ
      let rstar := iterPatch t' rβm γ
      have hrstarP := hF.iterPatch_mem_csPoset hM hFM hκOrd hγA hβmA hγSubβm ht'P hrβmP
      have hrstarr := hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hγA hβmA hγSubβm
        ht'P hrβmP ht'rβm
      have hrβmq : ZFSet.pair rβm (qAt m) ∈ csLe F (βAt m) :=
        hqResAt m ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hβmA hβA hrq
      have hrstarq : ZFSet.pair rstar (qAt m) ∈ csLe F (βAt m) :=
        hβmPos.2.2.2.1 rstar hrstarP rβm hrβmP (qAt m) (hAtSpec m).1 hrstarr hrβmq
      obtain ⟨_, ht'pf, ht'dom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hγA).mp ht'P
      obtain ⟨_, htsPf, htsDom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβm'A).mp htstarP
      have hrstarγ : ZFSet.zfRestrict rstar γ = t' := zfRestrict_iterPatch_eq ht'pf ht'dom
      have hrstarβm' : ZFSet.zfRestrict rstar (βAt m') = tstar := by
        rw [← zfRestrict_zfRestrict hβm'Subγ, hrstarγ]
        exact zfRestrict_iterPatch_eq htsPf htsDom
      have hrstarbm : ZFSet.pair rstar bm ∈ csLe F (βAt (m' + 1)) :=
        href rstar (hmEq ▸ hrstarP) (hmEq ▸ hrstarq) (hrstarβm'.symm ▸ htstars)
      have hrstarum : ZFSet.pair rstar (ZFSet.zfRestrict um (βAt (m' + 1))) ∈
          csLe F (βAt (m' + 1)) :=
        (hmEq ▸ hβmPos).2.2.2.1 rstar (hmEq ▸ hrstarP) bm ((hAtSpec (m' + 1)).2.1.1 hbmB) _
          (hF.zfRestrict_mem_csPoset hzf hFM hκOrd (hmEq ▸ hβmA) hβA humPβ)
          hrstarbm ((hAtSpec (m' + 1)).2.2.2.2 bm hbmB)
      obtain ⟨τ₁, hγum, hfor1⟩ := ((hF.pair_mem_csLe_iff hzf hFM hκOrd hβA).mp humu).2.2 γ τ hγτ
      obtain ⟨σ, hγrstar, hfor2⟩ :=
        ((hF.pair_mem_csLe_iff hzf hFM hκOrd (hmEq ▸ hβmA)).mp hrstarum).2.2 γ τ₁
          (ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hγum, hmEq ▸ hγm⟩)
      have hγr : ZFSet.pair γ σ ∈ r := by
        rcases pair_mem_iterPatch_iff.mp hγrstar with h1 | ⟨h2, _⟩
        · exact (ZFSet.mem_irrefl γ (ht'dom (ZFSet.pfa_mem_dom_i.mpr ⟨σ, h1⟩))).elim
        · exact (ZFSet.pair_mem_zfRestrict_iff.mp h2).1
      have hPγPos := (hPos γ hγA).1
      have hQγ := (hPos γ hγA).2
      have hfor2' : ForcesMem (csPoset F γ) (csLe F γ) t' (ZFSet.pfaPairN ∅ σ τ₁)
          (csStageLe F γ) := by
        rw [hrstarγ] at hfor2; exact hfor2
      have ht'umγ : ZFSet.pair t' (ZFSet.zfRestrict um γ) ∈ csLe F γ := by
        have h1 := hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hγA (hmEq ▸ hβmA) hrstarum
        rwa [hrstarγ, zfRestrict_zfRestrict (hmEq ▸ hγSubβm)] at h1
      have hfor1' : ForcesMem (csPoset F γ) (csLe F γ) t' (ZFSet.pfaPairN ∅ τ₁ τ)
          (csStageLe F γ) := ForcesMem.mono hPγPos ht'P ht'umγ hfor1
      have hσQ := ForcesMem.mono hPγPos ht'P (hPγPos.2.2.2.2 t' ht'P)
        (((hF.mem_csPoset_iff hzf hFM hκOrd hβA).mp hrP).2.2.2.2 γ σ hγr).2.2
      have hτ₁Q := ForcesMem.mono hPγPos ht'P (hPγPos.2.2.2.2 t' ht'P)
        (((hF.mem_csPoset_iff hzf hFM hκOrd hβA).mp humPβ).2.2.2.2 γ τ₁ hγum).2.2
      have hτQ := ForcesMem.mono hPγPos ht'P (hPγPos.2.2.2.2 t' ht'P)
        (((hF.mem_csPoset_iff hzf hFM hκOrd hβA).mp huPβ).2.2.2.2 γ τ hγτ).2.2
      exact ⟨t', ht'P, ht't, σ, hγr, hQγ.forcesMem_trans hPγPos hσQ hτ₁Q hτQ hfor2' hfor1'⟩
    have hrγP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hγA hβA hrP
    obtain ⟨_, _, _, σ, hγr, _⟩ := hStepDown _ hrγP ((hPos γ hγA).1.2.2.1 _ hrγP)
    obtain ⟨_, hrpf, _, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβA).mp hrP
    refine ⟨σ, hγr, forcesMem_of_dense (hPos γ hγA).1 hrγP fun t htP htrγ ↦ ?_⟩
    obtain ⟨t', ht'P, ht't, σ', hγr', hfor⟩ := hStepDown t htP htrγ
    have hσEq : σ' = σ := hrpf.2 γ σ' σ hγr' hγr
    exact ⟨t', ht'P, ht't, hσEq ▸ hfor⟩

/-- **Limit-stage master condition extension**: at any nonzero limit ordinal `β ≤ κ`, given an
`IsIterClosed` submodel `X ∈ M` with `β ∈ X` and the master-condition induction hypothesis below
`β`, any `(X, P_α)`-generic `q₀ ≤ p ↾ α` (`α ∈ X ∩ β`, `p ∈ X ∩ P_β`) extends to an
`(X, P_β)`-generic `q ≤ p` with `q ↾ α = q₀` and `pfaDm q \ α ⊆ X`. -/
theorem IsClassCSIter.exists_limit_master_cond {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {om1 E ℓ κSet F hDotMap X α p q₀ : ZFSet.{u}} {β : Ordinal.{u}}
    (hFM : F ∈ M) (hκOrd : κSet.IsOrdinal) (hF : IsClassCSIter M om1 E ℓ κSet F)
    (hPos : ∀ γ ∈ insert κSet κSet,
      ZFSet.IsZFForcingPoset (csPoset F γ) (csLe F γ) ∅ ∧
      IsNamePoset (csPoset F γ) (csLe F γ) (csStageQ F γ) (csStageLe F γ))
    (hQOrd : ∀ γ ∈ insert κSet κSet, (csStageQ F γ).IsOrdinal)
    (hβA : β.toZFSet ∈ insert κSet κSet) (hβLim : Order.IsSuccLimit β)
    (hXM : X ∈ M) (hβX : β.toZFSet ∈ X) (hCl : IsIterClosed M κSet F hDotMap X)
    (hIH : ∀ δ < β, δ.toZFSet ∈ X → ∀ α' ∈ X, α' ∈ insert δ.toZFSet δ.toZFSet →
      ∀ p' ∈ X ∩ csPoset F δ.toZFSet, ∀ q' ∈ csPoset F α',
        ZFSet.pair q' (ZFSet.zfRestrict p' α') ∈ csLe F α' →
        IsModelGenericCond (csPoset F α') (csLe F α') X q' →
        ∃ q ∈ csPoset F δ.toZFSet,
          ZFSet.zfRestrict q α' = q' ∧
          (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α' → ξ ∈ X) ∧
          ZFSet.pair q p' ∈ csLe F δ.toZFSet ∧
          IsModelGenericCond (csPoset F δ.toZFSet) (csLe F δ.toZFSet) X q)
    (hαX : α ∈ X) (hαβ : α ∈ β.toZFSet)
    (hpX : p ∈ X) (hpP : p ∈ csPoset F β.toZFSet)
    (hq₀P : q₀ ∈ csPoset F α) (hq₀p : ZFSet.pair q₀ (ZFSet.zfRestrict p α) ∈ csLe F α)
    (hq₀Gen : IsModelGenericCond (csPoset F α) (csLe F α) X q₀) :
    ∃ q ∈ csPoset F β.toZFSet,
      ZFSet.zfRestrict q α = q₀ ∧
      (∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ X) ∧
      ZFSet.pair q p ∈ csLe F β.toZFSet ∧
      IsModelGenericCond (csPoset F β.toZFSet) (csLe F β.toZFSet) X q := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let βS := β.toZFSet; let Pβ := csPoset F βS; let leβ := csLe F βS
  have hβOrd : βS.IsOrdinal := ZFSet.isOrdinal_toZFSet β
  have hβSubA := ord_subset_insert_self hκOrd hβA
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  obtain ⟨hPβM, hleβM, _, _⟩ := hF.stage_mem hβA
  have hPβPos := (hPos βS hβA).1
  have hPPβM : M.powersetM Pβ ∈ M := hzf.powersetM_mem hPβM
  have hXPβM : X ∩ Pβ ∈ M := hrud.inter_mem hXM hPβM
  -- Obtain cofinal `βSeq` and dense-set enumeration `dSeq`
  obtain ⟨dSeq, βSeq, hdSeqM, hdSeqFunc, hdSeqSurj, hβSeqM, hβSeqFunc, hβ0, hβStep, hβMono,
    hβCofinal⟩ := hF.exists_limit_seqs hM hκOrd hPos hβA hβLim hXM hβX hCl hαX hαβ
  let βAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp βSeq (n : Ordinal.{u}).toZFSet
  have hβMem : ∀ n : ℕ, βAt n ∈ X ∩ βS := fun n ↦
    zfApp_mem_of_isFunc hβSeqFunc
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
  -- Build total `stepFn : StateSpace → StateSpace` in `M` and iterate from `st₀`
  let StateSpace : ZFSet.{u} := Ordinal.omega0.toZFSet.prod
    (Pβ.prod ((M.powersetM Pβ).prod (M.powersetM (Pβ.prod (X ∩ Pβ)))))
  have hStateM : StateSpace ∈ M := hrud.prod_mem hωM
    (hrud.prod_mem hPβM (hrud.prod_mem hPPβM (hzf.powersetM_mem (hrud.prod_mem hPβM hXPβM))))
  have hαA : α ∈ insert κSet κSet := hβSubA hαβ
  have hαSubβ : α ⊆ βS := fun _ hz ↦ hβOrd.isTransitive α hαβ hz
  have hq₀Pβ : q₀ ∈ Pβ := hF.csPoset_mono hzf hFM hκOrd hαA hβA hαSubβ hq₀P
  have hq₀M : q₀ ∈ M := htr.mem_of_mem hPβM hq₀Pβ
  have hpM : p ∈ M := htr.mem_of_mem hPβM hpP
  have h0ω : (0 : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  let B₀ : ZFSet.{u} := {q₀}; let u₀ : ZFSet.{u} := {ZFSet.pair q₀ p}
  let st₀ : ZFSet.{u} := ZFSet.pair (0 : Ordinal.{u}).toZFSet (ZFSet.pair q₀ (ZFSet.pair B₀ u₀))
  have hB₀M : B₀ ∈ M := hrud.singleton_mem hq₀M
  have hu₀M : u₀ ∈ M := hrud.singleton_mem (hrud.pair_mem hq₀M hpM)
  have hst₀Mem : st₀ ∈ StateSpace := ZFSet.pair_mem_prod.mpr ⟨h0ω, ZFSet.pair_mem_prod.mpr
    ⟨hq₀Pβ, ZFSet.pair_mem_prod.mpr ⟨mem_powersetM_iff.mpr
        ⟨fun _ h ↦ (ZFSet.mem_singleton.mp h) ▸ hq₀Pβ, hB₀M⟩,
      mem_powersetM_iff.mpr ⟨fun _ h ↦ (ZFSet.mem_singleton.mp h) ▸
        ZFSet.pair_mem_prod.mpr ⟨hq₀Pβ, ZFSet.mem_inter.mpr ⟨hpX, hpP⟩⟩, hu₀M⟩⟩⟩⟩
  have hst₀M : st₀ ∈ M := htr.mem_of_mem hStateM hst₀Mem
  have hLimStepDef := mDef_limStepRel hzf hFM hβSeqM hdSeqM hXM hPβM hleβM
  have hExStep : ModelDef M 1 fun xs ↦
      ∃ st' ∈ StateSpace, LimStepRel M F βSeq dSeq X Pβ leβ (xs 0).1 st' :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, htr.mem_of_mem hStateM hy⟩, hy, h⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨y.1, hy, h⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨StateSpace, hStateM⟩).and
        (hLimStepDef.relabel ![1, 0])
  let StepChoiceRel : ZFSet.{u} → ZFSet.{u} → Prop := fun st st' ↦
    LimStepRel M F βSeq dSeq X Pβ leβ st st' ∨
    ((¬ ∃ y ∈ StateSpace, LimStepRel M F βSeq dSeq X Pβ leβ st y) ∧ st' = st₀)
  have hSCRDef : ModelDef M 2 fun xs ↦ StepChoiceRel (xs 0).1 (xs 1).1 :=
    hLimStepDef.or <| (hExStep.relabel ![0]).not.and (mDef_eq_const 1 ⟨st₀, hst₀M⟩)
  obtain ⟨stepFn, hstepFnM, hstepFnFunc, hstepFnSpec⟩ :=
    hM.pfa_exists_choice hStateM hStateM hSCRDef fun st _ ↦ by
      by_cases hex : ∃ y ∈ StateSpace, LimStepRel M F βSeq dSeq X Pβ leβ st y
      · obtain ⟨y, hy, hrel⟩ := hex; exact ⟨y, hy, .inl hrel⟩
      · exact ⟨st₀, hst₀Mem, .inr ⟨hex, rfl⟩⟩
  obtain ⟨stSeq, hstSeqM, hstSeqFunc, hstSeq0, hstSeqStep⟩ :=
    exists_nat_rec_func hzf hStateM hst₀Mem hstepFnM hstepFnFunc
  -- Verify invariant on `stSeq n`
  let GoodSt : ℕ → ZFSet.{u} → Prop := fun n st ↦
    ∃ q B u, st = ZFSet.pair (n : Ordinal.{u}).toZFSet (ZFSet.pair q (ZFSet.pair B u)) ∧
      q ∈ csPoset F (βAt n) ∧ IsModelGenericCond (csPoset F (βAt n)) (csLe F (βAt n)) X q ∧
      B ∈ M ∧ IsModelAntichain (csPoset F (βAt n)) (csLe F (βAt n)) B ∧
      (∀ b ∈ B, ZFSet.pair b q ∈ csLe F (βAt n)) ∧
      (∀ r ∈ csPoset F (βAt n), ZFSet.pair r q ∈ csLe F (βAt n) →
        ∃ b ∈ B, IsModelCompat (csPoset F (βAt n)) (csLe F (βAt n)) r b) ∧
      u ∈ M ∧ ZFSet.IsFunc B (X ∩ Pβ) u ∧
      (∀ b ∈ B, ZFSet.pair b (ZFSet.zfRestrict (ZFSet.zfApp u b) (βAt n)) ∈ csLe F (βAt n))
  have hStepCall : ∀ n : ℕ, GoodSt n (ZFSet.zfApp stSeq (n : Ordinal.{u}).toZFSet) →
      LimStepRel M F βSeq dSeq X Pβ leβ (ZFSet.zfApp stSeq (n : Ordinal.{u}).toZFSet)
        (ZFSet.zfApp stSeq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet) := by
    intro n ⟨q, B, u, hstEq, hqP, hqGen, hBM, hBanti, _, hBmax, huM, huFunc, huLe⟩
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hstMem := zfApp_mem_of_isFunc hstSeqFunc hnω
    rw [hstSeqStep n]
    rcases hstepFnSpec _ hstMem _ (pair_zfApp_mem_of_isFunc hstepFnFunc hstMem) with
      hrel | ⟨hno, _⟩
    · exact hrel
    · exact (hno (hstEq.symm ▸ limStep_exists hM hFM hκOrd hF hPos hQOrd hβA hXM hβX hCl hIH
        hdSeqFunc hβSeqFunc hβStep hβMono n hqP hqGen hBM hBanti hBmax huM huFunc huLe)).elim
  have hGoodAt : ∀ n : ℕ, GoodSt n (ZFSet.zfApp stSeq (n : Ordinal.{u}).toZFSet) ∧
      LimStepRel M F βSeq dSeq X Pβ leβ
        (ZFSet.zfApp stSeq (n : Ordinal.{u}).toZFSet)
        (ZFSet.zfApp stSeq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet) := by
    have hGood : ∀ n : ℕ, GoodSt n (ZFSet.zfApp stSeq (n : Ordinal.{u}).toZFSet) := by
      intro n
      induction n with
      | zero =>
        have hαPos := (hPos α hαA).1
        have hβ0' : βAt 0 = α := by rw [← hβ0]; simp [βAt]
        refine ⟨q₀, B₀, u₀, by rw [Nat.cast_zero, hstSeq0], hβ0'.symm ▸ hq₀P,
          hβ0'.symm ▸ hq₀Gen, hB₀M, ?_, ?_, ?_, hu₀M, ?_, ?_⟩
        · rw [hβ0']
          exact isModelAntichain_iff.mpr ⟨fun _ h ↦ (ZFSet.mem_singleton.mp h) ▸ hq₀P,
            fun b₁ h1 b₂ h2 hne _ ↦ hne ((ZFSet.mem_singleton.mp h1).trans
              (ZFSet.mem_singleton.mp h2).symm)⟩
        · intro b hb; rw [hβ0', ZFSet.mem_singleton.mp hb]; exact hαPos.2.2.1 q₀ hq₀P
        · intro r hr hrq; rw [hβ0'] at hr hrq ⊢
          exact ⟨q₀, ZFSet.mem_singleton.mpr rfl, hr, hq₀P, r, hr, hαPos.2.2.1 r hr, hrq⟩
        · refine ⟨fun _ h ↦ (ZFSet.mem_singleton.mp h) ▸
            ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_inter.mpr ⟨hpX, hpP⟩⟩,
            fun b hb ↦ ⟨p, (ZFSet.mem_singleton.mp hb).symm ▸ ZFSet.mem_singleton.mpr rfl,
              fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩
        · intro b hb; rw [hβ0', ZFSet.mem_singleton.mp hb]
          have hpU : ZFSet.zfApp u₀ q₀ = p := ZFSet.zfApp_eq_of_pair_mem
            ⟨fun _ h ↦ ⟨q₀, p, ZFSet.mem_singleton.mp h⟩,
             fun _ _ _ h1 h2 ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
               (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm⟩
            (ZFSet.mem_singleton.mpr rfl)
          rw [hpU]; exact hq₀p
      | succ k ih =>
        have hRel := hStepCall k ih
        obtain ⟨q, B, u, hstEq, _⟩ := ih
        obtain ⟨n0, q0, B0, u0, n1, q1, B1, u1, hs0, hs1, _, hn1Eq,
          γ0, γ1, D0, P0, le0, P1, le1, hβ0p, hβ1p, _, ⟨_, _, hst0⟩, ⟨_, _, hst1⟩, hCore⟩ :=
          limStepRel_iff.mp hRel
        obtain ⟨⟨hq1P, _, _, hq1Gen⟩, ⟨hB1anti, hB1q, hB1max⟩, ⟨hu1Func, hu1Prop⟩, _⟩ :=
          limStepCore_iff.mp hCore
        have hn0Eq : n0 = (k : Ordinal.{u}).toZFSet :=
          (ZFSet.pair_injective (hstEq.symm.trans hs0)).1.symm
        have hn1Eq' : n1 = ((k + 1 : ℕ) : Ordinal.{u}).toZFSet := by
          rw [hn1Eq, hn0Eq, ← Ordinal.toZFSet_add_one, ← Nat.cast_succ]
        have hγ1Eq : γ1 = βAt (k + 1) := by
          rw [hn1Eq'] at hβ1p
          exact (ZFSet.zfApp_eq_of_pair_mem hβSeqFunc.isZFPartialFunc hβ1p).symm
        have hP1Eq : P1 = csPoset F (βAt (k + 1)) := by
          rw [← hγ1Eq, csPoset_of_isStageAt hF.1 hst1]
        have hle1Eq : le1 = csLe F (βAt (k + 1)) := by
          rw [← hγ1Eq, csLe_of_isStageAt hF.1 hst1]
        have hst1Mem := zfApp_mem_of_isFunc hstSeqFunc
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (k + 1)))
        have hB1u1M := pfa_pairR_mem htr (pfa_pairR_mem htr
          (hs1 ▸ htr.mem_of_mem hStateM hst1Mem))
        refine ⟨q1, B1, u1, hn1Eq' ▸ hs1, hP1Eq ▸ hq1P, hP1Eq ▸ hle1Eq ▸ hq1Gen,
          pfa_pairL_mem htr hB1u1M, hP1Eq ▸ hle1Eq ▸ hB1anti, hle1Eq ▸ hB1q,
          hP1Eq ▸ hle1Eq ▸ hB1max, pfa_pairR_mem htr hB1u1M, hu1Func, fun b1 hb1 ↦ ?_⟩
        have hpair := pair_zfApp_mem_of_isFunc hu1Func hb1
        have h1 := (hu1Prop b1 hb1 _ (ZFSet.pair_mem_prod.mp (hu1Func.1 hpair)).2 hpair).1
        rwa [hγ1Eq, hle1Eq] at h1
    exact fun n ↦ ⟨hGood n, hStepCall n (hGood n)⟩
  -- Project `qSeq : ω → Pβ`, `qAt`, `BAt`, `uAt`
  let RqProj : ZFSet.{u} → ZFSet.{u} → Prop := fun n q ↦
    ∃ k B u, ZFSet.pair n (ZFSet.pair k (ZFSet.pair q (ZFSet.pair B u))) ∈ stSeq
  have hRqProjDef : ModelDef M 2 fun xs ↦ RqProj (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [RqProj, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨k, B, u, h⟩
        have hstM := pfa_pairR_mem htr (htr.mem_of_mem hstSeqM h)
        have hp1M := pfa_pairR_mem htr hstM
        have hp2M := pfa_pairR_mem htr hp1M
        exact ⟨⟨k, pfa_pairL_mem htr hstM⟩, ⟨B, pfa_pairL_mem htr hp2M⟩,
          ⟨u, pfa_pairR_mem htr hp2M⟩, ⟨_, hp2M⟩, ⟨_, hp1M⟩, ⟨_, hstM⟩, rfl, rfl, rfl, h⟩
      · rintro ⟨k, B, u, p2, p1, st, hp2, hp1, hst, h⟩
        exact ⟨k.1, B.1, u.1, by rw [← hp2, ← hp1, ← hst]; exact h⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![4, 3, 2]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![7, 2, 1]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![5, 1, 0]).and <|
        (mDef_pairMem_const htr ⟨stSeq, hstSeqM⟩ 6 0)
  obtain ⟨qSeq, hqSeqM, hqSeqFunc, hqSeqMem⟩ :=
    exists_func_on_dom hzf hωM hPβM (R := RqProj) hRqProjDef fun n hnω ↦ by
      have hp := pair_zfApp_mem_of_isFunc hstSeqFunc hnω
      obtain ⟨k, _, p1, hp1, hEq1⟩ :=
        ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mp (hstSeqFunc.1 hp)).2
      obtain ⟨q, hqPβ, p2, hp2, hEq2⟩ := ZFSet.mem_prod.mp hp1
      obtain ⟨B, _, u, _, hEq3⟩ := ZFSet.mem_prod.mp hp2
      have hstEq : ZFSet.zfApp stSeq n = ZFSet.pair k (ZFSet.pair q (ZFSet.pair B u)) := by
        rw [hEq1, hEq2, hEq3]
      refine ⟨q, ⟨hqPβ, k, B, u, hstEq ▸ hp⟩, fun q' ⟨_, k', B', u', h'⟩ ↦ ?_⟩
      have h1 := (ZFSet.zfApp_eq_of_pair_mem hstSeqFunc.isZFPartialFunc h').symm.trans hstEq
      exact (ZFSet.pair_injective (ZFSet.pair_injective h1).2).1
  let qAt : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp qSeq (n : Ordinal.{u}).toZFSet
  let BAt : ℕ → ZFSet.{u} := fun n ↦ Classical.choose (hGoodAt n).1.choose_spec
  let uAt : ℕ → ZFSet.{u} := fun n ↦
    Classical.choose (Classical.choose_spec (hGoodAt n).1.choose_spec)
  have hAtSpec : ∀ n : ℕ,
      ZFSet.zfApp stSeq (n : Ordinal.{u}).toZFSet =
        ZFSet.pair (n : Ordinal.{u}).toZFSet (ZFSet.pair (qAt n) (ZFSet.pair (BAt n) (uAt n))) ∧
      qAt n ∈ csPoset F (βAt n) ∧
      IsModelAntichain (csPoset F (βAt n)) (csLe F (βAt n)) (BAt n) ∧
      (∀ b ∈ BAt n, ZFSet.pair b (qAt n) ∈ csLe F (βAt n)) ∧
      (∀ r ∈ csPoset F (βAt n), ZFSet.pair r (qAt n) ∈ csLe F (βAt n) →
        ∃ b ∈ BAt n, IsModelCompat (csPoset F (βAt n)) (csLe F (βAt n)) r b) ∧
      ZFSet.IsFunc (BAt n) (X ∩ Pβ) (uAt n) ∧
      (∀ b ∈ BAt n,
        ZFSet.pair b (ZFSet.zfRestrict (ZFSet.zfApp (uAt n) b) (βAt n)) ∈ csLe F (βAt n)) := by
    intro n
    have hsp := Classical.choose_spec (Classical.choose_spec (hGoodAt n).1.choose_spec)
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hqPβ : (hGoodAt n).1.choose ∈ Pβ := hF.csPoset_mono hzf hFM hκOrd
      (hβSubA (ZFSet.mem_inter.mp (hβMem n)).2) hβA
      (fun _ hz ↦ hβOrd.isTransitive (βAt n) (ZFSet.mem_inter.mp (hβMem n)).2 hz) hsp.2.1
    have hqEq : qAt n = (hGoodAt n).1.choose :=
      ZFSet.zfApp_eq_of_pair_mem hqSeqFunc.isZFPartialFunc
        ((hqSeqMem _ hnω _ hqPβ).mpr ⟨_, _, _, hsp.1 ▸ pair_zfApp_mem_of_isFunc hstSeqFunc hnω⟩)
    rw [hqEq]
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2⟩
  have hStepUnpack : ∀ n : ℕ,
      ZFSet.zfRestrict (qAt (n + 1)) (βAt n) = qAt n ∧
      (∀ ξ ∈ ZFSet.pfaDm (qAt (n + 1)), ξ ∉ βAt n → ξ ∈ X) ∧
      (∀ b' ∈ BAt (n + 1),
        ZFSet.zfApp (uAt (n + 1)) b' ∈ ZFSet.zfApp dSeq (n : Ordinal.{u}).toZFSet) ∧
      ∃ A ∈ M.powersetM Pβ,
        (∀ r ∈ csPoset F (βAt n), ZFSet.pair r (qAt n) ∈ csLe F (βAt n) →
          ∃ s ∈ A, IsModelCompat (csPoset F (βAt n)) (csLe F (βAt n)) r s) ∧
        ∀ s ∈ A, ∃ b' ∈ BAt (n + 1), ∃ b ∈ BAt n,
          ZFSet.pair s b ∈ csLe F (βAt n) ∧
          ZFSet.pair (ZFSet.zfApp (uAt (n + 1)) b') (ZFSet.zfApp (uAt n) b) ∈ leβ ∧
          ∀ r ∈ csPoset F (βAt (n + 1)), ZFSet.pair r (qAt (n + 1)) ∈ csLe F (βAt (n + 1)) →
            ZFSet.pair (ZFSet.zfRestrict r (βAt n)) s ∈ csLe F (βAt n) →
            ZFSet.pair r b' ∈ csLe F (βAt (n + 1)) := by
    intro n
    obtain ⟨n0, q0, B0, u0, n1, q1, B1, u1, hs0, hs1, _, _, γ0, γ1, D0, P0, le0, P1, le1,
      hβ0p, hβ1p, hD0p, ⟨_, _, hst0⟩, ⟨_, _, hst1⟩, hCore⟩ := limStepRel_iff.mp (hGoodAt n).2
    obtain ⟨⟨_, hq1Res, hq1Dom, _⟩, _, ⟨_, hu1Prop⟩, ⟨A, hAP, _, _, hA3, hA4⟩⟩ :=
      limStepCore_iff.mp hCore
    obtain ⟨hn0, hEq0'⟩ := ZFSet.pair_injective ((hAtSpec n).1.symm.trans hs0)
    obtain ⟨hq0, hEq0''⟩ := ZFSet.pair_injective hEq0'
    obtain ⟨hB0, hu0⟩ := ZFSet.pair_injective hEq0''
    obtain ⟨hn1, hEq1'⟩ := ZFSet.pair_injective ((hAtSpec (n + 1)).1.symm.trans hs1)
    obtain ⟨hq1, hEq1''⟩ := ZFSet.pair_injective hEq1'
    obtain ⟨hB1, hu1⟩ := ZFSet.pair_injective hEq1''
    have hγ0 : γ0 = βAt n :=
      (ZFSet.zfApp_eq_of_pair_mem hβSeqFunc.isZFPartialFunc (hn0 ▸ hβ0p)).symm
    have hγ1 : γ1 = βAt (n + 1) :=
      (ZFSet.zfApp_eq_of_pair_mem hβSeqFunc.isZFPartialFunc (hn1 ▸ hβ1p)).symm
    have hD0 : D0 = ZFSet.zfApp dSeq (n : Ordinal.{u}).toZFSet :=
      (ZFSet.zfApp_eq_of_pair_mem hdSeqFunc.isZFPartialFunc (hn0 ▸ hD0p)).symm
    have hP0 : P0 = csPoset F (βAt n) := hγ0 ▸ (csPoset_of_isStageAt hF.1 hst0).symm
    have hle0 : le0 = csLe F (βAt n) := hγ0 ▸ (csLe_of_isStageAt hF.1 hst0).symm
    have hP1 : P1 = csPoset F (βAt (n + 1)) := hγ1 ▸ (csPoset_of_isStageAt hF.1 hst1).symm
    have hle1 : le1 = csLe F (βAt (n + 1)) := hγ1 ▸ (csLe_of_isStageAt hF.1 hst1).symm
    subst hq0 hB0 hu0 hq1 hB1 hu1 hγ0 hγ1 hD0 hP0 hle0 hP1 hle1
    refine ⟨hq1Res, hq1Dom, fun b' hb' ↦ ?_, A, hAP, hA3, fun s hsA ↦ ?_⟩
    · have hp1 := pair_zfApp_mem_of_isFunc (hAtSpec (n + 1)).2.2.2.2.2.1 hb'
      exact (hu1Prop b' hb' _ (ZFSet.pair_mem_prod.mp
        ((hAtSpec (n + 1)).2.2.2.2.2.1.1 hp1)).2 hp1).2
    · obtain ⟨b', hb', b, hb, hsb, hdd, hrr⟩ := hA4 s hsA
      have hp1 := pair_zfApp_mem_of_isFunc (hAtSpec (n + 1)).2.2.2.2.2.1 hb'
      have hp0 := pair_zfApp_mem_of_isFunc (hAtSpec n).2.2.2.2.2.1 hb
      exact ⟨b', hb', b, hb, hsb, hdd _ (ZFSet.pair_mem_prod.mp
        ((hAtSpec (n + 1)).2.2.2.2.2.1.1 hp1)).2 _
        (ZFSet.pair_mem_prod.mp ((hAtSpec n).2.2.2.2.2.1.1 hp0)).2 hp1 hp0, hrr⟩
  -- Build `q := sUnion (pfaRn qSeq) ∈ Pβ` and verify restriction & support
  have hqSubStep : ∀ n : ℕ, qAt n ⊆ qAt (n + 1) := fun n z hz ↦
    (ZFSet.mem_zfRestrict_iff.mp ((hStepUnpack n).1.symm ▸ hz)).1
  have hqMono : ∀ m n : ℕ, m ≤ n → qAt m ⊆ qAt n := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h ↦ h
    | @step k _ ih => exact fun z hz ↦ hqSubStep k (ih hz)
  have hqResMono : ∀ m n : ℕ, m ≤ n → ZFSet.zfRestrict (qAt n) (βAt m) = qAt m := by
    intro m n hmn
    induction hmn with
    | refl =>
      obtain ⟨_, hpf, hdom, _, _⟩ :=
        (hF.mem_csPoset_iff hzf hFM hκOrd (hβSubA (ZFSet.mem_inter.mp (hβMem m)).2)).mp
          (hAtSpec m).2.1
      ext w; rw [ZFSet.mem_zfRestrict_iff]
      exact ⟨fun h ↦ h.1, fun hw ↦ by
        obtain ⟨a, b, rfl⟩ := hpf.1 w hw
        exact ⟨hw, a, hdom (ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩), b, rfl⟩⟩
    | @step k hmk ih =>
      rw [← zfRestrict_zfRestrict (hβMono m k hmk), (hStepUnpack k).1, ih]
  have hqChain : ∀ m ∈ Ordinal.omega0.toZFSet, ∀ n ∈ Ordinal.omega0.toZFSet, m ∈ n →
      ZFSet.zfApp qSeq m ⊆ ZFSet.zfApp qSeq n := fun m hm n hn hmn ↦ by
    obtain ⟨δm, hδm, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
    obtain ⟨δn, hδn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn
    obtain ⟨km, rfl⟩ := Ordinal.lt_omega0.mp hδm
    obtain ⟨kn, rfl⟩ := Ordinal.lt_omega0.mp hδn
    have hlt : km < kn := by exact_mod_cast Ordinal.toZFSet_mem_toZFSet_iff.mp hmn
    exact hqMono km kn hlt.le
  let q := ZFSet.sUnion (ZFSet.pfaRn qSeq)
  have hqPβ : q ∈ Pβ := hF.sUnion_chain_mem_csPoset hM hFM hκOrd hβA hqSeqM hqSeqFunc hqChain
  have hqResAt : ∀ n : ℕ, ZFSet.zfRestrict q (βAt n) = qAt n := fun n ↦ by
    ext w; rw [ZFSet.mem_zfRestrict_iff]
    constructor
    · rintro ⟨hw, a, ha, b, rfl⟩
      obtain ⟨qk, hqkR, hwk⟩ := ZFSet.mem_sUnion.mp hw
      obtain ⟨k, hkq⟩ := ZFSet.pfa_mem_ran_i.mp hqkR
      have hkω := (ZFSet.pair_mem_prod.mp (hqSeqFunc.1 hkq)).1
      obtain ⟨δk, hδk, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
      obtain ⟨nk, rfl⟩ := Ordinal.lt_omega0.mp hδk
      have hqkEq : qk = qAt nk := (ZFSet.zfApp_eq_of_pair_mem hqSeqFunc.isZFPartialFunc hkq).symm
      rw [hqkEq] at hwk
      rcases le_total nk n with hle | hle
      · exact hqMono nk n hle hwk
      · rw [← hqResMono n nk hle, ZFSet.pair_mem_zfRestrict_iff]; exact ⟨hwk, ha⟩
    · intro hw
      have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
      obtain ⟨_, hpf, hdom, _, _⟩ :=
        (hF.mem_csPoset_iff hzf hFM hκOrd (hβSubA (ZFSet.mem_inter.mp (hβMem n)).2)).mp
          (hAtSpec n).2.1
      obtain ⟨a, b, rfl⟩ := hpf.1 w hw
      exact ⟨ZFSet.mem_sUnion.mpr ⟨qAt n, ZFSet.pfa_mem_ran_i.mpr
          ⟨_, pair_zfApp_mem_of_isFunc hqSeqFunc hnω⟩, hw⟩,
        a, hdom (ZFSet.pfa_mem_dom_i.mpr ⟨b, hw⟩), b, rfl⟩
  have hβ0' : βAt 0 = α := by rw [← hβ0]; simp [βAt]
  have hq0Eq : qAt 0 = q₀ := by
    have h0 := (hAtSpec 0).1; rw [Nat.cast_zero, hstSeq0] at h0
    exact (ZFSet.pair_injective (ZFSet.pair_injective h0).2).1.symm
  have hqResα : ZFSet.zfRestrict q α = q₀ := by rw [← hβ0', hqResAt 0, hq0Eq]
  have hqDomX : ∀ ξ ∈ ZFSet.pfaDm q, ξ ∉ α → ξ ∈ X := by
    have hDomN : ∀ n : ℕ, ∀ ξ ∈ ZFSet.pfaDm (qAt n), ξ ∉ α → ξ ∈ X := by
      intro n
      induction n with
      | zero =>
        intro ξ hξ hna; rw [hq0Eq] at hξ
        exact (hna (((hF.mem_csPoset_iff hzf hFM hκOrd hαA).mp hq₀P).2.2.1 hξ)).elim
      | succ k ih =>
        intro ξ hξ hna
        by_cases hξβ : ξ ∈ βAt k
        · obtain ⟨σ, hξσ⟩ := ZFSet.pfa_mem_dom_i.mp hξ
          have hξk : ξ ∈ ZFSet.pfaDm (qAt k) := ZFSet.pfa_mem_dom_i.mpr ⟨σ,
            (hStepUnpack k).1 ▸ ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hξσ, hξβ⟩⟩
          exact ih ξ hξk hna
        · exact (hStepUnpack k).2.1 ξ hξ hξβ
    intro ξ hξ hna
    obtain ⟨σ, hξσ⟩ := ZFSet.pfa_mem_dom_i.mp hξ
    obtain ⟨qk, hqkR, hwk⟩ := ZFSet.mem_sUnion.mp hξσ
    obtain ⟨k, hkq⟩ := ZFSet.pfa_mem_ran_i.mp hqkR
    have hkω := (ZFSet.pair_mem_prod.mp (hqSeqFunc.1 hkq)).1
    obtain ⟨δk, hδk, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkω
    obtain ⟨nk, rfl⟩ := Ordinal.lt_omega0.mp hδk
    have hqkEq : qk = qAt nk := (ZFSet.zfApp_eq_of_pair_mem hqSeqFunc.isZFPartialFunc hkq).symm
    exact hDomN nk ξ (ZFSet.pfa_mem_dom_i.mpr ⟨σ, hqkEq ▸ hwk⟩) hna
  -- Invoke `limit_keyClaim` to deduce `q ≤ p` and `(X, Pβ)`-genericity
  have hKey : ∀ {n : ℕ} {b r : ZFSet.{u}}, b ∈ BAt n → r ∈ Pβ →
      ZFSet.pair r q ∈ leβ → ZFSet.pair (ZFSet.zfRestrict r (βAt n)) b ∈ csLe F (βAt n) →
      ZFSet.pair r (ZFSet.zfApp (uAt n) b) ∈ leβ := fun hbB hrP hrq hrb ↦
    limit_keyClaim hM hFM hκOrd hF hPos hβA hCl hβMem hβMono hβCofinal
      (fun k ↦ ⟨(hAtSpec k).2.1, (hAtSpec k).2.2.1, (hAtSpec k).2.2.2.1,
        (hAtSpec k).2.2.2.2.2.1, (hAtSpec k).2.2.2.2.2.2⟩)
      (fun k ↦ (hStepUnpack k).2.2.2) hqResAt hbB hrP hrq hrb
  have hqp : ZFSet.pair q p ∈ leβ := by
    have h0 := (hAtSpec 0).1; rw [Nat.cast_zero, hstSeq0] at h0
    have hB0Eq : BAt 0 = B₀ :=
      (ZFSet.pair_injective (ZFSet.pair_injective (ZFSet.pair_injective h0).2).2).1.symm
    have hu0Eq : uAt 0 = u₀ :=
      (ZFSet.pair_injective (ZFSet.pair_injective (ZFSet.pair_injective h0).2).2).2.symm
    have hq₀B0 : q₀ ∈ BAt 0 := hB0Eq.symm ▸ ZFSet.mem_singleton.mpr rfl
    have hup : ZFSet.zfApp (uAt 0) q₀ = p := by
      rw [hu0Eq]
      exact ZFSet.zfApp_eq_of_pair_mem
        ⟨fun _ h ↦ ⟨q₀, p, ZFSet.mem_singleton.mp h⟩,
         fun _ _ _ h1 h2 ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
           (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm⟩
        (ZFSet.mem_singleton.mpr rfl)
    have hq0Refl : ZFSet.pair (ZFSet.zfRestrict q (βAt 0)) q₀ ∈ csLe F (βAt 0) := by
      rw [hqResAt 0, hq0Eq, hβ0']; exact (hPos α hαA).1.2.2.1 q₀ hq₀P
    exact hup ▸ hKey hq₀B0 hqPβ (hPβPos.2.2.1 q hqPβ) hq0Refl
  have hqGen : IsModelGenericCond Pβ leβ X q := by
    refine isModelGenericCond_iff.mpr fun D hDX hD r hrP hrq ↦ ?_
    obtain ⟨k, hkD⟩ := hdSeqSurj D hDX hD
    have hDEq : ZFSet.zfApp dSeq (k : Ordinal.{u}).toZFSet = D :=
      ZFSet.zfApp_eq_of_pair_mem hdSeqFunc.isZFPartialFunc hkD
    have hβk1A := hβSubA (ZFSet.mem_inter.mp (hβMem (k + 1))).2
    have hβk1Subβ : βAt (k + 1) ⊆ βS := fun _ hz ↦
      hβOrd.isTransitive (βAt (k + 1)) (ZFSet.mem_inter.mp (hβMem (k + 1))).2 hz
    have hrkP := hF.zfRestrict_mem_csPoset hzf hFM hκOrd hβk1A hβA hrP
    have hrkq : ZFSet.pair (ZFSet.zfRestrict r (βAt (k + 1))) (qAt (k + 1)) ∈
        csLe F (βAt (k + 1)) :=
      hqResAt (k + 1) ▸ hF.zfRestrict_pair_mem_csLe hzf hFM hκOrd hβk1A hβA hrq
    obtain ⟨b, hbB, _, _, t, htP, htr, htb⟩ := (hAtSpec (k + 1)).2.2.2.2.1 _ hrkP hrkq
    let r' := iterPatch t r (βAt (k + 1))
    have hr'P := hF.iterPatch_mem_csPoset hM hFM hκOrd hβk1A hβA hβk1Subβ htP hrP
    have hr'r := hF.iterPatch_pair_mem_csLe hM hFM hκOrd hPos hβk1A hβA hβk1Subβ htP hrP htr
    have hr'q := hPβPos.2.2.2.1 r' hr'P r hrP q hqPβ hr'r hrq
    obtain ⟨_, htpf, htdom, _, _⟩ := (hF.mem_csPoset_iff hzf hFM hκOrd hβk1A).mp htP
    have hr'Res : ZFSet.zfRestrict r' (βAt (k + 1)) = t := zfRestrict_iterPatch_eq htpf htdom
    have hr'u := hKey hbB hr'P hr'q (hr'Res.symm ▸ htb)
    have huMem := (ZFSet.pair_mem_prod.mp ((hAtSpec (k + 1)).2.2.2.2.2.1.1
      (pair_zfApp_mem_of_isFunc (hAtSpec (k + 1)).2.2.2.2.2.1 hbB))).2
    have huD : ZFSet.zfApp (uAt (k + 1)) b ∈ D := hDEq ▸ (hStepUnpack k).2.2.1 b hbB
    exact ⟨ZFSet.zfApp (uAt (k + 1)) b, huD, (ZFSet.mem_inter.mp huMem).1, r', hr'P, hr'r, hr'u⟩
  exact ⟨q, hqPβ, hqResα, hqDomX, hqp, hqGen⟩

end LimitStep

end ZFClass
