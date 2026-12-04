module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.IteratedClosure
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelSuslin

/-!
# Solovay–Tennenbaum Consistency Proof of `MA`, `SH`, and `2^{ℵ₀} = κ`

Completes the proof (under standard Lean axioms) of `ZFClass.solovayTennenbaum_ma_consistency` by
combining the length-`κ` finite-support ccc bookkeeping iteration (`IteratedForcing`),
intermediate-stage factorization and subset absorption (`IteratedFactor`), small ccc subposet
closure (`IteratedClosure`), and the internal implication `MA + ¬ CH → SH` (`ModelSuslin`).

## Main declaration

- `ZFClass.solovayTennenbaum_ma_consistency_proof`: complete proof (under standard Lean axioms) of
  the
  Solovay–Tennenbaum relative consistency theorem.
-/

@[expose] public section

universe u

open Cardinal Order Ordinal

namespace ZFClass

section SolovayTennenbaum

/-- Complete proof (under standard Lean axioms) of the Solovay–Tennenbaum relative consistency
theorem
(`MA`, `SH`, and `(2^{ℵ₀})^{M[G]} = κ`) over any transitive `ZFC` ground model `M` and
`M`-regular cardinal `κ > (ω₁)^M` with `(2^{<κ})^M = κ`. -/
theorem solovayTennenbaum_ma_consistency_proof {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hω1 : M.modelOmegaOne < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) :
    ∃ pSet leSet one : ZFSet.{u},
      M.HasModelCCC pSet leSet one ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        M ⊆ M.genericExtension G ∧
        (M.genericExtension G).IsZFCModel ∧
        (∀ α : Ordinal.{u}, (M.genericExtension G).IsInnerModelCardinal α ↔
          M.IsInnerModelCardinal α) ∧
        (∀ α : Ordinal.{u}, (M.genericExtension G).IsInnerModelRegularCardinal α ↔
          M.IsInnerModelRegularCardinal α) ∧
        (M.genericExtension G).HasModelContinuumEq κ ∧
        (M.genericExtension G).SatisfiesModelMA ∧
        (M.genericExtension G).SatisfiesModelSuslinHypothesis := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hκC : M.IsInnerModelCardinal κ := hreg.2.1
  have hκM : κ.toZFSet ∈ M := hκC.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  have hω01 : Ordinal.omega0 < M.modelOmegaOne := hZF.modelOmegaOne_spec.1
  have hωκ : Ordinal.omega0 < κ := hω01.trans hω1
  have hωCM : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hωM)
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hωκ)
  -- Step 1: Acquire the length-`κ` finite-support ccc bookkeeping iteration in `M`.
  obtain ⟨F, e, leCohen, eC, Φ, P, leP, θ, leName,
      hFM, heM, hleCM, heCM, hΦM,
      heBij, heGodel, hCohenP, heCBij, h00eC, hleCSpec,
      hPoolM, hΦFunc, hΦSurj,
      hStage, hPsub, hPdomRec, hleSub, hProjLe, hleRest, hAmalg,
      hSuccSpec, hCohenStage, hBookStage⟩ :=
    hM.exists_solovayTennenbaum_iteration hω1 hreg hwp
  have hCCCκ : M.HasModelCCC (P κ) (leP κ) ∅ := (hStage κ le_rfl).2.2.2.2.1
  have hPκPos : ZFSet.IsZFForcingPoset (P κ) (leP κ) ∅ := hCCCκ.1
  have hPκM : P κ ∈ M := hCCCκ.2.1
  have hlePκM : leP κ ∈ M := hCCCκ.2.2.1
  refine ⟨P κ, leP κ, ∅, hCCCκ, fun G hG ↦ ?_⟩
  let MG : ZFClass.{u} := M.genericExtension G
  have hMsubG : M ⊆ MG := stSubs_genericExtension hZF h0M hG.2.1
  have hZFCG : MG.IsZFCModel :=
    isZFCModel_genericExtension_of_generic hM hPκPos hPκM hlePκM h0M hG
  have hZFG := hZFCG.isZFModel
  have htrG := hZFG.isTransitiveClass
  have hrudG := hZFG.isRudimentaryClosed
  have hcompG := hZFG.satisfiesComprehension
  have hCardIff : ∀ α : Ordinal.{u},
      MG.IsInnerModelCardinal α ↔ M.IsInnerModelCardinal α :=
    ccc_isInnerModelCardinal_iff hM hCCCκ hG
  have hRegIff : ∀ α : Ordinal.{u},
      MG.IsInnerModelRegularCardinal α ↔ M.IsInnerModelRegularCardinal α :=
    ccc_isInnerModelRegularCardinal_iff hM hCCCκ hG
  have hω1Eq : MG.modelOmegaOne = M.modelOmegaOne := ccc_modelOmegaOne_eq hM hCCCκ hG
  have h0G : (∅ : ZFSet.{u}) ∈ MG := hMsubG h0M
  have h1G : ({∅} : ZFSet.{u}) ∈ MG := hMsubG h1M
  have hωG : Ordinal.omega0.toZFSet ∈ MG := hMsubG hωM
  have hκG : κ.toZFSet ∈ MG := hMsubG hκM
  obtain ⟨gSet, hgSetG, hgSetSpec⟩ := gSet_mem_genericExtension hZF hPκM h0M hG
  -- Step 2: Intermediate generic filters `Gα α = G ∩ P α` and stage-extension monotonicity.
  let U : ZFSet.{u} := M.finPartialFuncsIn κ.toZFSet κ.toZFSet
  have hUM : U ∈ M := hZF.finPartialFuncsIn_mem hκM hκM
  let CntU : ZFSet.{u} := (M.powersetIn U).sep M.IsModelCountable
  let Gα : Ordinal.{u} → Set ZFSet.{u} := fun α ↦ {p | p ∈ G ∧ p ∈ P α}
  have hpf : ∀ α ≤ κ, ∀ p ∈ P α, p.IsPartialFunc := fun α hα p hp ↦
    (mem_finPartialFuncsIn_iff.mp ((hStage α hα).2.1 hp)).2.2.1
  have hfuncId : ∀ α ≤ κ, ∀ p ∈ P α, ZFSet.funcRestrict p α.toZFSet = p := fun α hα p hp ↦
    funcRestrict_eq_self_of_dom_subset (hpf α hα p hp) ((hStage α hα).2.2.2.2.2.2 p hp)
  have hθM : ∀ α ≤ κ, θ α ∈ M := fun α hα ↦
    pair_left_mem htr (pair_right_mem htr (pair_right_mem htr
      (htr.mem_of_mem hFM (hStage α hα).1)))
  have hleNM : ∀ α ≤ κ, leName α ∈ M := fun α hα ↦
    pair_right_mem htr (pair_right_mem htr (pair_right_mem htr
      (htr.mem_of_mem hFM (hStage α hα).1)))
  have hGα : ∀ α ≤ κ, M.IsGenericFilter (P α) (leP α) ∅ (Gα α) := fun α hα ↦
    isGenericFilter_iterRestrict hZF (hZF.stToZFSet_mm_ofle hα hκM) hPκM
      (hStage α hα).2.2.2.2.1.1 (hPsub α κ hα le_rfl) (hleSub α κ hα le_rfl)
      (hProjLe α κ hα le_rfl) (hleRest α κ hα le_rfl) (hfuncId α hα)
      (hAmalg α κ hα le_rfl) hG
  have hZFCα : ∀ α ≤ κ, (M.genericExtension (Gα α)).IsZFCModel := fun α hα ↦
    isZFCModel_genericExtension_of_generic hM (hStage α hα).2.2.2.2.1.1
      (hStage α hα).2.2.2.2.1.2.1 (hStage α hα).2.2.2.2.1.2.2.1 h0M (hGα α hα)
  have hω1α : ∀ α ≤ κ, (M.genericExtension (Gα α)).modelOmegaOne = M.modelOmegaOne :=
    fun α hα ↦ ccc_modelOmegaOne_eq hM (hStage α hα).2.2.2.2.1 (hGα α hα)
  have hExtMono : ∀ α β, α ≤ β → β ≤ κ →
      M.genericExtension (Gα α) ⊆ M.genericExtension (Gα β) := by
    intro α β hαβ hβκ
    have hακ := hαβ.trans hβκ
    have hZFβ := (hZFCα β hβκ).isZFModel
    have hsubβ : M ⊆ M.genericExtension (Gα β) :=
      stSubs_genericExtension hZF h0M (hGα β hβκ).2.1
    obtain ⟨gSetβ, hgβMem, hgβSpec⟩ :=
      gSet_mem_genericExtension hZF (hStage β hβκ).2.2.2.2.1.2.1 h0M (hGα β hβκ)
    let gSetα : ZFSet.{u} := gSetβ.sep fun p ↦ p ∈ P α
    have hgαMem : gSetα ∈ M.genericExtension (Gα β) :=
      (StDef.of_mem_const 0 ⟨P α, hsubβ (hStage α hακ).2.2.2.2.1.2.1⟩).sep_mem
        hZFβ.isTransitiveClass hZFβ.satisfiesComprehension hgβMem
    refine genericExtension_subset_of_gSet_mem hZFβ hsubβ hgαMem fun p ↦ ?_
    rw [ZFSet.mem_sep, hgβSpec]
    exact ⟨fun ⟨⟨hpG, _⟩, hpα⟩ ↦ ⟨hpG, hpα⟩,
      fun ⟨hpG, hpα⟩ ↦ ⟨⟨hpG, hPsub α β hαβ hβκ hpα⟩, hpα⟩⟩
  have hGακEq : Gα κ = G := Set.ext fun p ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hG.1 p h⟩⟩
  have hExtSubG : ∀ α ≤ κ, M.genericExtension (Gα α) ⊆ MG := fun α hα ↦ by
    have h := hExtMono α κ hα le_rfl
    rwa [hGακEq] at h
  -- Stage-`α` factor generic filter helper for `α < κ`.
  have hFactor : ∀ α < κ,
      let Hα : Set ZFSet.{u} :=
        {q | q ∈ θ α ∧ ∃ p ∈ G, p.coordVal α.toZFSet = q}
      (∃ Hset ∈ M.genericExtension (Gα (α + 1)), ∀ q, q ∈ Hset ↔ q ∈ Hα) ∧
      (M.genericExtension (Gα α)).IsGenericFilter (θ α)
        (ZFSet.nameVal (Gα α) (leName α)) ∅ Hα := by
    intro α hακ
    have hα1 : α + 1 ≤ κ := Order.succ_le_of_lt hακ
    have hStα := hStage α hακ.le
    have hStα1 := hStage (α + 1) hα1
    have hSucc := hSuccSpec α hακ
    have hGsub : ∀ p, p ∈ Gα α ↔ p ∈ Gα (α + 1) ∧ p ∈ P α := fun p ↦
      ⟨fun ⟨hpG, hpα⟩ ↦ ⟨⟨hpG, hPsub α (α + 1) (Order.le_succ α) hα1 hpα⟩, hpα⟩,
       fun ⟨⟨hpG, _⟩, hpα⟩ ↦ ⟨hpG, hpα⟩⟩
    have hEqH : {q | q ∈ θ α ∧ ∃ p ∈ Gα (α + 1), p.coordVal α.toZFSet = q} =
        {q | q ∈ θ α ∧ ∃ p ∈ G, p.coordVal α.toZFSet = q} := by
      refine Set.ext fun q ↦ and_congr_right fun _ ↦
        ⟨fun ⟨p, hp, hq⟩ ↦ ⟨p, hp.1, hq⟩, fun ⟨p, hpG, hq⟩ ↦ ?_⟩
      have hpκ : p ∈ P κ := hG.1 p hpG
      obtain ⟨hp1P, hpp1⟩ := hProjLe (α + 1) κ hα1 le_rfl p hpκ
      have hp1G : ZFSet.funcRestrict p (α + 1).toZFSet ∈ G :=
        hG.2.2.1 p hpG _ (hPsub (α + 1) κ hα1 le_rfl hp1P) hpp1
      have hαmem : α.toZFSet ∈ (α + 1).toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ α)
      exact ⟨ZFSet.funcRestrict p (α + 1).toZFSet, ⟨hp1G, hp1P⟩,
        (ZFSet.coordVal_funcRestrict_of_mem (hpf κ le_rfl p hpκ) hαmem).trans hq⟩
    have hFac := isGenericFilter_stageFactor hM (hZF.stToZFSet_mm_ofle hακ.le hκM)
      hStα.2.2.2.2.1.2.1 hStα.2.2.2.2.1.2.2.1 (hθM α hακ.le) (hleNM α hακ.le)
      hStα1.2.2.2.2.1.2.1 hStα1.2.2.2.2.1.2.2.1
      hStα.2.2.2.2.1.1 hStα1.2.2.2.2.1.1 hStα.2.2.2.2.2.1 hStα.2.2.1
      (hPsub α (α + 1) (Order.le_succ α) hα1) (hProjLe α (α + 1) (Order.le_succ α) hα1)
      hSucc.1 hSucc.2.1 hSucc.2.2 (hpf (α + 1) hα1) (hfuncId α hακ.le)
      (hGα α hακ.le) (hGα (α + 1) hα1) hGsub
    simpa only [hEqH] using hFac
  -- Step 3: Prove `(MG).HasModelContinuumEq κ`.
  let Pω : ZFSet.{u} := MG.powersetIn Ordinal.omega0.toZFSet
  have hPωG : Pω ∈ MG := hZFG.powersetIn_mem hωG
  have hPωSpec : ∀ z, z ∈ Pω ↔ z ∈ MG ∧ z ⊆ Ordinal.omega0.toZFSet := fun z ↦ by
    rw [mem_powersetIn_iff, and_comm]
  have hCont : MG.HasModelContinuumEq κ := by
    -- 3a. Lower bound `κ ↪ Pω` in `MG` via the `κ` Cohen reals added along `γ = ∅`.
    let coordRel : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a q p ↦
      ZFSet.pair a q ∈ p ∨ ((¬ ∃ w : MG, ZFSet.pair a w.1 ∈ p) ∧ q = ∅)
    have hCoordIff : ∀ {p : ZFSet.{u}} (hpG : p ∈ G) (a q : ZFSet.{u}),
        coordRel a q p ↔ p.coordVal a = q := fun {p} hpG a q ↦ by
      have hpM : p ∈ MG := htrG.mem_of_mem hgSetG ((hgSetSpec p).mpr hpG)
      rw [ZFSet.coordVal_eq_iff (hpf κ le_rfl p (hG.1 p hpG))]
      refine or_congr_right (and_congr_left fun _ ↦ not_congr ?_)
      rw [ZFSet.mem_dom_iff]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, hw⟩,
        fun ⟨w, hw⟩ ↦ ⟨⟨w, pair_right_mem htrG (htrG.mem_of_mem hpM hw)⟩, hw⟩⟩
    let fLow : ZFSet.{u} := (κ.toZFSet.prod Pω).sep fun z ↦
      ∃ β r α : MG, z = ZFSet.pair β.1 r.1 ∧
        ZFSet.pair α.1 (ZFSet.pair β.1 ∅) ∈ e ∧
        ∀ n : MG, n.1 ∈ r.1 ↔
          n.1 ∈ Ordinal.omega0.toZFSet ∧
          ∃ q f p : MG, ZFSet.pair f.1 q.1 ∈ eC ∧
            ZFSet.pair n.1 ({∅} : ZFSet.{u}) ∈ f.1 ∧
            p.1 ∈ gSet ∧ coordRel α.1 q.1 p.1
    have hfLowG : fLow ∈ MG := by
      have hCoordDef : MG.StDef 3
          (fun ys ↦ coordRel (ys 0).1 (ys 1).1 (ys 2).1) :=
        (((isDef_pairMem htrG).relabel ![0, 1, 2]).or <|
          ((StDef.ex ((isDef_pairMem htrG).relabel ![1, 0, 3])).not).and
            (StDef.of_const_eq 1 ⟨∅, h0G⟩)).congr fun ys ↦ by
          simp only [coordRel, Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]
      have hMemReal : MG.StDef 2 (fun ys ↦ (ys 0).1 ∈ Ordinal.omega0.toZFSet ∧
          ∃ q f p : MG, ZFSet.pair f.1 q.1 ∈ eC ∧
            ZFSet.pair (ys 0).1 ({∅} : ZFSet.{u}) ∈ f.1 ∧
            p.1 ∈ gSet ∧ coordRel (ys 1).1 q.1 p.1) :=
        -- Under ∃ q f p u1: 0:u1, 1:p, 2:f, 3:q, 4:n, 5:α
        ((StDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωG⟩).and <|
          StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
            (StDef.of_const_eq 0 ⟨{∅}, h1G⟩).and <|
            (stDef_pairMem_const htrG ⟨eC, hMsubG heCM⟩ 2 3).and <|
            ((isDef_pairMem htrG).relabel ![4, 0, 2]).and <|
            (StDef.of_mem_const 1 ⟨gSet, hgSetG⟩).and <|
            (hCoordDef.relabel ![5, 3, 1])).congr fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨q, f, p, h1, h2, h3, h4⟩ ↦ ⟨q, f, p, ⟨{∅}, h1G⟩, rfl, h1, h2, h3, h4⟩,
             fun ⟨q, f, p, u1, hu1, h1, h2, h3, h4⟩ ↦ ⟨q, f, p, h1, hu1 ▸ h2, h3, h4⟩⟩
      -- Under ∃ β r α b0 u0: 0:u0, 1:b0, 2:α, 3:r, 4:β, 5:z
      -- Under ∀ n:           0:n, 1:u0, 2:b0, 3:α, 4:r, 5:β, 6:z
      have hDef : MG.StDef 1 (fun xs ↦ ∃ β r α : MG, (xs 0).1 = ZFSet.pair β.1 r.1 ∧
          ZFSet.pair α.1 (ZFSet.pair β.1 ∅) ∈ e ∧
          ∀ n : MG, n.1 ∈ r.1 ↔
            n.1 ∈ Ordinal.omega0.toZFSet ∧
            ∃ q f p : MG, ZFSet.pair f.1 q.1 ∈ eC ∧
              ZFSet.pair n.1 ({∅} : ZFSet.{u}) ∈ f.1 ∧
              p.1 ∈ gSet ∧ coordRel α.1 q.1 p.1) :=
        (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          (StDef.of_const_eq 0 ⟨∅, h0G⟩).and <|
          ((isDef_isPair htrG).relabel ![4, 0, 1]).and <|
          ((isDef_isPair htrG).relabel ![4, 3, 5]).and <|
          (stDef_pairMem_const htrG ⟨e, hMsubG heM⟩ 2 1).and <|
          StDef.all ((StDef.of_mem 0 4).iff (hMemReal.relabel ![0, 3]))).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          exact ⟨fun ⟨β, r, α, hz, heα, hall⟩ ↦
              ⟨β, r, α, ⟨_, hrudG.pair_mem β.2 h0G⟩, ⟨∅, h0G⟩, rfl, rfl, hz, heα, hall⟩,
            fun ⟨β, r, α, b0, u0, hu0, hb0, hz, heα, hall⟩ ↦
              ⟨β, r, α, hz, by rw [hb0, hu0] at heα; exact heα, hall⟩⟩
      exact hDef.sep_mem htrG hcompG (hrudG.prod_mem hκG hPωG)
    have hCohenRealSpec : ∀ (β α : Ordinal.{u}) (hακ : α < κ),
        ZFSet.pair α.toZFSet (ZFSet.pair β.toZFSet ∅) ∈ e →
        ∃ r ∈ Pω,
          r ∈ M.genericExtension (Gα (α + 1)) ∧
          r ∉ M.genericExtension (Gα α) ∧
          ∀ n : MG, n.1 ∈ r ↔
            n.1 ∈ Ordinal.omega0.toZFSet ∧
            ∃ q f p : MG, ZFSet.pair f.1 q.1 ∈ eC ∧
              ZFSet.pair n.1 ({∅} : ZFSet.{u}) ∈ f.1 ∧
              p.1 ∈ gSet ∧ coordRel α.toZFSet q.1 p.1 := by
      intro β α hακ heα
      have hα1 : α + 1 ≤ κ := Order.succ_le_of_lt hακ
      obtain ⟨hθα, hleNα⟩ := hCohenStage α hακ β heα
      obtain ⟨⟨Hset, hHsetMem, hHsetSpec⟩, hHGen⟩ := hFactor α hακ
      rw [hθα] at hHsetSpec
      rw [hθα, hleNα, ZFSet.nameVal_checkName (hGα α hακ.le).2.1] at hHGen
      let r : ZFSet.{u} := cohenRealSet eC Hset
      have hZFα1 := (hZFCα (α + 1) hα1).isZFModel
      have hsubα1 : M ⊆ M.genericExtension (Gα (α + 1)) :=
        stSubs_genericExtension hZF h0M (hGα (α + 1) hα1).2.1
      have hrMα1 : r ∈ M.genericExtension (Gα (α + 1)) :=
        hZFα1.cohenRealSet_mem (hsubα1 heCM) hHsetMem
      have hrNotα : r ∉ M.genericExtension (Gα α) :=
        (cohenRealSet_notMem_of_isGenericFilter hM (hZFCα α hακ.le).isZFModel
          (stSubs_genericExtension hZF h0M (hGα α hακ.le).2.1) heCM heCBij hleCSpec
          hHGen hHsetSpec).2
      have hrPω : r ∈ Pω := (hPωSpec r).mpr ⟨hExtSubG (α + 1) hα1 hrMα1, ZFSet.sep_subset⟩
      refine ⟨r, hrPω, hrMα1, hrNotα, fun n ↦ ?_⟩
      change n.1 ∈ cohenRealSet eC Hset ↔ _
      rw [mem_cohenRealSet_iff]
      refine and_congr_right fun _ ↦ ⟨fun ⟨q, hqH, f, hfq, hnf⟩ ↦ ?_,
        fun ⟨q, f, p, hfq, hnf, hpg, hcr⟩ ↦ ?_⟩
      · obtain ⟨_, p, hpG, hcv⟩ := (hHsetSpec q).mp hqH
        have hqω := (ZFSet.pair_mem_prod.mp (heCBij.1.1 hfq)).2
        have hfG := pair_left_mem htrG (htrG.mem_of_mem (hMsubG heCM) hfq)
        exact ⟨⟨q, htrG.mem_of_mem hωG hqω⟩, ⟨f, hfG⟩,
          ⟨p, htrG.mem_of_mem hgSetG ((hgSetSpec p).mpr hpG)⟩,
          hfq, hnf, (hgSetSpec p).mpr hpG, (hCoordIff hpG _ _).mpr hcv⟩
      · have hpG : p.1 ∈ G := (hgSetSpec p.1).mp hpg
        have hqω : q.1 ∈ Ordinal.omega0.toZFSet := (ZFSet.pair_mem_prod.mp (heCBij.1.1 hfq)).2
        exact ⟨q.1, (hHsetSpec q.1).mpr ⟨hqω, p.1, hpG, (hCoordIff hpG _ _).mp hcr⟩,
          f.1, hfq, hnf⟩
    have hfLowInj : ZFSet.IsZFInjection κ.toZFSet Pω fLow := by
      refine ⟨⟨ZFSet.sep_subset, fun βz hβz ↦ ?_⟩, fun β₁ hβ₁ β₂ hβ₂ r h1 h2 ↦ ?_⟩
      · obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβz
        obtain ⟨αz, hαzκ, heαz⟩ := heBij.2.2 (ZFSet.pair β.toZFSet ∅)
          (ZFSet.pair_mem_prod.mpr ⟨hβz, h0κ⟩)
        obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hαzκ
        obtain ⟨r, hrPω, _, _, hrSpec⟩ := hCohenRealSpec β α hακ heαz
        refine ⟨r, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hβz, hrPω⟩,
            ⟨β.toZFSet, htrG.mem_of_mem hκG hβz⟩,
            ⟨r, htrG.mem_of_mem hPωG hrPω⟩,
            ⟨α.toZFSet, htrG.mem_of_mem hκG hαzκ⟩, rfl, heαz, hrSpec⟩,
          fun r' hr' ↦ ?_⟩
        obtain ⟨hr'p, β', r'', α', hEq, heα', hall'⟩ := ZFSet.mem_sep.mp hr'
        obtain ⟨hβEq, hrEq⟩ := ZFSet.pair_injective hEq
        have hα'κ := (ZFSet.pair_mem_prod.mp (heBij.1.1 heα')).1
        have hαEq : α'.1 = α.toZFSet :=
          heBij.2.1 α'.1 hα'κ α.toZFSet hαzκ (ZFSet.pair β.toZFSet ∅)
            (hβEq ▸ heα') heαz
        have hr'G := (hPωSpec r').mp (ZFSet.pair_mem_prod.mp hr'p).2 |>.1
        have hrG := (hPωSpec r).mp hrPω |>.1
        refine ZFSet.ext fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
        · have hnG := htrG.mem_of_mem hr'G hn
          exact (hrSpec ⟨n, hnG⟩).mpr (hαEq ▸ (hall' ⟨n, hnG⟩).mp (hrEq ▸ hn))
        · have hnG := htrG.mem_of_mem hrG hn
          exact hrEq.symm ▸ (hall' ⟨n, hnG⟩).mpr (hαEq.symm ▸ (hrSpec ⟨n, hnG⟩).mp hn)
      · obtain ⟨_, β₁', r₁', α₁', hEq1, he1, hall1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, β₂', r₂', α₂', hEq2, he2, hall2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨hβ1Eq, hr1Eq⟩ := ZFSet.pair_injective hEq1
        obtain ⟨hβ2Eq, hr2Eq⟩ := ZFSet.pair_injective hEq2
        obtain ⟨β₁o, hβ₁κ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ₁
        obtain ⟨β₂o, hβ₂κ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ₂
        obtain ⟨α₁, hα₁κ, hα₁Eq⟩ := Ordinal.mem_toZFSet_iff.mp
          (ZFSet.pair_mem_prod.mp (heBij.1.1 he1)).1
        obtain ⟨α₂, hα₂κ, hα₂Eq⟩ := Ordinal.mem_toZFSet_iff.mp
          (ZFSet.pair_mem_prod.mp (heBij.1.1 he2)).1
        have he1' : ZFSet.pair α₁.toZFSet (ZFSet.pair β₁o.toZFSet ∅) ∈ e :=
          hα₁Eq ▸ hβ1Eq ▸ he1
        have he2' : ZFSet.pair α₂.toZFSet (ZFSet.pair β₂o.toZFSet ∅) ∈ e :=
          hα₂Eq ▸ hβ2Eq ▸ he2
        obtain ⟨r₁, hr₁Pω, hr₁M1, hr₁N1, hr₁Spec⟩ := hCohenRealSpec β₁o α₁ hα₁κ he1'
        obtain ⟨r₂, hr₂Pω, hr₂M2, hr₂N2, hr₂Spec⟩ := hCohenRealSpec β₂o α₂ hα₂κ he2'
        have hrG := (hPωSpec r).mp (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h1).1).2 |>.1
        have hrEq1 : r = r₁ := ZFSet.ext fun n ↦
          ⟨fun hn ↦ (hr₁Spec ⟨n, htrG.mem_of_mem hrG hn⟩).mpr
              (hα₁Eq.symm ▸ (hall1 ⟨n, htrG.mem_of_mem hrG hn⟩).mp (hr1Eq ▸ hn)),
           fun hn ↦ hr1Eq.symm ▸ (hall1 ⟨n, htrG.mem_of_mem ((hPωSpec r₁).mp hr₁Pω).1 hn⟩).mpr
              (hα₁Eq ▸ (hr₁Spec ⟨n, htrG.mem_of_mem ((hPωSpec r₁).mp hr₁Pω).1 hn⟩).mp hn)⟩
        have hrEq2 : r = r₂ := ZFSet.ext fun n ↦
          ⟨fun hn ↦ (hr₂Spec ⟨n, htrG.mem_of_mem hrG hn⟩).mpr
              (hα₂Eq.symm ▸ (hall2 ⟨n, htrG.mem_of_mem hrG hn⟩).mp (hr2Eq ▸ hn)),
           fun hn ↦ hr2Eq.symm ▸ (hall2 ⟨n, htrG.mem_of_mem ((hPωSpec r₂).mp hr₂Pω).1 hn⟩).mpr
              (hα₂Eq ▸ (hr₂Spec ⟨n, htrG.mem_of_mem ((hPωSpec r₂).mp hr₂Pω).1 hn⟩).mp hn)⟩
        have hαEq : α₁ = α₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hr₂N2 (hrEq2 ▸ hrEq1.symm ▸
              hExtMono (α₁ + 1) α₂ (Order.succ_le_of_lt hlt) hα₂κ.le hr₁M1)
          · exact hr₁N1 (hrEq1 ▸ hrEq2.symm ▸
              hExtMono (α₂ + 1) α₁ (Order.succ_le_of_lt hgt) hα₁κ.le hr₂M2)
        subst hαEq
        have hpEq := (heBij.1.2 α₁.toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₁κ)).unique he1' he2'
        exact (ZFSet.pair_injective hpEq).1
    -- 3b. Upper bound `Pω ↪ κ` in `MG` via nice-name coding in `M.funcSpaceIn ω CntU`.
    obtain ⟨jU, hjUM, hjUInj⟩ := hZF.finPartialFuncsIn_inj hωκ.le hκC
    obtain ⟨hCntUM, ιCnt, hιCntM, hιCntInj⟩ :=
      hM.countableSubsets_inj_of_hasModelWeakPowerEq hωκ hreg hwp hUM hjUM hjUInj
    let Code : ZFSet.{u} := M.funcSpaceIn Ordinal.omega0.toZFSet CntU
    have hCodeM : Code ∈ M := hZF.funcSpaceIn_mem hωM hCntUM
    obtain ⟨ιPost, hιPostM, hιPostInj⟩ :=
      hZF.exists_funcSpaceIn_postcomp_inj hωM hCntUM hκM hιCntM hιCntInj
    obtain ⟨ιPow, hιPowM, hιPowInj⟩ :=
      hM.funcSpaceIn_inj_of_hasModelWeakPowerEq hωκ hreg hwp hωκ
    let ιCode : ZFSet.{u} :=
      ZFSet.funcComp Code κ.toZFSet ιPost ιPow
    have hιCodeM : ιCode ∈ M :=
      hZF.funcComp_mem hCodeM (hZF.funcSpaceIn_mem hωM hκM) hκM hιPostM hιPowM hιPostInj.1.1
    have hιCodeInj : ZFSet.IsZFInjection Code κ.toZFSet ιCode :=
      ZFSet.isZFInjection_funcComp hιPostInj hιPowInj
    let Rcode : ZFSet.{u} := (Pω.prod Code).sep fun z ↦
      ∃ Y g : MG, z = ZFSet.pair Y.1 g.1 ∧
        ∀ n : MG, n.1 ∈ Y.1 ↔
          n.1 ∈ Ordinal.omega0.toZFSet ∧
          ∃ A p : MG, ZFSet.pair n.1 A.1 ∈ g.1 ∧ p.1 ∈ A.1 ∧ p.1 ∈ gSet
    have hRcodeG : Rcode ∈ MG := by
      -- Under ∃ Y g:   0:g, 1:Y, 2:z
      -- Under ∀ n:     0:n, 1:g, 2:Y, 3:z
      -- Under ∃ A p:   0:p, 1:A, 2:n, 3:g, 4:Y, 5:z
      have hDef : MG.StDef 1 (fun xs ↦ ∃ Y g : MG, (xs 0).1 = ZFSet.pair Y.1 g.1 ∧
          ∀ n : MG, n.1 ∈ Y.1 ↔
            n.1 ∈ Ordinal.omega0.toZFSet ∧
            ∃ A p : MG, ZFSet.pair n.1 A.1 ∈ g.1 ∧ p.1 ∈ A.1 ∧ p.1 ∈ gSet) :=
        (StDef.ex <| StDef.ex <| ((isDef_isPair htrG).relabel ![1, 0, 2]).and <|
          StDef.all <| (StDef.of_mem 0 2).iff <|
            (StDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωG⟩).and <|
            StDef.ex <| StDef.ex <|
              ((isDef_pairMem htrG).relabel ![2, 1, 3]).and <|
              (StDef.of_mem 0 1).and <|
              StDef.of_mem_const 0 ⟨gSet, hgSetG⟩).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
      exact hDef.sep_mem htrG hcompG (hrudG.prod_mem hPωG (hMsubG hCodeM))
    obtain ⟨ch, hchG, hchFunc, hchSub⟩ :=
      hZFCG.exists_choice_func hPωG (hMsubG hCodeM) hRcodeG fun Y hY ↦ by
        obtain ⟨hYG, hYsub⟩ := (hPωSpec Y).mp hY
        obtain ⟨_, _, g, hgCode, _, hYchar, _⟩ := exists_stage_absorb_subset hM hω1 hreg
          (hStage κ le_rfl).2.1 (hStage κ le_rfl).2.2.2.2.2.2 hCCCκ
          (fun β hβ ↦ hPdomRec β κ hβ le_rfl)
          (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.2.1)
          (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.2.2.1)
          (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.1) hG hGα
          hωM hωκ (hZF.funcId_mem hωM) (ZFSet.isZFBijection_funcId _).isZFInjection hYG hYsub
        have hgM : g ∈ M := (mem_funcSpaceIn_iff.mp hgCode).1
        refine ⟨g, hgCode, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hY, hgCode⟩,
          ⟨Y, hYG⟩, ⟨g, hMsubG hgM⟩, rfl, fun n ↦ ?_⟩⟩
        rw [hYchar n.1]
        refine and_congr_right fun _ ↦
          ⟨fun ⟨A, hnA, p, hpA, hpG⟩ ↦ ?_,
           fun ⟨A, p, hnA, hpA, hpg⟩ ↦ ⟨A.1, hnA, p.1, hpA, (hgSetSpec p.1).mp hpg⟩⟩
        have hAM := pair_right_mem htr (htr.mem_of_mem hgM hnA)
        exact ⟨⟨A, hMsubG hAM⟩, ⟨p, hMsubG (htr.mem_of_mem hAM hpA)⟩,
          hnA, hpA, (hgSetSpec p).mpr hpG⟩
    have hchInj : ZFSet.IsZFInjection Pω Code ch := by
      refine ⟨hchFunc, fun Y₁ hY₁ Y₂ hY₂ g h1 h2 ↦ ?_⟩
      obtain ⟨_, Y₁', g₁', hEq1, hall1⟩ := ZFSet.mem_sep.mp (hchSub _ _ h1)
      obtain ⟨_, Y₂', g₂', hEq2, hall2⟩ := ZFSet.mem_sep.mp (hchSub _ _ h2)
      obtain ⟨hY1Eq, hg1Eq⟩ := ZFSet.pair_injective hEq1
      obtain ⟨hY2Eq, hg2Eq⟩ := ZFSet.pair_injective hEq2
      have hY1G := ((hPωSpec Y₁).mp hY₁).1
      have hY2G := ((hPωSpec Y₂).mp hY₂).1
      refine ZFSet.ext fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
      · have hnG := htrG.mem_of_mem hY1G hn
        exact hY2Eq.symm ▸ (hall2 ⟨n, hnG⟩).mpr
          (hg2Eq.symm ▸ hg1Eq ▸ (hall1 ⟨n, hnG⟩).mp (hY1Eq ▸ hn))
      · have hnG := htrG.mem_of_mem hY2G hn
        exact hY1Eq.symm ▸ (hall1 ⟨n, hnG⟩).mpr
          (hg1Eq.symm ▸ hg2Eq ▸ (hall2 ⟨n, hnG⟩).mp (hY2Eq ▸ hn))
    let fUp : ZFSet.{u} := ZFSet.funcComp Pω κ.toZFSet ch ιCode
    have hfUpG : fUp ∈ MG :=
      hZFG.funcComp_mem hPωG (hMsubG hCodeM) hκG hchG (hMsubG hιCodeM) hchFunc.1
    have hfUpInj : ZFSet.IsZFInjection Pω κ.toZFSet fUp :=
      ZFSet.isZFInjection_funcComp hchInj hιCodeInj
    exact ⟨(hCardIff κ).mpr hκC, Pω, hPωG, hPωSpec,
      hZFCG.cantorBernstein hPωG hκG ⟨fUp, hfUpG, hfUpInj⟩ ⟨fLow, hfLowG, hfLowInj⟩⟩
  -- Step 4: Prove `MG.SatisfiesModelMA`.
  have hMA : MG.SatisfiesModelMA := by
    intro lam hlamCG ⟨p', hp'G, hp'Spec, hnotInj⟩ Q leQ oneQ hQPos hQG hleQG honeQG hQCCC
      𝒟 h𝒟G h𝒟dense ⟨f𝒟, hf𝒟G, hf𝒟Inj⟩
    -- 4a. Deduce `lam < κ` from `(2^{ℵ₀})^{MG} = κ` and `¬ (p' ↪ lam)`.
    have hlamκ : lam < κ := by
      by_contra hge
      have hκle : κ ≤ lam := le_of_not_gt hge
      obtain ⟨_, p, _, hpSpec, _, _, eCont, heContG, heContBij⟩ := hCont
      have hpEq : p' = p := ZFSet.ext fun z ↦ by rw [hp'Spec, hpSpec]
      have hκsub : κ.toZFSet ⊆ lam.toZFSet := fun z hz ↦ by
        obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans_le hκle)
      refine hnotInj ⟨eCont, heContG, ⟨fun z hz ↦ ?_, fun x hx ↦ heContBij.1.2 x (hpEq ▸ hx)⟩,
        fun x₁ hx₁ x₂ hx₂ y h1 h2 ↦ heContBij.2.1 x₁ (hpEq ▸ hx₁) x₂ (hpEq ▸ hx₂) y h1 h2⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (heContBij.1.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hpEq.symm ▸ hx, hκsub hy⟩
    -- 4b. Pass to an isomorphic small `MG`-ccc subposet `(θ₀, le₀, ∅)` with dense code `Dcode`.
    obtain ⟨θ₀, hθ₀CG, hθ₀le, h0θ₀, Qs, le₀, b, Dcode,
        hQsG, hQssub, honeQs, hle₀G, hbG, hDcodeG, hθ₀CCC, hbBij, h0one, hle₀Iff,
        hDcodeSub, hDcodeDense⟩ :=
      hZFCG.exists_small_ccc_subposet hlamCG hQCCC h𝒟G h𝒟dense hf𝒟G hf𝒟Inj
    let μ : Ordinal.{u} := max lam Ordinal.omega0
    have hμκ : μ < κ := max_lt hlamκ hωκ
    have hωμ : Ordinal.omega0 ≤ μ := le_max_right _ _
    have hlamμ : lam ≤ μ := le_max_left _ _
    have hlamCM : M.IsInnerModelCardinal lam := (hCardIff lam).mp hlamCG
    have hμCM : M.IsInnerModelCardinal μ := by
      rcases le_total lam Ordinal.omega0 with h | h
      · simpa only [μ, max_eq_right h] using hωCM
      · simpa only [μ, max_eq_left h] using hlamCM
    have hθ₀κ : θ₀ < κ := hθ₀le.trans_lt hμκ
    have hθ₀M : θ₀.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hθ₀κ.le hκM
    have hlamM : lam.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hlamκ.le hκM
    obtain ⟨j₁, hj₁M, hj₁Inj⟩ := hZF.exists_prod_inj_cardinal hωμ hμCM hθ₀le hθ₀le
    obtain ⟨j₂, hj₂M, hj₂Inj⟩ := hZF.exists_prod_inj_cardinal hωμ hμCM hlamμ hθ₀le
    -- 4c. Absorb `le₀ ⊆ θ₀ × θ₀` and `Dcode ⊆ lam × θ₀` into stages `β₁, β₂ < κ`.
    obtain ⟨β₁, hβ₁κ, g₀, hg₀Code, hg₀In, hle₀Char, hle₀M1⟩ :=
      exists_stage_absorb_subset hM hω1 hreg
        (hStage κ le_rfl).2.1 (hStage κ le_rfl).2.2.2.2.2.2 hCCCκ
        (fun β hβ ↦ hPdomRec β κ hβ le_rfl)
        (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.2.1)
        (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.2.2.1)
        (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.1) hG hGα
        (hrud.prod_mem hθ₀M hθ₀M) hμκ hj₁M hj₁Inj hle₀G hθ₀CCC.1.2.1
    obtain ⟨β₂, hβ₂κ, _, _, _, _, hDcodeM2⟩ :=
      exists_stage_absorb_subset hM hω1 hreg
        (hStage κ le_rfl).2.1 (hStage κ le_rfl).2.2.2.2.2.2 hCCCκ
        (fun β hβ ↦ hPdomRec β κ hβ le_rfl)
        (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.2.1)
        (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.2.2.1)
        (fun β hβ ↦ (hStage β hβ).2.2.2.2.1.1) hG hGα
        (hrud.prod_mem hlamM hθ₀M) hμκ hj₂M hj₂Inj hDcodeG hDcodeSub
    -- 4d. Locate the bookkeeping stage `α ≥ max β₁ β₂` where `(θ₀, g₀)` is forced.
    let β : Ordinal.{u} := max β₁ β₂
    have hβκ : β < κ := max_lt hβ₁κ hβ₂κ
    have hcandMem : ZFSet.pair θ₀.toZFSet g₀ ∈ M.candidatePool κ :=
      mem_candidatePool_iff.mpr
        ⟨θ₀.toZFSet, g₀, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hθ₀κ, h0θ₀, hg₀Code⟩
    obtain ⟨γ, hγκ, hγne, hγΦ⟩ := hΦSurj _ hcandMem
    obtain ⟨γo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγκ
    obtain ⟨αz, hαzκ, heαz⟩ := heBij.2.2 (ZFSet.pair β.toZFSet γo.toZFSet)
      (ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ, hγκ⟩)
    obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hαzκ
    have hβα : β ≤ α := (heGodel α β γo hακ heαz).1
    have hβ₁α : β₁ ≤ α := (le_max_left β₁ β₂).trans hβα
    have hβ₂α : β₂ ≤ α := (le_max_right β₁ β₂).trans hβα
    obtain ⟨hθαEq, hleNαEq⟩ :=
      hBookStage α hακ β.toZFSet γo.toZFSet θ₀.toZFSet g₀ hγne heαz hγΦ
    -- 4e. Show `nameVal (Gα α) (leName α) = le₀` via downward CCC absoluteness + Truth Lemma.
    have hPαPos := (hStage α hακ.le).2.2.2.2.1.1
    have hPαM := (hStage α hακ.le).2.2.2.2.1.2.1
    have hlePαM := (hStage α hακ.le).2.2.2.2.1.2.2.1
    have hsubα : M ⊆ M.genericExtension (Gα α) :=
      stSubs_genericExtension hZF h0M (hGα α hακ.le).2.1
    have hZFα := (hZFCα α hακ.le).isZFModel
    have hg₀M : g₀ ∈ M := (mem_funcSpaceIn_iff.mp hg₀Code).1
    let R : ZFSet.{u} := decodeRelName U ∅ θ₀.toZFSet g₀
    have hRM : R ∈ M := hZF.decodeRelName_mem hUM h0M hθ₀M hg₀M
    let R' : ZFSet.{u} := restrictRelName (P α) ∅ θ₀.toZFSet R
    have hR'M : R' ∈ M := hZF.restrictRelName_mem hPαM h0M hθ₀M hRM
    have hValR' : ZFSet.nameVal (Gα α) R' = le₀ :=
      nameVal_restrictRelName_decodeRelName_eq (hPsub β₁ α hβ₁α hακ.le)
        (hStage α hακ.le).2.1 (hGα α hακ.le).2.1 (fun _ ↦ Iff.rfl) hg₀In hle₀Char
    have hle₀Mα : le₀ ∈ M.genericExtension (Gα α) := hExtMono β₁ α hβ₁α hακ.le hle₀M1
    have hDcodeMα : Dcode ∈ M.genericExtension (Gα α) := hExtMono β₂ α hβ₂α hακ.le hDcodeM2
    have hCCCα : (M.genericExtension (Gα α)).HasModelCCC θ₀.toZFSet le₀ ∅ :=
      hasModelCCC_of_subset_of_modelOmegaOne_eq (hZFCα α hακ.le) hZFCG
        (hExtSubG α hακ.le) ((hω1α α hακ.le).trans hω1Eq.symm)
        (hsubα hθ₀M) hle₀Mα (hsubα h0M) hθ₀CCC
    have hValLeN : ZFSet.nameVal (Gα α) (leName α) = le₀ := by
      let xs : Fin 4 → M :=
        ![⟨ZFSet.checkName ∅ θ₀.toZFSet, hZF.stChckNam_mem h0M hθ₀M⟩,
          ⟨R', hR'M⟩,
          ⟨ZFSet.checkName ∅ ∅, hZF.stChckNam_mem h0M h0M⟩,
          ⟨ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hZF.stChckNam_mem h0M hωM⟩]
      have hReal : cccFormula.Realize Empty.elim
          (fun i ↦ (⟨ZFSet.nameVal (Gα α) (xs i).1,
            ⟨(xs i).1, (xs i).2, rfl⟩⟩ : M.genericExtension (Gα α))) := by
        rw [realize_cccFormula (hZFCα α hακ.le)]
        · simpa only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ZFSet.nameVal_checkName (hGα α hακ.le).2.1, hValR'] using hCCCα
        · simp only [xs, Matrix.cons_val, ZFSet.nameVal_checkName (hGα α hακ.le).2.1]
      obtain ⟨p₀, hp₀Gα, hp₀F⟩ :=
        (forces_truth_iff hZF hPαPos hPαM hlePαM (hGα α hακ.le) Empty.elim cccFormula xs).mp
          hReal
      have hp₀CCC : M.ForcesCCCOn (P α) (leP α) ∅ p₀ θ₀.toZFSet R' :=
        (forcesCCCOn_iff hZF h0M hθ₀M hR'M).mpr hp₀F
      have hp₀Eq := forcesEq_trimLeName_of_forcesCCC hZF hPαPos hPαM h0M hθ₀M hRM hp₀CCC
      have hTrimM : M.trimLeName (P α) (leP α) ∅ θ₀.toZFSet R ∈ M :=
        hZF.trimLeName_mem hPαM hlePαM h0M hθ₀M hRM
      have hEqVal := (forcesEq_truth_iff hZF hPαPos hPαM hlePαM (hGα α hακ.le)
        hTrimM hR'M).mpr ⟨p₀, hp₀Gα, hp₀Eq⟩
      rw [hleNαEq, hEqVal, hValR']
    -- 4f. Push the stage-`α` generic filter `Hα` forward along `b` and close upward in `Q`.
    obtain ⟨⟨Hset, hHsetM1, hHsetSpec⟩, hHGen⟩ := hFactor α hακ
    rw [hθαEq] at hHsetSpec
    rw [hθαEq, hValLeN] at hHGen
    have hHsetG : Hset ∈ MG := hExtSubG (α + 1) (Order.succ_le_of_lt hακ) hHsetM1
    let Fstar : ZFSet.{u} := Q.sep fun r ↦
      ∃ q x : MG, q.1 ∈ Hset ∧ ZFSet.pair q.1 x.1 ∈ b ∧ ZFSet.pair x.1 r ∈ leQ
    have hFstarG : Fstar ∈ MG := by
      -- Under ∃ q x: 0:x, 1:q, 2:r
      have hDef : MG.StDef 1 (fun xs ↦ ∃ q x : MG,
          q.1 ∈ Hset ∧ ZFSet.pair q.1 x.1 ∈ b ∧ ZFSet.pair x.1 (xs 0).1 ∈ leQ) :=
        (StDef.ex <| StDef.ex <|
          (StDef.of_mem_const 1 ⟨Hset, hHsetG⟩).and <|
          (stDef_pairMem_const htrG ⟨b, hbG⟩ 1 0).and <|
          stDef_pairMem_const htrG ⟨leQ, hleQG⟩ 0 2).congr fun xs ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact hDef.sep_mem htrG hcompG hQG
    refine ⟨Fstar, hFstarG, ⟨ZFSet.sep_subset, ?_, ?_, ?_⟩, ?_⟩
    · exact ZFSet.mem_sep.mpr ⟨hQPos.1, ⟨∅, h0G⟩, ⟨oneQ, honeQG⟩,
        (hHsetSpec ∅).mpr hHGen.2.1, h0one, hQPos.2.2.1 oneQ hQPos.1⟩
    · intro r hr s hs hrs
      obtain ⟨hrQ, q, x, hqH, hqx, hxr⟩ := ZFSet.mem_sep.mp hr
      have hxQ : x.1 ∈ Q := hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hqx)).2
      exact ZFSet.mem_sep.mpr ⟨hs, q, x, hqH, hqx,
        hQPos.2.2.2.1 x.1 hxQ r hrQ s hs hxr hrs⟩
    · intro r₁ hr₁ r₂ hr₂
      obtain ⟨hr₁Q, q₁, x₁, hq₁H, hq₁x₁, hx₁r₁⟩ := ZFSet.mem_sep.mp hr₁
      obtain ⟨hr₂Q, q₂, x₂, hq₂H, hq₂x₂, hx₂r₂⟩ := ZFSet.mem_sep.mp hr₂
      obtain ⟨q₃, hq₃H, hq₃1, hq₃2⟩ :=
        hHGen.2.2.2.1 q₁.1 ((hHsetSpec q₁.1).mp hq₁H) q₂.1 ((hHsetSpec q₂.1).mp hq₂H)
      have hq₃θ : q₃ ∈ θ₀.toZFSet := hHGen.1 q₃ hq₃H
      obtain ⟨x₃, hq₃x₃, _⟩ := hbBij.1.2 q₃ hq₃θ
      have hx₃Q : x₃ ∈ Q := hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hq₃x₃)).2
      have hx₁Q : x₁.1 ∈ Q := hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hq₁x₁)).2
      have hx₂Q : x₂.1 ∈ Q := hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hq₂x₂)).2
      have hx₃F : x₃ ∈ Fstar := ZFSet.mem_sep.mpr ⟨hx₃Q,
        ⟨q₃, htrG.mem_of_mem hHsetG ((hHsetSpec q₃).mpr hq₃H)⟩,
        ⟨x₃, htrG.mem_of_mem hQG hx₃Q⟩, (hHsetSpec q₃).mpr hq₃H, hq₃x₃,
        hQPos.2.2.1 x₃ hx₃Q⟩
      exact ⟨x₃, hx₃F,
        hQPos.2.2.2.1 x₃ hx₃Q x₁.1 hx₁Q r₁ hr₁Q
          ((hle₀Iff q₃ q₁.1 x₃ x₁.1 hq₃x₃ hq₁x₁).mp hq₃1) hx₁r₁,
        hQPos.2.2.2.1 x₃ hx₃Q x₂.1 hx₂Q r₂ hr₂Q
          ((hle₀Iff q₃ q₂.1 x₃ x₂.1 hq₃x₃ hq₂x₂).mp hq₃2) hx₂r₂⟩
    · intro D hD
      obtain ⟨ξ, hDξ, _⟩ := hf𝒟Inj.1.2 D hD
      have hξlam : ξ ∈ lam.toZFSet := (ZFSet.pair_mem_prod.mp (hf𝒟Inj.1.1 hDξ)).2
      have hξMα : ξ ∈ M.genericExtension (Gα α) :=
        hsubα (htr.mem_of_mem hlamM hξlam)
      let D₀ : ZFSet.{u} := θ₀.toZFSet.sep fun q ↦ ZFSet.pair ξ q ∈ Dcode
      have hD₀Mα : D₀ ∈ M.genericExtension (Gα α) := by
        have hDef : (M.genericExtension (Gα α)).StDef 1
            (fun xs ↦ ZFSet.pair ξ (xs 0).1 ∈ Dcode) :=
          (StDef.ex <|
            (StDef.of_const_eq 0 ⟨ξ, hξMα⟩).and <|
            stDef_pairMem_const hZFα.isTransitiveClass ⟨Dcode, hDcodeMα⟩ 0 1).congr
            fun xs ↦ by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
              exact ⟨fun h ↦ ⟨⟨ξ, hξMα⟩, rfl, h⟩, fun ⟨u, hu, h⟩ ↦ hu ▸ h⟩
        exact hDef.sep_mem hZFα.isTransitiveClass hZFα.satisfiesComprehension (hsubα hθ₀M)
      obtain ⟨hD₀Dense, hD₀Map⟩ := hDcodeDense D hD ξ hDξ
      obtain ⟨q, hqH, hqD₀⟩ := hHGen.2.2.2.2 D₀ hD₀Mα hD₀Dense.1 hD₀Dense.2
      obtain ⟨hqθ, hξq⟩ := ZFSet.mem_sep.mp hqD₀
      obtain ⟨x, hqx, _⟩ := hbBij.1.2 q hqθ
      have hxQ : x ∈ Q := hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hqx)).2
      exact ⟨x, ZFSet.mem_sep.mpr ⟨hxQ,
          ⟨q, htrG.mem_of_mem hHsetG ((hHsetSpec q).mpr hqH)⟩,
          ⟨x, htrG.mem_of_mem hQG hxQ⟩, (hHsetSpec q).mpr hqH, hqx,
          hQPos.2.2.1 x hxQ⟩,
        hD₀Map q hqθ hξq x hqx⟩
  -- Step 5: Deduce Suslin's Hypothesis from `MA + ¬ CH`.
  have hSH : MG.SatisfiesModelSuslinHypothesis :=
    hZFCG.satisfiesModelSuslinHypothesis_of_ma hCont (hω1Eq.symm ▸ hω1) hMA
  exact ⟨hMsubG, hZFCG, hCardIff, hRegIff, hCont, hMA, hSH⟩

end SolovayTennenbaum

end ZFClass
