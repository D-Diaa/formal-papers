module

public import PaperLib.SetTheory.IteratedProperForcing.ProperClasses

/-!
# Consequences of the Proper Forcing Axiom: `¬ CH`, Continuum Value, and Suslin's Hypothesis

This module proves the internal consequences of `SatisfiesModelPFA` inside any transitive
$\mathrm{ZFC}$ model `M`:

1. **Failure of CH under `PFA`**: `ZFClass.IsZFCModel.not_ch_of_satisfiesModelPFA` applies `PFA`
   to countable Cohen forcing `Add(ω, 1)` to prove `M.modelOmegaOne < M.modelCard (M.powersetM ω)`.
2. **Continuum determination**: `ZFClass.IsZFCModel.hasModelContinuumEq_of_pfa_omegaTwo_le`
   deduces `M.HasModelContinuumEq κ` from `SatisfiesModelPFA`, `HasModelOmegaTwoEq κ`, and the
   upper bound `M.modelCard (M.powersetM ω) ≤ κ`.
3. **Suslin's Hypothesis under `PFA`**: `ZFClass.IsZFCModel.satisfiesModelSuslinHypothesis_of_pfa`
   prunes any candidate Suslin tree `(T, R)` to its uncountable-cone subtree `T'`, forces with
   reversed `T'` (which is `M`-ccc hence `M`-proper), and meets the `ω₁^M`-many level-tail dense
   sets `D_α = T' \ ⋃_{β < α} L_β` to produce an uncountable chain.
-/

@[expose] public section

universe u

namespace ZFClass

section NotCH

/-- **`PFA` implies `¬ CH` (`(ω₁)^M < (2^{ℵ₀})^M`)** inside any transitive ZFC model `M`. -/
theorem IsZFCModel.not_ch_of_satisfiesModelPFA {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hPFA : M.SatisfiesModelPFA) :
    M.modelOmegaOne < M.modelCard (M.powersetM Ordinal.omega0.toZFSet) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hPωM : M.powersetM Ordinal.omega0.toZFSet ∈ M := hzf.powersetM_mem hωM
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  by_contra hle
  have hcardLe : M.modelCard (M.powersetM Ordinal.omega0.toZFSet) ≤ M.modelOmegaOne :=
    le_of_not_gt hle
  -- Construct Cohen forcing `Add(ω, 1)` inside `M`.
  have h0lt2 : (0 : Ordinal.{u}) < 2 := by exact_mod_cast (by decide : 0 < 2)
  have h1lt2 : (1 : Ordinal.{u}) < 2 := by exact_mod_cast (by decide : 1 < 2)
  have h2ltω : (2 : Ordinal.{u}) < Ordinal.omega0 := by
    exact_mod_cast Ordinal.natCast_lt_omega0 2
  have h2M : (2 : Ordinal.{u}).toZFSet ∈ M := hzf.ord_mem_of_lt h2ltω hωM
  have h0M : (0 : Ordinal.{u}).toZFSet ∈ M :=
    hzf.ord_mem_of_lt (h0lt2.trans h2ltω) hωM
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M :=
    hzf.ord_mem_of_lt (h1lt2.trans h2ltω) hωM
  have h02 : (0 : Ordinal.{u}).toZFSet ∈ (2 : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr h0lt2
  have h12 : (1 : Ordinal.{u}).toZFSet ∈ (2 : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr h1lt2
  have h01ne : (0 : Ordinal.{u}).toZFSet ≠ (1 : Ordinal.{u}).toZFSet := fun h ↦ by
    have hEq := Ordinal.toZFSet_injective h
    exact (by exact_mod_cast (by decide : 0 ≠ 1) : (0 : Ordinal.{u}) ≠ 1) hEq
  let P := (M.powersetM (Ordinal.omega0.toZFSet.prod (2 : Ordinal.{u}).toZFSet)).sep fun p ↦
    ZFSet.IsZFPartialFunc p ∧ ZFSet.pfaDm p ∈ Ordinal.omega0.toZFSet
  have hDomωDef : ModelDef M 1 fun xs ↦ ZFSet.pfaDm (xs 0).1 ∈ Ordinal.omega0.toZFSet :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro hd
        refine ⟨⟨ZFSet.pfaDm (xs 0).1, hzf.zfDom_mem (xs 0).2⟩, hd, fun z ↦ ?_⟩
        change z.1 ∈ ZFSet.pfaDm (xs 0).1 ↔ _
        rw [ZFSet.pfa_mem_dom_i]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 hy)⟩, hy⟩,
          fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩⟩
      · rintro ⟨d, hd, hdIff⟩
        have hEq : d.1 = ZFSet.pfaDm (xs 0).1 := ZFSet.ext fun z ↦ by
          rw [ZFSet.pfa_mem_dom_i]
          constructor
          · intro hz
            obtain ⟨y, hy⟩ := (hdIff ⟨z, htr.mem_of_mem d.2 hz⟩).mp hz
            exact ⟨y.1, hy⟩
          · rintro ⟨y, hy⟩
            exact (hdIff ⟨z, pfa_pairL_mem htr (htr.mem_of_mem (xs 0).2 hy)⟩).mpr
              ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 hy)⟩, hy⟩
        exact hEq ▸ hd) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
          ModelDef.ex <| (uDef_pairMem.toModelDef htr).relabel ![1, 0, 3]
  have hPM : P ∈ M := ((uDef_isPartialFunc.toModelDef htr).and hDomωDef).sep_mem
    htr hzf.satisfiesComprehension (hzf.powersetM_mem (hrud.prod_mem hωM h2M))
  let leSet := (P.prod P).sep fun w ↦
    ∃ q ∈ P, ∃ p ∈ P, w = ZFSet.pair q p ∧ p ⊆ q
  have hleM : leSet ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨q, hq, p, hp, hw, hsub⟩ ↦
          ⟨⟨q, htr.mem_of_mem hPM hq⟩, hq, ⟨p, htr.mem_of_mem hPM hp⟩, hp, hw, hsub⟩,
        fun ⟨q, hq, p, hp, hw, hsub⟩ ↦ ⟨q.1, hq, p.1, hp, hw, hsub⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨P, hPM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨P, hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
        ((uDef_sub.toModelDef htr).relabel ![0, 1])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hPM hPM)
  have hpairLe : ∀ q p, ZFSet.pair q p ∈ leSet ↔ q ∈ P ∧ p ∈ P ∧ p ⊆ q := fun q p ↦ by
    simp only [leSet, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hq, hp⟩, q', _, p', _, hEq, hsub⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hq, hp, hsub⟩
    · rintro ⟨hq, hp, hsub⟩
      exact ⟨⟨hq, hp⟩, q, hq, p, hp, rfl, hsub⟩
  have hempP : (∅ : ZFSet.{u}) ∈ P := by
    have h0ω : (0 : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (h0lt2.trans h2ltω)
    have hdom0 : ZFSet.pfaDm (∅ : ZFSet.{u}) = (0 : Ordinal.{u}).toZFSet := by
      ext z; simp [ZFSet.pfa_mem_dom_i]
    exact ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.empty_subset _, hrud.1⟩,
      ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ _ _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      hdom0 ▸ h0ω⟩
  have hPoset : ZFSet.IsZFForcingPoset P leSet ∅ :=
    ⟨hempP, ZFSet.sep_subset,
     fun p hp ↦ (hpairLe p p).mpr ⟨hp, hp, fun _ h ↦ h⟩,
     fun p hp q hq r hr hpq hqr ↦ (hpairLe p r).mpr ⟨hp, hr, fun z hz ↦
       ((hpairLe p q).mp hpq).2.2 (((hpairLe q r).mp hqr).2.2 hz)⟩,
     fun p hp ↦ (hpairLe p ∅).mpr ⟨hp, hempP, ZFSet.empty_subset _⟩⟩
  -- Show `P` is `M`-countable via `P ⊆ finSubsetsM M (ω × 2)`.
  have hPsubFin : P ⊆ finSubsetsM M (Ordinal.omega0.toZFSet.prod (2 : Ordinal.{u}).toZFSet) := by
    intro p hpP
    obtain ⟨hpPow, hpPF, hpDomω⟩ := ZFSet.mem_sep.mp hpP
    obtain ⟨hpSub, hpM⟩ := mem_powersetM_iff.mp hpPow
    obtain ⟨α, hαω, hdomEq⟩ := Ordinal.mem_toZFSet_iff.mp hpDomω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
    have hnM : (n : Ordinal.{u}).toZFSet ∈ M := hzf.ord_mem_of_lt hαω hωM
    let proj := (p.prod (n : Ordinal.{u}).toZFSet).sep fun w ↦
      ∃ a ∈ (n : Ordinal.{u}).toZFSet, ∃ b ∈ (2 : Ordinal.{u}).toZFSet,
        w = ZFSet.pair (ZFSet.pair a b) a
    have hprojM : proj ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨a, ha, b, hb, hw⟩
          exact ⟨⟨a, htr.mem_of_mem hnM ha⟩, ha, ⟨b, htr.mem_of_mem h2M hb⟩, hb,
            ⟨ZFSet.pair a b, hrud.pair_mem (htr.mem_of_mem hnM ha) (htr.mem_of_mem h2M hb)⟩,
            rfl, hw⟩
        · rintro ⟨a, ha, b, hb, ab, hab, hw⟩
          exact ⟨a.1, ha, b.1, hb, hab ▸ hw⟩) <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨(n : Ordinal.{u}).toZFSet, hnM⟩).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨(2 : Ordinal.{u}).toZFSet, h2M⟩).and <|
        ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![2, 1, 0]).and
          ((uDef_isPair.toModelDef htr).relabel ![0, 2, 3])).sep_mem
        htr hzf.satisfiesComprehension (hrud.prod_mem hpM hnM)
    have hprojInj : ZFSet.IsZFInjection p (n : Ordinal.{u}).toZFSet proj := by
      refine ⟨⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩, fun z₁ hz₁ z₂ hz₂ a h1 h2 ↦ ?_⟩
      · obtain ⟨a, b, rfl⟩ := hpPF.1 z hz
        have haN : a ∈ (n : Ordinal.{u}).toZFSet :=
          hdomEq ▸ ZFSet.pfa_mem_dom_i.mpr ⟨b, hz⟩
        have hb2 : b ∈ (2 : Ordinal.{u}).toZFSet := (ZFSet.pair_mem_prod.mp (hpSub hz)).2
        refine ⟨a, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, haN⟩, a, haN, b, hb2, rfl⟩,
          fun a' ha' ↦ ?_⟩
        obtain ⟨_, a'', _, b'', _, hEq⟩ := ZFSet.mem_sep.mp ha'
        obtain ⟨h1', h2'⟩ := ZFSet.pair_injective hEq
        obtain ⟨rfl, _⟩ := ZFSet.pair_injective h1'
        exact h2'
      · obtain ⟨_, a₁, _, b₁, _, hEq1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, a₂, _, b₂, _, hEq2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq2
        rw [hpPF.2 a b₁ b₂ hz₁ hz₂]
    exact mem_finSubsetsM_iff.mpr ⟨hpM, hpSub, n, proj, hprojM, hprojInj⟩
  have hProdCnt : M.IsModelCountable (Ordinal.omega0.toZFSet.prod (2 : Ordinal.{u}).toZFSet) := by
    rw [hM.isModelCountable_iff_modelCard_le_omega0 (hrud.prod_mem hωM h2M)]
    exact hM.modelCard_prod_le hωM h2M le_rfl hM.isInnerModelCardinal_omega0
      (hM.modelCard_toZFSet_le hωM) ((hM.modelCard_toZFSet_le h2M).trans h2ltω.le)
  have hPcnt : M.IsModelCountable P :=
    hM.isModelCountable_subset hPM (hM.isModelCountable_finSubsetsM hProdCnt) hPsubFin
  have hPprop : M.IsModelProper P leSet ∅ :=
    hM.isModelProper_of_isModelCountable hPoset hPM hleM hrud.1 hPcnt
  -- Build the family `𝒟 = {D_A | A ∈ P(ω)^M}` of dense disagreement sets.
  let DOf : ZFSet.{u} → ZFSet.{u} := fun A ↦ P.sep fun p ↦
    ∃ n ∈ Ordinal.omega0.toZFSet,
      (n ∈ A ∧ ZFSet.pair n (0 : Ordinal.{u}).toZFSet ∈ p) ∨
      (n ∉ A ∧ ZFSet.pair n (1 : Ordinal.{u}).toZFSet ∈ p)
  have hDOfBody : ModelDef M 2 fun xs ↦
      ∃ n ∈ Ordinal.omega0.toZFSet,
        (n ∈ (xs 0).1 ∧ ZFSet.pair n (0 : Ordinal.{u}).toZFSet ∈ (xs 1).1) ∨
        (n ∉ (xs 0).1 ∧ ZFSet.pair n (1 : Ordinal.{u}).toZFSet ∈ (xs 1).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨⟨n, htr.mem_of_mem hωM hn⟩, hn, h⟩,
        fun ⟨n, hn, h⟩ ↦ ⟨n.1, hn, h⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        ((ModelDef.of_mem 0 1).and
          ((((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).fix
            ⟨(0 : Ordinal.{u}).toZFSet, h0M⟩).relabel ![0, 2])).or
        ((ModelDef.not (ModelDef.of_mem 0 1)).and
          ((((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).fix
            ⟨(1 : Ordinal.{u}).toZFSet, h1M⟩).relabel ![0, 2]))
  have hDOfMem : ∀ A ∈ M, DOf A ∈ M := fun A hAM ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) (hDOfBody.fix ⟨A, hAM⟩)).sep_mem
      htr hzf.satisfiesComprehension hPM
  let DMap := ((M.powersetM Ordinal.omega0.toZFSet).prod (M.powersetM P)).sep fun w ↦
    ∃ A ∈ M.powersetM Ordinal.omega0.toZFSet, ∃ D ∈ M.powersetM P,
      w = ZFSet.pair A D ∧ D = DOf A
  have hDMapM : DMap ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨A, hA, D, hD, hw, hDeq⟩
        refine ⟨⟨A, htr.mem_of_mem hPωM hA⟩, hA,
          ⟨D, htr.mem_of_mem (hzf.powersetM_mem hPM) hD⟩, hD, hw, fun p ↦ ?_⟩
        change p.1 ∈ D ↔ _
        rw [hDeq, ZFSet.mem_sep]
      · rintro ⟨A, hA, D, hD, hw, hDiff⟩
        refine ⟨A.1, hA, D.1, hD, hw, ZFSet.ext fun p ↦ ?_⟩
        rw [ZFSet.mem_sep]
        constructor
        · intro hpD; exact (hDiff ⟨p, htr.mem_of_mem D.2 hpD⟩).mp hpD
        · rintro ⟨hpP, hbody⟩
          exact (hDiff ⟨p, htr.mem_of_mem hPM hpP⟩).mpr ⟨hpP, hbody⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.powersetM Ordinal.omega0.toZFSet, hPωM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.powersetM P, hzf.powersetM_mem hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨P, hPM⟩).and (hDOfBody.relabel ![2, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hPωM (hzf.powersetM_mem hPM))
  have hDMapFunc : ZFSet.IsFunc (M.powersetM Ordinal.omega0.toZFSet) (M.powersetM P) DMap :=
    ⟨ZFSet.sep_subset, fun A hA ↦ by
      have hAM := (mem_powersetM_iff.mp hA).2
      have hDP : DOf A ∈ M.powersetM P := mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hDOfMem A hAM⟩
      refine ⟨DOf A, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hDP⟩, A, hA, DOf A, hDP, rfl, rfl⟩, fun D' hD' ↦ ?_⟩
      obtain ⟨_, _, _, _, _, hEq, hDeq⟩ := ZFSet.mem_sep.mp hD'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hDeq⟩
  let 𝒟 := ZFSet.pfaRn DMap
  have h𝒟M : 𝒟 ∈ M := hzf.zfRan_mem hDMapM
  have h𝒟Dense : ∀ D ∈ 𝒟, IsModelDenseSubset P leSet D := by
    intro D hD
    obtain ⟨A, hAD⟩ := ZFSet.pfa_mem_ran_i.mp hD
    obtain ⟨_, A', _, _, _, hEq, hDeq⟩ := ZFSet.mem_sep.mp hAD
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    subst hDeq
    refine ⟨ZFSet.sep_subset, fun p hpP ↦ ?_⟩
    obtain ⟨hpPow, hpPF, hpDomω⟩ := ZFSet.mem_sep.mp hpP
    obtain ⟨hpSub, hpM⟩ := mem_powersetM_iff.mp hpPow
    obtain ⟨γ, hγω, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hpDomω
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hγω
    have hmω : (m : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
    have hmNotDom : (m : Ordinal.{u}).toZFSet ∉ ZFSet.pfaDm p := fun hmem ↦
      (not_lt_of_ge (le_refl (m : Ordinal.{u})))
        (Ordinal.toZFSet_mem_toZFSet_iff.mp (hγEq ▸ hmem))
    have hExtend : ∀ b ∈ (2 : Ordinal.{u}).toZFSet,
        let q := insert (ZFSet.pair (m : Ordinal.{u}).toZFSet b) p
        q ∈ P ∧ ZFSet.pair q p ∈ leSet ∧ ZFSet.pair (m : Ordinal.{u}).toZFSet b ∈ q := by
      intro b hb2 q
      have hqM : q ∈ M := hrud.insert_mem
        (hrud.pair_mem (htr.mem_of_mem hωM hmω) (htr.mem_of_mem h2M hb2)) hpM
      have hqSub : q ⊆ Ordinal.omega0.toZFSet.prod (2 : Ordinal.{u}).toZFSet := fun w hw ↦ by
        rcases ZFSet.mem_insert_iff.mp hw with rfl | hwp
        · exact ZFSet.pair_mem_prod.mpr ⟨hmω, hb2⟩
        · exact hpSub hwp
      have hqPF : ZFSet.IsZFPartialFunc q := by
        refine ⟨fun w hw ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
        · rcases ZFSet.mem_insert_iff.mp hw with rfl | hwp
          · exact ⟨_, _, rfl⟩
          · exact hpPF.1 w hwp
        · rcases ZFSet.mem_insert_iff.mp h1 with h1' | h1p <;>
          rcases ZFSet.mem_insert_iff.mp h2 with h2' | h2p
          · exact (ZFSet.pair_injective (h1'.trans h2'.symm)).2
          · exfalso; obtain ⟨rfl, _⟩ := ZFSet.pair_injective h1'
            exact hmNotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b₂, h2p⟩)
          · exfalso; obtain ⟨rfl, _⟩ := ZFSet.pair_injective h2'
            exact hmNotDom (ZFSet.pfa_mem_dom_i.mpr ⟨b₁, h1p⟩)
          · exact hpPF.2 a b₁ b₂ h1p h2p
      have hqDom : ZFSet.pfaDm q = ((m + 1 : ℕ) : Ordinal.{u}).toZFSet := by
        ext z
        simp only [q, ZFSet.pfa_mem_dom_i, ZFSet.mem_insert_iff, Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨v, hpair | hvp⟩
          · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
            exact ⟨(m : Ordinal.{u}), Nat.cast_lt.mpr (Nat.lt_succ_self m), rfl⟩
          · have hzDom : z ∈ (m : Ordinal.{u}).toZFSet :=
              hγEq ▸ ZFSet.pfa_mem_dom_i.mpr ⟨v, hvp⟩
            obtain ⟨δ, hδm, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzDom
            exact ⟨δ, hδm.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)), rfl⟩
        · rintro ⟨δ, hδ, rfl⟩
          have hδ' : δ < (m : Ordinal.{u}) + 1 := by simpa using hδ
          rcases (Order.lt_succ_iff.mp hδ').lt_or_eq with hlt | rfl
          · obtain ⟨v, hvp⟩ := ZFSet.pfa_mem_dom_i.mp
              (hγEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
            exact ⟨v, .inr hvp⟩
          · exact ⟨b, .inl rfl⟩
      have hqP : q ∈ P := ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨hqSub, hqM⟩, hqPF,
        hqDom ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (m + 1))⟩
      exact ⟨hqP, (hpairLe q p).mpr ⟨hqP, hpP, fun w hw ↦ ZFSet.mem_insert_iff.mpr (.inr hw)⟩,
        ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    by_cases hmA : (m : Ordinal.{u}).toZFSet ∈ A
    · obtain ⟨hqP, hqp, hmem⟩ := hExtend (0 : Ordinal.{u}).toZFSet h02
      exact ⟨_, ZFSet.mem_sep.mpr ⟨hqP, _, hmω, .inl ⟨hmA, hmem⟩⟩, hqp⟩
    · obtain ⟨hqP, hqp, hmem⟩ := hExtend (1 : Ordinal.{u}).toZFSet h12
      exact ⟨_, ZFSet.mem_sep.mpr ⟨hqP, _, hmω, .inr ⟨hmA, hmem⟩⟩, hqp⟩
  have h𝒟Card : M.modelCard 𝒟 ≤ M.modelOmegaOne := by
    have hsurj : ∀ D ∈ 𝒟, ∃ A ∈ M.powersetM Ordinal.omega0.toZFSet, ZFSet.pair A D ∈ DMap :=
      fun D hD ↦ by
        obtain ⟨A, hAD⟩ := ZFSet.pfa_mem_ran_i.mp hD
        exact ⟨A, (ZFSet.pair_mem_prod.mp (hDMapFunc.1 hAD)).1, hAD⟩
    have hDMapTo𝒟 : ZFSet.IsFunc (M.powersetM Ordinal.omega0.toZFSet) 𝒟 DMap :=
      ⟨fun w hw ↦ by
        obtain ⟨A, hA, D, _, rfl⟩ := ZFSet.mem_prod.mp (hDMapFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨hA, ZFSet.pfa_mem_ran_i.mpr ⟨A, hw⟩⟩, hDMapFunc.2⟩
    exact (hM.modelCard_le_of_surjection hPωM h𝒟M hDMapM hDMapTo𝒟 hsurj).trans hcardLe
  have h𝒟Inj : ∃ f ∈ M, ZFSet.IsZFInjection 𝒟 M.modelOmegaOne.toZFSet f := by
    rw [← hM.modelCard_le_iff_exists_injection h𝒟M hω1M,
      hM.modelCard_toZFSet_of_isInnerModelCardinal hzf.pfa_omegaOne_spec.2.1]
    exact h𝒟Card
  obtain ⟨G, hGM, hGfilt, hGmeet⟩ :=
    hPFA P leSet ∅ hPoset hPM hleM hrud.1 hPprop 𝒟 h𝒟M h𝒟Dense h𝒟Inj
  -- Form the subset `B ∈ P(ω)^M` read off from `G`, and contradict `G` meeting `DOf B`.
  let B := Ordinal.omega0.toZFSet.sep fun n ↦
    ∃ p ∈ G, ZFSet.pair n (1 : Ordinal.{u}).toZFSet ∈ p
  have hBM : B ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨p, hpG, hmem⟩ ↦ ⟨⟨p, htr.mem_of_mem hGM hpG⟩, hpG, hmem⟩,
        fun ⟨p, hpG, hmem⟩ ↦ ⟨p.1, hpG, hmem⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨G, hGM⟩).and <|
        (((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).fix
          ⟨(1 : Ordinal.{u}).toZFSet, h1M⟩).relabel ![1, 0]).sep_mem
      htr hzf.satisfiesComprehension hωM
  have hBPω : B ∈ M.powersetM Ordinal.omega0.toZFSet :=
    mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hBM⟩
  have hDB𝒟 : DOf B ∈ 𝒟 := ZFSet.pfa_mem_ran_i.mpr
    ⟨B, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hBPω,
      mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hDOfMem B hBM⟩⟩,
      B, hBPω, DOf B, mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hDOfMem B hBM⟩, rfl, rfl⟩⟩
  obtain ⟨p, hpG, hpDB⟩ := hGmeet (DOf B) hDB𝒟
  obtain ⟨_, n, hnω, ⟨hnB, hn0p⟩ | ⟨hnNotB, hn1p⟩⟩ := ZFSet.mem_sep.mp hpDB
  · obtain ⟨_, p', hp'G, hn1p'⟩ := ZFSet.mem_sep.mp hnB
    obtain ⟨r, hrG, hrp, hrp'⟩ := hGfilt.2.2.2 p hpG p' hp'G
    have hrPF := (ZFSet.mem_sep.mp (hGfilt.1 hrG)).2.1
    exact h01ne (hrPF.2 n _ _ (((hpairLe r p).mp hrp).2.2 hn0p)
      (((hpairLe r p').mp hrp').2.2 hn1p'))
  · exact hnNotB (ZFSet.mem_sep.mpr ⟨hnω, p, hpG, hn1p⟩)

/-- From `PFA`, `(ω₂)^M = κ`, and `|P(ω)^M|^M ≤ κ`, conclude `(2^{ℵ₀})^M = κ`. -/
theorem IsZFCModel.hasModelContinuumEq_of_pfa_omegaTwo_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hPFA : M.SatisfiesModelPFA) (hω2 : M.HasModelOmegaTwoEq κ)
    (hle : M.modelCard (M.powersetM Ordinal.omega0.toZFSet) ≤ κ) :
    M.HasModelContinuumEq κ := by
  let hzf := hM.isZFModel
  have hPωM : M.powersetM Ordinal.omega0.toZFSet ∈ M := hzf.powersetM_mem hzf.pfa_omega0_mem
  have hgt : M.modelOmegaOne < M.modelCard (M.powersetM Ordinal.omega0.toZFSet) :=
    hM.not_ch_of_satisfiesModelPFA hPFA
  have hge : κ ≤ M.modelCard (M.powersetM Ordinal.omega0.toZFSet) :=
    hω2.2.2 _ hgt (hM.modelCard_spec hPωM).1
  have heq : M.modelCard (M.powersetM Ordinal.omega0.toZFSet) = κ := le_antisymm hle hge
  refine ⟨hω2.1, M.powersetM Ordinal.omega0.toZFSet, hPωM,
    fun z ↦ by rw [mem_powersetM_iff]; tauto, ?_⟩
  rw [← hM.modelCard_eq_iff_hasModelEquinumerous hPωM hω2.1.1,
    hM.modelCard_toZFSet_of_isInnerModelCardinal hω2.1, heq]

end NotCH

section SuslinHypothesis

/-- **`PFA` implies Suslin's Hypothesis (`SH`)** inside any transitive ZFC model `M`. -/
theorem IsZFCModel.satisfiesModelSuslinHypothesis_of_pfa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hPFA : M.SatisfiesModelPFA) : M.SatisfiesModelSuslinHypothesis := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  intro T R hTM hRM hRsub hRefl hAntisym hTrans hLinPred hWFPred hTunc
  by_contra hNeither
  have hNoChain : ∀ C ∈ M, C ⊆ T →
      (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) → M.IsModelCountable C := by
    intro C hCM hCT hCh
    by_contra hUnc
    exact hNeither (.inl ⟨C, hCM, hCT, hCh, hUnc⟩)
  have hNoAnti : ∀ A ∈ M, A ⊆ T →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) → M.IsModelCountable A := by
    intro A hAM hAT hAnt
    by_contra hUnc
    exact hNeither (.inr ⟨A, hAM, hAT, hAnt, hUnc⟩)
  -- Helper: every element of a subset `S ⊆ T` in `M` lies above an `R`-minimal element of `S`.
  have hExistsMin : ∀ S ∈ M, S ⊆ T → ∀ t ∈ S,
      ∃ m ∈ S, ZFSet.pair m t ∈ R ∧ ∀ s ∈ S, s ≠ m → ZFSet.pair s m ∉ R := by
    intro S hSM hST t htS
    by_cases hmin : ∀ s ∈ S, s ≠ t → ZFSet.pair s t ∉ R
    · exact ⟨t, htS, hRefl t (hST htS), hmin⟩
    · let S' := S.sep fun s ↦ s ≠ t ∧ ZFSet.pair s t ∈ R
      have hS'M : S' ∈ M :=
        ((ModelDef.not (mDef_eq_const 0 ⟨t, htr.mem_of_mem hSM htS⟩)).and
          (((mDef_pairMem_const htr ⟨R, hRM⟩ 1 0).fix
            ⟨t, htr.mem_of_mem hSM htS⟩).relabel ![0])).sep_mem
          htr hzf.satisfiesComprehension hSM
      have hS'ne : ∃ x, x ∈ S' := by
        by_contra hno
        exact hmin fun s hsS hne hst ↦ hno ⟨s, ZFSet.mem_sep.mpr ⟨hsS, hne, hst⟩⟩
      obtain ⟨m, hmS', hmMin⟩ := hWFPred t (hST htS) S' hS'M (fun _ h ↦ hST (ZFSet.sep_subset h))
        (fun x hx ↦ (ZFSet.mem_sep.mp hx).2) hS'ne
      obtain ⟨hmS, hmtNe, hmtR⟩ := ZFSet.mem_sep.mp hmS'
      refine ⟨m, hmS, hmtR, fun s hsS hsm hsmR ↦ ?_⟩
      have hstR : ZFSet.pair s t ∈ R := hTrans s (hST hsS) m (hST hmS) t (hST htS) hsmR hmtR
      have hstNe : s ≠ t := fun hEq ↦ hmtNe (hAntisym m (hST hmS) t (hST htS) hmtR (hEq ▸ hsmR))
      exact hmMin s (ZFSet.mem_sep.mpr ⟨hsS, hstNe, hstR⟩) hsm hsmR
  -- Step 1: Prune `T` to `T' := {t ∈ T | cone(t) is uncountable}`.
  let cone : ZFSet.{u} → ZFSet.{u} := fun t ↦ T.sep fun s ↦ ZFSet.pair t s ∈ R
  have hConeMem : ∀ t ∈ M, cone t ∈ M := fun t htM ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one])
      ((mDef_pairMem_const htr ⟨R, hRM⟩ 0 1).fix ⟨t, htM⟩)).sep_mem
      htr hzf.satisfiesComprehension hTM
  have hConeCntDef : ModelDef M 1 fun xs ↦ M.IsModelCountable (cone (xs 0).1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro hcnt
        refine ⟨⟨cone (xs 0).1, hConeMem (xs 0).1 (xs 0).2⟩, hcnt, fun s ↦ ?_⟩
        change s.1 ∈ cone (xs 0).1 ↔ _
        rw [ZFSet.mem_sep]
      · rintro ⟨K, hKcnt, hKiff⟩
        have hEq : K.1 = cone (xs 0).1 := ZFSet.ext fun s ↦ by
          rw [ZFSet.mem_sep]
          constructor
          · intro hsK; exact (hKiff ⟨s, htr.mem_of_mem K.2 hsK⟩).mp hsK
          · rintro ⟨hsT, hts⟩; exact (hKiff ⟨s, htr.mem_of_mem hTM hsT⟩).mpr ⟨hsT, hts⟩
        exact hEq ▸ hKcnt) <|
      ModelDef.ex <| (uDef_isModelCountable.toModelDef hzf |>.relabel ![0]).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
          (ModelDef.of_mem_const 0 ⟨T, hTM⟩).and (mDef_pairMem_const htr ⟨R, hRM⟩ 2 0)
  let T' := T.sep fun t ↦ ¬ M.IsModelCountable (cone t)
  let B := T.sep fun t ↦ M.IsModelCountable (cone t)
  have hT'M : T' ∈ M := (ModelDef.not hConeCntDef).sep_mem htr hzf.satisfiesComprehension hTM
  have hBM : B ∈ M := hConeCntDef.sep_mem htr hzf.satisfiesComprehension hTM
  let MinB := B.sep fun t ↦ ∀ s ∈ B, s ≠ t → ZFSet.pair s t ∉ R
  have hMinBM : MinB ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h s hs hne hst ↦ h s.1 hs (fun h' ↦ hne (Subtype.ext h')) hst,
        fun h s hs hne hst ↦
          h ⟨s, htr.mem_of_mem hBM hs⟩ hs (fun h' ↦ hne (congrArg Subtype.val h')) hst⟩) <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨B, hBM⟩).imp <|
        (ModelDef.not (ModelDef.of_eq 0 1)).imp
          (ModelDef.not (mDef_pairMem_const htr ⟨R, hRM⟩ 0 1))).sep_mem
      htr hzf.satisfiesComprehension hBM
  have hMinBcnt : M.IsModelCountable MinB :=
    hNoAnti MinB hMinBM (fun _ h ↦ ZFSet.sep_subset (ZFSet.sep_subset h)) fun x hx y hy hne hxy ↦
      (ZFSet.mem_sep.mp hy).2 x (ZFSet.sep_subset hx) hne hxy
  -- Show `B = sUnion {cone m | m ∈ MinB}` is countable.
  let cMap := (MinB.prod (M.powersetM T)).sep fun w ↦
    ∃ m ∈ MinB, ∃ K ∈ M.powersetM T, w = ZFSet.pair m K ∧ K = cone m
  have hcMapM : cMap ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨m, hm, K, hK, hw, hKeq⟩
        refine ⟨⟨m, htr.mem_of_mem hMinBM hm⟩, hm,
          ⟨K, htr.mem_of_mem (hzf.powersetM_mem hTM) hK⟩, hK, hw, fun s ↦ ?_⟩
        change s.1 ∈ K ↔ _
        rw [hKeq, ZFSet.mem_sep]
      · rintro ⟨m, hm, K, hK, hw, hKiff⟩
        refine ⟨m.1, hm, K.1, hK, hw, ZFSet.ext fun s ↦ ?_⟩
        rw [ZFSet.mem_sep]
        constructor
        · intro hsK; exact (hKiff ⟨s, htr.mem_of_mem K.2 hsK⟩).mp hsK
        · rintro ⟨hsT, hms⟩; exact (hKiff ⟨s, htr.mem_of_mem hTM hsT⟩).mpr ⟨hsT, hms⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨MinB, hMinBM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.powersetM T, hzf.powersetM_mem hTM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨T, hTM⟩).and (mDef_pairMem_const htr ⟨R, hRM⟩ 2 0)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hMinBM (hzf.powersetM_mem hTM))
  have hcMapFunc : ZFSet.IsFunc MinB (M.powersetM T) cMap :=
    ⟨ZFSet.sep_subset, fun m hm ↦ by
      have hKP : cone m ∈ M.powersetM T :=
        mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hConeMem m (htr.mem_of_mem hMinBM hm)⟩
      refine ⟨cone m, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hm, hKP⟩, m, hm, cone m, hKP, rfl, rfl⟩, fun K' hK' ↦ ?_⟩
      obtain ⟨_, _, _, _, _, hEq, hKeq⟩ := ZFSet.mem_sep.mp hK'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hKeq⟩
  have hBeq : B = ZFSet.sUnion (ZFSet.pfaRn cMap) := by
    ext t
    simp only [ZFSet.mem_sUnion, ZFSet.pfa_mem_ran_i]
    constructor
    · intro htB
      obtain ⟨m, hmB, hmt, hmMin⟩ := hExistsMin B hBM ZFSet.sep_subset t htB
      have hmMinB : m ∈ MinB := ZFSet.mem_sep.mpr ⟨hmB, hmMin⟩
      have hKP : cone m ∈ M.powersetM T :=
        mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hConeMem m (htr.mem_of_mem hMinBM hmMinB)⟩
      exact ⟨cone m, ⟨m, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hmMinB, hKP⟩, m, hmMinB, cone m, hKP, rfl, rfl⟩⟩,
        ZFSet.mem_sep.mpr ⟨ZFSet.sep_subset htB, hmt⟩⟩
    · rintro ⟨K, ⟨m, hmK⟩, htK⟩
      obtain ⟨_, m', hmMinB, _, _, hEq, hKeq⟩ := ZFSet.mem_sep.mp hmK
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rw [hKeq] at htK
      obtain ⟨htT, hmt⟩ := ZFSet.mem_sep.mp htK
      have hmB : m ∈ B := ZFSet.sep_subset hmMinB
      have hsub : cone t ⊆ cone m := fun s hs ↦ by
        obtain ⟨hsT, hts⟩ := ZFSet.mem_sep.mp hs
        exact ZFSet.mem_sep.mpr ⟨hsT, hTrans m (ZFSet.sep_subset hmB) t htT s hsT hmt hts⟩
      exact ZFSet.mem_sep.mpr ⟨htT,
        hM.isModelCountable_subset (hConeMem t (htr.mem_of_mem hTM htT))
          (ZFSet.mem_sep.mp hmB).2 hsub⟩
  have hBcnt : M.IsModelCountable B := hBeq ▸ hM.pfa_countable_sUnion
    (hM.isModelCountable_zfRan_of_isFunc hMinBcnt hcMapM hcMapFunc) fun K hK ↦ by
      obtain ⟨m, hmK⟩ := ZFSet.pfa_mem_ran_i.mp hK
      obtain ⟨_, _, hmMinB, _, _, hEq, hKeq⟩ := ZFSet.mem_sep.mp hmK
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hKeq ▸ (ZFSet.mem_sep.mp (ZFSet.sep_subset hmMinB)).2
  have hT'unc : ¬ M.IsModelCountable T' := fun hT'cnt ↦ by
    have hTeq : T = T' ∪ B := by
      ext t; simp only [T', B, ZFSet.mem_union, ZFSet.mem_sep]
      constructor
      · intro ht; by_cases hc : M.IsModelCountable (cone t)
        · exact .inr ⟨ht, hc⟩
        · exact .inl ⟨ht, hc⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    exact hTunc (hTeq ▸ hM.pfa_countable_union hT'cnt hBcnt)
  -- Every `t ∈ T'` has uncountable cone inside `T'`.
  have hCone'Unc : ∀ t ∈ T', ∀ X ∈ M, M.IsModelCountable X →
      ∃ s ∈ T', ZFSet.pair t s ∈ R ∧ s ∉ X := by
    intro t htT' X hXM hXcnt
    by_contra hno
    have hsub : cone t ⊆ X ∪ B := fun s hs ↦ by
      obtain ⟨hsT, hts⟩ := ZFSet.mem_sep.mp hs
      by_cases hsc : M.IsModelCountable (cone s)
      · exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_sep.mpr ⟨hsT, hsc⟩))
      · by_cases hsX : s ∈ X
        · exact ZFSet.mem_union.mpr (.inl hsX)
        · exact (hno ⟨s, ZFSet.mem_sep.mpr ⟨hsT, hsc⟩, hts, hsX⟩).elim
    exact (ZFSet.mem_sep.mp htT').2
      (hM.isModelCountable_subset (hConeMem t (htr.mem_of_mem hT'M htT'))
        (hM.pfa_countable_union hXcnt hBcnt) hsub)
  -- Step 2: Reversed poset `(P, leSet, T')` on `T'` with fresh top `T'`.
  let P := insert T' T'
  have hPM : P ∈ M := hrud.insert_mem hT'M hT'M
  have hT'NotMem : T' ∉ T' := ZFSet.mem_irrefl T'
  let leSet := (P.prod P).sep fun w ↦
    ∃ q ∈ P, ∃ p ∈ P, w = ZFSet.pair q p ∧
      (p = T' ∨ (p ∈ T' ∧ q ∈ T' ∧ ZFSet.pair p q ∈ R))
  have hleM : leSet ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨q, hq, p, hp, hw, h⟩ ↦
          ⟨⟨q, htr.mem_of_mem hPM hq⟩, hq, ⟨p, htr.mem_of_mem hPM hp⟩, hp, hw, h⟩,
        fun ⟨q, hq, p, hp, hw, h⟩ ↦ ⟨q.1, hq, p.1, hp, hw, h⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨P, hPM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨P, hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        (mDef_eq_const 0 ⟨T', hT'M⟩).or <|
          (ModelDef.of_mem_const 0 ⟨T', hT'M⟩).and <|
          (ModelDef.of_mem_const 1 ⟨T', hT'M⟩).and
          (mDef_pairMem_const htr ⟨R, hRM⟩ 0 1)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hPM hPM)
  have hpairLe : ∀ q p, ZFSet.pair q p ∈ leSet ↔
      q ∈ P ∧ p ∈ P ∧ (p = T' ∨ (p ∈ T' ∧ q ∈ T' ∧ ZFSet.pair p q ∈ R)) := fun q p ↦ by
    simp only [leSet, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hq, hp⟩, q', _, p', _, hEq, h⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hq, hp, h⟩
    · rintro ⟨hq, hp, h⟩
      exact ⟨⟨hq, hp⟩, q, hq, p, hp, rfl, h⟩
  have hPoset : ZFSet.IsZFForcingPoset P leSet T' := by
    refine ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), ZFSet.sep_subset, fun p hp ↦ ?_,
      fun p hp q hq r hr hpq hqr ↦ ?_, fun p hp ↦ (hpairLe p T').mpr
        ⟨hp, ZFSet.mem_insert_iff.mpr (.inl rfl), .inl rfl⟩⟩
    · rcases ZFSet.mem_insert_iff.mp hp with rfl | hpT'
      · exact (hpairLe T' T').mpr ⟨hp, hp, .inl rfl⟩
      · exact (hpairLe p p).mpr ⟨hp, hp, .inr ⟨hpT', hpT', hRefl p (ZFSet.sep_subset hpT')⟩⟩
    · obtain ⟨_, _, h1⟩ := (hpairLe p q).mp hpq
      obtain ⟨_, _, h2⟩ := (hpairLe q r).mp hqr
      rcases h2 with rfl | ⟨hrT', hqT', hrq⟩
      · exact (hpairLe p T').mpr ⟨hp, hr, .inl rfl⟩
      · rcases h1 with hqEq | ⟨_, hpT', hqp⟩
        · exact (hT'NotMem (hqEq ▸ hqT')).elim
        · exact (hpairLe p r).mpr ⟨hp, hr, .inr ⟨hrT', hpT',
            hTrans r (ZFSet.sep_subset hrT') q (ZFSet.sep_subset hqT') p (ZFSet.sep_subset hpT')
              hrq hqp⟩⟩
  -- `P` is `M`-ccc, hence `M`-proper.
  have hPccc : M.HasModelCCC P leSet T' := by
    refine ⟨hPoset, hPM, hleM, hT'M, hzf.pfa_omegaOne_spec.2.1, fun A hAM hAP hAant ↦ ?_⟩
    let A' := A ∩ T'
    have hA'M : A' ∈ M := hrud.inter_mem hAM hT'M
    have hA'cnt : M.IsModelCountable A' :=
      hNoAnti A' hA'M (fun _ h ↦ ZFSet.sep_subset (ZFSet.mem_inter.mp h).2)
        fun x hx y hy hne hxy ↦ by
          have hxA := (ZFSet.mem_inter.mp hx).1; have hxT' := (ZFSet.mem_inter.mp hx).2
          have hyA := (ZFSet.mem_inter.mp hy).1; have hyT' := (ZFSet.mem_inter.mp hy).2
          have hyP : y ∈ P := ZFSet.mem_insert_iff.mpr (.inr hyT')
          have hxP : x ∈ P := ZFSet.mem_insert_iff.mpr (.inr hxT')
          exact hAant x hxA y hyA hne ⟨y, hyP,
            (hpairLe y x).mpr ⟨hyP, hxP, .inr ⟨hxT', hyT', hxy⟩⟩,
            (hpairLe y y).mpr ⟨hyP, hyP, .inr ⟨hyT', hyT', hRefl y (ZFSet.sep_subset hyT')⟩⟩⟩
    have hAsub : A ⊆ ({T'} : ZFSet.{u}) ∪ A' := fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp (hAP hz) with rfl | hzT'
      · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_singleton.mpr rfl))
      · exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_inter.mpr ⟨hz, hzT'⟩))
    have hAcnt : M.IsModelCountable A := hM.isModelCountable_subset hAM
      (hM.pfa_countable_union (hM.isModelCountable_singleton hT'M) hA'cnt) hAsub
    obtain ⟨_, f, hfM, hfInj⟩ := hAcnt
    exact ⟨Ordinal.omega0, hzf.pfa_omegaOne_spec.1, f, hfM, hfInj⟩
  have hPprop : M.IsModelProper P leSet T' := hM.isModelProper_of_hasModelCCC hPccc
  -- Step 3: Define transfinite levels `L_α` (`α < ω₁^M`) inside `T'` via `exists_wfRec`.
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hzf.pfa_omegaOne_spec.2.1.1
  let E := ZFSet.epsRel M.modelOmegaOne.toZFSet
  have hEM : E ∈ M := hzf.epsRel_mem hω1M
  let InPrev : ZFSet.{u} → ZFSet.{u} → Prop := fun h t ↦
    ∃ β W, ZFSet.pair β W ∈ h ∧ t ∈ W
  have hInPrevDef : ModelDef M 2 fun xs ↦ InPrev (xs 0).1 (xs 1).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        InPrev]
      exact ⟨fun ⟨β, W, hmem, htW⟩ ↦
          ⟨⟨β, pfa_pairL_mem htr (htr.mem_of_mem (xs 0).2 hmem)⟩,
            ⟨W, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).2 hmem)⟩, hmem, htW⟩,
        fun ⟨β, W, hmem, htW⟩ ↦ ⟨β.1, W.1, hmem, htW⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).and (ModelDef.of_mem 3 0)
  let nextLevel : ZFSet.{u} → ZFSet.{u} := fun h ↦
    T'.sep fun t ↦ ¬ InPrev h t ∧
      ∀ s ∈ T', ¬ InPrev h s → s ≠ t → ZFSet.pair s t ∉ R
  have hNextMem : ∀ h ∈ M, nextLevel h ∈ M := fun h hhM ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact and_congr_right fun _ ↦
        ⟨fun f s hs hnp hne hst ↦ f s.1 hs hnp (fun h ↦ hne (Subtype.ext h)) hst,
         fun f s hs hnp hne hst ↦
           f ⟨s, htr.mem_of_mem hT'M hs⟩ hs hnp (fun h ↦ hne (congrArg Subtype.val h)) hst⟩) <|
      (ModelDef.not ((hInPrevDef.fix ⟨h, hhM⟩).relabel ![0])).and <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨T', hT'M⟩).imp <|
        (ModelDef.not ((hInPrevDef.fix ⟨h, hhM⟩).relabel ![0])).imp <|
          (ModelDef.not (ModelDef.of_eq 0 1)).imp
            (ModelDef.not (mDef_pairMem_const htr ⟨R, hRM⟩ 0 1))).sep_mem
      htr hzf.satisfiesComprehension hT'M
  let GStep : M → M → M → Prop := fun _ h y ↦ y.1 = nextLevel h.1
  have hGStepDef : ModelDef M 3 fun xs ↦ GStep (xs 0) (xs 1) (xs 2) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        GStep]
      constructor
      · intro hEq t
        rw [hEq, ZFSet.mem_sep]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
          ⟨fun f s hs hnp hne hst ↦ f s.1 hs hnp (fun h ↦ hne (Subtype.ext h)) hst,
           fun f s hs hnp hne hst ↦
             f ⟨s, htr.mem_of_mem hT'M hs⟩ hs hnp (fun h ↦ hne (congrArg Subtype.val h)) hst⟩
      · intro hiff
        refine ZFSet.ext fun t ↦ ?_
        rw [ZFSet.mem_sep]
        constructor
        · intro ht
          obtain ⟨htT', hnp, hmin⟩ := (hiff ⟨t, htr.mem_of_mem (xs 2).2 ht⟩).mp ht
          exact ⟨htT', hnp, fun s hs hnp' hne hst ↦
            hmin ⟨s, htr.mem_of_mem hT'M hs⟩ hs hnp' (fun h ↦ hne (congrArg Subtype.val h)) hst⟩
        · rintro ⟨htT', hnp, hmin⟩
          exact (hiff ⟨t, htr.mem_of_mem hT'M htT'⟩).mpr ⟨htT', hnp,
            fun s hs hnp' hne hst ↦ hmin s.1 hs hnp' (fun h ↦ hne (Subtype.ext h)) hst⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 3).iff <|
        (ModelDef.of_mem_const 0 ⟨T', hT'M⟩).and <|
        (ModelDef.not (hInPrevDef.relabel ![2, 0])).and <|
        ModelDef.all <| (ModelDef.of_mem_const 0 ⟨T', hT'M⟩).imp <|
          (ModelDef.not (hInPrevDef.relabel ![3, 0])).imp <|
            (ModelDef.not (ModelDef.of_eq 0 1)).imp
              (ModelDef.not (mDef_pairMem_const htr ⟨R, hRM⟩ 0 1))
  obtain ⟨L, hLM, hLPF, hLDom, hLG⟩ := hzf.exists_wfRec hω1M hEM
    (isModelWellFounded_of_wellFounded M (ZFSet.wellFounded_epsRel M.modelOmegaOne.toZFSet))
    hGStepDef (fun _ _ h _ _ ↦ ⟨⟨nextLevel h.1, hNextMem h.1 h.2⟩, rfl,
      fun y hy ↦ Subtype.ext hy⟩)
  have hpredEq : ∀ a ∈ M.modelOmegaOne.toZFSet,
      ZFSet.predRel M.modelOmegaOne.toZFSet E a = a := fun a ha ↦ ZFSet.ext fun z ↦ by
    rw [ZFSet.mem_predRel_iff, ZFSet.pair_mem_epsRel_iff]
    exact ⟨fun ⟨_, _, _, hza⟩ ↦ hza, fun hza ↦
      ⟨(ZFSet.isOrdinal_toZFSet _).isTransitive a ha hza,
       (ZFSet.isOrdinal_toZFSet _).isTransitive a ha hza, ha, hza⟩⟩
  have hLAt : ∀ a ∈ M.modelOmegaOne.toZFSet,
      ZFSet.zfApp L a = nextLevel (ZFSet.zfRestrict L a) := fun a ha ↦ by
    have h1 := hLG ⟨a, htr.mem_of_mem hω1M ha⟩ ha
    change ZFSet.zfApp L a = nextLevel (ZFSet.zfRestrict L (ZFSet.predRel _ E a)) at h1
    rw [hpredEq a ha] at h1
    exact h1
  have hLSubT' : ∀ a ∈ M.modelOmegaOne.toZFSet, ZFSet.zfApp L a ⊆ T' := fun a ha ↦ by
    rw [hLAt a ha]; exact ZFSet.sep_subset
  have hLMem : ∀ a ∈ M.modelOmegaOne.toZFSet, ZFSet.zfApp L a ∈ M := fun a ha ↦
    pfa_pairR_mem htr (htr.mem_of_mem hLM (ZFSet.pair_zfApp_mem (hLDom.symm ▸ ha)))
  have hLCnt : ∀ a ∈ M.modelOmegaOne.toZFSet, M.IsModelCountable (ZFSet.zfApp L a) := fun a ha ↦
    hNoAnti _ (hLMem a ha) (fun _ h ↦ ZFSet.sep_subset (hLSubT' a ha h)) fun x hx y hy hne hxy ↦ by
      rw [hLAt a ha] at hx hy
      exact (ZFSet.mem_sep.mp hy).2.2 x (ZFSet.sep_subset hx) (ZFSet.mem_sep.mp hx).2.1 hne hxy
  have hLDisj : ∀ a ∈ M.modelOmegaOne.toZFSet, ∀ b ∈ M.modelOmegaOne.toZFSet, a ≠ b →
      ∀ t, t ∈ ZFSet.zfApp L a → t ∉ ZFSet.zfApp L b := by
    intro a ha b hb hne t hta htb
    obtain ⟨α, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    rcases lt_trichotomy α β with hlt | rfl | hlt
    · rw [hLAt β.toZFSet hb] at htb
      exact (ZFSet.mem_sep.mp htb).2.1
        ⟨α.toZFSet, ZFSet.zfApp L α.toZFSet,
          ZFSet.pair_mem_zfRestrict_iff.mpr ⟨ZFSet.pair_zfApp_mem (hLDom.symm ▸ ha),
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩, hta⟩
    · exact hne rfl
    · rw [hLAt α.toZFSet ha] at hta
      exact (ZFSet.mem_sep.mp hta).2.1
        ⟨β.toZFSet, ZFSet.zfApp L β.toZFSet,
          ZFSet.pair_mem_zfRestrict_iff.mpr ⟨ZFSet.pair_zfApp_mem (hLDom.symm ▸ hb),
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩, htb⟩
  -- For each `a ∈ ω₁.toZFSet`, `X_a = sUnion (pfaRn (zfRestrict L a))` is countable.
  let XOf : ZFSet.{u} → ZFSet.{u} := fun a ↦ ZFSet.sUnion (ZFSet.pfaRn (ZFSet.zfRestrict L a))
  have hXOfCnt : ∀ a ∈ M.modelOmegaOne.toZFSet, M.IsModelCountable (XOf a) := fun a ha ↦ by
    have haM : a ∈ M := htr.mem_of_mem hω1M ha
    have haCnt : M.IsModelCountable a := by
      obtain ⟨α, hαω1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      rw [hM.isModelCountable_iff_modelCard_le_omega0 haM]
      by_contra hgt
      exact not_le_of_gt ((hM.modelCard_toZFSet_le haM).trans_lt hαω1)
        (hzf.pfa_omegaOne_spec.2.2 _ (lt_of_not_ge hgt) (hM.modelCard_spec haM).1)
    let La := ZFSet.zfRestrict L a
    have hLaM : La ∈ M := hzf.zfRestrict_mem hLM haM
    have hLaFunc : ZFSet.IsFunc a (M.powersetM T') La :=
      ⟨fun w hw ↦ by
        obtain ⟨hbW, b, hba, W, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
        have hbω1 : b ∈ M.modelOmegaOne.toZFSet := (ZFSet.isOrdinal_toZFSet _).isTransitive a ha hba
        have hWeq : W = ZFSet.zfApp L b := (ZFSet.zfApp_eq_of_pair_mem hLPF hbW).symm
        exact ZFSet.pair_mem_prod.mpr ⟨hba,
          mem_powersetM_iff.mpr ⟨hWeq ▸ hLSubT' b hbω1, hWeq ▸ hLMem b hbω1⟩⟩,
       fun b hba ↦ by
        have hbω1 : b ∈ M.modelOmegaOne.toZFSet := (ZFSet.isOrdinal_toZFSet _).isTransitive a ha hba
        exact ⟨ZFSet.zfApp L b,
          ZFSet.pair_mem_zfRestrict_iff.mpr ⟨ZFSet.pair_zfApp_mem (hLDom.symm ▸ hbω1), hba⟩,
          fun W hW ↦ hLPF.2 b W _ (ZFSet.pair_mem_zfRestrict_iff.mp hW).1
            (ZFSet.pair_zfApp_mem (hLDom.symm ▸ hbω1))⟩⟩
    exact hM.pfa_countable_sUnion (hM.isModelCountable_zfRan_of_isFunc haCnt hLaM hLaFunc)
      fun W hW ↦ by
        obtain ⟨b, hbW⟩ := ZFSet.pfa_mem_ran_i.mp hW
        obtain ⟨hbWL, hba⟩ := ZFSet.pair_mem_zfRestrict_iff.mp hbW
        have hbω1 : b ∈ M.modelOmegaOne.toZFSet := (ZFSet.isOrdinal_toZFSet _).isTransitive a ha hba
        have hWeq : W = ZFSet.zfApp L b := (ZFSet.zfApp_eq_of_pair_mem hLPF hbWL).symm
        exact hWeq ▸ hLCnt b hbω1
  -- Step 4: Build `𝒟 = {D_a | a ∈ ω₁.toZFSet}` where `D_a = T' \ X_a`.
  let DOf : ZFSet.{u} → ZFSet.{u} := fun a ↦ T'.sep fun t ↦
    ¬ ∃ b ∈ a, ∃ W, ZFSet.pair b W ∈ L ∧ t ∈ W
  have hDOfEq : ∀ a, DOf a = T'.sep fun t ↦ t ∉ XOf a := fun a ↦ by
    ext t
    simp only [DOf, XOf, ZFSet.mem_sep, ZFSet.mem_sUnion, ZFSet.pfa_mem_ran_i,
      ZFSet.pair_mem_zfRestrict_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    exact ⟨fun ⟨b, hba, W, hbW, htW⟩ ↦ ⟨W, ⟨b, hbW, hba⟩, htW⟩,
      fun ⟨W, ⟨b, hbW, hba⟩, htW⟩ ↦ ⟨b, hba, W, hbW, htW⟩⟩
  have hDOfBody : ModelDef M 2 fun xs ↦
      ¬ ∃ b ∈ (xs 0).1, ∃ W, ZFSet.pair b W ∈ L ∧ (xs 1).1 ∈ W :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact not_congr ⟨fun ⟨b, hba, W, hbW, htW⟩ ↦
          ⟨⟨b, htr.mem_of_mem (xs 0).2 hba⟩, hba,
            ⟨W, pfa_pairR_mem htr (htr.mem_of_mem hLM hbW)⟩, hbW, htW⟩,
        fun ⟨b, hba, W, hbW, htW⟩ ↦ ⟨b.1, hba, W.1, hbW, htW⟩⟩) <|
      ModelDef.not <| ModelDef.ex <| (ModelDef.of_mem 0 1).and <|
        ModelDef.ex <| (mDef_pairMem_const htr ⟨L, hLM⟩ 1 0).and (ModelDef.of_mem 3 0)
  have hDOfMem : ∀ a ∈ M, DOf a ∈ M := fun a haM ↦
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) (hDOfBody.fix ⟨a, haM⟩)).sep_mem
      htr hzf.satisfiesComprehension hT'M
  let DMap := (M.modelOmegaOne.toZFSet.prod (M.powersetM P)).sep fun w ↦
    ∃ a ∈ M.modelOmegaOne.toZFSet, ∃ D ∈ M.powersetM P, w = ZFSet.pair a D ∧ D = DOf a
  have hDMapM : DMap ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, D, hD, hw, hDeq⟩
        refine ⟨⟨a, htr.mem_of_mem hω1M ha⟩, ha,
          ⟨D, htr.mem_of_mem (hzf.powersetM_mem hPM) hD⟩, hD, hw, fun t ↦ ?_⟩
        change t.1 ∈ D ↔ _
        rw [hDeq, ZFSet.mem_sep]
      · rintro ⟨a, ha, D, hD, hw, hDiff⟩
        refine ⟨a.1, ha, D.1, hD, hw, ZFSet.ext fun t ↦ ?_⟩
        rw [ZFSet.mem_sep]
        constructor
        · intro htD; exact (hDiff ⟨t, htr.mem_of_mem D.2 htD⟩).mp htD
        · rintro ⟨htT', hbody⟩
          exact (hDiff ⟨t, htr.mem_of_mem hT'M htT'⟩).mpr ⟨htT', hbody⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.modelOmegaOne.toZFSet, hω1M⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨M.powersetM P, hzf.powersetM_mem hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨T', hT'M⟩).and (hDOfBody.relabel ![2, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hω1M (hzf.powersetM_mem hPM))
  have hDMapFunc : ZFSet.IsFunc M.modelOmegaOne.toZFSet (M.powersetM P) DMap :=
    ⟨ZFSet.sep_subset, fun a ha ↦ by
      have hDP : DOf a ∈ M.powersetM P := mem_powersetM_iff.mpr
        ⟨fun _ h ↦ ZFSet.mem_insert_iff.mpr (.inr (ZFSet.sep_subset h)),
          hDOfMem a (htr.mem_of_mem hω1M ha)⟩
      refine ⟨DOf a, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hDP⟩, a, ha, DOf a, hDP, rfl, rfl⟩, fun D' hD' ↦ ?_⟩
      obtain ⟨_, _, _, _, _, hEq, hDeq⟩ := ZFSet.mem_sep.mp hD'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact hDeq⟩
  let 𝒟 := ZFSet.pfaRn DMap
  have h𝒟M : 𝒟 ∈ M := hzf.zfRan_mem hDMapM
  have h𝒟Dense : ∀ D ∈ 𝒟, IsModelDenseSubset P leSet D := by
    intro D hD
    obtain ⟨a, haD⟩ := ZFSet.pfa_mem_ran_i.mp hD
    obtain ⟨_, a', haω1, _, _, hEq, hDeq⟩ := ZFSet.mem_sep.mp haD
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    subst hDeq
    have hXaCnt := hXOfCnt a haω1
    refine ⟨fun _ h ↦ ZFSet.mem_insert_iff.mpr (.inr (ZFSet.sep_subset h)), fun p hpP ↦ ?_⟩
    rcases ZFSet.mem_insert_iff.mp hpP with rfl | hpT'
    · have hne : ∃ s ∈ T', s ∉ XOf a := by
        by_contra hno
        exact hT'unc (hM.isModelCountable_subset hT'M hXaCnt fun s hs ↦
          by_contra fun hns ↦ hno ⟨s, hs, hns⟩)
      obtain ⟨s, hsT', hsNotX⟩ := hne
      have hsD : s ∈ DOf a := by rw [hDOfEq]; exact ZFSet.mem_sep.mpr ⟨hsT', hsNotX⟩
      exact ⟨s, hsD, (hpairLe s T').mpr
        ⟨ZFSet.mem_insert_iff.mpr (.inr hsT'), hpP, .inl rfl⟩⟩
    · obtain ⟨s, hsT', hps, hsNotX⟩ := hCone'Unc p hpT' (XOf a) hXaCnt.1 hXaCnt
      have hsD : s ∈ DOf a := by rw [hDOfEq]; exact ZFSet.mem_sep.mpr ⟨hsT', hsNotX⟩
      exact ⟨s, hsD, (hpairLe s p).mpr
        ⟨ZFSet.mem_insert_iff.mpr (.inr hsT'), hpP, .inr ⟨hpT', hsT', hps⟩⟩⟩
  have h𝒟Inj : ∃ f ∈ M, ZFSet.IsZFInjection 𝒟 M.modelOmegaOne.toZFSet f := by
    rw [← hM.modelCard_le_iff_exists_injection h𝒟M hω1M]
    have hDMapTo𝒟 : ZFSet.IsFunc M.modelOmegaOne.toZFSet 𝒟 DMap :=
      ⟨fun w hw ↦ by
        obtain ⟨a, ha, D, _, rfl⟩ := ZFSet.mem_prod.mp (hDMapFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.pfa_mem_ran_i.mpr ⟨a, hw⟩⟩, hDMapFunc.2⟩
    exact hM.modelCard_le_of_surjection hω1M h𝒟M hDMapM hDMapTo𝒟 fun D hD ↦ by
      obtain ⟨a, haD⟩ := ZFSet.pfa_mem_ran_i.mp hD
      exact ⟨a, (ZFSet.pair_mem_prod.mp (hDMapFunc.1 haD)).1, haD⟩
  -- Step 5: Apply `PFA` to obtain a `𝒟`-generic filter `G ∈ M`, yielding an uncountable chain.
  obtain ⟨G, hGM, hGfilt, hGmeet⟩ :=
    hPFA P leSet T' hPoset hPM hleM hT'M hPprop 𝒟 h𝒟M h𝒟Dense h𝒟Inj
  let C := T'.sep fun t ↦ ∃ g ∈ G, g ∈ T' ∧ ZFSet.pair t g ∈ R
  have hCM : C ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨g, hgG, hgT', htg⟩ ↦ ⟨⟨g, htr.mem_of_mem hGM hgG⟩, hgG, hgT', htg⟩,
        fun ⟨g, hgG, hgT', htg⟩ ↦ ⟨g.1, hgG, hgT', htg⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨G, hGM⟩).and <|
        (ModelDef.of_mem_const 0 ⟨T', hT'M⟩).and
          (mDef_pairMem_const htr ⟨R, hRM⟩ 1 0)).sep_mem
      htr hzf.satisfiesComprehension hT'M
  have hCchain : ∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R := by
    intro x hx y hy
    obtain ⟨hxT', g₁, hg₁G, hg₁T', hxg₁⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨hyT', g₂, hg₂G, hg₂T', hyg₂⟩ := ZFSet.mem_sep.mp hy
    obtain ⟨r, hrG, hrg₁, hrg₂⟩ := hGfilt.2.2.2 g₁ hg₁G g₂ hg₂G
    obtain ⟨_, _, hr1⟩ := (hpairLe r g₁).mp hrg₁
    obtain ⟨_, _, hr2⟩ := (hpairLe r g₂).mp hrg₂
    have h1 : r ∈ T' ∧ ZFSet.pair g₁ r ∈ R :=
      hr1.elim (fun h ↦ (hT'NotMem (h ▸ hg₁T')).elim) (fun h ↦ ⟨h.2.1, h.2.2⟩)
    have h2 : ZFSet.pair g₂ r ∈ R :=
      hr2.elim (fun h ↦ (hT'NotMem (h ▸ hg₂T')).elim) (fun h ↦ h.2.2)
    have hxr := hTrans x (ZFSet.sep_subset hxT') g₁ (ZFSet.sep_subset hg₁T') r
      (ZFSet.sep_subset h1.1) hxg₁ h1.2
    have hyr := hTrans y (ZFSet.sep_subset hyT') g₂ (ZFSet.sep_subset hg₂T') r
      (ZFSet.sep_subset h1.1) hyg₂ h2
    exact hLinPred r (ZFSet.sep_subset h1.1) x (ZFSet.sep_subset hxT') y
      (ZFSet.sep_subset hyT') hxr hyr
  have hCmeetL : ∀ a ∈ M.modelOmegaOne.toZFSet, ∃ t ∈ C, t ∈ ZFSet.zfApp L a := by
    intro a haω1
    have hDP : DOf a ∈ M.powersetM P := mem_powersetM_iff.mpr
      ⟨fun _ h ↦ ZFSet.mem_insert_iff.mpr (.inr (ZFSet.sep_subset h)),
        hDOfMem a (htr.mem_of_mem hω1M haω1)⟩
    have hDa𝒟 : DOf a ∈ 𝒟 := ZFSet.pfa_mem_ran_i.mpr
      ⟨a, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haω1, hDP⟩, a, haω1, DOf a, hDP, rfl, rfl⟩⟩
    obtain ⟨g, hgG, hgD⟩ := hGmeet (DOf a) hDa𝒟
    rw [hDOfEq] at hgD
    obtain ⟨hgT', hgNotX⟩ := ZFSet.mem_sep.mp hgD
    have hRemM : DOf a ∈ M := hDOfMem a (htr.mem_of_mem hω1M haω1)
    obtain ⟨m, hmD, hmg, hmMin⟩ := hExistsMin (DOf a) hRemM
      (fun _ h ↦ ZFSet.sep_subset (ZFSet.sep_subset h)) g (by
        rw [hDOfEq]; exact ZFSet.mem_sep.mpr ⟨hgT', hgNotX⟩)
    rw [hDOfEq] at hmD
    obtain ⟨hmT', hmNotX⟩ := ZFSet.mem_sep.mp hmD
    have hNotInPrev : ∀ t, t ∉ XOf a → ¬ InPrev (ZFSet.zfRestrict L a) t :=
      fun t ht ⟨b, W, hbW, htW⟩ ↦
        ht (ZFSet.mem_sUnion.mpr ⟨W, ZFSet.pfa_mem_ran_i.mpr ⟨b, hbW⟩, htW⟩)
    have hmLa : m ∈ ZFSet.zfApp L a := by
      rw [hLAt a haω1]
      refine ZFSet.mem_sep.mpr ⟨hmT', hNotInPrev m hmNotX, fun s hsT' hsnp hsm hsmR ↦ ?_⟩
      have hsNotX : s ∉ XOf a := fun hsX ↦ by
        obtain ⟨W, hW, hsW⟩ := ZFSet.mem_sUnion.mp hsX
        obtain ⟨b, hbW⟩ := ZFSet.pfa_mem_ran_i.mp hW
        exact hsnp ⟨b, W, hbW, hsW⟩
      exact hmMin s (by rw [hDOfEq]; exact ZFSet.mem_sep.mpr ⟨hsT', hsNotX⟩) hsm hsmR
    exact ⟨m, ZFSet.mem_sep.mpr ⟨hmT', g, hgG, hgT', hmg⟩, hmLa⟩
  -- Choice function `f : ω₁ → C` picking `f(a) ∈ L_a ∩ C` is injective because `L_a` are disjoint.
  have hRelDef : ModelDef M 2 fun xs ↦ ∃ W, ZFSet.pair (xs 0).1 W ∈ L ∧ (xs 1).1 ∈ W :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨W, hW, htW⟩ ↦ ⟨⟨W, pfa_pairR_mem htr (htr.mem_of_mem hLM hW)⟩, hW, htW⟩,
        fun ⟨W, hW, htW⟩ ↦ ⟨W.1, hW, htW⟩⟩) <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨L, hLM⟩ 1 0).and (ModelDef.of_mem 2 0)
  have hRelTot : ∀ a ∈ M.modelOmegaOne.toZFSet,
      ∃ t ∈ C, ∃ W, ZFSet.pair a W ∈ L ∧ t ∈ W := fun a haω1 ↦ by
    obtain ⟨t, htC, htLa⟩ := hCmeetL a haω1
    exact ⟨t, htC, ZFSet.zfApp L a, ZFSet.pair_zfApp_mem (hLDom.symm ▸ haω1), htLa⟩
  obtain ⟨f, hfM, hfFunc, hfSpec⟩ := hM.pfa_exists_choice hω1M hCM hRelDef hRelTot
  have hfInj : ZFSet.IsZFInjection M.modelOmegaOne.toZFSet C f := by
    refine ⟨hfFunc, fun a₁ ha₁ a₂ ha₂ t h1 h2 ↦ ?_⟩
    obtain ⟨W₁, hW₁, htW₁⟩ := hfSpec a₁ ha₁ t h1
    obtain ⟨W₂, hW₂, htW₂⟩ := hfSpec a₂ ha₂ t h2
    have hEq1 : W₁ = ZFSet.zfApp L a₁ := (ZFSet.zfApp_eq_of_pair_mem hLPF hW₁).symm
    have hEq2 : W₂ = ZFSet.zfApp L a₂ := (ZFSet.zfApp_eq_of_pair_mem hLPF hW₂).symm
    by_contra hne
    exact hLDisj a₁ ha₁ a₂ ha₂ hne t (hEq1 ▸ htW₁) (hEq2 ▸ htW₂)
  have hCcnt : M.IsModelCountable C :=
    hNoChain C hCM (fun _ h ↦ ZFSet.sep_subset (ZFSet.sep_subset h)) hCchain
  have hCardLe : M.modelOmegaOne ≤ Ordinal.omega0 := by
    have h1 := (hM.modelCard_le_iff_exists_injection hω1M hCM).mpr ⟨f, hfM, hfInj⟩
    rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hzf.pfa_omegaOne_spec.2.1] at h1
    exact h1.trans ((hM.isModelCountable_iff_modelCard_le_omega0 hCM).mp hCcnt)
  exact not_lt_of_ge hCardLe hzf.pfa_omegaOne_spec.1

end SuslinHypothesis

end ZFClass
