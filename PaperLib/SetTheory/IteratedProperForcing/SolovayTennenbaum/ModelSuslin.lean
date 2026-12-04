module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCardinal

/-!
# Internal Suslin's Hypothesis from Martin's Axiom and `¬ CH` in Transitive ZFC Models

Internal proof (under standard Lean axioms) that any transitive $\mathrm{ZFC}$-model class `M`
satisfying Martin's Axiom `M.SatisfiesModelMA` together with `(2^{ℵ₀})^M = κ > (ω₁)^M` satisfies
Suslin's Hypothesis `M.SatisfiesModelSuslinHypothesis`.

## Main declarations

- `ZFClass.IsZFCModel.satisfiesModelSuslinHypothesis_of_ma`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

section ModelSuslin

variable {M : ZFClass.{u}}

/-- **Internal Solovay–Tennenbaum implication `MA + ¬ CH → SH`**: inside any transitive
`ZFC`-model class `M` with `(2^{ℵ₀})^M = κ > (ω₁)^M`, `M.SatisfiesModelMA` implies
`M.SatisfiesModelSuslinHypothesis`. -/
theorem IsZFCModel.satisfiesModelSuslinHypothesis_of_ma (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hcont : M.HasModelContinuumEq κ) (hω1 : M.modelOmegaOne < κ)
    (hMA : M.SatisfiesModelMA) :
    M.SatisfiesModelSuslinHypothesis := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hω1Spec := hZF.modelOmegaOne_spec
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Spec.2.1.1
  have hω1Reg := hM.stInnerModelRegCardinal_modelOmegaOneCard
  -- Step 1: Extract `FA(ccc, (ω₁)^M)` from `MA` and `(2^{ℵ₀})^M = κ > (ω₁)^M`.
  have hFA : M.SatisfiesModelForcingAxiomOn M.HasModelCCC M.modelOmegaOne := by
    obtain ⟨hκC, p, hpM, hpSpec, _, _, e, heM, he⟩ := hcont
    refine hMA M.modelOmegaOne hω1Spec.2.1 ⟨p, hpM, hpSpec, ?_⟩
    rintro ⟨f, hfM, hf⟩
    have hinv := ZFSet.isZFBijection_funcInv he
    exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hκC hω1
      ⟨ZFSet.funcComp κ.toZFSet M.modelOmegaOne.toZFSet (ZFSet.funcInv κ.toZFSet p e) f,
        hZF.funcComp_mem hκC.1 hpM hω1M (hZF.funcInv_mem hpM hκC.1 heM) hfM hinv.1.1,
        ZFSet.isZFInjection_funcComp hinv.isZFInjection hf⟩
  -- Step 2: Assume toward contradiction a Suslin tree `(T, R) ∈ M`.
  intro T R hTM hRM hRsub hRefl hAntiSym hTrans hLinPred hWfPred hTUnc
  by_contra hNotSH
  have hChainCnt : ∀ C ∈ M, C ⊆ T →
      (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) → M.IsModelCountable C :=
    fun C hCM hCT hCh ↦ by_contra fun hUnc ↦ hNotSH (.inl ⟨C, hCM, hCT, hCh, hUnc⟩)
  have hAntiCnt : ∀ A ∈ M, A ⊆ T →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) → M.IsModelCountable A :=
    fun A hAM hAT hAn ↦ by_contra fun hUnc ↦ hNotSH (.inr ⟨A, hAM, hAT, hAn, hUnc⟩)
  let above : ZFSet.{u} → ZFSet.{u} := fun t ↦ T.sep fun s ↦ ZFSet.pair t s ∈ R
  have haboveM : ∀ t ∈ M, above t ∈ M := fun t htM ↦
    ((stDef_pairMem_const htr ⟨R, hRM⟩ 0 1).fix ⟨t, htM⟩).sep_mem htr hcomp hTM
  let pred : ZFSet.{u} → ZFSet.{u} := fun t ↦ T.sep fun x ↦ x ≠ t ∧ ZFSet.pair x t ∈ R
  have hpredM : ∀ t ∈ M, pred t ∈ M := fun t htM ↦
    (StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
      ((StDef.of_const_eq 0 ⟨t, htM⟩).not).and
        ((stDef_pairMem_const htr ⟨R, hRM⟩ 1 0).fix ⟨t, htM⟩)).sep_mem htr hcomp hTM
  let Rstrict := R.sep fun p ↦ ∀ x : M, p ≠ ZFSet.pair x.1 x.1
  have hRsM : Rstrict ∈ M :=
    (StDef.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      StDef.all (((isDef_isPair htr).relabel ![0, 0, 1]).not)).sep_mem htr hcomp hRM
  have hRsIff : ∀ x y, ZFSet.pair x y ∈ Rstrict ↔ x ≠ y ∧ ZFSet.pair x y ∈ R := fun x y ↦ by
    simp only [Rstrict, ZFSet.mem_sep]
    refine ⟨fun ⟨hxy, hne⟩ ↦ ⟨fun h ↦ hne ⟨x, pair_left_mem htr (htr.mem_of_mem hRM hxy)⟩
        (by subst h; rfl), hxy⟩, fun ⟨hne, hxy⟩ ↦ ⟨hxy, fun z hz ↦ hne <| by
          obtain ⟨h1, h2⟩ := ZFSet.pair_injective hz; exact h1.trans h2.symm⟩⟩
  have hexMin : ∀ U ∈ M, U ⊆ T → ∀ u ∈ U, ∃ m ∈ U, ZFSet.pair m u ∈ R ∧
      ∀ v ∈ U, v ≠ m → ZFSet.pair v m ∉ R := fun U hUM hUT u huU ↦ by
    by_cases hmin : ∀ v ∈ U, v ≠ u → ZFSet.pair v u ∉ R
    · exact ⟨u, huU, hRefl u (hUT huU), hmin⟩
    · have hne : ∃ v, v ∈ U ∧ v ≠ u ∧ ZFSet.pair v u ∈ R := by
        by_contra h; exact hmin fun v hv hvu hvuR ↦ h ⟨v, hv, hvu, hvuR⟩
      let S := U.sep fun x ↦ x ≠ u ∧ ZFSet.pair x u ∈ R
      have huM := htr.mem_of_mem hUM huU
      have hSM : S ∈ M :=
        (StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
          ((StDef.of_const_eq 0 ⟨u, huM⟩).not).and
            ((stDef_pairMem_const htr ⟨R, hRM⟩ 1 0).fix ⟨u, huM⟩)).sep_mem htr hcomp hUM
      obtain ⟨v₀, hv₀U, hv₀ne, hv₀R⟩ := hne
      obtain ⟨m, hmS, hmMin⟩ := hWfPred u (hUT huU) S hSM
        (fun x hx ↦ hUT (ZFSet.mem_sep.mp hx).1)
        (fun x hx ↦ (ZFSet.mem_sep.mp hx).2) ⟨v₀, ZFSet.mem_sep.mpr ⟨hv₀U, hv₀ne, hv₀R⟩⟩
      obtain ⟨hmU, hmne, hmuR⟩ := ZFSet.mem_sep.mp hmS
      refine ⟨m, hmU, hmuR, fun v hvU hvm hvmR ↦ ?_⟩
      have hvuR : ZFSet.pair v u ∈ R := hTrans v (hUT hvU) m (hUT hmU) u (hUT huU) hvmR hmuR
      have hvuNe : v ≠ u := fun h ↦ hmne (hAntiSym m (hUT hmU) u (hUT huU) hmuR (h ▸ hvmR))
      exact hmMin v (ZFSet.mem_sep.mpr ⟨hvU, hvuNe, hvuR⟩) hvm hvmR
  -- Step 3: Helper showing that if `U ∈ M`, `U ⊆ T` has countable `above m` for all minimal `m`
  -- in `U`, then `U` is `M`-countable.
  have hCountOfMin : ∀ U ∈ M, U ⊆ T →
      (∀ m ∈ U, (∀ v ∈ U, v ≠ m → ZFSet.pair v m ∉ R) → M.IsModelCountable (above m)) →
      M.IsModelCountable U := fun U hUM hUT hallMin ↦ by
    let MinU := U.sep fun m ↦ ∀ v : M, v.1 ∈ U → v.1 ≠ m → ZFSet.pair v.1 m ∉ R
    have hMinUM : MinU ∈ M :=
      (StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
        StDef.all ((StDef.of_mem_const 0 ⟨U, hUM⟩).imp
          (((StDef.of_eq 0 1).not).imp (stDef_pairMem_const htr ⟨R, hRM⟩ 0 1).not))).sep_mem htr
        hcomp hUM
    have hMinIff : ∀ m, m ∈ MinU ↔ m ∈ U ∧ ∀ v ∈ U, v ≠ m → ZFSet.pair v m ∉ R := fun m ↦ by
      simp only [MinU, ZFSet.mem_sep]
      exact and_congr_right fun _ ↦
        ⟨fun h v hv ↦ h ⟨v, htr.mem_of_mem hUM hv⟩ hv, fun h v hv ↦ h v.1 hv⟩
    have hMinAnti : ∀ x ∈ MinU, ∀ y ∈ MinU, x ≠ y → ZFSet.pair x y ∉ R := fun x hx y hy hxy ↦
      ((hMinIff y).mp hy).2 x ((hMinIff x).mp hx).1 hxy
    have hMinCnt : M.IsModelCountable MinU :=
      hAntiCnt MinU hMinUM (fun x hx ↦ hUT ((hMinIff x).mp hx).1) hMinAnti
    have hdefAb : M.StDef 2 (fun xs ↦ ∀ s : M, s.1 ∈ (xs 1).1 ↔
        s.1 ∈ T ∧ ZFSet.pair (xs 0).1 s.1 ∈ R) :=
      StDef.all ((StDef.of_mem 0 2).iff
        ((StDef.of_mem_const 0 ⟨T, hTM⟩).and (stDef_pairMem_const htr ⟨R, hRM⟩ 1 0)))
    have habEq : ∀ m a : M, (∀ s : M, s.1 ∈ a.1 ↔ s.1 ∈ T ∧ ZFSet.pair m.1 s.1 ∈ R) ↔
        a.1 = above m.1 := fun m a ↦ ⟨fun h ↦ ZFSet.ext fun s ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun hs ↦ (h ⟨s, htr.mem_of_mem a.2 hs⟩).mp hs,
        fun hs ↦ (h ⟨s, htr.mem_of_mem hTM hs.1⟩).mpr hs⟩, fun h s ↦ by simp [h, above]⟩
    obtain ⟨ℱ, hℱM, hℱ⟩ := hdefAb.replacement hZF.satisfiesReplacement hMinUM fun m _ ↦
      ⟨⟨_, haboveM m.1 m.2⟩, (habEq m _).mpr rfl, fun a ha ↦ Subtype.ext ((habEq m a).mp ha)⟩
    have hℱIff : ∀ A, A ∈ ℱ ↔ ∃ m ∈ MinU, A = above m := fun A ↦ by
      rw [hℱ]
      refine ⟨fun ⟨hAM, m, hm, hEq⟩ ↦ ⟨m.1, hm, (habEq m ⟨A, hAM⟩).mp hEq⟩,
        fun ⟨m, hm, hEq⟩ ↦ ⟨hEq ▸ haboveM m (htr.mem_of_mem hMinUM hm),
          ⟨m, htr.mem_of_mem hMinUM hm⟩, hm,
          (habEq _ ⟨A, hEq ▸ haboveM m (htr.mem_of_mem hMinUM hm)⟩).mpr hEq⟩⟩
    -- `A ↦ unique m ∈ MinU with A = above m` injects `ℱ` into `MinU` (since `m ∈ above m`
    -- and `m ∉ above m'` for `m ≠ m'` in `MinU`).
    let inv := (ℱ.prod MinU).sep fun p ↦ ∃ A m : M,
      A.1 ∈ ℱ ∧ m.1 ∈ MinU ∧ A.1 = above m.1 ∧ p = ZFSet.pair A.1 m.1
    have hinvM : inv ∈ M :=
      (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine exists_congr fun A ↦ exists_congr fun m ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ and_congr_left fun _ ↦ (habEq m A).symm) <|
        StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨ℱ, hℱM⟩).and <|
          (StDef.of_mem_const 0 ⟨MinU, hMinUM⟩).and <|
          (hdefAb.relabel ![0, 1]).and ((isDef_isPair htr).relabel ![1, 0, 2])))).sep_mem htr hcomp
        (hrud.prod_mem hℱM hMinUM)
    have habInj : ∀ m₁ ∈ MinU, ∀ m₂ ∈ MinU, above m₁ = above m₂ → m₁ = m₂ :=
      fun m₁ hm₁ m₂ hm₂ hEq ↦ by_contra fun hne ↦ by
        have hm₁ab : m₁ ∈ above m₁ :=
          ZFSet.mem_sep.mpr ⟨hUT ((hMinIff m₁).mp hm₁).1, hRefl m₁ (hUT ((hMinIff m₁).mp hm₁).1)⟩
        rw [hEq, ZFSet.mem_sep] at hm₁ab
        exact hMinAnti m₂ hm₂ m₁ hm₁ (Ne.symm hne) hm₁ab.2
    have hinvInj : ZFSet.IsZFInjection ℱ MinU inv := by
      refine ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun A hA ↦ ?_⟩, fun A₁ _ A₂ _ m h1 h2 ↦ ?_⟩
      · obtain ⟨m, hm, hAEq⟩ := (hℱIff A).mp hA
        refine ⟨m, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hm⟩,
          ⟨A, htr.mem_of_mem hℱM hA⟩, ⟨m, htr.mem_of_mem hMinUM hm⟩, hA, hm, hAEq, rfl⟩,
          fun m' hm' ↦ ?_⟩
        obtain ⟨_, _, m'', _, hm'', hA'', hpEq⟩ := ZFSet.mem_sep.mp hm'
        obtain ⟨hAA, hmm⟩ := ZFSet.pair_injective hpEq
        exact hmm.trans (habInj m''.1 hm'' m hm ((hAA ▸ hA'').symm.trans hAEq))
      · obtain ⟨_, A₁', m₁', _, _, h1Eq, hp1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, A₂', m₂', _, _, h2Eq, hp2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨eA1, em1⟩ := ZFSet.pair_injective hp1
        obtain ⟨eA2, em2⟩ := ZFSet.pair_injective hp2
        rw [eA1, eA2, h1Eq, h2Eq, em1.symm.trans em2]
    have hℱcnt : M.IsModelCountable ℱ := hZF.isModelCountable_of_inj hℱM hinvM hinvInj hMinCnt
    have hUsub : U ⊆ ℱ.sUnion := fun u huU ↦ by
      obtain ⟨m, hmU, hmuR, hmMin⟩ := hexMin U hUM hUT u huU
      have hmMinU : m ∈ MinU := (hMinIff m).mpr ⟨hmU, hmMin⟩
      exact ZFSet.mem_sUnion.mpr ⟨above m, (hℱIff _).mpr ⟨m, hmMinU, rfl⟩,
        ZFSet.mem_sep.mpr ⟨hUT huU, hmuR⟩⟩
    exact hZF.isModelCountable_mono hUM hUsub <| hM.isModelCountable_sUnion hℱcnt fun A hA ↦ by
      obtain ⟨m, hm, rfl⟩ := (hℱIff A).mp hA
      exact hallMin m ((hMinIff m).mp hm).1 ((hMinIff m).mp hm).2
  -- Step 4: Pruned subtree `Pruned = {t ∈ T | ¬ M.IsModelCountable (above t)}` is nonempty.
  let Pruned := T.sep fun t ↦ ¬ M.IsModelCountable (above t)
  have hdefAb1 : M.StDef 2 (fun xs ↦ ∀ s : M, s.1 ∈ (xs 1).1 ↔
      s.1 ∈ T ∧ ZFSet.pair (xs 0).1 s.1 ∈ R) :=
    StDef.all ((StDef.of_mem 0 2).iff
      ((StDef.of_mem_const 0 ⟨T, hTM⟩).and (stDef_pairMem_const htr ⟨R, hRM⟩ 1 0)))
  have hPrunedM : Pruned ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine not_congr ⟨fun hcnt ↦ ⟨⟨_, haboveM (xs 0).1 (xs 0).2⟩, fun s ↦ by simp [above], hcnt⟩,
        fun ⟨a, ha, hcnt⟩ ↦ ?_⟩
      have haEq : a.1 = above (xs 0).1 := ZFSet.ext fun s ↦ by
        rw [ZFSet.mem_sep]
        exact ⟨fun hs ↦ (ha ⟨s, htr.mem_of_mem a.2 hs⟩).mp hs,
          fun hs ↦ (ha ⟨s, htr.mem_of_mem hTM hs.1⟩).mpr hs⟩
      exact haEq ▸ hcnt) <|
      (StDef.ex ((hdefAb1.relabel ![1, 0]).and
        ((isDef_isModelCountable htr hωM).relabel ![0]))).not
    ).sep_mem htr hcomp hTM
  have hPrunedNe : ∃ t₀, t₀ ∈ Pruned := by
    by_contra hEmp
    exact hTUnc (hCountOfMin T hTM (fun _ h ↦ h) fun m hmT _ ↦ by
      by_contra hUnc; exact hEmp ⟨m, ZFSet.mem_sep.mpr ⟨hmT, hUnc⟩⟩)
  obtain ⟨t₀, ht₀P⟩ := hPrunedNe
  -- Step 5: Dual forcing poset `(pSet, leSet, one)` on `insert T Pruned` is `M`-ccc.
  let one : ZFSet.{u} := T
  let pSet : ZFSet.{u} := insert T Pruned
  have hpSetM : pSet ∈ M := hrud.insert_mem hTM hPrunedM
  have hTnotP : T ∉ Pruned := fun h ↦ ZFSet.mem_irrefl T (ZFSet.mem_sep.mp h).1
  let leSet : ZFSet.{u} := (pSet.prod pSet).sep fun p ↦ ∃ a b : M,
    a.1 ∈ pSet ∧ b.1 ∈ pSet ∧ p = ZFSet.pair a.1 b.1 ∧
    (b.1 = T ∨ (a.1 ∈ Pruned ∧ b.1 ∈ Pruned ∧ ZFSet.pair b.1 a.1 ∈ R))
  have hleSetM : leSet ∈ M :=
    (StDef.congr (fun xs ↦ by simp [Function.comp_apply, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨pSet, hpSetM⟩).and <|
        (StDef.of_mem_const 0 ⟨pSet, hpSetM⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        ((StDef.of_const_eq 0 ⟨T, hTM⟩).or ((StDef.of_mem_const 1 ⟨Pruned, hPrunedM⟩).and <|
          (StDef.of_mem_const 0 ⟨Pruned, hPrunedM⟩).and
            (stDef_pairMem_const htr ⟨R, hRM⟩ 0 1)))))).sep_mem htr hcomp
      (hrud.prod_mem hpSetM hpSetM)
  have hleIff : ∀ a b, ZFSet.pair a b ∈ leSet ↔
      a ∈ pSet ∧ b ∈ pSet ∧ (b = T ∨ (a ∈ Pruned ∧ b ∈ Pruned ∧ ZFSet.pair b a ∈ R)) :=
    fun a b ↦ by
      simp only [leSet, ZFSet.mem_sep, ZFSet.pair_mem_prod]
      refine ⟨fun ⟨⟨ha, hb⟩, _, _, _, _, hpEq, h⟩ ↦ ?_, fun ⟨ha, hb, h⟩ ↦ ⟨⟨ha, hb⟩,
        ⟨a, htr.mem_of_mem hpSetM ha⟩, ⟨b, htr.mem_of_mem hpSetM hb⟩, ha, hb, rfl, h⟩⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq; exact ⟨ha, hb, h⟩
  have hPoset : ZFSet.IsZFForcingPoset pSet leSet one := by
    refine ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), fun p hp ↦ (ZFSet.mem_sep.mp hp).1,
      fun a ha ↦ (hleIff a a).mpr ⟨ha, ha, (ZFSet.mem_insert_iff.mp ha).imp id fun haP ↦
        ⟨haP, haP, hRefl a (ZFSet.mem_sep.mp haP).1⟩⟩,
      fun a ha b hb c hc hab hbc ↦ ?_,
      fun a ha ↦ (hleIff a T).mpr ⟨ha, ZFSet.mem_insert_iff.mpr (.inl rfl), .inl rfl⟩⟩
    obtain ⟨_, _, h1⟩ := (hleIff a b).mp hab
    obtain ⟨_, _, h2⟩ := (hleIff b c).mp hbc
    refine (hleIff a c).mpr ⟨ha, hc, ?_⟩
    rcases h2 with rfl | ⟨hbP, hcP, hcb⟩
    · exact .inl rfl
    · rcases h1 with rfl | ⟨haP, _, hba⟩
      · exact (hTnotP hbP).elim
      · exact .inr ⟨haP, hcP, hTrans c (ZFSet.mem_sep.mp hcP).1 b (ZFSet.mem_sep.mp hbP).1
          a (ZFSet.mem_sep.mp haP).1 hcb hba⟩
  have hCCC : M.HasModelCCC pSet leSet one := by
    refine hM.hasModelCCC_iff_countable.mpr ⟨hPoset, hpSetM, hleSetM, hTM, fun A hAM hAp hAnti ↦ ?_⟩
    by_cases hTA : T ∈ A
    · have hAeq : A = {T} := ZFSet.ext fun x ↦
        ⟨fun hxA ↦ ZFSet.mem_singleton.mpr (by_contra fun hxT ↦
          hAnti x hxA T hTA hxT ⟨x, hAp hxA, hPoset.2.2.1 x (hAp hxA), hPoset.2.2.2.2 x (hAp hxA)⟩),
         fun hx ↦ ZFSet.mem_singleton.mp hx ▸ hTA⟩
      rw [hAeq]
      refine ⟨hrud.singleton_mem hTM, {ZFSet.pair T ∅},
        hrud.singleton_mem (hrud.pair_mem hTM hrud.empty_mem), ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩,
        fun x₁ hx₁ x₂ hx₂ _ _ _ ↦
          (ZFSet.mem_singleton.mp hx₁).trans (ZFSet.mem_singleton.mp hx₂).symm⟩
      · rw [ZFSet.mem_singleton.mp hp]
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl,
          Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos⟩
      · rw [ZFSet.mem_singleton.mp hx]
        exact ⟨∅, ZFSet.mem_singleton.mpr rfl,
          fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩
    · have hAP : A ⊆ Pruned := fun x hxA ↦ (ZFSet.mem_insert_iff.mp (hAp hxA)).resolve_left
        fun h ↦ hTA (h ▸ hxA)
      refine hAntiCnt A hAM (fun x hx ↦ (ZFSet.mem_sep.mp (hAP hx)).1) fun x hx y hy hxy hRxy ↦ ?_
      exact hAnti x hx y hy hxy ⟨y, hAp hy, (hleIff y x).mpr ⟨hAp hy, hAp hx,
        .inr ⟨hAP hy, hAP hx, hRxy⟩⟩, hPoset.2.2.1 y (hAp hy)⟩
  -- Step 6: Internal tree height function `ht : T → (ω₁)^M` inside `M`.
  have hHtEx : ∀ t ∈ T, ∃ ξ < M.modelOmegaOne, ∃ f ∈ M,
      ZFSet.IsZFOrdRelIso f ξ.toZFSet (pred t) Rstrict := fun t htT ↦ by
    have htM := htr.mem_of_mem hTM htT
    obtain ⟨ξ, hξM, f, hfM, hf⟩ := hZF.exists_ord_relIso_internal (hpredM t htM) hRsM
      (fun x hx y hy z hz hxy hyz ↦ (hRsIff x z).mpr ⟨fun hxz ↦
        ((hRsIff x y).mp hxy).1 (hAntiSym x (ZFSet.mem_sep.mp hx).1 y (ZFSet.mem_sep.mp hy).1
          ((hRsIff x y).mp hxy).2 (hxz ▸ ((hRsIff y z).mp hyz).2)),
        hTrans x (ZFSet.mem_sep.mp hx).1 y (ZFSet.mem_sep.mp hy).1 z (ZFSet.mem_sep.mp hz).1
          ((hRsIff x y).mp hxy).2 ((hRsIff y z).mp hyz).2⟩)
      (fun x hx y hy ↦ by
        by_cases hxy : x = y
        · exact .inr (.inl hxy)
        · rcases hLinPred t htT x (ZFSet.mem_sep.mp hx).1 y (ZFSet.mem_sep.mp hy).1
            (ZFSet.mem_sep.mp hx).2.2 (ZFSet.mem_sep.mp hy).2.2 with h1 | h2
          · exact .inl ((hRsIff x y).mpr ⟨hxy, h1⟩)
          · exact .inr (.inr ((hRsIff y x).mpr ⟨Ne.symm hxy, h2⟩)))
      fun S hSM hSsub hSne ↦ by
        obtain ⟨m, hmS, hmMin⟩ := hWfPred t htT S hSM
          (fun x hx ↦ (ZFSet.mem_sep.mp (hSsub hx)).1)
          (fun x hx ↦ (ZFSet.mem_sep.mp (hSsub hx)).2) hSne
        exact ⟨m, hmS, fun y hyS hRym ↦
          hmMin y hyS ((hRsIff y m).mp hRym).1 ((hRsIff y m).mp hRym).2⟩
    have hpredCnt : M.IsModelCountable (pred t) := hChainCnt (pred t) (hpredM t htM)
      ZFSet.sep_subset fun x hx y hy ↦ hLinPred t htT x (ZFSet.mem_sep.mp hx).1
        y (ZFSet.mem_sep.mp hy).1 (ZFSet.mem_sep.mp hx).2.2 (ZFSet.mem_sep.mp hy).2.2
    have hξCnt : M.IsModelCountable ξ.toZFSet :=
      hZF.isModelCountable_of_inj hξM hfM hf.isZFBijection.isZFInjection hpredCnt
    have hξLt : ξ < M.modelOmegaOne := by
      by_contra hge
      obtain ⟨_, g, hgM, hg⟩ := hξCnt
      exact hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω1Spec.2.1 hω1Spec.1
        ⟨ZFSet.funcRestrict g M.modelOmegaOne.toZFSet, hZF.funcRestrict_mem hgM hω1M,
          hg.restrict fun u hu ↦ by
            obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le (le_of_not_gt hge))⟩
    exact ⟨ξ, hξLt, f, hfM, hf⟩
  have hdefPred : M.StDef 2 (fun xs ↦ ∀ x : M, x.1 ∈ (xs 1).1 ↔
      x.1 ∈ T ∧ x.1 ≠ (xs 0).1 ∧ ZFSet.pair x.1 (xs 0).1 ∈ R) :=
    StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
    StDef.all ((StDef.of_mem 0 2).iff ((StDef.of_mem_const 0 ⟨T, hTM⟩).and
      (((StDef.of_eq 0 1).not).and (stDef_pairMem_const htr ⟨R, hRM⟩ 0 1))))
  have hpredEq : ∀ t s : M, (∀ x : M, x.1 ∈ s.1 ↔ x.1 ∈ T ∧ x.1 ≠ t.1 ∧ ZFSet.pair x.1 t.1 ∈ R) ↔
      s.1 = pred t.1 := fun t s ↦ ⟨fun h ↦ ZFSet.ext fun x ↦ by
    rw [ZFSet.mem_sep]
    exact ⟨fun hx ↦ (h ⟨x, htr.mem_of_mem s.2 hx⟩).mp hx,
      fun hx ↦ (h ⟨x, htr.mem_of_mem hTM hx.1⟩).mpr hx⟩, fun h x ↦ by simp [h, pred]⟩
  let ht := (T.prod M.modelOmegaOne.toZFSet).sep fun p ↦ ∃ t ξ s f : M,
    t.1 ∈ T ∧ ξ.1 ∈ M.modelOmegaOne.toZFSet ∧ s.1 = pred t.1 ∧
    ZFSet.IsZFOrdRelIso f.1 ξ.1 s.1 Rstrict ∧ p = ZFSet.pair t.1 ξ.1
  have hhtM : ht ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine exists_congr fun t ↦ exists_congr fun ξ ↦ exists_congr fun s ↦ exists_congr fun f ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (hpredEq t s).symm Iff.rfl) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 3 ⟨T, hTM⟩).and <| (StDef.of_mem_const 2 ⟨_, hω1M⟩).and <|
        (hdefPred.relabel ![3, 1]).and <|
        ((((isDef_isOrdRelIso htr).relabel ![1, 2, 3, 0]).fix
          ⟨Rstrict, hRsM⟩).relabel ![0, 2, 1]).and
        ((isDef_isPair htr).relabel ![3, 2, 4]))))).sep_mem htr hcomp (hrud.prod_mem hTM hω1M)
  have hhtIff : ∀ t α, ZFSet.pair t α ∈ ht ↔ t ∈ T ∧ α ∈ M.modelOmegaOne.toZFSet ∧
      ∃ f ∈ M, ZFSet.IsZFOrdRelIso f α (pred t) Rstrict := fun t α ↦ by
    simp only [ht, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨⟨htT, hα⟩, _, _, _, f, _, _, hsEq, hf, hpEq⟩ ↦ ?_, fun ⟨htT, hα, f, hfM, hf⟩ ↦
      ⟨⟨htT, hα⟩, ⟨t, htr.mem_of_mem hTM htT⟩, ⟨α, htr.mem_of_mem hω1M hα⟩,
        ⟨_, hpredM t (htr.mem_of_mem hTM htT)⟩, ⟨f, hfM⟩, htT, hα, rfl, hf, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
    exact ⟨htT, hα, f.1, f.2, hsEq ▸ hf⟩
  have hhtFunc : ZFSet.IsFunc T M.modelOmegaOne.toZFSet ht := by
    refine ⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun t htT ↦ ?_⟩
    obtain ⟨ξ, hξ, f, hfM, hf⟩ := hHtEx t htT
    exact ⟨ξ.toZFSet, (hhtIff t _).mpr ⟨htT, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ, f, hfM, hf⟩,
      fun β hβ ↦ let ⟨_, _, g, _, hg⟩ := (hhtIff t β).mp hβ; (hg.unique hf).1⟩
  have hhtStrict : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ZFSet.pair x y ∈ R → ∀ α β,
      ZFSet.pair x α ∈ ht → ZFSet.pair y β ∈ ht → α ∈ β := fun x hx y hy hxy hRxy α β hxa hyb ↦ by
    obtain ⟨_, _, fx, _, hfx⟩ := (hhtIff x α).mp hxa
    obtain ⟨_, _, fy, _, hfy⟩ := (hhtIff y β).mp hyb
    have hxPred : x ∈ pred y := ZFSet.mem_sep.mpr ⟨hx, hxy, hRxy⟩
    obtain ⟨γ, hγβ, hγx⟩ := hfy.2.2.1 x hxPred
    have hsub : pred x ⊆ pred y := fun z hz ↦ by
      obtain ⟨hzT, hzx, hzxR⟩ := ZFSet.mem_sep.mp hz
      exact ZFSet.mem_sep.mpr ⟨hzT,
        fun hzy ↦ hzx (hzy.trans (hAntiSym x hx y hy hRxy (hzy ▸ hzxR)).symm),
        hTrans z hzT x hx y hy hzxR hRxy⟩
    have hγsub : γ ⊆ β := fun u hu ↦ hfy.1.isTransitive.mem_trans hu hγβ
    let fy' := ZFSet.funcRestrict fy γ
    have hIso : ZFSet.IsZFOrdRelIso fy' γ (pred x) Rstrict := by
      refine ⟨hfy.1.mem hγβ, ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun z hz ↦ ?_,
        fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
      · obtain ⟨hpfy, u, huγ, v, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hp
        have hvPred := (ZFSet.pair_mem_prod.mp (hfy.2.1.1 hpfy)).2
        have hvx := (hfy.2.2.2 u (hγsub huγ) γ hγβ v hvPred x hxPred hpfy hγx).mp huγ
        exact ZFSet.pair_mem_prod.mpr ⟨huγ, ZFSet.mem_sep.mpr
          ⟨(ZFSet.mem_sep.mp hvPred).1, (hRsIff v x).mp hvx⟩⟩
      · obtain ⟨v, huv, hvu⟩ := hfy.2.1.2 u (hγsub hu)
        exact ⟨v, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨huv, hu⟩,
          fun w hw ↦ hvu w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩
      · obtain ⟨u, huβ, huz⟩ := hfy.2.2.1 z (hsub hz)
        have huγ : u ∈ γ := (hfy.2.2.2 u huβ γ hγβ z (hsub hz) x hxPred huz hγx).mpr
          ((hRsIff z x).mpr (ZFSet.mem_sep.mp hz).2)
        exact ⟨u, huγ, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨huz, huγ⟩⟩
      · exact hfy.2.2.2 u₁ (hγsub hu₁) u₂ (hγsub hu₂) v₁ (hsub hv₁) v₂ (hsub hv₂)
          (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
    exact (hfx.unique hIso).1 ▸ hγβ
  -- Step 7: Dense sets `D_α = {t ∈ Pruned | ht(t) ≥ α}` for `α < (ω₁)^M`.
  let Dof : ZFSet.{u} → ZFSet.{u} := fun α ↦
    Pruned.sep fun t ↦ ∃ β : M, ZFSet.pair t β.1 ∈ ht ∧ (α = β.1 ∨ α ∈ β.1)
  have hDofM : ∀ α ∈ M, Dof α ∈ M := fun α hαM ↦
    (StDef.congr (fun xs ↦ by simp [Subtype.ext_iff, eq_comm]) <|
      StDef.ex ((stDef_pairMem_const htr ⟨ht, hhtM⟩ 1 0).and
        ((StDef.of_const_eq 0 ⟨α, hαM⟩).or (StDef.of_const_mem ⟨α, hαM⟩ 0)))).sep_mem htr
      hcomp hPrunedM
  have hDofDense : ∀ α ∈ M.modelOmegaOne.toZFSet, IsModelDenseSubset pSet leSet (Dof α) :=
    fun α hαω1 ↦ by
      have hαM := htr.mem_of_mem hω1M hαω1
      refine ⟨fun x hx ↦ ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_sep.mp hx).1), fun p hp ↦ ?_⟩
      have hfromP : ∀ t ∈ Pruned, ∃ d ∈ Dof α, ZFSet.pair d t ∈ leSet := fun t htP ↦ by
        have htT := (ZFSet.mem_sep.mp htP).1
        have htUnc : ¬ M.IsModelCountable (above t) := (ZFSet.mem_sep.mp htP).2
        let Low := T.sep fun s ↦ ∃ β : M, ZFSet.pair s β.1 ∈ ht ∧ β.1 ∈ α
        have hLowM : Low ∈ M :=
          (StDef.ex ((stDef_pairMem_const htr ⟨ht, hhtM⟩ 1 0).and
            (StDef.of_mem_const 0 ⟨α, hαM⟩))).sep_mem htr hcomp hTM
        have hLowCnt : M.IsModelCountable Low := by
          obtain ⟨αo, hαo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hαω1
          have hαCnt : M.IsModelCountable αo.toZFSet :=
            hM.isModelCountable_iff_lt_modelOmegaOne.mpr
              ⟨hαM, αo, hαo, ZFSet.funcId _, hZF.funcId_mem hαM,
                (ZFSet.isZFBijection_funcId _).isZFInjection⟩
          let lev : ZFSet.{u} → ZFSet.{u} := fun β ↦ T.sep fun s ↦ ZFSet.pair s β ∈ ht
          have hlevM : ∀ β ∈ M, lev β ∈ M := fun β hβM ↦
            ((stDef_pairMem_const htr ⟨ht, hhtM⟩ 1 0).fix ⟨β, hβM⟩).sep_mem htr hcomp hTM
          have hdefLev : M.StDef 2 (fun xs ↦ ∀ s : M, s.1 ∈ (xs 1).1 ↔
              s.1 ∈ T ∧ ZFSet.pair s.1 (xs 0).1 ∈ ht) :=
            StDef.all ((StDef.of_mem 0 2).iff
              ((StDef.of_mem_const 0 ⟨T, hTM⟩).and (stDef_pairMem_const htr ⟨ht, hhtM⟩ 0 1)))
          have hlevEq : ∀ β L : M, (∀ s : M, s.1 ∈ L.1 ↔ s.1 ∈ T ∧ ZFSet.pair s.1 β.1 ∈ ht) ↔
              L.1 = lev β.1 := fun β L ↦ ⟨fun h ↦ ZFSet.ext fun s ↦ by
            rw [ZFSet.mem_sep]
            exact ⟨fun hs ↦ (h ⟨s, htr.mem_of_mem L.2 hs⟩).mp hs,
              fun hs ↦ (h ⟨s, htr.mem_of_mem hTM hs.1⟩).mpr hs⟩, fun h s ↦ by simp [h, lev]⟩
          obtain ⟨ℒ, hℒM, hℒ⟩ := hdefLev.replacement hZF.satisfiesReplacement hαM fun β _ ↦
            ⟨⟨_, hlevM β.1 β.2⟩, (hlevEq β _).mpr rfl, fun L hL ↦ Subtype.ext ((hlevEq β L).mp hL)⟩
          have hℒIff : ∀ L, L ∈ ℒ ↔ ∃ β ∈ αo.toZFSet, L = lev β := fun L ↦ by
            rw [hℒ]
            refine ⟨fun ⟨hLM, β, hβ, hEq⟩ ↦ ⟨β.1, hβ, (hlevEq β ⟨L, hLM⟩).mp hEq⟩,
              fun ⟨β, hβ, hEq⟩ ↦ ⟨hEq ▸ hlevM β (htr.mem_of_mem hαM hβ),
                ⟨β, htr.mem_of_mem hαM hβ⟩, hβ,
                (hlevEq _ ⟨L, hEq ▸ hlevM β (htr.mem_of_mem hαM hβ)⟩).mpr hEq⟩⟩
          -- Map each `L ∈ ℒ` to the least `β ∈ αo.toZFSet` with `L = lev β` to inject `ℒ ↪ αo`.
          let emb := (ℒ.prod αo.toZFSet).sep fun q ↦ ∃ L β : M,
            L.1 ∈ ℒ ∧ β.1 ∈ αo.toZFSet ∧ L.1 = lev β.1 ∧
            (∀ γ : M, γ.1 ∈ β.1 → L.1 ≠ lev γ.1) ∧ q = ZFSet.pair L.1 β.1
          have hembM : emb ∈ M :=
            (StDef.congr (fun xs ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
              refine exists_congr fun L ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
                and_congr_right fun _ ↦ and_congr (hlevEq β L).symm
                  (and_congr_left fun _ ↦ forall_congr' fun γ ↦ imp_congr_right fun _ ↦
                    not_congr (hlevEq γ L).symm)) <|
              StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨ℒ, hℒM⟩).and <|
                (StDef.of_mem_const 0 ⟨_, hαM⟩).and <| (hdefLev.relabel ![0, 1]).and <|
                (StDef.all ((StDef.of_mem 0 1).imp (hdefLev.relabel ![0, 2]).not)).and
                ((isDef_isPair htr).relabel ![1, 0, 2])))).sep_mem htr hcomp
              (hrud.prod_mem hℒM hαM)
          have hembInj : ZFSet.IsZFInjection ℒ αo.toZFSet emb := by
            refine ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun L hL ↦ ?_⟩,
              fun L₁ _ L₂ _ β h1 h2 ↦ ?_⟩
            · let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < αo ∧ L = lev ξ.toZFSet}
              obtain ⟨β₀, hβ₀, hLEq⟩ := (hℒIff L).mp hL
              obtain ⟨ξ₀, hξ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ₀
              have hSne : S.Nonempty := ⟨ξ₀, hξ₀, hLEq⟩
              let ξ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
              obtain ⟨hξα, hLξ⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
              have hξMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα
              have hmin : ∀ γ : M, γ.1 ∈ ξ.toZFSet → L ≠ lev γ.1 := fun γ hγξ hEq ↦ by
                obtain ⟨ζ, hζξ, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγξ
                exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
                  ⟨hζξ.trans hξα, hγEq ▸ hEq⟩ hζξ
              refine ⟨ξ.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hL, hξMem⟩,
                ⟨L, htr.mem_of_mem hℒM hL⟩, ⟨_, htr.mem_of_mem hαM hξMem⟩, hL, hξMem, hLξ, hmin,
                rfl⟩, fun β' hβ' ↦ ?_⟩
              obtain ⟨_, L', β'', _, hβ'', hL'', hmin', hpEq⟩ := ZFSet.mem_sep.mp hβ'
              obtain ⟨eL, eβ⟩ := ZFSet.pair_injective hpEq
              obtain ⟨ζ, hζα, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ''
              rw [eβ, ← hβEq]
              rcases lt_trichotomy ζ ξ with hlt | rfl | hgt
              · exact (hmin ⟨_, htr.mem_of_mem hαM hβ''⟩
                  (hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (eL.trans hL'')).elim
              · rfl
              · exact (hmin' ⟨_, htr.mem_of_mem hαM hξMem⟩
                  (hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (eL.symm.trans hLξ)).elim
            · obtain ⟨_, L₁', β₁', _, _, h1Eq, _, hp1⟩ := ZFSet.mem_sep.mp h1
              obtain ⟨_, L₂', β₂', _, _, h2Eq, _, hp2⟩ := ZFSet.mem_sep.mp h2
              obtain ⟨eL1, eβ1⟩ := ZFSet.pair_injective hp1
              obtain ⟨eL2, eβ2⟩ := ZFSet.pair_injective hp2
              rw [eL1, eL2, h1Eq, h2Eq, eβ1.symm.trans eβ2]
          have hℒcnt : M.IsModelCountable ℒ := hZF.isModelCountable_of_inj hℒM hembM hembInj hαCnt
          have hLowSub : Low ⊆ ℒ.sUnion := fun s hs ↦ by
            obtain ⟨hsT, β, hsβ, hβα⟩ := ZFSet.mem_sep.mp hs
            exact ZFSet.mem_sUnion.mpr ⟨lev β.1, (hℒIff _).mpr ⟨β.1, hβα, rfl⟩,
              ZFSet.mem_sep.mpr ⟨hsT, hsβ⟩⟩
          exact hZF.isModelCountable_mono hLowM hLowSub <| hM.isModelCountable_sUnion hℒcnt
            fun L hL ↦ by
              obtain ⟨β, hβα, rfl⟩ := (hℒIff L).mp hL
              refine hAntiCnt (lev β) (hlevM β (htr.mem_of_mem hαM hβα)) ZFSet.sep_subset
                fun x hx y hy hxy hRxy ↦ ZFSet.mem_irrefl β
                  (hhtStrict x (ZFSet.mem_sep.mp hx).1 y (ZFSet.mem_sep.mp hy).1 hxy hRxy β β
                    (ZFSet.mem_sep.mp hx).2 (ZFSet.mem_sep.mp hy).2)
        let U := (above t).sep fun s ↦ ∃ β : M, ZFSet.pair s β.1 ∈ ht ∧ (α = β.1 ∨ α ∈ β.1)
        have hUM : U ∈ M :=
          (StDef.congr (fun xs ↦ by simp [Subtype.ext_iff, eq_comm]) <|
            StDef.ex ((stDef_pairMem_const htr ⟨ht, hhtM⟩ 1 0).and
              ((StDef.of_const_eq 0 ⟨α, hαM⟩).or (StDef.of_const_mem ⟨α, hαM⟩ 0)))).sep_mem
            htr hcomp (haboveM t (htr.mem_of_mem hTM htT))
        have hUUnc : ¬ M.IsModelCountable U := fun hUcnt ↦ by
          have habSub : above t ⊆ U ∪ Low := fun s hs ↦ by
            have hsT := (ZFSet.mem_sep.mp hs).1
            obtain ⟨β, hsβ, _⟩ := hhtFunc.2 s hsT
            have hβω1 := (ZFSet.pair_mem_prod.mp (hhtFunc.1 hsβ)).2
            have hβM := htr.mem_of_mem hω1M hβω1
            obtain ⟨αo, _, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp hαω1
            obtain ⟨βo, _, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβω1
            rcases lt_trichotomy βo αo with hlt | rfl | hgt
            · exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_sep.mpr ⟨hsT, ⟨β, hβM⟩, hsβ,
                hαEq ▸ hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩))
            · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_sep.mpr ⟨hs, ⟨β, hβM⟩, hsβ,
                .inl (hαEq.symm.trans hβEq)⟩))
            · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_sep.mpr ⟨hs, ⟨β, hβM⟩, hsβ,
                .inr (hαEq ▸ hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)⟩))
          exact htUnc (hZF.isModelCountable_mono (haboveM t (htr.mem_of_mem hTM htT)) habSub
            (hM.isModelCountable_union hUcnt hLowCnt))
        have hexM : ∃ m ∈ U, ¬ M.IsModelCountable (above m) := by
          by_contra hall
          exact hUUnc (hCountOfMin U hUM (fun s hs ↦ (ZFSet.mem_sep.mp (ZFSet.mem_sep.mp hs).1).1)
            fun m hmU _ ↦ by_contra fun hUnc ↦ hall ⟨m, hmU, hUnc⟩)
        obtain ⟨m, hmU, hmUnc⟩ := hexM
        obtain ⟨hmAb, β, hmβ, hαβ⟩ := ZFSet.mem_sep.mp hmU
        obtain ⟨hmT, htmR⟩ := ZFSet.mem_sep.mp hmAb
        have hmP : m ∈ Pruned := ZFSet.mem_sep.mpr ⟨hmT, hmUnc⟩
        exact ⟨m, ZFSet.mem_sep.mpr ⟨hmP, β, hmβ, hαβ⟩,
          (hleIff m t).mpr ⟨ZFSet.mem_insert_iff.mpr (.inr hmP),
            ZFSet.mem_insert_iff.mpr (.inr htP), .inr ⟨hmP, htP, htmR⟩⟩⟩
      rcases ZFSet.mem_insert_iff.mp hp with rfl | hpP
      · obtain ⟨d, hdD, _⟩ := hfromP t₀ ht₀P
        exact ⟨d, hdD, hPoset.2.2.2.2 d (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_sep.mp hdD).1))⟩
      · exact hfromP p hpP
  -- Step 8: Collect `𝒟 = {D_α | α < (ω₁)^M}` and apply `hFA`.
  have hdefD : M.StDef 2 (fun xs ↦ ∀ t : M, t.1 ∈ (xs 1).1 ↔
      t.1 ∈ Pruned ∧ ∃ β : M, ZFSet.pair t.1 β.1 ∈ ht ∧ ((xs 0).1 = β.1 ∨ (xs 0).1 ∈ β.1)) :=
    StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
    StDef.all ((StDef.of_mem 0 2).iff ((StDef.of_mem_const 0 ⟨Pruned, hPrunedM⟩).and
      (StDef.ex ((stDef_pairMem_const htr ⟨ht, hhtM⟩ 1 0).and
        ((StDef.of_eq 2 0).or (StDef.of_mem 2 0))))))
  have hDEq : ∀ α D : M, (∀ t : M, t.1 ∈ D.1 ↔ t.1 ∈ Pruned ∧
      ∃ β : M, ZFSet.pair t.1 β.1 ∈ ht ∧ (α.1 = β.1 ∨ α.1 ∈ β.1)) ↔ D.1 = Dof α.1 := fun α D ↦
    ⟨fun h ↦ ZFSet.ext fun t ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun htD ↦ (h ⟨t, htr.mem_of_mem D.2 htD⟩).mp htD,
        fun htP ↦ (h ⟨t, htr.mem_of_mem hPrunedM htP.1⟩).mpr htP⟩, fun h t ↦ by simp [h, Dof]⟩
  obtain ⟨𝒟, h𝒟M, h𝒟⟩ := hdefD.replacement hZF.satisfiesReplacement hω1M fun α _ ↦
    ⟨⟨_, hDofM α.1 α.2⟩, (hDEq α _).mpr rfl, fun D hD ↦ Subtype.ext ((hDEq α D).mp hD)⟩
  have h𝒟Iff : ∀ D, D ∈ 𝒟 ↔ ∃ α ∈ M.modelOmegaOne.toZFSet, D = Dof α := fun D ↦ by
    rw [h𝒟]
    refine ⟨fun ⟨hDM, α, hα, hEq⟩ ↦ ⟨α.1, hα, (hDEq α ⟨D, hDM⟩).mp hEq⟩,
      fun ⟨α, hα, hEq⟩ ↦ ⟨hEq ▸ hDofM α (htr.mem_of_mem hω1M hα),
        ⟨α, htr.mem_of_mem hω1M hα⟩, hα,
        (hDEq _ ⟨D, hEq ▸ hDofM α (htr.mem_of_mem hω1M hα)⟩).mpr hEq⟩⟩
  let embD := (𝒟.prod M.modelOmegaOne.toZFSet).sep fun q ↦ ∃ D α : M,
    D.1 ∈ 𝒟 ∧ α.1 ∈ M.modelOmegaOne.toZFSet ∧ D.1 = Dof α.1 ∧
    (∀ γ : M, γ.1 ∈ α.1 → D.1 ≠ Dof γ.1) ∧ q = ZFSet.pair D.1 α.1
  have hembDM : embD ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine exists_congr fun D ↦ exists_congr fun α ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr (hDEq α D).symm
          (and_congr_left fun _ ↦ forall_congr' fun γ ↦ imp_congr_right fun _ ↦
            not_congr (hDEq γ D).symm)) <|
      StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨𝒟, h𝒟M⟩).and <|
        (StDef.of_mem_const 0 ⟨_, hω1M⟩).and <| (hdefD.relabel ![0, 1]).and <|
        (StDef.all ((StDef.of_mem 0 1).imp (hdefD.relabel ![0, 2]).not)).and
        ((isDef_isPair htr).relabel ![1, 0, 2])))).sep_mem htr hcomp (hrud.prod_mem h𝒟M hω1M)
  have hembDInj : ZFSet.IsZFInjection 𝒟 M.modelOmegaOne.toZFSet embD := by
    refine ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun D hD ↦ ?_⟩, fun D₁ _ D₂ _ α h1 h2 ↦ ?_⟩
    · let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < M.modelOmegaOne ∧ D = Dof ξ.toZFSet}
      obtain ⟨α₀, hα₀, hDEq0⟩ := (h𝒟Iff D).mp hD
      obtain ⟨ξ₀, hξ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα₀
      have hSne : S.Nonempty := ⟨ξ₀, hξ₀, hDEq0⟩
      let ξ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      obtain ⟨hξω1, hDξ⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hξMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξω1
      have hmin : ∀ γ : M, γ.1 ∈ ξ.toZFSet → D ≠ Dof γ.1 := fun γ hγξ hEq ↦ by
        obtain ⟨ζ, hζξ, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγξ
        exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hζξ.trans hξω1, hγEq ▸ hEq⟩ hζξ
      refine ⟨ξ.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hD, hξMem⟩,
        ⟨D, htr.mem_of_mem h𝒟M hD⟩, ⟨_, htr.mem_of_mem hω1M hξMem⟩, hD, hξMem, hDξ, hmin, rfl⟩,
        fun α' hα' ↦ ?_⟩
      obtain ⟨_, D', α'', _, hα'', hD'', hmin', hpEq⟩ := ZFSet.mem_sep.mp hα'
      obtain ⟨eD, eα⟩ := ZFSet.pair_injective hpEq
      obtain ⟨ζ, hζω1, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp hα''
      rw [eα, ← hαEq]
      rcases lt_trichotomy ζ ξ with hlt | rfl | hgt
      · exact (hmin ⟨_, htr.mem_of_mem hω1M hα''⟩
          (hαEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (eD.trans hD'')).elim
      · rfl
      · exact (hmin' ⟨_, htr.mem_of_mem hω1M hξMem⟩
          (hαEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (eD.symm.trans hDξ)).elim
    · obtain ⟨_, D₁', α₁', _, _, h1Eq, _, hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, D₂', α₂', _, _, h2Eq, _, hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eD1, eα1⟩ := ZFSet.pair_injective hp1
      obtain ⟨eD2, eα2⟩ := ZFSet.pair_injective hp2
      rw [eD1, eD2, h1Eq, h2Eq, eα1.symm.trans eα2]
  obtain ⟨G, hGM, hGF, hGmeet⟩ := hFA pSet leSet one hPoset hpSetM hleSetM hTM hCCC 𝒟 h𝒟M
    (fun D hD ↦ let ⟨α, hα, hEq⟩ := (h𝒟Iff D).mp hD; hEq ▸ hDofDense α hα)
    ⟨embD, hembDM, hembDInj⟩
  -- Step 9: `C = G ∩ Pruned` is a chain of unbounded height in `(ω₁)^M`, contradicting regularity.
  let C := G.sep fun x ↦ x ∈ Pruned
  have hCM : C ∈ M := (StDef.of_mem_const 0 ⟨Pruned, hPrunedM⟩).sep_mem htr hcomp hGM
  have hCCnt : M.IsModelCountable C :=
    hChainCnt C hCM (fun x hx ↦ (ZFSet.mem_sep.mp (ZFSet.mem_sep.mp hx).2).1) fun x hx y hy ↦ by
      obtain ⟨hxG, hxP⟩ := ZFSet.mem_sep.mp hx; obtain ⟨hyG, hyP⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨r, hrG, hrx, hry⟩ := hGF.2.2.2 x hxG y hyG
      obtain ⟨_, _, hxle⟩ := (hleIff r x).mp hrx
      obtain ⟨_, _, hyle⟩ := (hleIff r y).mp hry
      rcases hxle with h1 | ⟨hrP, _, hxr⟩
      · exact (hTnotP (h1 ▸ hxP)).elim
      · rcases hyle with h2 | ⟨_, _, hyr⟩
        · exact (hTnotP (h2 ▸ hyP)).elim
        · exact hLinPred r (ZFSet.mem_sep.mp hrP).1 x (ZFSet.mem_sep.mp hxP).1
            y (ZFSet.mem_sep.mp hyP).1 hxr hyr
  obtain ⟨_, injC, hinjCM, hinjC⟩ := hCCnt
  have hω1Lim := hZF.stSuccLimit_of_isInnerModelCardinal hω1Spec.1.le hω1Spec.2.1
  let bndF := (Ordinal.omega0.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun q ↦ ∃ n β : M,
    n.1 ∈ Ordinal.omega0.toZFSet ∧ β.1 ∈ M.modelOmegaOne.toZFSet ∧ q = ZFSet.pair n.1 β.1 ∧
    ((∃ x γ : M, x.1 ∈ C ∧ ZFSet.pair x.1 n.1 ∈ injC ∧ ZFSet.pair x.1 γ.1 ∈ ht ∧
        β.1 = insert γ.1 γ.1) ∨
      ((¬ ∃ x : M, x.1 ∈ C ∧ ZFSet.pair x.1 n.1 ∈ injC) ∧ β.1 = ∅))
  have hbndFM : bndF ∈ M :=
    (StDef.congr (fun xs ↦ by simp [Function.comp_apply, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
        (StDef.of_mem_const 0 ⟨_, hω1M⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        ((StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨C, hCM⟩).and <|
          (stDef_pairMem_const htr ⟨injC, hinjCM⟩ 1 3).and <|
          (stDef_pairMem_const htr ⟨ht, hhtM⟩ 1 0).and <|
          (isDef_isInsert htr).relabel ![0, 0, 2]))).or
          (((StDef.ex ((StDef.of_mem_const 0 ⟨C, hCM⟩).and
            (stDef_pairMem_const htr ⟨injC, hinjCM⟩ 0 2))).not).and
            (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩))))).sep_mem htr hcomp
      (hrud.prod_mem hωM hω1M)
  have hbndFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet bndF := by
    refine ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun n hnω ↦ ?_⟩
    have hnM := htr.mem_of_mem hωM hnω
    by_cases hex : ∃ x ∈ C, ZFSet.pair x n ∈ injC
    · obtain ⟨x, hxC, hxn⟩ := hex
      have hxT := (ZFSet.mem_sep.mp (ZFSet.mem_sep.mp hxC).2).1
      obtain ⟨γ, hxγ, _⟩ := hhtFunc.2 x hxT
      have hγω1 := (ZFSet.pair_mem_prod.mp (hhtFunc.1 hxγ)).2
      obtain ⟨γo, hγo, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγω1
      have hγsω1 : insert γ γ ∈ M.modelOmegaOne.toZFSet :=
        hγEq ▸ (Ordinal.toZFSet_add_one γo).symm ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (hω1Lim.succ_lt hγo)
      refine ⟨insert γ γ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hγsω1⟩,
        ⟨n, hnM⟩, ⟨insert γ γ, htr.mem_of_mem hω1M hγsω1⟩, hnω, hγsω1, rfl,
        .inl ⟨⟨x, htr.mem_of_mem hCM hxC⟩, ⟨γ, htr.mem_of_mem hω1M hγω1⟩, hxC, hxn, hxγ, rfl⟩⟩,
        fun β' hβ' ↦ ?_⟩
      obtain ⟨_, n', β'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hβ'
      obtain ⟨en, eβ⟩ := ZFSet.pair_injective hpEq
      rcases hdisj with ⟨x', γ', hx'C, hx'n, hx'γ', hβEq⟩ | ⟨hno, _⟩
      · have hxEq : x'.1 = x := hinjC.2 x'.1 hx'C x hxC n (en ▸ hx'n) hxn
        have hγEq' : γ'.1 = γ := (hhtFunc.2 x hxT).unique (hxEq ▸ hx'γ') hxγ
        rw [eβ, hβEq, hγEq']
      · exact (hno ⟨⟨x, htr.mem_of_mem hCM hxC⟩, hxC, en.symm ▸ hxn⟩).elim
    · have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet :=
        Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.omega0_pos.trans hω1Spec.1)
      refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, h0ω1⟩,
        ⟨n, hnM⟩, ⟨∅, hrud.empty_mem⟩, hnω, h0ω1, rfl,
        .inr ⟨fun ⟨x, hxC, hxn⟩ ↦ hex ⟨x.1, hxC, hxn⟩, rfl⟩⟩, fun β' hβ' ↦ ?_⟩
      obtain ⟨_, n', β'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hβ'
      obtain ⟨en, eβ⟩ := ZFSet.pair_injective hpEq
      rcases hdisj with ⟨x', _, hx'C, hx'n, _, _⟩ | ⟨_, hβ0⟩
      · exact (hex ⟨x'.1, hx'C, en ▸ hx'n⟩).elim
      · exact eβ.trans hβ0
  obtain ⟨α₀, hα₀ω1, hα₀Bnd⟩ :=
    hZF.bdd_of_isInnerModelRegularCardinal hω1Reg hω1Spec.1 hbndFM hbndFunc
  have hα₀Mem : α₀.toZFSet ∈ M.modelOmegaOne.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₀ω1
  obtain ⟨d, hdG, hdD⟩ := hGmeet (Dof α₀.toZFSet) ((h𝒟Iff _).mpr ⟨α₀.toZFSet, hα₀Mem, rfl⟩)
  obtain ⟨hdP, γ, hdγ, hα₀γ⟩ := ZFSet.mem_sep.mp hdD
  have hdC : d ∈ C := ZFSet.mem_sep.mpr ⟨hdG, hdP⟩
  obtain ⟨n, hdn, _⟩ := hinjC.1.2 d hdC
  have hnω := (ZFSet.pair_mem_prod.mp (hinjC.1.1 hdn)).2
  have hγω1 := (ZFSet.pair_mem_prod.mp (hhtFunc.1 hdγ)).2
  obtain ⟨γo, hγo, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγω1
  have hγsω1 : insert γ.1 γ.1 ∈ M.modelOmegaOne.toZFSet :=
    hγEq ▸ (Ordinal.toZFSet_add_one γo).symm ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (hω1Lim.succ_lt hγo)
  have hbndMem : ZFSet.pair n (insert γ.1 γ.1) ∈ bndF :=
    ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hγsω1⟩, ⟨n, htr.mem_of_mem hωM hnω⟩,
      ⟨insert γ.1 γ.1, htr.mem_of_mem hω1M hγsω1⟩, hnω, hγsω1, rfl,
      .inl ⟨⟨d, htr.mem_of_mem hCM hdC⟩, γ, hdC, hdn, hdγ, rfl⟩⟩
  have hlt : insert γ.1 γ.1 ∈ α₀.toZFSet := hα₀Bnd n hnω (insert γ.1 γ.1) hbndMem
  have hγsLt : γo + 1 < α₀ := Ordinal.toZFSet_mem_toZFSet_iff.mp
    (by rw [Ordinal.toZFSet_add_one, hγEq]; exact hlt)
  have hα₀le : α₀ ≤ γo := by
    rcases hα₀γ with hEq | hMem
    · exact le_of_eq (Ordinal.toZFSet_injective (hEq.trans hγEq.symm))
    · exact le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp (hγEq ▸ hMem))
  exact (lt_add_one γo).not_ge (hγsLt.le.trans hα₀le)

end ModelSuslin

end ZFClass
