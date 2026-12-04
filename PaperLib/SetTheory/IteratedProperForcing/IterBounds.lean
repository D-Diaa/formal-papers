module

public import PaperLib.SetTheory.IteratedProperForcing.CountableIter

/-!
# Countable-Support Iteration: Supercompact Rank-Slice and Cardinality Bounds

When `κ` is supercompact in a transitive `ZFC` model `M`, this module establishes the rank-slice
and cardinality bounds for the length-`κ` countable-support iteration `F`:

1. **Stage bounds below `κ`**:
   - `IsClassCSIter.mem_rankSlice_of_isModelSupercompact`: for every `α < κ`,
     `csPoset F α`, `csLe F α`, `csStageQ F α`, `csStageLe F α ∈ rankSlice M κ` with
     `M`-cardinality `< κ`.
2. **Successor-stage collapse specification**:
   - `IsClassCSIter.succ_stage_spec`: every successor stage `β + 1 < κ` uses `forcedCollapseLe`
     with `CoversColNames`.
3. **Top-stage (`κ`) bounds**:
   - `IsClassCSIter.restrict_kappa_isFunc`: `F ↾ κ : κ → rankSlice M κ`.
   - `IsClassCSIter.exists_lt_mem_csPoset_of_mem_kappa`: every condition in `P_κ` lies in some
     `P_γ` (`γ < κ`).
   - `IsClassCSIter.csPoset_kappa_subset_rankSlice`, `IsClassCSIter.csPoset_kappa_modelCard_le`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

section IterBoundsHelpers

private theorem isInnerModelCardinal_max3 {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {a b : Ordinal.{u}} (ha : M.IsInnerModelCardinal a) (hb : M.IsInnerModelCardinal b) :
    M.IsInnerModelCardinal (max Ordinal.omega0 (max a b)) := by
  rcases le_total a b with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total Ordinal.omega0 b with h2 | h2
    · rw [max_eq_right h2]; exact hb
    · rw [max_eq_left h2]; exact hM.isInnerModelCardinal_omega0
  · rw [max_eq_left h1]
    rcases le_total Ordinal.omega0 a with h2 | h2
    · rw [max_eq_right h2]; exact ha
    · rw [max_eq_left h2]; exact hM.isInnerModelCardinal_omega0

private theorem colSliceOrd_lt_of_isModelSupercompact {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ δ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hδκ : δ < κ) :
    colSliceOrd om1 δ.toZFSet < κ := by
  have hlimκ := hM.isZFModel.pfa_isSuccLim_card hκ.1.le hκ.2.1
  have hmaxLt : max om1.rank δ < κ :=
    max_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hom1V).1) hδκ
  have hsuccN : ∀ n : ℕ, ∀ γ < κ, γ + (n : Ordinal.{u}) < κ := by
    intro n
    induction n with
    | zero => intro γ hγ; simpa using hγ
    | succ n ihn =>
      intro γ hγ
      have h1 := hlimκ.succ_lt (ihn γ hγ)
      rw [Order.succ_eq_add_one, add_assoc] at h1
      simpa [Nat.cast_succ] using h1
  have hEq8 : colSliceOrd om1 δ.toZFSet = max om1.rank δ + ((8 : ℕ) : Ordinal.{u}) := by
    change max om1.rank δ.toZFSet.rank + 8 = max om1.rank δ + ((8 : ℕ) : Ordinal.{u})
    rw [Ordinal.rank_toZFSet, Nat.cast_ofNat]
  rw [hEq8]
  exact hsuccN 8 (max om1.rank δ) hmaxLt

/-- Injectivity of `ZFSet.checkName ∅`. -/
theorem checkName_empty_injective {x y : ZFSet.{u}}
    (h : ZFSet.checkName (∅ : ZFSet.{u}) x = ZFSet.checkName (∅ : ZFSet.{u}) y) : x = y := by
  have hx := ZFSet.nameVal_checkName
    (one := (∅ : ZFSet.{u})) (G := {∅}) (Set.mem_singleton ∅) x
  have hy := ZFSet.nameVal_checkName
    (one := (∅ : ZFSet.{u})) (G := {∅}) (Set.mem_singleton ∅) y
  rw [← hx, ← hy, h]

/-- Helper: `forcedCollapseLe` stays inside `rankSlice M κ` when its inputs do and `κ` is
supercompact in `M`. -/
private theorem forcedCollapseLe_mem_rankSlice_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet leSet om1 β Q enum : ZFSet.{u}}
    (hpV : pSet ∈ rankSlice M κ) (hleV : leSet ∈ rankSlice M κ)
    (hom1V : om1 ∈ rankSlice M κ) (hβV : β ∈ rankSlice M κ)
    (hQV : Q ∈ rankSlice M κ) (henumV : enum ∈ rankSlice M κ)
    (hom1 : om1.IsOrdinal) (hβ : β.IsOrdinal) (henum : ZFSet.IsZFPartialFunc enum)
    (hpCard : M.modelCard pSet < κ) (hQCard : M.modelCard Q < κ) :
    forcedCollapseLe M pSet leSet om1 β Q enum ∈ rankSlice M κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hVtr := rankSlice_isTransitive htr κ
  have hpM := (mem_rankSlice_iff.mp hpV).2
  have hleM := (mem_rankSlice_iff.mp hleV).2
  have hom1M := (mem_rankSlice_iff.mp hom1V).2
  have hβM := (mem_rankSlice_iff.mp hβV).2
  have hQM := (mem_rankSlice_iff.mp hQV).2
  have henumM := (mem_rankSlice_iff.mp henumV).2
  have hleDM := hzf.forcedCollapseLe_mem hpM hleM hom1M hβM hQM henumM hom1 hβ henum
  have hSubV : forcedCollapseLe M pSet leSet om1 β Q enum ⊆ rankSlice M κ := fun w hw ↦ by
    obtain ⟨a, haQ, b, hbQ, p, hpP, rfl, _⟩ := mem_forcedCollapseLe_iff.mp hw
    have habV := pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 (hVtr Q hQV haQ) (hVtr Q hQV hbQ)
    have hchkV := checkName_mem_rankSlice hM hκ.1 hκ.2.1 habV
    exact pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 hchkV (hVtr pSet hpV hpP)
  have hCard : M.modelCard (forcedCollapseLe M pSet leSet om1 β Q enum) < κ := by
    let T := (Q.prod Q).prod pSet
    have hTM : T ∈ M := hrud.prod_mem (hrud.prod_mem hQM hQM) hpM
    have hTCard : M.modelCard T < κ := by
      let μ := max Ordinal.omega0 (max (M.modelCard Q) (M.modelCard pSet))
      have hμlt : μ < κ := max_lt hκ.1 (max_lt hQCard hpCard)
      have hμCard : M.IsInnerModelCardinal μ :=
        isInnerModelCardinal_max3 hM (hM.isInnerModelCardinal_modelCard hQM)
          (hM.isInnerModelCardinal_modelCard hpM)
      have hQQ : M.modelCard (Q.prod Q) ≤ μ :=
        hM.modelCard_prod_le hQM hQM (le_max_left _ _) hμCard
          ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _))
      exact (hM.modelCard_prod_le (hrud.prod_mem hQM hQM) hpM (le_max_left _ _) hμCard hQQ
        ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hμlt
    have hDef : ModelDef M 1 fun xs ↦
        ∃ a b p : M, a.1 ∈ Q ∧ b.1 ∈ Q ∧ p.1 ∈ pSet ∧
          (xs 0).1 = ZFSet.pair
            (ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a.1 b.1)) p.1)
            (ZFSet.pair (ZFSet.pair a.1 b.1) p.1) := by
      refine ModelDef.congr (fun xs ↦ ?_) <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          (ModelDef.of_mem_const 2 ⟨Q, hQM⟩).and <|
          (ModelDef.of_mem_const 1 ⟨Q, hQM⟩).and <|
          (ModelDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
          ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![3, 2, 0]).and <|
          ModelDef.ex <| ((uDef_hasCheckName.toModelDef htr).relabel ![1, 0]).and <|
          ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 3, 0]).and <|
          ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![3, 4, 0]).and <|
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 7])
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, b, p, ha, hb, hp, hw⟩
        have habM := hrud.pair_mem a.2 b.2
        have hcM := hzf.pfa_check_mem hrud.empty_mem habM
        exact ⟨a, b, p, ha, hb, hp, ⟨_, habM⟩, rfl, ⟨_, hcM⟩,
          (hasCheckName_iff_eq hzf habM).mpr rfl,
          ⟨_, hrud.pair_mem hcM p.2⟩, rfl, ⟨_, hrud.pair_mem habM p.2⟩, rfl, hw⟩
      · rintro ⟨a, b, p, ha, hb, hp, ab, hab, c, hc, w1, hw1, w2, hw2, hw⟩
        rw [hab] at hc hw2
        rw [hw1, hw2, (hasCheckName_iff_eq hzf (hrud.pair_mem a.2 b.2)).mp hc] at hw
        exact ⟨a, b, p, ha, hb, hp, hw⟩
    let L := forcedCollapseLe M pSet leSet om1 β Q enum
    let g := (L.prod T).sep fun w ↦
      ∃ a b p : M, a.1 ∈ Q ∧ b.1 ∈ Q ∧ p.1 ∈ pSet ∧
        w = ZFSet.pair (ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a.1 b.1)) p.1)
          (ZFSet.pair (ZFSet.pair a.1 b.1) p.1)
    have hgM : g ∈ M := hDef.sep_mem htr hzf.satisfiesComprehension (hrud.prod_mem hleDM hTM)
    have hgInj : ZFSet.IsZFInjection L T g := by
      refine ⟨⟨fun w hw ↦ (ZFSet.mem_sep.mp hw).1, fun x hx ↦ ?_⟩,
        fun x₁ _ x₂ _ y h1 h2 ↦ ?_⟩
      · obtain ⟨a, haQ, b, hbQ, p, hpP, rfl, _⟩ := mem_forcedCollapseLe_iff.mp hx
        have haM := htr.mem_of_mem hQM haQ
        have hbM := htr.mem_of_mem hQM hbQ
        have hpM' := htr.mem_of_mem hpM hpP
        have hyT : ZFSet.pair (ZFSet.pair a b) p ∈ T :=
          ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haQ, hbQ⟩, hpP⟩
        refine ⟨ZFSet.pair (ZFSet.pair a b) p,
          ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hyT⟩,
            ⟨a, haM⟩, ⟨b, hbM⟩, ⟨p, hpM'⟩, haQ, hbQ, hpP, rfl⟩, fun y' hy' ↦ ?_⟩
        obtain ⟨_, a', b', p', _, _, _, hEq⟩ := ZFSet.mem_sep.mp hy'
        obtain ⟨hL, hR⟩ := ZFSet.pair_injective hEq
        obtain ⟨hcEq, hpEq⟩ := ZFSet.pair_injective hL
        have habEq : ZFSet.pair a b = ZFSet.pair a'.1 b'.1 := checkName_empty_injective hcEq
        rw [hR, ← habEq, ← hpEq]
      · obtain ⟨_, a₁, b₁, p₁, _, _, _, hEq1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, a₂, b₂, p₂, _, _, _, hEq2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨hx1, hy1⟩ := ZFSet.pair_injective hEq1
        obtain ⟨hx2, hy2⟩ := ZFSet.pair_injective hEq2
        obtain ⟨habEq, hpEq⟩ := ZFSet.pair_injective (hy1.symm.trans hy2)
        rw [hx1, hx2, habEq, hpEq]
    exact ((hM.modelCard_le_iff_exists_injection hleDM hTM).mpr ⟨g, hgM, hgInj⟩).trans_lt hTCard
  exact hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hleDM hSubV hCard

end IterBoundsHelpers

section IterSupercompactBounds

/-- For supercompact `κ` in `M`, every stage `α < κ` of the countable-support iteration lies in
`rankSlice M κ` with `M`-cardinality `< κ`. -/
theorem IsClassCSIter.mem_rankSlice_of_isModelSupercompact {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 E ℓ F : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hEM : E ∈ M) (hFM : F ∈ M)
    (hom1 : om1.IsOrdinal) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    ∀ α < κ,
      csPoset F α.toZFSet ∈ rankSlice M κ ∧
      csLe F α.toZFSet ∈ rankSlice M κ ∧
      csStageQ F α.toZFSet ∈ rankSlice M κ ∧
      csStageLe F α.toZFSet ∈ rankSlice M κ ∧
      M.modelCard (csPoset F α.toZFSet) < κ ∧
      M.modelCard (csStageQ F α.toZFSet) < κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hVtr := rankSlice_isTransitive htr κ
  have hκOrd := ZFSet.isOrdinal_toZFSet κ
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact hκOrd.mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hom1M := (mem_rankSlice_iff.mp hom1V).2
  have hlimκ := hzf.pfa_isSuccLim_card hκ.1.le hκ.2.1
  have hCardV : ∀ x ∈ rankSlice M κ, M.modelCard x < κ := fun x hx ↦
    (hM.modelCard_le_of_subset (mem_rankSlice_iff.mp hx).2
      (hzf.pfa_rSlice_mem (hzf.pfa_rank_mem (mem_rankSlice_iff.mp hx).2)) fun z hz ↦
        mem_rankSlice_iff.mpr
          ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hz),
           htr.mem_of_mem (mem_rankSlice_iff.mp hx).2 hz⟩).trans_lt
      (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ
        (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hx).1))
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hακ
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκ.2.1.1
    have hαA : α.toZFSet ∈ insert κ.toZFSet κ.toZFSet :=
      ZFSet.mem_insert_iff.mpr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ))
    have hαSub : α.toZFSet ⊆ insert κ.toZFSet κ.toZFSet := fun x hx ↦ by
      obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact ZFSet.mem_insert_iff.mpr
        (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβα.trans hακ)))
    have hst := hF.stage_mem hαA
    have hPosEq := (hasCSPoset_iff_eq hzf (hzf.zfRestrict_mem hFM hαM) hst.1 hst.2.1).mp
      (hF.hasCSPoset_at hαA)
    let B := csCoordSpace M (ZFSet.zfRestrict F α.toZFSet)
    have hBM : B ∈ M := hzf.csCoordSpace_mem (hzf.zfRestrict_mem hFM hαM)
    have hBsubV : B ⊆ rankSlice M κ := fun z hz ↦ by
      obtain ⟨β, Pβ, leβ, Qβ, leDotβ, σ, hst', hσ, rfl⟩ := mem_csCoordSpace_iff.mp hz
      obtain ⟨hβα, rfl, rfl, rfl, rfl⟩ := (hF.isStageAt_restrict_iff hαSub).mp hst'
      obtain ⟨δ, hδα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβα
      obtain ⟨hPV, _, hQV, _, _, _⟩ := ih δ hδα (hδα.trans hακ)
      have hSV := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPV hQV
      exact pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1
        (ord_mem_rankSlice (hzf.ord_mem_of_lt (hδα.trans hακ) hκ.2.1.1) (hδα.trans hακ))
        (hVtr _ hSV hσ)
    have hBCard : M.modelCard B < κ := by
      have hStageF : ModelDef M 5 fun xs ↦
          IsStageAt F (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 :=
        (uDef_isStageAt.toModelDef htr).fix ⟨F, hFM⟩
      have hFdef : ModelDef M 2 fun xs ↦
          ∃ Pβ leβ Qβ leDotβ S : M,
            IsStageAt F (xs 0).1 Pβ.1 leβ.1 Qβ.1 leDotβ.1 ∧
            HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧
            (xs 1).1 = ({(xs 0).1} : ZFSet.{u}).prod S.1 := by
        refine ModelDef.congr (fun xs ↦ ?_) <|
          ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
            (hStageF.relabel ![5, 4, 3, 2, 1]).and <|
            ((uDef_hasOrdNameSpace.toModelDef htr).relabel ![4, 2, 0]).and <|
            ModelDef.ex <| ((uDef_isUpair.toModelDef htr).relabel ![6, 6, 0]).and <|
              ((uDef_isProd.toModelDef htr).relabel ![0, 1, 7])
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨Pβ, leβ, Qβ, leDotβ, S, hst', hS, hY⟩
          exact ⟨Pβ, leβ, Qβ, leDotβ, S, hst', hS,
            ⟨{(xs 0).1}, hrud.singleton_mem (xs 0).2⟩, (ZFSet.pair_eq_singleton _).symm, hY⟩
        · rintro ⟨Pβ, leβ, Qβ, leDotβ, S, hst', hS, s, hs, hY⟩
          rw [ZFSet.pair_eq_singleton] at hs
          exact ⟨Pβ, leβ, Qβ, leDotβ, S, hst', hS, hs ▸ hY⟩
      obtain ⟨Img, hImgM, hImgSpec⟩ :=
        ModelDef.replacement (R := fun x y : M ↦ ∃ Pβ leβ Qβ leDotβ S : M,
            IsStageAt F x.1 Pβ.1 leβ.1 Qβ.1 leDotβ.1 ∧ HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧
            y.1 = ({x.1} : ZFSet.{u}).prod S.1)
          hzf.satisfiesReplacement hαM hFdef fun x hx ↦ by
            have hxA := hαSub hx
            have hstx := hF.stage_mem hxA
            have hSxM := hzf.ordNameSpace_mem hstx.1 hstx.2.2.1
            refine ⟨⟨({x.1} : ZFSet.{u}).prod (ordNameSpace M (csPoset F x.1) (csStageQ F x.1)),
                hrud.prod_mem (hrud.singleton_mem x.2) hSxM⟩,
              ⟨⟨_, hstx.1⟩, ⟨_, hstx.2.1⟩, ⟨_, hstx.2.2.1⟩, ⟨_, hstx.2.2.2⟩,
                ⟨_, hSxM⟩, hF.isStageAt_self hxA,
                (hasOrdNameSpace_iff_eq hzf hstx.1 hstx.2.2.1 hSxM).mpr rfl, rfl⟩,
              fun y hy ↦ ?_⟩
            obtain ⟨Pβ, leβ, Qβ, leDotβ, S, hst', hS, hyEq⟩ := hy
            have hPEq := csPoset_of_isStageAt hF.1 hst'
            have hQEq := csStageQ_of_isStageAt hF.1 hst'
            have hSEq := (hasOrdNameSpace_iff_eq hzf Pβ.2 Qβ.2 S.2).mp hS
            exact Subtype.ext (by dsimp only; rw [hyEq, hSEq, ← hPEq, ← hQEq])
      have hBEq : B = ZFSet.sUnion Img := by
        ext z
        rw [mem_csCoordSpace_iff, ZFSet.mem_sUnion]
        constructor
        · rintro ⟨β, Pβ, leβ, Qβ, leDotβ, σ, hst', hσ, rfl⟩
          obtain ⟨hβα, rfl, rfl, rfl, rfl⟩ := (hF.isStageAt_restrict_iff hαSub).mp hst'
          have hβM := htr.mem_of_mem hαM hβα
          have hstβ := hF.stage_mem (hαSub hβα)
          have hSβM := hzf.ordNameSpace_mem hstβ.1 hstβ.2.2.1
          have hYM := hrud.prod_mem (hrud.singleton_mem hβM) hSβM
          exact ⟨_, (hImgSpec _).mpr ⟨hYM, ⟨β, hβM⟩, hβα,
            ⟨_, hstβ.1⟩, ⟨_, hstβ.2.1⟩, ⟨_, hstβ.2.2.1⟩, ⟨_, hstβ.2.2.2⟩,
            ⟨_, hSβM⟩, hF.isStageAt_self (hαSub hβα),
            (hasOrdNameSpace_iff_eq hzf hstβ.1 hstβ.2.2.1 hSβM).mpr rfl, rfl⟩,
            ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hσ⟩⟩
        · rintro ⟨Y, hYImg, hzY⟩
          obtain ⟨_, β, hβα, Pβ, leβ, Qβ, leDotβ, S, hst', hS, hYEq⟩ :=
            (hImgSpec Y).mp hYImg
          dsimp only at hYEq
          rw [hYEq] at hzY
          obtain ⟨a, ha, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp hzY
          rw [ZFSet.mem_singleton.mp ha]
          rw [(hasOrdNameSpace_iff_eq hzf Pβ.2 Qβ.2 S.2).mp hS] at hσ
          exact ⟨β.1, Pβ.1, leβ.1, Qβ.1, leDotβ.1, σ,
            isStageAt_zfRestrict_iff.mpr ⟨hst', hβα⟩, hσ, rfl⟩
      have hImgCard : M.modelCard Img < κ := by
        let g := (α.toZFSet.prod Img).sep fun w ↦
          ∃ Pβ leβ Qβ leDotβ S : M,
            IsStageAt F (zfFst w) Pβ.1 leβ.1 Qβ.1 leDotβ.1 ∧
            HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧
            zfSnd w = ({zfFst w} : ZFSet.{u}).prod S.1
        have hGdef' : ModelDef M 1 fun xs ↦
            ∃ x y : M, (xs 0).1 = ZFSet.pair x.1 y.1 ∧
              ∃ Pβ leβ Qβ leDotβ S : M,
                IsStageAt F x.1 Pβ.1 leβ.1 Qβ.1 leDotβ.1 ∧
                HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧ y.1 = ({x.1} : ZFSet.{u}).prod S.1 :=
          ModelDef.ex <| ModelDef.ex <|
            ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hFdef.relabel ![1, 0])
        have hgEq : g = (α.toZFSet.prod Img).sep fun w ↦
            ∃ x y : M, w = ZFSet.pair x.1 y.1 ∧
              ∃ Pβ leβ Qβ leDotβ S : M,
                IsStageAt F x.1 Pβ.1 leβ.1 Qβ.1 leDotβ.1 ∧
                HasOrdNameSpace M Pβ.1 Qβ.1 S.1 ∧ y.1 = ({x.1} : ZFSet.{u}).prod S.1 := by
          ext w
          simp only [g, ZFSet.mem_sep]
          refine and_congr_right fun hw ↦ ?_
          obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hw
          simp only [zfFst_pair, zfSnd_pair]
          exact ⟨fun h ↦
              ⟨⟨x, htr.mem_of_mem hαM hx⟩, ⟨y, htr.mem_of_mem hImgM hy⟩, rfl, h⟩,
            fun ⟨x', y', hEq, h⟩ ↦ by
              obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact h⟩
        have hgM : g ∈ M := hgEq ▸ hGdef'.sep_mem htr hzf.satisfiesComprehension
          (hrud.prod_mem hαM hImgM)
        have hgFunc : ZFSet.IsFunc α.toZFSet Img g := by
          refine ⟨fun w hw ↦ (ZFSet.mem_sep.mp hw).1, fun x hx ↦ ?_⟩
          have hxA := hαSub hx; have hstx := hF.stage_mem hxA
          have hxM := htr.mem_of_mem hαM hx
          have hSxM := hzf.ordNameSpace_mem hstx.1 hstx.2.2.1
          have hYM := hrud.prod_mem (hrud.singleton_mem hxM) hSxM
          have hYImg : ({x} : ZFSet.{u}).prod (ordNameSpace M (csPoset F x) (csStageQ F x)) ∈
              Img :=
            (hImgSpec _).mpr ⟨hYM, ⟨x, hxM⟩, hx, ⟨_, hstx.1⟩, ⟨_, hstx.2.1⟩,
              ⟨_, hstx.2.2.1⟩, ⟨_, hstx.2.2.2⟩, ⟨_, hSxM⟩, hF.isStageAt_self hxA,
              (hasOrdNameSpace_iff_eq hzf hstx.1 hstx.2.2.1 hSxM).mpr rfl, rfl⟩
          refine ⟨_, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hYImg⟩,
            ⟨_, hstx.1⟩, ⟨_, hstx.2.1⟩, ⟨_, hstx.2.2.1⟩, ⟨_, hstx.2.2.2⟩,
            ⟨_, hSxM⟩, by rw [zfFst_pair]; exact hF.isStageAt_self hxA,
            (hasOrdNameSpace_iff_eq hzf hstx.1 hstx.2.2.1 hSxM).mpr rfl,
            by rw [zfFst_pair, zfSnd_pair]⟩, fun y' hy' ↦ ?_⟩
          obtain ⟨_, Pβ, leβ, Qβ, leDotβ, S, hst', hS, hyEq⟩ := ZFSet.mem_sep.mp hy'
          rw [zfFst_pair] at hst' hyEq; rw [zfSnd_pair] at hyEq
          rw [hyEq, (hasOrdNameSpace_iff_eq hzf Pβ.2 Qβ.2 S.2).mp hS,
            ← csPoset_of_isStageAt hF.1 hst', ← csStageQ_of_isStageAt hF.1 hst']
        have hgSurj : ∀ y ∈ Img, ∃ x ∈ α.toZFSet, ZFSet.pair x y ∈ g := fun y hy ↦ by
          obtain ⟨_, x, hx, Pβ, leβ, Qβ, leDotβ, S, hst', hS, hyEq⟩ := (hImgSpec y).mp hy
          exact ⟨x.1, hx, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩,
            Pβ, leβ, Qβ, leDotβ, S, by rw [zfFst_pair]; exact hst', hS,
            by rw [zfFst_pair, zfSnd_pair]; exact hyEq⟩⟩
        exact ((hM.modelCard_le_of_surjection hαM hImgM hgM hgFunc hgSurj).trans
          (hM.modelCard_toZFSet_le hαM)).trans_lt hακ
      rw [hBEq]
      refine hM.modelCard_sUnion_lt_of_isModelSupercompact hκ hImgM hImgCard fun Y hYImg ↦ ?_
      obtain ⟨_, β, hβα, Pβ, leβ, Qβ, leDotβ, S, hst', hS, hYEq⟩ := (hImgSpec Y).mp hYImg
      obtain ⟨δ, hδα, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβα
      obtain ⟨hPV, _, hQV, _, _, _⟩ := ih δ hδα (hδα.trans hακ)
      have hSV := hM.ordNameSpace_mem_rankSlice_of_isModelSupercompact hκ hPV hQV
      have hδM := hzf.ord_mem_of_lt (hδα.trans hακ) hκ.2.1.1
      have hδV := ord_mem_rankSlice hδM (hδα.trans hακ)
      have hYV : Y ∈ rankSlice M κ := by
        dsimp only at hYEq
        rw [hYEq, (hasOrdNameSpace_iff_eq hzf Pβ.2 Qβ.2 S.2).mp hS,
          ← csPoset_of_isStageAt hF.1 hst', ← csStageQ_of_isStageAt hF.1 hst', ← hβEq]
        refine hM.mem_rankSlice_of_subset_of_modelCard_lt hκ
          (hrud.prod_mem (hrud.singleton_mem hδM) (mem_rankSlice_iff.mp hSV).2)
          (fun w hw ↦ by
            obtain ⟨a, ha, s, hs, rfl⟩ := ZFSet.mem_prod.mp hw
            rw [ZFSet.mem_singleton.mp ha]
            exact pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 hδV (hVtr _ hSV hs))
          ?_
        have hSCard := hCardV _ hSV
        have h1ltω : (1 : Ordinal.{u}) < Ordinal.omega0 := by
          exact_mod_cast Ordinal.natCast_lt_omega0 1
        have h1Card : M.modelCard ({δ.toZFSet} : ZFSet.{u}) < κ := by
          have h1M : (1 : Ordinal.{u}).toZFSet ∈ M :=
            hzf.ord_mem_of_lt (h1ltω.trans hκ.1) hκ.2.1.1
          have hInj : ZFSet.IsZFInjection ({δ.toZFSet} : ZFSet.{u}) (1 : Ordinal.{u}).toZFSet
              {ZFSet.pair δ.toZFSet ∅} := by
            refine ⟨⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
            · rw [ZFSet.mem_singleton.mp hw]
              exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, by
                rw [← Ordinal.toZFSet_zero]
                exact Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one⟩
            · rw [ZFSet.mem_singleton.mp ha]
              exact ⟨∅, ZFSet.mem_singleton.mpr rfl, fun y hy ↦
                (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩
            · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).1.trans
                (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).1.symm
          have hle1 : M.modelCard ({δ.toZFSet} : ZFSet.{u}) ≤ 1 :=
            ((hM.modelCard_le_iff_exists_injection (hrud.singleton_mem hδM) h1M).mpr
              ⟨_, hrud.singleton_mem (hrud.pair_mem hδM hrud.empty_mem), hInj⟩).trans
              (hM.modelCard_toZFSet_le h1M)
          exact hle1.trans_lt (h1ltω.trans hκ.1)
        let μ := max Ordinal.omega0 (max (M.modelCard ({δ.toZFSet} : ZFSet.{u}))
          (M.modelCard (ordNameSpace M (csPoset F δ.toZFSet) (csStageQ F δ.toZFSet))))
        have hμCard : M.IsInnerModelCardinal μ :=
          isInnerModelCardinal_max3 hM (hM.isInnerModelCardinal_modelCard (hrud.singleton_mem hδM))
            (hM.isInnerModelCardinal_modelCard (mem_rankSlice_iff.mp hSV).2)
        exact (hM.modelCard_prod_le (hrud.singleton_mem hδM) (mem_rankSlice_iff.mp hSV).2
          (le_max_left _ _) hμCard ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
          (max_lt hκ.1 (max_lt h1Card hSCard))
      exact hCardV Y hYV
    have hPsubPow : csPoset F α.toZFSet ⊆ M.powersetM B := by
      rw [hPosEq.1]; exact fun _ hp ↦ ZFSet.sep_subset hp
    have hPCard : M.modelCard (csPoset F α.toZFSet) < κ := by
      have hBCardC := hM.isInnerModelCardinal_modelCard hBM
      have h1 := hM.modelCard_le_of_subset hst.1 (hzf.powersetM_mem hBM) hPsubPow
      have h2 := hM.modelCard_powersetM_le_of_le hBM hBCardC.1
        (by rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hBCardC])
      exact (h1.trans h2).trans_lt (hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hBCard)
    have hPV : csPoset F α.toZFSet ∈ rankSlice M κ :=
      hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hst.1 (fun p hp ↦ by
        obtain ⟨hpB, hpM⟩ := mem_powersetM_iff.mp (hPsubPow hp)
        exact hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hpM
          (fun z hz ↦ hBsubV (hpB hz))
          ((hM.modelCard_le_of_subset hpM hBM hpB).trans_lt hBCard)) hPCard
    have hleV : csLe F α.toZFSet ∈ rankSlice M κ := by
      have hleSub : csLe F α.toZFSet ⊆ (csPoset F α.toZFSet).prod (csPoset F α.toZFSet) := by
        rw [hPosEq.1, hPosEq.2]; exact fun _ hw ↦ ZFSet.sep_subset hw
      have hleSubV : csLe F α.toZFSet ⊆ rankSlice M κ := fun w hw ↦ by
        obtain ⟨q, hq, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hleSub hw)
        exact pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 (hVtr _ hPV hq) (hVtr _ hPV hp)
      let μ := max Ordinal.omega0 (M.modelCard (csPoset F α.toZFSet))
      have hμCard : M.IsInnerModelCardinal μ := by
        rcases le_total Ordinal.omega0 (M.modelCard (csPoset F α.toZFSet)) with h | h
        · dsimp only [μ]; rw [max_eq_right h]; exact hM.isInnerModelCardinal_modelCard hst.1
        · dsimp only [μ]; rw [max_eq_left h]; exact hM.isInnerModelCardinal_omega0
      have hleCard : M.modelCard (csLe F α.toZFSet) < κ :=
        (hM.modelCard_le_of_subset hst.2.1 (hrud.prod_mem hst.1 hst.1) hleSub).trans_lt
          ((hM.modelCard_prod_le hst.1 hst.1 (le_max_left _ _) hμCard
            (le_max_right _ _) (le_max_right _ _)).trans_lt (max_lt hκ.1 hPCard))
      exact hM.mem_rankSlice_of_subset_of_modelCard_lt hκ hst.2.1 hleSubV hleCard
    have hQleV :
        csStageQ F α.toZFSet ∈ rankSlice M κ ∧ csStageLe F α.toZFSet ∈ rankSlice M κ := by
      obtain ⟨hpair, Pα, hPα, leα, hleα, Qα, hQα, leDotα, hleDα, hy, _, hcase⟩ :=
        hF.step_at hαA
      have hst' : IsStageAt F α.toZFSet Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
      rw [csPoset_of_isStageAt hF.1 hst'] at hPV hPCard
      rw [csLe_of_isStageAt hF.1 hst'] at hleV
      rw [csStageQ_of_isStageAt hF.1 hst', csStageLe_of_isStageAt hF.1 hst']
      have hTrivV : HasTrivStage M Qα leDotα →
          Qα ∈ rankSlice M κ ∧ leDotα ∈ rankSlice M κ := fun ht ↦ by
        obtain ⟨rfl, rfl⟩ := (hasTrivStage_iff_eq_of_isZFModel hzf).mp ht
        have h1ltω : (1 : Ordinal.{u}) < Ordinal.omega0 := by
          exact_mod_cast Ordinal.natCast_lt_omega0 1
        have h1V : (1 : Ordinal.{u}).toZFSet ∈ rankSlice M κ :=
          ord_mem_rankSlice (hzf.ord_mem_of_lt (h1ltω.trans hκ.1) hκ.2.1.1)
            (h1ltω.trans hκ.1)
        have heV : (∅ : ZFSet.{u}) ∈ rankSlice M κ :=
          empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hκ.1)
        have hchkV := checkName_mem_rankSlice hM hκ.1 hκ.2.1
          (pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 heV heV)
        have hwV := pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 hchkV heV
        have htrivEq := trivNameLe_one_eq.{u}
        refine ⟨h1V, ?_⟩
        rw [htrivEq]
        have hsingM := hrud.singleton_mem (mem_rankSlice_iff.mp hwV).2
        have hwr := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hwV).1
        have hsrk :
            ({ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) (ZFSet.pair ∅ ∅)) ∅} :
              ZFSet.{u}).rank ≤
              (ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair ∅ ∅)) ∅).rank + 1 :=
          ZFSet.subset_vonNeumann.mp fun z hz ↦ by
            rw [ZFSet.mem_singleton.mp hz]
            exact ZFSet.mem_vonNeumann.mpr (Order.lt_succ _)
        exact mem_rankSlice_iff.mpr
          ⟨ZFSet.mem_vonNeumann.mpr (hsrk.trans_lt (hlimκ.succ_lt hwr)), hsingM⟩
      rcases hcase with ⟨_, ht⟩ | ⟨β, hβα, _, hsucc⟩ | ⟨_, _, hlim⟩
      · exact hTrivV ht
      · obtain ⟨u, _, rfl, μ, _, hμEq, K, hKM, hK, enum, henumM, henum, hQ, hleD⟩ := hsucc
        obtain ⟨δ, hδα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβα
        have hδord := ZFSet.isOrdinal_toZFSet δ
        have hδM := hzf.ord_mem_of_lt (hδα.trans hακ) hκ.2.1.1
        have hδV := ord_mem_rankSlice hδM (hδα.trans hακ)
        have hμM := colSliceSet_mem_of_isOrdinal hzf hom1 hδord hom1M hδM
        have hμ' : μ = colSliceSet om1 δ.toZFSet :=
          hμEq.trans (colSliceSet_eq_succIter hom1 hδord).symm
        subst hμ'
        have hKEq : K = nameSlice M Pα (colSliceOrd om1 δ.toZFSet) :=
          (hasNameSlice_iff_eq hzf hPα hμM).mp hK
        subst hKEq
        have henumEq : enum = csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet)) :=
          (hasCSColEnum_iff_eq htr hEM henumM
            fun w hw ↦ htr.mem_of_mem (hzf.csColEnum_mem hEM hKM) hw).mp henum
        subst henumEq
        have hQEq : Qα = csColQ E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet)) :=
          (hasCSColQ_iff_eq htr hEM hQα
            fun ξ hξ ↦ htr.mem_of_mem (hzf.csColQ_mem hEM hKM) hξ).mp hQ
        subst hQEq
        have henumPf :
            ZFSet.IsZFPartialFunc (csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet))) :=
          csColEnum_isZFPartialFunc hEpf hEord
        have hleDEq : leDotα = forcedCollapseLe M Pα leα om1 δ.toZFSet
            (csColQ E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet)))
            (csColEnum E (nameSlice M Pα (colSliceOrd om1 δ.toZFSet))) :=
          (isClassForcedCollapseLe_iff_eq hzf hPα hleα hom1M hδM hQα hleDα
            hom1 hδord henumPf).mp hleD
        have hcolLt := colSliceOrd_lt_of_isModelSupercompact hM hκ hom1V (hδα.trans hακ)
        have hKV := hM.nameSlice_mem_rankSlice_of_isModelSupercompact hκ hPV hcolLt
        obtain ⟨hQV, henumV, hQCard⟩ :=
          hM.csCol_mem_rankSlice_of_isModelSupercompact hκ hEM hEBij hKV
        rw [hleDEq]
        exact ⟨hQV, forcedCollapseLe_mem_rankSlice_of_isModelSupercompact hM hκ
          hPV hleV hom1V hδV hQV henumV hom1 hδord henumPf hPCard hQCard⟩
      · rcases hlim with ⟨hℓmem, _⟩ | ⟨_, ht⟩
        · have hvV : ZFSet.pair Qα leDotα ∈ rankSlice M κ :=
            (ZFSet.pair_mem_prod.mp (hℓFunc.1 hℓmem)).2
          have hVtc := setClass_isTransitiveClass (rankSlice_isTransitive htr κ)
          exact ⟨pfa_pairL_mem hVtc hvV, pfa_pairR_mem hVtc hvV⟩
        · exact hTrivV ht
    exact ⟨hPV, hleV, hQleV.1, hQleV.2, hPCard, hCardV _ hQleV.1⟩

/-- Every successor stage `β + 1 < κ` uses the forced collapse poset with `CoversColNames`. -/
theorem IsClassCSIter.succ_stage_spec {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 E ℓ F : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hEM : E ∈ M) (hFM : F ∈ M)
    (hom1 : om1.IsOrdinal) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) {β : Ordinal.{u}} (hβ1 : β + 1 < κ) :
    let Pα := csPoset F (β + 1).toZFSet
    let leα := csLe F (β + 1).toZFSet
    let K := nameSlice M Pα (colSliceOrd om1 β.toZFSet)
    csStageQ F (β + 1).toZFSet = csColQ E K ∧
    csStageLe F (β + 1).toZFSet = forcedCollapseLe M Pα leα om1 β.toZFSet (csColQ E K)
      (csColEnum E K) ∧
    CoversColNames M Pα om1 β.toZFSet (csColQ E K) (csColEnum E K) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hEpf := hEBij.1.isZFPartialFunc
  have hEord : ∀ η ∈ ZFSet.pfaDm E, η.IsOrdinal := fun η hη ↦ by
    obtain ⟨y, hy⟩ := ZFSet.pfa_mem_dom_i.mp hη
    exact (ZFSet.isOrdinal_toZFSet κ).mem (ZFSet.pair_mem_prod.mp (hEBij.1.1 hy)).1
  have hom1M := (mem_rankSlice_iff.mp hom1V).2
  have hβlt : β < κ := (Order.lt_succ β).trans hβ1
  have hβM := hzf.ord_mem_of_lt hβlt hκ.2.1.1
  have hβord := ZFSet.isOrdinal_toZFSet β
  have hαA : (β + 1).toZFSet ∈ insert κ.toZFSet κ.toZFSet :=
    ZFSet.mem_insert_iff.mpr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ1))
  obtain ⟨hpair, Pα, hPα, leα, hleα, Qα, hQα, leDotα, hleDα, hy, _, hcase⟩ :=
    hF.step_at hαA
  have hst : IsStageAt F (β + 1).toZFSet Pα leα Qα leDotα := isStageAt_iff.mpr (hy ▸ hpair)
  have hPV := (hF.mem_rankSlice_of_isModelSupercompact hM hκ hom1V hEM hFM hom1 hEBij
    hℓFunc (β + 1) hβ1).1
  rw [csPoset_of_isStageAt hF.1 hst] at hPV
  have hαEq : (β + 1).toZFSet = insert β.toZFSet β.toZFSet := Ordinal.toZFSet_add_one β
  have hβmem : β.toZFSet ∈ (β + 1).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ β)
  rcases hcase with ⟨h0, _⟩ | ⟨β', hβ', hαEq', hsucc⟩ | ⟨_, hall, _⟩
  · exact (ZFSet.notMem_empty _ (h0 ▸ hβmem)).elim
  · have hβEq : β' = β.toZFSet :=
      ord_succ_injective ((ZFSet.isOrdinal_toZFSet _).mem hβ') hβord (hαEq'.symm.trans hαEq)
    subst hβEq
    obtain ⟨u, _, rfl, μ, _, hμEq, K, hKM, hK, enum, henumM, henum, hQ, hleD⟩ := hsucc
    have hμM := colSliceSet_mem_of_isOrdinal hzf hom1 hβord hom1M hβM
    have hμ' : μ = colSliceSet om1 β.toZFSet :=
      hμEq.trans (colSliceSet_eq_succIter hom1 hβord).symm
    subst hμ'
    have hKEq : K = nameSlice M Pα (colSliceOrd om1 β.toZFSet) :=
      (hasNameSlice_iff_eq hzf hPα hμM).mp hK
    subst hKEq
    have henumEq : enum = csColEnum E (nameSlice M Pα (colSliceOrd om1 β.toZFSet)) :=
      (hasCSColEnum_iff_eq htr hEM henumM
        fun w hw ↦ htr.mem_of_mem (hzf.csColEnum_mem hEM hKM) hw).mp henum
    subst henumEq
    have hQEq : Qα = csColQ E (nameSlice M Pα (colSliceOrd om1 β.toZFSet)) :=
      (hasCSColQ_iff_eq htr hEM hQα
        fun ξ hξ ↦ htr.mem_of_mem (hzf.csColQ_mem hEM hKM) hξ).mp hQ
    subst hQEq
    have henumPf :
        ZFSet.IsZFPartialFunc (csColEnum E (nameSlice M Pα (colSliceOrd om1 β.toZFSet))) :=
      csColEnum_isZFPartialFunc hEpf hEord
    have hleDEq : leDotα = forcedCollapseLe M Pα leα om1 β.toZFSet
        (csColQ E (nameSlice M Pα (colSliceOrd om1 β.toZFSet)))
        (csColEnum E (nameSlice M Pα (colSliceOrd om1 β.toZFSet))) :=
      (isClassForcedCollapseLe_iff_eq hzf hPα hleα hom1M hβM hQα hleDα
        hom1 hβord henumPf).mp hleD
    have hcolLt := colSliceOrd_lt_of_isModelSupercompact hM hκ hom1V hβlt
    have hKV := hM.nameSlice_mem_rankSlice_of_isModelSupercompact hκ hPV hcolLt
    have hKsubRan : nameSlice M Pα (colSliceOrd om1 β.toZFSet) ⊆ ZFSet.pfaRn E :=
      fun τ hτ ↦ by
        have hτV := rankSlice_isTransitive htr κ _ hKV hτ
        obtain ⟨η, _, hητ⟩ := hEBij.2.2 τ hτV
        exact ZFSet.pfa_mem_ran_i.mpr ⟨η, hητ⟩
    dsimp only
    rw [csPoset_of_isStageAt hF.1 hst, csLe_of_isStageAt hF.1 hst,
      csStageQ_of_isStageAt hF.1 hst, csStageLe_of_isStageAt hF.1 hst, hleDEq]
    exact ⟨rfl, rfl, coversColNames_csCol hzf hPα hom1M hβM hom1 hβord hEpf hEord hKsubRan⟩
  · exact (ZFSet.mem_irrefl (β + 1).toZFSet (hαEq ▸ hall β.toZFSet hβmem)).elim

/-- `F ↾ κ` is a function `κ → rankSlice M κ` in `M`. -/
theorem IsClassCSIter.restrict_kappa_isFunc {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 E ℓ F : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hEM : E ∈ M) (hFM : F ∈ M)
    (hom1 : om1.IsOrdinal) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    ZFSet.IsFunc κ.toZFSet (rankSlice M κ) (ZFSet.zfRestrict F κ.toZFSet) := by
  let hzf := hM.isZFModel
  refine ⟨fun w hw ↦ ?_, fun α hα ↦ ?_⟩
  · obtain ⟨hFw, α, hακ, y, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
    obtain ⟨γ, hγκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hακ
    have hγA : γ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hακ)
    have hst := hF.isStageAt_self hγA
    have hyEq : y = ZFSet.pair (ZFSet.pair (csPoset F γ.toZFSet) (csLe F γ.toZFSet))
        (ZFSet.pair (csStageQ F γ.toZFSet) (csStageLe F γ.toZFSet)) :=
      hF.1.2 γ.toZFSet y _ hFw hst
    obtain ⟨hPV, hleV, hQV, hleDV, _, _⟩ :=
      hF.mem_rankSlice_of_isModelSupercompact hM hκ hom1V hEM hFM hom1 hEBij
        hℓFunc γ hγκ
    rw [hyEq]
    exact ZFSet.pair_mem_prod.mpr ⟨hακ,
      pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1
        (pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 hPV hleV)
        (pair_mem_rankSlice_of_card hzf hκ.1 hκ.2.1 hQV hleDV)⟩
  · have hαA : α ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert_iff.mpr (.inr hα)
    exact ⟨ZFSet.zfApp F α,
      ZFSet.pair_mem_zfRestrict_iff.mpr ⟨ZFSet.pair_zfApp_mem (hF.zfDom_eq.symm ▸ hαA), hα⟩,
      fun y hy ↦ hF.1.2 α y _ (ZFSet.pair_mem_zfRestrict_iff.mp hy).1
        (ZFSet.pair_zfApp_mem (hF.zfDom_eq.symm ▸ hαA))⟩

/-- Every condition `p ∈ csPoset F κ` has support bounded below some `γ < κ`, hence belongs to
`csPoset F γ ⊆ rankSlice M κ`. -/
theorem IsClassCSIter.exists_lt_mem_csPoset_of_mem_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 E ℓ F p : ZFSet.{u}}
    (hFM : F ∈ M) (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F)
    (hp : p ∈ csPoset F κ.toZFSet) :
    ∃ γ < κ, p ∈ csPoset F γ.toZFSet := by
  let hzf := hM.isZFModel
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert κ.toZFSet κ.toZFSet
  obtain ⟨hpM, hpf, hdomSub, hcnt, hcoord⟩ :=
    (hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hκA).mp hp
  have hreg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  have hdomCard : M.modelCard (ZFSet.pfaDm p) < κ := by
    obtain ⟨hdomM, f, hfM, hfInj⟩ := hcnt
    exact (((hM.modelCard_le_iff_exists_injection hdomM hzf.pfa_omega0_mem).mpr
      ⟨f, hfM, hfInj⟩).trans (hM.modelCard_toZFSet_le hzf.pfa_omega0_mem)).trans_lt hκ.1
  obtain ⟨γ, hγκ, hdomγ⟩ :=
    hM.exists_bound_lt_of_isInnerModelRegularCardinal hreg (hzf.zfDom_mem hpM) hdomCard hdomSub
  have hγA : γ.toZFSet ∈ insert κ.toZFSet κ.toZFSet :=
    ZFSet.mem_insert_iff.mpr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ))
  refine ⟨γ, hγκ, (hF.mem_csPoset_iff hzf hFM (ZFSet.isOrdinal_toZFSet κ) hγA).mpr
    ⟨hpM, hpf, hdomγ, hcnt, fun β σ hβσ ↦ ?_⟩⟩
  exact ⟨hdomγ (ZFSet.pfa_mem_dom_i.mpr ⟨σ, hβσ⟩), (hcoord β σ hβσ).2⟩

theorem IsClassCSIter.csPoset_kappa_subset_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 E ℓ F : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hEM : E ∈ M) (hFM : F ∈ M)
    (hom1 : om1.IsOrdinal) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    csPoset F κ.toZFSet ⊆ rankSlice M κ := fun p hp ↦ by
  obtain ⟨γ, hγκ, hpγ⟩ := hF.exists_lt_mem_csPoset_of_mem_kappa hM hκ hFM hp
  have hPγV := (hF.mem_rankSlice_of_isModelSupercompact hM hκ hom1V hEM hFM hom1 hEBij
    hℓFunc γ hγκ).1
  exact rankSlice_isTransitive hM.isZFModel.isTransitiveClass κ _ hPγV hpγ

theorem IsClassCSIter.csPoset_kappa_modelCard_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {om1 E ℓ F : ZFSet.{u}}
    (hom1V : om1 ∈ rankSlice M κ) (hEM : E ∈ M) (hFM : F ∈ M)
    (hom1 : om1.IsOrdinal) (hEBij : ZFSet.IsZFBijection κ.toZFSet (rankSlice M κ) E)
    (hℓFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ)
    (hF : IsClassCSIter M om1 E ℓ κ.toZFSet F) :
    M.modelCard (csPoset F κ.toZFSet) ≤ κ := by
  have hκA : κ.toZFSet ∈ insert κ.toZFSet κ.toZFSet := ZFSet.mem_insert κ.toZFSet κ.toZFSet
  have h1 := hM.modelCard_le_of_subset (hF.stage_mem hκA).1
    (hM.isZFModel.pfa_rSlice_mem hκ.2.1.1)
    (hF.csPoset_kappa_subset_rankSlice hM hκ hom1V hEM hFM hom1 hEBij hℓFunc)
  rw [hM.modelCard_rankSlice_kappa_eq hκ] at h1
  exact h1

end IterSupercompactBounds

end ZFClass
