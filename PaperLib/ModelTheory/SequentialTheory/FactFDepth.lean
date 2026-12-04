module

public import PaperLib.ModelTheory.SequentialTheory.FactFBase

import TauCeti.ModelTheory.Semantics

/-!
# Definable Cut for Visser's Quantifier-Alternation Depth `starDepthCode`

This module constructs an arithmetic definable cut `seqCutDepth` on which Visser's
quantifier-alternation depths `(sigmaStarDepthCode, piStarDepthCode)` are uniquely computed by
formulas `sigmaDepthAt` and `piDepthAt` over any sequential theory `T` interpreting
`paMinusTheory`.

## Main declarations

- `FirstOrder.Language.seqLookupF`: `I`-extensional lookup predicate `seqLookupF I β`
  (`![d, c, w]`) via `extSeqFormula I β`.
- `FirstOrder.Language.sigmaDepthAt`, `FirstOrder.Language.piDepthAt`: binary formulas
  computing `sigmaStarDepthCode` and `piStarDepthCode` on bounded depth tables.
- `FirstOrder.Language.seqCutDepth`, `FirstOrder.Language.isDefinableCut_seqCutDepth`: a
  `T`-provable definable cut of `I` on which `sigmaDepthAt` and `piDepthAt` are total,
  `I`-extensional, uniquely functional, satisfy the syntactic depth recurrences for `impCodeF`,
  `allCodeF`, and atomic codes, and agree with `sigmaStarDepthCode` and `piStarDepthCode` on all
  standard numerals.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section DepthCut

universe u v w w'

/-- Formula asserting `d, c ∈ I.domSet` and some `d' =_I d` appears at index `c` of `w`
(`![d, c, w]`). -/
def seqLookupF {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  domTerm I 0 ⊓ domTerm I 1 ⊓
    ∃' (domTerm I 3 ⊓ eqTerms I 3 0 ⊓ subst3 (extSeqFormula I β) &3 &1 &2)

theorem realize_seqLookupF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (d c w : M) :
    (seqLookupF I β).Realize Empty.elim ![d, c, w] ↔
      d ∈ I.domSet M ∧ c ∈ I.domSet M ∧ ∃ d' ∈ I.domSet M,
        π d' = π d ∧ (extSeqFormula I β).Realize Empty.elim ![d', c, w] := by
  rw [seqLookupF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_domTerm_iff,
    realize_subst3_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have hd : ![d, c, w] 0 = d := rfl
  have hc : ![d, c, w] 1 = c := rfl
  rw [hd, hc, and_assoc]
  refine and_congr_right fun hdm ↦ and_congr_right fun _ ↦ exists_congr fun d' ↦ ?_
  have h0 : Fin.snoc (α := fun _ ↦ M) ![d, c, w] d' 0 = d := rfl
  have h1 : Fin.snoc (α := fun _ ↦ M) ![d, c, w] d' 1 = c := rfl
  have h2 : Fin.snoc (α := fun _ ↦ M) ![d, c, w] d' 2 = w := rfl
  have h3 : Fin.snoc (α := fun _ ↦ M) ![d, c, w] d' 3 = d' := rfl
  rw [h3, h1, h2, and_assoc]
  exact and_congr_right fun hd' ↦ and_congr_left fun _ ↦
    by rw [realize_eqTerms_iff hI 3 0 hd' hdm, h3, h0]

private def hasImpCodeF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) : L.BoundedFormula Empty 1 :=
  exsN 2 (domTerm I 1 ⊓ domTerm I 2 ⊓ transArith3 I impCodeF 1 2 0)

private lemma realize_hasImpCodeF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c : M} (hc : c ∈ I.domSet M) :
    (hasImpCodeF I).Realize Empty.elim ![c] ↔
      ∃ a b : N, impCodeF.Realize Empty.elim ![a, b, π c] := by
  rw [hasImpCodeF, realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff]
  constructor
  · rintro ⟨ys, ⟨ha, hb⟩, himp⟩
    rw [realize_transArith3_iff hI impCodeF 1 2 0 ha hb hc] at himp
    exact ⟨_, _, himp⟩
  · rintro ⟨a, b, himp⟩
    obtain ⟨am, ha, hπa⟩ := hI.surjOn_dom a
    obtain ⟨bm, hb, hπb⟩ := hI.surjOn_dom b
    refine ⟨![am, bm], ⟨ha, hb⟩, ?_⟩
    rw [realize_transArith3_iff hI impCodeF 1 2 0 ha hb hc]
    simpa [Fin.addCases, hπa, hπb] using himp

private def hasAllCodeF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) : L.BoundedFormula Empty 1 :=
  exsN 1 (domTerm I 1 ⊓ transArith2 I allCodeF 1 0)

private lemma realize_hasAllCodeF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c : M} (hc : c ∈ I.domSet M) :
    (hasAllCodeF I).Realize Empty.elim ![c] ↔
      ∃ a : N, allCodeF.Realize Empty.elim ![a, π c] := by
  rw [hasAllCodeF, realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff]
  constructor
  · rintro ⟨ys, ha, hall⟩
    rw [realize_transArith2_iff hI allCodeF 1 0 ha hc] at hall
    exact ⟨_, hall⟩
  · rintro ⟨a, hall⟩
    obtain ⟨am, ha, hπa⟩ := hI.surjOn_dom a
    refine ⟨![am], ha, ?_⟩
    rw [realize_transArith2_iff hI allCodeF 1 0 ha hc]
    simpa [Fin.addCases, hπa] using hall

private def depthCellCond {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 5 :=
  let impCase :=
    subst1 (hasImpCodeF I) &0 ⟹
      exsN 6 (domTerm I 5 ⊓ domTerm I 6 ⊓ domTerm I 7 ⊓ domTerm I 8 ⊓ domTerm I 9 ⊓
        domTerm I 10 ⊓ transArith3 I impCodeF 5 6 0 ⊓
        subst3 (seqLookupF I β) &7 &5 &1 ⊓
        subst3 (seqLookupF I β) &8 &5 &2 ⊓
        subst3 (seqLookupF I β) &9 &6 &1 ⊓
        subst3 (seqLookupF I β) &10 &6 &2 ⊓
        transArith3 I maxF 8 9 3 ⊓
        transArith3 I maxF 7 10 4)
  let allCase :=
    subst1 (hasAllCodeF I) &0 ⟹
      exsN 2 (domTerm I 5 ⊓ domTerm I 6 ⊓
        transArith2 I allCodeF 5 0 ⊓
        subst3 (seqLookupF I β) &6 &5 &2 ⊓
        transArith2 I max1SuccF 6 3 ⊓
        transArith2 I max1F 6 4)
  let atomCase :=
    (∼(subst1 (hasImpCodeF I) &0) ⊓ ∼(subst1 (hasAllCodeF I) &0)) ⟹
      (transArith1 I falsumCodeF 3 ⊓ transArith1 I falsumCodeF 4)
  impCase ⊓ allCase ⊓ atomCase

private def DepthCellProp {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (c ws wp ds dp : M) : Prop :=
  ((∃ a b : N, impCodeF.Realize Empty.elim ![a, b, π c]) →
      ∃ a b sa pa sb pb : M, a ∈ I.domSet M ∧ b ∈ I.domSet M ∧
        sa ∈ I.domSet M ∧ pa ∈ I.domSet M ∧ sb ∈ I.domSet M ∧ pb ∈ I.domSet M ∧
        impCodeF.Realize Empty.elim ![π a, π b, π c] ∧
        (seqLookupF I β).Realize Empty.elim ![sa, a, ws] ∧
        (seqLookupF I β).Realize Empty.elim ![pa, a, wp] ∧
        (seqLookupF I β).Realize Empty.elim ![sb, b, ws] ∧
        (seqLookupF I β).Realize Empty.elim ![pb, b, wp] ∧
        maxF.Realize Empty.elim ![π pa, π sb, π ds] ∧
        maxF.Realize Empty.elim ![π sa, π pb, π dp]) ∧
  ((∃ a : N, allCodeF.Realize Empty.elim ![a, π c]) →
      ∃ a pa : M, a ∈ I.domSet M ∧ pa ∈ I.domSet M ∧
        allCodeF.Realize Empty.elim ![π a, π c] ∧
        (seqLookupF I β).Realize Empty.elim ![pa, a, wp] ∧
        max1SuccF.Realize Empty.elim ![π pa, π ds] ∧
        max1F.Realize Empty.elim ![π pa, π dp]) ∧
  ((¬ (∃ a b : N, impCodeF.Realize Empty.elim ![a, b, π c]) ∧
      ¬ (∃ a : N, allCodeF.Realize Empty.elim ![a, π c])) →
      falsumCodeF.Realize Empty.elim ![π ds] ∧ falsumCodeF.Realize Empty.elim ![π dp])

private lemma realize_depthCellCond_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c ds dp : M} (hc : c ∈ I.domSet M)
    (hds : ds ∈ I.domSet M) (hdp : dp ∈ I.domSet M) (ws wp : M) :
    (depthCellCond I β).Realize Empty.elim ![c, ws, wp, ds, dp] ↔
      DepthCellProp (I := I) (β := β) π c ws wp ds dp := by
  rw [depthCellCond]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_subst1_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_hasImpCodeF_iff hI hc, realize_hasAllCodeF_iff hI hc,
    realize_exsN_iff, realize_domTerm_iff, realize_subst3_iff]
  rw [DepthCellProp, and_assoc]
  refine and_congr (imp_congr_right fun _ ↦ ⟨?_, ?_⟩)
    (and_congr (imp_congr_right fun _ ↦ ⟨?_, ?_⟩) (imp_congr_right fun _ ↦ ?_))
  · rintro ⟨ys, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hsa⟩, hpa⟩, hsb⟩, hpb⟩,
      himp⟩, hs1⟩, hp1⟩, hs2⟩, hp2⟩, hm1⟩, hm2⟩⟩
    change ys 0 ∈ _ at ha; change ys 1 ∈ _ at hb; change ys 2 ∈ _ at hsa
    change ys 3 ∈ _ at hpa; change ys 4 ∈ _ at hsb; change ys 5 ∈ _ at hpb
    have e0 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 0 = c := rfl
    have e1 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 1 = ws := rfl
    have e2 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 2 = wp := rfl
    have e3 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 3 = ds := rfl
    have e4 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 4 = dp := rfl
    rw [e1] at hs1 hs2; rw [e2] at hp1 hp2
    rw [realize_transArith3_iff hI impCodeF 5 6 0 ha hb (e0.symm ▸ hc), e0] at himp
    rw [realize_transArith3_iff hI maxF 8 9 3 hpa hsb (e3.symm ▸ hds), e3] at hm1
    rw [realize_transArith3_iff hI maxF 7 10 4 hsa hpb (e4.symm ▸ hdp), e4] at hm2
    exact ⟨ys 0, ys 1, ys 2, ys 3, ys 4, ys 5, ha, hb, hsa, hpa, hsb, hpb,
      himp, hs1, hp1, hs2, hp2, hm1, hm2⟩
  · rintro ⟨a, b, sa, pa, sb, pb, ha, hb, hsa, hpa, hsb, hpb, himp,
      hs1, hp1, hs2, hp2, hm1, hm2⟩
    refine ⟨![a, b, sa, pa, sb, pb], ?_⟩
    rw [realize_transArith3_iff hI impCodeF 5 6 0 ha hb hc,
      realize_transArith3_iff hI maxF 8 9 3 hpa hsb hds,
      realize_transArith3_iff hI maxF 7 10 4 hsa hpb hdp]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hsa⟩, hpa⟩, hsb⟩, hpb⟩, himp⟩,
      hs1⟩, hp1⟩, hs2⟩, hp2⟩, hm1⟩, hm2⟩
  · rintro ⟨ys, ⟨⟨⟨⟨⟨ha, hpa⟩, hall⟩, hlk⟩, hm1⟩, hm2⟩⟩
    change ys 0 ∈ _ at ha; change ys 1 ∈ _ at hpa
    have e0 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 0 = c := rfl
    have e2 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 2 = wp := rfl
    have e3 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 3 = ds := rfl
    have e4 : Fin.addCases (motive := fun _ ↦ M) ![c, ws, wp, ds, dp] ys 4 = dp := rfl
    rw [e2] at hlk
    rw [realize_transArith2_iff hI allCodeF 5 0 ha (e0.symm ▸ hc), e0] at hall
    rw [realize_transArith2_iff hI max1SuccF 6 3 hpa (e3.symm ▸ hds), e3] at hm1
    rw [realize_transArith2_iff hI max1F 6 4 hpa (e4.symm ▸ hdp), e4] at hm2
    exact ⟨ys 0, ys 1, ha, hpa, hall, hlk, hm1, hm2⟩
  · rintro ⟨a, pa, ha, hpa, hall, hlk, hm1, hm2⟩
    refine ⟨![a, pa], ?_⟩
    rw [realize_transArith2_iff hI allCodeF 5 0 ha hc,
      realize_transArith2_iff hI max1SuccF 6 3 hpa hds,
      realize_transArith2_iff hI max1F 6 4 hpa hdp]
    exact ⟨⟨⟨⟨⟨ha, hpa⟩, hall⟩, hlk⟩, hm1⟩, hm2⟩
  · rw [realize_transArith1_iff hI falsumCodeF 3 hds,
      realize_transArith1_iff hI falsumCodeF 4 hdp]; rfl

private def isStarDepthTableF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  domTerm I 0 ⊓
  ∀' ((domTerm I 3 ⊓ transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 3 0) ⟹
    (exsN 2 (domTerm I 4 ⊓ domTerm I 5 ⊓
        subst3 (extSeqFormula I β) &4 &3 &1 ⊓
        subst3 (extSeqFormula I β) &5 &3 &2 ⊓
        (depthCellCond I β).substBound ![&3, &1, &2, &4, &5]) ⊓
      allsN 2 ((domTerm I 4 ⊓ domTerm I 5 ⊓
        subst3 (extSeqFormula I β) &4 &3 &1 ⊓
        subst3 (extSeqFormula I β) &5 &3 &1) ⟹ eqTerms I 4 5) ⊓
      allsN 2 ((domTerm I 4 ⊓ domTerm I 5 ⊓
        subst3 (extSeqFormula I β) &4 &3 &2 ⊓
        subst3 (extSeqFormula I β) &5 &3 &2) ⟹ eqTerms I 4 5)))

private def IsDepthTable {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (m ws wp : M) : Prop :=
  m ∈ I.domSet M ∧
  ∀ c ∈ I.domSet M,
    Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
    (∃ ds dp : M, ds ∈ I.domSet M ∧ dp ∈ I.domSet M ∧
        (extSeqFormula I β).Realize Empty.elim ![ds, c, ws] ∧
        (extSeqFormula I β).Realize Empty.elim ![dp, c, wp] ∧
        DepthCellProp (I := I) (β := β) π c ws wp ds dp) ∧
      (∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, c, ws] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, c, ws] → π d₁ = π d₂) ∧
      (∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, c, wp] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, c, wp] → π d₁ = π d₂)

private lemma realize_isStarDepthTableF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (m ws wp : M) :
    (isStarDepthTableF I β).Realize Empty.elim ![m, ws, wp] ↔
      IsDepthTable (I := I) (β := β) π m ws wp := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  have hle_N : ∀ a b : N,
      (Term.le (L := Language.arithmetic) (&0) (&1)).Realize Empty.elim ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] := fun a b ↦ by
    simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  rw [isStarDepthTableF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_domTerm_iff, realize_exsN_iff, realize_allsN_iff, realize_subst3_iff,
    realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr_right fun hm ↦ forall_congr' fun c ↦ ?_
  change m ∈ I.domSet M at hm
  set v : Fin 4 → M := Fin.snoc (α := fun _ ↦ M) ![m, ws, wp] c
  have hv0 : v 0 = m := rfl
  have hv1 : v 1 = ws := rfl
  have hv2 : v 2 = wp := rfl
  have hv : v 0 = m ∧ v 1 = ws ∧ v 2 = wp ∧ v 3 = c := ⟨rfl, rfl, rfl, rfl⟩
  have h_imp : ∀ P : Prop,
      (((v 3 ∈ I.domSet M ∧
          (transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 3 0).Realize
            Empty.elim v) → P) ↔
        (∀ _hc : c ∈ I.domSet M,
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] → P)) := by
    intro P; rw [hv.2.2.2]
    refine ⟨fun h hc hle' ↦ h ⟨hc, ?_⟩, fun h ⟨hc, hle'⟩ ↦ ?_⟩
    · rw [realize_transArith2_iff hI _ 3 0 hc hm, hv.2.2.2, hv.1, hle_N]; exact hle'
    · rw [realize_transArith2_iff hI _ 3 0 hc hm, hv.2.2.2, hv.1, hle_N] at hle'; exact h hc hle'
  refine (h_imp _).trans (forall_congr' fun hc ↦ imp_congr_right fun _ ↦ ?_)
  have idx : ∀ ys : Fin 2 → M,
      Fin.addCases (motive := fun _ ↦ M) v ys 1 = ws ∧
      Fin.addCases (motive := fun _ ↦ M) v ys 2 = wp ∧
      Fin.addCases (motive := fun _ ↦ M) v ys 3 = c ∧
      Fin.addCases (motive := fun _ ↦ M) v ys 4 = ys 0 ∧
      Fin.addCases (motive := fun _ ↦ M) v ys 5 = ys 1 :=
    fun _ ↦ ⟨hv.2.1, hv.2.2.1, hv.2.2.2, rfl, rfl⟩
  have hext_eq : (∃ ys : Fin 2 → M,
        (((Fin.addCases (motive := fun _ ↦ M) v ys 4 ∈ I.domSet M ∧
            Fin.addCases (motive := fun _ ↦ M) v ys 5 ∈ I.domSet M) ∧
          (extSeqFormula I β).Realize Empty.elim
            ![Fin.addCases (motive := fun _ ↦ M) v ys 4,
              Fin.addCases (motive := fun _ ↦ M) v ys 3,
              Fin.addCases (motive := fun _ ↦ M) v ys 1]) ∧
          (extSeqFormula I β).Realize Empty.elim
            ![Fin.addCases (motive := fun _ ↦ M) v ys 5,
              Fin.addCases (motive := fun _ ↦ M) v ys 3,
              Fin.addCases (motive := fun _ ↦ M) v ys 2]) ∧
          (depthCellCond I β).Realize Empty.elim (fun i ↦
            Term.realize (Sum.elim Empty.elim (Fin.addCases (motive := fun _ ↦ M) v ys))
              (![(&3 : L.Term (Empty ⊕ Fin 6)), &1, &2, &4, &5] i))) ↔
      ∃ ds dp : M, ds ∈ I.domSet M ∧ dp ∈ I.domSet M ∧
        (extSeqFormula I β).Realize Empty.elim ![ds, c, ws] ∧
        (extSeqFormula I β).Realize Empty.elim ![dp, c, wp] ∧
        DepthCellProp (I := I) (β := β) π c ws wp ds dp := by
    constructor
    · rintro ⟨ys, ⟨⟨⟨hds, hdp⟩, hws⟩, hwp⟩, hcell⟩
      obtain ⟨e1, e2, e3, e4, e5⟩ := idx ys
      rw [e4] at hds; rw [e5] at hdp; rw [e4, e3, e1] at hws; rw [e5, e3, e2] at hwp
      have hcell' : (depthCellCond I β).Realize Empty.elim ![c, ws, wp, ys 0, ys 1] := by
        refine (congrArg ((depthCellCond I β).Realize Empty.elim) (funext fun i ↦ ?_)).mp hcell
        fin_cases i <;> simp [Term.realize_var, Sum.elim_inr, e1, e2, e3, e4, e5]
      rw [realize_depthCellCond_iff hI hc hds hdp ws wp] at hcell'
      exact ⟨ys 0, ys 1, hds, hdp, hws, hwp, hcell'⟩
    · rintro ⟨ds, dp, hds, hdp, hws, hwp, hcell⟩
      refine ⟨![ds, dp], ⟨⟨⟨hds, hdp⟩, hws⟩, hwp⟩, ?_⟩
      rw [← realize_depthCellCond_iff hI hc hds hdp ws wp] at hcell
      obtain ⟨e1, e2, e3, e4, e5⟩ := idx ![ds, dp]
      refine (congrArg ((depthCellCond I β).Realize Empty.elim) (funext fun i ↦ ?_)).mp hcell
      fin_cases i <;> simp [Term.realize_var, Sum.elim_inr, e1, e2, e3, e4, e5]
  have hu_ag : ∀ (w : M) (iw : Fin 4), v iw = w →
      ((∀ ys : Fin 2 → M,
        ((Fin.addCases (motive := fun _ ↦ M) v ys 4 ∈ I.domSet M ∧
            Fin.addCases (motive := fun _ ↦ M) v ys 5 ∈ I.domSet M) ∧
          (extSeqFormula I β).Realize Empty.elim
            ![Fin.addCases (motive := fun _ ↦ M) v ys 4,
              Fin.addCases (motive := fun _ ↦ M) v ys 3,
              Fin.addCases (motive := fun _ ↦ M) v ys (iw.castAdd 2)]) ∧
          (extSeqFormula I β).Realize Empty.elim
            ![Fin.addCases (motive := fun _ ↦ M) v ys 5,
              Fin.addCases (motive := fun _ ↦ M) v ys 3,
              Fin.addCases (motive := fun _ ↦ M) v ys (iw.castAdd 2)] →
          (eqTerms I 4 5).Realize Empty.elim (Fin.addCases v ys)) ↔
      ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, c, w] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, c, w] → π d₁ = π d₂) := by
    intro w iw hiw
    have eiw : ∀ ys : Fin 2 → M,
        Fin.addCases (motive := fun _ ↦ M) v ys (iw.castAdd 2) = w := fun ys ↦ by
      simp [Fin.addCases_left, hiw]
    constructor
    · intro h d₁ d₂ hd₁ hd₂ hw1 hw2
      obtain ⟨_, _, e3, e4, e5⟩ := idx ![d₁, d₂]
      have h' := h ![d₁, d₂] ⟨⟨⟨e4.symm ▸ hd₁, e5.symm ▸ hd₂⟩,
        by rw [e4, e3, eiw]; exact hw1⟩, by rw [e5, e3, eiw]; exact hw2⟩
      rw [realize_eqTerms_iff hI 4 5 (e4.symm ▸ hd₁) (e5.symm ▸ hd₂), e4, e5] at h'
      exact h'
    · rintro h ys ⟨⟨⟨hd₁, hd₂⟩, hw1⟩, hw2⟩
      obtain ⟨_, _, e3, e4, e5⟩ := idx ys
      rw [realize_eqTerms_iff hI 4 5 hd₁ hd₂, e4, e5]
      rw [e4] at hd₁; rw [e5] at hd₂; rw [e4, e3, eiw] at hw1; rw [e5, e3, eiw] at hw2
      exact h (ys 0) (ys 1) hd₁ hd₂ hw1 hw2
  rw [and_assoc]
  exact and_congr hext_eq (and_congr (hu_ag ws 1 hv.2.1) (hu_ag wp 2 hv.2.2.1))

private def depthInductiveF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 1 :=
  domTerm I 0 ⊓
  exsN 2 (subst3 (isStarDepthTableF I β) &0 &1 &2) ⊓
  allsN 4 ((subst3 (isStarDepthTableF I β) &0 &1 &2 ⊓
      subst3 (isStarDepthTableF I β) &0 &3 &4) ⟹
    ∀' ((domTerm I 5 ⊓ transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 5 0) ⟹
      (allsN 2 ((domTerm I 6 ⊓ domTerm I 7 ⊓
          subst3 (extSeqFormula I β) &6 &5 &1 ⊓
          subst3 (extSeqFormula I β) &7 &5 &3) ⟹ eqTerms I 6 7) ⊓
        allsN 2 ((domTerm I 6 ⊓ domTerm I 7 ⊓
          subst3 (extSeqFormula I β) &6 &5 &2 ⊓
          subst3 (extSeqFormula I β) &7 &5 &4) ⟹ eqTerms I 6 7))))

private def DepthInductiveProp {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (m : M) : Prop :=
  m ∈ I.domSet M ∧
  (∃ ws wp : M, IsDepthTable (I := I) (β := β) π m ws wp) ∧
  (∀ ws₁ wp₁ ws₂ wp₂ : M,
    IsDepthTable (I := I) (β := β) π m ws₁ wp₁ →
    IsDepthTable (I := I) (β := β) π m ws₂ wp₂ →
    ∀ c ∈ I.domSet M,
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
      (∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, c, ws₁] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, c, ws₂] → π d₁ = π d₂) ∧
      (∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, c, wp₁] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, c, wp₂] → π d₁ = π d₂))

private lemma realize_depthInductiveF_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (m : M) :
    (depthInductiveF I β).Realize Empty.elim ![m] ↔
      DepthInductiveProp (I := I) (β := β) π m := by
  let _ := FirstOrder.Arithmetic.leOfStructure N
  have hle_N : ∀ a b : N,
      (Term.le (L := Language.arithmetic) (&0) (&1)).Realize Empty.elim ![a, b] ↔
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a, b] := fun a b ↦ by
    simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  rw [depthInductiveF]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff, realize_exsN_iff, realize_allsN_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_subst3_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have hm0 : ![m] 0 = m := rfl
  rw [hm0, and_assoc]
  refine and_congr_right fun hm ↦ and_congr ?_ ?_
  · exact ⟨fun ⟨ys, h⟩ ↦ ⟨ys 0, ys 1, (realize_isStarDepthTableF_iff hI m _ _).mp h⟩,
      fun ⟨ws, wp, h⟩ ↦ ⟨![ws, wp], (realize_isStarDepthTableF_iff hI m ws wp).mpr h⟩⟩
  · have h_all : ∀ {P : (Fin 4 → M) → Prop},
        (∀ ys : Fin 4 → M, P ys) ↔ ∀ a b c d : M, P ![a, b, c, d] := fun {P} ↦
      ⟨fun h a b c d ↦ h ![a, b, c, d], fun h ys ↦ by
        have h' := h (ys 0) (ys 1) (ys 2) (ys 3)
        rwa [show ![ys 0, ys 1, ys 2, ys 3] = ys from funext fun i ↦ by fin_cases i <;> rfl]
          at h'⟩
    rw [h_all]
    refine forall₂_congr fun ws₁ wp₁ ↦ forall₂_congr fun ws₂ wp₂ ↦ ?_
    set xs : Fin 5 → M := Fin.addCases (motive := fun _ ↦ M) ![m] ![ws₁, wp₁, ws₂, wp₂]
    change (isStarDepthTableF I β).Realize Empty.elim ![xs 0, xs 1, xs 2] ∧
        (isStarDepthTableF I β).Realize Empty.elim ![xs 0, xs 3, xs 4] → _ ↔ _
    have hx : xs 0 = m ∧ xs 1 = ws₁ ∧ xs 2 = wp₁ ∧ xs 3 = ws₂ ∧ xs 4 = wp₂ :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
      realize_isStarDepthTableF_iff hI m ws₁ wp₁,
      realize_isStarDepthTableF_iff hI m ws₂ wp₂, and_imp]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
    set v : Fin 6 → M := Fin.snoc (α := fun _ ↦ M) xs c
    have hv : v 0 = m ∧ v 1 = ws₁ ∧ v 2 = wp₁ ∧ v 3 = ws₂ ∧ v 4 = wp₂ ∧ v 5 = c :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h_imp : ∀ P : Prop,
        (((v 5 ∈ I.domSet M ∧
            (transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 5 0).Realize
              Empty.elim v) → P) ↔
          (∀ _hc : c ∈ I.domSet M,
            Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] → P)) := by
      intro P; rw [hv.2.2.2.2.2]
      refine ⟨fun h hc hle' ↦ h ⟨hc, ?_⟩, fun h ⟨hc, hle'⟩ ↦ ?_⟩
      · rw [realize_transArith2_iff hI _ 5 0 hc hm, hv.2.2.2.2.2, hv.1, hle_N]; exact hle'
      · rw [realize_transArith2_iff hI _ 5 0 hc hm, hv.2.2.2.2.2, hv.1, hle_N] at hle'
        exact h hc hle'
    refine (h_imp _).trans (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ?_)
    have h_ag : ∀ (w₁ w₂ : M) (i₁ i₂ : Fin 6), v i₁ = w₁ → v i₂ = w₂ →
        ((∀ ys : Fin 2 → M,
          ((Fin.addCases (motive := fun _ ↦ M) v ys 6 ∈ I.domSet M ∧
              Fin.addCases (motive := fun _ ↦ M) v ys 7 ∈ I.domSet M) ∧
            (extSeqFormula I β).Realize Empty.elim
              ![Fin.addCases (motive := fun _ ↦ M) v ys 6,
                Fin.addCases (motive := fun _ ↦ M) v ys 5,
                Fin.addCases (motive := fun _ ↦ M) v ys (i₁.castAdd 2)]) ∧
            (extSeqFormula I β).Realize Empty.elim
              ![Fin.addCases (motive := fun _ ↦ M) v ys 7,
                Fin.addCases (motive := fun _ ↦ M) v ys 5,
                Fin.addCases (motive := fun _ ↦ M) v ys (i₂.castAdd 2)] →
            (eqTerms I 6 7).Realize Empty.elim (Fin.addCases v ys)) ↔
        ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
          (extSeqFormula I β).Realize Empty.elim ![d₁, c, w₁] →
          (extSeqFormula I β).Realize Empty.elim ![d₂, c, w₂] → π d₁ = π d₂) := by
      intro w₁ w₂ i₁ i₂ hw₁ hw₂
      have idx : ∀ ys : Fin 2 → M,
          Fin.addCases (motive := fun _ ↦ M) v ys 5 = c ∧
          Fin.addCases (motive := fun _ ↦ M) v ys 6 = ys 0 ∧
          Fin.addCases (motive := fun _ ↦ M) v ys 7 = ys 1 ∧
          Fin.addCases (motive := fun _ ↦ M) v ys (i₁.castAdd 2) = w₁ ∧
          Fin.addCases (motive := fun _ ↦ M) v ys (i₂.castAdd 2) = w₂ := fun ys ↦
        ⟨hv.2.2.2.2.2, rfl, rfl,
          by simp [Fin.addCases_left, hw₁], by simp [Fin.addCases_left, hw₂]⟩
      constructor
      · intro h d₁ d₂ hd₁ hd₂ h1 h2
        obtain ⟨e5, e6, e7, ei1, ei2⟩ := idx ![d₁, d₂]
        have h' := h ![d₁, d₂] ⟨⟨⟨e6.symm ▸ hd₁, e7.symm ▸ hd₂⟩,
          by rw [e6, e5, ei1]; exact h1⟩, by rw [e7, e5, ei2]; exact h2⟩
        rw [realize_eqTerms_iff hI 6 7 (e6.symm ▸ hd₁) (e7.symm ▸ hd₂), e6, e7] at h'
        exact h'
      · rintro h ys ⟨⟨⟨hd₁, hd₂⟩, h1⟩, h2⟩
        obtain ⟨e5, e6, e7, ei1, ei2⟩ := idx ys
        rw [realize_eqTerms_iff hI 6 7 hd₁ hd₂, e6, e7]
        rw [e6] at hd₁; rw [e7] at hd₂; rw [e6, e5, ei1] at h1; rw [e7, e5, ei2] at h2
        exact h (ys 0) (ys 1) hd₁ hd₂ h1 h2
    exact and_congr (h_ag ws₁ ws₂ 1 3 hv.2.1 hv.2.2.2.1)
      (h_ag wp₁ wp₂ 2 4 hv.2.2.1 hv.2.2.2.2.1)

private lemma depthCellProp_congr_ws_wp {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M]
    [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ paMinusTheory]
    {π : M → N} (hI : I.Interprets M N π) {c ws ws' wp wp' ds dp : M}
    (hws : ∀ a : M, a ∈ I.domSet M → π a < π c →
      ∀ d : M, d ∈ I.domSet M →
        ((extSeqFormula I β).Realize Empty.elim ![d, a, ws'] ↔
          (extSeqFormula I β).Realize Empty.elim ![d, a, ws]))
    (hwp : ∀ a : M, a ∈ I.domSet M → π a < π c →
      ∀ d : M, d ∈ I.domSet M →
        ((extSeqFormula I β).Realize Empty.elim ![d, a, wp'] ↔
          (extSeqFormula I β).Realize Empty.elim ![d, a, wp]))
    (hcell : DepthCellProp (I := I) (β := β) π c ws wp ds dp) :
    DepthCellProp (I := I) (β := β) π c ws' wp' ds dp := by
  have hlk_ws : ∀ a sa : M, a ∈ I.domSet M → π a < π c →
      ((seqLookupF I β).Realize Empty.elim ![sa, a, ws'] ↔
        (seqLookupF I β).Realize Empty.elim ![sa, a, ws]) := fun a sa ha hlt ↦ by
    rw [realize_seqLookupF_iff hI, realize_seqLookupF_iff hI]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun d' ↦
      and_congr_right fun hd' ↦ and_congr_right fun _ ↦ hws a ha hlt d' hd'
  have hlk_wp : ∀ a pa : M, a ∈ I.domSet M → π a < π c →
      ((seqLookupF I β).Realize Empty.elim ![pa, a, wp'] ↔
        (seqLookupF I β).Realize Empty.elim ![pa, a, wp]) := fun a pa ha hlt ↦ by
    rw [realize_seqLookupF_iff hI, realize_seqLookupF_iff hI]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun d' ↦
      and_congr_right fun hd' ↦ and_congr_right fun _ ↦ hwp a ha hlt d' hd'
  refine ⟨fun himp ↦ ?_, fun hall ↦ ?_, hcell.2.2⟩
  · obtain ⟨a, b, sa, pa, sb, pb, ha, hb, hsa, hpa, hsb, hpb,
      himp', hs1, hp1, hs2, hp2, hm1, hm2⟩ := hcell.1 himp
    have hlt := impCodeF_lt_of_paMinus himp'
    exact ⟨a, b, sa, pa, sb, pb, ha, hb, hsa, hpa, hsb, hpb, himp',
      (hlk_ws a sa ha hlt.2.2.1).mpr hs1, (hlk_wp a pa ha hlt.2.2.1).mpr hp1,
      (hlk_ws b sb hb hlt.2.2.2).mpr hs2, (hlk_wp b pb hb hlt.2.2.2).mpr hp2, hm1, hm2⟩
  · obtain ⟨a, pa, ha, hpa, hall', hlk, hm1, hm2⟩ := hcell.2.1 hall
    have hlt := (allCodeF_lt_of_paMinus hall').2
    exact ⟨a, pa, ha, hpa, hall', (hlk_wp a pa ha hlt).mpr hlk, hm1, hm2⟩

private lemma depthCellProp_uniq {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M]
    [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ paMinusTheory]
    {π : M → N} (hI : I.Interprets M N π)
    {c ws₁ ws₂ wp₁ wp₂ ds₁ dp₁ ds₂ dp₂ : M}
    (h1 : DepthCellProp (I := I) (β := β) π c ws₁ wp₁ ds₁ dp₁)
    (h2 : DepthCellProp (I := I) (β := β) π c ws₂ wp₂ ds₂ dp₂)
    (hagree_ws : ∀ a ∈ I.domSet M, π a < π c →
      ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, a, ws₁] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, a, ws₂] → π d₁ = π d₂)
    (hagree_wp : ∀ a ∈ I.domSet M, π a < π c →
      ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, a, wp₁] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, a, wp₂] → π d₁ = π d₂) :
    π ds₁ = π ds₂ ∧ π dp₁ = π dp₂ := by
  have hlk_eq : ∀ (w₁ w₂ : M)
      (hagree : ∀ a ∈ I.domSet M, π a < π c →
        ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
          (extSeqFormula I β).Realize Empty.elim ![d₁, a, w₁] →
          (extSeqFormula I β).Realize Empty.elim ![d₂, a, w₂] → π d₁ = π d₂)
      {a₁ a₂ y₁ y₂ : M}, a₁ ∈ I.domSet M → a₂ ∈ I.domSet M →
        π a₁ = π a₂ → π a₁ < π c →
        (seqLookupF I β).Realize Empty.elim ![y₁, a₁, w₁] →
        (seqLookupF I β).Realize Empty.elim ![y₂, a₂, w₂] → π y₁ = π y₂ := by
    intro w₁ w₂ hagree a₁ a₂ y₁ y₂ ha₁ ha₂ haeq hlt hy1 hy2
    obtain ⟨_, _, d₁, hd₁, hπd₁, he1⟩ := (realize_seqLookupF_iff hI _ _ _).mp hy1
    obtain ⟨_, _, d₂, hd₂, hπd₂, he2⟩ := (realize_seqLookupF_iff hI _ _ _).mp hy2
    exact hπd₁.symm.trans <| (hagree a₁ ha₁ hlt d₁ d₂ hd₁ hd₂ he1
      ((realize_extSeqFormula_congr hI ha₂ ha₁ haeq.symm).mp he2)).trans hπd₂
  by_cases himp : ∃ a b : N, impCodeF.Realize Empty.elim ![a, b, π c]
  · obtain ⟨a₁, b₁, sa₁, pa₁, sb₁, pb₁, ha₁, hb₁, _, _, _, _,
      himp₁, hs1₁, hp1₁, hs2₁, hp2₁, hm1₁, hm2₁⟩ := h1.1 himp
    obtain ⟨a₂, b₂, sa₂, pa₂, sb₂, pb₂, ha₂, hb₂, _, _, _, _,
      himp₂, hs1₂, hp1₂, hs2₂, hp2₂, hm1₂, hm2₂⟩ := h2.1 himp
    obtain ⟨_, haeq, hbeq⟩ := pair2CodeF_inj_of_paMinus himp₁ himp₂
    have hlt := impCodeF_lt_of_paMinus himp₁
    have hsa := hlk_eq ws₁ ws₂ hagree_ws ha₁ ha₂ haeq hlt.2.2.1 hs1₁ hs1₂
    have hpa := hlk_eq wp₁ wp₂ hagree_wp ha₁ ha₂ haeq hlt.2.2.1 hp1₁ hp1₂
    have hsb := hlk_eq ws₁ ws₂ hagree_ws hb₁ hb₂ hbeq hlt.2.2.2 hs2₁ hs2₂
    have hpb := hlk_eq wp₁ wp₂ hagree_wp hb₁ hb₂ hbeq hlt.2.2.2 hp2₁ hp2₂
    rw [realize_maxF_iff] at hm1₁ hm1₂ hm2₁ hm2₂
    exact ⟨by rw [hm1₁, hm1₂, hpa, hsb], by rw [hm2₁, hm2₂, hsa, hpb]⟩
  · by_cases hall : ∃ a : N, allCodeF.Realize Empty.elim ![a, π c]
    · obtain ⟨a₁, pa₁, ha₁, _, hall₁, hlk₁, hm1₁, hm2₁⟩ := h1.2.1 hall
      obtain ⟨a₂, pa₂, ha₂, _, hall₂, hlk₂, hm1₂, hm2₂⟩ := h2.2.1 hall
      have haeq := allCodeF_inj_of_paMinus hall₁ hall₂
      have hlt := (allCodeF_lt_of_paMinus hall₁).2
      have hpa := hlk_eq wp₁ wp₂ hagree_wp ha₁ ha₂ haeq hlt hlk₁ hlk₂
      rw [realize_max1SuccF_iff] at hm1₁ hm1₂
      rw [realize_max1F_iff] at hm2₁ hm2₂
      exact ⟨by rw [hm1₁, hm1₂, hpa], by rw [hm2₁, hm2₂, hpa]⟩
    · have hz1 := h1.2.2 ⟨himp, hall⟩
      have hz2 := h2.2.2 ⟨himp, hall⟩
      simp only [realize_falsumCodeF_iff] at hz1 hz2
      exact ⟨hz1.1.trans hz2.1.symm, hz1.2.trans hz2.2.symm⟩

private lemma interpretsVia_robinsonQ_of_paMinus {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I) : T.InterpretsVia robinsonQ I :=
  ⟨hI.1, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ by
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    have _ := models_robinsonQ_of_models_paMinusTheory (I.InterpretedQuotient M hV.equivalence)
    exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
      (Theory.realize_sentence_of_mem robinsonQ hσ)⟩

private lemma depthInductiveF_ind {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsExtensional T (depthInductiveF I β) ∧
      T ⊨ᵇ I.atNumeral (depthInductiveF I β) 0 ∧
      T ⊨ᵇ I.cutClosedSuccSentence (depthInductiveF I β) := by
  have hExt : I.IsExtensional T (depthInductiveF I β) := by
    rw [I.isExtensional_iff, Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro x y hx hy heq
    have hπ := (hV.interprets_quotient.eqFormula_iff hx hy).mp heq
    rw [realize_depthInductiveF_iff hV.interprets_quotient x,
      realize_depthInductiveF_iff hV.interprets_quotient y]
    have htbl_eq : ∀ {m₁ m₂ : M}, m₁ ∈ I.domSet M → m₂ ∈ I.domSet M →
        hV.proj m₁ = hV.proj m₂ → ∀ ws wp : M,
        IsDepthTable (I := I) (β := β) hV.proj m₁ ws wp ↔
          IsDepthTable (I := I) (β := β) hV.proj m₂ ws wp := fun hm₁ hm₂ hπm ws wp ↦ by
      simp only [IsDepthTable, hm₁, hm₂, hπm, true_and]
    simp only [DepthInductiveProp, hx, hy, hπ, true_and]
    exact and_congr
      (exists₂_congr fun ws wp ↦ htbl_eq hx hy hπ ws wp)
      (forall₄_congr fun ws₁ wp₁ ws₂ wp₂ ↦ imp_congr (htbl_eq hx hy hπ ws₁ wp₁)
        (imp_congr (htbl_eq hx hy hπ ws₂ wp₂) Iff.rfl))
  have h0 : T ⊨ᵇ I.atNumeral (depthInductiveF I β) 0 := by
    rw [Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
    let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q
    have hIM := hV.interprets_quotient
    rw [I.realize_atNumeral_iff hIM]
    obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q 0)
    have hπ0 : hV.proj z0 = 0 := hπz0.trans (evalNumeral_zero Q)
    have hSeq' : T.IsSequentialVia I β := ⟨interpretsVia_robinsonQ_of_paMinus hI, hSeq⟩
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp
      (hSeq'.extSeq.2.realize_sentence M)
    obtain ⟨ws, hws⟩ := hext (Classical.arbitrary M) z0 z0
    obtain ⟨wp, hwp⟩ := hext (Classical.arbitrary M) z0 z0
    have hw_entry : ∀ {w : M} (_ : ∀ i y : M, z0 ∈ I.domSet M → i ∈ I.domSet M →
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj i, hV.proj z0] →
        ((extSeqFormula I β).Realize Empty.elim ![y, i, w] ↔
          ((Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj i, hV.proj z0] ∧
            ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
              ![hV.proj z0, hV.proj i]) ∧
            (extSeqFormula I β).Realize Empty.elim ![y, i, Classical.arbitrary M]) ∨
          (hV.proj i = hV.proj z0 ∧ y = z0))),
        ∀ c ∈ I.domSet M,
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj c, hV.proj z0] →
          ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, c, w] ↔ y = z0 := by
      intro w hw c hc hle y
      have hc0 : hV.proj c = 0 :=
        le_antisymm ((relMap_le ![hV.proj c, 0]).mp (hπ0 ▸ hle)) zero_le
      rw [hw c y hz0 hc hle, hπ0, hc0]; simp
    have hzero_cell : ∀ c ∈ I.domSet M, hV.proj c = 0 →
        ¬ (∃ a b : Q, impCodeF.Realize Empty.elim ![a, b, hV.proj c]) ∧
        ¬ (∃ a : Q, allCodeF.Realize Empty.elim ![a, hV.proj c]) := fun c _ hc0 ↦
      ⟨fun ⟨a, b, himp⟩ ↦
        not_le_of_gt (hc0 ▸ (impCodeF_lt_of_paMinus himp).2.2.1) zero_le,
       fun ⟨a, hall⟩ ↦ not_le_of_gt (hc0 ▸ (allCodeF_lt_of_paMinus hall).2) zero_le⟩
    have htbl0 : IsDepthTable (I := I) (β := β) hV.proj z0 ws wp := by
      have h1 := hw_entry hws; have h2 := hw_entry hwp
      refine ⟨hz0, fun c hc hle ↦ ?_⟩
      have hzc := hzero_cell c hc
        (le_antisymm ((relMap_le ![hV.proj c, 0]).mp (hπ0 ▸ hle)) zero_le)
      refine ⟨⟨z0, z0, hz0, hz0, (h1 c hc hle z0).mpr rfl, (h2 c hc hle z0).mpr rfl,
          ⟨fun h ↦ absurd h hzc.1, fun h ↦ absurd h hzc.2, fun _ ↦
            ⟨(realize_falsumCodeF_iff _).mpr hπ0, (realize_falsumCodeF_iff _).mpr hπ0⟩⟩⟩,
        fun d₁ d₂ _ _ hd1 hd2 ↦ by rw [(h1 c hc hle d₁).mp hd1, (h1 c hc hle d₂).mp hd2],
        fun d₁ d₂ _ _ hd1 hd2 ↦ by
          rw [(h2 c hc hle d₁).mp hd1, (h2 c hc hle d₂).mp hd2]⟩
    refine ⟨z0, hz0, hπz0, (realize_depthInductiveF_iff hIM z0).mpr ⟨hz0, ⟨ws, wp, htbl0⟩,
      fun ws₁ wp₁ ws₂ wp₂ ht₁ ht₂ c hc hle ↦ ?_⟩⟩
    obtain ⟨ds₁, dp₁, hds₁, hdp₁, hes₁, hep₁, hcell₁⟩ := (ht₁.2 c hc hle).1
    obtain ⟨ds₂, dp₂, hds₂, hdp₂, hes₂, hep₂, hcell₂⟩ := (ht₂.2 c hc hle).1
    have hzc := hzero_cell c hc
      (le_antisymm ((relMap_le ![hV.proj c, 0]).mp (hπ0 ▸ hle)) zero_le)
    have hz1 := hcell₁.2.2 hzc; have hz2 := hcell₂.2.2 hzc
    simp only [realize_falsumCodeF_iff] at hz1 hz2
    refine ⟨fun d₁ d₂ hd₁ hd₂ he1 he2 ↦ ?_, fun d₁ d₂ hd₁ hd₂ he1 he2 ↦ ?_⟩
    · calc hV.proj d₁ = hV.proj ds₁ :=
          (ht₁.2 c hc hle).2.1 d₁ ds₁ hd₁ hds₁ he1 hes₁
        _ = 0 := hz1.1
        _ = hV.proj ds₂ := hz2.1.symm
        _ = hV.proj d₂ := (ht₂.2 c hc hle).2.1 ds₂ d₂ hds₂ hd₂ hes₂ he2
    · calc hV.proj d₁ = hV.proj dp₁ :=
          (ht₁.2 c hc hle).2.2 d₁ dp₁ hd₁ hdp₁ he1 hep₁
        _ = 0 := hz1.2
        _ = hV.proj dp₂ := hz2.2.symm
        _ = hV.proj d₂ := (ht₂.2 c hc hle).2.2 dp₂ d₂ hdp₂ hd₂ hep₂ he2
  have hSucc : T ⊨ᵇ I.cutClosedSuccSentence (depthInductiveF I β) := by
    rw [Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
    let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q; have _ := succAddOrderOfPaMinus Q
    have hIM := hV.interprets_quotient
    have hSeq' : T.IsSequentialVia I β := ⟨interpretsVia_robinsonQ_of_paMinus hI, hSeq⟩
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp
      (hSeq'.extSeq.2.realize_sentence M)
    rw [I.realize_cutClosedSuccSentence_iff hIM]
    intro m m' hm hm' hΦm hπm'
    have hsucc : hV.proj m' = hV.proj m + 1 := by
      simpa [funMap_add, funMap_one] using hπm'
    obtain ⟨_, ⟨ws, wp, htbl⟩, huniq⟩ := (realize_depthInductiveF_iff hIM m).mp hΦm
    have hlt_le : ∀ {x : Q}, x < hV.proj m' → x ≤ hV.proj m := fun {x} hx ↦
      Order.lt_add_one_iff.mp (hsucc ▸ hx)
    have hle_succ : ∀ {x : Q},
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, hV.proj m'] →
        (x ≤ hV.proj m ∧ x < hV.proj m') ∨ x = hV.proj m' := fun {x} hx ↦ by
      have hx' : x ≤ hV.proj m + 1 := hsucc ▸ (relMap_le ![x, hV.proj m']).mp hx
      rcases lt_or_eq_of_le hx' with hlt | heq
      · exact Or.inl ⟨Order.lt_add_one_iff.mp hlt, hsucc ▸ hlt⟩
      · exact Or.inr (heq.trans hsucc.symm)
    have hvals : ∃ dsM dpM : M, dsM ∈ I.domSet M ∧ dpM ∈ I.domSet M ∧
        DepthCellProp (I := I) (β := β) hV.proj m' ws wp dsM dpM := by
      by_cases himp : ∃ a b : Q, impCodeF.Realize Empty.elim ![a, b, hV.proj m']
      · obtain ⟨a, b, himp'⟩ := himp
        have hlt := impCodeF_lt_of_paMinus himp'
        obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom a
        obtain ⟨bm, hbm, hπb⟩ := hIM.surjOn_dom b
        have hale : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
            ![hV.proj am, hV.proj m] := (relMap_le _).mpr (hπa.symm ▸ hlt_le hlt.2.2.1)
        have hble : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
            ![hV.proj bm, hV.proj m] := (relMap_le _).mpr (hπb.symm ▸ hlt_le hlt.2.2.2)
        obtain ⟨sa, pa, hsa, hpa, hes_a, hep_a, _⟩ := (htbl.2 am ham hale).1
        obtain ⟨sb, pb, hsb, hpb, hes_b, hep_b, _⟩ := (htbl.2 bm hbm hble).1
        obtain ⟨dsM, hdsM, hπds⟩ := hIM.surjOn_dom (max (hV.proj pa) (hV.proj sb))
        obtain ⟨dpM, hdpM, hπdp⟩ := hIM.surjOn_dom (max (hV.proj sa) (hV.proj pb))
        refine ⟨dsM, dpM, hdsM, hdpM, fun _ ↦ ?_, fun hall ↦ ?_,
          fun ⟨hn, _⟩ ↦ absurd ⟨a, b, himp'⟩ hn⟩
        · exact ⟨am, bm, sa, pa, sb, pb, ham, hbm, hsa, hpa, hsb, hpb,
            by simpa [hπa, hπb] using himp',
            (realize_seqLookupF_iff hIM sa am ws).mpr ⟨hsa, ham, sa, hsa, rfl, hes_a⟩,
            (realize_seqLookupF_iff hIM pa am wp).mpr ⟨hpa, ham, pa, hpa, rfl, hep_a⟩,
            (realize_seqLookupF_iff hIM sb bm ws).mpr ⟨hsb, hbm, sb, hsb, rfl, hes_b⟩,
            (realize_seqLookupF_iff hIM pb bm wp).mpr ⟨hpb, hbm, pb, hpb, rfl, hep_b⟩,
            (realize_maxF_iff _ _ _).mpr hπds, (realize_maxF_iff _ _ _).mpr hπdp⟩
        · obtain ⟨a', hall'⟩ := hall
          exact absurd hall' (fun h' ↦ impCode_ne_allCode_of_paMinus himp' h')
      · by_cases hall : ∃ a : Q, allCodeF.Realize Empty.elim ![a, hV.proj m']
        · obtain ⟨a, hall'⟩ := hall
          have hlt := (allCodeF_lt_of_paMinus hall').2
          obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom a
          have hale : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
              ![hV.proj am, hV.proj m] := (relMap_le _).mpr (hπa.symm ▸ hlt_le hlt)
          obtain ⟨_, pa, _, hpa, _, hep_a, _⟩ := (htbl.2 am ham hale).1
          obtain ⟨dsM, hdsM, hπds⟩ := hIM.surjOn_dom (max 1 (hV.proj pa) + 1)
          obtain ⟨dpM, hdpM, hπdp⟩ := hIM.surjOn_dom (max 1 (hV.proj pa))
          refine ⟨dsM, dpM, hdsM, hdpM, fun h ↦ absurd h himp, fun _ ↦ ?_,
            fun ⟨_, hn⟩ ↦ absurd ⟨a, hall'⟩ hn⟩
          exact ⟨am, pa, ham, hpa, by simpa [hπa] using hall',
            (realize_seqLookupF_iff hIM pa am wp).mpr ⟨hpa, ham, pa, hpa, rfl, hep_a⟩,
            (realize_max1SuccF_iff _ _).mpr hπds, (realize_max1F_iff _ _).mpr hπdp⟩
        · obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q 0)
          have hπ0 : hV.proj z0 = 0 := hπz0.trans (evalNumeral_zero Q)
          refine ⟨z0, z0, hz0, hz0, fun h ↦ absurd h himp, fun h ↦ absurd h hall, fun _ ↦
            ⟨(realize_falsumCodeF_iff _).mpr hπ0, (realize_falsumCodeF_iff _).mpr hπ0⟩⟩
    obtain ⟨dsM, dpM, hdsM, hdpM, hcell_m'⟩ := hvals
    obtain ⟨ws', hws'⟩ := hext ws dsM m'
    obtain ⟨wp', hwp'⟩ := hext wp dpM m'
    have hpres : ∀ w w' x : M,
        (∀ a d : M, m' ∈ I.domSet M → a ∈ I.domSet M →
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
            ![hV.proj a, hV.proj m'] →
          ((extSeqFormula I β).Realize Empty.elim ![d, a, w'] ↔
            ((Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
                ![hV.proj a, hV.proj m'] ∧
              ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
                ![hV.proj m', hV.proj a]) ∧
              (extSeqFormula I β).Realize Empty.elim ![d, a, w]) ∨
            (hV.proj a = hV.proj m' ∧ d = x))) →
        ∀ a : M, a ∈ I.domSet M → hV.proj a < hV.proj m' →
        ∀ d : M, d ∈ I.domSet M →
          ((extSeqFormula I β).Realize Empty.elim ![d, a, w'] ↔
            (extSeqFormula I β).Realize Empty.elim ![d, a, w]) := by
      intro w w' x hw a ha hlt d _
      have hle' : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
          ![hV.proj a, hV.proj m'] := (relMap_le _).mpr hlt.le
      rw [hw a d hm' ha hle', relMap_le, relMap_le]
      simp [hlt.le, hlt.not_ge, hlt.ne]
    have hpres_s := hpres ws ws' dsM hws'
    have hpres_p := hpres wp wp' dpM hwp'
    have htbl' : IsDepthTable (I := I) (β := β) hV.proj m' ws' wp' := by
      refine ⟨hm', fun c hc hle ↦ ?_⟩
      rcases hle_succ hle with ⟨hcm, hclt⟩ | hceq
      · have hle_m : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
            ![hV.proj c, hV.proj m] := (relMap_le _).mpr hcm
        obtain ⟨ds, dp, hds, hdp, hes, hep, hcell⟩ := (htbl.2 c hc hle_m).1
        refine ⟨⟨ds, dp, hds, hdp, (hpres_s c hc hclt ds hds).mpr hes,
            (hpres_p c hc hclt dp hdp).mpr hep,
            depthCellProp_congr_ws_wp hIM (fun a ha hac ↦ hpres_s a ha (hac.trans hclt))
              (fun a ha hac ↦ hpres_p a ha (hac.trans hclt)) hcell⟩,
          fun d₁ d₂ hd₁ hd₂ h1 h2 ↦ (htbl.2 c hc hle_m).2.1 d₁ d₂ hd₁ hd₂
            ((hpres_s c hc hclt d₁ hd₁).mp h1) ((hpres_s c hc hclt d₂ hd₂).mp h2),
          fun d₁ d₂ hd₁ hd₂ h1 h2 ↦ (htbl.2 c hc hle_m).2.2 d₁ d₂ hd₁ hd₂
            ((hpres_p c hc hclt d₁ hd₁).mp h1) ((hpres_p c hc hclt d₂ hd₂).mp h2)⟩
      · have hws_c : ∀ y : M,
            (extSeqFormula I β).Realize Empty.elim ![y, c, ws'] ↔ y = dsM := fun y ↦ by
          rw [hws' c y hm' hc hle]; simp [hceq]
        have hwp_c : ∀ y : M,
            (extSeqFormula I β).Realize Empty.elim ![y, c, wp'] ↔ y = dpM := fun y ↦ by
          rw [hwp' c y hm' hc hle]; simp [hceq]
        have hcell_c : DepthCellProp (I := I) (β := β) hV.proj c ws wp dsM dpM := by
          simpa only [DepthCellProp, hceq] using hcell_m'
        refine ⟨⟨dsM, dpM, hdsM, hdpM, (hws_c dsM).mpr rfl, (hwp_c dpM).mpr rfl,
            depthCellProp_congr_ws_wp hIM (fun a ha hac ↦ hpres_s a ha (hceq ▸ hac))
              (fun a ha hac ↦ hpres_p a ha (hceq ▸ hac)) hcell_c⟩,
          fun d₁ d₂ _ _ h1 h2 ↦ by rw [(hws_c d₁).mp h1, (hws_c d₂).mp h2],
          fun d₁ d₂ _ _ h1 h2 ↦ by rw [(hwp_c d₁).mp h1, (hwp_c d₂).mp h2]⟩
    have h_down : ∀ w_s w_p : M, IsDepthTable (I := I) (β := β) hV.proj m' w_s w_p →
        IsDepthTable (I := I) (β := β) hV.proj m w_s w_p := fun w_s w_p ht ↦
      ⟨hm, fun c hc hle ↦ ht.2 c hc ((relMap_le _).mpr <|
        ((relMap_le ![hV.proj c, hV.proj m]).mp hle).trans (hsucc ▸ le_self_add))⟩
    refine (realize_depthInductiveF_iff hIM m').mpr ⟨hm', ⟨ws', wp', htbl'⟩, ?_⟩
    intro ws₁ wp₁ ws₂ wp₂ ht₁ ht₂ c hc hle
    have ht₁_m := h_down ws₁ wp₁ ht₁
    have ht₂_m := h_down ws₂ wp₂ ht₂
    rcases hle_succ hle with ⟨hcm, _⟩ | hceq
    · exact huniq ws₁ wp₁ ws₂ wp₂ ht₁_m ht₂_m c hc ((relMap_le _).mpr hcm)
    · obtain ⟨ds₁, dp₁, hds₁, hdp₁, hes₁, hep₁, hcell₁⟩ := (ht₁.2 c hc hle).1
      obtain ⟨ds₂, dp₂, hds₂, hdp₂, hes₂, hep₂, hcell₂⟩ := (ht₂.2 c hc hle).1
      have hagree_s : ∀ a ∈ I.domSet M, hV.proj a < hV.proj c →
          ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
            (extSeqFormula I β).Realize Empty.elim ![d₁, a, ws₁] →
            (extSeqFormula I β).Realize Empty.elim ![d₂, a, ws₂] →
            hV.proj d₁ = hV.proj d₂ := fun a ha hac ↦
        (huniq ws₁ wp₁ ws₂ wp₂ ht₁_m ht₂_m a ha
          ((relMap_le _).mpr (hlt_le (hceq ▸ hac)))).1
      have hagree_p : ∀ a ∈ I.domSet M, hV.proj a < hV.proj c →
          ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
            (extSeqFormula I β).Realize Empty.elim ![d₁, a, wp₁] →
            (extSeqFormula I β).Realize Empty.elim ![d₂, a, wp₂] →
            hV.proj d₁ = hV.proj d₂ := fun a ha hac ↦
        (huniq ws₁ wp₁ ws₂ wp₂ ht₁_m ht₂_m a ha
          ((relMap_le _).mpr (hlt_le (hceq ▸ hac)))).2
      obtain ⟨hds_eq, hdp_eq⟩ := depthCellProp_uniq hIM hcell₁ hcell₂ hagree_s hagree_p
      refine ⟨fun d₁ d₂ hd₁ hd₂ he1 he2 ↦ ?_,
        fun d₁ d₂ hd₁ hd₂ he1 he2 ↦ ?_⟩
      · calc hV.proj d₁ = hV.proj ds₁ :=
            (ht₁.2 c hc hle).2.1 d₁ ds₁ hd₁ hds₁ he1 hes₁
          _ = hV.proj ds₂ := hds_eq
          _ = hV.proj d₂ := (ht₂.2 c hc hle).2.1 ds₂ d₂ hds₂ hd₂ hes₂ he2
      · calc hV.proj d₁ = hV.proj dp₁ :=
            (ht₁.2 c hc hle).2.2 d₁ dp₁ hd₁ hdp₁ he1 hep₁
          _ = hV.proj dp₂ := hdp_eq
          _ = hV.proj d₂ := (ht₂.2 c hc hle).2.2 dp₂ d₂ hdp₂ hd₂ hep₂ he2
  exact ⟨hExt, h0, hSucc⟩

/-- Formula asserting `d` is the $\Sigma^*$-alternation depth of formula code `c` (`![c, d]`). -/
@[no_expose]
def sigmaDepthAt {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 2 :=
  domTerm I 0 ⊓ domTerm I 1 ⊓
    exsN 2 (subst3 (isStarDepthTableF I β) &0 &2 &3 ⊓ subst3 (seqLookupF I β) &1 &0 &2)

/-- Formula asserting `d` is the $\Pi^*$-alternation depth of formula code `c` (`![c, d]`). -/
@[no_expose]
def piDepthAt {L : Language.{u, v}} (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 2 :=
  domTerm I 0 ⊓ domTerm I 1 ⊓
    exsN 2 (subst3 (isStarDepthTableF I β) &0 &2 &3 ⊓ subst3 (seqLookupF I β) &1 &0 &3)

private lemma realize_sigmaDepthAt_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (c d : M) :
    (sigmaDepthAt I β).Realize Empty.elim ![c, d] ↔
      c ∈ I.domSet M ∧ d ∈ I.domSet M ∧
        ∃ ws wp : M, IsDepthTable (I := I) (β := β) π c ws wp ∧
          (seqLookupF I β).Realize Empty.elim ![d, c, ws] := by
  rw [sigmaDepthAt]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff, realize_exsN_iff, realize_subst3_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨ys, ht, hlk⟩ ↦
      ⟨ys 0, ys 1, (realize_isStarDepthTableF_iff hI c _ _).mp ht, hlk⟩,
     fun ⟨ws, wp, ht, hlk⟩ ↦
      ⟨![ws, wp], (realize_isStarDepthTableF_iff hI c ws wp).mpr ht, hlk⟩⟩

private lemma realize_piDepthAt_iff {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (c d : M) :
    (piDepthAt I β).Realize Empty.elim ![c, d] ↔
      c ∈ I.domSet M ∧ d ∈ I.domSet M ∧
        ∃ ws wp : M, IsDepthTable (I := I) (β := β) π c ws wp ∧
          (seqLookupF I β).Realize Empty.elim ![d, c, wp] := by
  rw [piDepthAt]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff, realize_exsN_iff, realize_subst3_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨ys, ht, hlk⟩ ↦
      ⟨ys 0, ys 1, (realize_isStarDepthTableF_iff hI c _ _).mp ht, hlk⟩,
     fun ⟨ws, wp, ht, hlk⟩ ↦
      ⟨![ws, wp], (realize_isStarDepthTableF_iff hI c ws wp).mpr ht, hlk⟩⟩

/-- `T`-provable definable cut of `I` on which `starDepthCode` is uniquely computed by
`sigmaDepthAt` and `piDepthAt`. -/
@[no_expose]
noncomputable def seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    L.BoundedFormula Empty 1 :=
  Classical.choose (I.exists_isDefinableCut_of_inductive hI
    (depthInductiveF_ind hI hSeq).1 (depthInductiveF_ind hI hSeq).2.1
    (depthInductiveF_ind hI hSeq).2.2)

/-- `seqCutDepth I β hI hSeq` is a definable cut of `I` in `T`. -/
@[simp]
theorem isDefinableCut_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsDefinableCut T (seqCutDepth I β hI hSeq) :=
  (Classical.choose_spec (I.exists_isDefinableCut_of_inductive hI
    (depthInductiveF_ind hI hSeq).1 (depthInductiveF_ind hI hSeq).2.1
    (depthInductiveF_ind hI hSeq).2.2)).1

private lemma seqCutDepth_imp_depthInductiveF {L : Language.{u, v}} {T : L.Theory}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    T ⊨ᵇ ∀' (seqCutDepth I β hI hSeq ⟹ depthInductiveF I β) :=
  (Classical.choose_spec (I.exists_isDefinableCut_of_inductive hI
    (depthInductiveF_ind hI hSeq).1 (depthInductiveF_ind hI hSeq).2.1
    (depthInductiveF_ind hI hSeq).2.2)).2

private lemma depthInductive_of_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    DepthInductiveProp (I := I) (β := β) hV.proj c := by
  let hV := hI.validIn_of_models M
  let _ := hV.quotientStructure
  have himp := (seqCutDepth_imp_depthInductiveF I β hI hSeq).realize_sentence M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp] at himp
  have h1 : Fin.snoc (α := fun _ ↦ M) default c = ![c] := by ext i; fin_cases i; rfl
  have hΦ := himp c (by simpa [h1] using hc_cut)
  rw [h1] at hΦ
  exact (realize_depthInductiveF_iff hV.interprets_quotient c).mp hΦ

/-- Congruence of `sigmaDepthAt` with respect to `I`-equivalence. -/
theorem sigmaDepthAt_congr {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c₁ c₂ d₁ d₂ : M}
    (hc₁ : c₁ ∈ I.domSet M) (hc₂ : c₂ ∈ I.domSet M)
    (hd₁ : d₁ ∈ I.domSet M) (hd₂ : d₂ ∈ I.domSet M)
    (hπc : π c₁ = π c₂) (hπd : π d₁ = π d₂) :
    (sigmaDepthAt I β).Realize Empty.elim ![c₁, d₁] ↔
      (sigmaDepthAt I β).Realize Empty.elim ![c₂, d₂] := by
  rw [realize_sigmaDepthAt_iff hI, realize_sigmaDepthAt_iff hI]
  simp only [hc₁, hc₂, hd₁, hd₂, true_and]
  refine exists₂_congr fun ws wp ↦
    and_congr (by simp only [IsDepthTable, hc₁, hc₂, hπc, true_and]) ?_
  rw [realize_seqLookupF_iff hI, realize_seqLookupF_iff hI]
  simp only [hd₁, hd₂, hc₁, hc₂, true_and, hπd]
  exact exists_congr fun d' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    realize_extSeqFormula_congr hI hc₁ hc₂ hπc

/-- Congruence of `piDepthAt` with respect to `I`-equivalence. -/
theorem piDepthAt_congr {L : Language.{u, v}}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {c₁ c₂ d₁ d₂ : M}
    (hc₁ : c₁ ∈ I.domSet M) (hc₂ : c₂ ∈ I.domSet M)
    (hd₁ : d₁ ∈ I.domSet M) (hd₂ : d₂ ∈ I.domSet M)
    (hπc : π c₁ = π c₂) (hπd : π d₁ = π d₂) :
    (piDepthAt I β).Realize Empty.elim ![c₁, d₁] ↔
      (piDepthAt I β).Realize Empty.elim ![c₂, d₂] := by
  rw [realize_piDepthAt_iff hI, realize_piDepthAt_iff hI]
  simp only [hc₁, hc₂, hd₁, hd₂, true_and]
  refine exists₂_congr fun ws wp ↦
    and_congr (by simp only [IsDepthTable, hc₁, hc₂, hπc, true_and]) ?_
  rw [realize_seqLookupF_iff hI, realize_seqLookupF_iff hI]
  simp only [hd₁, hd₂, hc₁, hc₂, true_and, hπd]
  exact exists_congr fun d' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    realize_extSeqFormula_congr hI hc₁ hc₂ hπc

/-- Existence and `I`-uniqueness of `sigmaDepthAt` and `piDepthAt` on `seqCutDepth`. -/
theorem sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c]) :
    let hV := hI.validIn_of_models M
    (∃ ds ∈ I.domSet M, (sigmaDepthAt I β).Realize Empty.elim ![c, ds] ∧
      ∀ ds' ∈ I.domSet M, (sigmaDepthAt I β).Realize Empty.elim ![c, ds'] →
        hV.proj ds' = hV.proj ds) ∧
    (∃ dp ∈ I.domSet M, (piDepthAt I β).Realize Empty.elim ![c, dp] ∧
      ∀ dp' ∈ I.domSet M, (piDepthAt I β).Realize Empty.elim ![c, dp'] →
        hV.proj dp' = hV.proj dp) := by
  intro hV
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hIM := hV.interprets_quotient
  obtain ⟨hc, ⟨ws, wp, htbl⟩, huniq⟩ := depthInductive_of_seqCutDepth hI hSeq hc_cut
  have hcc : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj c, hV.proj c] :=
    (relMap_le _).mpr le_rfl
  obtain ⟨ds, dp, hds, hdp, hes, hep, _⟩ := (htbl.2 c hc hcc).1
  refine ⟨⟨ds, hds, (realize_sigmaDepthAt_iff hIM c ds).mpr ⟨hc, hds, ws, wp, htbl,
      (realize_seqLookupF_iff hIM ds c ws).mpr ⟨hds, hc, ds, hds, rfl, hes⟩⟩,
    fun ds' hds' hσ' ↦ ?_⟩,
    ⟨dp, hdp, (realize_piDepthAt_iff hIM c dp).mpr ⟨hc, hdp, ws, wp, htbl,
      (realize_seqLookupF_iff hIM dp c wp).mpr ⟨hdp, hc, dp, hdp, rfl, hep⟩⟩,
    fun dp' hdp' hπ' ↦ ?_⟩⟩
  · obtain ⟨_, _, ws', wp', ht', hlk'⟩ := (realize_sigmaDepthAt_iff hIM c ds').mp hσ'
    obtain ⟨_, _, d'', hd'', hπd'', he'⟩ := (realize_seqLookupF_iff hIM ds' c ws').mp hlk'
    exact hπd''.symm.trans ((huniq ws' wp' ws wp ht' htbl c hc hcc).1 d'' ds hd'' hds he' hes)
  · obtain ⟨_, _, ws', wp', ht', hlk'⟩ := (realize_piDepthAt_iff hIM c dp').mp hπ'
    obtain ⟨_, _, d'', hd'', hπd'', he'⟩ := (realize_seqLookupF_iff hIM dp' c wp').mp hlk'
    exact hπd''.symm.trans ((huniq ws' wp' ws wp ht' htbl c hc hcc).2 d'' dp hd'' hdp he' hep)

private lemma seqCutDepth_downward_of_lt {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c a : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M)
    (hlt : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj a < hV.proj c) :
    (seqCutDepth I β hI hSeq).Realize Empty.elim ![a] := by
  let hV := hI.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := linearOrderOfPaMinus Q
  let _ := commSemiringOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hc := (depthInductive_of_seqCutDepth hI hSeq hc_cut).1
  have hdown := (I.realize_cutDownwardClosedSentence_iff hV.interprets_quotient
    (seqCutDepth I β hI hSeq)).mp
    ((isDefinableCut_seqCutDepth I β hI hSeq).2.2.2.2.2.2.realize_sentence M)
  exact hdown c a hc ha hc_cut ((relMap_le _).mpr hlt.le)

private lemma depthCell_of_mem_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c ds dp : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (hds : ds ∈ I.domSet M) (hdp : dp ∈ I.domSet M)
    (hds_eq : (sigmaDepthAt I β).Realize Empty.elim ![c, ds])
    (hdp_eq : (piDepthAt I β).Realize Empty.elim ![c, dp]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    ∃ ws wp ds₀ dp₀ : M, ds₀ ∈ I.domSet M ∧ dp₀ ∈ I.domSet M ∧
      IsDepthTable (I := I) (β := β) hV.proj c ws wp ∧
      hV.proj ds = hV.proj ds₀ ∧ hV.proj dp = hV.proj dp₀ ∧
      DepthCellProp (I := I) (β := β) hV.proj c ws wp ds₀ dp₀ := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have hIM := hV.interprets_quotient
  have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  obtain ⟨hc, ⟨ws, wp, htbl⟩, _⟩ := depthInductive_of_seqCutDepth hI hSeq hc_cut
  have hcc : Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj c, hV.proj c] :=
    (relMap_le _).mpr le_rfl
  obtain ⟨ds₀, dp₀, hds₀, hdp₀, hes₀, hep₀, hcell⟩ := (htbl.2 c hc hcc).1
  have huc := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hc_cut
  have hds₀_s : (sigmaDepthAt I β).Realize Empty.elim ![c, ds₀] :=
    (realize_sigmaDepthAt_iff hIM c ds₀).mpr ⟨hc, hds₀, ws, wp, htbl,
      (realize_seqLookupF_iff hIM ds₀ c ws).mpr ⟨hds₀, hc, ds₀, hds₀, rfl, hes₀⟩⟩
  have hdp₀_p : (piDepthAt I β).Realize Empty.elim ![c, dp₀] :=
    (realize_piDepthAt_iff hIM c dp₀).mpr ⟨hc, hdp₀, ws, wp, htbl,
      (realize_seqLookupF_iff hIM dp₀ c wp).mpr ⟨hdp₀, hc, dp₀, hdp₀, rfl, hep₀⟩⟩
  obtain ⟨_, _, _, hus⟩ := huc.1
  obtain ⟨_, _, _, hup⟩ := huc.2
  exact ⟨ws, wp, ds₀, dp₀, hds₀, hdp₀, htbl,
    (hus ds hds hds_eq).trans (hus ds₀ hds₀ hds₀_s).symm,
    (hup dp hdp hdp_eq).trans (hup dp₀ hdp₀ hdp₀_p).symm, hcell⟩

/-- Implication-code recurrence for `sigmaDepthAt` and `piDepthAt` on `seqCutDepth`. -/
theorem sigma_pi_depthAt_imp_of_mem_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {a b c sa pa sb pb ds dp : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M)
    (hsa : sa ∈ I.domSet M) (hpa : pa ∈ I.domSet M)
    (hsb : sb ∈ I.domSet M) (hpb : pb ∈ I.domSet M)
    (hds : ds ∈ I.domSet M) (hdp : dp ∈ I.domSet M)
    (himp : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      impCodeF.Realize Empty.elim ![hV.proj a, hV.proj b, hV.proj c])
    (hsa_eq : (sigmaDepthAt I β).Realize Empty.elim ![a, sa])
    (hpa_eq : (piDepthAt I β).Realize Empty.elim ![a, pa])
    (hsb_eq : (sigmaDepthAt I β).Realize Empty.elim ![b, sb])
    (hpb_eq : (piDepthAt I β).Realize Empty.elim ![b, pb])
    (hds_eq : (sigmaDepthAt I β).Realize Empty.elim ![c, ds])
    (hdp_eq : (piDepthAt I β).Realize Empty.elim ![c, dp]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    (seqCutDepth I β hI hSeq).Realize Empty.elim ![a] ∧
    (seqCutDepth I β hI hSeq).Realize Empty.elim ![b] ∧
    hV.proj ds = max (hV.proj pa) (hV.proj sb) ∧
    hV.proj dp = max (hV.proj sa) (hV.proj pb) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hIM := hV.interprets_quotient
  have hlt := impCodeF_lt_of_paMinus himp
  have ha_cut := seqCutDepth_downward_of_lt hI hSeq hc_cut ha hlt.2.2.1
  have hb_cut := seqCutDepth_downward_of_lt hI hSeq hc_cut hb hlt.2.2.2
  obtain ⟨ws, wp, ds₀, dp₀, _, _, htbl, hds_eq', hdp_eq', hcell⟩ :=
    depthCell_of_mem_seqCutDepth hI hSeq hc_cut hds hdp hds_eq hdp_eq
  obtain ⟨a', b', sa', pa', sb', pb', ha', hb', hsa', hpa', hsb', hpb', himp', hs1, hp1, hs2, hp2,
    hm1, hm2⟩ := hcell.1 ⟨hV.proj a, hV.proj b, himp⟩
  obtain ⟨_, haeq, hbeq⟩ := pair2CodeF_inj_of_paMinus himp himp'
  have hus : ∀ {x y y' : M}, x ∈ I.domSet M → y ∈ I.domSet M → y' ∈ I.domSet M →
      (seqCutDepth I β hI hSeq).Realize Empty.elim ![x] →
      (sigmaDepthAt I β).Realize Empty.elim ![x, y] →
      (sigmaDepthAt I β).Realize Empty.elim ![x, y'] → hV.proj y' = hV.proj y :=
    fun hx hy hy' hxc h1 h2 ↦ by
      obtain ⟨_, _, _, hu⟩ := (sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hxc).1
      exact (hu _ hy' h2).trans (hu _ hy h1).symm
  have hup : ∀ {x y y' : M}, x ∈ I.domSet M → y ∈ I.domSet M → y' ∈ I.domSet M →
      (seqCutDepth I β hI hSeq).Realize Empty.elim ![x] →
      (piDepthAt I β).Realize Empty.elim ![x, y] →
      (piDepthAt I β).Realize Empty.elim ![x, y'] → hV.proj y' = hV.proj y :=
    fun hx hy hy' hxc h1 h2 ↦ by
      obtain ⟨_, _, _, hu⟩ := (sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hxc).2
      exact (hu _ hy' h2).trans (hu _ hy h1).symm
  have ha_tbl : IsDepthTable (I := I) (β := β) hV.proj a' ws wp :=
    ⟨ha', fun x hx hle ↦ htbl.2 x hx ((relMap_le _).mpr <|
      ((relMap_le ![hV.proj x, hV.proj a']).mp hle).trans (haeq ▸ hlt.2.2.1.le))⟩
  have hb_tbl : IsDepthTable (I := I) (β := β) hV.proj b' ws wp :=
    ⟨hb', fun x hx hle ↦ htbl.2 x hx ((relMap_le _).mpr <|
      ((relMap_le ![hV.proj x, hV.proj b']).mp hle).trans (hbeq ▸ hlt.2.2.2.le))⟩
  have hsa'eq := hus ha hsa hsa' ha_cut hsa_eq
    ((sigmaDepthAt_congr hIM ha' ha hsa' hsa' haeq.symm rfl).mp
      ((realize_sigmaDepthAt_iff hIM a' sa').mpr ⟨ha', hsa', ws, wp, ha_tbl, hs1⟩))
  have hpa'eq := hup ha hpa hpa' ha_cut hpa_eq
    ((piDepthAt_congr hIM ha' ha hpa' hpa' haeq.symm rfl).mp
      ((realize_piDepthAt_iff hIM a' pa').mpr ⟨ha', hpa', ws, wp, ha_tbl, hp1⟩))
  have hsb'eq := hus hb hsb hsb' hb_cut hsb_eq
    ((sigmaDepthAt_congr hIM hb' hb hsb' hsb' hbeq.symm rfl).mp
      ((realize_sigmaDepthAt_iff hIM b' sb').mpr ⟨hb', hsb', ws, wp, hb_tbl, hs2⟩))
  have hpb'eq := hup hb hpb hpb' hb_cut hpb_eq
    ((piDepthAt_congr hIM hb' hb hpb' hpb' hbeq.symm rfl).mp
      ((realize_piDepthAt_iff hIM b' pb').mpr ⟨hb', hpb', ws, wp, hb_tbl, hp2⟩))
  rw [realize_maxF_iff] at hm1 hm2
  exact ⟨ha_cut, hb_cut, by rw [hds_eq', hm1, hpa'eq, hsb'eq],
    by rw [hdp_eq', hm2, hsa'eq, hpb'eq]⟩

/-- Universal-quantifier-code recurrence for `sigmaDepthAt` and `piDepthAt` on `seqCutDepth`. -/
theorem sigma_pi_depthAt_all_of_mem_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {a c pa ds dp : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (ha : a ∈ I.domSet M) (hpa : pa ∈ I.domSet M)
    (hds : ds ∈ I.domSet M) (hdp : dp ∈ I.domSet M)
    (hall : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      allCodeF.Realize Empty.elim ![hV.proj a, hV.proj c])
    (hpa_eq : (piDepthAt I β).Realize Empty.elim ![a, pa])
    (hds_eq : (sigmaDepthAt I β).Realize Empty.elim ![c, ds])
    (hdp_eq : (piDepthAt I β).Realize Empty.elim ![c, dp]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    (seqCutDepth I β hI hSeq).Realize Empty.elim ![a] ∧
    hV.proj ds = max 1 (hV.proj pa) + 1 ∧
    hV.proj dp = max 1 (hV.proj pa) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := linearOrderOfPaMinus Q; let _ := commSemiringOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hIM := hV.interprets_quotient
  have hlt := (allCodeF_lt_of_paMinus hall).2
  have ha_cut := seqCutDepth_downward_of_lt hI hSeq hc_cut ha hlt
  obtain ⟨ws, wp, ds₀, dp₀, _, _, htbl, hds_eq', hdp_eq', hcell⟩ :=
    depthCell_of_mem_seqCutDepth hI hSeq hc_cut hds hdp hds_eq hdp_eq
  obtain ⟨a', pa', ha', hpa', hall', hlk, hm1, hm2⟩ := hcell.2.1 ⟨hV.proj a, hall⟩
  have haeq := allCodeF_inj_of_paMinus hall hall'
  have hua := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq ha_cut
  have ha_tbl : IsDepthTable (I := I) (β := β) hV.proj a' ws wp :=
    ⟨ha', fun x hx hle ↦ htbl.2 x hx ((relMap_le _).mpr <|
      ((relMap_le ![hV.proj x, hV.proj a']).mp hle).trans (haeq ▸ hlt.le))⟩
  have hpa'eq : hV.proj pa' = hV.proj pa := by
    obtain ⟨_, _, _, hu⟩ := hua.2
    exact (hu pa' hpa' ((piDepthAt_congr hIM ha' ha hpa' hpa' haeq.symm rfl).mp
      ((realize_piDepthAt_iff hIM a' pa').mpr ⟨ha', hpa', ws, wp, ha_tbl, hlk⟩))).trans
      (hu pa hpa hpa_eq).symm
  rw [realize_max1SuccF_iff] at hm1
  rw [realize_max1F_iff] at hm2
  exact ⟨ha_cut, by rw [hds_eq', hm1, hpa'eq], by rw [hdp_eq', hm2, hpa'eq]⟩

/-- Base-case values (`0`) of `sigmaDepthAt` and `piDepthAt` on non-`imp`/non-`all` codes. -/
theorem sigma_pi_depthAt_other_of_mem_seqCutDepth {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {c ds dp : M}
    (hc_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![c])
    (hds : ds ∈ I.domSet M) (hdp : dp ∈ I.domSet M)
    (hnimp : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ¬ ∃ a b, impCodeF.Realize Empty.elim ![a, b, hV.proj c])
    (hnall : let hV := hI.validIn_of_models M
      let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      let _ := compatibleArithmeticOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      ¬ ∃ a, allCodeF.Realize Empty.elim ![a, hV.proj c])
    (hds_eq : (sigmaDepthAt I β).Realize Empty.elim ![c, ds])
    (hdp_eq : (piDepthAt I β).Realize Empty.elim ![c, dp]) :
    let hV := hI.validIn_of_models M
    let _ := hV.quotientStructure
    have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus (I.InterpretedQuotient M hV.equivalence)
    hV.proj ds = 0 ∧ hV.proj dp = 0 := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  obtain ⟨_, _, _, _, _, _, _, hds_eq', hdp_eq', hcell⟩ :=
    depthCell_of_mem_seqCutDepth hI hSeq hc_cut hds hdp hds_eq hdp_eq
  have hz := hcell.2.2 ⟨hnimp, hnall⟩
  simp only [realize_falsumCodeF_iff] at hz
  exact ⟨hds_eq'.trans hz.1, hdp_eq'.trans hz.2⟩

private lemma max_natCast_eq {Q : Type*} [CommSemiring Q] [LinearOrder Q] [CompatibleArithmetic Q]
    [Q ⊨ paMinusTheory] (a b : ℕ) : max (a : Q) (b : Q) = ((max a b : ℕ) : Q) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right ((natCast_le_natCast_iff_paMinus a b).mpr hab), max_eq_right hab]
  · rw [max_eq_left ((natCast_le_natCast_iff_paMinus b a).mpr hba), max_eq_left hba]

private lemma mem_seqCutDepth_of_proj_eq {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] (c : ℕ) {cm : M}
    (hcm : cm ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure c) :
    (seqCutDepth I β hI hSeq).Realize Empty.elim ![cm] := by
  let hV := hI.validIn_of_models M
  let _ : Language.arithmetic.Structure (I.InterpretedQuotient M hV.equivalence) :=
    hV.quotientStructure
  have hCut := isDefinableCut_seqCutDepth I β hI hSeq
  obtain ⟨cm', hcm', hπcm', hcm'_cut⟩ := hCut.evalNumeral_mem hI M c
  have hextM := (I.realize_extensionalitySentence_iff M _).mp (hCut.1.realize_sentence M)
  exact (hextM cm' cm hcm' hcm ((hV.interprets_quotient.eqFormula_iff hcm' hcm).mpr
    (hπcm'.trans hπc.symm))).mp hcm'_cut

private lemma sigma_pi_depthAt_uniq_iff {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T] {cm ds₀ dp₀ d : M}
    (hcm : cm ∈ I.domSet M) (hds₀ : ds₀ ∈ I.domSet M) (hdp₀ : dp₀ ∈ I.domSet M)
    (hd : d ∈ I.domSet M) (hcm_cut : (seqCutDepth I β hI hSeq).Realize Empty.elim ![cm])
    (hσ₀ : (sigmaDepthAt I β).Realize Empty.elim ![cm, ds₀])
    (hπ₀ : (piDepthAt I β).Realize Empty.elim ![cm, dp₀]) :
    ((sigmaDepthAt I β).Realize Empty.elim ![cm, d] ↔
      (hI.validIn_of_models M).proj d = (hI.validIn_of_models M).proj ds₀) ∧
    ((piDepthAt I β).Realize Empty.elim ![cm, d] ↔
      (hI.validIn_of_models M).proj d = (hI.validIn_of_models M).proj dp₀) := by
  let hV := hI.validIn_of_models M
  let _ : Language.arithmetic.Structure (I.InterpretedQuotient M hV.equivalence) :=
    hV.quotientStructure
  have hIM := hV.interprets_quotient
  have hu := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hcm_cut
  obtain ⟨_, _, _, hu_s⟩ := hu.1
  obtain ⟨_, _, _, hu_p⟩ := hu.2
  exact ⟨⟨fun hs ↦ (hu_s d hd hs).trans (hu_s ds₀ hds₀ hσ₀).symm,
      fun hproj ↦ (sigmaDepthAt_congr hIM hcm hcm hds₀ hd rfl hproj.symm).mp hσ₀⟩,
    ⟨fun hp ↦ (hu_p d hd hp).trans (hu_p dp₀ hdp₀ hπ₀).symm,
      fun hproj ↦ (piDepthAt_congr hIM hcm hcm hdp₀ hd rfl hproj.symm).mp hπ₀⟩⟩

/-- At numeral `0`, `sigmaDepthAt` characterizes elements projecting to `0`. -/
theorem sigmaDepthAt_zero_evalNumeral {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] (cm d : M)
    (hcm : cm ∈ I.domSet M) (hd : d ∈ I.domSet M)
    (hπc : (hI.validIn_of_models M).proj cm =
      @evalNumeral _ (hI.validIn_of_models M).quotientStructure 0) :
    (sigmaDepthAt I β).Realize Empty.elim ![cm, d] ↔
      (hI.validIn_of_models M).proj d =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure 0 := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hcm_cut := mem_seqCutDepth_of_proj_eq hI hSeq 0 hcm hπc
  have hu := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hcm_cut
  obtain ⟨ds₀, hds₀, hσ₀, _⟩ := hu.1
  obtain ⟨dp₀, hdp₀, hπ₀, _⟩ := hu.2
  have hπ0 : hV.proj cm = 0 := hπc.trans (evalNumeral_zero Q)
  have hfalsum : falsumCodeF.Realize Empty.elim ![hV.proj cm] :=
    (realize_falsumCodeF_iff _).mpr hπ0
  have hnimp : ¬ ∃ a b : Q, impCodeF.Realize Empty.elim ![a, b, hV.proj cm] :=
    fun ⟨_, _, himp⟩ ↦ falsumCode_ne_impCode_of_paMinus hfalsum himp
  have hnall : ¬ ∃ a : Q, allCodeF.Realize Empty.elim ![a, hV.proj cm] :=
    fun ⟨_, hall⟩ ↦ falsumCode_ne_allCode_of_paMinus hfalsum hall
  obtain ⟨hzs, _⟩ := sigma_pi_depthAt_other_of_mem_seqCutDepth hI hSeq hcm_cut
    hds₀ hdp₀ hnimp hnall hσ₀ hπ₀
  exact (sigma_pi_depthAt_uniq_iff hI hSeq hcm hds₀ hdp₀ hd hcm_cut hσ₀ hπ₀).1.trans
    (by rw [hzs.trans (evalNumeral_zero Q).symm])

/-- On every standard bounded formula `φ`, `sigmaDepthAt` and `piDepthAt` compute
`φ.sigmaStarDepth` and `φ.piStarDepth` in every model `M ⊨ T`. -/
theorem sigma_pi_depthAt_encodeBoundedFormula_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (cm d : M),
      cm ∈ I.domSet M → d ∈ I.domSet M →
      (hI.validIn_of_models M).proj cm =
        @evalNumeral _ (hI.validIn_of_models M).quotientStructure (encodeBoundedFormula φ) →
      (((sigmaDepthAt I β).Realize Empty.elim ![cm, d] ↔
          (hI.validIn_of_models M).proj d =
            @evalNumeral _ (hI.validIn_of_models M).quotientStructure φ.sigmaStarDepth) ∧
       ((piDepthAt I β).Realize Empty.elim ![cm, d] ↔
          (hI.validIn_of_models M).proj d =
            @evalNumeral _ (hI.validIn_of_models M).quotientStructure φ.piStarDepth)) := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q
  have hIM := hV.interprets_quotient
  have h_other : ∀ {cm d : M} {n : ℕ}, cm ∈ I.domSet M → d ∈ I.domSet M →
      hV.proj cm = evalNumeral Q n →
      (¬ ∃ a b : Q, impCodeF.Realize Empty.elim ![a, b, hV.proj cm]) →
      (¬ ∃ a : Q, allCodeF.Realize Empty.elim ![a, hV.proj cm]) →
      ((sigmaDepthAt I β).Realize Empty.elim ![cm, d] ↔ hV.proj d = 0) ∧
      ((piDepthAt I β).Realize Empty.elim ![cm, d] ↔ hV.proj d = 0) :=
    fun {cm d n} hcm hd hπc hnimp hnall ↦ by
      have hc := mem_seqCutDepth_of_proj_eq hI hSeq n hcm hπc
      have huE := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hc
      obtain ⟨ds₀, hds₀, hσ₀, _⟩ := huE.1; obtain ⟨dp₀, hdp₀, hπ₀, _⟩ := huE.2
      obtain ⟨hzs, hzp⟩ := sigma_pi_depthAt_other_of_mem_seqCutDepth hI hSeq hc
        hds₀ hdp₀ hnimp hnall hσ₀ hπ₀
      have hu := sigma_pi_depthAt_uniq_iff hI hSeq hcm hds₀ hdp₀ hd hc hσ₀ hπ₀
      exact ⟨hu.1.trans (by simp [hzs]), hu.2.trans (by simp [hzp])⟩
  intro k φ
  induction φ with
  | falsum =>
    intro cm d hcm hd hπc
    have hπ0 : hV.proj cm = 0 := by
      simpa [encodeBoundedFormula_falsum, falsumCode_def, show Nat.pair 0 0 = 0 from rfl,
        evalNumeral_eq_natCast] using hπc
    have hf : falsumCodeF.Realize Empty.elim ![hV.proj cm] := (realize_falsumCodeF_iff _).mpr hπ0
    simpa [evalNumeral_zero] using h_other hcm hd hπc
      (fun ⟨_, _, h⟩ ↦ falsumCode_ne_impCode_of_paMinus hf h)
      (fun ⟨_, h⟩ ↦ falsumCode_ne_allCode_of_paMinus hf h)
  | equal t₁ t₂ =>
    intro cm d hcm hd hπc
    have heq : equalCodeF.Realize Empty.elim
        ![((encodeTerm t₁ : ℕ) : Q), ((encodeTerm t₂ : ℕ) : Q), hV.proj cm] := by
      rw [hπc, evalNumeral_eq_natCast, encodeBoundedFormula_equal]
      exact equalCodeF_natCast_paMinus (encodeTerm t₁) (encodeTerm t₂)
    simpa [evalNumeral_zero] using h_other hcm hd hπc
      (fun ⟨_, _, h⟩ ↦ equalCode_ne_impCode_of_paMinus heq h)
      (fun ⟨_, h⟩ ↦ equalCode_ne_allCode_of_paMinus heq h)
  | @rel _ n R ts =>
    intro cm d hcm hd hπc
    have hrel : relCodeF.Realize Empty.elim
        ![((n : ℕ) : Q), ((ComputableLanguage.encodeRel R : ℕ) : Q),
          ((Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)) : ℕ) : Q), hV.proj cm] := by
      rw [hπc, evalNumeral_eq_natCast, encodeBoundedFormula_rel]
      exact relCodeF_natCast_paMinus n (ComputableLanguage.encodeRel R) _
    simpa [evalNumeral_zero] using h_other hcm hd hπc
      (fun ⟨_, _, h⟩ ↦ relCode_ne_impCode_of_paMinus hrel h)
      (fun ⟨_, h⟩ ↦ relCode_ne_allCode_of_paMinus hrel h)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro cm d hcm hd hπc
    have hcm_cut := mem_seqCutDepth_of_proj_eq hI hSeq _ hcm hπc
    have huE := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hcm_cut
    obtain ⟨ds₀, hds₀, hσ₀, _⟩ := huE.1; obtain ⟨dp₀, hdp₀, hπ₀, _⟩ := huE.2
    obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ₁))
    obtain ⟨bm, hbm, hπb⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ₂))
    obtain ⟨sa, hsa, hπsa⟩ := hIM.surjOn_dom (evalNumeral Q φ₁.sigmaStarDepth)
    obtain ⟨pa, hpa, hπpa⟩ := hIM.surjOn_dom (evalNumeral Q φ₁.piStarDepth)
    obtain ⟨sb, hsb, hπsb⟩ := hIM.surjOn_dom (evalNumeral Q φ₂.sigmaStarDepth)
    obtain ⟨pb, hpb, hπpb⟩ := hIM.surjOn_dom (evalNumeral Q φ₂.piStarDepth)
    have hσa := (ih₁ am sa ham hsa hπa).1.mpr hπsa
    have hπa' := (ih₁ am pa ham hpa hπa).2.mpr hπpa
    have hσb := (ih₂ bm sb hbm hsb hπb).1.mpr hπsb
    have hπb' := (ih₂ bm pb hbm hpb hπb).2.mpr hπpb
    have himpQ : impCodeF.Realize Empty.elim ![hV.proj am, hV.proj bm, hV.proj cm] := by
      rw [hπa, hπb, hπc, evalNumeral_eq_natCast, evalNumeral_eq_natCast, evalNumeral_eq_natCast,
        encodeBoundedFormula_imp]
      exact impCodeF_natCast_paMinus (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    obtain ⟨_, _, hds_max, hdp_max⟩ :=
      sigma_pi_depthAt_imp_of_mem_seqCutDepth hI hSeq hcm_cut ham hbm hsa hpa hsb hpb
        hds₀ hdp₀ himpQ hσa hπa' hσb hπb' hσ₀ hπ₀
    have hu := sigma_pi_depthAt_uniq_iff hI hSeq hcm hds₀ hdp₀ hd hcm_cut hσ₀ hπ₀
    rw [hds_max, hπpa, hπsb, evalNumeral_eq_natCast, evalNumeral_eq_natCast, max_natCast_eq] at hu
    rw [hdp_max, hπsa, hπpb, evalNumeral_eq_natCast, evalNumeral_eq_natCast, max_natCast_eq] at hu
    simpa [BoundedFormula.sigmaStarDepth_imp, BoundedFormula.piStarDepth_imp,
      evalNumeral_eq_natCast] using hu
  | all φ ih =>
    intro cm d hcm hd hπc
    have hcm_cut := mem_seqCutDepth_of_proj_eq hI hSeq _ hcm hπc
    have huE := sigma_pi_depthAt_existsUnique_of_mem_seqCutDepth hI hSeq hcm_cut
    obtain ⟨ds₀, hds₀, hσ₀, _⟩ := huE.1; obtain ⟨dp₀, hdp₀, hπ₀, _⟩ := huE.2
    obtain ⟨am, ham, hπa⟩ := hIM.surjOn_dom (evalNumeral Q (encodeBoundedFormula φ))
    obtain ⟨pa, hpa, hπpa⟩ := hIM.surjOn_dom (evalNumeral Q φ.piStarDepth)
    have hπa' := (ih am pa ham hpa hπa).2.mpr hπpa
    have hallQ : allCodeF.Realize Empty.elim ![hV.proj am, hV.proj cm] := by
      rw [hπa, hπc, evalNumeral_eq_natCast, evalNumeral_eq_natCast, encodeBoundedFormula_all]
      exact allCodeF_natCast_paMinus (encodeBoundedFormula φ)
    obtain ⟨_, hds_max, hdp_max⟩ := sigma_pi_depthAt_all_of_mem_seqCutDepth hI hSeq hcm_cut
      ham hpa hds₀ hdp₀ hallQ hπa' hσ₀ hπ₀
    have hu := sigma_pi_depthAt_uniq_iff hI hSeq hcm hds₀ hdp₀ hd hcm_cut hσ₀ hπ₀
    have h1 : (1 : Q) = ((1 : ℕ) : Q) := Nat.cast_one.symm
    rw [hds_max, hπpa, evalNumeral_eq_natCast, h1, max_natCast_eq, ← Nat.cast_add] at hu
    rw [hdp_max, hπpa, evalNumeral_eq_natCast, h1, max_natCast_eq] at hu
    simpa [BoundedFormula.sigmaStarDepth_all, BoundedFormula.piStarDepth_all,
      evalNumeral_eq_natCast] using hu

end DepthCut

end FirstOrder.Language
