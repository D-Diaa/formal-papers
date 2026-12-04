module

public import PaperLib.ModelTheory.SequentialTheory.FactFTerm

import TauCeti.ModelTheory.Semantics

/-!
# Quantifier-Free Satisfaction Tables and Inductive Cut Construction

This module defines the quantifier-free satisfaction cell and table predicates (`isQfTableF`,
`IsQfTable`, `SatCellProp`, `qfInductiveF`, `QfInductiveProp`) and proves extensionality, zero,
and successor closure (`qfInductiveF_ind`) needed to build `seqCutQF` and `qfSatF` in
`PaperLib.ModelTheory.SequentialTheory.FactFQf`.
-/

@[expose] public section


namespace FirstOrder.Arithmetic

open FirstOrder Language Structure BoundedFormula

section QfArithCodeHelpers

/-- Arithmetic formula asserting `&0 = 0` (`![x]`). -/
def isZeroF : Language.arithmetic.BoundedFormula Empty 1 :=
  (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' 0

/-- Semantic characterization of `isZeroF`. -/
@[simp]
theorem realize_isZeroF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x : M) :
    isZeroF.Realize Empty.elim ![x] ↔ x = 0 := by simp [isZeroF]

/-- Arithmetic formula matching tagged triple `(tag, r, sCode)` with argument list. -/
def taggedWithListF (tag r sCode : ℕ) : Language.arithmetic.BoundedFormula Empty (r + 1) :=
  ∃' ((taggedTripleCodeF tag).substBound
      ![((r : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin (r + 2))),
        ((sCode : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin (r + 2))),
        &(Fin.last (r + 1)), &(Fin.castSucc 0)] ⊓
    (listCodeFormula r).substBound (Fin.cases &(Fin.last (r + 1)) fun i ↦ &(i.succ.castSucc)))

/-- Semantic characterization of `taggedWithListF`. -/
theorem realize_taggedWithListF_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (tag r sCode : ℕ) (c : M) (ts : Fin r → M) :
    (taggedWithListF tag r sCode).Realize Empty.elim (Fin.cons c ts) ↔
      ∃ args : M, (taggedTripleCodeF tag).Realize Empty.elim ![(r : M), (sCode : M), args, c] ∧
        (listCodeFormula r).Realize Empty.elim (Fin.cons args ts) := by
  rw [taggedWithListF]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound]
  refine exists_congr fun args ↦ and_congr
    (iff_of_eq (congrArg ((taggedTripleCodeF tag).Realize Empty.elim)
      (by ext j; fin_cases j <;> simp [Fin.snoc_last])))
    (iff_of_eq (congrArg ((listCodeFormula r).Realize Empty.elim) (by
      ext j; refine Fin.cases (by simp [Fin.cases_zero, Fin.snoc_last]) (fun i ↦ ?_) j
      simp only [Fin.cases_succ, Fin.cons_succ, Function.comp_apply, Term.realize_var,
        Sum.elim_inr]; rw [Fin.snoc_castSucc]; rfl)))

/-- Strict subterm code bound for `taggedWithListF` in `paMinusTheory`. -/
theorem taggedWithListF_lt_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {tag r sCode : ℕ} (htag : 1 ≤ tag)
    {c : M} {ts : Fin r → M}
    (h : (taggedWithListF tag r sCode).Realize Empty.elim (Fin.cons c ts)) :
    ∀ i : Fin r, ts i < c := by
  obtain ⟨_, htr, hl⟩ := (realize_taggedWithListF_iff tag r sCode c ts).mp h
  obtain ⟨_, _, hq₁, hq₂, hc⟩ :=
    (realize_taggedTripleCodeF_iff tag (r : M) (sCode : M) _ c).mp htr
  have h1 : (1 : M) ≤ (tag : M) := by
    simpa only [Nat.cast_one] using (natCast_le_natCast_iff_paMinus 1 tag).mpr htag
  exact fun i ↦ (listCodeFormula_lt_of_paMinus hl i).trans
    (((pairFormula_le_of_paMinus hq₁).2.1.trans (pairFormula_le_of_paMinus hq₂).2.1).trans_lt
      (lt_pairFormula_of_one_le h1 hc))

/-- Injectivity of `taggedWithListF` over `paMinusTheory`. -/
theorem taggedWithListF_inj_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] {tag₁ tag₂ r₁ r₂ s₁ s₂ : ℕ}
    {c : M} {ts₁ : Fin r₁ → M} {ts₂ : Fin r₂ → M}
    (h₁ : (taggedWithListF tag₁ r₁ s₁).Realize Empty.elim (Fin.cons c ts₁))
    (h₂ : (taggedWithListF tag₂ r₂ s₂).Realize Empty.elim (Fin.cons c ts₂)) :
    tag₁ = tag₂ ∧ r₁ = r₂ ∧ s₁ = s₂ ∧ HEq ts₁ ts₂ := by
  obtain ⟨_, htr₁, hl₁⟩ := (realize_taggedWithListF_iff tag₁ r₁ s₁ c ts₁).mp h₁
  obtain ⟨_, htr₂, hl₂⟩ := (realize_taggedWithListF_iff tag₂ r₂ s₂ c ts₂).mp h₂
  obtain ⟨htag, hr, hs, hargs⟩ := taggedTripleCodeF_inj_of_paMinus htr₁ htr₂
  have _ := models_robinsonQ_of_models_paMinusTheory M
  have _ := models_theoryR_of_models_robinsonQ M
  have hr' : r₁ = r₂ :=
    evalNumeral_injective (M := M) (by simpa [evalNumeral_eq_natCast] using hr)
  have hs' : s₁ = s₂ :=
    evalNumeral_injective (M := M) (by simpa [evalNumeral_eq_natCast] using hs)
  subst hargs hr' htag hs'
  exact ⟨rfl, rfl, rfl, heq_of_eq (listCodeFormula_inj_of_paMinus hl₁ hl₂)⟩

/-- Disjointness of `taggedWithListF` (`tag ≥ 1`) from `falsumCodeF` in `paMinusTheory`. -/
theorem taggedWithListF_ne_falsumCode_of_paMinus {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory] {tag r sCode : ℕ}
    (htag : 1 ≤ tag) {c : M} {ts : Fin r → M}
    (h₁ : (taggedWithListF tag r sCode).Realize Empty.elim (Fin.cons c ts))
    (h₂ : falsumCodeF.Realize Empty.elim ![c]) : False := by
  obtain ⟨_, htr, _⟩ := (realize_taggedWithListF_iff tag r sCode c ts).mp h₁
  obtain ⟨_, _, _, _, hc⟩ := (realize_taggedTripleCodeF_iff tag (r : M) (sCode : M) _ c).mp htr
  rw [realize_falsumCodeF_iff] at h₂
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have h1 : (1 : M) ≤ (tag : M) := by
    simpa only [Nat.cast_one] using (natCast_le_natCast_iff_paMinus 1 tag).mpr htag
  have hlt := lt_pairFormula_of_one_le h1 hc; rw [h₂] at hlt; exact not_le_of_gt hlt zero_le

/-- Disjointness of `taggedWithListF` from `pair2CodeF` with distinct tag in `paMinusTheory`. -/
theorem taggedWithListF_ne_pair2Code_of_paMinus {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory] {tag k r sCode : ℕ}
    (hne : tag ≠ k) {c a b : M} {ts : Fin r → M}
    (h₁ : (taggedWithListF tag r sCode).Realize Empty.elim (Fin.cons c ts))
    (h₂ : (pair2CodeF k).Realize Empty.elim ![a, b, c]) : False := by
  obtain ⟨_, htr, _⟩ := (realize_taggedWithListF_iff tag r sCode c ts).mp h₁
  obtain ⟨_, _, _, _, hc₁⟩ :=
    (realize_taggedTripleCodeF_iff tag (r : M) (sCode : M) _ c).mp htr
  obtain ⟨_, _, hc₂⟩ := (realize_pair2CodeF_iff k a b c).mp h₂
  have _ := models_robinsonQ_of_models_paMinusTheory M
  have _ := models_theoryR_of_models_robinsonQ M
  exact hne (evalNumeral_injective (M := M)
    (by simpa [evalNumeral_eq_natCast] using (pairFormula_inj_of_paMinus hc₁ hc₂).1))

end QfArithCodeHelpers

end FirstOrder.Arithmetic

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

section QfSat

universe u v w w'

/-- Translated arithmetic formula applied to bound variable indices. -/
@[no_expose] def transArithVec {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic)
    {n k : ℕ} (ψ : Language.arithmetic.BoundedFormula Empty n) (idx : Fin n → Fin k) :
    L.BoundedFormula Empty k :=
  (I.translateFormula false ψ).substBound (fun i ↦ &(idx i))

private lemma realize_transArithVec_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    {n k : ℕ} (ψ : Language.arithmetic.BoundedFormula Empty n) (idx : Fin n → Fin k)
    {xs : Fin k → M} (hdom : ∀ i : Fin n, xs (idx i) ∈ I.domSet M) :
    (transArithVec I ψ idx).Realize Empty.elim xs ↔
      ψ.Realize Empty.elim (fun i ↦ π (xs (idx i))) := by
  rw [transArithVec, realize_substBound]
  have hsub : (fun i ↦ Term.realize (Sum.elim Empty.elim xs)
      (&(idx i) : L.Term (Empty ⊕ Fin k))) = fun i ↦ xs (idx i) := rfl
  rw [hsub, I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
      (xs := fun i ↦ xs (idx i)) hdom, Subsingleton.elim (π ∘ Empty.elim) Empty.elim]; rfl

/-- Equivalence enumerating all relation symbols of a finite language. -/
@[no_expose] noncomputable def relSymEquiv (L : Language.{0, 0}) [Finite L.Symbols] :
    (Σ r, L.Relations r) ≃ Fin (by
      classical
      have _ : Finite (Σ r, L.Relations r) :=
        Finite.of_injective (Sum.inr : (Σ r, L.Relations r) → L.Symbols) Sum.inr_injective
      let _ := Fintype.ofFinite (Σ r, L.Relations r)
      exact Fintype.card (Σ r, L.Relations r)) := by
  classical
  have _ : Finite (Σ r, L.Relations r) :=
    Finite.of_injective (Sum.inr : (Σ r, L.Relations r) → L.Symbols) Sum.inr_injective
  let _ := Fintype.ofFinite (Σ r, L.Relations r); exact Fintype.equivFin (Σ r, L.Relations r)

/-- Formula checking whether `c` encodes a relation-symbol atom. -/
@[no_expose] noncomputable def hasRelCodeF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic) :
    L.BoundedFormula Empty 1 :=
  disjFin _ fun idx ↦
    let p := (relSymEquiv L).symm idx
    exsN p.1 (conjFin p.1 (fun i ↦ domTerm I (Fin.natAdd 1 i)) ⊓
      transArithVec I (taggedWithListF 2 p.1 (ComputableLanguage.encodeRel p.2))
        (Fin.cases (Fin.castAdd p.1 0) fun i ↦ Fin.natAdd 1 i))

private lemma realize_hasRelCodeF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {π : M → N} (hI : I.Interprets M N π) {c : M} (hc : c ∈ I.domSet M) :
    (hasRelCodeF L I).Realize Empty.elim ![c] ↔
      ∃ (r : ℕ) (R : L.Relations r) (ts : Fin r → M), (∀ i, ts i ∈ I.domSet M) ∧
        (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
          (Fin.cons (π c) (fun i ↦ π (ts i))) := by
  have h_all : ∀ p : Σ r, L.Relations r,
      (exsN p.1 (conjFin p.1 (fun i ↦ domTerm I (Fin.natAdd 1 i)) ⊓
        transArithVec I (taggedWithListF 2 p.1 (ComputableLanguage.encodeRel p.2))
          (Fin.cases (Fin.castAdd p.1 0) fun i ↦ Fin.natAdd 1 i))).Realize Empty.elim ![c] ↔
        ∃ ts : Fin p.1 → M, (∀ i, ts i ∈ I.domSet M) ∧
          (taggedWithListF 2 p.1 (ComputableLanguage.encodeRel p.2)).Realize Empty.elim
            (Fin.cons (π c) (fun i ↦ π (ts i))) := fun ⟨r, R⟩ ↦ by
    rw [realize_exsN_iff]; refine exists_congr fun ts ↦ ?_
    simp only [BoundedFormula.realize_inf, realize_conjFin_iff, realize_domTerm_iff,
      Fin.addCases_right]
    refine and_congr_right fun hts ↦ ?_
    have hdom : ∀ i : Fin (r + 1), (Fin.addCases (motive := fun _ ↦ M) ![c] ts)
        (Fin.cases (Fin.castAdd r 0) (fun j ↦ Fin.natAdd 1 j) i) ∈ I.domSet M :=
      Fin.cases (by simpa [Fin.addCases_left] using hc)
        (fun j ↦ by simpa [Fin.addCases_right] using hts j)
    rw [realize_transArithVec_iff hI _ (Fin.cases (Fin.castAdd r 0) fun j ↦ Fin.natAdd 1 j) hdom]
    exact iff_of_eq (congrArg ((taggedWithListF 2 r _).Realize Empty.elim)
      (by ext j; exact Fin.cases (by simp [Fin.cases_zero, Fin.addCases_left])
            (fun i ↦ by simp [Fin.cases_succ, Fin.addCases_right]) j))
  rw [hasRelCodeF, realize_disjFin_iff]
  refine ⟨fun ⟨idx, h⟩ ↦ ⟨_, _, (h_all _).mp h⟩,
    fun ⟨r, R, h⟩ ↦ ⟨relSymEquiv L ⟨r, R⟩, (h_all _).mpr ?_⟩⟩
  rw [(relSymEquiv L).symm_apply_apply ⟨r, R⟩]; exact h

/-- Formula checking whether `c` is a tagged pair-of-codes node with tag `k`. -/
@[no_expose] def hasPair2CodeF {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (k : ℕ) : L.BoundedFormula Empty 1 :=
  exsN 2 (domTerm I 1 ⊓ domTerm I 2 ⊓ transArith3 I (pair2CodeF k) 1 2 0)

private lemma realize_hasPair2CodeF_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {π : M → N} (hI : I.Interprets M N π)
    (k : ℕ) {c : M} (hc : c ∈ I.domSet M) :
    (hasPair2CodeF I k).Realize Empty.elim ![c] ↔
      ∃ a b : N, (pair2CodeF k).Realize Empty.elim ![a, b, π c] := by
  rw [hasPair2CodeF, realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, realize_domTerm_iff]
  constructor
  · rintro ⟨ys, ⟨ha, hb⟩, hp⟩
    rw [realize_transArith3_iff hI (pair2CodeF k) 1 2 0 ha hb hc] at hp; exact ⟨_, _, hp⟩
  · rintro ⟨a, b, hp⟩
    obtain ⟨am, ha, hπa⟩ := hI.surjOn_dom a; obtain ⟨bm, hb, hπb⟩ := hI.surjOn_dom b
    refine ⟨![am, bm], ⟨ha, hb⟩, ?_⟩
    rw [realize_transArith3_iff hI (pair2CodeF k) 1 2 0 ha hb hc]
    simpa [Fin.addCases, hπa, hπb] using hp

/-- Satisfaction cell branch for equality formulas. -/
@[no_expose] noncomputable def equalSatBranch (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 4 :=
  exsN 4 (domTerm I 4 ⊓ domTerm I 5 ⊓ transArith3 I equalCodeF 4 5 0 ⊓
    subst3 (seqTermValF L I β) &4 &1 &6 ⊓ subst3 (seqTermValF L I β) &5 &1 &7 ⊓
    (transArith1 I isOneF 3 ⇔ (&6 =' &7)))

private lemma realize_equalSatBranch_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {π : M → N} (hI : I.Interprets M N π)
    {c b : M} (hc : c ∈ I.domSet M) (hb : b ∈ I.domSet M) (env ws : M) :
    (equalSatBranch L I β).Realize Empty.elim ![c, env, ws, b] ↔
      ∃ t₁ t₂ v₁ v₂ : M, t₁ ∈ I.domSet M ∧ t₂ ∈ I.domSet M ∧
        equalCodeF.Realize Empty.elim ![π t₁, π t₂, π c] ∧
        (seqTermValF L I β).Realize Empty.elim ![t₁, env, v₁] ∧
        (seqTermValF L I β).Realize Empty.elim ![t₂, env, v₂] ∧
        (isOneF.Realize Empty.elim ![π b] ↔ v₁ = v₂) := by
  rw [equalSatBranch, realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, realize_domTerm_iff, realize_subst3_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, and_assoc]
  refine ⟨fun ⟨ys, ht₁, ht₂, heq, hv₁, hv₂, hiff⟩ ↦ ?_,
    fun ⟨t₁, t₂, v₁, v₂, ht₁, ht₂, heq, hv₁, hv₂, hiff⟩ ↦
      ⟨![t₁, t₂, v₁, v₂], ht₁, ht₂, ?_, hv₁, hv₂, ?_⟩⟩
  · rw [realize_transArith3_iff hI equalCodeF 4 5 0 ht₁ ht₂ (by exact hc)] at heq
    rw [realize_transArith1_iff hI isOneF 3 (by exact hb)] at hiff
    exact ⟨ys 0, ys 1, ys 2, ys 3, ht₁, ht₂, heq, hv₁, hv₂, hiff⟩
  · rw [realize_transArith3_iff hI equalCodeF 4 5 0 ht₁ ht₂ hc]; exact heq
  · rw [realize_transArith1_iff hI isOneF 3 hb]; exact hiff

/-- Satisfaction cell branch for implication formulas. -/
@[no_expose] def impSatBranch {L : Language.{u, v}}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    L.BoundedFormula Empty 4 :=
  exsN 4 (domTerm I 4 ⊓ domTerm I 5 ⊓ domTerm I 6 ⊓ domTerm I 7 ⊓
    transArith3 I impCodeF 4 5 0 ⊓ subst3 (seqLookupF I β) &6 &4 &2 ⊓
    subst3 (seqLookupF I β) &7 &5 &2 ⊓
    (transArith1 I isOneF 3 ⇔ (transArith1 I isOneF 6 ⟹ transArith1 I isOneF 7)))

private lemma realize_impSatBranch_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {π : M → N} (hI : I.Interprets M N π) {c b : M} (hc : c ∈ I.domSet M)
    (hb : b ∈ I.domSet M) (env ws : M) :
    (impSatBranch I β).Realize Empty.elim ![c, env, ws, b] ↔
      ∃ c₁ c₂ b₁ b₂ : M, c₁ ∈ I.domSet M ∧ c₂ ∈ I.domSet M ∧
        b₁ ∈ I.domSet M ∧ b₂ ∈ I.domSet M ∧
        impCodeF.Realize Empty.elim ![π c₁, π c₂, π c] ∧
        (seqLookupF I β).Realize Empty.elim ![b₁, c₁, ws] ∧
        (seqLookupF I β).Realize Empty.elim ![b₂, c₂, ws] ∧
        (isOneF.Realize Empty.elim ![π b] ↔
          (isOneF.Realize Empty.elim ![π b₁] → isOneF.Realize Empty.elim ![π b₂])) := by
  rw [impSatBranch, realize_exsN_iff]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
    realize_domTerm_iff, realize_subst3_iff, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    and_assoc]
  refine ⟨fun ⟨ys, hc₁, hc₂, hb₁, hb₂, himp, hlk₁, hlk₂, hiff⟩ ↦ ?_,
    fun ⟨c₁, c₂, b₁, b₂, hc₁, hc₂, hb₁, hb₂, himp, hlk₁, hlk₂, hiff⟩ ↦
      ⟨![c₁, c₂, b₁, b₂], hc₁, hc₂, hb₁, hb₂, ?_, hlk₁, hlk₂, ?_⟩⟩
  · rw [realize_transArith3_iff hI impCodeF 4 5 0 hc₁ hc₂ (by exact hc)] at himp
    rw [realize_transArith1_iff hI isOneF 3 (by exact hb),
      realize_transArith1_iff hI isOneF 6 hb₁, realize_transArith1_iff hI isOneF 7 hb₂] at hiff
    exact ⟨ys 0, ys 1, ys 2, ys 3, hc₁, hc₂, hb₁, hb₂, himp, hlk₁, hlk₂, hiff⟩
  · rw [realize_transArith3_iff hI impCodeF 4 5 0 hc₁ hc₂ hc]; exact himp
  · rw [realize_transArith1_iff hI isOneF 3 hb, realize_transArith1_iff hI isOneF 6 hb₁,
      realize_transArith1_iff hI isOneF 7 hb₂]; exact hiff

/-- Satisfaction cell branch for relation-symbol atomic formulas. -/
@[no_expose] noncomputable def relSatBranch (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) (r : ℕ) (R : L.Relations r) : L.BoundedFormula Empty 4 :=
  let tIdx (i : Fin r) : Fin (4 + (r + r)) := Fin.natAdd 4 (i.castAdd r)
  let yIdx (i : Fin r) : Fin (4 + (r + r)) := Fin.natAdd 4 (Fin.natAdd r i)
  exsN (r + r) (conjFin r (fun i ↦ domTerm I (tIdx i)) ⊓
    transArithVec I (taggedWithListF 2 r (ComputableLanguage.encodeRel R))
      (Fin.cases (Fin.castAdd (r + r) 0) tIdx) ⊓
    conjFin r (fun i ↦
      subst3 (seqTermValF L I β) &(tIdx i) &(Fin.castAdd (r + r) 1) &(yIdx i)) ⊓
    (transArith1 I isOneF (Fin.castAdd (r + r) 3) ⇔ R.boundedFormula (fun i ↦ &(yIdx i))))

private lemma realize_relSatBranch_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {π : M → N} (hI : I.Interprets M N π)
    {c b : M} (hc : c ∈ I.domSet M) (hb : b ∈ I.domSet M) (env ws : M)
    (r : ℕ) (R : L.Relations r) :
    (relSatBranch L I β r R).Realize Empty.elim ![c, env, ws, b] ↔
      ∃ (ts : Fin r → M) (ys : Fin r → M), (∀ i, ts i ∈ I.domSet M) ∧
        (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
          (Fin.cons (π c) (fun i ↦ π (ts i))) ∧
        (∀ i, (seqTermValF L I β).Realize Empty.elim ![ts i, env, ys i]) ∧
        (isOneF.Realize Empty.elim ![π b] ↔ Structure.RelMap R ys) := by
  rw [relSatBranch, realize_exsN_iff]; set xs : Fin 4 → M := ![c, env, ws, b]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iff]
  constructor
  · rintro ⟨zs, ⟨⟨hts, htag⟩, hseq⟩, hrel⟩
    simp only [realize_conjFin_iff, realize_domTerm_iff, Fin.addCases_right] at hts
    have hdm : ∀ i : Fin (r + 1), (Fin.addCases (motive := fun _ ↦ M) xs zs)
        (Fin.cases (Fin.castAdd (r + r) 0) (fun j ↦ Fin.natAdd 4 (j.castAdd r)) i) ∈
        I.domSet M := Fin.cases (by exact hc) (fun j ↦ by simpa [Fin.addCases_right] using hts j)
    rw [realize_transArithVec_iff hI _ _ hdm] at htag
    have htag' : (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
        (Fin.cons (π c) (fun i ↦ π (zs (i.castAdd r)))) :=
      (congrArg ((taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim)
        (funext fun i ↦ Fin.cases (by simp [Fin.cases_zero, Fin.addCases_left, xs])
          (fun j ↦ by simp [Fin.cases_succ, Fin.addCases_right]) i)).mp htag
    simp only [realize_conjFin_iff, realize_subst3_iff, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.addCases_right, Fin.addCases_left] at hseq
    rw [realize_transArith1_iff hI isOneF _ (by exact hb)] at hrel
    simp only [Fin.addCases_left, BoundedFormula.realize_rel, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, Fin.addCases_right] at hrel
    exact ⟨fun i ↦ zs (i.castAdd r), fun i ↦ zs (Fin.natAdd r i), hts, htag', hseq, hrel⟩
  · rintro ⟨ts, ys, hts, htag, hseq, hrel⟩
    refine ⟨Fin.addCases (motive := fun _ ↦ M) ts ys, ?_⟩
    let zs := Fin.addCases (motive := fun _ ↦ M) ts ys
    have hdom : ∀ i : Fin (r + 1), (Fin.addCases (motive := fun _ ↦ M) xs zs)
        (Fin.cases (Fin.castAdd (r + r) 0) (fun j ↦ Fin.natAdd 4 (j.castAdd r)) i) ∈
        I.domSet M :=
      Fin.cases (by exact hc) (fun j ↦ by simpa [zs, Fin.addCases_right] using hts j)
    have h_ys : ∀ i : Fin r, Fin.addCases (motive := fun _ ↦ M) ts ys (i.addNat r) = ys i :=
      fun i ↦ by rw [show i.addNat r = Fin.natAdd r i from Fin.ext (Nat.add_comm _ _),
        Fin.addCases_right]
    refine ⟨⟨⟨by simpa [realize_conjFin_iff, realize_domTerm_iff, zs, Fin.addCases_right]
      using hts, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_transArithVec_iff hI _ _ hdom]
      exact (congrArg ((taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim)
        (funext fun i ↦ Fin.cases (by simp [Fin.cases_zero, Fin.addCases_left, xs])
          (fun j ↦ by simp [zs, Fin.cases_succ, Fin.addCases_right]) i)).mpr htag
    · simpa [realize_conjFin_iff, realize_subst3_iff, zs, Fin.addCases_right, Fin.addCases_left,
        xs, h_ys] using hseq
    · rw [realize_transArith1_iff hI isOneF _ (by exact hb)]
      simpa [BoundedFormula.realize_rel, zs, Fin.addCases_right, Fin.addCases_left, xs,
        h_ys] using hrel

/-- Local satisfaction cell condition formula for quantifier-free tables. -/
@[no_expose] noncomputable def satCellCond (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 4 :=
  let eR := relSymEquiv L
  let falsumBr := transArith1 I falsumCodeF 0 ⊓ transArith1 I isZeroF 3
  let relBr := disjFin _ fun idx ↦ relSatBranch L I β (eR.symm idx).1 (eR.symm idx).2
  let defBr := ∼(transArith1 I falsumCodeF 0) ⊓ ∼(subst1 (hasPair2CodeF I 1) &0) ⊓
    ∼(subst1 (hasRelCodeF L I) &0) ⊓ ∼(subst1 (hasPair2CodeF I 3) &0) ⊓
    transArith1 I isZeroF 3
  domTerm I 0 ⊓ domTerm I 3 ⊓ (transArith1 I isZeroF 3 ⊔ transArith1 I isOneF 3) ⊓
    (falsumBr ⊔ equalSatBranch L I β ⊔ relBr ⊔ impSatBranch I β ⊔ defBr)

/-- Semantic cell condition for a quantifier-free satisfaction table entry. -/
def SatCellProp (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (c env ws b : M) : Prop :=
  c ∈ I.domSet M ∧ b ∈ I.domSet M ∧
  (isZeroF.Realize Empty.elim ![π b] ∨ isOneF.Realize Empty.elim ![π b]) ∧
  ((falsumCodeF.Realize Empty.elim ![π c] ∧ isZeroF.Realize Empty.elim ![π b]) ∨
    (∃ t₁ t₂ v₁ v₂ : M, t₁ ∈ I.domSet M ∧ t₂ ∈ I.domSet M ∧
      equalCodeF.Realize Empty.elim ![π t₁, π t₂, π c] ∧
      (seqTermValF L I β).Realize Empty.elim ![t₁, env, v₁] ∧
      (seqTermValF L I β).Realize Empty.elim ![t₂, env, v₂] ∧
      (isOneF.Realize Empty.elim ![π b] ↔ v₁ = v₂)) ∨
    (∃ (r : ℕ) (R : L.Relations r) (ts ys : Fin r → M), (∀ i, ts i ∈ I.domSet M) ∧
      (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
        (Fin.cons (π c) (fun i ↦ π (ts i))) ∧
      (∀ i, (seqTermValF L I β).Realize Empty.elim ![ts i, env, ys i]) ∧
      (isOneF.Realize Empty.elim ![π b] ↔ Structure.RelMap R ys)) ∨
    (∃ c₁ c₂ b₁ b₂ : M, c₁ ∈ I.domSet M ∧ c₂ ∈ I.domSet M ∧
      b₁ ∈ I.domSet M ∧ b₂ ∈ I.domSet M ∧
      impCodeF.Realize Empty.elim ![π c₁, π c₂, π c] ∧
      (seqLookupF I β).Realize Empty.elim ![b₁, c₁, ws] ∧
      (seqLookupF I β).Realize Empty.elim ![b₂, c₂, ws] ∧
      (isOneF.Realize Empty.elim ![π b] ↔
        (isOneF.Realize Empty.elim ![π b₁] → isOneF.Realize Empty.elim ![π b₂]))) ∨
    (¬ falsumCodeF.Realize Empty.elim ![π c] ∧
      ¬ (∃ t₁ t₂ : N, equalCodeF.Realize Empty.elim ![t₁, t₂, π c]) ∧
      ¬ (∃ (r : ℕ) (R : L.Relations r) (ts : Fin r → M), (∀ i, ts i ∈ I.domSet M) ∧
        (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
          (Fin.cons (π c) (fun i ↦ π (ts i)))) ∧
      ¬ (∃ c₁ c₂ : N, impCodeF.Realize Empty.elim ![c₁, c₂, π c]) ∧
      isZeroF.Realize Empty.elim ![π b]))

private lemma realize_satCellCond_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {π : M → N} (hI : I.Interprets M N π) (c env ws b : M) :
    (satCellCond L I β).Realize Empty.elim ![c, env, ws, b] ↔
      SatCellProp L (I := I) (β := β) π c env ws b := by
  rw [satCellCond]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    realize_domTerm_iff, realize_disjFin_iff, realize_subst1_iff, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, and_assoc]
  change (c ∈ I.domSet M ∧ b ∈ I.domSet M ∧ _) ↔ _
  refine and_congr_right fun hc ↦ and_congr_right fun hb ↦ ?_
  have hc0 : (![c, env, ws, b] 0 : M) = c := rfl
  have hrelBr : (∃ idx, (relSatBranch L I β ((relSymEquiv L).symm idx).1
        ((relSymEquiv L).symm idx).2).Realize Empty.elim ![c, env, ws, b]) ↔
      ∃ (r : ℕ) (R : L.Relations r) (ts ys : Fin r → M), (∀ i, ts i ∈ I.domSet M) ∧
        (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
          (Fin.cons (π c) (fun i ↦ π (ts i))) ∧
        (∀ i, (seqTermValF L I β).Realize Empty.elim ![ts i, env, ys i]) ∧
        (isOneF.Realize Empty.elim ![π b] ↔ Structure.RelMap R ys) :=
    ⟨fun ⟨_, h⟩ ↦ ⟨_, _, (realize_relSatBranch_iff hI hc hb env ws _ _).mp h⟩,
     fun ⟨r, R, h⟩ ↦ ⟨relSymEquiv L ⟨r, R⟩, by
       rw [(relSymEquiv L).symm_apply_apply ⟨r, R⟩,
         realize_relSatBranch_iff hI hc hb env ws r R]; exact h⟩⟩
  rw [realize_transArith1_iff hI isZeroF 3 (xs := ![c, env, ws, b]) hb,
    realize_transArith1_iff hI isOneF 3 (xs := ![c, env, ws, b]) hb,
    realize_transArith1_iff hI falsumCodeF 0 (xs := ![c, env, ws, b]) hc,
    realize_equalSatBranch_iff hI hc hb, hrelBr, realize_impSatBranch_iff hI hc hb, hc0,
    realize_hasPair2CodeF_iff hI 1 hc, realize_hasRelCodeF_iff hI hc,
    realize_hasPair2CodeF_iff hI 3 hc]
  simp only [show pair2CodeF 1 = equalCodeF from rfl, show pair2CodeF 3 = impCodeF from rfl,
    or_assoc]; rfl

/-- Formula asserting `ws` is a sound quantifier-free satisfaction table up to code `m`. -/
@[no_expose]
noncomputable def isQfTableF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  domTerm I 0 ⊓
  ∀' ((domTerm I 3 ⊓ transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 3 0) ⟹
    (exsN 1 (domTerm I 4 ⊓ subst3 (extSeqFormula I β) &4 &3 &2 ⊓
        (satCellCond L I β).substBound ![&3, &1, &2, &4]) ⊓
      allsN 2 ((domTerm I 4 ⊓ domTerm I 5 ⊓
        subst3 (extSeqFormula I β) &4 &3 &2 ⊓
        subst3 (extSeqFormula I β) &5 &3 &2) ⟹ eqTerms I 4 5)))

/-- Semantic quantifier-free satisfaction table predicate up to `m`. -/
def IsQfTable (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (m env ws : M) : Prop :=
  m ∈ I.domSet M ∧
  ∀ c ∈ I.domSet M,
    Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
    (∃ b : M, b ∈ I.domSet M ∧ (extSeqFormula I β).Realize Empty.elim ![b, c, ws] ∧
      SatCellProp L (I := I) (β := β) π c env ws b) ∧
    (∀ b₁ b₂ : M, b₁ ∈ I.domSet M → b₂ ∈ I.domSet M →
      (extSeqFormula I β).Realize Empty.elim ![b₁, c, ws] →
      (extSeqFormula I β).Realize Empty.elim ![b₂, c, ws] → π b₁ = π b₂)

/-- Definitional iff unfolding of `IsQfTable`. -/
theorem isQfTable_iff (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M] [Language.arithmetic.Structure N] (π : M → N)
    (m env ws : M) :
    IsQfTable L (I := I) (β := β) π m env ws ↔
      m ∈ I.domSet M ∧
      ∀ c ∈ I.domSet M,
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
        (∃ b : M, b ∈ I.domSet M ∧ (extSeqFormula I β).Realize Empty.elim ![b, c, ws] ∧
          SatCellProp L (I := I) (β := β) π c env ws b) ∧
        (∀ b₁ b₂ : M, b₁ ∈ I.domSet M → b₂ ∈ I.domSet M →
          (extSeqFormula I β).Realize Empty.elim ![b₁, c, ws] →
          (extSeqFormula I β).Realize Empty.elim ![b₂, c, ws] → π b₁ = π b₂) :=
  Iff.rfl

/-- Semantic characterization of `isQfTableF`. -/
theorem realize_isQfTableF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π) (m env ws : M) :
    (isQfTableF L I β).Realize Empty.elim ![m, env, ws] ↔
      IsQfTable L (I := I) (β := β) π m env ws := by
  let _ := FirstOrder.Arithmetic.leOfStructure N; rw [isQfTableF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_domTerm_iff, realize_exsN_iff, realize_allsN_iff, realize_subst3_iff,
    realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr_right fun hm ↦ forall_congr' fun c ↦ ?_
  change m ∈ I.domSet M at hm
  have hle_c : ∀ _hc : c ∈ I.domSet M,
      (transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 3 0).Realize
        Empty.elim (Fin.snoc (α := fun _ ↦ M) ![m, env, ws] c) ↔
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] := fun hc ↦ by
    rw [realize_transArith2_iff hI _ 3 0 (by exact hc) hm]
    simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  refine ⟨fun h hc hle' ↦ ?_, fun h ⟨hc, hle'⟩ ↦ ?_⟩
  · obtain ⟨⟨ys, ⟨hb, hseq⟩, hcell⟩, huq⟩ := h ⟨hc, (hle_c hc).mpr hle'⟩
    have hcell' : (satCellCond L I β).Realize Empty.elim ![c, env, ws, ys 0] :=
      (congrArg ((satCellCond L I β).Realize Empty.elim)
        (funext fun i ↦ by fin_cases i <;> rfl)).mp hcell
    exact ⟨⟨ys 0, hb, hseq, (realize_satCellCond_iff hI c env ws (ys 0)).mp hcell'⟩,
      fun b₁ b₂ hb₁ hb₂ h₁ h₂ ↦
        (realize_eqTerms_iff hI (4 : Fin 6) (5 : Fin 6) hb₁ hb₂).mp
          (huq ![b₁, b₂] ⟨⟨⟨hb₁, hb₂⟩, h₁⟩, h₂⟩)⟩
  · obtain ⟨⟨b, hb, hseq, hcell⟩, huq⟩ := h hc ((hle_c hc).mp hle')
    exact ⟨⟨![b], ⟨hb, hseq⟩, (congrArg ((satCellCond L I β).Realize Empty.elim)
        (funext fun i ↦ by fin_cases i <;> rfl)).mpr
        ((realize_satCellCond_iff hI c env ws b).mpr hcell)⟩,
      fun ys ⟨⟨⟨hb₁, hb₂⟩, h₁⟩, h₂⟩ ↦
        (realize_eqTerms_iff hI (4 : Fin 6) (5 : Fin 6) hb₁ hb₂).mpr
          (huq (ys 0) (ys 1) hb₁ hb₂ h₁ h₂)⟩

/-- Inductive cut formula asserting existence and uniqueness of `IsQfTable` up to `m`. -/
@[no_expose]
noncomputable def qfInductiveF (L : Language.{0, 0}) [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) : L.BoundedFormula Empty 1 :=
  (seqCutTerm L I β hI hSeq ⊓ seqCutDepth I β hI hSeq) ⊓ domTerm I 0 ⊓
  ∀' (∃' (subst3 (isQfTableF L I β) &0 &1 &2) ⊓
    allsN 2 ((subst3 (isQfTableF L I β) &0 &1 &2 ⊓ subst3 (isQfTableF L I β) &0 &1 &3) ⟹
      ∀' ((domTerm I 4 ⊓ transArith2 I (Term.le (L := Language.arithmetic) (&0) (&1)) 4 0) ⟹
        allsN 2 ((domTerm I 5 ⊓ domTerm I 6 ⊓ subst3 (extSeqFormula I β) &5 &4 &2 ⊓
          subst3 (extSeqFormula I β) &6 &4 &3) ⟹ eqTerms I 5 6))))

/-- Semantic inductive property corresponding to `qfInductiveF`. -/
def QfInductiveProp (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M N : Type*} [L.Structure M]
    [Language.arithmetic.Structure N] (π : M → N) (m : M) : Prop :=
  (seqCutTerm L I β hI hSeq).Realize Empty.elim ![m] ∧
  (seqCutDepth I β hI hSeq).Realize Empty.elim ![m] ∧ m ∈ I.domSet M ∧
  ∀ env : M, (∃ ws : M, IsQfTable L (I := I) (β := β) π m env ws) ∧
    (∀ ws₁ ws₂ : M, IsQfTable L (I := I) (β := β) π m env ws₁ →
      IsQfTable L (I := I) (β := β) π m env ws₂ → ∀ c ∈ I.domSet M,
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π c, π m] →
        ∀ b₁ b₂ : M, b₁ ∈ I.domSet M → b₂ ∈ I.domSet M →
          (extSeqFormula I β).Realize Empty.elim ![b₁, c, ws₁] →
          (extSeqFormula I β).Realize Empty.elim ![b₂, c, ws₂] → π b₁ = π b₂)

/-- Semantic characterization of `qfInductiveF`. -/
theorem realize_qfInductiveF_iff {L : Language.{0, 0}} [Finite L.Symbols]
    [ComputableLanguage L] {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI' : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (m : M) :
    (qfInductiveF L I β hI' hSeq).Realize Empty.elim ![m] ↔ QfInductiveProp L hI' hSeq π m := by
  let _ := FirstOrder.Arithmetic.leOfStructure N; rw [qfInductiveF]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, realize_domTerm_iff, realize_allsN_iff, realize_subst3_iff,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have hm0 : ![m] 0 = m := rfl; simp only [hm0, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hm ↦
    forall_congr' fun env ↦ and_congr
      ⟨fun ⟨ws, h⟩ ↦ ⟨ws, (realize_isQfTableF_iff hI m env ws).mp h⟩,
       fun ⟨ws, h⟩ ↦ ⟨ws, (realize_isQfTableF_iff hI m env ws).mpr h⟩⟩ ?_
  have h_all : ∀ {P : (Fin 2 → M) → Prop},
      (∀ ys : Fin 2 → M, P ys) ↔ ∀ a b : M, P ![a, b] := fun {P} ↦
    ⟨fun h a b ↦ h ![a, b], fun h ys ↦ by
      have h' := h (ys 0) (ys 1)
      rwa [show ![ys 0, ys 1] = ys from funext fun i ↦ by fin_cases i <;> rfl] at h'⟩
  rw [h_all]; refine forall₂_congr fun ws₁ ws₂ ↦ ?_
  set xs : Fin 4 → M :=
    Fin.addCases (motive := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) ![m] env) ![ws₁, ws₂]
  change ((isQfTableF L I β).Realize Empty.elim ![xs 0, xs 1, xs 2] ∧
      (isQfTableF L I β).Realize Empty.elim ![xs 0, xs 1, xs 3]) → _ ↔ _
  rw [show xs 0 = m from rfl, show xs 1 = env from rfl, show xs 2 = ws₁ from rfl,
    show xs 3 = ws₂ from rfl, realize_isQfTableF_iff hI m env ws₁,
    realize_isQfTableF_iff hI m env ws₂, and_imp]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  set v : Fin 5 → M := Fin.snoc (α := fun _ ↦ M) xs c; have hv4 : v 4 = c := rfl
  rw [hv4, and_imp]; refine forall_congr' fun hc ↦ imp_congr ?_ ?_
  · rw [realize_transArith2_iff hI _ 4 0 (hv4 ▸ hc) hm, hv4]
    simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  · simp only [and_imp]
    exact ⟨fun h b₁ b₂ hb₁ hb₂ h₁ h₂ ↦
        (realize_eqTerms_iff hI (5 : Fin 7) (6 : Fin 7) hb₁ hb₂).mp
          (h ![b₁, b₂] hb₁ hb₂ h₁ h₂),
      fun h ys hb₁ hb₂ h₁ h₂ ↦
        (realize_eqTerms_iff hI (5 : Fin 7) (6 : Fin 7) hb₁ hb₂).mpr
        (h (ys 0) (ys 1) hb₁ hb₂ h₁ h₂)⟩

private lemma satCellProp_congr {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M N : Type*} [L.Structure M]
    [CommSemiring N] [LinearOrder N] [CompatibleArithmetic N] [N ⊨ paMinusTheory]
    {π : M → N} (hI : I.Interprets M N π) {c env ws ws' b : M}
    (hws : ∀ a : M, a ∈ I.domSet M → π a < π c → ∀ d : M, d ∈ I.domSet M →
      ((extSeqFormula I β).Realize Empty.elim ![d, a, ws'] ↔
        (extSeqFormula I β).Realize Empty.elim ![d, a, ws]))
    (h : SatCellProp L (I := I) (β := β) π c env ws b) :
    SatCellProp L (I := I) (β := β) π c env ws' b := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2 with hf | heq | hrel | himp | hdef
  · exact Or.inl hf
  · exact Or.inr <| Or.inl heq
  · exact Or.inr <| Or.inr <| Or.inl hrel
  · obtain ⟨c₁, c₂, b₁, b₂, hc₁, hc₂, hb₁, hb₂, himpc, hlk₁, hlk₂, hiff⟩ :=
      himp
    have hlt := impCodeF_lt_of_paMinus himpc
    have hlk : ∀ a d : M, a ∈ I.domSet M → π a < π c →
        ((seqLookupF I β).Realize Empty.elim ![d, a, ws'] ↔
          (seqLookupF I β).Realize Empty.elim ![d, a, ws]) := fun a d ha hac ↦ by
      rw [realize_seqLookupF_iff hI, realize_seqLookupF_iff hI]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        exists_congr fun d' ↦
        and_congr_right fun hd' ↦ and_congr_right fun _ ↦ hws a ha hac d' hd'
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨c₁, c₂, b₁, b₂, hc₁, hc₂, hb₁, hb₂, himpc,
        (hlk c₁ b₁ hc₁ hlt.2.2.1).mpr hlk₁,
        (hlk c₂ b₂ hc₂ hlt.2.2.2).mpr hlk₂, hiff⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr hdef

/-- Downward closure of `seqCutTerm` along `≤` over `T`. -/
theorem seqCutTerm_downward {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c a : M} (hc_dom : c ∈ I.domSet M)
    (hc : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![c]) (ha : a ∈ I.domSet M)
    (hle : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj a, hV.proj c]) :
    (seqCutTerm L I β hI hSeq).Realize Empty.elim ![a] := by
  let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
  exact (I.realize_cutDownwardClosedSentence_iff hV.interprets_quotient
    (seqCutTerm L I β hI hSeq)).mp
    ((isDefinableCut_seqCutTerm L I β hI hSeq).2.2.2.2.2.2.realize_sentence M)
      c a hc_dom ha hc hle

/-- Uniqueness of quantifier-free cell truth values modulo `I`-equivalence. -/
theorem satCellProp_uniq {L : Language.{0, 0}} [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hI : T.InterpretsVia paMinusTheory I)
    (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) {M : Type w} [Nonempty M] [L.Structure M]
    [M ⊨ T] {c env ws₁ ws₂ b₁ b₂ : M}
    (hc_cut : (seqCutTerm L I β hI hSeq).Realize Empty.elim ![c])
    (h1 : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      SatCellProp L (I := I) (β := β) hV.proj c env ws₁ b₁)
    (h2 : let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      SatCellProp L (I := I) (β := β) hV.proj c env ws₂ b₂)
    (hagree_ws : ∀ a ∈ I.domSet M,
      let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ : I.InterpretedQuotient M hV.equivalence ⊨ paMinusTheory := hI.models_quotient M
      let _ := linearOrderOfPaMinus (I.InterpretedQuotient M hV.equivalence)
      hV.proj a < hV.proj c → ∀ d₁ d₂ : M, d₁ ∈ I.domSet M → d₂ ∈ I.domSet M →
        (extSeqFormula I β).Realize Empty.elim ![d₁, a, ws₁] →
        (extSeqFormula I β).Realize Empty.elim ![d₂, a, ws₂] → hV.proj d₁ = hV.proj d₂) :
    (hI.validIn_of_models M).proj b₁ = (hI.validIn_of_models M).proj b₂ := by
  let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
  let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
  let _ := compatibleArithmeticOfPaMinus Q; have hIM := hV.interprets_quotient
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : Q ⊨ paMinusTheory)
  have hbit : ∀ {x y : Q},
      (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (x = 1 ↔ y = 1) → x = y := by
    intro x y hx hy hiff; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact absurd (hiff.mpr rfl) zero_ne_one | exact absurd (hiff.mp rfl) zero_ne_one
  refine hbit (by simpa only [realize_isZeroF_iff, realize_isOneF_iff] using h1.2.2.1)
    (by simpa only [realize_isZeroF_iff, realize_isOneF_iff] using h2.2.2.1) ?_
  have hlk_eq : ∀ {a₁ a₂ y₁ y₂ : M}, a₁ ∈ I.domSet M → a₂ ∈ I.domSet M →
      hV.proj a₁ = hV.proj a₂ → hV.proj a₁ < hV.proj c →
      (seqLookupF I β).Realize Empty.elim ![y₁, a₁, ws₁] →
      (seqLookupF I β).Realize Empty.elim ![y₂, a₂, ws₂] →
      hV.proj y₁ = hV.proj y₂ := fun ha₁ ha₂ haeq hac hy₁ hy₂ ↦ by
    obtain ⟨_, _, d₁, hd₁, hπd₁, he₁⟩ := (realize_seqLookupF_iff hIM _ _ _).mp hy₁
    obtain ⟨_, _, d₂, hd₂, hπd₂, he₂⟩ := (realize_seqLookupF_iff hIM _ _ _).mp hy₂
    exact hπd₁.symm.trans <| (hagree_ws _ ha₁ hac d₁ d₂ hd₁ hd₂ he₁
      ((realize_extSeqFormula_congr hIM ha₂ ha₁ haeq.symm).mp he₂)).trans hπd₂
  have hterm_uniq : ∀ {t₁ t₂ v₁ v₂ : M}, t₁ ∈ I.domSet M → t₂ ∈ I.domSet M →
      hV.proj t₁ = hV.proj t₂ → hV.proj t₁ < hV.proj c →
      (seqTermValF L I β).Realize Empty.elim ![t₁, env, v₁] →
      (seqTermValF L I β).Realize Empty.elim ![t₂, env, v₂] → v₁ = v₂ :=
    fun {t₁ t₂ v₁ v₂} ht₁ ht₂ hteq hlt hv₁ hv₂ ↦ by
      obtain ⟨_, _, huniq⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq
        (seqCutTerm_downward hI hSeq h1.1 hc_cut ht₁ (by rw [relMap_le]; exact hlt.le)) env
      exact (huniq v₁ hv₁).trans
        (huniq v₂ ((seqTermValF_congr hIM ht₂ ht₁ hteq.symm env v₂).mp hv₂)).symm
  have hz_eq : ∀ {x y : Q}, isZeroF.Realize Empty.elim ![x] →
      isZeroF.Realize Empty.elim ![y] → (x = 1 ↔ y = 1) := fun hx hy ↦ by
    rw [realize_isZeroF_iff] at hx hy; rw [hx, hy]
  rcases h1.2.2.2 with ⟨hf₁, hz₁⟩ |
      ⟨t₁, t₂, v₁, v₂, ht₁, ht₂, heq₁, hv₁₁, hv₁₂, hiff₁⟩ |
      ⟨r₁, R₁, ts₁, ys₁, hts₁, htag₁, hseq₁, hiff₁⟩ |
      ⟨c₁, c₂, _, _, hc₁, hc₂, _, _, himp₁, hlk₁₁, hlk₁₂, hiff₁⟩ |
      ⟨hnf₁, hneq₁, hnrel₁, hnimp₁, hz₁⟩
  · rcases h2.2.2.2 with ⟨_, hz₂⟩ | ⟨_, _, _, _, _, _, heq₂, _⟩ |
        ⟨_, _, _, _, _, htag₂, _⟩ | ⟨_, _, _, _, _, _, _, _, himp₂, _⟩ | ⟨hnf₂, _⟩
    · exact hz_eq hz₁ hz₂
    · exact absurd heq₂ (falsumCode_ne_equalCode_of_paMinus hf₁)
    · exact absurd hf₁
        (taggedWithListF_ne_falsumCode_of_paMinus (by decide : 1 ≤ 2) htag₂)
    · exact absurd himp₂ (falsumCode_ne_impCode_of_paMinus hf₁)
    · exact absurd hf₁ hnf₂
  · rcases h2.2.2.2 with ⟨hf₂, _⟩ |
        ⟨t₁', t₂', v₁', v₂', ht₁', ht₂', heq₂, hv₂₁, hv₂₂, hiff₂⟩ |
        ⟨_, _, _, _, _, htag₂, _⟩ | ⟨_, _, _, _, _, _, _, _, himp₂, _⟩ |
        ⟨_, hneq₂, _⟩
    · exact absurd heq₁ (falsumCode_ne_equalCode_of_paMinus hf₂)
    · obtain ⟨_, hteq₁, hteq₂⟩ := pair2CodeF_inj_of_paMinus heq₁ heq₂
      have hlt := equalCodeF_lt_of_paMinus heq₁
      rw [← realize_isOneF_iff (M := Q), ← realize_isOneF_iff (M := Q), hiff₁, hiff₂,
        hterm_uniq ht₁ ht₁' hteq₁ hlt.1 hv₁₁ hv₂₁,
        hterm_uniq ht₂ ht₂' hteq₂ hlt.2 hv₁₂ hv₂₂]
    · exact absurd heq₁
        (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 1) htag₂)
    · exact absurd himp₂ (equalCode_ne_impCode_of_paMinus heq₁)
    · exact absurd ⟨_, _, heq₁⟩ hneq₂
  · rcases h2.2.2.2 with ⟨hf₂, _⟩ | ⟨_, _, _, _, _, _, heq₂, _⟩ |
        ⟨r₂, R₂, ts₂, ys₂, hts₂, htag₂, hseq₂, hiff₂⟩ |
        ⟨_, _, _, _, _, _, _, _, himp₂, _⟩ | ⟨_, _, hnrel₂, _⟩
    · exact absurd hf₂
        (taggedWithListF_ne_falsumCode_of_paMinus (by decide : 1 ≤ 2) htag₁)
    · exact absurd heq₂ (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 1) htag₁)
    · obtain ⟨_, hr, hR, hts⟩ := taggedWithListF_inj_of_paMinus htag₁ htag₂
      subst hr; obtain rfl := ComputableLanguage.encodeRel_injective hR
      have hlt := taggedWithListF_lt_of_paMinus (by decide : 1 ≤ 2) htag₁
      have hys : ys₁ = ys₂ := funext fun i ↦
        hterm_uniq (hts₁ i) (hts₂ i)
          (congrFun (eq_of_heq hts) i) (hlt i) (hseq₁ i) (hseq₂ i)
      rw [← realize_isOneF_iff (M := Q), ← realize_isOneF_iff (M := Q), hiff₁, hiff₂, hys]
    · exact absurd himp₂
        (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 3) htag₁)
    · exact absurd ⟨r₁, R₁, ts₁, hts₁, htag₁⟩ hnrel₂
  · rcases h2.2.2.2 with ⟨hf₂, _⟩ | ⟨_, _, _, _, _, _, heq₂, _⟩ |
        ⟨_, _, _, _, _, htag₂, _⟩ |
        ⟨c₁', c₂', _, _, hc₁', hc₂', _, _, himp₂, hlk₂₁, hlk₂₂, hiff₂⟩ |
        ⟨_, _, _, hnimp₂, _⟩
    · exact absurd himp₁ (falsumCode_ne_impCode_of_paMinus hf₂)
    · exact absurd himp₁ (equalCode_ne_impCode_of_paMinus heq₂)
    · exact absurd himp₁
        (taggedWithListF_ne_pair2Code_of_paMinus (by decide : 2 ≠ 3) htag₂)
    · obtain ⟨_, hceq₁, hceq₂⟩ := pair2CodeF_inj_of_paMinus himp₁ himp₂
      have hlt := impCodeF_lt_of_paMinus himp₁
      rw [← realize_isOneF_iff (M := Q), ← realize_isOneF_iff (M := Q), hiff₁, hiff₂,
        realize_isOneF_iff, realize_isOneF_iff, realize_isOneF_iff, realize_isOneF_iff,
        hlk_eq hc₁ hc₁' hceq₁ hlt.2.2.1 hlk₁₁ hlk₂₁,
        hlk_eq hc₂ hc₂' hceq₂ hlt.2.2.2 hlk₁₂ hlk₂₂]
    · exact absurd ⟨_, _, himp₁⟩ hnimp₂
  · rcases h2.2.2.2 with ⟨hf₂, _⟩ | ⟨_, _, _, _, _, _, heq₂, _⟩ |
        ⟨_, _, ts₂, _, hts₂, htag₂, _⟩ | ⟨_, _, _, _, _, _, _, _, himp₂, _⟩ |
        ⟨_, _, _, _, hz₂⟩
    · exact absurd hf₂ hnf₁
    · exact absurd ⟨_, _, heq₂⟩ hneq₁
    · exact absurd ⟨_, _, ts₂, hts₂, htag₂⟩ hnrel₁
    · exact absurd ⟨_, _, himp₂⟩ hnimp₁
    · exact hz_eq hz₁ hz₂

/-- `qfInductiveF` is `I`-extensional, holds at `0`, and is closed under successor in `T`. -/
theorem qfInductiveF_ind (L : Language.{0, 0}) [Finite L.Symbols] [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3}
    (hI : T.InterpretsVia paMinusTheory I) (hSeq : T ⊨ᵇ pudlakSeqExtensionSentence I β) :
    I.IsExtensional T (qfInductiveF L I β hI hSeq) ∧
      T ⊨ᵇ I.atNumeral (qfInductiveF L I β hI hSeq) 0 ∧
      T ⊨ᵇ I.cutClosedSuccSentence (qfInductiveF L I β hI hSeq) := by
  have hBase := (isDefinableCut_seqCutTerm L I β hI hSeq).inf hI.1
    (isDefinableCut_seqCutDepth I β hI hSeq)
  have hQ : T.InterpretsVia robinsonQ I :=
    ⟨hI.1, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ by
      let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
      have _ := hI.models_quotient M
      have _ := models_robinsonQ_of_models_paMinusTheory (I.InterpretedQuotient M hV.equivalence)
      exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
        (Theory.realize_sentence_of_mem robinsonQ hσ)⟩
  have hExtSeq : T ⊨ᵇ pudlakSeqExtensionSentence I (extSeqFormula I β) :=
    (Theory.IsSequentialVia.extSeq ⟨hQ, hSeq⟩).2
  have hExt : I.IsExtensional T (qfInductiveF L I β hI hSeq) := by
    rw [I.isExtensional_iff, Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let _ := hV.quotientStructure
    have hBaseExt := ((I.isExtensional_iff T _).mp hBase.1).realize_sentence M
    rw [SyntacticInterpretation.realize_extensionalitySentence_iff] at hBaseExt ⊢
    intro x y hx hy heq; have hπ := (hV.interprets_quotient.eqFormula_iff hx hy).mp heq
    have h_imp : ∀ m₁ m₂ : M,
        m₁ ∈ I.domSet M → m₂ ∈ I.domSet M → hV.proj m₁ = hV.proj m₂ →
        QfInductiveProp L hI hSeq hV.proj m₁ → QfInductiveProp L hI hSeq hV.proj m₂ :=
      fun m₁ m₂ hm₁ hm₂ hπm ⟨ht, hd, _, h⟩ ↦ by
        obtain ⟨ht', hd'⟩ := BoundedFormula.realize_inf.mp <| (hBaseExt m₁ m₂ hm₁ hm₂
          ((hV.interprets_quotient.eqFormula_iff hm₁ hm₂).mpr hπm)).mp
            (BoundedFormula.realize_inf.mpr ⟨ht, hd⟩)
        have htbl : ∀ env ws, IsQfTable L (I := I) (β := β) hV.proj m₁ env ws ↔
            IsQfTable L (I := I) (β := β) hV.proj m₂ env ws := fun env ws ↦ by
          simp only [IsQfTable, hm₁, hm₂, hπm, true_and]
        exact ⟨ht', hd', hm₂, fun env ↦ ⟨(exists_congr (htbl env)).mp (h env).1,
          fun ws₁ ws₂ h1 h2 c hc hle ↦ (h env).2 ws₁ ws₂
            ((htbl env ws₁).mpr h1) ((htbl env ws₂).mpr h2) c hc (hπm ▸ hle)⟩⟩
    rw [realize_qfInductiveF_iff hI hSeq hV.interprets_quotient x,
      realize_qfInductiveF_iff hI hSeq hV.interprets_quotient y]
    exact ⟨h_imp x y hx hy hπ, h_imp y x hy hx hπ.symm⟩
  have h0 : T ⊨ᵇ I.atNumeral (qfInductiveF L I β hI hSeq) 0 := by
    rw [Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
    let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q; have hIM := hV.interprets_quotient
    rw [I.realize_atNumeral_iff hIM]
    obtain ⟨z0, hz0, hπz0, hBase0⟩ :=
      (I.realize_atNumeral_iff hIM _ 0).mp (hBase.2.2.1.realize_sentence M)
    obtain ⟨hz0_t, hz0_d⟩ := BoundedFormula.realize_inf.mp hBase0
    have hπ0 : hV.proj z0 = 0 := hπz0.trans (evalNumeral_zero Q)
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp (hExtSeq.realize_sentence M)
    refine ⟨z0, hz0, hπz0,
      (realize_qfInductiveF_iff hI hSeq hIM z0).mpr ⟨hz0_t, hz0_d, hz0, fun _ ↦ ?_⟩⟩
    obtain ⟨ws, hws⟩ := hext (Classical.arbitrary M) z0 z0
    have hzero : ∀ {c : M}, Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
        ![hV.proj c, hV.proj z0] → hV.proj c = 0 := fun hle ↦
      le_antisymm ((relMap_le ![hV.proj _, 0]).mp (hπ0 ▸ hle)) zero_le
    have hw_entry : ∀ c ∈ I.domSet M,
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj c, hV.proj z0] →
        ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, c, ws] ↔ y = z0 :=
      fun c hc hle y ↦ by rw [hws c y hz0 hc hle, hπ0, hzero hle]; simp
    refine ⟨⟨ws, hz0, fun c hc hle ↦
      ⟨⟨z0, hz0, (hw_entry c hc hle z0).mpr rfl, hc, hz0,
        Or.inl ((realize_isZeroF_iff _).mpr hπ0),
        Or.inl ⟨(realize_falsumCodeF_iff _).mpr (hzero hle),
          (realize_isZeroF_iff _).mpr hπ0⟩⟩, fun d₁ d₂ _ _ hd1 hd2 ↦ by
        rw [(hw_entry c hc hle d₁).mp hd1, (hw_entry c hc hle d₂).mp hd2]⟩⟩,
      fun ws₁ ws₂ ht₁ ht₂ c hc hle b₁ b₂ hb₁ hb₂ hb1 hb2 ↦ ?_⟩
    have hc_term := seqCutTerm_downward hI hSeq hz0 hz0_t hc ((relMap_le _).mp hle)
    obtain ⟨d₁, hd₁, hed₁, hcs₁⟩ := (ht₁.2 c hc hle).1
    obtain ⟨d₂, hd₂, hed₂, hcs₂⟩ := (ht₂.2 c hc hle).1
    have heq := satCellProp_uniq hI hSeq hc_term hcs₁ hcs₂ fun a _ hlt _ _ _ _ _ _ ↦
      False.elim <| not_le_of_gt (hlt.trans_eq (hzero hle)) zero_le
    exact ((ht₁.2 c hc hle).2 b₁ d₁ hb₁ hd₁ hb1 hed₁).trans
      (heq.trans ((ht₂.2 c hc hle).2 d₂ b₂ hd₂ hb₂ hed₂ hb2))
  have hSucc : T ⊨ᵇ I.cutClosedSuccSentence (qfInductiveF L I β hI hSeq) := by
    rw [Theory.models_sentence_iff]; intro M
    let hV := hI.validIn_of_models M; let Q := I.InterpretedQuotient M hV.equivalence
    let _ := hV.quotientStructure; have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q; have _ := succAddOrderOfPaMinus Q
    have hIM := hV.interprets_quotient
    have hext := (realize_pudlakSeqExtensionSentence_iff hIM).mp (hExtSeq.realize_sentence M)
    rw [I.realize_cutClosedSuccSentence_iff hIM]; intro m m' hm hm' hΦm hπm'
    have hsucc : hV.proj m' = hV.proj m + 1 := by simpa [funMap_add, funMap_one] using hπm'
    obtain ⟨hm_t, hm_d, _, hM⟩ := (realize_qfInductiveF_iff hI hSeq hIM m).mp hΦm
    obtain ⟨hm'_t, hm'_d⟩ := BoundedFormula.realize_inf.mp
      (((I.realize_cutClosedSuccSentence_iff
      hIM _).mp (hBase.2.2.2.1.realize_sentence M)) m m' hm hm' (BoundedFormula.realize_inf.mpr
        ⟨hm_t, hm_d⟩) hπm')
    have hlt_le : ∀ {x : Q}, x < hV.proj m' → x ≤ hV.proj m := fun hx ↦
      Order.lt_add_one_iff.mp (hsucc ▸ hx)
    have hle_succ : ∀ {x : Q},
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, hV.proj m'] →
        (x ≤ hV.proj m ∧ x < hV.proj m') ∨ x = hV.proj m' := fun {x} hx ↦ by
      rcases lt_or_eq_of_le (hsucc ▸ (relMap_le ![x, hV.proj m']).mp hx) with hlt | heq
      · exact Or.inl ⟨Order.lt_add_one_iff.mp hlt, hsucc ▸ hlt⟩
      · exact Or.inr (heq.trans hsucc.symm)
    obtain ⟨z0, hz0, hπz0⟩ := hIM.surjOn_dom (evalNumeral Q 0)
    have hπ0 : hV.proj z0 = 0 := hπz0.trans (evalNumeral_zero Q)
    obtain ⟨z1, hz1, hπz1⟩ := hIM.surjOn_dom (evalNumeral Q 1)
    have hπ1 : hV.proj z1 = 1 := by
      simpa [evalNumeral_succ, evalNumeral_zero, funMap_add, funMap_one] using hπz1
    have hbit_w : ∀ P : Prop, ∃ b ∈ I.domSet M,
        (isZeroF.Realize Empty.elim ![hV.proj b] ∨ isOneF.Realize Empty.elim ![hV.proj b]) ∧
        (isOneF.Realize Empty.elim ![hV.proj b] ↔ P) := fun P ↦ by
      by_cases hP : P
      · exact ⟨z1, hz1, Or.inr ((realize_isOneF_iff _).mpr hπ1),
          by simp [realize_isOneF_iff, hπ1, hP]⟩
      · exact ⟨z0, hz0, Or.inl ((realize_isZeroF_iff _).mpr hπ0),
          by simp [realize_isOneF_iff, hπ0, zero_ne_one, hP]⟩
    have h_env : ∀ env : M, ∃ ws' : M, IsQfTable L (I := I) (β := β) hV.proj m' env ws' := by
      intro env; obtain ⟨ws, htbl⟩ := (hM env).1
      have hbM : ∃ bM ∈ I.domSet M, SatCellProp L (I := I) (β := β) hV.proj m' env ws bM := by
        by_cases hf : falsumCodeF.Realize Empty.elim ![hV.proj m']
        · exact ⟨z0, hz0, hm', hz0, Or.inl ((realize_isZeroF_iff _).mpr hπ0),
            Or.inl ⟨hf, (realize_isZeroF_iff _).mpr hπ0⟩⟩
        by_cases heq : ∃ t₁ t₂ : Q, equalCodeF.Realize Empty.elim ![t₁, t₂, hV.proj m']
        · obtain ⟨t₁, t₂, heq'⟩ := heq; have hlt := equalCodeF_lt_of_paMinus heq'
          obtain ⟨tm₁, htm₁, hπ₁⟩ := hIM.surjOn_dom t₁
          obtain ⟨tm₂, htm₂, hπ₂⟩ := hIM.surjOn_dom t₂
          obtain ⟨v₁, hv₁, _⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq
            (seqCutTerm_downward hI hSeq hm' hm'_t htm₁
              (by rw [relMap_le]; exact hπ₁ ▸ hlt.1.le)) env
          obtain ⟨v₂, hv₂, _⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq
            (seqCutTerm_downward hI hSeq hm' hm'_t htm₂
              (by rw [relMap_le]; exact hπ₂ ▸ hlt.2.le)) env
          obtain ⟨b, hb, hbit, hiff⟩ := hbit_w (v₁ = v₂)
          exact ⟨b, hb, hm', hb, hbit,
            Or.inr <| Or.inl ⟨tm₁, tm₂, v₁, v₂, htm₁, htm₂,
            by simpa [hπ₁, hπ₂] using heq', hv₁, hv₂, hiff⟩⟩
        by_cases hrel : ∃ (r : ℕ) (R : L.Relations r) (ts : Fin r → M),
            (∀ i, ts i ∈ I.domSet M) ∧
            (taggedWithListF 2 r (ComputableLanguage.encodeRel R)).Realize Empty.elim
              (Fin.cons (hV.proj m') (fun i ↦ hV.proj (ts i)))
        · obtain ⟨r, R, ts, hts, htag⟩ := hrel
          have hlt := taggedWithListF_lt_of_paMinus (by decide : 1 ≤ 2) htag
          have hys : ∀ i : Fin r,
              ∃ y : M, (seqTermValF L I β).Realize Empty.elim ![ts i, env, y] := fun i ↦ by
            obtain ⟨y, hy, _⟩ := seqTermValF_existsUnique_of_mem_seqCutTerm hI hSeq
              (seqCutTerm_downward hI hSeq hm' hm'_t (hts i)
                (by rw [relMap_le]; exact (hlt i).le)) env
            exact ⟨y, hy⟩
          let ys : Fin r → M := fun i ↦ Classical.choose (hys i)
          obtain ⟨b, hb, hbit, hiff⟩ := hbit_w (Structure.RelMap R ys)
          exact ⟨b, hb, hm', hb, hbit, Or.inr <| Or.inr <| Or.inl
            ⟨r, R, ts, ys, hts, htag, fun i ↦ Classical.choose_spec (hys i), hiff⟩⟩
        by_cases himp : ∃ c₁ c₂ : Q, impCodeF.Realize Empty.elim ![c₁, c₂, hV.proj m']
        · obtain ⟨c₁, c₂, himp'⟩ := himp; have hlt := impCodeF_lt_of_paMinus himp'
          obtain ⟨cm₁, hcm₁, hπ₁⟩ := hIM.surjOn_dom c₁
          obtain ⟨cm₂, hcm₂, hπ₂⟩ := hIM.surjOn_dom c₂
          obtain ⟨b₁, hb₁, heb₁, _⟩ :=
            (htbl.2 cm₁ hcm₁ ((relMap_le _).mpr (hlt_le (hπ₁ ▸ hlt.2.2.1)))).1
          obtain ⟨b₂, hb₂, heb₂, _⟩ :=
            (htbl.2 cm₂ hcm₂ ((relMap_le _).mpr (hlt_le (hπ₂ ▸ hlt.2.2.2)))).1
          obtain ⟨b, hb, hbit, hiff⟩ := hbit_w
            (isOneF.Realize Empty.elim ![hV.proj b₁] →
            isOneF.Realize Empty.elim ![hV.proj b₂])
          exact ⟨b, hb, hm', hb, hbit, Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨cm₁, cm₂, b₁, b₂, hcm₁, hcm₂, hb₁, hb₂,
              by simpa [hπ₁, hπ₂] using himp',
              (realize_seqLookupF_iff hIM b₁ cm₁ ws).mpr
                ⟨hb₁, hcm₁, b₁, hb₁, rfl, heb₁⟩,
              (realize_seqLookupF_iff hIM b₂ cm₂ ws).mpr
                ⟨hb₂, hcm₂, b₂, hb₂, rfl, heb₂⟩, hiff⟩⟩
        exact ⟨z0, hz0, hm', hz0, Or.inl ((realize_isZeroF_iff _).mpr hπ0),
          Or.inr <| Or.inr <| Or.inr <| Or.inr
            ⟨hf, heq, hrel, himp, (realize_isZeroF_iff _).mpr hπ0⟩⟩
      obtain ⟨bM, hbM, hcell_s⟩ := hbM; obtain ⟨ws', hws'⟩ := hext ws bM m'
      have hpres_s : ∀ a ∈ I.domSet M, hV.proj a < hV.proj m' → ∀ y : M,
          (extSeqFormula I β).Realize Empty.elim ![y, a, ws'] ↔
            (extSeqFormula I β).Realize Empty.elim ![y, a, ws] := fun a ha hlt y ↦ by
        rw [hws' a y hm' ha (by rw [relMap_le]; exact hlt.le), relMap_le, relMap_le]
        simp [hlt.le, hlt.not_ge, hlt.ne]
      refine ⟨ws', hm', fun c hc hle ↦ ?_⟩
      rcases hle_succ hle with ⟨hcm, hclt⟩ | hceq
      · have hle_m : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
            ![hV.proj c, hV.proj m] := (relMap_le _).mpr hcm
        obtain ⟨b, hb, hes, hcs⟩ := (htbl.2 c hc hle_m).1
        refine ⟨⟨b, hb, (hpres_s c hc hclt b).mpr hes,
            satCellProp_congr hIM (fun a ha hac d _ ↦ hpres_s a ha (hac.trans hclt) d) hcs⟩,
          fun d₁ d₂ hd₁ hd₂ h1 h2 ↦ (htbl.2 c hc hle_m).2 d₁ d₂ hd₁ hd₂
            ((hpres_s c hc hclt d₁).mp h1) ((hpres_s c hc hclt d₂).mp h2)⟩
      · have hws_c : ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, c, ws'] ↔ y = bM :=
          fun y ↦ by rw [hws' c y hm' hc hle]; simp [hceq]
        refine ⟨⟨bM, hbM, (hws_c bM).mpr rfl,
            satCellProp_congr hIM (fun a ha hac d _ ↦ hpres_s a ha (hceq ▸ hac) d)
              ⟨hc, hbM, by simpa only [hceq] using hcell_s.2.2⟩⟩,
          fun d₁ d₂ _ _ h1 h2 ↦ by rw [(hws_c d₁).mp h1, (hws_c d₂).mp h2]⟩
    refine (realize_qfInductiveF_iff hI hSeq hIM m').mpr
      ⟨hm'_t, hm'_d, hm', fun env ↦ ⟨h_env env, ?_⟩⟩
    have h_down : ∀ ws : M, IsQfTable L (I := I) (β := β) hV.proj m' env ws →
        IsQfTable L (I := I) (β := β) hV.proj m env ws := fun ws ht ↦
      ⟨hm, fun c hc hle ↦ ht.2 c hc ((relMap_le _).mpr <|
        ((relMap_le ![hV.proj c, hV.proj m]).mp hle).trans (hsucc ▸ le_self_add))⟩
    intro ws₁ ws₂ ht₁ ht₂ c hc hle
    rcases hle_succ hle with ⟨hcm, _⟩ | hceq
    · exact (hM env).2 ws₁ ws₂ (h_down ws₁ ht₁) (h_down ws₂ ht₂)
        c hc ((relMap_le _).mpr hcm)
    · have hc_term := seqCutTerm_downward hI hSeq hm' hm'_t hc
        (by rw [relMap_le]; exact hceq.le)
      obtain ⟨b₁, hb₁, hes₁, hcs₁⟩ := (ht₁.2 c hc hle).1
      obtain ⟨b₂, hb₂, hes₂, hcs₂⟩ := (ht₂.2 c hc hle).1
      have hagree_s : ∀ a ∈ I.domSet M,
          hV.proj a < hV.proj c → ∀ d₁ d₂ : M, d₁ ∈ I.domSet M →
          d₂ ∈ I.domSet M → (extSeqFormula I β).Realize Empty.elim ![d₁, a, ws₁] →
          (extSeqFormula I β).Realize Empty.elim ![d₂, a, ws₂] →
          hV.proj d₁ = hV.proj d₂ :=
        fun a ha hac ↦ (hM env).2 ws₁ ws₂ (h_down ws₁ ht₁) (h_down ws₂ ht₂) a ha
          ((relMap_le _).mpr (hlt_le (hceq ▸ hac)))
      have hb_eq := satCellProp_uniq hI hSeq hc_term hcs₁ hcs₂ hagree_s
      exact fun d₁ d₂ hd₁ hd₂ h1 h2 ↦
        ((ht₁.2 c hc hle).2 d₁ b₁ hd₁ hb₁ h1 hes₁).trans
        (hb_eq.trans ((ht₂.2 c hc hle).2 b₂ d₂ hb₂ hd₂ hes₂ h2))
  exact ⟨hExt, h0, hSucc⟩

end QfSat

end FirstOrder.Language
