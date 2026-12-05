module

public import PaperLib.Logic.MatrixLogic.ResiduatedParadefiniteLogic
public import PaperLib.Logic.MatrixLogic.ParadefiniteCalculi

/-!
# Analytic Set-Set Calculus for `⟨PP_6^⇒, ↑b⟩`

This module formalizes the 14-rule implication extension `MatrixLogic.ppSixResImpUpsetBCalc`
of `MatrixLogic.ppCalc` over `MatrixLogic.ppImpLang`, together with finitariness, matrix
soundness, and $\{p, {\sim}p, {\circ}p\}$-analytic completeness with respect to
`MatrixLogic.ppSixResImpMatrix Order.ParadefiniteSix.upsetB`.

## Main declarations

- `MatrixLogic.ppSixResImpRule1` through `MatrixLogic.ppSixResImpRule14`: the 14 $\textsc{Set-Set}$
  inference rules for Heyting implication over `⟨PP_6^⇒, ↑b⟩`.
- `MatrixLogic.ppSixResImpUpsetBCalc`: the combined $\{p, {\sim}p, {\circ}p\}$-analytic
  $\textsc{Set-Set}$ calculus extending `ppCalc` along `ppToPPImp`.
- `MatrixLogic.ppSixResImpUpsetBCalc_isFinitary`, `MatrixLogic.ppSixResImpUpsetBCalc_sound`,
  `MatrixLogic.ppSixResImpUpsetBCalc_complete_and_analytic`: finitariness, soundness, completeness,
  and $\{p, {\sim}p, {\circ}p\}$-analyticity.

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v

open FirstOrder FirstOrder.Language Order

namespace MatrixLogic

@[simp] private theorem term_var_subst {L : Language.{u, v}} {α β : Type*}
    (x : α) (σ : α → L.Term β) : (Term.var x).subst σ = σ x := rfl

private theorem func0_eq {L : Language.{u, v}} {P : Type*} (f : L.Functions 0)
    (ts : Fin 0 → L.Term P) : Term.func f ts = Term.func f ![] :=
  congrArg (Term.func f) (Matrix.empty_eq ts)

private theorem func1_eq {L : Language.{u, v}} {P : Type*} (f : L.Functions 1)
    (ts : Fin 1 → L.Term P) : Term.func f ts = Term.func f ![ts 0] :=
  congrArg (Term.func f) (funext (Fin.forall_fin_one.mpr rfl))

private theorem func2_eq {L : Language.{u, v}} {P : Type*} (f : L.Functions 2)
    (ts : Fin 2 → L.Term P) : Term.func f ts = Term.func f ![ts 0, ts 1] :=
  congrArg (Term.func f) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private theorem ppImpTerm_ind {P : Type*} {motive : ppImpLang.Term P → Prop}
    (var : ∀ x, motive (Term.var x)) (bot : motive ppImpBot) (top : motive ppImpTop)
    (neg : ∀ t, motive t → motive (ppImpNeg t)) (cons : ∀ t, motive t → motive (ppImpCons t))
    (and : ∀ t₀ t₁, motive t₀ → motive t₁ → motive (ppImpAnd t₀ t₁))
    (or : ∀ t₀ t₁, motive t₀ → motive t₁ → motive (ppImpOr t₀ t₁))
    (imp : ∀ t₀ t₁, motive t₀ → motive t₁ → motive (ppImpImp t₀ t₁))
    (t : ppImpLang.Term P) : motive t := by
  induction t with
  | var x => exact var x
  | func f ts ih =>
    rename_i n; revert ts ih; refine match n, f with
    | 0, BLNullOp.bot => fun ts _ ↦ (func0_eq _ ts).symm ▸ bot
    | 0, BLNullOp.top => fun ts _ ↦ (func0_eq _ ts).symm ▸ top
    | 1, PPUnaryOp.neg => fun ts ih ↦ (func1_eq _ ts).symm ▸ neg _ (ih 0)
    | 1, PPUnaryOp.cons => fun ts ih ↦ (func1_eq _ ts).symm ▸ cons _ (ih 0)
    | 2, DMImpBinOp.and => fun ts ih ↦ (func2_eq _ ts).symm ▸ and _ _ (ih 0) (ih 1)
    | 2, DMImpBinOp.or => fun ts ih ↦ (func2_eq _ ts).symm ▸ or _ _ (ih 0) (ih 1)
    | 2, DMImpBinOp.imp => fun ts ih ↦ (func2_eq _ ts).symm ▸ imp _ _ (ih 0) (ih 1)

private theorem ppToPPImp_realize {Q : Type*} (v : Q → ParadefiniteSix) (t : ppLang.Term Q) :
    (ppToPPImp.onTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rename_i n; revert ts ih; refine match n, f with
    | 0, BLNullOp.bot => fun ts _ ↦ by
      rw [show Term.func _ ts = ppBot from func0_eq _ ts, ppToPPImp_onTerm_ppBot,
        realize_ppImpBot, realize_ppBot]
    | 0, BLNullOp.top => fun ts _ ↦ by
      rw [show Term.func _ ts = ppTop from func0_eq _ ts, ppToPPImp_onTerm_ppTop,
        realize_ppImpTop, realize_ppTop]
    | 1, PPUnaryOp.neg => fun ts ih ↦ by
      rw [show Term.func _ ts = ppNeg (ts 0) from func1_eq _ ts, ppToPPImp_onTerm_ppNeg,
        realize_ppImpNeg, realize_ppNeg, ih 0]
    | 1, PPUnaryOp.cons => fun ts ih ↦ by
      rw [show Term.func _ ts = ppCons (ts 0) from func1_eq _ ts, ppToPPImp_onTerm_ppCons,
        realize_ppImpCons, realize_ppCons, ih 0]
    | 2, BLBinOp.and => fun ts ih ↦ by
      rw [show Term.func _ ts = ppAnd (ts 0) (ts 1) from func2_eq _ ts, ppToPPImp_onTerm_ppAnd,
        realize_ppImpAnd, realize_ppAnd, ih 0, ih 1]
    | 2, BLBinOp.or => fun ts ih ↦ by
      rw [show Term.func _ ts = ppOr (ts 0) (ts 1) from func2_eq _ ts, ppToPPImp_onTerm_ppOr,
        realize_ppImpOr, realize_ppOr, ih 0, ih 1]

section AnalyticCalculus

variable {P : Type*}

section
variable (p q : P)
/-- Implication rule 1: `{q} ▷ {p ⇒ q}`. -/
@[expose] def ppSixResImpRule1 : SetSetRule ppImpLang P :=
  ⟨{Term.var q}, {ppImpImp (Term.var p) (Term.var q)}⟩

/-- Implication rule 2: `{p, p ⇒ q} ▷ {q}`. -/
@[expose] def ppSixResImpRule2 : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpImp (Term.var p) (Term.var q)}, {Term.var q}⟩

/-- Implication rule 3: `{◦p} ▷ {p, p ⇒ q}`. -/
@[expose] def ppSixResImpRule3 : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpImp (Term.var p) (Term.var q)}⟩

/-- Implication rule 4: `∅ ▷ {p, ◦q, p ⇒ q}`. -/
@[expose] def ppSixResImpRule4 : SetSetRule ppImpLang P :=
  ⟨∅, {Term.var p, ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)}⟩

/-- Implication rule 5: `{~(p ⇒ q)} ▷ {~q}`. -/
@[expose] def ppSixResImpRule5 : SetSetRule ppImpLang P :=
  ⟨{ppImpNeg (ppImpImp (Term.var p) (Term.var q))}, {ppImpNeg (Term.var q)}⟩

/-- Implication rule 6: `{~q} ▷ {~p, ~(p ⇒ q)}`. -/
@[expose] def ppSixResImpRule6 : SetSetRule ppImpLang P :=
  ⟨{ppImpNeg (Term.var q)}, {ppImpNeg (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q))}⟩

/-- Implication rule 7: `{~p, ~(p ⇒ q)} ▷ {◦q}`. -/
@[expose] def ppSixResImpRule7 : SetSetRule ppImpLang P :=
  ⟨{ppImpNeg (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q))}, {ppImpCons (Term.var q)}⟩

/-- Implication rule 8: `{◦q} ▷ {◦p, q, ~(p ⇒ q)}`. -/
@[expose] def ppSixResImpRule8 : SetSetRule ppImpLang P := ⟨{ppImpCons (Term.var q)},
  {ppImpCons (Term.var p), Term.var q, ppImpNeg (ppImpImp (Term.var p) (Term.var q))}⟩

/-- Implication rule 9: `{~p, q, ~(p ⇒ q)} ▷ ∅`. -/
@[expose] def ppSixResImpRule9 : SetSetRule ppImpLang P :=
  ⟨{ppImpNeg (Term.var p), Term.var q, ppImpNeg (ppImpImp (Term.var p) (Term.var q))}, ∅⟩

/-- Implication rule 10: `{◦q} ▷ {◦(p ⇒ q)}`. -/
@[expose] def ppSixResImpRule10 : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var q)}, {ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩

/-- Implication rule 11: `{◦p, ◦(p ⇒ q)} ▷ {~p, ◦q}`. -/
@[expose] def ppSixResImpRule11 : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
    {ppImpNeg (Term.var p), ppImpCons (Term.var q)}⟩

/-- Implication rule 12: `{◦(p ⇒ q)} ▷ {◦q, p ⇒ q}`. -/
@[expose] def ppSixResImpRule12 : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q))},
    {ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)}⟩

/-- Implication rule 13: `∅ ▷ {p, ~(p ⇒ q), ◦(p ⇒ q)}`. -/
@[expose] def ppSixResImpRule13 : SetSetRule ppImpLang P := ⟨∅, {Term.var p,
  ppImpNeg (ppImpImp (Term.var p) (Term.var q)), ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩

/-- Implication rule 14: `{p ⇒ q} ▷ {◦p, ~(p ⇒ q), ◦(p ⇒ q)}`. -/
@[expose] def ppSixResImpRule14 : SetSetRule ppImpLang P := ⟨{ppImpImp (Term.var p) (Term.var q)},
  {ppImpCons (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩

theorem ppSixResImpRule1_def :
    ppSixResImpRule1 p q = ⟨{Term.var q}, {ppImpImp (Term.var p) (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule1_premises : (ppSixResImpRule1 p q).premises = {Term.var q} := rfl

@[simp] theorem ppSixResImpRule1_conclusions :
    (ppSixResImpRule1 p q).conclusions = {ppImpImp (Term.var p) (Term.var q)} := rfl

theorem ppSixResImpRule2_def :
    ppSixResImpRule2 p q = ⟨{Term.var p, ppImpImp (Term.var p) (Term.var q)}, {Term.var q}⟩ := rfl

@[simp] theorem ppSixResImpRule2_premises :
    (ppSixResImpRule2 p q).premises = {Term.var p, ppImpImp (Term.var p) (Term.var q)} := rfl

@[simp] theorem ppSixResImpRule2_conclusions :
    (ppSixResImpRule2 p q).conclusions = {Term.var q} := rfl

theorem ppSixResImpRule3_def : ppSixResImpRule3 p q =
    ⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpImp (Term.var p) (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule3_premises :
    (ppSixResImpRule3 p q).premises = {ppImpCons (Term.var p)} := rfl

@[simp] theorem ppSixResImpRule3_conclusions :
    (ppSixResImpRule3 p q).conclusions = {Term.var p, ppImpImp (Term.var p) (Term.var q)} := rfl

theorem ppSixResImpRule4_def : ppSixResImpRule4 p q =
    ⟨∅, {Term.var p, ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule4_premises : (ppSixResImpRule4 p q).premises = ∅ := rfl

@[simp] theorem ppSixResImpRule4_conclusions : (ppSixResImpRule4 p q).conclusions =
    {Term.var p, ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)} := rfl

theorem ppSixResImpRule5_def : ppSixResImpRule5 p q =
    ⟨{ppImpNeg (ppImpImp (Term.var p) (Term.var q))}, {ppImpNeg (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule5_premises :
    (ppSixResImpRule5 p q).premises = {ppImpNeg (ppImpImp (Term.var p) (Term.var q))} := rfl

@[simp] theorem ppSixResImpRule5_conclusions :
    (ppSixResImpRule5 p q).conclusions = {ppImpNeg (Term.var q)} := rfl

theorem ppSixResImpRule6_def : ppSixResImpRule6 p q = ⟨{ppImpNeg (Term.var q)},
    {ppImpNeg (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q))}⟩ := rfl

@[simp] theorem ppSixResImpRule6_premises :
    (ppSixResImpRule6 p q).premises = {ppImpNeg (Term.var q)} := rfl

@[simp] theorem ppSixResImpRule6_conclusions : (ppSixResImpRule6 p q).conclusions =
    {ppImpNeg (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q))} := rfl

theorem ppSixResImpRule7_def : ppSixResImpRule7 p q = ⟨{ppImpNeg (Term.var p),
    ppImpNeg (ppImpImp (Term.var p) (Term.var q))}, {ppImpCons (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule7_premises : (ppSixResImpRule7 p q).premises =
    {ppImpNeg (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q))} := rfl

@[simp] theorem ppSixResImpRule7_conclusions :
    (ppSixResImpRule7 p q).conclusions = {ppImpCons (Term.var q)} := rfl

theorem ppSixResImpRule8_def : ppSixResImpRule8 p q = ⟨{ppImpCons (Term.var q)},
    {ppImpCons (Term.var p), Term.var q, ppImpNeg (ppImpImp (Term.var p) (Term.var q))}⟩ := rfl

@[simp] theorem ppSixResImpRule8_premises :
    (ppSixResImpRule8 p q).premises = {ppImpCons (Term.var q)} := rfl

@[simp] theorem ppSixResImpRule8_conclusions : (ppSixResImpRule8 p q).conclusions =
    {ppImpCons (Term.var p), Term.var q, ppImpNeg (ppImpImp (Term.var p) (Term.var q))} := rfl

theorem ppSixResImpRule9_def : ppSixResImpRule9 p q =
    ⟨{ppImpNeg (Term.var p), Term.var q, ppImpNeg (ppImpImp (Term.var p) (Term.var q))}, ∅⟩ := rfl

@[simp] theorem ppSixResImpRule9_premises : (ppSixResImpRule9 p q).premises =
    {ppImpNeg (Term.var p), Term.var q, ppImpNeg (ppImpImp (Term.var p) (Term.var q))} := rfl

@[simp] theorem ppSixResImpRule9_conclusions : (ppSixResImpRule9 p q).conclusions = ∅ := rfl

theorem ppSixResImpRule10_def : ppSixResImpRule10 p q =
    ⟨{ppImpCons (Term.var q)}, {ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩ := rfl

@[simp] theorem ppSixResImpRule10_premises :
    (ppSixResImpRule10 p q).premises = {ppImpCons (Term.var q)} := rfl

@[simp] theorem ppSixResImpRule10_conclusions :
    (ppSixResImpRule10 p q).conclusions = {ppImpCons (ppImpImp (Term.var p) (Term.var q))} := rfl

theorem ppSixResImpRule11_def : ppSixResImpRule11 p q =
    ⟨{ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
      {ppImpNeg (Term.var p), ppImpCons (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule11_premises : (ppSixResImpRule11 p q).premises =
    {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))} := rfl

@[simp] theorem ppSixResImpRule11_conclusions :
    (ppSixResImpRule11 p q).conclusions = {ppImpNeg (Term.var p), ppImpCons (Term.var q)} := rfl

theorem ppSixResImpRule12_def : ppSixResImpRule12 p q =
    ⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q))},
      {ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)}⟩ := rfl

@[simp] theorem ppSixResImpRule12_premises :
    (ppSixResImpRule12 p q).premises = {ppImpCons (ppImpImp (Term.var p) (Term.var q))} := rfl

@[simp] theorem ppSixResImpRule12_conclusions : (ppSixResImpRule12 p q).conclusions =
    {ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)} := rfl

theorem ppSixResImpRule13_def : ppSixResImpRule13 p q = ⟨∅, {Term.var p,
    ppImpNeg (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩ := rfl

@[simp] theorem ppSixResImpRule13_premises : (ppSixResImpRule13 p q).premises = ∅ := rfl

@[simp] theorem ppSixResImpRule13_conclusions : (ppSixResImpRule13 p q).conclusions =
    {Term.var p, ppImpNeg (ppImpImp (Term.var p) (Term.var q)),
      ppImpCons (ppImpImp (Term.var p) (Term.var q))} := rfl

theorem ppSixResImpRule14_def : ppSixResImpRule14 p q = ⟨{ppImpImp (Term.var p) (Term.var q)},
    {ppImpCons (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q)),
      ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩ := rfl

@[simp] theorem ppSixResImpRule14_premises :
    (ppSixResImpRule14 p q).premises = {ppImpImp (Term.var p) (Term.var q)} := rfl

@[simp] theorem ppSixResImpRule14_conclusions : (ppSixResImpRule14 p q).conclusions =
    {ppImpCons (Term.var p), ppImpNeg (ppImpImp (Term.var p) (Term.var q)),
      ppImpCons (ppImpImp (Term.var p) (Term.var q))} := rfl
end

/-- The $\{p, {\sim}p, {\circ}p\}$-analytic $\textsc{Set-Set}$ calculus for
`⟨PP_6^⇒, ↑b⟩` over schema variables `p q : P`, extending `ppCalc p q` mapped via `ppToPPImp`
with `ppSixResImpRule1`..`ppSixResImpRule14`. -/
@[expose] def ppSixResImpUpsetBCalc (p q : P) : SetSetCalculus ppImpLang P where
  schemas := (SetSetRule.mapLanguage ppToPPImp '' (ppCalc p q).schemas) ∪
    {ppSixResImpRule1 p q, ppSixResImpRule2 p q, ppSixResImpRule3 p q, ppSixResImpRule4 p q,
     ppSixResImpRule5 p q, ppSixResImpRule6 p q, ppSixResImpRule7 p q, ppSixResImpRule8 p q,
     ppSixResImpRule9 p q, ppSixResImpRule10 p q, ppSixResImpRule11 p q,
     ppSixResImpRule12 p q, ppSixResImpRule13 p q, ppSixResImpRule14 p q}

/-- Definitional expansion of `ppSixResImpUpsetBCalc`. -/
theorem ppSixResImpUpsetBCalc_def (p q : P) : ppSixResImpUpsetBCalc p q =
    ⟨(SetSetRule.mapLanguage ppToPPImp '' (ppCalc p q).schemas) ∪
      {ppSixResImpRule1 p q, ppSixResImpRule2 p q, ppSixResImpRule3 p q, ppSixResImpRule4 p q,
       ppSixResImpRule5 p q, ppSixResImpRule6 p q, ppSixResImpRule7 p q, ppSixResImpRule8 p q,
       ppSixResImpRule9 p q, ppSixResImpRule10 p q, ppSixResImpRule11 p q,
       ppSixResImpRule12 p q, ppSixResImpRule13 p q, ppSixResImpRule14 p q}⟩ := rfl

@[simp] theorem ppSixResImpUpsetBCalc_schemas (p q : P) : (ppSixResImpUpsetBCalc p q).schemas =
    (SetSetRule.mapLanguage ppToPPImp '' (ppCalc p q).schemas) ∪
      {ppSixResImpRule1 p q, ppSixResImpRule2 p q, ppSixResImpRule3 p q, ppSixResImpRule4 p q,
       ppSixResImpRule5 p q, ppSixResImpRule6 p q, ppSixResImpRule7 p q, ppSixResImpRule8 p q,
       ppSixResImpRule9 p q, ppSixResImpRule10 p q, ppSixResImpRule11 p q,
       ppSixResImpRule12 p q, ppSixResImpRule13 p q, ppSixResImpRule14 p q} := rfl

/-- `ppSixResImpUpsetBCalc p q` is finitary. -/
theorem ppSixResImpUpsetBCalc_isFinitary (p q : P) : (ppSixResImpUpsetBCalc p q).IsFinitary := by
  intro r hr; rw [ppSixResImpUpsetBCalc_def] at hr
  rcases hr with ⟨r₀, hr₀, rfl⟩ | hr
  · obtain ⟨hp, hc⟩ := ppCalc_isFinitary p q r₀ hr₀; exact ⟨hp.image _, hc.image _⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

private def isPPSixDesigB : ParadefiniteSix → Bool | .b | .t | .et => true | _ => false

private theorem mem_upsetB_eq_bool (x : ParadefiniteSix) :
    x ∈ ParadefiniteSix.upsetB ↔ isPPSixDesigB x = true := by
  rw [ParadefiniteSix.mem_upsetB_iff]; cases x <;> decide

private theorem ppImp_check2 (prem conc : List (ppImpLang.Term (Fin 2)))
    (hdec : ∀ a y : ParadefiniteSix,
      (prem.all fun γ ↦ isPPSixDesigB (γ.realize ![a, y])) = true →
      (conc.any fun δ ↦ isPPSixDesigB (δ.realize ![a, y])) = true)
    (p q : P) {Γ Δ : Set (ppImpLang.Term P)}
    (hΓ : ∀ t, t ∈ Γ ↔ ∃ γ ∈ prem, t = γ.subst ![Term.var p, Term.var q] := by
      intro t; dsimp only [ppSixResImpRule1, ppSixResImpRule2, ppSixResImpRule3,
        ppSixResImpRule4, ppSixResImpRule5, ppSixResImpRule6, ppSixResImpRule7, ppSixResImpRule8,
        ppSixResImpRule9, ppSixResImpRule10, ppSixResImpRule11, ppSixResImpRule12,
        ppSixResImpRule13, ppSixResImpRule14]
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_and, exists_false,
        exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, ppImpImp_subst, ppImpNeg_subst, ppImpCons_subst,
        term_var_subst, Matrix.cons_val_zero, Matrix.cons_val_one, iff_self])
    (hΔ : ∀ t, t ∈ Δ ↔ ∃ δ ∈ conc, t = δ.subst ![Term.var p, Term.var q] := by
      intro t; dsimp only [ppSixResImpRule1, ppSixResImpRule2, ppSixResImpRule3,
        ppSixResImpRule4, ppSixResImpRule5, ppSixResImpRule6, ppSixResImpRule7, ppSixResImpRule8,
        ppSixResImpRule9, ppSixResImpRule10, ppSixResImpRule11, ppSixResImpRule12,
        ppSixResImpRule13, ppSixResImpRule14]
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_and, exists_false,
        exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, ppImpImp_subst, ppImpNeg_subst, ppImpCons_subst,
        term_var_subst, Matrix.cons_val_zero, Matrix.cons_val_one, iff_self]) :
    (ppSixResImpMatrix ParadefiniteSix.upsetB).setSetRel P Γ Δ := by
  rw [LogicalMatrix.setSetRel_iff]; intro v hv
  have hsub : (fun a : Fin 2 ↦
      Term.realize v ((![Term.var p, Term.var q] : Fin 2 → ppImpLang.Term P) a)) =
      ![v p, v q] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hpre : (prem.all fun γ ↦ isPPSixDesigB (γ.realize ![v p, v q])) = true :=
    List.all_eq_true.mpr fun γ hγ ↦ by
      rw [← mem_upsetB_eq_bool, ← hsub, ← Term.realize_subst]; exact hv _ ((hΓ _).mpr ⟨γ, hγ, rfl⟩)
  obtain ⟨δ, hδ, hδD⟩ := List.any_eq_true.mp (hdec (v p) (v q) hpre)
  exact ⟨δ.subst ![Term.var p, Term.var q], (hΔ _).mpr ⟨δ, hδ, rfl⟩,
    by rw [Term.realize_subst, hsub, ppSixResImpMatrix_designated, mem_upsetB_eq_bool]; exact hδD⟩

private abbrev v0 : ppImpLang.Term (Fin 2) := Term.var 0

private abbrev v1 : ppImpLang.Term (Fin 2) := Term.var 1

/-- `ppSixResImpUpsetBCalc p q` is sound with respect to
`ppSixResImpMatrix ParadefiniteSix.upsetB`. -/
theorem ppSixResImpUpsetBCalc_sound (p q : P) :
    (ppSixResImpUpsetBCalc p q).SoundForMatrix (ppSixResImpMatrix ParadefiniteSix.upsetB) := by
  intro r hr; rw [ppSixResImpUpsetBCalc_def] at hr
  rcases hr with ⟨r₀, hr₀, rfl⟩ | hr
  · have h0 := ppCalc_sound p q r₀ hr₀; rw [LogicalMatrix.setSetRel_iff] at h0 ⊢; intro v hv
    obtain ⟨δ, hδ, hδD⟩ := h0 v fun γ hγ ↦
      (ppToPPImp_realize v γ) ▸ hv (ppToPPImp.onTerm γ) ⟨γ, hγ, rfl⟩
    exact ⟨ppToPPImp.onTerm δ, ⟨δ, hδ, rfl⟩, by rw [ppToPPImp_realize]; exact hδD⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ppImp_check2 [v1] [ppImpImp v0 v1] (by decide) p q
    · exact ppImp_check2 [v0, ppImpImp v0 v1] [v1] (by decide) p q
    · exact ppImp_check2 [ppImpCons v0] [v0, ppImpImp v0 v1] (by decide) p q
    · exact ppImp_check2 [] [v0, ppImpCons v1, ppImpImp v0 v1] (by decide) p q
    · exact ppImp_check2 [ppImpNeg (ppImpImp v0 v1)] [ppImpNeg v1] (by decide) p q
    · exact ppImp_check2 [ppImpNeg v1] [ppImpNeg v0, ppImpNeg (ppImpImp v0 v1)] (by decide) p q
    · exact ppImp_check2 [ppImpNeg v0, ppImpNeg (ppImpImp v0 v1)] [ppImpCons v1] (by decide) p q
    · exact ppImp_check2 [ppImpCons v1]
        [ppImpCons v0, v1, ppImpNeg (ppImpImp v0 v1)] (by decide) p q
    · exact ppImp_check2 [ppImpNeg v0, v1, ppImpNeg (ppImpImp v0 v1)] [] (by decide) p q
    · exact ppImp_check2 [ppImpCons v1] [ppImpCons (ppImpImp v0 v1)] (by decide) p q
    · exact ppImp_check2 [ppImpCons v0, ppImpCons (ppImpImp v0 v1)]
        [ppImpNeg v0, ppImpCons v1] (by decide) p q
    · exact ppImp_check2 [ppImpCons (ppImpImp v0 v1)] [ppImpCons v1, ppImpImp v0 v1] (by decide) p q
    · exact ppImp_check2 []
        [v0, ppImpNeg (ppImpImp v0 v1), ppImpCons (ppImpImp v0 v1)] (by decide) p q
    · exact ppImp_check2 [ppImpImp v0 v1]
        [ppImpCons v0, ppImpNeg (ppImpImp v0 v1), ppImpCons (ppImpImp v0 v1)] (by decide) p q

private noncomputable def propBool (Q : Prop) : Bool := @decide Q (Classical.propDecidable Q)

@[simp] private theorem propBool_eq_true {Q : Prop} : propBool Q = true ↔ Q :=
  @decide_eq_true_iff Q (Classical.propDecidable Q)

@[simp] private theorem propBool_eq_false {Q : Prop} : propBool Q = false ↔ ¬ Q :=
  @decide_eq_false_iff_not Q (Classical.propDecidable Q)

private theorem propBool_congr {Q₁ Q₂ : Prop} (h : Q₁ ↔ Q₂) : propBool Q₁ = propBool Q₂ :=
  propext h ▸ rfl

private theorem propBool_and (A B : Prop) : propBool (A ∧ B) = (propBool A && propBool B) := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

private theorem propBool_or (A B : Prop) : propBool (A ∨ B) = (propBool A || propBool B) := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

private theorem propBool_not (A : Prop) : propBool (¬ A) = !propBool A := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', propBool_eq_true, propBool_eq_false]

private def decodeSixImp : Bool → Bool → Bool → ParadefiniteSix
  | true, false, true => .et | false, true, true => .ef
  | true, false, false => .t | false, true, false => .f
  | true, true, false => .b  | false, false, false => .n
  | true, true, true => .et  | false, false, true => .ef

private def validTripleImp (a b c : Bool) : Bool := (!c || a || b) && !(c && a && b)

private theorem decodeSixImp_inv (a b c : Bool) (hv : validTripleImp a b c = true) :
    InvolutionLattice.inv (decodeSixImp a b c) = decodeSixImp b a c := by revert a b c; decide

private theorem decodeSixImp_cons (a b c : Bool) (hv : validTripleImp a b c = true) :
    PerfectParadefiniteAlgebra.cons (decodeSixImp a b c) = decodeSixImp c (!c) true := by
  revert a b c; decide

private theorem decodeSixImp_inf (a0 b0 c0 a1 b1 c1 : Bool)
    (hv0 : validTripleImp a0 b0 c0 = true) (hv1 : validTripleImp a1 b1 c1 = true) :
    decodeSixImp a0 b0 c0 ⊓ decodeSixImp a1 b1 c1 =
      decodeSixImp (a0 && a1) (b0 || b1) ((c0 && c1) || (c0 && !a0) || (c1 && !a1)) := by
  revert a0 b0 c0 a1 b1 c1; decide

private theorem decodeSixImp_sup (a0 b0 c0 a1 b1 c1 : Bool)
    (hv0 : validTripleImp a0 b0 c0 = true) (hv1 : validTripleImp a1 b1 c1 = true) :
    decodeSixImp a0 b0 c0 ⊔ decodeSixImp a1 b1 c1 =
      decodeSixImp (a0 || a1) (b0 && b1) ((c0 && c1) || (c0 && a0) || (c1 && a1)) := by
  revert a0 b0 c0 a1 b1 c1; decide

private theorem decodeSixImp_mem_upsetB (a b c : Bool) :
    decodeSixImp a b c ∈ ParadefiniteSix.upsetB ↔ a = true := by
  rw [ParadefiniteSix.mem_upsetB_iff]; revert a b c; decide

private theorem validTriple_of_props {A B C : Prop} (h1 : C → A ∨ B) (h2 : ¬ (C ∧ A ∧ B)) :
    validTripleImp (propBool A) (propBool B) (propBool C) = true := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;>
    simp [validTripleImp, ha, hb, hc] <;> tauto

private theorem validTriple_neg_of_true {a b c : Bool}
    (hv : validTripleImp a b c = true) (hc : c = true) : b = !a := by revert a b c; decide

private theorem pb_or3 {A B C : Prop} (h : A ∨ B ∨ C) :
    (propBool A || propBool B || propBool C) = true := by rcases h with h | h | h <;> simp [h]

private theorem pb_imp {A B : Prop} (h : A → B) : (!propBool A || propBool B) = true := by
  by_cases ha : A <;> simp [ha, h]

private theorem pb_imp2 {A B C : Prop} (h : A → B → C) :
    (!(propBool A && propBool B) || propBool C) = true := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb, h]

private theorem pb_imp_or2 {A B C : Prop} (h : A → B ∨ C) :
    (!propBool A || propBool B || propBool C) = true := by
  by_cases ha : A
  · rcases h ha with hb | hc; { simp [hb] }; { simp [hc] }
  · simp [propBool_eq_false.mpr ha]

private theorem pb_imp_or3 {A B C D : Prop} (h : A → B ∨ C ∨ D) :
    (!propBool A || propBool B || propBool C || propBool D) = true := by
  by_cases ha : A
  · rcases h ha with hb | hc | hd; { simp [hb] }; { simp [hc] }; { simp [hd] }
  · simp [propBool_eq_false.mpr ha]

private theorem pb_imp2_or2 {A B C D : Prop} (h : A → B → C ∨ D) :
    (!(propBool A && propBool B) || propBool C || propBool D) = true := by
  by_cases ha : A
  · by_cases hb : B
    · rcases h ha hb with hc | hd; { simp [hc] }; { simp [hd] }
    · simp [propBool_eq_false.mpr hb]
  · simp [propBool_eq_false.mpr ha]

private theorem pb_not3 {A B C : Prop} (h : ¬ (A ∧ B ∧ C)) :
    (!(propBool A && propBool B && propBool C)) = true := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp_all

private theorem decodeSixImp_himp (a0 b0 c0 a1 b1 c1 a b c : Bool)
    (hv0 : validTripleImp a0 b0 c0 = true) (hv1 : validTripleImp a1 b1 c1 = true)
    (hv : validTripleImp a b c = true)
    (hr : ((!a1 || a) && (!(a0 && a) || a1) && (!c0 || a0 || a) && (a0 || c1 || a) &&
      (!b || b1) && (!b1 || b0 || b) && (!(b0 && b) || c1) && (!c1 || c0 || a1 || b) &&
      !(b0 && a1 && b) && (!c1 || c) && (!(c0 && c) || b0 || c1) && (!c || c1 || a) &&
      (a0 || b || c) && (!a || c0 || b || c)) = true) :
    decodeSixImp a0 b0 c0 ⇨ decodeSixImp a1 b1 c1 = decodeSixImp a b c := by
  revert a0 b0 c0 a1 b1 c1 a b c; decide

private theorem mapLanguage_comp {L₁ L₂ L₃ : Language.{u, v}} {Q : Type*}
    (F : L₁ →ᴸ L₂) (G : L₂ →ᴸ L₃) (r : SetSetRule L₁ Q) :
    (r.mapLanguage F).mapLanguage G = r.mapLanguage (G.comp F) := by
  ext x <;> simp only [SetSetRule.mapLanguage_premises, SetSetRule.mapLanguage_conclusions,
    Set.mem_image, LHom.comp_onTerm, Function.comp_apply] <;>
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩,
      by rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩

private theorem mem_ppImpCalc {p q : P} (r : SetSetRule ppLang P)
    (h : r = ppRule19 ∨ r = ppRule20 ∨ r = ppRule21 p ∨ r = ppRule22 p ∨ r = ppRule23 p ∨
      r = ppRule24 p ∨ r = ppRule25 p ∨ r = ppRule26 p q ∨ r = ppRule27 p q ∨ r = ppRule28 p q ∨
      r = ppRule29 p q ∨ r = ppRule30 p q ∨ r = ppRule31 p q ∨ r = ppRule32 p q ∨ r = ppRule33 p q ∨
      r = ppRule34 p q ∨ r = ppRule35 p q ∨ r = ppRule36 p q ∨ r = ppRule37 p q := by tauto) :
    r.mapLanguage ppToPPImp ∈ (ppSixResImpUpsetBCalc p q).schemas :=
  Or.inl ⟨r, Or.inr (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h), rfl⟩

private theorem mem_resCalc {p q : P} (r : SetSetRule ppImpLang P)
    (h : r = ppSixResImpRule1 p q ∨ r = ppSixResImpRule2 p q ∨ r = ppSixResImpRule3 p q ∨
      r = ppSixResImpRule4 p q ∨ r = ppSixResImpRule5 p q ∨ r = ppSixResImpRule6 p q ∨
      r = ppSixResImpRule7 p q ∨ r = ppSixResImpRule8 p q ∨ r = ppSixResImpRule9 p q ∨
      r = ppSixResImpRule10 p q ∨ r = ppSixResImpRule11 p q ∨ r = ppSixResImpRule12 p q ∨
      r = ppSixResImpRule13 p q ∨ r = ppSixResImpRule14 p q := by tauto) :
    r ∈ (ppSixResImpUpsetBCalc p q).schemas :=
  Or.inr (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h)

private noncomputable def bpVal {p q : P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition (ppSixResImpUpsetBCalc p q) S) (x : P) : ParadefiniteSix :=
  decodeSixImp (propBool (Term.var x ∈ bp.T)) (propBool (ppImpNeg (Term.var x) ∈ bp.T))
    (propBool (ppImpCons (Term.var x) ∈ bp.T))

private noncomputable abbrev bpRealizes {p q : P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition (ppSixResImpUpsetBCalc p q) S) (t : ppImpLang.Term P) : Prop :=
  t.realize (bpVal bp) = decodeSixImp (propBool (t ∈ bp.T))
    (propBool (ppImpNeg t ∈ bp.T)) (propBool (ppImpCons t ∈ bp.T))

private structure BPContext (p q : P) {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition (ppSixResImpUpsetBCalc p q) S) (Γ₀ : Set (ppImpLang.Term P)) : Prop where
  hpq : p ≠ q
  hΓ₀S : Γ₀ ⊆ S
  hconsS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpCons φ ∈ S
  hcl : DeMorganClosed ⟨ppImpBot, ppImpTop, ppImpNeg, ppImpAnd, ppImpOr⟩ Γ₀ bp.T
  hvalid : ∀ {ψ : ppImpLang.Term P}, ψ ∈ S → ppImpNeg ψ ∈ S → ppImpCons ψ ∈ S →
    validTripleImp (propBool (ψ ∈ bp.T)) (propBool (ppImpNeg ψ ∈ bp.T))
      (propBool (ppImpCons ψ ∈ bp.T)) = true
  hnegS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpNeg φ ∈ S

private theorem bp_c0 {R : SetSetCalculus ppImpLang P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition R S) (τ : P → ppImpLang.Term P) {r : SetSetRule ppImpLang P}
    (hr : r ∈ R.schemas) (hc : r.conclusions = ∅)
    (hp : ∀ γ ∈ r.premises, γ.subst τ ∈ bp.T) : False := by
  rcases r with ⟨_, _⟩; dsimp only at hc; subst hc; exact bp.rule_empty hr τ hp rfl

private theorem bp_c1 {R : SetSetCalculus ppImpLang P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition R S) (τ : P → ppImpLang.Term P) {r : SetSetRule ppImpLang P}
    (hr : r ∈ R.schemas) (b : ppImpLang.Term P) {b' : ppImpLang.Term P}
    (hc : r.conclusions = {b}) (hb : b.subst τ = b')
    (hp : ∀ γ ∈ r.premises, γ.subst τ ∈ bp.T) (hbS : b' ∈ S) : b' ∈ bp.T := by
  rcases r with ⟨_, _⟩; dsimp only at hc; subst hc
  rw [← hb] at hbS ⊢; exact bp.rule_single hr τ hp rfl hbS

private theorem bp_c2 {R : SetSetCalculus ppImpLang P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition R S) (τ : P → ppImpLang.Term P) {r : SetSetRule ppImpLang P}
    (hr : r ∈ R.schemas) (b₁ b₂ : ppImpLang.Term P) {b₁' b₂' : ppImpLang.Term P}
    (hc : r.conclusions = {b₁, b₂}) (hb₁ : b₁.subst τ = b₁') (hb₂ : b₂.subst τ = b₂')
    (hp : ∀ γ ∈ r.premises, γ.subst τ ∈ bp.T) (hb₁S : b₁' ∈ S) (hb₂S : b₂' ∈ S) :
    b₁' ∈ bp.T ∨ b₂' ∈ bp.T := by
  rcases r with ⟨_, _⟩; dsimp only at hc; subst hc
  rw [← hb₁] at hb₁S ⊢; rw [← hb₂] at hb₂S ⊢; exact bp.rule_pair hr τ hp rfl hb₁S hb₂S

private theorem bp_c3 {R : SetSetCalculus ppImpLang P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition R S) (τ : P → ppImpLang.Term P) {r : SetSetRule ppImpLang P}
    (hr : r ∈ R.schemas) (b₁ b₂ b₃ : ppImpLang.Term P) {b₁' b₂' b₃' : ppImpLang.Term P}
    (hc : r.conclusions = {b₁, b₂, b₃}) (hb₁ : b₁.subst τ = b₁') (hb₂ : b₂.subst τ = b₂')
    (hb₃ : b₃.subst τ = b₃') (hp : ∀ γ ∈ r.premises, γ.subst τ ∈ bp.T)
    (hb₁S : b₁' ∈ S) (hb₂S : b₂' ∈ S) (hb₃S : b₃' ∈ S) :
    b₁' ∈ bp.T ∨ b₂' ∈ bp.T ∨ b₃' ∈ bp.T := by
  rcases r with ⟨_, _⟩; dsimp only at hc; subst hc
  rw [← hb₁] at hb₁S ⊢; rw [← hb₂] at hb₂S ⊢; rw [← hb₃] at hb₃S ⊢
  obtain ⟨δ, hδ, hδT⟩ := bp.hrule _ hr τ hp (fun δ hδ ↦
    (Set.mem_insert_iff.mp hδ).elim (· ▸ hb₁S) fun hδ' ↦
      (Set.mem_insert_iff.mp hδ').elim (· ▸ hb₂S) fun hδ'' ↦ (Set.mem_singleton_iff.mp hδ'') ▸ hb₃S)
  exact (Set.mem_insert_iff.mp hδ).elim (fun h ↦ Or.inl (h ▸ hδT)) fun hδ' ↦
    (Set.mem_insert_iff.mp hδ').elim (fun h ↦ Or.inr (Or.inl (h ▸ hδT))) fun hδ'' ↦
      Or.inr (Or.inr ((Set.mem_singleton_iff.mp hδ'') ▸ hδT))

private theorem ppRule19_eq :
    (ppRule19 : SetSetRule ppLang P) = ⟨∅, {ppCons ppBot}⟩ := rfl

private theorem ppRule20_eq :
    (ppRule20 : SetSetRule ppLang P) = ⟨∅, {ppCons ppTop}⟩ := rfl

private theorem ppRule21_eq (p : P) :
    (ppRule21 p : SetSetRule ppLang P) = ⟨∅, {ppCons (ppCons (Term.var p))}⟩ := rfl

private theorem ppRule22_eq (p : P) :
    (ppRule22 p : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p)}, {ppCons (ppNeg (Term.var p))}⟩ := rfl

private theorem ppRule23_eq (p : P) :
    (ppRule23 p : SetSetRule ppLang P) =
      ⟨{ppCons (ppNeg (Term.var p))}, {ppCons (Term.var p)}⟩ := rfl

private theorem ppRule24_eq (p : P) :
    (ppRule24 p : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p)}, {Term.var p, ppNeg (Term.var p)}⟩ := rfl

private theorem ppRule25_eq (p : P) :
    (ppRule25 p : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p), Term.var p, ppNeg (Term.var p)}, ∅⟩ := rfl

private theorem ppRule26_eq (p q : P) :
    (ppRule26 p q : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p)}, {ppCons (ppAnd (Term.var p) (Term.var q)), Term.var p}⟩ := rfl

private theorem ppRule27_eq (p q : P) :
    (ppRule27 p q : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var q)}, {ppCons (ppAnd (Term.var p) (Term.var q)), Term.var q}⟩ := rfl

private theorem ppRule28_eq (p q : P) :
    (ppRule28 p q : SetSetRule ppLang P) =
      ⟨{ppCons (ppAnd (Term.var p) (Term.var q)), Term.var q}, {ppCons (Term.var p)}⟩ := rfl

private theorem ppRule29_eq (p q : P) :
    (ppRule29 p q : SetSetRule ppLang P) =
      ⟨{ppCons (ppAnd (Term.var p) (Term.var q)), Term.var p}, {ppCons (Term.var q)}⟩ := rfl

private theorem ppRule30_eq (p q : P) :
    (ppRule30 p q : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p), ppCons (Term.var q)},
        {ppCons (ppAnd (Term.var p) (Term.var q))}⟩ := rfl

private theorem ppRule31_eq (p q : P) :
    (ppRule31 p q : SetSetRule ppLang P) =
      ⟨{ppCons (ppAnd (Term.var p) (Term.var q))},
        {ppCons (Term.var p), ppCons (Term.var q)}⟩ := rfl

private theorem ppRule32_eq (p q : P) :
    (ppRule32 p q : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p), ppCons (Term.var q)},
        {ppCons (ppOr (Term.var p) (Term.var q))}⟩ := rfl

private theorem ppRule33_eq (p q : P) :
    (ppRule33 p q : SetSetRule ppLang P) =
      ⟨{ppCons (ppOr (Term.var p) (Term.var q))},
        {ppCons (Term.var p), ppCons (Term.var q)}⟩ := rfl

private theorem ppRule34_eq (p q : P) :
    (ppRule34 p q : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var p), Term.var p}, {ppCons (ppOr (Term.var p) (Term.var q))}⟩ := rfl

private theorem ppRule35_eq (p q : P) :
    (ppRule35 p q : SetSetRule ppLang P) =
      ⟨{ppCons (Term.var q), Term.var q}, {ppCons (ppOr (Term.var p) (Term.var q))}⟩ := rfl

private theorem ppRule36_eq (p q : P) :
    (ppRule36 p q : SetSetRule ppLang P) =
      ⟨{ppCons (ppOr (Term.var p) (Term.var q))}, {ppCons (Term.var p), Term.var q}⟩ := rfl

private theorem ppRule37_eq (p q : P) :
    (ppRule37 p q : SetSetRule ppLang P) =
      ⟨{ppCons (ppOr (Term.var p) (Term.var q))}, {ppCons (Term.var q), Term.var p}⟩ := rfl

private theorem bp_and_realize {p q : P} {S : Set (ppImpLang.Term P)}
    {bp : BoundedPartition (ppSixResImpUpsetBCalc p q) S} {Γ₀ : Set (ppImpLang.Term P)}
    (ctx : BPContext p q bp Γ₀) {t₀ t₁ : ppImpLang.Term P}
    (h0 : t₀ ∈ Γ₀) (h1 : t₁ ∈ Γ₀) (hφ : ppImpAnd t₀ t₁ ∈ Γ₀)
    (ih0 : bpRealizes bp t₀) (ih1 : bpRealizes bp t₁) : bpRealizes bp (ppImpAnd t₀ t₁) := by
  classical
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then t₀ else t₁
  have hpq := ctx.hpq
  have hcand_iff : ppImpCons (ppImpAnd t₀ t₁) ∈ bp.T ↔
      (ppImpCons t₀ ∈ bp.T ∧ ppImpCons t₁ ∈ bp.T) ∨
        (ppImpCons t₀ ∈ bp.T ∧ t₀ ∉ bp.T) ∨ (ppImpCons t₁ ∈ bp.T ∧ t₁ ∉ bp.T) := by
    constructor
    · intro hT
      rcases bp_c2 bp τ (mem_ppImpCalc (ppRule31 p q)) (ppImpCons (Term.var p))
        (ppImpCons (Term.var q)) (by rw [ppRule31_eq]; simp) (by simp [τ])
        (by simp [τ, hpq.symm]) (by rw [ppRule31_eq]; simp [τ, hpq.symm, hT])
        (ctx.hconsS h0) (ctx.hconsS h1) with hc0 | hc1
      · by_cases ht0 : t₀ ∈ bp.T
        · exact Or.inl ⟨hc0, bp_c1 bp τ (mem_ppImpCalc (ppRule29 p q)) (ppImpCons (Term.var q))
            (by rw [ppRule29_eq]; simp) (by simp [τ, hpq.symm])
            (by rw [ppRule29_eq]; simp [τ, hpq.symm, hT, ht0]) (ctx.hconsS h1)⟩
        · exact Or.inr (Or.inl ⟨hc0, ht0⟩)
      · by_cases ht1 : t₁ ∈ bp.T
        · exact Or.inl ⟨bp_c1 bp τ (mem_ppImpCalc (ppRule28 p q)) (ppImpCons (Term.var p))
            (by rw [ppRule28_eq]; simp) (by simp [τ])
            (by rw [ppRule28_eq]; simp [τ, hpq.symm, hT, ht1]) (ctx.hconsS h0), hc1⟩
        · exact Or.inr (Or.inr ⟨hc1, ht1⟩)
    · rintro (⟨hc0, hc1⟩ | ⟨hc0, hnt0⟩ | ⟨hc1, hnt1⟩)
      · exact bp_c1 bp τ (mem_ppImpCalc (ppRule30 p q))
          (ppImpCons (ppImpAnd (Term.var p) (Term.var q))) (by rw [ppRule30_eq]; simp)
          (by simp [τ, hpq.symm]) (by rw [ppRule30_eq]; simp [τ, hpq.symm, hc0, hc1])
          (ctx.hconsS hφ)
      · exact (bp_c2 bp τ (mem_ppImpCalc (ppRule26 p q))
          (ppImpCons (ppImpAnd (Term.var p) (Term.var q))) (Term.var p)
          (by rw [ppRule26_eq]; simp) (by simp [τ, hpq.symm]) (by simp [τ])
          (by rw [ppRule26_eq]; simp [τ, hc0]) (ctx.hconsS hφ) (ctx.hΓ₀S h0)).elim id
          (absurd · hnt0)
      · exact (bp_c2 bp τ (mem_ppImpCalc (ppRule27 p q))
          (ppImpCons (ppImpAnd (Term.var p) (Term.var q))) (Term.var q)
          (by rw [ppRule27_eq]; simp) (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm])
          (by rw [ppRule27_eq]; simp [τ, hpq.symm, hc1]) (ctx.hconsS hφ)
          (ctx.hΓ₀S h1)).elim id (absurd · hnt1)
  rw [bpRealizes, realize_ppImpAnd, ih0, ih1, decodeSixImp_inf _ _ _ _ _ _
    (ctx.hvalid (ctx.hΓ₀S h0) (ctx.hnegS h0) (ctx.hconsS h0))
    (ctx.hvalid (ctx.hΓ₀S h1) (ctx.hnegS h1) (ctx.hconsS h1))]
  congr 1
  · rw [propBool_congr (ctx.hcl.and_iff h0 h1 hφ), propBool_and]
  · rw [propBool_congr (ctx.hcl.neg_and_iff h0 h1 hφ), propBool_or]
  · rw [propBool_congr hcand_iff, propBool_or, propBool_or, propBool_and, propBool_and,
      propBool_and, propBool_not, propBool_not, Bool.or_assoc]

private theorem bp_or_realize {p q : P} {S : Set (ppImpLang.Term P)}
    {bp : BoundedPartition (ppSixResImpUpsetBCalc p q) S} {Γ₀ : Set (ppImpLang.Term P)}
    (ctx : BPContext p q bp Γ₀) {t₀ t₁ : ppImpLang.Term P}
    (h0 : t₀ ∈ Γ₀) (h1 : t₁ ∈ Γ₀) (hφ : ppImpOr t₀ t₁ ∈ Γ₀)
    (ih0 : bpRealizes bp t₀) (ih1 : bpRealizes bp t₁) : bpRealizes bp (ppImpOr t₀ t₁) := by
  classical
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then t₀ else t₁
  have hpq := ctx.hpq
  have hcor_iff : ppImpCons (ppImpOr t₀ t₁) ∈ bp.T ↔
      (ppImpCons t₀ ∈ bp.T ∧ ppImpCons t₁ ∈ bp.T) ∨
        (ppImpCons t₀ ∈ bp.T ∧ t₀ ∈ bp.T) ∨ (ppImpCons t₁ ∈ bp.T ∧ t₁ ∈ bp.T) := by
    constructor
    · intro hT
      rcases bp_c2 bp τ (mem_ppImpCalc (ppRule33 p q)) (ppImpCons (Term.var p))
        (ppImpCons (Term.var q)) (by rw [ppRule33_eq]; simp) (by simp [τ])
        (by simp [τ, hpq.symm]) (by rw [ppRule33_eq]; simp [τ, hpq.symm, hT])
        (ctx.hconsS h0) (ctx.hconsS h1) with hc0 | hc1
      · by_cases ht0 : t₀ ∈ bp.T
        · exact Or.inr (Or.inl ⟨hc0, ht0⟩)
        · exact Or.inl ⟨hc0, (bp_c2 bp τ (mem_ppImpCalc (ppRule37 p q)) (ppImpCons (Term.var q))
            (Term.var p) (by rw [ppRule37_eq]; simp) (by simp [τ, hpq.symm]) (by simp [τ])
            (by rw [ppRule37_eq]; simp [τ, hpq.symm, hT]) (ctx.hconsS h1)
            (ctx.hΓ₀S h0)).elim id (absurd · ht0)⟩
      · by_cases ht1 : t₁ ∈ bp.T
        · exact Or.inr (Or.inr ⟨hc1, ht1⟩)
        · exact Or.inl ⟨(bp_c2 bp τ (mem_ppImpCalc (ppRule36 p q)) (ppImpCons (Term.var p))
            (Term.var q) (by rw [ppRule36_eq]; simp) (by simp [τ]) (by simp [τ, hpq.symm])
            (by rw [ppRule36_eq]; simp [τ, hpq.symm, hT]) (ctx.hconsS h0)
            (ctx.hΓ₀S h1)).elim id (absurd · ht1), hc1⟩
    · rintro (⟨hc0, hc1⟩ | ⟨hc0, ht0⟩ | ⟨hc1, ht1⟩)
      · exact bp_c1 bp τ (mem_ppImpCalc (ppRule32 p q))
          (ppImpCons (ppImpOr (Term.var p) (Term.var q))) (by rw [ppRule32_eq]; simp)
          (by simp [τ, hpq.symm]) (by rw [ppRule32_eq]; simp [τ, hpq.symm, hc0, hc1])
          (ctx.hconsS hφ)
      · exact bp_c1 bp τ (mem_ppImpCalc (ppRule34 p q))
          (ppImpCons (ppImpOr (Term.var p) (Term.var q))) (by rw [ppRule34_eq]; simp)
          (by simp [τ, hpq.symm]) (by rw [ppRule34_eq]; simp [τ, hc0, ht0]) (ctx.hconsS hφ)
      · exact bp_c1 bp τ (mem_ppImpCalc (ppRule35 p q))
          (ppImpCons (ppImpOr (Term.var p) (Term.var q))) (by rw [ppRule35_eq]; simp)
          (by simp [τ, hpq.symm]) (by rw [ppRule35_eq]; simp [τ, hpq.symm, hc1, ht1])
          (ctx.hconsS hφ)
  rw [bpRealizes, realize_ppImpOr, ih0, ih1, decodeSixImp_sup _ _ _ _ _ _
    (ctx.hvalid (ctx.hΓ₀S h0) (ctx.hnegS h0) (ctx.hconsS h0))
    (ctx.hvalid (ctx.hΓ₀S h1) (ctx.hnegS h1) (ctx.hconsS h1))]
  congr 1
  · rw [propBool_congr (ctx.hcl.or_iff h0 h1 hφ), propBool_or]
  · rw [propBool_congr (ctx.hcl.neg_or_iff h0 h1 hφ), propBool_and]
  · rw [propBool_congr hcor_iff, propBool_or, propBool_or, propBool_and, propBool_and,
      propBool_and, Bool.or_assoc]

private theorem bp_imp_realize {p q : P} {S : Set (ppImpLang.Term P)}
    {bp : BoundedPartition (ppSixResImpUpsetBCalc p q) S} {Γ₀ : Set (ppImpLang.Term P)}
    (ctx : BPContext p q bp Γ₀) {t₀ t₁ : ppImpLang.Term P}
    (h0 : t₀ ∈ Γ₀) (h1 : t₁ ∈ Γ₀) (hφ : ppImpImp t₀ t₁ ∈ Γ₀)
    (ih0 : bpRealizes bp t₀) (ih1 : bpRealizes bp t₁) : bpRealizes bp (ppImpImp t₀ t₁) := by
  classical
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then t₀ else t₁
  have hpq := ctx.hpq
  have ht0S := ctx.hΓ₀S h0; have hn0S := ctx.hnegS h0; have hc0S := ctx.hconsS h0
  have ht1S := ctx.hΓ₀S h1; have hn1S := ctx.hnegS h1; have hc1S := ctx.hconsS h1
  have hφS := ctx.hΓ₀S hφ; have hnφS := ctx.hnegS hφ; have hcφS := ctx.hconsS hφ
  rw [bpRealizes, realize_ppImpImp, ih0, ih1]
  refine decodeSixImp_himp _ _ _ _ _ _ _ _ _
    (ctx.hvalid ht0S hn0S hc0S) (ctx.hvalid ht1S hn1S hc1S) (ctx.hvalid hφS hnφS hcφS) ?_
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact pb_imp fun h ↦ bp_c1 bp τ (mem_resCalc (ppSixResImpRule1 p q)) _ rfl
      (by simp [τ, hpq.symm]) (by simpa [τ, hpq.symm] using h) hφS
  · exact pb_imp2 fun h0 h1 ↦ bp_c1 bp τ (mem_resCalc (ppSixResImpRule2 p q)) _ rfl
      (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm, h0, h1]) ht1S
  · exact pb_imp_or2 fun h ↦ bp_c2 bp τ (mem_resCalc (ppSixResImpRule3 p q)) _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simpa [τ] using h) ht0S hφS
  · exact pb_or3 (bp_c3 bp τ (mem_resCalc (ppSixResImpRule4 p q)) _ _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm]) (by simp) ht0S hc1S hφS)
  · exact pb_imp fun h ↦ bp_c1 bp τ (mem_resCalc (ppSixResImpRule5 p q)) _ rfl
      (by simp [τ, hpq.symm]) (by simpa [τ, hpq.symm] using h) hn1S
  · exact pb_imp_or2 fun h ↦ bp_c2 bp τ (mem_resCalc (ppSixResImpRule6 p q)) _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simpa [τ, hpq.symm] using h) hn0S hnφS
  · exact pb_imp2 fun h0 h1 ↦ bp_c1 bp τ (mem_resCalc (ppSixResImpRule7 p q)) _ rfl
      (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm, h0, h1]) hc1S
  · exact pb_imp_or3 fun h ↦ bp_c3 bp τ (mem_resCalc (ppSixResImpRule8 p q)) _ _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm])
      (by simpa [τ, hpq.symm] using h) hc0S ht1S hnφS
  · exact pb_not3 fun ⟨h0, h1, h2⟩ ↦ bp_c0 bp τ (mem_resCalc (ppSixResImpRule9 p q)) rfl
      (by simp [τ, hpq.symm, h0, h1, h2])
  · exact pb_imp fun h ↦ bp_c1 bp τ (mem_resCalc (ppSixResImpRule10 p q)) _ rfl
      (by simp [τ, hpq.symm]) (by simpa [τ, hpq.symm] using h) hcφS
  · exact pb_imp2_or2 fun h0 h1 ↦ bp_c2 bp τ (mem_resCalc (ppSixResImpRule11 p q)) _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm, h0, h1]) hn0S hc1S
  · exact pb_imp_or2 fun h ↦ bp_c2 bp τ (mem_resCalc (ppSixResImpRule12 p q)) _ _ rfl
      (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm]) (by simpa [τ, hpq.symm] using h) hc1S hφS
  · exact pb_or3 (bp_c3 bp τ (mem_resCalc (ppSixResImpRule13 p q)) _ _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm]) (by simp) ht0S hnφS hcφS)
  · exact pb_imp_or3 fun h ↦ bp_c3 bp τ (mem_resCalc (ppSixResImpRule14 p q)) _ _ _ rfl
      (by simp [τ]) (by simp [τ, hpq.symm]) (by simp [τ, hpq.symm])
      (by simpa [τ, hpq.symm] using h) hc0S hnφS hcφS

private theorem subterm_arg {L : Language.{u, v}} {Q : Type*} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term Q} {S : Set (L.Term Q)} (h : Term.func f ts ∈ Term.setSubtermClosure S)
    (i : Fin n) : ts i ∈ Term.setSubtermClosure S :=
  Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) h

private theorem ppSixResImpUpsetBCalc_sem_implies_bounded {p q : P} (hpq : p ≠ q)
    {Γ Δ : Set (ppImpLang.Term P)}
    (hM : (ppSixResImpMatrix ParadefiniteSix.upsetB).setSetRel P Γ Δ) :
    SetSetProvableIn (ppSixResImpUpsetBCalc p q)
      (Term.sepSubtermClosure {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
        (Γ ∪ Δ))
      Γ Δ := by
  classical
  let Θ : Set (ppImpLang.Term Unit) :=
    {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
  let Γ₀ := Term.setSubtermClosure (Γ ∪ Δ); let S := Term.sepSubtermClosure Θ (Γ ∪ Δ)
  by_contra hnot
  have hΓ₀S : Γ₀ ⊆ S := Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ)
  obtain ⟨bp, hΓT, hΔF⟩ := exists_bounded_partition (ppSixResImpUpsetBCalc_isFinitary p q)
    ((Set.subset_union_left.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S)
    ((Set.subset_union_right.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S) hnot
  have hnegS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpNeg φ ∈ S := fun {φ} hφ ↦
    Or.inr ⟨ppImpNeg (Term.var ()), Or.inr (Or.inl rfl), φ, hφ,
      by simp only [Term.applyUnary_def, ppImpNeg_subst]; rfl⟩
  have hconsS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpCons φ ∈ S := fun {φ} hφ ↦
    Or.inr ⟨ppImpCons (Term.var ()), Or.inr (Or.inr rfl), φ, hφ,
      by simp only [Term.applyUnary_def, ppImpCons_subst]; rfl⟩
  let σ₁ : ppImpLang.Term P → P → ppImpLang.Term P := fun ψ _ ↦ ψ
  have hcl := mk_deMorganClosed bp hpq (ppToPPImp.comp dmToPP)
    ⟨ppImpBot, ppImpTop, ppImpNeg, ppImpAnd, ppImpOr⟩
    (fun r hr ↦ by rw [← mapLanguage_comp]; exact Or.inl ⟨_, Or.inl ⟨r, hr, rfl⟩, rfl⟩)
    (by simp [LHom.comp_onTerm]) (by simp [LHom.comp_onTerm])
    (fun _ ↦ by simp [LHom.comp_onTerm]) (fun _ _ ↦ by simp [LHom.comp_onTerm])
    (fun _ _ ↦ by simp [LHom.comp_onTerm])
    ppImpBot_subst ppImpTop_subst ppImpNeg_subst ppImpAnd_subst ppImpOr_subst hΓ₀S hnegS
  have hvalid : ∀ {ψ : ppImpLang.Term P}, ψ ∈ S → ppImpNeg ψ ∈ S → ppImpCons ψ ∈ S →
      validTripleImp (propBool (ψ ∈ bp.T)) (propBool (ppImpNeg ψ ∈ bp.T))
        (propBool (ppImpCons ψ ∈ bp.T)) = true := fun {ψ} hψS hnψS _ ↦
    validTriple_of_props
      (fun hcT ↦ bp_c2 bp (σ₁ ψ) (mem_ppImpCalc (ppRule24 p)) (Term.var p) (ppImpNeg (Term.var p))
        (by rw [ppRule24_eq]; simp) (by simp [σ₁]) (by simp [σ₁])
        (by rw [ppRule24_eq]; simp [σ₁, hcT]) hψS hnψS)
      (fun ⟨hcT, hψT, hnψT⟩ ↦ bp_c0 bp (σ₁ ψ) (mem_ppImpCalc (ppRule25 p))
        (by rw [ppRule25_eq]; simp) (by rw [ppRule25_eq]; simp [σ₁, hcT, hψT, hnψT]))
  have ctx : BPContext p q bp Γ₀ := ⟨hpq, hΓ₀S, hconsS, hcl, hvalid, hnegS⟩
  have hreal : ∀ φ : ppImpLang.Term P, φ ∈ Γ₀ → bpRealizes bp φ := by
    intro φ; induction φ using ppImpTerm_ind with
    | var x => intro _; simp [bpRealizes, bpVal]
    | bot =>
      intro hφ
      have hcbot := bp_c1 bp (σ₁ ppImpBot) (mem_ppImpCalc ppRule19) (ppImpCons ppImpBot)
        (by rw [ppRule19_eq]; simp) (by simp [σ₁]) (by rw [ppRule19_eq]; simp) (hconsS hφ)
      rw [bpRealizes, realize_ppImpBot, propBool_eq_false.mpr hcl.bot_not_mem,
        propBool_eq_true.mpr (hcl.neg_bot_mem hφ), propBool_eq_true.mpr hcbot]; rfl
    | top =>
      intro hφ
      have hctop := bp_c1 bp (σ₁ ppImpTop) (mem_ppImpCalc ppRule20) (ppImpCons ppImpTop)
        (by rw [ppRule20_eq]; simp) (by simp [σ₁]) (by rw [ppRule20_eq]; simp) (hconsS hφ)
      rw [bpRealizes, realize_ppImpTop, propBool_eq_true.mpr (hcl.top_mem hφ),
        propBool_eq_false.mpr hcl.neg_top_not_mem, propBool_eq_true.mpr hctop]; rfl
    | neg t ih =>
      intro hφ; have h0 : t ∈ Γ₀ := subterm_arg hφ 0
      have hcn_iff : ppImpCons (ppImpNeg t) ∈ bp.T ↔ ppImpCons t ∈ bp.T :=
        ⟨fun hT ↦ bp_c1 bp (σ₁ t) (mem_ppImpCalc (ppRule23 p)) (ppImpCons (Term.var p))
          (by rw [ppRule23_eq]; simp) (by simp [σ₁]) (by rw [ppRule23_eq]; simp [σ₁, hT])
          (hconsS h0),
         fun hT ↦ bp_c1 bp (σ₁ t) (mem_ppImpCalc (ppRule22 p))
          (ppImpCons (ppImpNeg (Term.var p))) (by rw [ppRule22_eq]; simp) (by simp [σ₁])
          (by rw [ppRule22_eq]; simp [σ₁, hT]) (hconsS hφ)⟩
      rw [bpRealizes, realize_ppImpNeg, ih h0,
        decodeSixImp_inv _ _ _ (hvalid (hΓ₀S h0) (hnegS h0) (hconsS h0)),
        propBool_congr (hcl.neg_neg_iff h0 hφ).symm, propBool_congr hcn_iff]
    | cons t ih =>
      intro hφ; have h0 : t ∈ Γ₀ := subterm_arg hφ 0
      have hcc_T := bp_c1 bp (σ₁ t) (mem_ppImpCalc (ppRule21 p))
        (ppImpCons (ppImpCons (Term.var p))) (by rw [ppRule21_eq]; simp) (by simp [σ₁])
        (by rw [ppRule21_eq]; simp) (hconsS hφ)
      have hnc := validTriple_neg_of_true (hvalid (hΓ₀S hφ) (hnegS hφ) (hconsS hφ))
        (propBool_eq_true.mpr hcc_T)
      rw [bpRealizes, realize_ppImpCons, ih h0,
        decodeSixImp_cons _ _ _ (hvalid (hΓ₀S h0) (hnegS h0) (hconsS h0)),
        hnc, propBool_eq_true.mpr hcc_T]
    | and t₀ t₁ ih0 ih1 =>
      intro hφ; have h0 := subterm_arg hφ 0; have h1 := subterm_arg hφ 1
      exact bp_and_realize ctx h0 h1 hφ (ih0 h0) (ih1 h1)
    | or t₀ t₁ ih0 ih1 =>
      intro hφ; have h0 := subterm_arg hφ 0; have h1 := subterm_arg hφ 1
      exact bp_or_realize ctx h0 h1 hφ (ih0 h0) (ih1 h1)
    | imp t₀ t₁ ih0 ih1 =>
      intro hφ; have h0 := subterm_arg hφ 0; have h1 := subterm_arg hφ 1
      exact bp_imp_realize ctx h0 h1 hφ (ih0 h0) (ih1 h1)
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM (bpVal bp) fun γ hγ ↦ by
    rw [hreal γ (Term.subset_setSubtermClosure _ (Or.inl hγ)),
      ppSixResImpMatrix_designated, decodeSixImp_mem_upsetB, propBool_eq_true]; exact hΓT hγ
  rw [hreal δ (Term.subset_setSubtermClosure _ (Or.inr hδΔ)),
    ppSixResImpMatrix_designated, decodeSixImp_mem_upsetB, propBool_eq_true] at hδD
  exact bp.hdisj δ ⟨hδD, hΔF hδΔ⟩

/-- Completeness and $\{p, {\sim}p, {\circ}p\}$-analyticity of `ppSixResImpUpsetBCalc p q`
(`p ≠ q`) with respect to `ppSixResImpMatrix ParadefiniteSix.upsetB`. -/
theorem ppSixResImpUpsetBCalc_complete_and_analytic {p q : P} (hpq : p ≠ q) :
    SetSetProvable (ppSixResImpUpsetBCalc p q) =
      (ppSixResImpMatrix ParadefiniteSix.upsetB).setSetRel P ∧
    (ppSixResImpUpsetBCalc p q).IsThetaAnalytic
      {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} := by
  have hsound := ppSixResImpUpsetBCalc_sound p q
  refine ⟨?_, fun Γ Δ hprov ↦
    ppSixResImpUpsetBCalc_sem_implies_bounded hpq (SetSetCalculus.sound hsound hprov)⟩
  ext Γ Δ; exact ⟨fun h ↦ SetSetCalculus.sound hsound h, fun h ↦
    let ⟨d⟩ := ppSixResImpUpsetBCalc_sem_implies_bounded hpq h
    ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩⟩

end AnalyticCalculus

end MatrixLogic
