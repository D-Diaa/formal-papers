module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.ProofSystem

import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.RE

/-!
# Effective Proof Verification, Enumerability of Consequences, and Post's Theorem

Computable syntax transformations (`liftAt`, `substIdx`) on Gödel codes, a computable proof
checker for the Hilbert-style first-order calculus `Theory.Provable`, computable enumerability of
semantic consequences of RE theories (`Theory.isRE_consequenceCodes_of_isRE`), Post's theorem
(`Theory.isDecidable_of_isComplete_of_isRE`), general `Theory.IsRE` closure lemmas, and computable
reductions along language homomorphisms (`Theory.isDecidable_of_lhom`).

## Main declarations

- `FirstOrder.Language.Theory.isRE_consequenceCodes_of_isRE`: semantic consequences of any RE
  theory over a computable language form a computably enumerable set of Gödel codes.
- `FirstOrder.Language.Theory.isDecidable_of_isComplete_of_isRE`: **Post's Theorem** — every
  complete, recursively enumerable first-order theory is decidable.
- `FirstOrder.Language.Theory.IsRE.of_finite`, `FirstOrder.Language.Theory.IsRE.union`,
  `FirstOrder.Language.Theory.IsRE.of_computable_range`: closure properties of RE theories.
- `FirstOrder.Language.Theory.isComplete_congr`,
  `FirstOrder.Language.Theory.isDecidable_of_lhom`: semantic invariance of completeness and
  decidability transfer along computable language homomorphisms.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Computability Helpers for Predicates and Code Operations -/

section CodeOperations

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_not {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ComputablePred p) : ComputablePred fun a ↦ ¬ p a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (!decide (p a)) = true)
    (Primrec.not.to_comp.comp hp.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computablePred_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  classical
  exact Computable.computablePred (p := fun a ↦ f a = g a)
    ((Primrec.eq (α := β)).decide.to_comp.comp hf hg)

private lemma computablePred_forall_lt {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : ComputablePred fun x : α × ℕ ↦ p x.1 x.2) :
    ComputablePred fun x : α × ℕ ↦ ∀ k < x.2, p x.1 k :=
  (computablePred_not (ComputablePred.exists_lt (p := fun a k ↦ ¬ p a k)
    (computablePred_not hp))).of_eq fun _ ↦ by push Not; rfl

private lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∨ q a := by
  rw [rePred_iff_exists_primrec₂_bool] at hp hq ⊢
  obtain ⟨f, hf, hfp⟩ := hp
  obtain ⟨g, hg, hgq⟩ := hq
  refine ⟨fun a w ↦ f a w || g a w,
    (Primrec.or.comp (hf.comp Primrec.fst Primrec.snd) (hg.comp Primrec.fst Primrec.snd)).to₂,
    fun a ↦ ?_⟩
  simp only [Bool.or_eq_true, exists_or, ← hfp, ← hgq]

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {g : α → β} (hp : REPred p) (hg : Computable g) :
    REPred fun a ↦ p (g a) := by
  rw [rePred_iff_exists_primrec₂_bool] at hp
  obtain ⟨f, hf, hfp⟩ := hp
  have hc : ComputablePred fun x : α × ℕ ↦ f (g x.1) x.2 = true :=
    Computable.computablePred (hf.to_comp.comp (hg.comp Computable.fst) Computable.snd)
  exact (ComputablePred.rePred_exists hc).of_eq fun a ↦ (hfp (g a)).symm

private lemma list_map_range_getD (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c
  · simp [hlt, List.getD_eq_getElem?_getD]
  · simp [hlt, List.getD_eq_getElem?_getD]

private def liftAtTermCode (m c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => if body % 2 = 1 then
      varCode (if body / 2 < m then body else 2 * (body / 2 + 1) + 1)
    else c
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n f (Encodable.encode (l.map fun x ↦ if _ : x < c then liftAtTermCode m x else 0))
  | _ => c
termination_by c

private lemma primrec₂_liftAtTermCode : Primrec₂ liftAtTermCode := by
  have hlen : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hm : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  have hmod := Primrec.nat_mod.comp hbody (Primrec.const 2)
  have hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvarBranch := Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1))
    (primrec_varCode.comp (Primrec.ite (Primrec.nat_lt.comp hdiv hm) hbody
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hdiv)))))
    hlen
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun p : ℕ × List ℕ ↦
      (Denumerable.ofNat (List ℕ) p.2.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ p.2.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfuncBranch := primrec_funcCode.comp ((hn.pair hf).pair (Primrec.encode.comp hmap))
  have hstep : Primrec₂ fun (m : ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then
        if hist.length.unpair.2 % 2 = 1 then
          varCode (if hist.length.unpair.2 / 2 < m then hist.length.unpair.2
            else 2 * (hist.length.unpair.2 / 2 + 1) + 1)
        else hist.length
      else if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen))).to₂
  refine Primrec.nat_strong_rec liftAtTermCode hstep fun m c ↦ ?_
  conv_rhs => rw [liftAtTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; apply List.map_congr_left; intro x _
    exact list_map_range_getD (liftAtTermCode m) c x
  · simp

private lemma liftAtTermCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L] {k m : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) :
    liftAtTermCode m (encodeTerm t) = encodeTerm (t.liftAt 1 m) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [liftAtTermCode]
    have henc : encodeTerm (L := L) (α := Empty ⊕ Fin k) (Term.var (Sum.inr i)) =
        Nat.pair 0 (2 * i.val + 1) := by
      rw [encodeTerm_var, varCode_def]; rfl
    rw [henc, Nat.unpair_pair]
    simp only [Nat.mul_add_mod_self_left, Nat.mod_succ, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega, Term.liftAt, Term.relabel, Sum.map_inr]
    split_ifs with hlt
    · rw [encodeTerm_var]; rfl
    · rw [encodeTerm_var]; rfl
  | func f ts ih =>
    rw [liftAtTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Term.liftAt, Term.relabel,
      encodeTerm_func]
    congr 2; rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]
    rfl

private def liftAtFormulaCode (m c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (liftAtTermCode m body.unpair.1) (liftAtTermCode m body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n r (Encodable.encode (l.map (liftAtTermCode m)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then liftAtFormulaCode m body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then liftAtFormulaCode m body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then liftAtFormulaCode m body else 0)
  | _ => c
termination_by c

private lemma primrec₂_mapFormulaCode {α : Type*} [Primcodable α]
    {ft : α → ℕ → ℕ} {fr : α → ℕ → ℕ → ℕ} {F : α → ℕ → ℕ}
    (hft : Primrec₂ ft) (hfr : Primrec fun p : (α × ℕ) × ℕ ↦ fr p.1.1 p.1.2 p.2)
    (hF : ∀ a c, F a c =
      let body := c.unpair.2
      match c.unpair.1 with
      | 0 => c
      | 1 => equalCode (ft a body.unpair.1) (ft a body.unpair.2)
      | 2 =>
        let n := body.unpair.1
        let r := body.unpair.2.unpair.1
        let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
        relCode n (fr a n r) (Encodable.encode (l.map (ft a)))
      | 3 => impCode
          (if _ : body.unpair.1 < c then F a body.unpair.1 else 0)
          (if _ : body.unpair.2 < c then F a body.unpair.2 else 0)
      | 4 => allCode (if _ : body < c then F a body else 0)
      | _ => c) :
    Primrec₂ F := by
  have hlen : Primrec fun p : α × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have ha : Primrec fun p : α × List ℕ ↦ p.1 := Primrec.fst
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBranch := primrec₂_equalCode.comp (hft.comp ha hb1) (hft.comp ha hb2)
  have hr := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hrelBranch := primrec_relCode.comp
    ((hb1.pair (hfr.comp ((ha.pair hb1).pair hr))).pair (Primrec.encode.comp
      (Primrec.list_map hl (hft.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))
  have hget1 := (Primrec.list_getD 0).comp Primrec.snd hb1
  have hget2 := (Primrec.list_getD 0).comp Primrec.snd hb2
  have himpBranch := primrec₂_impCode.comp hget1 hget2
  have hallBranch := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  have hstep : Primrec₂ fun (a : α) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 1 then
        equalCode (ft a hist.length.unpair.2.unpair.1) (ft a hist.length.unpair.2.unpair.2)
      else if hist.length.unpair.1 = 2 then
        relCode hist.length.unpair.2.unpair.1
          (fr a hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1)
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map (ft a)))
      else if hist.length.unpair.1 = 3 then
        impCode (hist.getD hist.length.unpair.2.unpair.1 0)
          (hist.getD hist.length.unpair.2.unpair.2 0)
      else if hist.length.unpair.1 = 4 then
        allCode (hist.getD hist.length.unpair.2 0)
      else hist.length) :=
    (Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBranch hlen))))).to₂
  refine Primrec.nat_strong_rec F hstep fun a c ↦ ?_
  rw [hF a c]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [list_map_range_getD, list_map_range_getD]; rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [list_map_range_getD]; rfl
  · simp

private lemma primrec₂_liftAtFormulaCode : Primrec₂ liftAtFormulaCode :=
  primrec₂_mapFormulaCode (fr := fun _ _ r ↦ r) primrec₂_liftAtTermCode Primrec.snd fun m c ↦ by
    conv_lhs => rw [liftAtFormulaCode]

private lemma liftAtFormulaCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) (m : ℕ) :
    liftAtFormulaCode m (encodeBoundedFormula φ) = encodeBoundedFormula (φ.liftAt 1 m) := by
  induction φ with
  | falsum => rw [liftAtFormulaCode]; rfl
  | equal t₁ t₂ =>
    rw [liftAtFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, liftAtTermCode_encodeTerm, liftAtTermCode_encodeTerm]; rfl
  | rel R ts =>
    rw [liftAtFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.liftAt,
      BoundedFormula.mapTermRel, id_eq, encodeBoundedFormula_rel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ liftAtTermCode_encodeTerm (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [liftAtFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ : encodeBoundedFormula φ₁ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have h₂ : encodeBoundedFormula φ₂ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    rw [liftAtFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih]
    change allCode (encodeBoundedFormula (φ.liftAt 1 m)) =
      encodeBoundedFormula (((φ.liftAt 1 m).castLE _).all)
    rw [encodeBoundedFormula_all, encodeBoundedFormula_castLE]

private def substIdxTermCode (k u c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => if body % 2 = 1 then
      if body / 2 < k then varCode body
      else if body / 2 = k then u
      else varCode (2 * (body / 2 - 1) + 1)
    else c
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n f (Encodable.encode (l.map fun x ↦ if _ : x < c then substIdxTermCode k u x else 0))
  | _ => c
termination_by c

private lemma primrec₂_substIdxTermCode :
    Primrec₂ fun (ku : ℕ × ℕ) (c : ℕ) ↦ substIdxTermCode ku.1 ku.2 c := by
  have hlen : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hk : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hu : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hmod := Primrec.nat_mod.comp hbody (Primrec.const 2)
  have hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvarBranch := Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1))
    (Primrec.ite (Primrec.nat_lt.comp hdiv hk) (primrec_varCode.comp hbody)
      (Primrec.ite (Primrec.eq.comp hdiv hk) hu
        (primrec_varCode.comp (Primrec.succ.comp
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.pred.comp hdiv))))))
    hlen
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun p : (ℕ × ℕ) × List ℕ ↦
      (Denumerable.ofNat (List ℕ) p.2.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ p.2.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfuncBranch := primrec_funcCode.comp ((hn.pair hf).pair (Primrec.encode.comp hmap))
  have hstep : Primrec₂ fun (ku : ℕ × ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then
        if hist.length.unpair.2 % 2 = 1 then
          if hist.length.unpair.2 / 2 < ku.1 then varCode hist.length.unpair.2
          else if hist.length.unpair.2 / 2 = ku.1 then ku.2
          else varCode (2 * (hist.length.unpair.2 / 2 - 1) + 1)
        else hist.length
      else if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen))).to₂
  refine Primrec.nat_strong_rec (fun (ku : ℕ × ℕ) (c : ℕ) ↦ substIdxTermCode ku.1 ku.2 c) hstep
    fun ku c ↦ ?_
  conv_rhs => rw [substIdxTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; apply List.map_congr_left; intro x _
    exact list_map_range_getD (substIdxTermCode ku.1 ku.2) c x
  · simp

private lemma substIdxTermCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {k n : ℕ} (hk : k ≤ n) (u : L.Term (Empty ⊕ Fin k)) (t : L.Term (Empty ⊕ Fin (n + 1))) :
    substIdxTermCode k (encodeTerm u) (encodeTerm t) = encodeTerm (t.substIdx hk u) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [substIdxTermCode]
    have henc : encodeTerm (L := L) (α := Empty ⊕ Fin (n + 1)) (Term.var (Sum.inr i)) =
        Nat.pair 0 (2 * i.val + 1) := by
      rw [encodeTerm_var, varCode_def]; rfl
    rw [henc, Nat.unpair_pair]
    simp only [Nat.mul_add_mod_self_left, Nat.mod_succ, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega, Term.substIdx_var_inr]
    split_ifs with hlt heq
    · rw [encodeTerm_var]; rfl
    · rw [encodeTerm_relabel_castLE]
    · rw [encodeTerm_var]; rfl
  | func f ts ih =>
    rw [substIdxTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Term.substIdx_func, encodeTerm_func]
    congr 2; rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private def substIdxFormulaCode (k u c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (substIdxTermCode k u body.unpair.1) (substIdxTermCode k u body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n r (Encodable.encode (l.map (substIdxTermCode k u)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then substIdxFormulaCode k u body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then substIdxFormulaCode k u body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then substIdxFormulaCode k u body else 0)
  | _ => c
termination_by c

private lemma primrec₂_substIdxFormulaCode :
    Primrec₂ fun (ku : ℕ × ℕ) (c : ℕ) ↦ substIdxFormulaCode ku.1 ku.2 c :=
  primrec₂_mapFormulaCode (fr := fun _ _ r ↦ r) primrec₂_substIdxTermCode Primrec.snd fun ku c ↦ by
    conv_lhs => rw [substIdxFormulaCode]

private lemma substIdxFormulaCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (u : L.Term (Empty ⊕ Fin k)) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.BoundedFormula Empty (n + 1)),
      substIdxFormulaCode k (encodeTerm u) (encodeBoundedFormula φ) =
        encodeBoundedFormula (φ.substIdx hk u) := by
  intro n hk φ
  have hgen : ∀ (m : ℕ) (ψ : L.BoundedFormula Empty m) (n : ℕ) (hm : m = n + 1) (hk : k ≤ n),
      substIdxFormulaCode k (encodeTerm u) (encodeBoundedFormula (hm ▸ ψ)) =
        encodeBoundedFormula ((hm ▸ ψ).substIdx hk u) := by
    intro m ψ; induction ψ with
    | falsum =>
      intro n hm hk; subst hm; dsimp only
      rw [substIdxFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]
      simp [BoundedFormula.substIdx_falsum, encodeBoundedFormula_falsum, falsumCode_def]
    | equal t₁ t₂ =>
      intro n hm hk; subst hm; dsimp only
      rw [substIdxFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
      dsimp only
      rw [Nat.unpair_pair, substIdxTermCode_encodeTerm hk, substIdxTermCode_encodeTerm hk]
      simp [encodeBoundedFormula_equal]
    | rel R ts =>
      intro n hm hk; subst hm; dsimp only
      rw [substIdxFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
      dsimp only
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.substIdx_rel,
        encodeBoundedFormula_rel, List.map_ofFn]
      congr 2; exact congrArg List.ofFn (funext fun i ↦ substIdxTermCode_encodeTerm hk u (ts i))
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro n hm hk; subst hm; dsimp only
      rw [substIdxFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
      dsimp only; rw [Nat.unpair_pair]
      have h₁ : encodeBoundedFormula ψ₁ < impCode (encodeBoundedFormula ψ₁)
          (encodeBoundedFormula ψ₂) := lt_impCode_left _ _
      have h₂ : encodeBoundedFormula ψ₂ < impCode (encodeBoundedFormula ψ₁)
          (encodeBoundedFormula ψ₂) := lt_impCode_right _ _
      simp only [impCode_def] at h₁ h₂
      simp only [h₁, h₂, ↓reduceDIte, ih₁ n rfl hk, ih₂ n rfl hk,
        BoundedFormula.substIdx_imp, encodeBoundedFormula_imp]
    | all ψ ih =>
      intro n hm hk; subst hm; dsimp only
      rw [substIdxFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
      dsimp only
      have hlt : encodeBoundedFormula ψ < allCode (encodeBoundedFormula ψ) := lt_allCode _
      simp only [allCode_def] at hlt
      simp only [hlt, ↓reduceDIte, ih (n + 1) rfl (hk.trans (Nat.le_succ n)),
        BoundedFormula.substIdx_all, encodeBoundedFormula_all]
  exact hgen (n + 1) φ n rfl hk

end CodeOperations

/-! ### 2. Effective Proof Checking and Computable Enumerability of Consequences -/

namespace Theory

section EffectiveProofChecker

private abbrev ProofStep := (ℕ × ℕ) × (ℕ × (ℕ × ℕ × ℕ))

private def congFold (m : ℕ) (l₁ l₂ : List ℕ) (base : ℕ) : ℕ :=
  ((List.range m).map fun j ↦ equalCode (l₁.getD j 0) (l₂.getD j 0)).foldr impCode base

private lemma primrec_congFold :
    Primrec fun p : (ℕ × List ℕ) × (List ℕ × ℕ) ↦ congFold p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hm : Primrec fun p : (ℕ × List ℕ) × (List ℕ × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hl₁ : Primrec fun p : (ℕ × List ℕ) × (List ℕ × ℕ) ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hl₂ : Primrec fun p : (ℕ × List ℕ) × (List ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hbase : Primrec fun p : (ℕ × List ℕ) × (List ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hmap : Primrec fun p : (ℕ × List ℕ) × (List ℕ × ℕ) ↦
      (List.range p.1.1).map fun j ↦ equalCode (p.1.2.getD j 0) (p.2.1.getD j 0) :=
    Primrec.list_map (Primrec.list_range.comp hm)
      (primrec₂_equalCode.comp
        ((Primrec.list_getD 0).comp (hl₁.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (hl₂.comp Primrec.fst) Primrec.snd)).to₂
  exact Primrec.list_foldr hmap hbase
    (primrec₂_impCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma congFold_encode {L : Language.{0, 0}} [ComputableLanguage L] {n m : ℕ}
    (ts₁ ts₂ : Fin m → L.Term (Empty ⊕ Fin n)) (ψ : L.BoundedFormula Empty n) :
    congFold m (List.ofFn fun i ↦ encodeTerm (ts₁ i)) (List.ofFn fun i ↦ encodeTerm (ts₂ i))
      (encodeBoundedFormula ψ) =
      encodeBoundedFormula
        ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr BoundedFormula.imp ψ) := by
  have hlist : ((List.range m).map fun j ↦
      equalCode ((List.ofFn fun i ↦ encodeTerm (ts₁ i)).getD j 0)
        ((List.ofFn fun i ↦ encodeTerm (ts₂ i)).getD j 0)) =
      (List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).map encodeBoundedFormula := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [List.length_map, List.length_range] at hj
    simp [List.getD_eq_getElem?_getD, hj, encodeBoundedFormula_bdEqual]
  have hfold : ∀ (l : List (L.BoundedFormula Empty n)),
      (l.map encodeBoundedFormula).foldr impCode (encodeBoundedFormula ψ) =
        encodeBoundedFormula (l.foldr BoundedFormula.imp ψ) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih, encodeBoundedFormula_imp]
  rw [congFold, hlist, hfold]

private def stepValid (L : Language.{0, 0}) [ComputableLanguage L] (R : ℕ → ℕ → Bool)
    (prev : List (ℕ × ℕ)) (s : ProofStep) : Prop :=
  let n := s.1.1; let c := s.1.2
  let rule := s.2.1; let h₁ := s.2.2.1; let h₂ := s.2.2.2.1; let h₃ := s.2.2.2.2
  (rule = 0 ∧ n = 0 ∧ isSentenceCode L c ∧ R c h₁ = true) ∨
  (rule = 1 ∧ isBoundedFormulaCode L n h₁ ∧ isBoundedFormulaCode L n h₂ ∧
    c = impCode h₁ (impCode h₂ h₁)) ∨
  (rule = 2 ∧ isBoundedFormulaCode L n h₁ ∧ isBoundedFormulaCode L n h₂ ∧
    isBoundedFormulaCode L n h₃ ∧
    c = impCode (impCode h₁ (impCode h₂ h₃)) (impCode (impCode h₁ h₂) (impCode h₁ h₃))) ∨
  (rule = 3 ∧ isBoundedFormulaCode L n h₁ ∧ c = impCode (negCode (negCode h₁)) h₁) ∨
  (rule = 4 ∧ isBoundedFormulaCode L (n + 1) h₁ ∧ isTermCode L n h₂ ∧
    c = impCode (allCode h₁) (substIdxFormulaCode n h₂ h₁)) ∨
  (rule = 5 ∧ isBoundedFormulaCode L (n + 1) h₁ ∧ isBoundedFormulaCode L (n + 1) h₂ ∧
    c = impCode (allCode (impCode h₁ h₂)) (impCode (allCode h₁) (allCode h₂))) ∨
  (rule = 6 ∧ isBoundedFormulaCode L n h₁ ∧ c = impCode h₁ (allCode (liftAtFormulaCode n h₁))) ∨
  (rule = 7 ∧ isBoundedFormulaCode L n h₁ ∧ c = impCode (allCode (liftAtFormulaCode n h₁)) h₁) ∨
  (rule = 8 ∧ isTermCode L n h₁ ∧ c = equalCode h₁ h₁) ∨
  (rule = 9 ∧ isTermCode L n h₁ ∧ isTermCode L n h₂ ∧
    c = impCode (equalCode h₁ h₂) (equalCode h₂ h₁)) ∨
  (rule = 10 ∧ isTermCode L n h₁ ∧ isTermCode L n h₂ ∧ isTermCode L n h₃ ∧
    c = impCode (equalCode h₁ h₂) (impCode (equalCode h₂ h₃) (equalCode h₁ h₃))) ∨
  (rule = 11 ∧ funcRange L (h₁.unpair.1, h₁.unpair.2) ∧
    let l₁ := Denumerable.ofNat (List ℕ) h₂
    let l₂ := Denumerable.ofNat (List ℕ) h₃
    l₁.length = h₁.unpair.1 ∧ l₂.length = h₁.unpair.1 ∧
    (∀ j < h₁.unpair.1, isTermCode L n (l₁.getD j 0)) ∧
    (∀ j < h₁.unpair.1, isTermCode L n (l₂.getD j 0)) ∧
    c = congFold h₁.unpair.1 l₁ l₂ (equalCode (funcCode h₁.unpair.1 h₁.unpair.2 h₂)
      (funcCode h₁.unpair.1 h₁.unpair.2 h₃))) ∨
  (rule = 12 ∧ relRange L (h₁.unpair.1, h₁.unpair.2) ∧
    let l₁ := Denumerable.ofNat (List ℕ) h₂
    let l₂ := Denumerable.ofNat (List ℕ) h₃
    l₁.length = h₁.unpair.1 ∧ l₂.length = h₁.unpair.1 ∧
    (∀ j < h₁.unpair.1, isTermCode L n (l₁.getD j 0)) ∧
    (∀ j < h₁.unpair.1, isTermCode L n (l₂.getD j 0)) ∧
    c = congFold h₁.unpair.1 l₁ l₂ (impCode (relCode h₁.unpair.1 h₁.unpair.2 h₂)
      (relCode h₁.unpair.1 h₁.unpair.2 h₃))) ∨
  (rule = 13 ∧ (n, impCode h₁ c) ∈ prev ∧ (n, h₁) ∈ prev) ∨
  (rule = 14 ∧ (n + 1, h₁) ∈ prev ∧ c = allCode h₁) ∨
  (rule = 15 ∧ 0 < n ∧ (n - 1, h₁) ∈ prev ∧ c = liftAtFormulaCode (n - 1) h₁)

private lemma computablePred_stepValid (L : Language.{0, 0}) [ComputableLanguage L]
    {R : ℕ → ℕ → Bool} (hR : Primrec₂ R) :
    ComputablePred fun p : List (ℕ × ℕ) × ProofStep ↦ stepValid L R p.1 p.2 := by
  let P := List (ℕ × ℕ) × ProofStep
  have hprev : Computable fun p : P ↦ p.1 := Computable.fst
  have hn : Computable fun p : P ↦ p.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hc : Computable fun p : P ↦ p.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hrule : Computable fun p : P ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hh₁ : Computable fun p : P ↦ p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hh₂ : Computable fun p : P ↦ p.2.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd)))
  have hh₃ : Computable fun p : P ↦ p.2.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd)))
  have isF {fn fc : P → ℕ} (hfn : Computable fn) (hfc : Computable fc) :
      ComputablePred fun p : P ↦ isBoundedFormulaCode L (fn p) (fc p) :=
    computablePred_comp (computablePred_isBoundedFormulaCode L) (hfn.pair hfc)
  have isT {fn fc : P → ℕ} (hfn : Computable fn) (hfc : Computable fc) :
      ComputablePred fun p : P ↦ isTermCode L (fn p) (fc p) :=
    computablePred_comp (computablePred_isTermCode L) (hfn.pair hfc)
  have inPrev {fx : P → ℕ × ℕ} (hfx : Computable fx) :
      ComputablePred fun p : P ↦ fx p ∈ p.1 := by
    have hmem : ComputablePred fun q : List (ℕ × ℕ) × (ℕ × ℕ) ↦ q.2 ∈ q.1 :=
      (PrimrecRel.exists_mem_list (R := fun (a b : ℕ × ℕ) ↦ a = b) Primrec.eq).computablePred.of_eq
        fun q ↦ by simp
    exact computablePred_comp hmem (hprev.pair hfx)
  have hn1 := Primrec.succ.to_comp.comp hn
  have hnm1 := Primrec.pred.to_comp.comp hn
  have h1u1 := Computable.fst.comp (Computable.unpair.comp hh₁)
  have h1u2 := Computable.snd.comp (Computable.unpair.comp hh₁)
  have hl₁ := (Primrec.ofNat (List ℕ)).to_comp.comp hh₂
  have hl₂ := (Primrec.ofNat (List ℕ)).to_comp.comp hh₃
  have hallT (hl : P → List ℕ) (hhl : Computable hl) :
      ComputablePred fun p : P ↦
        ∀ j < p.2.2.2.1.unpair.1, isTermCode L p.2.1.1 ((hl p).getD j 0) :=
    computablePred_comp
      (computablePred_forall_lt (p := fun (p : P) (j : ℕ) ↦ isTermCode L p.2.1.1 ((hl p).getD j 0))
        (computablePred_comp (computablePred_isTermCode L)
          ((hn.comp Computable.fst).pair
            ((Primrec.list_getD 0).to_comp.comp (hhl.comp Computable.fst) Computable.snd))))
      (Computable.id.pair h1u1)
  have h0 := computablePred_and (computablePred_eq hrule (Computable.const 0))
    (computablePred_and (computablePred_eq hn (Computable.const 0))
    (computablePred_and (computablePred_comp (computablePred_isSentenceCode L) hc)
      (Computable.computablePred (p := fun p : P ↦ R p.2.1.2 p.2.2.2.1 = true)
        (hR.to_comp.comp hc hh₁))))
  have h1 := computablePred_and (computablePred_eq hrule (Computable.const 1))
    (computablePred_and (isF hn hh₁) (computablePred_and (isF hn hh₂)
      (computablePred_eq hc (primrec₂_impCode.to_comp.comp hh₁
        (primrec₂_impCode.to_comp.comp hh₂ hh₁)))))
  have h2 := computablePred_and (computablePred_eq hrule (Computable.const 2))
    (computablePred_and (isF hn hh₁) (computablePred_and (isF hn hh₂)
    (computablePred_and (isF hn hh₃) (computablePred_eq hc (primrec₂_impCode.to_comp.comp
      (primrec₂_impCode.to_comp.comp hh₁ (primrec₂_impCode.to_comp.comp hh₂ hh₃))
      (primrec₂_impCode.to_comp.comp (primrec₂_impCode.to_comp.comp hh₁ hh₂)
        (primrec₂_impCode.to_comp.comp hh₁ hh₃)))))))
  have h3 := computablePred_and (computablePred_eq hrule (Computable.const 3))
    (computablePred_and (isF hn hh₁) (computablePred_eq hc (primrec₂_impCode.to_comp.comp
      (primrec_negCode.to_comp.comp (primrec_negCode.to_comp.comp hh₁)) hh₁)))
  have h4 := computablePred_and (computablePred_eq hrule (Computable.const 4))
    (computablePred_and (isF hn1 hh₁) (computablePred_and (isT hn hh₂)
      (computablePred_eq hc (primrec₂_impCode.to_comp.comp (primrec_allCode.to_comp.comp hh₁)
        (primrec₂_substIdxFormulaCode.to_comp.comp (hn.pair hh₂) hh₁)))))
  have h5 := computablePred_and (computablePred_eq hrule (Computable.const 5))
    (computablePred_and (isF hn1 hh₁) (computablePred_and (isF hn1 hh₂)
      (computablePred_eq hc (primrec₂_impCode.to_comp.comp
        (primrec_allCode.to_comp.comp (primrec₂_impCode.to_comp.comp hh₁ hh₂))
        (primrec₂_impCode.to_comp.comp (primrec_allCode.to_comp.comp hh₁)
          (primrec_allCode.to_comp.comp hh₂))))))
  have h6 := computablePred_and (computablePred_eq hrule (Computable.const 6))
    (computablePred_and (isF hn hh₁) (computablePred_eq hc (primrec₂_impCode.to_comp.comp hh₁
      (primrec_allCode.to_comp.comp (primrec₂_liftAtFormulaCode.to_comp.comp hn hh₁)))))
  have h7 := computablePred_and (computablePred_eq hrule (Computable.const 7))
    (computablePred_and (isF hn hh₁) (computablePred_eq hc (primrec₂_impCode.to_comp.comp
      (primrec_allCode.to_comp.comp (primrec₂_liftAtFormulaCode.to_comp.comp hn hh₁)) hh₁)))
  have h8 := computablePred_and (computablePred_eq hrule (Computable.const 8))
    (computablePred_and (isT hn hh₁)
      (computablePred_eq hc (primrec₂_equalCode.to_comp.comp hh₁ hh₁)))
  have h9 := computablePred_and (computablePred_eq hrule (Computable.const 9))
    (computablePred_and (isT hn hh₁) (computablePred_and (isT hn hh₂)
      (computablePred_eq hc (primrec₂_impCode.to_comp.comp
        (primrec₂_equalCode.to_comp.comp hh₁ hh₂) (primrec₂_equalCode.to_comp.comp hh₂ hh₁)))))
  have h10 := computablePred_and (computablePred_eq hrule (Computable.const 10))
    (computablePred_and (isT hn hh₁) (computablePred_and (isT hn hh₂)
    (computablePred_and (isT hn hh₃) (computablePred_eq hc (primrec₂_impCode.to_comp.comp
      (primrec₂_equalCode.to_comp.comp hh₁ hh₂) (primrec₂_impCode.to_comp.comp
        (primrec₂_equalCode.to_comp.comp hh₂ hh₃) (primrec₂_equalCode.to_comp.comp hh₁ hh₃)))))))
  have h11 := computablePred_and (computablePred_eq hrule (Computable.const 11))
    (computablePred_and (computablePred_comp (computablePred_funcRange L) (h1u1.pair h1u2))
    (computablePred_and (computablePred_eq (Computable.list_length.comp hl₁) h1u1)
    (computablePred_and (computablePred_eq (Computable.list_length.comp hl₂) h1u1)
    (computablePred_and (hallT _ hl₁) (computablePred_and (hallT _ hl₂)
      (computablePred_eq hc (primrec_congFold.to_comp.comp
        ((h1u1.pair hl₁).pair (hl₂.pair (primrec₂_equalCode.to_comp.comp
          (primrec_funcCode.to_comp.comp ((h1u1.pair h1u2).pair hh₂))
          (primrec_funcCode.to_comp.comp ((h1u1.pair h1u2).pair hh₃))))))))))))
  have h12 := computablePred_and (computablePred_eq hrule (Computable.const 12))
    (computablePred_and (computablePred_comp (computablePred_relRange L) (h1u1.pair h1u2))
    (computablePred_and (computablePred_eq (Computable.list_length.comp hl₁) h1u1)
    (computablePred_and (computablePred_eq (Computable.list_length.comp hl₂) h1u1)
    (computablePred_and (hallT _ hl₁) (computablePred_and (hallT _ hl₂)
      (computablePred_eq hc (primrec_congFold.to_comp.comp
        ((h1u1.pair hl₁).pair (hl₂.pair (primrec₂_impCode.to_comp.comp
          (primrec_relCode.to_comp.comp ((h1u1.pair h1u2).pair hh₂))
          (primrec_relCode.to_comp.comp ((h1u1.pair h1u2).pair hh₃))))))))))))
  have h13 := computablePred_and (computablePred_eq hrule (Computable.const 13))
    (computablePred_and (inPrev (hn.pair (primrec₂_impCode.to_comp.comp hh₁ hc)))
      (inPrev (hn.pair hh₁)))
  have h14 := computablePred_and (computablePred_eq hrule (Computable.const 14))
    (computablePred_and (inPrev (hn1.pair hh₁))
      (computablePred_eq hc (primrec_allCode.to_comp.comp hh₁)))
  have h15 := computablePred_and (computablePred_eq hrule (Computable.const 15))
    (computablePred_and
      (Computable.computablePred (p := fun p : P ↦ 0 < p.2.1.1)
        (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hn))
    (computablePred_and (inPrev (hnm1.pair hh₁))
      (computablePred_eq hc (primrec₂_liftAtFormulaCode.to_comp.comp hnm1 hh₁))))
  exact computablePred_or h0 (computablePred_or h1 (computablePred_or h2
    (computablePred_or h3 (computablePred_or h4 (computablePred_or h5
    (computablePred_or h6 (computablePred_or h7 (computablePred_or h8
    (computablePred_or h9 (computablePred_or h10 (computablePred_or h11
    (computablePred_or h12 (computablePred_or h13 (computablePred_or h14 h15))))))))))))))

private def proofValid (L : Language.{0, 0}) [ComputableLanguage L] (R : ℕ → ℕ → Bool)
    (P : List ProofStep) : Prop :=
  ∀ i < P.length, stepValid L R ((P.take i).map Prod.fst) (P.getD i default)

private lemma stepValid_mono {L : Language.{0, 0}} [ComputableLanguage L] {R : ℕ → ℕ → Bool}
    {prev₁ prev₂ : List (ℕ × ℕ)} (hsub : ∀ x ∈ prev₁, x ∈ prev₂) {s : ProofStep}
    (hs : stepValid L R prev₁ s) : stepValid L R prev₂ s := by
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h |
    ⟨hr, h₁, h₂⟩ | ⟨hr, h₁, hc⟩ | ⟨hr, hpos, h₁, hc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨hr, hsub _ h₁, hsub _ h₂⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hsub _ h₁, hc⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, hpos, hsub _ h₁, hc⟩))))))))))))))

private lemma proofValid_single {L : Language.{0, 0}} [ComputableLanguage L] {R : ℕ → ℕ → Bool}
    {s : ProofStep} (hs : stepValid L R [] s) :
    ∃ P : List ProofStep, proofValid L R P ∧ s.1 ∈ P.map Prod.fst :=
  ⟨[s], (fun i hi ↦ by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hs), by simp⟩

private lemma proofValid_append {L : Language.{0, 0}} [ComputableLanguage L] {R : ℕ → ℕ → Bool}
    {P₁ P₂ : List ProofStep} (h₁ : proofValid L R P₁) (h₂ : proofValid L R P₂) :
    proofValid L R (P₁ ++ P₂) := by
  intro i hi
  by_cases hlt : i < P₁.length
  · have ht : (P₁ ++ P₂).take i = P₁.take i := List.take_append_of_le_length hlt.le
    have hg : (P₁ ++ P₂).getD i default = P₁.getD i default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [ht, hg]; exact h₁ i hlt
  · have hge : P₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - P₁.length < P₂.length := by simp at hi; omega
    have ht : (P₁ ++ P₂).take i = P₁ ++ P₂.take (i - P₁.length) := by
      rw [List.take_append, List.take_of_length_le hge]
    have hg : (P₁ ++ P₂).getD i default = P₂.getD (i - P₁.length) default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [ht, hg, List.map_append]
    exact stepValid_mono (fun _ hx ↦ List.mem_append_right _ hx) (h₂ (i - P₁.length) hi₂)

private lemma proofValid_snoc {L : Language.{0, 0}} [ComputableLanguage L] {R : ℕ → ℕ → Bool}
    {P : List ProofStep} {s : ProofStep} (hP : proofValid L R P)
    (hs : stepValid L R (P.map Prod.fst) s) : proofValid L R (P ++ [s]) := by
  intro i hi
  by_cases hlt : i < P.length
  · have ht : (P ++ [s]).take i = P.take i := List.take_append_of_le_length hlt.le
    have hg : (P ++ [s]).getD i default = P.getD i default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [ht, hg]; exact hP i hlt
  · have heq : i = P.length := by simp at hi; omega
    subst heq
    simp only [List.take_left, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact hs

private lemma proofValid_sound {L : Language.{0, 0}} [ComputableLanguage L] {T : L.Theory}
    {R : ℕ → ℕ → Bool} (hTR : ∀ c, theoryCodes L T c ↔ ∃ w, R c w = true)
    {P : List ProofStep} (hP : proofValid L R P) :
    ∀ i < P.length, ∃ φ : L.BoundedFormula Empty (P.getD i default).1.1,
      encodeBoundedFormula φ = (P.getD i default).1.2 ∧ Provable T φ := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hprev : ∀ p ∈ (P.take i).map Prod.fst,
        ∃ ψ : L.BoundedFormula Empty p.1, encodeBoundedFormula ψ = p.2 ∧ Provable T ψ := by
      intro p hp
      rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      have hj' : j < i := by have hlen := List.length_take_le i P; omega
      have hjl : j < P.length := hj'.trans hi
      have hget : (P.take i)[j]'hj = P.getD j default := by
        simp [List.getElem_take, List.getD_eq_getElem?_getD, hjl]
      rw [hget]; exact ih j hj' hjl
    have hs := hP i hi
    generalize hseq : P.getD i default = s at hs ⊢
    rcases s with ⟨⟨n, c⟩, ⟨rule, ⟨h₁, ⟨h₂, h₃⟩⟩⟩⟩
    dsimp only [stepValid] at hs ⊢
    rcases hs with ⟨_, hn0, _, hRw⟩ |
      ⟨_, hf₁, hf₂, hceq⟩ |
      ⟨_, hf₁, hf₂, hf₃, hceq⟩ |
      ⟨_, hf₁, hceq⟩ |
      ⟨_, hf₁, ht₂, hceq⟩ |
      ⟨_, hf₁, hf₂, hceq⟩ |
      ⟨_, hf₁, hceq⟩ |
      ⟨_, hf₁, hceq⟩ |
      ⟨_, ht₁, hceq⟩ |
      ⟨_, ht₁, ht₂, hceq⟩ |
      ⟨_, ht₁, ht₂, ht₃, hceq⟩ |
      ⟨_, hfr, hlen₁, hlen₂, ht₁, ht₂, hceq⟩ |
      ⟨_, hrr, hlen₁, hlen₂, ht₁, ht₂, hceq⟩ |
      ⟨_, hmem₁, hmem₂⟩ |
      ⟨_, hmem, hceq⟩ |
      ⟨_, hpos, hmem, hceq⟩
    · subst hn0
      have htc : theoryCodes L T c := (hTR c).2 ⟨_, hRw⟩
      rw [theoryCodes_iff] at htc; obtain ⟨σ, hσT, hσc⟩ := htc
      exact ⟨σ, hσc, .ax hσT⟩
    · obtain ⟨φ₁, hφ₁⟩ := hf₁; obtain ⟨φ₂, hφ₂⟩ := hf₂
      exact ⟨φ₁ ⟹ (φ₂ ⟹ φ₁), by rw [hceq, ← hφ₁, ← hφ₂]; simp [encodeBoundedFormula_imp],
        .propK φ₁ φ₂⟩
    · obtain ⟨φ₁, hφ₁⟩ := hf₁; obtain ⟨φ₂, hφ₂⟩ := hf₂; obtain ⟨φ₃, hφ₃⟩ := hf₃
      exact ⟨(φ₁ ⟹ (φ₂ ⟹ φ₃)) ⟹ ((φ₁ ⟹ φ₂) ⟹ (φ₁ ⟹ φ₃)),
        by rw [hceq, ← hφ₁, ← hφ₂, ← hφ₃]; simp [encodeBoundedFormula_imp], .propS φ₁ φ₂ φ₃⟩
    · obtain ⟨φ₁, hφ₁⟩ := hf₁
      exact ⟨φ₁.not.not ⟹ φ₁,
        by rw [hceq, ← hφ₁]; simp [encodeBoundedFormula_imp, encodeBoundedFormula_not],
        .propDNE φ₁⟩
    · obtain ⟨φ₁, hφ₁⟩ := hf₁; obtain ⟨t₂, ht₂⟩ := ht₂
      refine ⟨φ₁.all ⟹ φ₁.substIdxLast t₂, ?_, .allInst φ₁ t₂⟩
      rw [hceq, ← hφ₁, ← ht₂, encodeBoundedFormula_imp, encodeBoundedFormula_all,
        BoundedFormula.substIdxLast_def, substIdxFormulaCode_encodeBoundedFormula]
    · obtain ⟨φ₁, hφ₁⟩ := hf₁; obtain ⟨φ₂, hφ₂⟩ := hf₂
      exact ⟨(φ₁ ⟹ φ₂).all ⟹ (φ₁.all ⟹ φ₂.all),
        by rw [hceq, ← hφ₁, ← hφ₂]; simp [encodeBoundedFormula_imp, encodeBoundedFormula_all],
        .allDist φ₁ φ₂⟩
    · obtain ⟨φ₁, hφ₁⟩ := hf₁
      refine ⟨φ₁ ⟹ (φ₁.liftAt 1 n).all, ?_, .allVac φ₁⟩
      rw [hceq, ← hφ₁, encodeBoundedFormula_imp, encodeBoundedFormula_all,
        liftAtFormulaCode_encodeBoundedFormula]
    · obtain ⟨φ₁, hφ₁⟩ := hf₁
      refine ⟨(φ₁.liftAt 1 n).all ⟹ φ₁, ?_, .allNonempty φ₁⟩
      rw [hceq, ← hφ₁, encodeBoundedFormula_imp, encodeBoundedFormula_all,
        liftAtFormulaCode_encodeBoundedFormula]
    · obtain ⟨t₁, ht₁⟩ := ht₁
      exact ⟨t₁.bdEqual t₁, by rw [hceq, ← ht₁]; simp [encodeBoundedFormula_bdEqual], .eqRefl t₁⟩
    · obtain ⟨t₁, ht₁⟩ := ht₁; obtain ⟨t₂, ht₂⟩ := ht₂
      exact ⟨t₁.bdEqual t₂ ⟹ t₂.bdEqual t₁,
        by rw [hceq, ← ht₁, ← ht₂]; simp [encodeBoundedFormula_imp, encodeBoundedFormula_bdEqual],
        .eqSymm t₁ t₂⟩
    · obtain ⟨t₁, ht₁⟩ := ht₁; obtain ⟨t₂, ht₂⟩ := ht₂; obtain ⟨t₃, ht₃⟩ := ht₃
      exact ⟨t₁.bdEqual t₂ ⟹ (t₂.bdEqual t₃ ⟹ t₁.bdEqual t₃),
        by rw [hceq, ← ht₁, ← ht₂, ← ht₃]
           simp [encodeBoundedFormula_imp, encodeBoundedFormula_bdEqual],
        .eqTrans t₁ t₂ t₃⟩
    · rw [funcRange_iff] at hfr; obtain ⟨f, hf⟩ := hfr
      choose ts₁ hts₁ using fun j : Fin h₁.unpair.1 ↦ ht₁ j.val j.isLt
      choose ts₂ hts₂ using fun j : Fin h₁.unpair.1 ↦ ht₂ j.val j.isLt
      have hl₁ : Denumerable.ofNat (List ℕ) h₂ =
          List.ofFn fun j ↦ encodeTerm (ts₁ j) := by
        refine List.ext_getElem (by simp [hlen₁]) fun j hj _ ↦ ?_
        have hlt : j < h₁.unpair.1 := by omega
        have := hts₁ ⟨j, hlt⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some] at this
        simpa using this.symm
      have hl₂ : Denumerable.ofNat (List ℕ) h₃ =
          List.ofFn fun j ↦ encodeTerm (ts₂ j) := by
        refine List.ext_getElem (by simp [hlen₂]) fun j hj _ ↦ ?_
        have hlt : j < h₁.unpair.1 := by omega
        have := hts₂ ⟨j, hlt⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some] at this
        simpa using this.symm
      refine ⟨(List.ofFn fun j ↦ (ts₁ j).bdEqual (ts₂ j)).foldr BoundedFormula.imp
          ((Term.func f ts₁).bdEqual (Term.func f ts₂)), ?_, .funcCong f ts₁ ts₂⟩
      rw [hceq, ← congFold_encode, ← hl₁, ← hl₂]
      congr 1; rw [encodeBoundedFormula_bdEqual, encodeTerm_func, encodeTerm_func, hf,
        ← hl₁, ← hl₂, Denumerable.encode_ofNat, Denumerable.encode_ofNat]
    · rw [relRange_iff] at hrr; obtain ⟨relSym, hrel⟩ := hrr
      choose ts₁ hts₁ using fun j : Fin h₁.unpair.1 ↦ ht₁ j.val j.isLt
      choose ts₂ hts₂ using fun j : Fin h₁.unpair.1 ↦ ht₂ j.val j.isLt
      have hl₁ : Denumerable.ofNat (List ℕ) h₂ =
          List.ofFn fun j ↦ encodeTerm (ts₁ j) := by
        refine List.ext_getElem (by simp [hlen₁]) fun j hj _ ↦ ?_
        have hlt : j < h₁.unpair.1 := by omega
        have := hts₁ ⟨j, hlt⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some] at this
        simpa using this.symm
      have hl₂ : Denumerable.ofNat (List ℕ) h₃ =
          List.ofFn fun j ↦ encodeTerm (ts₂ j) := by
        refine List.ext_getElem (by simp [hlen₂]) fun j hj _ ↦ ?_
        have hlt : j < h₁.unpair.1 := by omega
        have := hts₂ ⟨j, hlt⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some] at this
        simpa using this.symm
      refine ⟨(List.ofFn fun j ↦ (ts₁ j).bdEqual (ts₂ j)).foldr BoundedFormula.imp
          ((BoundedFormula.rel relSym ts₁) ⟹ (BoundedFormula.rel relSym ts₂)),
          ?_, .relCong relSym ts₁ ts₂⟩
      rw [hceq, ← congFold_encode, ← hl₁, ← hl₂]
      congr 1; rw [encodeBoundedFormula_imp, encodeBoundedFormula_rel, encodeBoundedFormula_rel,
        hrel, ← hl₁, ← hl₂, Denumerable.encode_ofNat, Denumerable.encode_ofNat]
    · obtain ⟨ψ₁₂, hψ₁₂, hp₁₂⟩ := hprev _ hmem₁
      obtain ⟨ψ₁, hψ₁, hp₁⟩ := hprev _ hmem₂
      cases ψ₁₂ with
      | imp a b =>
        rw [encodeBoundedFormula_imp, impCode_def, impCode_def] at hψ₁₂
        have hpair := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hψ₁₂).2
        have ha : a = ψ₁ := encodeBoundedFormula_injective (hpair.1.trans hψ₁.symm)
        subst ha; exact ⟨b, hpair.2, .mp hp₁₂ hp₁⟩
      | falsum => simp [encodeBoundedFormula_falsum, falsumCode_def, impCode_def] at hψ₁₂
      | equal _ _ => simp [encodeBoundedFormula_equal, equalCode_def, impCode_def] at hψ₁₂
      | rel _ _ => simp [encodeBoundedFormula_rel, relCode_def, impCode_def] at hψ₁₂
      | all _ => simp [encodeBoundedFormula_all, allCode_def, impCode_def] at hψ₁₂
    · obtain ⟨ψ, hψ, hp⟩ := hprev _ hmem
      exact ⟨ψ.all, by rw [hceq, encodeBoundedFormula_all, hψ], .gen hp⟩
    · obtain ⟨ψ, hψ, hp⟩ := hprev _ hmem
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      refine ⟨ψ.liftAt 1 m, ?_, .weaken hp⟩
      rw [hceq, show m + 1 - 1 = m by omega, ← liftAtFormulaCode_encodeBoundedFormula, hψ]

private lemma proofValid_complete {L : Language.{0, 0}} [ComputableLanguage L] {T : L.Theory}
    {R : ℕ → ℕ → Bool} (hTR : ∀ c, theoryCodes L T c ↔ ∃ w, R c w = true)
    {n : ℕ} {φ : L.BoundedFormula Empty n} (h : Provable T φ) :
    ∃ P : List ProofStep, proofValid L R P ∧ (n, encodeBoundedFormula φ) ∈ P.map Prod.fst := by
  induction h with
  | @ax σ hmem =>
    obtain ⟨w, hw⟩ := (hTR (encodeSentence σ)).1 ⟨σ, hmem, rfl⟩
    exact proofValid_single (s := ((0, encodeSentence σ), (0, (w, 0, 0))))
      (Or.inl ⟨rfl, rfl, ⟨σ, rfl⟩, hw⟩)
  | @propK m φ ψ =>
    exact proofValid_single (s := ((m, encodeBoundedFormula (φ ⟹ (ψ ⟹ φ))),
        (1, (encodeBoundedFormula φ, encodeBoundedFormula ψ, 0))))
      (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩, ⟨ψ, rfl⟩, by simp [encodeBoundedFormula_imp]⟩))
  | @propS m φ ψ χ =>
    exact proofValid_single
      (s := ((m, encodeBoundedFormula ((φ ⟹ (ψ ⟹ χ)) ⟹ ((φ ⟹ ψ) ⟹ (φ ⟹ χ)))),
        (2, (encodeBoundedFormula φ, encodeBoundedFormula ψ, encodeBoundedFormula χ))))
      (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩, ⟨ψ, rfl⟩, ⟨χ, rfl⟩,
        by simp [encodeBoundedFormula_imp]⟩)))
  | @propDNE m φ =>
    exact proofValid_single (s := ((m, encodeBoundedFormula (φ.not.not ⟹ φ)),
        (3, (encodeBoundedFormula φ, 0, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩,
        by simp [encodeBoundedFormula_imp, encodeBoundedFormula_not]⟩))))
  | @allInst m φ t =>
    exact proofValid_single (s := ((m, encodeBoundedFormula (φ.all ⟹ φ.substIdxLast t)),
        (4, (encodeBoundedFormula φ, encodeTerm t, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩, ⟨t, rfl⟩, by
        rw [encodeBoundedFormula_imp, encodeBoundedFormula_all, BoundedFormula.substIdxLast_def,
          substIdxFormulaCode_encodeBoundedFormula]⟩)))))
  | @allDist m φ ψ =>
    exact proofValid_single (s := ((m, encodeBoundedFormula ((φ ⟹ ψ).all ⟹ (φ.all ⟹ ψ.all))),
        (5, (encodeBoundedFormula φ, encodeBoundedFormula ψ, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩, ⟨ψ, rfl⟩,
        by simp [encodeBoundedFormula_imp, encodeBoundedFormula_all]⟩))))))
  | @allVac m φ =>
    exact proofValid_single (s := ((m, encodeBoundedFormula (φ ⟹ (φ.liftAt 1 m).all)),
        (6, (encodeBoundedFormula φ, 0, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩, by
        rw [encodeBoundedFormula_imp, encodeBoundedFormula_all,
          liftAtFormulaCode_encodeBoundedFormula]⟩)))))))
  | @allNonempty m φ =>
    exact proofValid_single (s := ((m, encodeBoundedFormula ((φ.liftAt 1 m).all ⟹ φ)),
        (7, (encodeBoundedFormula φ, 0, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨φ, rfl⟩, by
        rw [encodeBoundedFormula_imp, encodeBoundedFormula_all,
          liftAtFormulaCode_encodeBoundedFormula]⟩))))))))
  | @eqRefl m t =>
    exact proofValid_single (s := ((m, encodeBoundedFormula (t.bdEqual t)),
        (8, (encodeTerm t, 0, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨t, rfl⟩,
        by simp [encodeBoundedFormula_bdEqual]⟩)))))))))
  | @eqSymm m t₁ t₂ =>
    exact proofValid_single (s := ((m, encodeBoundedFormula (t₁.bdEqual t₂ ⟹ t₂.bdEqual t₁)),
        (9, (encodeTerm t₁, encodeTerm t₂, 0))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        ⟨t₁, rfl⟩, ⟨t₂, rfl⟩,
        by simp [encodeBoundedFormula_imp, encodeBoundedFormula_bdEqual]⟩))))))))))
  | @eqTrans m t₁ t₂ t₃ =>
    exact proofValid_single
      (s := ((m, encodeBoundedFormula (t₁.bdEqual t₂ ⟹ (t₂.bdEqual t₃ ⟹ t₁.bdEqual t₃))),
        (10, (encodeTerm t₁, encodeTerm t₂, encodeTerm t₃))))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩,
          by simp [encodeBoundedFormula_imp, encodeBoundedFormula_bdEqual]⟩)))))))))))
  | @funcCong m ar f ts₁ ts₂ =>
    let l₁ := List.ofFn fun i ↦ encodeTerm (ts₁ i)
    let l₂ := List.ofFn fun i ↦ encodeTerm (ts₂ i)
    refine proofValid_single
      (s := ((m, encodeBoundedFormula ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr
          BoundedFormula.imp ((Term.func f ts₁).bdEqual (Term.func f ts₂)))),
        (11, (Nat.pair ar (ComputableLanguage.encodeFunc f),
          Encodable.encode l₁, Encodable.encode l₂)))) ?_
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ?_)))))))))))
    refine ⟨rfl, ?_⟩
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    refine ⟨⟨f, rfl⟩, by simp [l₁], by simp [l₂],
      fun j hj ↦ ⟨ts₁ ⟨j, hj⟩, by simp [l₁, List.getD_eq_getElem?_getD, hj]⟩,
      fun j hj ↦ ⟨ts₂ ⟨j, hj⟩, by simp [l₂, List.getD_eq_getElem?_getD, hj]⟩, ?_⟩
    rw [← congFold_encode]; simp [l₁, l₂, encodeBoundedFormula_bdEqual, encodeTerm_func]
  | @relCong m ar relSym ts₁ ts₂ =>
    let l₁ := List.ofFn fun i ↦ encodeTerm (ts₁ i)
    let l₂ := List.ofFn fun i ↦ encodeTerm (ts₂ i)
    refine proofValid_single
      (s := ((m, encodeBoundedFormula ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr
          BoundedFormula.imp ((BoundedFormula.rel relSym ts₁) ⟹ (BoundedFormula.rel relSym ts₂)))),
        (12, (Nat.pair ar (ComputableLanguage.encodeRel relSym),
          Encodable.encode l₁, Encodable.encode l₂)))) ?_
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ?_))))))))))))
    refine ⟨rfl, ?_⟩
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    refine ⟨⟨relSym, rfl⟩, by simp [l₁], by simp [l₂],
      fun j hj ↦ ⟨ts₁ ⟨j, hj⟩, by simp [l₁, List.getD_eq_getElem?_getD, hj]⟩,
      fun j hj ↦ ⟨ts₂ ⟨j, hj⟩, by simp [l₂, List.getD_eq_getElem?_getD, hj]⟩, ?_⟩
    rw [← congFold_encode]; simp [l₁, l₂, encodeBoundedFormula_imp, encodeBoundedFormula_rel]
  | @mp m φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁, hm₁⟩ := ih₁; obtain ⟨P₂, hP₂, hm₂⟩ := ih₂
    let s : ProofStep := ((m, encodeBoundedFormula ψ), (13, (encodeBoundedFormula φ, 0, 0)))
    refine ⟨(P₁ ++ P₂) ++ [s], proofValid_snoc (proofValid_append hP₁ hP₂) ?_, by simp [s]⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)))))))))))))
    · rw [List.map_append]
      exact List.mem_append_left _ (by simpa [encodeBoundedFormula_imp] using hm₁)
    · rw [List.map_append]; exact List.mem_append_right _ hm₂
  | @gen m φ _ ih =>
    obtain ⟨P, hP, hm⟩ := ih
    let s : ProofStep := ((m, encodeBoundedFormula φ.all), (14, (encodeBoundedFormula φ, 0, 0)))
    refine ⟨P ++ [s], proofValid_snoc hP ?_, by simp [s]⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm, encodeBoundedFormula_all φ⟩))))))))))))))
  | @weaken m φ _ ih =>
    obtain ⟨P, hP, hm⟩ := ih
    let s : ProofStep := ((m + 1, encodeBoundedFormula (φ.liftAt 1 m)),
      (15, (encodeBoundedFormula φ, 0, 0)))
    refine ⟨P ++ [s], proofValid_snoc hP ?_, by simp [s]⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Nat.succ_pos m, hm,
        (liftAtFormulaCode_encodeBoundedFormula φ m).symm⟩))))))))))))))

/-- **Computable enumerability of semantic consequences**: if `T` is a recursively enumerable
first-order theory over a computable language `L`, then the set `T.consequenceCodes` of Gödel codes
of sentences semantically entailed by `T` is computably enumerable (`REPred`). -/
theorem isRE_consequenceCodes_of_isRE {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} (hT : T.IsRE) : REPred T.consequenceCodes := by
  rw [isRE_iff, rePred_iff_exists_primrec₂_bool] at hT
  obtain ⟨R, hR, hTR⟩ := hT
  have hstepP : ComputablePred fun x : List ProofStep × ℕ ↦
      stepValid L R ((x.1.take x.2).map Prod.fst) (x.1.getD x.2 default) :=
    computablePred_comp (computablePred_stepValid L hR)
      ((Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst)
        (Primrec.fst.comp Primrec.snd).to₂).to_comp.pair
      ((Primrec.list_getD (default : ProofStep)).to_comp.comp Computable.fst Computable.snd))
  have hpv : ComputablePred (proofValid L R) :=
    (computablePred_comp
      (computablePred_forall_lt
        (p := fun (P : List ProofStep) (i : ℕ) ↦
          stepValid L R ((P.take i).map Prod.fst) (P.getD i default)) hstepP)
      (Computable.id.pair Computable.list_length)).of_eq fun _ ↦ Iff.rfl
  have hmem : ComputablePred fun q : List ProofStep × ℕ ↦ (0, q.2) ∈ q.1.map Prod.fst := by
    have hm : ComputablePred fun r : List (ℕ × ℕ) × (ℕ × ℕ) ↦ r.2 ∈ r.1 :=
      (PrimrecRel.exists_mem_list (R := fun (a b : ℕ × ℕ) ↦ a = b) Primrec.eq).computablePred.of_eq
        fun r ↦ by simp
    exact computablePred_comp hm
      ((Primrec.list_map Primrec.fst (Primrec.fst.comp Primrec.snd).to₂).to_comp.pair
        ((Computable.const 0).pair Computable.snd))
  have hpair : ComputablePred fun p : ℕ × ℕ ↦
      proofValid L R (Denumerable.ofNat (List ProofStep) p.2) ∧
        (0, p.1) ∈ (Denumerable.ofNat (List ProofStep) p.2).map Prod.fst :=
    computablePred_and
      (computablePred_comp hpv ((Primrec.ofNat (List ProofStep)).to_comp.comp Computable.snd))
      (computablePred_comp hmem
        (((Primrec.ofNat (List ProofStep)).to_comp.comp Computable.snd).pair Computable.fst))
  refine (ComputablePred.rePred_exists
    (p := fun c w ↦ proofValid L R (Denumerable.ofNat (List ProofStep) w) ∧
      (0, c) ∈ (Denumerable.ofNat (List ProofStep) w).map Prod.fst) hpair).of_eq fun c ↦ ?_
  constructor
  · rintro ⟨w, hvalid, hinc⟩
    set P := Denumerable.ofNat (List ProofStep) w
    rw [List.mem_map] at hinc; obtain ⟨q, hq, hqeq⟩ := hinc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    obtain ⟨φ, hφc, hprov⟩ := proofValid_sound hTR hvalid i hi
    have hget : P.getD i default = P[i]'hi := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have h0 : (P.getD i default).1.1 = 0 := by rw [hget]; exact congrArg Prod.fst hqeq
    have hc : (P.getD i default).1.2 = c := by rw [hget]; exact congrArg Prod.snd hqeq
    generalize hn : (P.getD i default).1.1 = n at φ hφc hprov h0
    subst h0
    exact ⟨φ, (provable_iff_models T φ).1 hprov, hφc.trans hc⟩
  · rintro ⟨σ, hmod, rfl⟩
    obtain ⟨P, hP, hmemP⟩ := proofValid_complete hTR ((provable_iff_models T σ).2 hmod)
    exact ⟨Encodable.encode P, by simpa [Denumerable.ofNat_encode] using hP,
      by simpa [Denumerable.ofNat_encode, encodeSentence_def, encodeFormula_def] using hmemP⟩

/-- **Post's Theorem**: every complete, recursively enumerable first-order theory over a computable
language is decidable. -/
theorem isDecidable_of_isComplete_of_isRE {L : Language.{0, 0}} [ComputableLanguage L]
    {T : L.Theory} (hcomp : T.IsComplete) (hre : T.IsRE) : T.IsDecidable := by
  rw [isDecidable_iff, ComputablePred.computable_iff_re_compl_re']
  have hreCons : REPred T.consequenceCodes := isRE_consequenceCodes_of_isRE hre
  refine ⟨hreCons, ?_⟩
  have hcompl : REPred fun c ↦ ¬ isSentenceCode L c ∨ T.consequenceCodes (negCode c) :=
    rePred_or (computablePred_not (computablePred_isSentenceCode L)).to_re
      (rePred_comp hreCons primrec_negCode.to_comp)
  refine hcompl.of_eq fun c ↦ ?_
  constructor
  · rintro (hns | hneg) hc
    · obtain ⟨σ, _, rfl⟩ := hc; exact hns ⟨σ, rfl⟩
    · obtain ⟨σ, hσ, rfl⟩ := hc
      rw [encodeSentence_def, encodeFormula_def, ← encodeBoundedFormula_not] at hneg
      have hnot : T ⊨ᵇ σ.not := (consequenceCodes_encodeSentence_iff T σ.not).1 hneg
      exact (hcomp.models_not_iff σ).1 hnot hσ
  · intro hnc
    by_cases hs : isSentenceCode L c
    · obtain ⟨σ, rfl⟩ := hs
      refine Or.inr ?_
      have hnot : T ⊨ᵇ σ.not := (hcomp.models_not_iff σ).2 fun hσ ↦ hnc ⟨σ, hσ, rfl⟩
      exact ⟨σ.not, hnot, rfl⟩
    · exact Or.inl hs

end EffectiveProofChecker

/-! ### 3. General `IsRE` Closure Properties and Computable Language Homomorphisms -/

section ClosureAndLHom

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- Every finite theory over a computable language is recursively enumerable. -/
theorem IsRE.of_finite {T : L.Theory} (hT : T.Finite) : T.IsRE := by
  classical
  let l : List ℕ := hT.toFinset.toList.map encodeSentence
  have hmem : ComputablePred fun p : List ℕ × ℕ ↦ p.2 ∈ p.1 :=
    (PrimrecRel.exists_mem_list (R := fun (a b : ℕ) ↦ a = b) Primrec.eq).computablePred.of_eq
      fun _ ↦ by simp
  have hc : ComputablePred fun c : ℕ ↦ c ∈ l :=
    (computablePred_comp hmem ((Computable.const l).pair Computable.id)).of_eq fun _ ↦ Iff.rfl
  exact hc.to_re.of_eq fun c ↦ by
    simp only [l, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, theoryCodes_iff]

/-- The union of two recursively enumerable theories is recursively enumerable. -/
theorem IsRE.union {T₁ T₂ : L.Theory} (h₁ : T₁.IsRE) (h₂ : T₂.IsRE) : (T₁ ∪ T₂).IsRE :=
  (rePred_or h₁ h₂).of_eq fun c ↦ by
    simp only [theoryCodes_iff, Set.mem_union]
    exact ⟨fun h ↦ by rcases h with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩ <;> exact ⟨σ, by tauto, rfl⟩,
      fun ⟨σ, hσ, hc⟩ ↦ hσ.elim (fun h ↦ .inl ⟨σ, h, hc⟩) (fun h ↦ .inr ⟨σ, h, hc⟩)⟩

/-- A theory given as the range of a computable sequence of sentences is recursively enumerable. -/
theorem IsRE.of_computable_range {f : ℕ → L.Sentence}
    (hf : Computable fun n ↦ encodeSentence (f n)) : Theory.IsRE (Set.range f) := by
  have hpred : ComputablePred fun p : ℕ × ℕ ↦ encodeSentence (f p.2) = p.1 :=
    computablePred_eq (hf.comp Computable.snd) Computable.fst
  refine (ComputablePred.rePred_exists (p := fun c n ↦ encodeSentence (f n) = c) hpred).of_eq
    fun c ↦ ?_
  rw [theoryCodes_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨f n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hc⟩ ↦ ⟨n, hc⟩⟩

omit [ComputableLanguage L] in
/-- Semantic equivalence preserves completeness of theories. -/
theorem isComplete_congr {T₁ T₂ : L.Theory} (h : ∀ σ : L.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ σ) :
    T₁.IsComplete ↔ T₂.IsComplete := by
  have hsat : T₁.IsSatisfiable ↔ T₂.IsSatisfiable := by
    rw [isSatisfiable_iff_not_provable_bot, isSatisfiable_iff_not_provable_bot,
      provable_iff_models, provable_iff_models, h ⊥]
  exact ⟨fun ⟨hs, hc⟩ ↦ ⟨hsat.1 hs, fun σ ↦ (hc σ).imp (h σ).1 (h σ.not).1⟩,
    fun ⟨hs, hc⟩ ↦ ⟨hsat.2 hs, fun σ ↦ (hc σ).imp (h σ).2 (h σ.not).2⟩⟩

private def lhomTermCode (gf : ℕ → ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n (gf n f)
      (Encodable.encode (l.map fun x ↦ if _ : x < c then lhomTermCode gf x else 0))
  | _ => c
termination_by c

private lemma primrec_lhomTermCode {gf : ℕ → ℕ → ℕ} (hgf : Primrec₂ gf) :
    Primrec (lhomTermCode gf) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun hist : List ℕ ↦
      (Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ hist.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to₂
  have hfuncBranch := primrec_funcCode.comp
    ((hn.pair (hgf.comp hn hf)).pair (Primrec.encode.comp hmap))
  have hstep : Primrec fun hist : List ℕ ↦
      some (if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1
          (gf hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1)
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen)
  have hc := Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ lhomTermCode gf c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ by
      conv_rhs => rw [lhomTermCode]
      simp only [List.length_map, List.length_range, Option.some.injEq]
      rcases h : c.unpair.1 with _ | _ | _
      · simp
      · simp only [↓reduceIte]; congr 2; apply List.map_congr_left; intro x _
        exact list_map_range_getD (lhomTermCode gf) c x
      · simp
  exact hc.comp (Primrec.const PUnit.unit) Primrec.id

private lemma lhomTermCode_encodeTerm {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf : ℕ → ℕ → ℕ}
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf n (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    {k : ℕ} (t : L₁.Term (Empty ⊕ Fin k)) :
    lhomTermCode gf (encodeTerm t) = encodeTerm (φ.onTerm t) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [lhomTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]; rfl
  | func f ts ih =>
    rw [lhomTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onTerm, encodeTerm_func,
      List.map_ofFn, hfunc]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private def lhomFormulaCode (gf gr : ℕ → ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (lhomTermCode gf body.unpair.1) (lhomTermCode gf body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n (gr n r) (Encodable.encode (l.map (lhomTermCode gf)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then lhomFormulaCode gf gr body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then lhomFormulaCode gf gr body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then lhomFormulaCode gf gr body else 0)
  | _ => c
termination_by c

private lemma primrec_lhomFormulaCode {gf gr : ℕ → ℕ → ℕ}
    (hgf : Primrec₂ gf) (hgr : Primrec₂ gr) :
    Primrec (lhomFormulaCode gf gr) :=
  (primrec₂_mapFormulaCode (α := PUnit.{1}) (ft := fun _ ↦ lhomTermCode gf)
    (fr := fun _ ↦ gr) (F := fun _ ↦ lhomFormulaCode gf gr)
    ((primrec_lhomTermCode hgf).comp Primrec.snd).to₂
    (hgr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) fun _ c ↦ by
      conv_lhs => rw [lhomFormulaCode]).comp (Primrec.const PUnit.unit) Primrec.id

private lemma lhomFormulaCode_encodeBoundedFormula {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf gr : ℕ → ℕ → ℕ}
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf n (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    (hrel : ∀ {n} (r : L₁.Relations n),
      gr n (ComputableLanguage.encodeRel r) = ComputableLanguage.encodeRel (φ.onRelation r))
    {k : ℕ} (ψ : L₁.BoundedFormula Empty k) :
    lhomFormulaCode gf gr (encodeBoundedFormula ψ) =
      encodeBoundedFormula (φ.onBoundedFormula ψ) := by
  induction ψ with
  | falsum =>
    rw [lhomFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [lhomFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, lhomTermCode_encodeTerm φ hfunc, lhomTermCode_encodeTerm φ hfunc]; rfl
  | rel R ts =>
    rw [lhomFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onBoundedFormula, List.map_ofFn,
      hrel]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ lhomTermCode_encodeTerm φ hfunc (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [lhomFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ : encodeBoundedFormula φ₁ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have h₂ : encodeBoundedFormula φ₂ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    rw [lhomFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih]; rfl

/-- Any language homomorphism `φ : L₁ →ᴸ L₂` whose action on function and relation codes is
primitive recursive transfers decidability of theories backward. -/
theorem isDecidable_of_lhom {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂)
    (gf gr : ℕ → ℕ → ℕ) (hgf : Primrec₂ gf) (hgr : Primrec₂ gr)
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf n (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    (hrel : ∀ {n} (r : L₁.Relations n),
      gr n (ComputableLanguage.encodeRel r) = ComputableLanguage.encodeRel (φ.onRelation r))
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hred : ∀ σ : L₁.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ φ.onSentence σ)
    (hT₂ : T₂.IsDecidable) :
    T₁.IsDecidable :=
  isDecidable_of_computable_reduction (φ.onSentence)
    ⟨lhomFormulaCode gf gr, (primrec_lhomFormulaCode hgf hgr).to_comp, fun σ ↦
      lhomFormulaCode_encodeBoundedFormula φ hfunc hrel σ⟩ hred hT₂

end ClosureAndLHom

end Theory

end FirstOrder.Language
