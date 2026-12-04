module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

/-!
# Open-Formula Gödel Coding and Formula Decoding over Computable Languages

Extends the sentence-level Gödel coding in `PaperLib.ModelTheory.Decidability.EffectiveSyntax`
to open terms and formulas with `n` free variables (`L.Term (Fin n ⊕ Fin k)`,
`L.BoundedFormula (Fin n) k`, and `L.Formula (Fin n)`), proves computable syntactic validity for
open formulas over any computable language `L`, and defines an effective total inverse decoder
`ComputableLanguage.decodeFormula : ℕ → Σ n : ℕ, L.Formula (Fin n)`.

## Main declarations

- `FirstOrder.Language.isFreeTermCode`, `FirstOrder.Language.isFreeBoundedFormulaCode`,
  `FirstOrder.Language.isFormulaCode`: syntactic validity predicates with explicit `n` free
  variables and their `ComputablePred` witnesses (`computablePred_isFreeTermCode`,
  `computablePred_isFreeBoundedFormulaCode`, `computablePred_isFormulaCode`).
- `FirstOrder.Language.ComputableLanguage.decodeFormula`: total surjection
  `ℕ → Σ n : ℕ, L.Formula (Fin n)` inverting `(n, encodeFormula φ) ↦ φ` on valid formula codes
  (`decodeFormula_fst`, `encodeFormula_bot`, `encodeFormula_decodeFormula_of_isFormulaCode`,
  `decodeFormula_of_not_isFormulaCode`, `encodeFormula_decodeFormula_eq`,
  `computable_encodeFormula_decodeFormula`, `decodeFormula_pair_encodeFormula`,
  `decodeFormula_surjective`).
- Separation witnesses: `FirstOrder.Language.isFormulaCode_encodeFormula_bot`,
  `FirstOrder.Language.isFreeTermCode_inl_varCode`,
  `FirstOrder.Language.not_isFreeTermCode_var_zero`,
  `FirstOrder.Language.not_isFormulaCode_invalid_tag`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Computability

/-! ### 1. Open-Formula Syntactic Validity -/

section FreeSyntaxValidity

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact Computable.computablePred <|
    (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂.of_eq
    fun a b ↦ by
      dsimp; split_ifs with hab
      · exact (max_eq_right hab).symm
      · exact (max_eq_left (Nat.le_of_not_ge hab)).symm

private def optMax (a b : Option ℕ) : Option ℕ := a.bind fun x ↦ b.map (max x)

private lemma primrec₂_optMax : Primrec₂ optMax :=
  (Primrec.option_bind Primrec.fst
    (Primrec.option_map (Primrec.snd.comp Primrec.fst)
      (primrec_max.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂

private lemma optMax_eq_some_iff (a b : Option ℕ) (m : ℕ) :
    optMax a b = some m ↔ ∃ x y, a = some x ∧ b = some y ∧ max x y = m := by
  cases a <;> cases b <;> simp [optMax]

private def optMaxFold (f : ℕ → Option ℕ) (l : List ℕ) : Option ℕ :=
  l.foldr (fun x acc ↦ optMax (f x) acc) (some 0)

private lemma optMaxFold_sound (f : ℕ → Option ℕ) (l : List ℕ) (m : ℕ) :
    optMaxFold f l = some m → ∀ x ∈ l, ∃ mx ≤ m, f x = some mx := by
  induction l generalizing m with
  | nil => intro _ _ hx; cases hx
  | cons a s ih =>
    intro h x hx; rw [optMaxFold, List.foldr_cons, optMax_eq_some_iff] at h
    obtain ⟨ma, ms, hfa, hfs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨ma, le_max_left _ _, hfa⟩
    · obtain ⟨mx, hmx, hfx⟩ := ih ms hfs x hxs; exact ⟨mx, le_trans hmx (le_max_right _ _), hfx⟩

private lemma exists_optMaxFold_le (f : ℕ → Option ℕ) (l : List ℕ) (k : ℕ)
    (hl : ∀ x ∈ l, ∃ mx ≤ k, f x = some mx) : ∃ m ≤ k, optMaxFold f l = some m := by
  induction l with
  | nil => exact ⟨0, Nat.zero_le k, rfl⟩
  | cons a s ih =>
    obtain ⟨ma, hma, hfa⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨ms, hms, hfs⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    refine ⟨max ma ms, max_le hma hms, ?_⟩
    rw [optMaxFold, List.foldr_cons, optMax_eq_some_iff]; exact ⟨ma, ms, hfa, hfs, rfl⟩

private lemma optMaxFold_congr {f g : ℕ → Option ℕ} {l : List ℕ} (h : ∀ x ∈ l, f x = g x) :
    optMaxFold f l = optMaxFold g l := by
  induction l with
  | nil => rfl
  | cons a s ih =>
    change optMax (f a) (optMaxFold f s) = optMax (g a) (optMaxFold g s)
    rw [h a (List.mem_cons_self ..), ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private lemma list_getElem?_range_map {α : Type*} (f : ℕ → α) (c x : ℕ) :
    ((List.range c).map f)[x]? = if x < c then some (f x) else none := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega)]

private def checkSymList (p : ℕ × ℕ → Bool) (body : ℕ) : Option (List ℕ) :=
  let n := body.unpair.1
  let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
  if p (n, body.unpair.2.unpair.1) && decide (l.length = n) then some l else none

private lemma computable_checkSymList {p : ℕ × ℕ → Bool} (hp : Computable p) :
    Computable (checkSymList p) := by
  have hn : Computable fun b : ℕ ↦ b.unpair.1 := Computable.fst.comp Computable.unpair
  have hb2 : Computable fun b : ℕ ↦ b.unpair.2 := Computable.snd.comp Computable.unpair
  have hs := Computable.fst.comp (Computable.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).to_comp.comp
    (Computable.snd.comp (Computable.unpair.comp hb2))
  exact (Computable.cond (Primrec.and.to_comp.comp (hp.comp (hn.pair hs))
      (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hl) hn))
    (Computable.option_some.comp hl) (Computable.const none)).of_eq fun _ ↦ by
    simp [checkSymList]

private lemma checkSymList_eq_some_iff (p : ℕ × ℕ → Bool) (body : ℕ) (l : List ℕ) :
    checkSymList p body = some l ↔
      p (body.unpair.1, body.unpair.2.unpair.1) = true ∧
      l = Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2 ∧ l.length = body.unpair.1 := by
  simp only [checkSymList, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨hp, hlen⟩, heq⟩ ↦ ⟨hp, heq.symm, heq ▸ hlen⟩,
    fun ⟨hp, heq, hlen⟩ ↦ ⟨⟨hp, heq ▸ hlen⟩, heq.symm⟩⟩

private lemma encode_sum_inl {n k : ℕ} (j : Fin n) :
    Encodable.encode (Sum.inl j : Fin n ⊕ Fin k) = 2 * j.val := rfl

private lemma encode_sum_inr {n k : ℕ} (i : Fin k) :
    Encodable.encode (Sum.inr i : Fin n ⊕ Fin k) = 2 * i.val + 1 := rfl

private def freeSyntaxMinBoundAux (isFunc isRel : ℕ × ℕ → Bool) (n c : ℕ) :
    Option ℕ × Option ℕ :=
  let body := c.unpair.2
  let tVal := match c.unpair.1 with
    | 0 => if body % 2 = 0 then (if body / 2 < n then some 0 else none) else some (body / 2 + 1)
    | 1 => (checkSymList isFunc body).bind fun l ↦
        optMaxFold (fun x ↦ if _ : x < c then (freeSyntaxMinBoundAux isFunc isRel n x).1 else none)
          l
    | _ => none
  let fVal := match c.unpair.1 with
    | 0 => if body = 0 then some 0 else none
    | 1 => optMax
        (if _ : body.unpair.1 < c then (freeSyntaxMinBoundAux isFunc isRel n body.unpair.1).1
          else none)
        (if _ : body.unpair.2 < c then (freeSyntaxMinBoundAux isFunc isRel n body.unpair.2).1
          else none)
    | 2 => (checkSymList isRel body).bind fun l ↦
        optMaxFold (fun x ↦ if _ : x < c then (freeSyntaxMinBoundAux isFunc isRel n x).1 else none)
          l
    | 3 => optMax
        (if _ : body.unpair.1 < c then (freeSyntaxMinBoundAux isFunc isRel n body.unpair.1).2
          else none)
        (if _ : body.unpair.2 < c then (freeSyntaxMinBoundAux isFunc isRel n body.unpair.2).2
          else none)
    | 4 => (if _ : body < c then (freeSyntaxMinBoundAux isFunc isRel n body).2 else none).map
        (· - 1)
    | _ => none
  (tVal, fVal)
termination_by c

private lemma computable_freeSyntaxMinBoundAux {isFunc isRel : ℕ × ℕ → Bool}
    (hisFunc : Computable isFunc) (hisRel : Computable isRel) :
    Computable₂ (freeSyntaxMinBoundAux isFunc isRel) := by
  let S := Option ℕ × Option ℕ
  let P := ℕ × List S
  have hqn : Computable fun q : P ↦ q.1 := Computable.fst
  have hqh : Computable fun q : P ↦ q.2 := Computable.snd
  have hlen : Computable fun q : P ↦ q.2.length := Computable.list_length.comp hqh
  have htag : Computable fun q : P ↦ q.2.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hlen)
  have hbody : Computable fun q : P ↦ q.2.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hlen)
  have hb1 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hgetT : Primrec₂ fun (hist : List S) (i : ℕ) ↦ (hist[i]?).bind Prod.fst :=
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.fst.comp Primrec.snd).to₂).to₂
  have hgetF : Primrec₂ fun (hist : List S) (i : ℕ) ↦ (hist[i]?).bind Prod.snd :=
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.snd.comp Primrec.snd).to₂).to₂
  have hfoldT : Primrec₂ fun (hist : List S) (l : List ℕ) ↦
      optMaxFold (fun x ↦ (hist[x]?).bind Prod.fst) l :=
    (Primrec.list_foldr Primrec.snd (Primrec.const (some 0))
      (primrec₂_optMax.comp
        (hgetT.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have ht0 : Computable fun q : P ↦
      if q.2.length.unpair.2 % 2 = 0 then
        (if q.2.length.unpair.2 / 2 < q.1 then some 0 else none)
      else some (q.2.length.unpair.2 / 2 + 1) :=
    (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp hbody (Computable.const 2))
        (Computable.const 0))
      (Computable.cond
        (Primrec.nat_lt.decide.to_comp.comp
          (Primrec.nat_div.to_comp.comp hbody (Computable.const 2)) hqn)
        (Computable.const (some 0)) (Computable.const none))
      (Computable.option_some.comp (Primrec.succ.to_comp.comp
        (Primrec.nat_div.to_comp.comp hbody (Computable.const 2))))).of_eq
      fun _ ↦ by simp
  have htStep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0)) ht0
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
      (Computable.option_bind ((computable_checkSymList hisFunc).comp hbody)
        (hfoldT.to_comp.comp (hqh.comp Computable.fst) Computable.snd).to₂)
      (Computable.const none))
  have hfStep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
    (Computable.cond (Primrec.eq.decide.to_comp.comp hbody (Computable.const 0))
      (Computable.const (some 0)) (Computable.const none))
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
      (primrec₂_optMax.to_comp.comp (hgetT.to_comp.comp hqh hb1) (hgetT.to_comp.comp hqh hb2))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 2))
        (Computable.option_bind ((computable_checkSymList hisRel).comp hbody)
          (hfoldT.to_comp.comp (hqh.comp Computable.fst) Computable.snd).to₂)
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3))
          (primrec₂_optMax.to_comp.comp (hgetF.to_comp.comp hqh hb1) (hgetF.to_comp.comp hqh hb2))
          (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4))
            (Computable.option_map (hgetF.to_comp.comp hqh hbody)
              (Primrec.pred.to_comp.comp Computable.snd).to₂)
            (Computable.const none)))))
  refine Computable.nat_strong_rec (freeSyntaxMinBoundAux isFunc isRel)
    (Computable.option_some.comp (htStep.pair hfStep)).to₂ fun n c ↦ ?_
  conv_rhs => rw [freeSyntaxMinBoundAux]
  simp only [Bool.cond_decide, List.length_map, List.length_range, Nat.pred_eq_sub_one,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rcases h : c.unpair.1 with _ | _ | _ <;>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte,
        list_getElem?_range_map]
    · cases checkSymList isFunc c.unpair.2
      · rfl
      · simp only [Option.bind_some]
        exact optMaxFold_congr fun _ _ ↦ by split_ifs <;> rfl
  · rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte,
        list_getElem?_range_map] <;>
      try (split_ifs <;> rfl)
    · cases checkSymList isRel c.unpair.2
      · rfl
      · simp only [Option.bind_some]
        exact optMaxFold_congr fun _ _ ↦ by split_ifs <;> rfl

private lemma list_ofFn_encodeFreeTerm_eq {L : Language.{0, 0}} [ComputableLanguage L]
    {n k m : ℕ} {l : List ℕ} (hlen : l.length = m)
    (hterm : ∀ i : Fin m, ∃ t : L.Term (Fin n ⊕ Fin k), encodeTerm t = l[i.val]'(by omega)) :
    ∃ ts : Fin m → L.Term (Fin n ⊕ Fin k), (List.ofFn fun i ↦ encodeTerm (ts i)) = l := by
  choose ts hts using hterm
  exact ⟨ts, List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [hts ⟨i, by omega⟩]⟩

private lemma freeTermMinBound_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool} (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p) {n c m : ℕ}
    (h : (freeSyntaxMinBoundAux isFunc isRel n c).1 = some m) :
    ∀ k, m ≤ k → ∃ t : L.Term (Fin n ⊕ Fin k), encodeTerm t = c := by
  induction c using Nat.strong_induction_on generalizing m with
  | ind c ih =>
    rw [freeSyntaxMinBoundAux] at h; dsimp only at h
    rcases htag : c.unpair.1 with _ | _ | _
    · simp only [htag] at h
      by_cases heven : c.unpair.2 % 2 = 0
      · simp only [heven, ↓reduceIte] at h
        by_cases hlt : c.unpair.2 / 2 < n
        · intro k _; refine ⟨Term.var (.inl ⟨c.unpair.2 / 2, hlt⟩), ?_⟩
          rw [encodeTerm_var, varCode_def, encode_sum_inl]
          rw [show 2 * (c.unpair.2 / 2) = c.unpair.2 by omega, ← htag, Nat.pair_unpair]
        · simp [hlt] at h
      · simp only [heven, ↓reduceIte, Option.some.injEq] at h; subst h; intro k hmk
        refine ⟨Term.var (.inr ⟨c.unpair.2 / 2, by omega⟩), ?_⟩
        rw [encodeTerm_var, varCode_def, encode_sum_inr]
        rw [show 2 * (c.unpair.2 / 2) + 1 = c.unpair.2 by omega, ← htag, Nat.pair_unpair]
    · simp only [htag, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, hfold⟩ := h; rw [checkSymList_eq_some_iff, hisFunc, funcRange_iff] at hl
      obtain ⟨⟨fn, hfn⟩, hl_eq, hlen⟩ := hl
      have hce : c = funcCode c.unpair.2.unpair.1 (ComputableLanguage.encodeFunc fn)
          (Encodable.encode l) := by
        rw [funcCode_def, hfn, hl_eq, Denumerable.encode_ofNat]
        simp only [Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      intro k hmk; have hall := optMaxFold_sound _ l m hfold
      obtain ⟨ts, hts⟩ := list_ofFn_encodeFreeTerm_eq (L := L) (n := n) (k := k) hlen fun i ↦ by
        have hmem : l[i.val]'(by omega) ∈ l := List.getElem_mem _
        have hlt : l[i.val]'(by omega) < c := lt_of_lt_of_eq (lt_funcCode_of_mem hmem) hce.symm
        obtain ⟨mx, hmx, hfx⟩ := hall _ hmem; simp only [hlt, ↓reduceDIte] at hfx
        exact ih _ hlt hfx k (le_trans hmx hmk)
      exact ⟨Term.func fn ts, by rw [encodeTerm_func, hts, ← hce]⟩
    · simp [htag] at h

private lemma freeTermMinBound_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool} (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p)
    {n k : ℕ} (t : L.Term (Fin n ⊕ Fin k)) :
    ∃ m ≤ k, (freeSyntaxMinBoundAux isFunc isRel n (encodeTerm t)).1 = some m := by
  induction t with
  | var x =>
    rcases x with j | i
    · refine ⟨0, Nat.zero_le k, ?_⟩
      rw [freeSyntaxMinBoundAux, encodeTerm_var, varCode_def, Nat.unpair_pair, encode_sum_inl]
      simp [show (2 * j.val) % 2 = 0 by omega, show (2 * j.val) / 2 = j.val by omega, j.isLt]
    · refine ⟨i.val + 1, i.isLt, ?_⟩
      rw [freeSyntaxMinBoundAux, encodeTerm_var, varCode_def, Nat.unpair_pair, encode_sum_inr]
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      simp [hdiv]
  | @func m' fn ts ih =>
    have hfr : isFunc (m', ComputableLanguage.encodeFunc fn) = true := (hisFunc _).2 ⟨fn, rfl⟩
    let l := List.ofFn fun i ↦ encodeTerm (ts i)
    obtain ⟨m, hmk, hm⟩ := exists_optMaxFold_le
      (fun x ↦ if _ : x < funcCode m' (ComputableLanguage.encodeFunc fn) (Encodable.encode l)
        then (freeSyntaxMinBoundAux isFunc isRel n x).1 else none) l k fun x hx ↦ by
      have hlt := lt_funcCode_of_mem (n := m') (f := ComputableLanguage.encodeFunc fn) hx
      rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
      obtain ⟨mi, hmi, hti⟩ := ih i; exact ⟨mi, hmi, by simp [hlt, hti]⟩
    refine ⟨m, hmk, ?_⟩; rw [freeSyntaxMinBoundAux]
    simp only [encodeTerm_func, funcCode_def, checkSymList, Nat.unpair_pair, hfr,
      Denumerable.ofNat_encode, List.length_ofFn, decide_true, Bool.and_true, ↓reduceIte,
      Option.bind_some]; exact hm

private lemma freeFormulaMinBound_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool}
    (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p)
    (hisRel : ∀ p, isRel p = true ↔ relRange L p) {n c m : ℕ}
    (h : (freeSyntaxMinBoundAux isFunc isRel n c).2 = some m) :
    ∀ k, m ≤ k → ∃ φ : L.BoundedFormula (Fin n) k, encodeBoundedFormula φ = c := by
  induction c using Nat.strong_induction_on generalizing m with
  | ind c ih =>
    rw [freeSyntaxMinBoundAux] at h; dsimp only at h
    rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
    · simp only [htag] at h
      by_cases hb0 : c.unpair.2 = 0
      · have h0 : Nat.pair 0 0 = c := by rw [← Nat.pair_unpair c, htag, hb0]
        exact fun _ _ ↦ ⟨BoundedFormula.falsum, by
          rw [encodeBoundedFormula_falsum, falsumCode_def, h0]⟩
      · simp [hb0] at h
    · simp only [htag] at h
      have hce : c = equalCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        rw [equalCode_def, Nat.pair_unpair]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt₁ := lt_of_lt_of_eq (lt_equalCode_left _ _) hce.symm
      have hlt₂ := lt_of_lt_of_eq (lt_equalCode_right _ _) hce.symm
      simp only [hlt₁, hlt₂, ↓reduceDIte, optMax_eq_some_iff] at h
      obtain ⟨m₁, m₂, ht₁, ht₂, rfl⟩ := h; intro k hmk
      obtain ⟨t₁, ht₁'⟩ := freeTermMinBound_sound hisFunc ht₁ k (le_trans (le_max_left _ _) hmk)
      obtain ⟨t₂, ht₂'⟩ := freeTermMinBound_sound hisFunc ht₂ k (le_trans (le_max_right _ _) hmk)
      exact ⟨BoundedFormula.equal t₁ t₂,
        by simp only [encodeBoundedFormula_equal, ht₁', ht₂', ← hce]⟩
    · simp only [htag, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, hfold⟩ := h; rw [checkSymList_eq_some_iff, hisRel, relRange_iff] at hl
      obtain ⟨⟨R, hR⟩, hl_eq, hlen⟩ := hl
      have hce : c = relCode c.unpair.2.unpair.1 (ComputableLanguage.encodeRel R)
          (Encodable.encode l) := by
        rw [relCode_def, hR, hl_eq, Denumerable.encode_ofNat]
        simp only [Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      intro k hmk; have hall := optMaxFold_sound _ l m hfold
      obtain ⟨ts, hts⟩ := list_ofFn_encodeFreeTerm_eq (L := L) (n := n) (k := k) hlen fun i ↦ by
        have hmem : l[i.val]'(by omega) ∈ l := List.getElem_mem _
        have hlt : l[i.val]'(by omega) < c := lt_of_lt_of_eq (lt_relCode_of_mem hmem) hce.symm
        obtain ⟨mx, hmx, hfx⟩ := hall _ hmem; simp only [hlt, ↓reduceDIte] at hfx
        exact freeTermMinBound_sound hisFunc hfx k (le_trans hmx hmk)
      exact ⟨BoundedFormula.rel R ts, by rw [encodeBoundedFormula_rel, hts, ← hce]⟩
    · simp only [htag] at h
      have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        rw [impCode_def, Nat.pair_unpair]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt₁ := lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm
      have hlt₂ := lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm
      simp only [hlt₁, hlt₂, ↓reduceDIte, optMax_eq_some_iff] at h
      obtain ⟨m₁, m₂, hf₁, hf₂, rfl⟩ := h; intro k hmk
      obtain ⟨φ₁, hφ₁⟩ := ih _ hlt₁ hf₁ k (le_trans (le_max_left _ _) hmk)
      obtain ⟨φ₂, hφ₂⟩ := ih _ hlt₂ hf₂ k (le_trans (le_max_right _ _) hmk)
      exact ⟨φ₁.imp φ₂, by simp only [encodeBoundedFormula_imp, hφ₁, hφ₂, ← hce]⟩
    · simp only [htag] at h
      have hce : c = allCode c.unpair.2 := by
        rw [allCode_def]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt := lt_of_lt_of_eq (lt_allCode _) hce.symm
      simp only [hlt, ↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨m₁, hm₁, rfl⟩ := h; intro k hmk
      obtain ⟨φ, hφ⟩ := ih _ hlt hm₁ (k + 1) (Nat.sub_le_iff_le_add.mp hmk)
      exact ⟨φ.all, by simp only [encodeBoundedFormula_all, hφ, ← hce]⟩
    · simp [htag] at h

private lemma freeFormulaMinBound_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool}
    (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p)
    (hisRel : ∀ p, isRel p = true ↔ relRange L p) {n k : ℕ} (φ : L.BoundedFormula (Fin n) k) :
    ∃ m ≤ k, (freeSyntaxMinBoundAux isFunc isRel n (encodeBoundedFormula φ)).2 = some m := by
  induction φ with
  | falsum =>
    exact ⟨0, Nat.zero_le _, by
      rw [freeSyntaxMinBoundAux, encodeBoundedFormula_falsum, falsumCode_def]; simp⟩
  | equal t₁ t₂ =>
    obtain ⟨m₁, hm₁, ht₁⟩ := freeTermMinBound_complete (isRel := isRel) hisFunc t₁
    obtain ⟨m₂, hm₂, ht₂⟩ := freeTermMinBound_complete (isRel := isRel) hisFunc t₂
    refine ⟨max m₁ m₂, max_le hm₁ hm₂, ?_⟩
    have hlt₁ : encodeTerm t₁ < equalCode (encodeTerm t₁) (encodeTerm t₂) := lt_equalCode_left _ _
    have hlt₂ : encodeTerm t₂ < equalCode (encodeTerm t₁) (encodeTerm t₂) := lt_equalCode_right _ _
    rw [equalCode_def] at hlt₁ hlt₂
    rw [freeSyntaxMinBoundAux, encodeBoundedFormula_equal, equalCode_def]
    simp [hlt₁, hlt₂, ht₁, ht₂, optMax]
  | @rel k' m' R ts =>
    have hrr : isRel (m', ComputableLanguage.encodeRel R) = true := (hisRel _).2 ⟨R, rfl⟩
    let l := List.ofFn fun i ↦ encodeTerm (ts i)
    obtain ⟨m, hmk, hm⟩ := exists_optMaxFold_le
      (fun x ↦ if _ : x < relCode m' (ComputableLanguage.encodeRel R) (Encodable.encode l)
        then (freeSyntaxMinBoundAux isFunc isRel n x).1 else none) l k' fun x hx ↦ by
      have hlt := lt_relCode_of_mem (n := m') (r := ComputableLanguage.encodeRel R) hx
      rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
      obtain ⟨mi, hmi, hti⟩ := freeTermMinBound_complete (isRel := isRel) hisFunc (ts i)
      exact ⟨mi, hmi, by simp [hlt, hti]⟩
    refine ⟨m, hmk, ?_⟩; rw [freeSyntaxMinBoundAux]
    simp only [encodeBoundedFormula_rel, relCode_def, checkSymList, Nat.unpair_pair, hrr,
      Denumerable.ofNat_encode, List.length_ofFn, decide_true, Bool.and_true, ↓reduceIte,
      Option.bind_some]; exact hm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, hf₁⟩ := ih₁; obtain ⟨m₂, hm₂, hf₂⟩ := ih₂
    refine ⟨max m₁ m₂, max_le hm₁ hm₂, ?_⟩
    have hlt₁ : encodeBoundedFormula φ₁ <
        impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have hlt₂ : encodeBoundedFormula φ₂ <
        impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    rw [impCode_def] at hlt₁ hlt₂
    rw [freeSyntaxMinBoundAux, encodeBoundedFormula_imp, impCode_def]
    simp [hlt₁, hlt₂, hf₁, hf₂, optMax]
  | all φ ih =>
    obtain ⟨m₁, hm₁, hf₁⟩ := ih
    refine ⟨m₁ - 1, Nat.sub_le_iff_le_add.mpr hm₁, ?_⟩
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    rw [allCode_def] at hlt
    rw [freeSyntaxMinBoundAux, encodeBoundedFormula_all, allCode_def]
    simp [hlt, hf₁]

private lemma computablePred_optLeTriple {f : ℕ × ℕ → Option ℕ} (hf : Computable f) :
    ComputablePred fun p : ℕ × ℕ × ℕ ↦ ∃ m, f (p.1, p.2.2) = some m ∧ m ≤ p.2.1 := by
  have hdec : Computable fun p : ℕ × ℕ × ℕ ↦
      ((f (p.1, p.2.2)).map fun m ↦ decide (m ≤ p.2.1)).getD false :=
    Computable.option_getD
      (Computable.option_map (hf.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))
        (Primrec.nat_le.decide.to_comp.comp Computable.snd
          (Computable.fst.comp (Computable.snd.comp Computable.fst))).to₂)
      (Computable.const false)
  refine (Computable.computablePred (p := fun p : ℕ × ℕ × ℕ ↦
      (((f (p.1, p.2.2)).map fun m ↦ decide (m ≤ p.2.1)).getD false) = true)
    (hdec.of_eq fun _ ↦ by simp)).of_eq fun ⟨_, _, _⟩ ↦ by cases f _ <;> simp

/-- Predicate asserting that `c` is the Gödel code of a valid `L`-term with at most `n` free
variables and `k` bound variables (`L.Term (Fin n ⊕ Fin k)`). -/
def isFreeTermCode (L : Language.{0, 0}) [ComputableLanguage L] (n k c : ℕ) : Prop :=
  ∃ t : L.Term (Fin n ⊕ Fin k), encodeTerm t = c

/-- Definitional unfolding of `FirstOrder.Language.isFreeTermCode`. -/
theorem isFreeTermCode_def (L : Language.{0, 0}) [ComputableLanguage L] (n k c : ℕ) :
    isFreeTermCode L n k c = (∃ t : L.Term (Fin n ⊕ Fin k), encodeTerm t = c) := rfl

@[simp, grind =]
theorem isFreeTermCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (n k c : ℕ) :
    isFreeTermCode L n k c ↔ ∃ t : L.Term (Fin n ⊕ Fin k), encodeTerm t = c := Iff.rfl

/-- Syntactic validity of open `L`-terms is computable in `(n, k, c)`. -/
theorem computablePred_isFreeTermCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ × ℕ ↦ isFreeTermCode L p.1 p.2.1 p.2.2 := by
  classical
  have hisFunc : ∀ p, decide (funcRange L p) = true ↔ funcRange L p := fun _ ↦ decide_eq_true_iff
  refine (computablePred_optLeTriple
    (Computable.fst.comp ((computable_freeSyntaxMinBoundAux
      (computablePred_funcRange L).decide (computablePred_relRange L).decide).comp
      Computable.fst Computable.snd))).of_eq fun ⟨n, k, c⟩ ↦
    ⟨fun ⟨_, hm, hmk⟩ ↦ freeTermMinBound_sound hisFunc hm k hmk,
      fun ⟨t, h⟩ ↦ h ▸ let ⟨m, hmk, hm⟩ := freeTermMinBound_complete hisFunc t; ⟨m, hm, hmk⟩⟩

/-- Predicate asserting that `c` is the Gödel code of a valid bounded `L`-formula with at most
`n` free variables and `k` bound variables (`L.BoundedFormula (Fin n) k`). -/
def isFreeBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] (n k c : ℕ) : Prop :=
  ∃ φ : L.BoundedFormula (Fin n) k, encodeBoundedFormula φ = c

/-- Definitional unfolding of `FirstOrder.Language.isFreeBoundedFormulaCode`. -/
theorem isFreeBoundedFormulaCode_def (L : Language.{0, 0}) [ComputableLanguage L] (n k c : ℕ) :
    isFreeBoundedFormulaCode L n k c =
      (∃ φ : L.BoundedFormula (Fin n) k, encodeBoundedFormula φ = c) := rfl

@[simp, grind =]
theorem isFreeBoundedFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (n k c : ℕ) :
    isFreeBoundedFormulaCode L n k c ↔
      ∃ φ : L.BoundedFormula (Fin n) k, encodeBoundedFormula φ = c := Iff.rfl

/-- Syntactic validity of open bounded `L`-formulas is computable in `(n, k, c)`. -/
theorem computablePred_isFreeBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ × ℕ ↦ isFreeBoundedFormulaCode L p.1 p.2.1 p.2.2 := by
  classical
  have hisFunc : ∀ p, decide (funcRange L p) = true ↔ funcRange L p := fun _ ↦ decide_eq_true_iff
  have hisRel : ∀ p, decide (relRange L p) = true ↔ relRange L p := fun _ ↦ decide_eq_true_iff
  refine (computablePred_optLeTriple
    (Computable.snd.comp ((computable_freeSyntaxMinBoundAux
      (computablePred_funcRange L).decide (computablePred_relRange L).decide).comp
      Computable.fst Computable.snd))).of_eq fun ⟨n, k, c⟩ ↦
    ⟨fun ⟨_, hm, hmk⟩ ↦ freeFormulaMinBound_sound hisFunc hisRel hm k hmk,
      fun ⟨φ, h⟩ ↦ h ▸ let ⟨m, hmk, hm⟩ := freeFormulaMinBound_complete hisFunc hisRel φ;
        ⟨m, hm, hmk⟩⟩

/-- Predicate asserting that `c` is the Gödel code of a valid open `L`-formula in `n` free
variables (`L.Formula (Fin n)`). -/
def isFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] (n c : ℕ) : Prop :=
  ∃ φ : L.Formula (Fin n), encodeFormula φ = c

/-- Definitional unfolding of `FirstOrder.Language.isFormulaCode`. -/
theorem isFormulaCode_def (L : Language.{0, 0}) [ComputableLanguage L] (n c : ℕ) :
    isFormulaCode L n c = (∃ φ : L.Formula (Fin n), encodeFormula φ = c) := rfl

@[simp, grind =]
theorem isFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (n c : ℕ) :
    isFormulaCode L n c ↔ ∃ φ : L.Formula (Fin n), encodeFormula φ = c := Iff.rfl

/-- Syntactic validity of open `L`-formulas is computable in `(n, c)`. -/
theorem computablePred_isFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isFormulaCode L p.1 p.2 := by
  classical
  have hcomp : Computable fun p : ℕ × ℕ ↦ (p.1, 0, p.2) :=
    Computable.fst.pair ((Computable.const 0).pair Computable.snd)
  exact (Computable.computablePred
    ((computablePred_isFreeBoundedFormulaCode L).decide.comp hcomp)).of_eq fun ⟨n, c⟩ ↦ by
    simp only [isFormulaCode_iff, encodeFormula_def, isFreeBoundedFormulaCode_iff]

end FreeSyntaxValidity

/-! ### 2. Canonical Total Formula Decoder -/

section FormulaDecoding

/-- Total decoder `ℕ → Σ n : ℕ, L.Formula (Fin n)` unpacking `(n, fc) := c.unpair` and
returning `φ` when `fc` encodes `φ : L.Formula (Fin n)` (and `⊥` otherwise). -/
noncomputable def ComputableLanguage.decodeFormula (L : Language.{0, 0}) [ComputableLanguage L]
    (c : ℕ) : Σ n : ℕ, L.Formula (Fin n) :=
  ⟨c.unpair.1, @dite _ (isFormulaCode L c.unpair.1 c.unpair.2) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ ⊥)⟩

/-- The arity returned by `ComputableLanguage.decodeFormula L c` is `c.unpair.1`. -/
@[simp, grind =]
theorem ComputableLanguage.decodeFormula_fst (L : Language.{0, 0}) [ComputableLanguage L]
    (c : ℕ) : (ComputableLanguage.decodeFormula L c).1 = c.unpair.1 := rfl

/-- The Gödel code of `⊥ : L.Formula (Fin n)` is `falsumCode`. -/
@[simp, grind =]
theorem encodeFormula_bot {L : Language.{0, 0}} [ComputableLanguage L] (n : ℕ) :
    encodeFormula (⊥ : L.Formula (Fin n)) = falsumCode := by
  rw [encodeFormula_def, encodeBoundedFormula_bot]

/-- On any valid paired code `c`, `ComputableLanguage.decodeFormula L c` inverts
`encodeFormula`. -/
theorem ComputableLanguage.encodeFormula_decodeFormula_of_isFormulaCode
    {L : Language.{0, 0}} [ComputableLanguage L] {c : ℕ}
    (h : isFormulaCode L c.unpair.1 c.unpair.2) :
    encodeFormula (ComputableLanguage.decodeFormula L c).2 = c.unpair.2 := by
  change encodeFormula (@dite _ (isFormulaCode L c.unpair.1 c.unpair.2) (Classical.propDecidable _)
    (fun h' ↦ Classical.choose h') (fun _ ↦ ⊥)) = c.unpair.2
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- On an invalid paired code `c`, `ComputableLanguage.decodeFormula L c` falls back to
`⟨c.unpair.1, ⊥⟩`. -/
theorem ComputableLanguage.decodeFormula_of_not_isFormulaCode
    {L : Language.{0, 0}} [ComputableLanguage L] {c : ℕ}
    (h : ¬ isFormulaCode L c.unpair.1 c.unpair.2) :
    ComputableLanguage.decodeFormula L c = ⟨c.unpair.1, ⊥⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change @dite _ (isFormulaCode L c.unpair.1 c.unpair.2) (Classical.propDecidable _)
    (fun h' ↦ Classical.choose h') (fun _ ↦ ⊥) = ⊥
  exact dite_eq_right h

/-- Explicit conditional formula for `encodeFormula (ComputableLanguage.decodeFormula L c).2`. -/
theorem ComputableLanguage.encodeFormula_decodeFormula_eq
    (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) :
    encodeFormula (ComputableLanguage.decodeFormula L c).2 =
      @ite _ (isFormulaCode L c.unpair.1 c.unpair.2) (Classical.propDecidable _)
        c.unpair.2 falsumCode := by
  by_cases h : isFormulaCode L c.unpair.1 c.unpair.2
  · rw [ComputableLanguage.encodeFormula_decodeFormula_of_isFormulaCode h, ite_eq_left h]
  · rw [ComputableLanguage.decodeFormula_of_not_isFormulaCode h, encodeFormula_bot,
      ite_eq_right h]

/-- The map `c ↦ encodeFormula (ComputableLanguage.decodeFormula L c).2` is computable. -/
theorem ComputableLanguage.computable_encodeFormula_decodeFormula
    (L : Language.{0, 0}) [ComputableLanguage L] :
    Computable (fun c : ℕ ↦ encodeFormula (ComputableLanguage.decodeFormula L c).2) := by
  classical
  have hvalid : Computable fun c : ℕ ↦ decide (isFormulaCode L c.unpair.1 c.unpair.2) :=
    ((computablePred_isFormulaCode L).decide.comp Computable.unpair).of_eq fun _ ↦ rfl
  refine (Computable.cond hvalid (Computable.snd.comp Computable.unpair)
    (Computable.const falsumCode)).of_eq fun c ↦ ?_
  rw [ComputableLanguage.encodeFormula_decodeFormula_eq]
  by_cases h : isFormulaCode L c.unpair.1 c.unpair.2
  · rw [ite_eq_left h, decide_eq_true h, Bool.cond_true]
  · rw [ite_eq_right h, decide_eq_false h, Bool.cond_false]

private lemma heq_of_encodeFormula_eq {L : Language.{0, 0}} [ComputableLanguage L]
    {m n : ℕ} (h : m = n) {ψ : L.Formula (Fin m)} {φ : L.Formula (Fin n)}
    (hc : encodeFormula ψ = encodeFormula φ) : HEq ψ φ := by
  subst h; exact heq_of_eq (encodeFormula_injective hc)

/-- `ComputableLanguage.decodeFormula L` acts as a left inverse to `(n, φ) ↦ Nat.pair n
(encodeFormula φ)`. -/
@[simp, grind =]
theorem ComputableLanguage.decodeFormula_pair_encodeFormula
    {L : Language.{0, 0}} [ComputableLanguage L] {n : ℕ} (φ : L.Formula (Fin n)) :
    ComputableLanguage.decodeFormula L (Nat.pair n (encodeFormula φ)) = ⟨n, φ⟩ := by
  have hu : (Nat.pair n (encodeFormula φ)).unpair = (n, encodeFormula φ) := Nat.unpair_pair _ _
  have hcode : isFormulaCode L (Nat.pair n (encodeFormula φ)).unpair.1
      (Nat.pair n (encodeFormula φ)).unpair.2 := by
    rw [hu]; exact ⟨φ, rfl⟩
  have hfst : (ComputableLanguage.decodeFormula L (Nat.pair n (encodeFormula φ))).1 = n := by
    rw [ComputableLanguage.decodeFormula_fst, hu]
  have hc : encodeFormula (ComputableLanguage.decodeFormula L (Nat.pair n (encodeFormula φ))).2 =
      encodeFormula φ := by
    rw [ComputableLanguage.encodeFormula_decodeFormula_of_isFormulaCode hcode, hu]
  exact Sigma.ext hfst (heq_of_encodeFormula_eq hfst hc)

/-- `ComputableLanguage.decodeFormula L` is surjective onto `Σ n : ℕ, L.Formula (Fin n)`. -/
theorem ComputableLanguage.decodeFormula_surjective (L : Language.{0, 0}) [ComputableLanguage L] :
    Function.Surjective (ComputableLanguage.decodeFormula L) := fun ⟨n, φ⟩ ↦
  ⟨Nat.pair n (encodeFormula φ), ComputableLanguage.decodeFormula_pair_encodeFormula φ⟩

end FormulaDecoding

/-! ### 3. Separation and Non-Vacuity Witnesses -/

section SeparationWitnesses

/-- Positive witness: `falsumCode` is a valid `n`-variable formula code in every computable
language. -/
theorem isFormulaCode_encodeFormula_bot (L : Language.{0, 0}) [ComputableLanguage L] (n : ℕ) :
    isFormulaCode L n falsumCode :=
  ⟨⊥, by rw [encodeFormula_def, encodeBoundedFormula_bot]⟩

/-- Positive boundary witness: the free-variable code `varCode 0` is a valid term code when
`n = 1`. -/
theorem isFreeTermCode_inl_varCode (L : Language.{0, 0}) [ComputableLanguage L] :
    isFreeTermCode L 1 0 (varCode 0) :=
  ⟨Term.var (.inl 0), by rw [encodeTerm_var, encode_sum_inl]; rfl⟩

/-- Negative boundary witness: `varCode 0` is not a valid term code when `n = 0` and `k = 0`. -/
theorem not_isFreeTermCode_var_zero (L : Language.{0, 0}) [ComputableLanguage L] :
    ¬ isFreeTermCode L 0 0 (varCode 0) := by
  rintro ⟨t, ht⟩
  cases t with
  | var x => exact x.elim Fin.elim0 Fin.elim0
  | func f ts =>
    rw [encodeTerm_func, funcCode_def, varCode_def] at ht
    simp at ht

/-- Negative syntactic-tag witness: codes with head tag `5` are never valid open `L`-formula
codes. -/
theorem not_isFormulaCode_invalid_tag (L : Language.{0, 0}) [ComputableLanguage L] (n x : ℕ) :
    ¬ isFormulaCode L n (Nat.pair 5 x) := by
  rintro ⟨φ, hφ⟩
  rw [encodeFormula_def] at hφ
  cases φ with
  | falsum => rw [encodeBoundedFormula_falsum, falsumCode_def] at hφ; simp at hφ
  | equal t₁ t₂ => rw [encodeBoundedFormula_equal, equalCode_def] at hφ; simp at hφ
  | rel R ts => rw [encodeBoundedFormula_rel, relCode_def] at hφ; simp at hφ
  | imp φ₁ φ₂ => rw [encodeBoundedFormula_imp, impCode_def] at hφ; simp at hφ
  | all φ₁ => rw [encodeBoundedFormula_all, allCode_def] at hφ; simp at hφ

end SeparationWitnesses

end FirstOrder.Language
