module

public import PaperLib.ModelTheory.Buchi.DecidabilityExt
public import PaperLib.ModelTheory.Buchi.IntDefinability
public import PaperLib.ModelTheory.Buchi.IntTranslation

/-!
# Effective Translation and Decidability of Integer Büchi Arithmetic

Internalizes the difference-pair translation `intToBuchiFormula` as a total primitive-recursive
(and computable) Gödel-code translator `translateIntBuchiCode`, proves exact agreement with
`Language.encodeTerm` and `Language.encodeBoundedFormula`, and deduces Büchi–Bruyère decidability
of `intBuchiTheory p` (`intBuchiTheory_isDecidable`) together with computability of arbitrary
computably indexed sentence families (`computablePred_realize_intBuchi_of_computable`) and
concrete witnesses under standard Lean axioms.

## Main declarations

- `FirstOrder.Buchi.translateIntBuchiCode`, `FirstOrder.Buchi.primrec_translateIntBuchiCode`,
  `FirstOrder.Buchi.computable_translateIntBuchiCode`: primitive-recursive simultaneous Gödel-code
  translator `(tCode, fCode)` over `Nat.pair (k + c) c`.
- `FirstOrder.Buchi.translateIntBuchiCode_encodeTerm`,
  `FirstOrder.Buchi.translateIntBuchiCode_encodeBoundedFormula`: exact Gödel-code correspondence
  for `intTermToBuchiGraph` and `intToBuchiFormula`.
- `FirstOrder.Buchi.intBuchiTheory_isDecidable`,
  `FirstOrder.Buchi.computablePred_realize_intBuchi_of_computable`: decidability of
  `intBuchiTheory p` and computably indexed `Language.intBuchi` sentence families for `2 ≤ p`.
- `FirstOrder.Buchi.mem_intBuchiTheory_two_total_order`,
  `FirstOrder.Buchi.mem_intBuchiTheory_two_exists_vp_four_neg`,
  `FirstOrder.Buchi.not_mem_intBuchiTheory_three_exists_vp_two`: positive and negative witnesses.
-/

public section

namespace FirstOrder.Buchi

open FirstOrder.Language BoundedFormula

/-! ### 1. Simultaneous Gödel-Code Translator `translateIntBuchiCode` -/

section EffectiveTranslation

private lemma add_le_pair (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at h

private lemma succ_lt_allCode (c : ℕ) : c + 1 < Language.allCode c := by
  have h := add_le_pair 4 c; rw [Language.allCode_def]; omega

private lemma pair_lt_pair_of_lt {m' c' m c : ℕ} (hm : m' < m) (hc' : c' ≤ m') (hc : c ≤ m) :
    Nat.pair m' c' < Nat.pair m c := by
  have h1 : ¬ m' < c' := by omega
  have h2 : ¬ m < c := by omega
  simp only [Nat.pair, h1, h2, ↓reduceIte]; nlinarith

private lemma pair_lt_add {k x y : ℕ} (h : x < y) :
    Nat.pair (k + x) x < Nat.pair (k + y) y :=
  pair_lt_pair_of_lt (Nat.add_lt_add_left h k) (Nat.le_add_left x k) (Nat.le_add_left y k)

private lemma list_getElem?_range_map {α : Type*} (f : ℕ → α) (c x : ℕ) :
    ((List.range c).map f)[x]? = if x < c then some (f x) else none := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega)]

private lemma primrec_encList2 {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec fun x ↦ Encodable.encode [a x, b x] :=
  Primrec.encode.comp (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.const [])))

private def bVarCode (i : ℕ) : ℕ := Language.varCode (2 * i + 1)

private def bAddCode (x y : ℕ) : ℕ := Language.funcCode 2 2 (Encodable.encode [x, y])

private def bVpCode (x : ℕ) : ℕ := Language.funcCode 1 3 (Encodable.encode [x])

private def bLeCode (k x y : ℕ) : ℕ :=
  Language.exCode (Language.equalCode (bAddCode x (bVarCode k)) y)

private lemma primrec_bVarCode : Primrec bVarCode :=
  Language.primrec_varCode.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private lemma primrec₂_bAddCode : Primrec₂ bAddCode :=
  (Language.primrec_funcCode.comp (((Primrec.const 2).pair (Primrec.const 2)).pair
    (primrec_encList2 Primrec.fst Primrec.snd))).to₂

private lemma primrec_bVpCode : Primrec bVpCode :=
  Language.primrec_funcCode.comp (((Primrec.const 1).pair (Primrec.const 3)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

private lemma primrec_bLeCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ bLeCode p.1.1 p.1.2 p.2 :=
  Language.primrec_exCode.comp (Language.primrec₂_equalCode.comp
    (primrec₂_bAddCode.comp (Primrec.snd.comp Primrec.fst)
      (primrec_bVarCode.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)

private def trVpCode (k g₀ : ℕ) : ℕ :=
  let a := bVarCode (2 * k); let b := bVarCode (2 * k + 1)
  let d := bVarCode (2 * k + 2); let a₀ := bVarCode (2 * k + 3); let b₀ := bVarCode (2 * k + 4)
  Language.exCode (Language.exCode (Language.exCode (Language.andCode (Language.andCode
    (liftAtCode 3 (2 * k) g₀) (Language.orCode (Language.equalCode a₀ (bAddCode b₀ d))
      (Language.equalCode b₀ (bAddCode a₀ d)))) (Language.equalCode a (bAddCode b (bVpCode d))))))

private def trAddCode (k g₀ g₁ : ℕ) : ℕ :=
  let a := bVarCode (2 * k); let b := bVarCode (2 * k + 1)
  let a₀ := bVarCode (2 * k + 2); let b₀ := bVarCode (2 * k + 3)
  let a₁ := bVarCode (2 * k + 4); let b₁ := bVarCode (2 * k + 5)
  Language.exCode (Language.exCode (Language.exCode (Language.exCode (Language.andCode
    (Language.andCode (liftAtCode 2 (2 * k + 4) (liftAtCode 2 (2 * k) g₀))
      (liftAtCode 4 (2 * k) g₁))
    (Language.equalCode (bAddCode (bAddCode a b₀) b₁) (bAddCode (bAddCode a₀ a₁) b))))))

private def trEqCode (k g₁ g₂ : ℕ) : ℕ :=
  let a₁ := bVarCode (2 * k); let b₁ := bVarCode (2 * k + 1)
  let a₂ := bVarCode (2 * k + 2); let b₂ := bVarCode (2 * k + 3)
  Language.exCode (Language.exCode (Language.exCode (Language.exCode (Language.andCode
    (Language.andCode (liftAtCode 2 (2 * k + 2) g₁) (liftAtCode 2 (2 * k) g₂))
    (Language.equalCode (bAddCode a₁ b₂) (bAddCode a₂ b₁))))))

private def trGeCode (k g₁ g₂ : ℕ) : ℕ :=
  let a₁ := bVarCode (2 * k); let b₁ := bVarCode (2 * k + 1)
  let a₂ := bVarCode (2 * k + 2); let b₂ := bVarCode (2 * k + 3)
  Language.exCode (Language.exCode (Language.exCode (Language.exCode (Language.andCode
    (Language.andCode (liftAtCode 2 (2 * k + 2) g₁) (liftAtCode 2 (2 * k) g₂))
    (bLeCode (2 * k + 4) (bAddCode a₂ b₁) (bAddCode a₁ b₂))))))

private lemma primrec_bVar2d {α : Type*} [Primcodable α] {k : α → ℕ} (hk : Primrec k) (d : ℕ) :
    Primrec fun x ↦ bVarCode (2 * k x + d) :=
  primrec_bVarCode.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)
    (Primrec.const d))

private lemma primrec_lift2k {α : Type*} [Primcodable α] (n' : ℕ) {k g : α → ℕ} (d : ℕ)
    (hk : Primrec k) (hg : Primrec g) : Primrec fun x ↦ liftAtCode n' (2 * k x + d) (g x) :=
  primrec_liftAtCode.comp (((Primrec.const n').pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const d))).pair hg)

private lemma primrec₂_trVpCode : Primrec₂ trVpCode := by
  have bv := primrec_bVar2d (Primrec.fst : Primrec fun p : ℕ × ℕ ↦ p.1)
  have hg₀' := primrec_lift2k 3 0 (Primrec.fst : Primrec fun p : ℕ × ℕ ↦ p.1) Primrec.snd
  have hdiff := Language.primrec₂_orCode.comp
    (Language.primrec₂_equalCode.comp (bv 3) (primrec₂_bAddCode.comp (bv 4) (bv 2)))
    (Language.primrec₂_equalCode.comp (bv 4) (primrec₂_bAddCode.comp (bv 3) (bv 2)))
  have hvp := Language.primrec₂_equalCode.comp (bv 0)
    (primrec₂_bAddCode.comp (bv 1) (primrec_bVpCode.comp (bv 2)))
  exact (Language.primrec_exCode.comp (Language.primrec_exCode.comp
    (Language.primrec_exCode.comp
      (Language.primrec₂_andCode.comp (Language.primrec₂_andCode.comp hg₀' hdiff) hvp)))).to₂

private lemma primrec_trAddCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ trAddCode p.1.1 p.1.2 p.2 := by
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have bv := primrec_bVar2d hk
  have hg₀' := primrec_lift2k 2 4 hk (primrec_lift2k 2 0 hk (Primrec.snd.comp Primrec.fst))
  have hg₁' := primrec_lift2k 4 0 hk Primrec.snd
  have hadd := Language.primrec₂_equalCode.comp
    (primrec₂_bAddCode.comp (primrec₂_bAddCode.comp (bv 0) (bv 3)) (bv 5))
    (primrec₂_bAddCode.comp (primrec₂_bAddCode.comp (bv 2) (bv 4)) (bv 1))
  exact Language.primrec_exCode.comp (Language.primrec_exCode.comp (Language.primrec_exCode.comp
    (Language.primrec_exCode.comp (Language.primrec₂_andCode.comp
      (Language.primrec₂_andCode.comp hg₀' hg₁') hadd))))

private lemma primrec_trEqCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ trEqCode p.1.1 p.1.2 p.2 := by
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have bv := primrec_bVar2d hk
  have hg₁' := primrec_lift2k 2 2 hk (Primrec.snd.comp Primrec.fst)
  have hg₂' := primrec_lift2k 2 0 hk Primrec.snd
  have heq := Language.primrec₂_equalCode.comp
    (primrec₂_bAddCode.comp (bv 0) (bv 3)) (primrec₂_bAddCode.comp (bv 2) (bv 1))
  exact Language.primrec_exCode.comp (Language.primrec_exCode.comp (Language.primrec_exCode.comp
    (Language.primrec_exCode.comp (Language.primrec₂_andCode.comp
      (Language.primrec₂_andCode.comp hg₁' hg₂') heq))))

private lemma primrec_trGeCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ trGeCode p.1.1 p.1.2 p.2 := by
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have bv := primrec_bVar2d hk
  have hg₁' := primrec_lift2k 2 2 hk (Primrec.snd.comp Primrec.fst)
  have hg₂' := primrec_lift2k 2 0 hk Primrec.snd
  have hle := primrec_bLeCode.comp (((Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const 4)).pair
      (primrec₂_bAddCode.comp (bv 2) (bv 1))).pair (primrec₂_bAddCode.comp (bv 0) (bv 3)))
  exact Language.primrec_exCode.comp (Language.primrec_exCode.comp (Language.primrec_exCode.comp
    (Language.primrec_exCode.comp (Language.primrec₂_andCode.comp
      (Language.primrec₂_andCode.comp hg₁' hg₂') hle))))

/-- Simultaneous Gödel-code translator `(tCode, fCode)` parameterized by `n = Nat.pair (k + c) c`,
computing the `Language.buchi` codes of `intTermToBuchiGraph` and `intToBuchiFormula`. -/
def translateIntBuchiCode (n : ℕ) : ℕ × ℕ :=
  let m := n.unpair.1; let c := n.unpair.2
  if c ≤ m then
    let k := m - c; let tag := c.unpair.1; let body := c.unpair.2
    let tVal : ℕ :=
      if tag = 0 then
        if body % 2 = 1 then let i := body / 2
          Language.equalCode (bAddCode (bVarCode (2 * k)) (bVarCode (2 * i + 1)))
            (bAddCode (bVarCode (2 * i)) (bVarCode (2 * k + 1)))
        else 0
      else if tag = 1 then
        let arity := body.unpair.1; let fcode := body.unpair.2.unpair.1
        let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
        if arity = 0 ∧ fcode = 0 ∧ args.length = 0 then
          Language.equalCode (bVarCode (2 * k)) (bVarCode (2 * k + 1))
        else if arity = 1 ∧ fcode = 2 ∧ args.length = 1 then
          let idx := Nat.pair (k + args.getD 0 0) (args.getD 0 0)
          trVpCode k (if _ : idx < n then (translateIntBuchiCode idx).1 else 0)
        else if arity = 2 ∧ fcode = 1 ∧ args.length = 2 then
          let c₀ := args.getD 0 0; let c₁ := args.getD 1 0
          let idx₀ := Nat.pair (k + c₀) c₀; let idx₁ := Nat.pair (k + c₁) c₁
          trAddCode k (if _ : idx₀ < n then (translateIntBuchiCode idx₀).1 else 0)
            (if _ : idx₁ < n then (translateIntBuchiCode idx₁).1 else 0)
        else 0
      else 0
    let fVal : ℕ :=
      if tag = 0 then if body = 0 then Language.falsumCode else 0
      else if tag = 1 then
        let c₁ := body.unpair.1; let c₂ := body.unpair.2
        let idx₁ := Nat.pair (k + c₁) c₁; let idx₂ := Nat.pair (k + c₂) c₂
        trEqCode k (if _ : idx₁ < n then (translateIntBuchiCode idx₁).1 else 0)
          (if _ : idx₂ < n then (translateIntBuchiCode idx₂).1 else 0)
      else if tag = 2 then
        let arity := body.unpair.1; let rcode := body.unpair.2.unpair.1
        let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
        if arity = 2 ∧ rcode = 0 ∧ args.length = 2 then
          let c₁ := args.getD 0 0; let c₂ := args.getD 1 0
          let idx₁ := Nat.pair (k + c₁) c₁; let idx₂ := Nat.pair (k + c₂) c₂
          trGeCode k (if _ : idx₁ < n then (translateIntBuchiCode idx₁).1 else 0)
            (if _ : idx₂ < n then (translateIntBuchiCode idx₂).1 else 0)
        else 0
      else if tag = 3 then
        let c₁ := body.unpair.1; let c₂ := body.unpair.2
        let idx₁ := Nat.pair (k + c₁) c₁; let idx₂ := Nat.pair (k + c₂) c₂
        Language.impCode (if _ : idx₁ < n then (translateIntBuchiCode idx₁).2 else 0)
          (if _ : idx₂ < n then (translateIntBuchiCode idx₂).2 else 0)
      else if tag = 4 then
        let idx := Nat.pair (k + 1 + body) body
        Language.allCode (Language.allCode
          (if _ : idx < n then (translateIntBuchiCode idx).2 else 0))
      else 0
    (tVal, fVal)
  else (0, 0)
termination_by n

private def trLookupFst (hist : List (ℕ × ℕ)) (k c : ℕ) : ℕ :=
  ((hist[Nat.pair (k + c) c]?).map Prod.fst).getD 0

private def trLookupSnd (hist : List (ℕ × ℕ)) (k c : ℕ) : ℕ :=
  ((hist[Nat.pair (k + c) c]?).map Prod.snd).getD 0

private lemma primrec_trLookupFst :
    Primrec fun x : (List (ℕ × ℕ) × ℕ) × ℕ ↦ trLookupFst x.1.1 x.1.2 x.2 :=
  Primrec.option_getD.comp (Primrec.option_map
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd))
    (Primrec.fst.comp Primrec.snd).to₂) (Primrec.const 0)

private lemma primrec_trLookupSnd :
    Primrec fun x : (List (ℕ × ℕ) × ℕ) × ℕ ↦ trLookupSnd x.1.1 x.1.2 x.2 :=
  Primrec.option_getD.comp (Primrec.option_map
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd))
    (Primrec.snd.comp Primrec.snd).to₂) (Primrec.const 0)

private lemma primrecPred_eq3 {α : Type*} [Primcodable α] {f₁ f₂ f₃ : α → ℕ}
    (h₁ : Primrec f₁) (m₁ : ℕ) (h₂ : Primrec f₂) (m₂ : ℕ) (h₃ : Primrec f₃) (m₃ : ℕ) :
    PrimrecPred fun a ↦ f₁ a = m₁ ∧ f₂ a = m₂ ∧ f₃ a = m₃ :=
  (Primrec.eq.comp h₁ (Primrec.const m₁)).and
    ((Primrec.eq.comp h₂ (Primrec.const m₂)).and (Primrec.eq.comp h₃ (Primrec.const m₃)))

private def trTermStep (hist : List (ℕ × ℕ)) : ℕ :=
  let m := hist.length.unpair.1; let c := hist.length.unpair.2
  if c ≤ m then
    let k := m - c; let tag := c.unpair.1; let body := c.unpair.2
    if tag = 0 then
      if body % 2 = 1 then let i := body / 2
        Language.equalCode (bAddCode (bVarCode (2 * k)) (bVarCode (2 * i + 1)))
          (bAddCode (bVarCode (2 * i)) (bVarCode (2 * k + 1)))
      else 0
    else if tag = 1 then
      let arity := body.unpair.1; let fcode := body.unpair.2.unpair.1
      let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
      if arity = 0 ∧ fcode = 0 ∧ args.length = 0 then
        Language.equalCode (bVarCode (2 * k)) (bVarCode (2 * k + 1))
      else if arity = 1 ∧ fcode = 2 ∧ args.length = 1 then
        trVpCode k (trLookupFst hist k (args.getD 0 0))
      else if arity = 2 ∧ fcode = 1 ∧ args.length = 2 then
        trAddCode k (trLookupFst hist k (args.getD 0 0))
          (trLookupFst hist k (args.getD 1 0))
      else 0
    else 0
  else 0

private lemma primrec_trTermStep : Primrec trTermStep := by
  have hn : Primrec (List.length : List (ℕ × ℕ) → ℕ) := Primrec.list_length
  have hm := Primrec.fst.comp (Primrec.unpair.comp hn)
  have hc := Primrec.snd.comp (Primrec.unpair.comp hn)
  have hk := Primrec.nat_sub.comp hm hc
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hi := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvar := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2))
      (Primrec.const 1))
    (Language.primrec₂_equalCode.comp (primrec₂_bAddCode.comp (primrec_bVar2d hk 0)
      (primrec_bVar2d hi 1)) (primrec₂_bAddCode.comp (primrec_bVar2d hi 0) (primrec_bVar2d hk 1)))
    (Primrec.const 0)
  have harity := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hfcode := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hargs := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hlen := Primrec.list_length.comp hargs
  have hc0 := (Primrec.list_getD (0 : ℕ)).comp hargs (Primrec.const 0)
  have hc1 := (Primrec.list_getD (0 : ℕ)).comp hargs (Primrec.const 1)
  have hg0 := primrec_trLookupFst.comp ((Primrec.id.pair hk).pair hc0)
  have hg1 := primrec_trLookupFst.comp ((Primrec.id.pair hk).pair hc1)
  have hzero := Language.primrec₂_equalCode.comp (primrec_bVar2d hk 0) (primrec_bVar2d hk 1)
  have hvp := primrec₂_trVpCode.comp hk hg0
  have hadd := primrec_trAddCode.comp ((hk.pair hg0).pair hg1)
  have happ := Primrec.ite (primrecPred_eq3 harity 0 hfcode 0 hlen 0) hzero
    (Primrec.ite (primrecPred_eq3 harity 1 hfcode 2 hlen 1) hvp
      (Primrec.ite (primrecPred_eq3 harity 2 hfcode 1 hlen 2) hadd (Primrec.const 0)))
  exact Primrec.ite (Primrec.nat_le.comp hc hm)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) happ (Primrec.const 0)))
    (Primrec.const 0)

private def trFormulaStep (hist : List (ℕ × ℕ)) : ℕ :=
  let m := hist.length.unpair.1; let c := hist.length.unpair.2
  if c ≤ m then
    let k := m - c; let tag := c.unpair.1; let body := c.unpair.2
    if tag = 0 then if body = 0 then Language.falsumCode else 0
    else if tag = 1 then
      trEqCode k (trLookupFst hist k body.unpair.1) (trLookupFst hist k body.unpair.2)
    else if tag = 2 then
      let arity := body.unpair.1; let rcode := body.unpair.2.unpair.1
      let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
      if arity = 2 ∧ rcode = 0 ∧ args.length = 2 then
        trGeCode k (trLookupFst hist k (args.getD 0 0)) (trLookupFst hist k (args.getD 1 0))
      else 0
    else if tag = 3 then
      Language.impCode (trLookupSnd hist k body.unpair.1) (trLookupSnd hist k body.unpair.2)
    else if tag = 4 then
      Language.allCode (Language.allCode (trLookupSnd hist (k + 1) body))
    else 0
  else 0

private lemma primrec_trFormulaStep : Primrec trFormulaStep := by
  have hn : Primrec (List.length : List (ℕ × ℕ) → ℕ) := Primrec.list_length
  have hm := Primrec.fst.comp (Primrec.unpair.comp hn)
  have hc := Primrec.snd.comp (Primrec.unpair.comp hn)
  have hk := Primrec.nat_sub.comp hm hc
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf0 := Primrec.ite (Primrec.eq.comp hbody (Primrec.const 0))
    (Primrec.const Language.falsumCode) (Primrec.const 0)
  have hf1 := primrec_trEqCode.comp ((hk.pair (primrec_trLookupFst.comp
    ((Primrec.id.pair hk).pair hb1))).pair
    (primrec_trLookupFst.comp ((Primrec.id.pair hk).pair hb2)))
  have hrcode := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hargs := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hlen := Primrec.list_length.comp hargs
  have hc0 := (Primrec.list_getD (0 : ℕ)).comp hargs (Primrec.const 0)
  have hc1 := (Primrec.list_getD (0 : ℕ)).comp hargs (Primrec.const 1)
  have hf2 := Primrec.ite (primrecPred_eq3 hb1 2 hrcode 0 hlen 2)
    (primrec_trGeCode.comp ((hk.pair (primrec_trLookupFst.comp
      ((Primrec.id.pair hk).pair hc0))).pair
      (primrec_trLookupFst.comp ((Primrec.id.pair hk).pair hc1)))) (Primrec.const 0)
  have hf3 := Language.primrec₂_impCode.comp
    (primrec_trLookupSnd.comp ((Primrec.id.pair hk).pair hb1))
    (primrec_trLookupSnd.comp ((Primrec.id.pair hk).pair hb2))
  have hf4 := Language.primrec_allCode.comp (Language.primrec_allCode.comp
    (primrec_trLookupSnd.comp ((Primrec.id.pair (Primrec.succ.comp hk)).pair hbody)))
  exact Primrec.ite (Primrec.nat_le.comp hc hm)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hf0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hf1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hf2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hf3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hf4 (Primrec.const 0))))))
    (Primrec.const 0)

/-- `translateIntBuchiCode` is primitive recursive. -/
theorem primrec_translateIntBuchiCode : Primrec translateIntBuchiCode := by
  have hstep : Primrec fun hist ↦ some (trTermStep hist, trFormulaStep hist) :=
    Primrec.option_some.comp (primrec_trTermStep.pair primrec_trFormulaStep)
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) n ↦ translateIntBuchiCode n)
      (hstep.comp Primrec.snd).to₂ fun _ n ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [translateIntBuchiCode]
  rw [Option.some.injEq]
  have hf (i : ℕ) : ((((List.range n).map translateIntBuchiCode)[i]?).map Prod.fst).getD 0 =
      if i < n then (translateIntBuchiCode i).1 else 0 := by
    rw [list_getElem?_range_map]; split_ifs <;> rfl
  have hs (i : ℕ) : ((((List.range n).map translateIntBuchiCode)[i]?).map Prod.snd).getD 0 =
      if i < n then (translateIntBuchiCode i).2 else 0 := by
    rw [list_getElem?_range_map]; split_ifs <;> rfl
  simp only [trTermStep, trFormulaStep, trLookupFst, trLookupSnd,
    List.length_map, List.length_range, hf, hs, dite_eq_ite]
  by_cases hcm : n.unpair.2 ≤ n.unpair.1 <;> simp only [hcm, ↓reduceIte]

/-- `translateIntBuchiCode` is computable. -/
theorem computable_translateIntBuchiCode : Computable translateIntBuchiCode :=
  primrec_translateIntBuchiCode.to_comp

private lemma encodeTerm_buchi_var {k : ℕ} (i : ℕ) (hi : i < k) :
    Language.encodeTerm (&(⟨i, hi⟩ : Fin k) : Language.buchi.Term (Empty ⊕ Fin k)) =
      bVarCode i := by
  simp only [Function.comp_apply, Language.encodeTerm_var, Language.varCode_def]; rfl

private lemma encodeTerm_buchi_add {k : ℕ} (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    Language.encodeTerm (t₁ + t₂) =
      bAddCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  change Language.encodeTerm (Term.func Buchi.addFunc ![t₁, t₂]) = _
  rw [Language.encodeTerm_func, Language.encodeFunc_buchi_add]; simp [bAddCode, List.ofFn_succ]

private lemma encodeTerm_buchi_vp {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    Language.encodeTerm (Buchi.vpTerm t) = bVpCode (Language.encodeTerm t) := by
  change Language.encodeTerm (Term.func Buchi.vpFunc ![t]) = _
  rw [Language.encodeTerm_func, Language.encodeFunc_buchi_vp]; simp [bVpCode, List.ofFn_succ]

private lemma encodeBoundedFormula_buchi_leFormula {k : ℕ}
    (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (Buchi.leFormula t₁ t₂) =
      bLeCode k (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [Buchi.leFormula_def, Language.encodeBoundedFormula_ex,
    Language.encodeBoundedFormula_bdEqual, encodeTerm_buchi_add,
    show (Fin.castSucc : Fin k → Fin (k + 1)) = Fin.castLE (Nat.le_succ k) from rfl,
    Language.encodeTerm_relabel_castLE (Nat.le_succ k),
    Language.encodeTerm_relabel_castLE (Nat.le_succ k)]
  simp only [bLeCode, bVarCode, Function.comp_apply, Language.encodeTerm_var, Language.varCode_def]
  rfl

/-- On `Nat.pair (k + Language.encodeTerm t) (Language.encodeTerm t)`, `translateIntBuchiCode`
returns `Language.encodeBoundedFormula (intTermToBuchiGraph t)` in its first component. -/
theorem translateIntBuchiCode_encodeTerm (k : ℕ)
    (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    (translateIntBuchiCode (Nat.pair (k + Language.encodeTerm t) (Language.encodeTerm t))).1 =
      Language.encodeBoundedFormula (intTermToBuchiGraph t) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · have hc : Language.encodeTerm (.var (.inr i) : Language.intBuchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 0 (2 * i.val + 1) := by rw [Language.encodeTerm_var, Language.varCode_def]; rfl
      rw [translateIntBuchiCode, hc]
      have hle : Nat.pair 0 (2 * i.val + 1) ≤ k + Nat.pair 0 (2 * i.val + 1) := by omega
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, hmod, hdiv,
        intTermToBuchiGraph_var, Language.encodeBoundedFormula_bdEqual, encodeTerm_buchi_add,
        encodeTerm_buchi_var]
  | func f ts ih =>
    cases f with
    | zero =>
      have hc : Language.encodeTerm (.func (IntBuchi.zeroFunc : Language.intBuchi.Functions 0) ts :
          Language.intBuchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 0 (Nat.pair 0 (Encodable.encode ([] : List ℕ)))) := by
        rw [Language.encodeTerm_func (f := (IntBuchi.zeroFunc : Language.intBuchi.Functions 0)),
          Language.funcCode_def, Language.encodeFunc_intBuchi_zero]; rfl
      rw [translateIntBuchiCode, hc]
      simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
        Denumerable.ofNat_encode, List.length_nil, and_self, intTermToBuchiGraph_zero,
        Language.encodeBoundedFormula_bdEqual, encodeTerm_buchi_var]
    | vp =>
      set c₀ := Language.encodeTerm (ts 0)
      have hc : Language.encodeTerm (.func (IntBuchi.vpFunc : Language.intBuchi.Functions 1) ts :
          Language.intBuchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 1 (Nat.pair 2 (Encodable.encode [c₀]))) := by
        rw [Language.encodeTerm_func (f := (IntBuchi.vpFunc : Language.intBuchi.Functions 1)),
          Language.funcCode_def, Language.encodeFunc_intBuchi_vp]
        simp [List.ofFn_succ, c₀]
      have hlt : Nat.pair (k + c₀) c₀ <
          Nat.pair (k + Language.encodeTerm (.func IntBuchi.vpFunc ts))
            (Language.encodeTerm (.func IntBuchi.vpFunc ts)) := by
        rw [hc]; exact pair_lt_add (Language.lt_funcCode_of_mem List.mem_cons_self)
      conv_lhs => rw [translateIntBuchiCode]
      rw [hc] at hlt ⊢
      simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
        Denumerable.ofNat_encode, List.length_cons, List.length_nil, Nat.zero_add, one_ne_zero,
        and_false, true_and, List.getD_cons_zero, hlt, ↓reduceDIte]
      rw [ih 0]
      simp only [intTermToBuchiGraph_vp, trVpCode, Language.encodeBoundedFormula_ex,
        Language.encodeBoundedFormula_inf, Language.encodeBoundedFormula_sup,
        Language.encodeBoundedFormula_bdEqual, encodeBoundedFormula_liftAt,
        encodeTerm_buchi_add, encodeTerm_buchi_vp, encodeTerm_buchi_var]
    | add =>
      set c₀ := Language.encodeTerm (ts 0); set c₁ := Language.encodeTerm (ts 1)
      have hc : Language.encodeTerm (.func (IntBuchi.addFunc : Language.intBuchi.Functions 2) ts :
          Language.intBuchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 2 (Nat.pair 1 (Encodable.encode [c₀, c₁]))) := by
        rw [Language.encodeTerm_func (f := (IntBuchi.addFunc : Language.intBuchi.Functions 2)),
          Language.funcCode_def, Language.encodeFunc_intBuchi_add]
        simp [List.ofFn_succ, c₀, c₁]
      have hlt₀ : Nat.pair (k + c₀) c₀ <
          Nat.pair (k + Language.encodeTerm (.func IntBuchi.addFunc ts))
            (Language.encodeTerm (.func IntBuchi.addFunc ts)) := by
        rw [hc]; exact pair_lt_add (Language.lt_funcCode_of_mem List.mem_cons_self)
      have hlt₁ : Nat.pair (k + c₁) c₁ <
          Nat.pair (k + Language.encodeTerm (.func IntBuchi.addFunc ts))
            (Language.encodeTerm (.func IntBuchi.addFunc ts)) := by
        rw [hc]
        exact pair_lt_add (Language.lt_funcCode_of_mem (List.mem_cons_of_mem c₀ List.mem_cons_self))
      conv_lhs => rw [translateIntBuchiCode]
      rw [hc] at hlt₀ hlt₁ ⊢
      simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
        Denumerable.ofNat_encode, List.length_cons, List.length_nil, Nat.zero_add,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, and_false, true_and, List.getD_cons_zero,
        List.getD_cons_succ, hlt₀, hlt₁, ↓reduceDIte]
      rw [ih 0, ih 1]
      simp only [intTermToBuchiGraph_add, trAddCode, Language.encodeBoundedFormula_ex,
        Language.encodeBoundedFormula_inf, Language.encodeBoundedFormula_bdEqual,
        encodeBoundedFormula_liftAt, encodeTerm_buchi_add, encodeTerm_buchi_var]

/-- On `Nat.pair (k + Language.encodeBoundedFormula φ) (Language.encodeBoundedFormula φ)`,
`translateIntBuchiCode` returns `Language.encodeBoundedFormula (intToBuchiFormula φ)` in its
second component. -/
theorem translateIntBuchiCode_encodeBoundedFormula (k : ℕ)
    (φ : Language.intBuchi.BoundedFormula Empty k) :
    (translateIntBuchiCode
        (Nat.pair (k + Language.encodeBoundedFormula φ) (Language.encodeBoundedFormula φ))).2 =
      Language.encodeBoundedFormula (intToBuchiFormula φ) := by
  induction φ with
  | @falsum k' =>
    rw [translateIntBuchiCode, Language.encodeBoundedFormula_falsum, Language.falsumCode_def]
    simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      intToBuchiFormula_falsum, Language.encodeBoundedFormula_falsum, Language.falsumCode_def]
  | @equal k' t₁ t₂ =>
    set c₁ := Language.encodeTerm t₁; set c₂ := Language.encodeTerm t₂
    have hc : Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂) =
        Nat.pair 1 (Nat.pair c₁ c₂) := by
      rw [Language.encodeBoundedFormula_equal, Language.equalCode_def]
    have hp₁ : Nat.pair (k' + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂))
          (Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂)) := by
      rw [hc]; exact pair_lt_add (Language.lt_equalCode_left c₁ c₂)
    have hp₂ : Nat.pair (k' + c₂) c₂ <
        Nat.pair (k' + Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂))
          (Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂)) := by
      rw [hc]; exact pair_lt_add (Language.lt_equalCode_right c₁ c₂)
    conv_lhs => rw [translateIntBuchiCode]
    rw [hc] at hp₁ hp₂ ⊢
    simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, one_ne_zero,
      hp₁, hp₂, ↓reduceDIte]
    rw [translateIntBuchiCode_encodeTerm k' t₁, translateIntBuchiCode_encodeTerm k' t₂]
    simp only [intToBuchiFormula_equal, trEqCode, Language.encodeBoundedFormula_ex,
      Language.encodeBoundedFormula_inf, Language.encodeBoundedFormula_bdEqual,
      encodeBoundedFormula_liftAt, encodeTerm_buchi_add, encodeTerm_buchi_var]
  | @rel k' n R ts =>
    cases R
    set c₁ := Language.encodeTerm (ts 0); set c₂ := Language.encodeTerm (ts 1)
    have hc : Language.encodeBoundedFormula
        (BoundedFormula.rel (IntBuchi.geRel : Language.intBuchi.Relations 2) ts) =
        Nat.pair 2 (Nat.pair 2 (Nat.pair 0 (Encodable.encode [c₁, c₂]))) := by
      rw [Language.encodeBoundedFormula_rel, Language.relCode_def, Language.encodeRel_intBuchi_ge]
      simp [List.ofFn_succ, c₁, c₂]
    have hp₁ : Nat.pair (k' + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula
            (BoundedFormula.rel (IntBuchi.geRel : Language.intBuchi.Relations 2) ts))
          (Language.encodeBoundedFormula
            (BoundedFormula.rel (IntBuchi.geRel : Language.intBuchi.Relations 2) ts)) := by
      rw [hc]; exact pair_lt_add (Language.lt_relCode_of_mem List.mem_cons_self)
    have hp₂ : Nat.pair (k' + c₂) c₂ <
        Nat.pair (k' + Language.encodeBoundedFormula
            (BoundedFormula.rel (IntBuchi.geRel : Language.intBuchi.Relations 2) ts))
          (Language.encodeBoundedFormula
            (BoundedFormula.rel (IntBuchi.geRel : Language.intBuchi.Relations 2) ts)) := by
      rw [hc]
      exact pair_lt_add (Language.lt_relCode_of_mem (List.mem_cons_of_mem c₁ List.mem_cons_self))
    conv_lhs => rw [translateIntBuchiCode]
    rw [hc] at hp₁ hp₂ ⊢
    simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
      Denumerable.ofNat_encode, List.length_cons, List.length_nil, Nat.zero_add, and_self,
      List.getD_cons_zero, List.getD_cons_succ, hp₁, hp₂, ↓reduceDIte]
    rw [translateIntBuchiCode_encodeTerm k' (ts 0), translateIntBuchiCode_encodeTerm k' (ts 1)]
    simp only [intToBuchiFormula_rel_ge, trGeCode, Language.encodeBoundedFormula_ex,
      Language.encodeBoundedFormula_inf, encodeBoundedFormula_buchi_leFormula,
      encodeBoundedFormula_liftAt, encodeTerm_buchi_add, encodeTerm_buchi_var]
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    set c₁ := Language.encodeBoundedFormula φ₁; set c₂ := Language.encodeBoundedFormula φ₂
    have hc : Language.encodeBoundedFormula (φ₁.imp φ₂) = Nat.pair 3 (Nat.pair c₁ c₂) := by
      rw [Language.encodeBoundedFormula_imp, Language.impCode_def]
    have hp₁ : Nat.pair (k' + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula (φ₁.imp φ₂))
          (Language.encodeBoundedFormula (φ₁.imp φ₂)) := by
      rw [hc]; exact pair_lt_add (Language.lt_impCode_left c₁ c₂)
    have hp₂ : Nat.pair (k' + c₂) c₂ <
        Nat.pair (k' + Language.encodeBoundedFormula (φ₁.imp φ₂))
          (Language.encodeBoundedFormula (φ₁.imp φ₂)) := by
      rw [hc]; exact pair_lt_add (Language.lt_impCode_right c₁ c₂)
    conv_lhs => rw [translateIntBuchiCode]
    rw [hc] at hp₁ hp₂ ⊢
    simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
      hp₁, hp₂, ↓reduceDIte]
    rw [ih₁, ih₂, intToBuchiFormula_imp, Language.encodeBoundedFormula_imp]
  | @all k' φ ih =>
    set c₁ := Language.encodeBoundedFormula φ
    have hlt : c₁ + 1 < Language.allCode c₁ := succ_lt_allCode c₁
    have hc : Language.encodeBoundedFormula φ.all = Nat.pair 4 c₁ := by
      rw [Language.encodeBoundedFormula_all, Language.allCode_def]
    have hp : Nat.pair (k' + 1 + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula φ.all)
          (Language.encodeBoundedFormula φ.all) := by
      have hm : k' + 1 + c₁ < k' + Language.allCode c₁ := by omega
      rw [hc]; exact pair_lt_pair_of_lt hm (by omega) (Nat.le_add_left _ k')
    conv_lhs => rw [translateIntBuchiCode]
    rw [hc] at hp ⊢
    simp only [Nat.unpair_pair, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
      hp, ↓reduceDIte]
    rw [ih, intToBuchiFormula_all, Language.encodeBoundedFormula_all,
      Language.encodeBoundedFormula_all]

end EffectiveTranslation

/-! ### 2. Büchi–Bruyère Decidability of Integer Büchi Arithmetic -/

section DecidabilityTheorems

/-- **Büchi–Bruyère decidability of integer Büchi arithmetic**: for every integer base `p ≥ 2`,
the complete first-order theory `intBuchiTheory p` of `(ℤ, 0, +, Int.powVal p, ≥)` is decidable.
-/
theorem intBuchiTheory_isDecidable {p : ℕ} (hp : 2 ≤ p) : (intBuchiTheory p).IsDecidable := by
  have hclosedInt : (intBuchiTheory p).IsDeductivelyClosed := by
    rw [intBuchiTheory_def]
    exact @Language.Theory.completeTheory_isDeductivelyClosed Language.intBuchi ℤ _
      (buchiStructureInt p)
  have hclosedNat : (buchiTheory p).IsDeductivelyClosed :=
    @Language.Theory.completeTheory_isDeductivelyClosed Language.buchi ℕ _ (buchiStructureNat p)
  refine Language.Theory.isDecidable_of_computable_reduction intToBuchiSentence
    ⟨fun c ↦ (translateIntBuchiCode (Nat.pair c c)).2, ?_, fun σ ↦ ?_⟩
    (fun σ ↦ ?_) (buchiTheory_isDecidable hp)
  · exact Computable.snd.comp (computable_translateIntBuchiCode.comp
      (Primrec₂.natPair.to_comp.comp Computable.id Computable.id))
  · have hcomp := translateIntBuchiCode_encodeBoundedFormula 0 σ
    rw [Nat.zero_add] at hcomp
    simpa [Language.encodeSentence_def, Language.encodeFormula_def, intToBuchiSentence_def]
      using hcomp
  · rw [hclosedInt.models_iff_mem, hclosedNat.models_iff_mem,
      mem_intBuchiTheory_iff, mem_buchiTheory_iff, realize_intToBuchiSentence]

/-- Any computably indexed family of `Language.intBuchi` sentences has a computable realization
predicate over `buchiStructureInt p` (`2 ≤ p`). -/
theorem computablePred_realize_intBuchi_of_computable {α : Type*} [Primcodable α] {p : ℕ}
    (hp : 2 ≤ p) {f : α → Language.intBuchi.Sentence}
    (hf : Computable fun a ↦ Language.encodeSentence (f a)) :
    ComputablePred fun a ↦
      @Language.Sentence.Realize Language.intBuchi ℤ (buchiStructureInt p) (f a) := by
  have hf' : Computable fun a ↦ Language.encodeSentence (intToBuchiSentence (f a)) := by
    refine (Computable.snd.comp (computable_translateIntBuchiCode.comp
      (Primrec₂.natPair.to_comp.comp hf hf))).of_eq fun a ↦ ?_
    have hcomp := translateIntBuchiCode_encodeBoundedFormula 0 (f a)
    rw [Nat.zero_add] at hcomp
    simpa [Language.encodeSentence_def, Language.encodeFormula_def, intToBuchiSentence_def]
      using hcomp
  exact (computablePred_realize_of_computable hp hf').of_eq
    fun a ↦ realize_intToBuchiSentence p (f a)

end DecidabilityTheorems

/-! ### 3. Concrete Witnesses -/

/-- Positive witness: `∀ x : ℤ, (x ≥ 0) ∨ (0 ≥ x)` belongs to `intBuchiTheory 2`. -/
theorem mem_intBuchiTheory_two_total_order :
    ((∀' (IntBuchi.geFormula &0 0 ⊔ IntBuchi.geFormula 0 &0)) : Language.intBuchi.Sentence) ∈
      intBuchiTheory 2 := by
  let _ := buchiStructureInt 2
  rw [mem_intBuchiTheory_iff]
  simp only [Sentence.Realize, Formula.Realize, realize_all, realize_sup,
    realize_geFormula_buchiStructureInt]
  intro x; omega

/-- Positive witness: `∃ x : ℤ, V_2(x) = 4 ∧ x < 0` belongs to `intBuchiTheory 2`. -/
theorem mem_intBuchiTheory_two_exists_vp_four_neg :
    ((∃' (IntBuchi.intConstEqFormula 4 (IntBuchi.vpTerm &0) ⊓ IntBuchi.ltFormula &0 0)) :
      Language.intBuchi.Sentence) ∈ intBuchiTheory 2 := by
  let _ := buchiStructureInt 2
  rw [mem_intBuchiTheory_iff]
  simp only [Sentence.Realize, Formula.Realize, realize_ex, realize_inf,
    IntBuchi.realize_intConstEqFormula, realize_ltFormula_buchiStructureInt]
  refine ⟨-12, ?_, ?_⟩
  · rw [IntBuchi.realize_vpTerm, intBuchiVp_buchiStructureInt, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last,
      Int.powVal_two_neg_twelve]; rfl
  · simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, IntBuchi.realize_zero,
      intBuchiZero_buchiStructureInt]
    decide

/-- Negative witness: `∃ x : ℤ, V_3(x) = 2` does not belong to `intBuchiTheory 3`. -/
theorem not_mem_intBuchiTheory_three_exists_vp_two :
    ((∃' (IntBuchi.intConstEqFormula 2 (IntBuchi.vpTerm &0))) : Language.intBuchi.Sentence) ∉
      intBuchiTheory 3 := by
  let _ := buchiStructureInt 3
  rw [mem_intBuchiTheory_iff]
  simp only [Sentence.Realize, Formula.Realize, realize_ex, IntBuchi.realize_intConstEqFormula]
  rintro ⟨x, hx⟩
  rw [IntBuchi.realize_vpTerm, intBuchiVp_buchiStructureInt, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] at hx
  have h2 : Int.powVal 3 x = 2 := Int.ofNat.inj hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at h2
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
  rw [Int.powVal_def, Nat.powVal_eq_pow_multiplicity (by decide) hpos] at h2
  rcases Nat.eq_zero_or_pos (multiplicity 3 x.natAbs) with hm | hm
  · rw [hm, pow_zero] at h2; omega
  · have h3le : 3 ≤ 3 ^ multiplicity 3 x.natAbs :=
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ multiplicity 3 x.natAbs := Nat.pow_le_pow_right (by decide) hm
    omega

end FirstOrder.Buchi
