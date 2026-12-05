module

public import PaperLib.ModelTheory.MultiSorted.Coding
public import PaperLib.ModelTheory.MultiSorted.Prenex
public import Mathlib.Computability.Reduce

/-!
# Primitive Recursive Prenex Fragments, Effective Morphisms, and Undecidability Transfer

Builds on `PaperLib.ModelTheory.MultiSorted.Coding` and
`PaperLib.ModelTheory.MultiSorted.Prenex` to prove primitive recursiveness of the six syntactic
fragment predicates (`IsQF`, `IsPrenexUniversal`, `IsPrenexExistential`, `IsAIA`, `IsPrenexAE`,
`IsPrenexEA`), equip the `IsAIA`, `IsPrenexAE`, and `IsPrenexEA` subtypes with `Primcodable`
instances, establish primitive recursiveness of `aiaToAE`, `aiaToEA`, and effective language
morphisms (`LHom.IsEffective`), and prove general undecidability transfer from
$\forall\Rightarrow\forall$ validity to $\forall^*\exists^*$, $\exists^*\forall^*$, and full
sentence validity over any class of nonempty-sort structures.

## Main declarations

- `FirstOrder.MSLanguage.primrecPred_isQF`, `primrecPred_isPrenexUniversal`,
  `primrecPred_isPrenexExistential`, `primrecPred_isAIA`, `primrecPred_isPrenexAE`,
  `primrecPred_isPrenexEA`.
- `FirstOrder.MSLanguage.instPrimcodableSubtypeIsAIA`, `instPrimcodableSubtypeIsPrenexAE`,
  `instPrimcodableSubtypeIsPrenexEA`.
- `FirstOrder.MSLanguage.primrec_aiaToAE`, `primrec_aiaToEA`, `LHom.IsEffective`,
  `LHom.isEffective_of_bounded`, `LHom.primrec_onBoundedFormula`, `LHom.primrec_onSentence`.
- `FirstOrder.MSLanguage.computablePred_and_iff_subtype`, `manyOneReducible_validOn_aia_to_ae`,
  `manyOneReducible_validOn_aia_to_ea`, `not_computablePred_validOn_isPrenexAE_subtype`,
  `not_computablePred_validOn_isPrenexAE_setOf`, `not_computablePred_validOn_isPrenexEA_subtype`,
  `not_computablePred_validOn_isPrenexEA_setOf`, `not_computablePred_validOn`,
  `undecidability_transfer_of_manyOneReducible`.
-/

public section

namespace FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage
open CodingAux

section PrenexComputability
variable {S : Type} [Primcodable S] [DecidableEq S]
  {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]

private lemma encode_eq_encodeClosed {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    Encodable.encode φ = φ.encodeClosed := rfl

private def isQFCode (c : ℕ) : Bool :=
  if h3 : c.unpair.1 = 3 then
    have : c.unpair.2.unpair.1 < c := (unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (unpair_sub_lt (by omega)).2
    isQFCode c.unpair.2.unpair.1 && isQFCode c.unpair.2.unpair.2
  else decide (c.unpair.1 ≠ 4)
termination_by c

private lemma primrec_isQFCode : Primrec isQFCode :=
  primrec_omega isQFCode Primrec.id
    (Primrec.ite (Primrec.eq.comp pTag (.const 3))
      (pCons pP1 (pCons pP2 (.const []))) (.const []))
    (Primrec.ite (Primrec.eq.comp (pTag.comp .fst) (.const 3))
      ((Primrec.dom_bool₂ (· && ·)).comp ((Primrec.list_getD false).comp .snd (.const 0))
        ((Primrec.list_getD false).comp .snd (.const 1)))
      (PrimrecPred.not (Primrec.eq.comp (pTag.comp .fst) (.const 4))).decide)
    (fun c m hm ↦ by
      split_ifs at hm with h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (unpair_sub_lt (by omega)).1
        · exact (unpair_sub_lt (by omega)).2
      · cases hm)
    fun c ↦ by rw [isQFCode]; split_ifs with h3 <;> simp

private lemma isQFCode_encodeClosed {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    isQFCode φ.encodeClosed = true ↔ φ.IsQF := by
  induction φ with
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [isQFCode]
    simp [ih₁, ih₂, MSBoundedFormula.isQF_iff]
  | _ => rw [isQFCode]; simp [MSBoundedFormula.isQF_iff]

private def unAllCode (c : ℕ) : Option ℕ :=
  if c.unpair.1 = 4 then some c.unpair.2.unpair.2 else none

private lemma unAllCode_lt {c m : ℕ} (h : unAllCode c = some m) : m < c := by
  simp only [unAllCode] at h; split_ifs at h with h4; cases h
  exact (unpair_sub_lt (by omega)).2

private lemma primrec_unAllCode : Primrec unAllCode :=
  Primrec.ite (Primrec.eq.comp pTag (.const 4)) (Primrec.option_some.comp pP2) (.const none)

private def unExCode (c : ℕ) : Option ℕ :=
  let a := c.unpair.2.unpair.1
  let b := a.unpair.2.unpair.2
  if c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 4 ∧
      b.unpair.1 = 3 ∧ b.unpair.2.unpair.2 = 0 then some b.unpair.2.unpair.1 else none

private lemma unExCode_lt {c m : ℕ} (h : unExCode c = some m) : m < c := by
  let a := c.unpair.2.unpair.1
  let b := a.unpair.2.unpair.2
  have h' : (if c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 4 ∧
      b.unpair.1 = 3 ∧ b.unpair.2.unpair.2 = 0 then some b.unpair.2.unpair.1 else none) =
      some m := h
  by_cases hc : c.unpair.1 = 3 ∧ c.unpair.2.unpair.2 = 0 ∧ a.unpair.1 = 4 ∧
      b.unpair.1 = 3 ∧ b.unpair.2.unpair.2 = 0
  · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h'
    rw [← h']
    exact lt_trans (unpair_sub_lt (by rw [hc.2.2.2.1]; decide)).1
      (lt_trans (unpair_sub_lt (by rw [hc.2.2.1]; decide)).2
        (unpair_sub_lt (by rw [hc.1]; decide)).1)
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h'

private lemma primrec_unExCode : Primrec unExCode :=
  let pb : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1.unpair.2.unpair.2) := pP2.comp pP1
  Primrec.ite ((Primrec.eq.comp pTag (.const 3)).and <| (Primrec.eq.comp pP2 (.const 0)).and <|
      (Primrec.eq.comp (pTag.comp pP1) (.const 4)).and <|
      (Primrec.eq.comp (pTag.comp pb) (.const 3)).and
        (Primrec.eq.comp (pP2.comp pb) (.const 0)))
    (Primrec.option_some.comp (pP1.comp pb)) (.const none)

private lemma unExCode_encodeClosed_none {Γ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : MSBoundedFormula.unEx φ = none) : unExCode φ.encodeClosed = none := by
  cases φ with
  | imp φ₁ φ₂ => cases φ₂ with
    | falsum => cases φ₁ with
      | all s ψ => cases ψ with
        | imp θ χ => cases χ with
          | falsum =>
            change MSBoundedFormula.unEx (θ.ex s) = none at h
            simp at h
          | _ => simp [unExCode, pair_succ_ne_zero]
        | _ => simp [unExCode]
      | _ => simp [unExCode]
    | _ => simp [unExCode, pair_succ_ne_zero]
  | _ => simp [unExCode]

private def stripCode (step : ℕ → Option ℕ) (hlt : ∀ {c m}, step c = some m → m < c)
    (base : ℕ → Bool) (c : ℕ) : Bool :=
  match h : step c with
  | none => base c
  | some m => have : m < c := hlt h; stripCode step hlt base m
termination_by c

private lemma stripCode_none {step : ℕ → Option ℕ} {hlt : ∀ {c m}, step c = some m → m < c}
    {base : ℕ → Bool} {c : ℕ} (h : step c = none) :
    stripCode step hlt base c = base c := by
  rw [stripCode]; split <;> simp_all

private lemma stripCode_some {step : ℕ → Option ℕ} {hlt : ∀ {c m}, step c = some m → m < c}
    {base : ℕ → Bool} {c m : ℕ} (h : step c = some m) :
    stripCode step hlt base c = stripCode step hlt base m := by
  rw [stripCode]; split <;> simp_all

private lemma primrec_stripCode {step : ℕ → Option ℕ}
    (hlt : ∀ {c m}, step c = some m → m < c)
    {base : ℕ → Bool} (hs : Primrec step) (hb : Primrec base) :
    Primrec (stripCode step hlt base) := by
  let l : ℕ → List ℕ := fun c ↦ Option.casesOn (step c) [] fun m ↦ [m]
  let g : ℕ × List Bool → Bool := fun q ↦
    Option.casesOn (step q.1) (base q.1) fun _ ↦ q.2.getD 0 false
  have hl : Primrec l :=
    Primrec.option_casesOn hs (.const []) (Primrec₂.mk <| pCons .snd (.const []))
  have hg : Primrec g := Primrec.option_casesOn (hs.comp .fst) (hb.comp .fst)
    (Primrec₂.mk <| (Primrec.list_getD false).comp (Primrec.snd.comp .fst) (.const 0))
  refine primrec_omega (stripCode step hlt base) Primrec.id hl hg (fun c m hm ↦ ?_) fun c ↦ ?_
  · dsimp only [l] at hm; cases h : step c with
    | none => simp [h] at hm
    | some m' => simp only [h, List.mem_singleton] at hm; subst hm; exact hlt h
  · dsimp only [l, g]; cases h : step c with
    | none => exact (stripCode_none h).symm
    | some m => exact (stripCode_some h).symm

private lemma stripAll_iff {base : ℕ → Bool}
    {P B : ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Γ → Prop}
    (hall : ∀ {Γ s} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)), P (φ.all s) ↔ P φ)
    (hnot : ∀ {Γ} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ),
      (∀ s ψ, φ ≠ .all s ψ) → (P φ ↔ B φ))
    (hb : ∀ {Γ} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ),
      base φ.encodeClosed = true ↔ B φ)
    {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    stripCode unAllCode unAllCode_lt base φ.encodeClosed = true ↔ P φ := by
  induction φ with
  | all s ψ ih =>
    have h4 : unAllCode (ψ.all s).encodeClosed = some ψ.encodeClosed := by
      simp [unAllCode]
    rw [stripCode_some h4, ih, hall]
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    rw [stripCode_none (by simp [unAllCode]), hb,
      hnot _ (fun _ _ h ↦ by cases h)]

private lemma stripEx_iff {base : ℕ → Bool}
    {P B : ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Γ → Prop}
    (hex : ∀ {Γ s} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)), P (φ.ex s) ↔ P φ)
    (hnone : ∀ {Γ} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ),
      MSBoundedFormula.unEx φ = none → (P φ ↔ B φ))
    (hb : ∀ {Γ} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ),
      base φ.encodeClosed = true ↔ B φ)
    {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    stripCode unExCode unExCode_lt base φ.encodeClosed = true ↔ P φ := by
  cases h : MSBoundedFormula.unEx φ with
  | some x =>
    rcases x with ⟨s, ψ⟩; have heq := MSBoundedFormula.unEx_eq_some_iff.mp h
    have _hlt : sizeOf ψ < sizeOf φ := heq ▸ MSBoundedFormula.sizeOf_lt_sizeOf_ex s ψ
    subst heq
    have hex' : unExCode (ψ.ex s).encodeClosed = some ψ.encodeClosed := by
      simp [unExCode]
    rw [stripCode_some hex', hex]; exact stripEx_iff hex hnone hb ψ
  | none => rw [stripCode_none (unExCode_encodeClosed_none h), hb, hnone φ h]
termination_by sizeOf φ

private lemma primrecPred_of_code {Γ : List S}
    {P : L.MSBoundedFormula (fun _ ↦ Empty) Γ → Prop}
    {code : ℕ → Bool} (hcode : Primrec code) (heq : ∀ φ, code φ.encodeClosed = true ↔ P φ) :
    PrimrecPred P :=
  (Primrec.eq.comp (hcode.comp .encode) (.const true)).of_eq fun φ ↦ heq φ

/-- `IsQF`, `IsPrenexUniversal`, `IsPrenexExistential`, `IsAIA`, `IsPrenexAE`, and `IsPrenexEA`
are primitive recursive predicates on closed bounded formulas. -/
theorem primrecPred_isQF {Γ : List S} :
    PrimrecPred (MSBoundedFormula.IsQF (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) :=
  primrecPred_of_code primrec_isQFCode isQFCode_encodeClosed

theorem primrecPred_isPrenexUniversal {Γ : List S} :
    PrimrecPred (MSBoundedFormula.IsPrenexUniversal (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) :=
  primrecPred_of_code (primrec_stripCode unAllCode_lt primrec_unAllCode primrec_isQFCode)
    (stripAll_iff (fun _ ↦ MSBoundedFormula.isPrenexUniversal_all_iff)
      (fun _ h ↦ MSBoundedFormula.isPrenexUniversal_of_not_all h) isQFCode_encodeClosed)

theorem primrecPred_isPrenexExistential {Γ : List S} :
    PrimrecPred
      (MSBoundedFormula.IsPrenexExistential (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) :=
  primrecPred_of_code (primrec_stripCode unExCode_lt primrec_unExCode primrec_isQFCode)
    (stripEx_iff (fun _ ↦ MSBoundedFormula.isPrenexExistential_ex_iff)
      (fun _ h ↦ MSBoundedFormula.isPrenexExistential_of_unEx_none h) isQFCode_encodeClosed)

theorem primrecPred_isAIA {Γ : List S} :
    PrimrecPred (MSBoundedFormula.IsAIA (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) := by
  have hu := primrec_stripCode unAllCode_lt primrec_unAllCode primrec_isQFCode
  have hu_iff := fun {Δ} (ψ : L.MSBoundedFormula (fun _ ↦ Empty) Δ) ↦
    stripAll_iff (fun _ ↦ MSBoundedFormula.isPrenexUniversal_all_iff)
      (fun _ h ↦ MSBoundedFormula.isPrenexUniversal_of_not_all h) isQFCode_encodeClosed ψ
  refine primrecPred_of_code ((Primrec.dom_bool₂ (· && ·)).comp
    ((Primrec.dom_bool₂ (· && ·)).comp
      (Primrec.eq.comp pTag (.const 3)).decide (hu.comp pP1)) (hu.comp pP2)) fun φ ↦ ?_
  cases φ with
  | imp φ₁ φ₂ => simp [hu_iff]
  | falsum =>
    simp only [MSBoundedFormula.encodeClosed_falsum, Nat.unpair_zero, Prod.fst_zero,
      Nat.reduceEqDiff, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h ↦ by cases h
  | equal _ _ =>
    simp only [MSBoundedFormula.encodeClosed_equal, Nat.unpair_pair, Nat.reduceEqDiff,
      decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h ↦ by cases h
  | rel _ _ =>
    simp only [MSBoundedFormula.encodeClosed_rel, Nat.unpair_pair, Nat.reduceEqDiff,
      decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h ↦ by cases h
  | all _ _ =>
    simp only [MSBoundedFormula.encodeClosed_all, Nat.unpair_pair, Nat.reduceEqDiff,
      decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h ↦ by cases h

theorem primrecPred_isPrenexAE {Γ : List S} :
    PrimrecPred (MSBoundedFormula.IsPrenexAE (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) :=
  primrecPred_of_code (primrec_stripCode unAllCode_lt primrec_unAllCode
    (primrec_stripCode unExCode_lt primrec_unExCode primrec_isQFCode))
    (stripAll_iff (fun _ ↦ MSBoundedFormula.isPrenexAE_all_iff)
      (fun _ h ↦ MSBoundedFormula.isPrenexAE_of_not_all h)
      (stripEx_iff (fun _ ↦ MSBoundedFormula.isPrenexExistential_ex_iff)
        (fun _ h ↦ MSBoundedFormula.isPrenexExistential_of_unEx_none h) isQFCode_encodeClosed))

theorem primrecPred_isPrenexEA {Γ : List S} :
    PrimrecPred (MSBoundedFormula.IsPrenexEA (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) :=
  primrecPred_of_code (primrec_stripCode unExCode_lt primrec_unExCode
    (primrec_stripCode unAllCode_lt primrec_unAllCode primrec_isQFCode))
    (stripEx_iff (fun _ ↦ MSBoundedFormula.isPrenexEA_ex_iff)
      (fun _ h ↦ MSBoundedFormula.isPrenexEA_of_unEx_none h)
      (stripAll_iff (fun _ ↦ MSBoundedFormula.isPrenexUniversal_all_iff)
        (fun _ h ↦ MSBoundedFormula.isPrenexUniversal_of_not_all h) isQFCode_encodeClosed))

/-- `Primcodable` instances on closed `IsAIA`, `IsPrenexAE`, and `IsPrenexEA` formulas. -/
instance instPrimcodableSubtypeIsAIA {Γ : List S} :
    Primcodable {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ // φ.IsAIA} :=
  Primcodable.subtype primrecPred_isAIA

instance instPrimcodableSubtypeIsPrenexAE {Γ : List S} :
    Primcodable {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ // φ.IsPrenexAE} :=
  Primcodable.subtype primrecPred_isPrenexAE

instance instPrimcodableSubtypeIsPrenexEA {Γ : List S} :
    Primcodable {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ // φ.IsPrenexEA} :=
  Primcodable.subtype primrecPred_isPrenexEA

private def transTermCode (vMap : ℕ → ℕ → ℕ) (fMap : ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  if h0 : p.2.unpair.1 = 0 then Nat.pair 0 (vMap p.1 p.2.unpair.2)
  else Nat.pair (fMap (p.2.unpair.1 - 1) + 1) (Encodable.encode <|
    (Denumerable.ofNat (List ℕ) p.2.unpair.2).attach.map fun (x : {m // _}) ↦
      have : x.1 < p.2 := lt_of_mem_ofNat_unpair h0 x.2
      transTermCode vMap fMap (p.1, x.1))
termination_by p.2

private lemma primrec_transTermCode {vMap : ℕ → ℕ → ℕ} {fMap : ℕ → ℕ}
    (hv : Primrec₂ vMap) (hf : Primrec fMap) : Primrec (transTermCode vMap fMap) := by
  refine primrec_omega _ .snd primrec_termChildren
    (Primrec.ite (Primrec.eq.comp (pTag.comp (Primrec.snd.comp .fst)) (.const 0))
      (pPair (.const 0) (hv.comp (Primrec.fst.comp .fst) (pPay.comp (Primrec.snd.comp .fst))))
      (pPair (Primrec.succ.comp (hf.comp (Primrec.pred.comp
        (pTag.comp (Primrec.snd.comp .fst))))) (Primrec.encode.comp .snd))) termChildren_lt ?_
  rintro ⟨d, c⟩; rw [transTermCode]; split_ifs with h0
  · rfl
  · simp [termChildren, h0, List.map_map, Function.comp_def]

private def transFormCode (vMap : ℕ → ℕ → ℕ) (fMap rMap : ℕ → ℕ) (x : ℕ × ℕ) : ℕ :=
  let p := x.2.unpair.2.unpair
  if x.2.unpair.1 = 0 then 0
  else if x.2.unpair.1 = 1 then
    Nat.pair 1 (Nat.pair p.1 (Nat.pair (transTermCode vMap fMap (x.1, p.2.unpair.1))
      (transTermCode vMap fMap (x.1, p.2.unpair.2))))
  else if x.2.unpair.1 = 2 then
    Nat.pair 2 (Nat.pair (rMap p.1) (Encodable.encode
      ((Denumerable.ofNat (List ℕ) p.2).map fun m ↦ transTermCode vMap fMap (x.1, m))))
  else if h3 : x.2.unpair.1 = 3 then
    have : p.1 < x.2 := (unpair_sub_lt (by omega)).1
    have : p.2 < x.2 := (unpair_sub_lt (by omega)).2
    Nat.pair 3 (Nat.pair (transFormCode vMap fMap rMap (x.1, p.1))
      (transFormCode vMap fMap rMap (x.1, p.2)))
  else if h4 : x.2.unpair.1 = 4 then
    have : p.2 < x.2 := (unpair_sub_lt (by omega)).2
    Nat.pair 4 (Nat.pair p.1 (transFormCode vMap fMap rMap (x.1 + 1, p.2)))
  else 0
termination_by x.2

private lemma primrec_transFormCode {vMap : ℕ → ℕ → ℕ} {fMap rMap : ℕ → ℕ}
    (hv : Primrec₂ vMap) (hf : Primrec fMap) (hr : Primrec rMap) :
    Primrec (transFormCode vMap fMap rMap) := by
  let hst : Primrec₂ (fun d m : ℕ ↦ transTermCode vMap fMap (d, m)) :=
    Primrec₂.mk (primrec_transTermCode hv hf)
  let l : ℕ × ℕ → List (ℕ × ℕ) := fun x ↦
    if x.2.unpair.1 = 3 then [(x.1, x.2.unpair.2.unpair.1), (x.1, x.2.unpair.2.unpair.2)]
    else if x.2.unpair.1 = 4 then [(x.1 + 1, x.2.unpair.2.unpair.2)] else []
  have hl : Primrec l :=
    Primrec.ite (Primrec.eq.comp (pTag.comp .snd) (.const 3))
      (pCons (Primrec.pair .fst (pP1.comp .snd))
        (pCons (Primrec.pair .fst (pP2.comp .snd)) (.const [])))
      (Primrec.ite (Primrec.eq.comp (pTag.comp .snd) (.const 4))
        (pCons (Primrec.pair (Primrec.succ.comp .fst) (pP2.comp .snd)) (.const [])) (.const []))
  have hlt : ∀ x y, y ∈ l x → y.2 < x.2 := by
    rintro ⟨d, c⟩ ⟨d', m⟩ hm; simp only [l] at hm; split_ifs at hm with h3 h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (unpair_sub_lt (by omega)).1
      · exact (unpair_sub_lt (by omega)).2
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rw [hm.2]; exact (unpair_sub_lt (by omega)).2
    · cases hm
  let g : (ℕ × ℕ) × List ℕ → ℕ := fun q ↦
    let p := q.1.2.unpair.2.unpair
    if q.1.2.unpair.1 = 0 then 0
    else if q.1.2.unpair.1 = 1 then
      Nat.pair 1 (Nat.pair p.1 (Nat.pair (transTermCode vMap fMap (q.1.1, p.2.unpair.1))
        (transTermCode vMap fMap (q.1.1, p.2.unpair.2))))
    else if q.1.2.unpair.1 = 2 then Nat.pair 2 (Nat.pair (rMap p.1) (Encodable.encode
      ((Denumerable.ofNat (List ℕ) p.2).map fun m ↦ transTermCode vMap fMap (q.1.1, m))))
    else if q.1.2.unpair.1 = 3 then Nat.pair 3 (Nat.pair (q.2.getD 0 0) (q.2.getD 1 0))
    else if q.1.2.unpair.1 = 4 then Nat.pair 4 (Nat.pair p.1 (q.2.getD 0 0)) else 0
  have pd : Primrec fun q : (ℕ × ℕ) × List ℕ ↦ q.1.1 := Primrec.fst.comp .fst
  have pc : Primrec fun q : (ℕ × ℕ) × List ℕ ↦ q.1.2 := Primrec.snd.comp .fst
  have hg : Primrec g := primrec_cases5 (pTag.comp pc) (.const 0)
    (pPair (.const 1) <| pPair (pP1.comp pc) <|
      pPair (hst.comp pd (Primrec.fst.comp (Primrec.unpair.comp (pP2.comp pc))))
        (hst.comp pd (Primrec.snd.comp (Primrec.unpair.comp (pP2.comp pc)))))
    (pPair (.const 2) <| pPair (hr.comp (pP1.comp pc)) <| Primrec.encode.comp <|
      Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (pP2.comp pc))
        (Primrec₂.mk
          (f := fun (q : (ℕ × ℕ) × List ℕ) (m : ℕ) ↦ transTermCode vMap fMap (q.1.1, m))
          (hst.comp (pd.comp .fst) .snd)))
    (pPair (.const 3) <| pPair ((Primrec.list_getD 0).comp .snd (.const 0))
      ((Primrec.list_getD 0).comp .snd (.const 1)))
    (pPair (.const 4) <| pPair (pP1.comp pc) ((Primrec.list_getD 0).comp .snd (.const 0)))
    (.const 0)
  refine primrec_omega _ .snd hl hg hlt ?_
  rintro ⟨d, c⟩; rw [transFormCode]; dsimp only [g]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp [l, h]

private lemma transFormCode_spec {L' : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L']
    (ϕ : L →ᴸ L') {vMap : ℕ → ℕ → ℕ} {fMap rMap : ℕ → ℕ}
    (hv : ∀ d i, vMap (d + 1) 0 = 0 ∧ vMap (d + 1) (i + 1) = vMap d i + 1)
    (hf : ∀ {n σ s} (f : L.Functions n σ s),
      fMap (EffectiveMSLanguage.encodeFunc (S := S) f) =
        EffectiveMSLanguage.encodeFunc (S := S) (ϕ.onFunction f))
    (hr : ∀ {n σ} (R : L.Relations n σ),
      rMap (EffectiveMSLanguage.encodeRel (S := S) R) =
        EffectiveMSLanguage.encodeRel (S := S) (ϕ.onRelation R))
    {Γ₁ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ₁) :
    ∀ {Γ₂ : List S} (d : ℕ) (g : ∀ ⦃s⦄, BVar Γ₁ s → BVar Γ₂ s),
      (∀ ⦃s⦄ (v : BVar Γ₁ s), (g v).toNat = vMap d v.toNat) →
      transFormCode vMap fMap rMap (d, φ.encodeClosed) =
        (ϕ.onBoundedFormula (φ.renameBound g)).encodeClosed := by
  have hterm : ∀ {Δ₁ Δ₂ : List S} {s : S} (d : ℕ) (g : ∀ ⦃t⦄, BVar Δ₁ t → BVar Δ₂ t),
      (∀ ⦃t⦄ (v : BVar Δ₁ t), (g v).toNat = vMap d v.toNat) →
      ∀ (t : L.MSTerm (fun u ↦ Empty ⊕ BVar Δ₁ u) s),
        transTermCode vMap fMap (d, t.encodeClosed) =
          (ϕ.onTerm (t.relabel fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x)).encodeClosed := by
    intro Δ₁ Δ₂ s d g hg t; induction t with
    | var x =>
      rcases x with e | v
      · exact e.elim
      · rw [transTermCode]; simp [hg v]
    | func f ts ih =>
      rw [transTermCode]
      change _ = (MSTerm.func (ϕ.onFunction f) fun i ↦
        ϕ.onTerm ((ts i).relabel fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x)).encodeClosed
      simp only [MSTerm.encodeClosed_func, Nat.unpair_pair, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel, hf]
      congr 2
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map, List.getElem_attach, List.getElem_ofFn, Nat.unpair_pair,
        Denumerable.ofNat_encode]
      exact ih ⟨i, by simpa using hi⟩
  induction φ with
  | falsum => intro Γ₂ d g _; rw [transFormCode]; rfl
  | equal t₁ t₂ =>
    intro Γ₂ d g hg; rw [transFormCode]
    change _ = (MSBoundedFormula.equal
      (ϕ.onTerm (t₁.relabel fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x))
      (ϕ.onTerm (t₂.relabel fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x))).encodeClosed
    simp [hterm d g hg]
  | rel R ts =>
    intro Γ₂ d g hg; rw [transFormCode]
    change _ = (MSBoundedFormula.rel (ϕ.onRelation R) fun i ↦
      ϕ.onTerm ((ts i).relabel fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x)).encodeClosed
    simp only [MSBoundedFormula.encodeClosed_rel, Nat.unpair_pair, Nat.reduceEqDiff,
      ↓reduceIte, hr, Denumerable.ofNat_encode]
    congr 3; rw [List.map_ofFn]; congr 1; funext i; exact hterm d g hg (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro Γ₂ d g hg; rw [transFormCode]
    change _ = ((ϕ.onBoundedFormula (φ₁.renameBound g)).imp
      (ϕ.onBoundedFormula (φ₂.renameBound g))).encodeClosed
    simp [ih₁ d g hg, ih₂ d g hg]
  | @all Γ₁ s ψ ih =>
    intro Γ₂ d g hg; rw [transFormCode]
    change _ = ((ϕ.onBoundedFormula (ψ.mapVars (BVar.liftVarMap (α := fun _ ↦ Empty) (s₀ := s)
      (fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x)))).all s).encodeClosed
    simp only [MSBoundedFormula.encodeClosed_all, Nat.unpair_pair, Nat.reduceEqDiff,
      ↓reduceIte, ↓reduceDIte]
    let g' : ∀ ⦃t⦄, BVar (s :: Γ₁) t → BVar (s :: Γ₂) t := fun ⦃_⦄ v ↦
      match v with | .zero => .zero | .succ w => (g w).succ
    have hg' : ∀ ⦃t⦄ (v : BVar (s :: Γ₁) t), (g' v).toNat = vMap (d + 1) v.toNat := by
      intro t v; cases v with
      | zero => exact (hv d 0).1.symm
      | succ w => simp only [g', BVar.toNat_succ, hg w, (hv d w.toNat).2]
    have hmap : BVar.liftVarMap (α := fun _ ↦ Empty) (s₀ := s)
        (fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g v) x) =
        fun ⦃_⦄ x ↦ Sum.map id (fun v ↦ g' v) x := by
      funext t x; rcases x with e | (_ | w) <;> rfl
    rw [hmap]
    exact congrArg (Nat.pair 4) (congrArg (Nat.pair (Encodable.encode s)) (ih (d + 1) g' hg'))

private def shiftVar (d i : ℕ) : ℕ := if i < d then i else i + 1

private def shiftFormCode (p : ℕ × ℕ) : ℕ := transFormCode shiftVar id id p

private lemma primrec_shiftFormCode : Primrec shiftFormCode :=
  primrec_transFormCode (Primrec₂.mk <| Primrec.ite (Primrec.nat_lt.comp .snd .fst) .snd
    (Primrec.succ.comp .snd)) Primrec.id Primrec.id

private lemma shiftFormCode_weakenHead {Γ : List S} (s : S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    shiftFormCode (0, φ.encodeClosed) = (φ.weakenHead s).encodeClosed := by
  simpa [shiftFormCode, MSBoundedFormula.weakenHead_def] using
    transFormCode_spec (LHom.id L) (vMap := shiftVar) (fMap := id) (rMap := id)
      (fun d i ↦ ⟨by simp [shiftVar], by simp only [shiftVar]; by_cases h : i < d <;> simp [h]⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) φ 0 (fun ⦃_⦄ v ↦ v.succ)
      (fun ⦃_⦄ v ↦ by simp [shiftVar])

private def mkExCode (es c : ℕ) : ℕ :=
  Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair es (Nat.pair 3 (Nat.pair c 0)))) 0)

private def pullCode (wrap : ℕ → ℕ → ℕ) (base : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  if h4 : p.1.unpair.1 = 4 then
    have : p.1.unpair.2.unpair.2 < p.1 := (unpair_sub_lt (by omega)).2
    wrap p.1.unpair.2.unpair.1
      (pullCode wrap base (p.1.unpair.2.unpair.2, shiftFormCode (0, p.2)))
  else base p
termination_by p.1

private lemma pullCode_of_ne {wrap : ℕ → ℕ → ℕ} {base : ℕ × ℕ → ℕ} {p : ℕ × ℕ}
    (h : p.1.unpair.1 ≠ 4) : pullCode wrap base p = base p := by
  rw [pullCode]; simp only [h, ↓reduceDIte]

private lemma primrec_pullCode {wrap : ℕ → ℕ → ℕ} {base : ℕ × ℕ → ℕ}
    (hw : Primrec₂ wrap) (hb : Primrec base) : Primrec (pullCode wrap base) :=
  primrec_omega (pullCode wrap base) .fst
    (Primrec.ite (Primrec.eq.comp (pTag.comp .fst) (.const 4))
      (pCons (Primrec.pair (pP2.comp .fst)
        (primrec_shiftFormCode.comp (Primrec.pair (.const 0) .snd))) (.const [])) (.const []))
    (Primrec.ite (Primrec.eq.comp (pTag.comp (Primrec.fst.comp .fst)) (.const 4))
      (hw.comp (pP1.comp (Primrec.fst.comp .fst)) ((Primrec.list_getD 0).comp .snd (.const 0)))
      (hb.comp .fst))
    (fun ⟨c₁, c₂⟩ ⟨a, b⟩ hm ↦ by
      split_ifs at hm with h4
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        rw [hm.1]; exact (unpair_sub_lt (c := c₁) (by rw [h4]; decide)).2
      · cases hm)
    fun ⟨c₁, c₂⟩ ↦ by rw [pullCode]; split_ifs with h4 <;> simp

private lemma pullCode_impAllLeftToEx {Γ : List S}
    (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    pullCode mkExCode (fun p ↦ Nat.pair 3 (Nat.pair p.1 p.2))
      (φ₁.encodeClosed, φ₂.encodeClosed) =
      (MSBoundedFormula.impAllLeftToEx φ₁ φ₂).encodeClosed := by
  induction φ₁ with
  | all s ψ ih =>
    rw [pullCode]
    simp [mkExCode, shiftFormCode_weakenHead s φ₂, ih]
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    rw [pullCode_of_ne (by simp),
      MSBoundedFormula.impAllLeftToEx_of_not_all (fun _ _ h ↦ by cases h)]
    simp

private lemma pullCode_impAllRightToAll {Γ : List S}
    (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    pullCode (fun es r ↦ Nat.pair 4 (Nat.pair es r)) (fun p ↦ Nat.pair 3 (Nat.pair p.2 p.1))
      (φ₂.encodeClosed, φ₁.encodeClosed) =
      (MSBoundedFormula.impAllRightToAll φ₁ φ₂).encodeClosed := by
  induction φ₂ with
  | all s ψ ih =>
    rw [pullCode]
    simp [shiftFormCode_weakenHead s φ₁, ih]
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    rw [pullCode_of_ne (by simp),
      MSBoundedFormula.impAllRightToAll_of_not_all (fun _ _ h ↦ by cases h)]
    simp

private lemma pullCode_impToAE {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    pullCode (fun es r ↦ Nat.pair 4 (Nat.pair es r))
      (fun p ↦ pullCode mkExCode (fun q ↦ Nat.pair 3 (Nat.pair q.1 q.2)) p.swap)
      (φ₂.encodeClosed, φ₁.encodeClosed) = (MSBoundedFormula.impToAE φ₁ φ₂).encodeClosed := by
  induction φ₂ with
  | all s ψ ih =>
    rw [pullCode]
    simp [shiftFormCode_weakenHead s φ₁, ih]
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    rw [pullCode_of_ne (by simp),
      MSBoundedFormula.impToAE_of_not_all (fun _ _ h ↦ by cases h)]
    exact pullCode_impAllLeftToEx φ₁ _

private lemma pullCode_impToEA {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    pullCode mkExCode
      (fun p ↦ pullCode (fun es r ↦ Nat.pair 4 (Nat.pair es r))
        (fun q ↦ Nat.pair 3 (Nat.pair q.2 q.1)) p.swap)
      (φ₁.encodeClosed, φ₂.encodeClosed) = (MSBoundedFormula.impToEA φ₁ φ₂).encodeClosed := by
  induction φ₁ with
  | all s ψ ih =>
    rw [pullCode]
    simp [mkExCode, shiftFormCode_weakenHead s φ₂, ih]
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    rw [pullCode_of_ne (by simp),
      MSBoundedFormula.impToEA_of_not_all (fun _ _ h ↦ by cases h)]
    exact pullCode_impAllRightToAll _ φ₂

private lemma primrec_mkExCode : Primrec₂ mkExCode :=
  Primrec₂.mk <| pPair (.const 3) <| pPair (pPair (.const 4) <| pPair .fst <|
    pPair (.const 3) <| pPair .snd (.const 0)) (.const 0)

private lemma primrec_mkAllCode : Primrec₂ (fun es r : ℕ ↦ Nat.pair 4 (Nat.pair es r)) :=
  Primrec₂.mk <| pPair (.const 4) (pPair .fst .snd)

/-- The $\forall^*\exists^*$ and $\exists^*\forall^*$ prenex translations are primitive
recursive. -/
theorem primrec_aiaToAE {Γ : List S} :
    Primrec (MSBoundedFormula.aiaToAE (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) := by
  have h1 : Primrec (pullCode mkExCode fun q : ℕ × ℕ ↦ Nat.pair 3 (Nat.pair q.1 q.2)) :=
    primrec_pullCode primrec_mkExCode (pPair (.const 3) (pPair .fst .snd))
  have h2 : Primrec (pullCode (fun es r ↦ Nat.pair 4 (Nat.pair es r))
      fun p : ℕ × ℕ ↦ pullCode mkExCode (fun q ↦ Nat.pair 3 (Nat.pair q.1 q.2)) p.swap) :=
    primrec_pullCode primrec_mkAllCode (h1.comp (Primrec.pair .snd .fst))
  refine Primrec.encode_iff.mp <|
    ((Primrec.ite (Primrec.eq.comp pTag (.const 3)) (h2.comp (Primrec.pair pP2 pP1)) .id).comp
      .encode).of_eq fun φ ↦ ?_
  simp only [encode_eq_encodeClosed]; cases φ with
  | imp φ₁ φ₂ =>
    simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair, ↓reduceIte,
      MSBoundedFormula.aiaToAE_imp]
    exact pullCode_impToAE φ₁ φ₂
  | falsum | equal _ _ | rel _ _ | all _ _ =>
    rw [MSBoundedFormula.aiaToAE_of_not_imp (fun _ _ h ↦ by cases h)]
    simp

theorem primrec_aiaToEA {Γ : List S} :
    Primrec (MSBoundedFormula.aiaToEA (L := L) (α := fun _ ↦ Empty) (Γ := Γ)) := by
  have h1 : Primrec (pullCode (fun es r ↦ Nat.pair 4 (Nat.pair es r))
      fun q : ℕ × ℕ ↦ Nat.pair 3 (Nat.pair q.2 q.1)) :=
    primrec_pullCode primrec_mkAllCode (pPair (.const 3) (pPair .snd .fst))
  have h2 : Primrec (pullCode mkExCode fun p : ℕ × ℕ ↦
      pullCode (fun es r ↦ Nat.pair 4 (Nat.pair es r)) (fun q ↦ Nat.pair 3 (Nat.pair q.2 q.1))
        p.swap) :=
    primrec_pullCode primrec_mkExCode (h1.comp (Primrec.pair .snd .fst))
  refine Primrec.encode_iff.mp <|
    ((Primrec.ite (Primrec.eq.comp pTag (.const 3))
      (h2.comp (Primrec.unpair.comp pPay)) .id).comp .encode).of_eq fun φ ↦ ?_
  simp only [encode_eq_encodeClosed]; cases φ with
  | imp φ₁ φ₂ =>
    simp only [MSBoundedFormula.encodeClosed_imp, Nat.unpair_pair, ↓reduceIte,
      MSBoundedFormula.aiaToEA_imp]
    exact pullCode_impToEA φ₁ φ₂
  | falsum | equal _ _ | rel _ _ | all _ _ =>
    rw [MSBoundedFormula.aiaToEA_of_not_imp (fun _ _ h ↦ by cases h)]
    simp

end PrenexComputability

section EffectiveLHom
variable {S : Type} [Primcodable S] [DecidableEq S]
  {L L' : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L] [EffectiveMSLanguage S L']

/-- A language morphism `ϕ : L →ᴸ L'` is effective when its actions on symbol codes are
primitive recursive. -/
class LHom.IsEffective (ϕ : L →ᴸ L') : Prop where
  primrec_onFuncCode : Primrec fun k ↦
    (EffectiveMSLanguage.decodeFunc (S := S) (L := L) k).map fun x ↦
      EffectiveMSLanguage.encodeFunc (S := S) (ϕ.onFunction x.2.2.2)
  primrec_onRelCode : Primrec fun k ↦
    (EffectiveMSLanguage.decodeRel (S := S) (L := L) k).map fun x ↦
      EffectiveMSLanguage.encodeRel (S := S) (ϕ.onRelation x.2.2)

/-- Any language morphism from an effective language with finitely bounded symbol decoders is
automatically effective. -/
lemma LHom.isEffective_of_bounded (ϕ : L →ᴸ L') (funcBound : ℕ)
    (hfunc : ∀ k, funcBound ≤ k → EffectiveMSLanguage.decodeFunc (S := S) (L := L) k = none)
    (relBound : ℕ)
    (hrel : ∀ k, relBound ≤ k → EffectiveMSLanguage.decodeRel (S := S) (L := L) k = none) :
    ϕ.IsEffective where
  primrec_onFuncCode := primrec_of_eq_none_of_ge _ funcBound fun k hk ↦ by simp [hfunc k hk]
  primrec_onRelCode := primrec_of_eq_none_of_ge _ relBound fun k hk ↦ by simp [hrel k hk]

/-- Effective language morphisms induce primitive recursive translations on closed bounded
formulas and sentences. -/
theorem LHom.primrec_onBoundedFormula (ϕ : L →ᴸ L') [ϕ.IsEffective] {Γ : List S} :
    Primrec (ϕ.onBoundedFormula (α := fun _ ↦ Empty) (Γ := Γ)) := by
  let fMap : ℕ → ℕ := fun k ↦
    Option.casesOn ((EffectiveMSLanguage.decodeFunc (S := S) (L := L) k).map fun x ↦
      EffectiveMSLanguage.encodeFunc (S := S) (ϕ.onFunction x.2.2.2)) 0 id
  let rMap : ℕ → ℕ := fun k ↦
    Option.casesOn ((EffectiveMSLanguage.decodeRel (S := S) (L := L) k).map fun x ↦
      EffectiveMSLanguage.encodeRel (S := S) (ϕ.onRelation x.2.2)) 0 id
  have hf : Primrec fMap :=
    Primrec.option_casesOn (LHom.IsEffective.primrec_onFuncCode (ϕ := ϕ))
      (.const 0) Primrec₂.right
  have hr : Primrec rMap :=
    Primrec.option_casesOn (LHom.IsEffective.primrec_onRelCode (ϕ := ϕ))
      (.const 0) Primrec₂.right
  refine Primrec.encode_iff.mp <| (((primrec_transFormCode Primrec₂.right hf hr).comp
    (Primrec.pair (.const 0) .id)).comp .encode).of_eq fun φ ↦ ?_
  simp only [encode_eq_encodeClosed]
  have h := transFormCode_spec ϕ (vMap := fun _ i ↦ i) (fMap := fMap) (rMap := rMap)
    (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun f ↦ by simp [fMap, EffectiveMSLanguage.decodeFunc_encodeFunc])
    (fun R ↦ by simp [rMap, EffectiveMSLanguage.decodeRel_encodeRel])
    φ 0 (fun ⦃_⦄ v ↦ v) (fun ⦃_⦄ _ ↦ rfl)
  have hid : φ.renameBound (fun ⦃_⦄ v ↦ v) = φ := by
    have hm : (fun ⦃s⦄ (x : Empty ⊕ BVar Γ s) ↦ Sum.map id (fun v ↦ v) x) =
        fun ⦃_⦄ x ↦ x := by
      funext s x; cases x <;> rfl
    change φ.mapVars _ = φ
    rw [hm, MSBoundedFormula.mapVars_id]
  simpa [hid] using h

theorem LHom.primrec_onSentence (ϕ : L →ᴸ L') [ϕ.IsEffective] : Primrec ϕ.onSentence :=
  ϕ.primrec_onBoundedFormula

end EffectiveLHom

section UndecidabilityTransfer

universe w₁

/-- For a primitive recursive predicate `p`, computability of `p ∧ q` on `α` is equivalent to
computability of `q` restricted to the subtype `{x // p x}`. -/
theorem computablePred_and_iff_subtype {α : Type*} [Primcodable α] {p q : α → Prop}
    [DecidablePred p] (hp : PrimrecPred p) :
    let _ : Primcodable {x // p x} := Primcodable.subtype hp
    ComputablePred (fun a ↦ p a ∧ q a) ↔ ComputablePred (fun a : {x // p x} ↦ q a.1) := by
  let _ : Primcodable {x // p x} := Primcodable.subtype hp
  refine ⟨fun h ↦ h.computable_of_manyOneReducible
    ⟨Subtype.val, Primrec.subtype_val.to_comp, fun x ↦ ⟨fun hq ↦ ⟨x.2, hq⟩, fun h ↦ h.2⟩⟩,
    fun h ↦ ?_⟩
  rcases ComputablePred.computable_iff.mp h with ⟨f, hf, hfeq⟩
  have hf_iff : ∀ x : {x // p x}, q x.1 ↔ f x = true := fun x ↦ by
    have := congrFun hfeq x; simpa using this
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ Option.casesOn (Encodable.decode (α := {x // p x}) (Encodable.encode a)) false f,
      Computable.option_casesOn (f := fun _ ↦ false) (g := fun _ x ↦ f x)
        (Computable.decode.comp Computable.encode) (Computable.const false)
        (hf.comp Computable.snd).to₂, ?_⟩
  ext a; dsimp only; by_cases hpa : p a
  · have hdec : Encodable.decode (α := {x // p x}) (Encodable.encode a) = some ⟨a, hpa⟩ :=
      Encodable.encodek (⟨a, hpa⟩ : {x // p x})
    simp only [hpa, true_and, hdec]; exact hf_iff ⟨a, hpa⟩
  · have hdec : Encodable.decode (α := {x // p x}) (Encodable.encode a) = none := by
      have hsub : Encodable.decode (α := {x // p x}) (Encodable.encode a) =
          (Encodable.decode (α := α) (Encodable.encode a)).bind
            (fun b ↦ if hb : p b then some ⟨b, hb⟩ else none) := rfl
      rw [hsub, Encodable.encodek]; simp [hpa]
    simp [hpa, hdec]

section Transfer
variable {S : Type} [Primcodable S] [DecidableEq S]
  {L : MSLanguage.{0, 0, 0} S} [EffectiveMSLanguage S L]

/-- Many-one reductions from $\forall\Rightarrow\forall$ validity to $\forall^*\exists^*$ and
$\exists^*\forall^*$ validity over nonempty-sort `L`-structures. -/
theorem manyOneReducible_validOn_aia_to_ae {K : Set (Σ M : S → Type w₁, L.MSStructure M)}
    (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s)) :
    (fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) ≤₀
      (fun φ : {ψ : L.MSSentence // ψ.IsPrenexAE} ↦ φ.1.ValidOn K) :=
  ⟨fun φ ↦ ⟨φ.1.aiaToAE, MSBoundedFormula.isPrenexAE_aiaToAE φ.2⟩,
    (Primrec.subtype_mk (primrec_aiaToAE.comp Primrec.subtype_val)).to_comp,
    fun φ ↦ (validOn_aiaToAE_iff hK φ.1).symm⟩

theorem manyOneReducible_validOn_aia_to_ea {K : Set (Σ M : S → Type w₁, L.MSStructure M)}
    (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s)) :
    (fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) ≤₀
      (fun φ : {ψ : L.MSSentence // ψ.IsPrenexEA} ↦ φ.1.ValidOn K) :=
  ⟨fun φ ↦ ⟨φ.1.aiaToEA, MSBoundedFormula.isPrenexEA_aiaToEA φ.2⟩,
    (Primrec.subtype_mk (primrec_aiaToEA.comp Primrec.subtype_val)).to_comp,
    fun φ ↦ (validOn_aiaToEA_iff hK φ.1).symm⟩

/-- Undecidability transfer from $\forall\Rightarrow\forall$ validity to $\forall^*\exists^*$,
$\exists^*\forall^*$, and full sentence validity on `K`. -/
theorem not_computablePred_validOn_isPrenexAE_subtype
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (h : ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) :
    ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsPrenexAE} ↦ φ.1.ValidOn K :=
  fun hc ↦ h (hc.computable_of_manyOneReducible (manyOneReducible_validOn_aia_to_ae hK))

theorem not_computablePred_validOn_isPrenexAE_setOf
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (h : ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) :
    ¬ ComputablePred fun φ : L.MSSentence ↦ φ.IsPrenexAE ∧ φ.ValidOn K :=
  fun hc ↦ not_computablePred_validOn_isPrenexAE_subtype hK h
    ((computablePred_and_iff_subtype primrecPred_isPrenexAE).mp hc)

theorem not_computablePred_validOn_isPrenexEA_subtype
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (h : ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) :
    ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsPrenexEA} ↦ φ.1.ValidOn K :=
  fun hc ↦ h (hc.computable_of_manyOneReducible (manyOneReducible_validOn_aia_to_ea hK))

theorem not_computablePred_validOn_isPrenexEA_setOf
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (h : ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) :
    ¬ ComputablePred fun φ : L.MSSentence ↦ φ.IsPrenexEA ∧ φ.ValidOn K :=
  fun hc ↦ not_computablePred_validOn_isPrenexEA_subtype hK h
    ((computablePred_and_iff_subtype primrecPred_isPrenexEA).mp hc)

theorem not_computablePred_validOn {K : Set (Σ M : S → Type w₁, L.MSStructure M)}
    (h : ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) :
    ¬ ComputablePred fun φ : L.MSSentence ↦ φ.ValidOn K :=
  fun hc ↦ h (hc.computable_of_manyOneReducible
    ⟨Subtype.val, Primrec.subtype_val.to_comp, fun _ ↦ Iff.rfl⟩)

theorem undecidability_transfer_of_manyOneReducible {α : Type*} [Primcodable α] {P : α → Prop}
    {K : Set (Σ M : S → Type w₁, L.MSStructure M)} (hK : ∀ M ∈ K, ∀ s, Nonempty (M.1 s))
    (hP : ¬ ComputablePred P)
    (hred : P ≤₀ fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K) :
    (¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsPrenexAE} ↦ φ.1.ValidOn K) ∧
    (¬ ComputablePred fun φ : L.MSSentence ↦ φ.IsPrenexAE ∧ φ.ValidOn K) ∧
    (¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsPrenexEA} ↦ φ.1.ValidOn K) ∧
    (¬ ComputablePred fun φ : L.MSSentence ↦ φ.IsPrenexEA ∧ φ.ValidOn K) ∧
    (¬ ComputablePred fun φ : L.MSSentence ↦ φ.ValidOn K) :=
  have hAIA : ¬ ComputablePred fun φ : {ψ : L.MSSentence // ψ.IsAIA} ↦ φ.1.ValidOn K :=
    fun hc ↦ hP (hc.computable_of_manyOneReducible hred)
  ⟨not_computablePred_validOn_isPrenexAE_subtype hK hAIA,
   not_computablePred_validOn_isPrenexAE_setOf hK hAIA,
   not_computablePred_validOn_isPrenexEA_subtype hK hAIA,
   not_computablePred_validOn_isPrenexEA_setOf hK hAIA,
   not_computablePred_validOn hAIA⟩

end Transfer
end UndecidabilityTransfer
end FirstOrder.MSLanguage
