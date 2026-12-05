module

public import PaperLib.Logic.ReverseMathematics.KleeneRecursionRank

/-!
# Kleene Stage Comparison, Gandy Selection, and Total Search

Extends `KleeneRecursionRank` under standard Lean axioms with:
- `stageCmpCode`, `kStageCmp_sound`, `kStageCmp_left`, `kStageCmp_right`, `kStageCmp_iff`,
  `kStageCmp`: Kleene's stage-comparison theorem for `(Fbase, kStageInj Fbase)`;
- `gandySelectCode`, `gandySelectFor`, `gandySelectFor_def`, `kTree_gandySelectFor_iff`,
  `primrec_gandySelectFor_encode`, `kGandySelect_sound`, `kGandySelect`: Gandy's selection theorem;
- `totalSearchCode`, `kleene_total_search_of_min`, `kleene_total_search`: unbounded $\mu$-search
  for total `KTree` codes.

## Main declarations

`stageCmpCode`, `kStageCmp_aux`, `kStageCmp_sound`, `kStageCmp_left`, `kStageCmp_right`,
`kStageCmp_iff`, `kStageCmp`, `gandySelectCode`, `gandySelectFor`, `gandySelectFor_def`,
`kTree_gandySelectFor_iff`, `primrec_gandySelectFor_encode`, `kGandySelect_sound`, `kGandySelect`,
`totalSearchCode`, `kleene_total_search_of_min`, `kleene_total_search`.

## Source correspondence

Standard recursion-theoretic foundations for Kleene's S1--S9 computation trees formalized on
`KleeneS1S9.KCode`, `KleeneS1S9.KStageEval`, `KleeneS1S9.kStageInj`, `KleeneS1S9.KTree`, and
`KleeneS1S9.kRank`.
-/

public section

namespace KleeneS1S9

open scoped Ordinal

private theorem kEncode_pair (c₁ c₂ : KCode) :
    (KCode.pair c₁ c₂).encode = Nat.pair 6 (Nat.pair c₁.encode c₂.encode) := rfl

private theorem kEncode_comp (c₁ c₂ : KCode) :
    (KCode.comp c₁ c₂).encode = Nat.pair 7 (Nat.pair c₁.encode c₂.encode) := rfl

private theorem kEncode_prec (c₁ c₂ : KCode) :
    (KCode.prec c₁ c₂).encode = Nat.pair 8 (Nat.pair c₁.encode c₂.encode) := rfl

private theorem kEncode_s9 : KCode.s9.encode = Nat.pair 9 0 := rfl

private theorem kEncode_s8Base (c : KCode) : (KCode.s8Base c).encode = Nat.pair 10 c.encode := rfl

private theorem kEncode_s8Inj (c : KCode) : (KCode.s8Inj c).encode = Nat.pair 11 c.encode := rfl

private theorem kStageEvalStep_iff (Fbase : (ℕ → ℕ) → ℕ) (α : Ordinal.{0})
    (ih : ∀ β < α, ℕ → ℕ → ℕ → Prop) (e x y : ℕ) :
    KStageEvalStep Fbase α ih e x y ↔
      match KCode.decodeTotal e with
      | .zero => y = 0 | .succ => y = x + 1 | .left => y = x.unpair.1
      | .right => y = x.unpair.2 | .id => y = x | .const n => y = n
      | .pair c₁ c₂ =>
          ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
            ∃ y₁ y₂, ih β₁ hβ₁ c₁.encode x y₁ ∧ ih β₂ hβ₂ c₂.encode x y₂ ∧ y = Nat.pair y₁ y₂
      | .comp c₁ c₂ =>
          ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
            ∃ z, ih β₂ hβ₂ c₂.encode x z ∧ ih β₁ hβ₁ c₁.encode z y
      | .prec c₁ c₂ => match x.unpair.2 with
          | 0 => ∃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ c₁.encode x.unpair.1 y
          | k + 1 =>
              ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
                ∃ r, ih β₁ hβ₁ (KCode.prec c₁ c₂).encode (Nat.pair x.unpair.1 k) r ∧
                  ih β₂ hβ₂ c₂.encode (Nat.pair x.unpair.1 (Nat.pair k r)) y
      | .s9 => ∃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ x.unpair.1 x.unpair.2 y
      | .s8Base c => ∃ (β : Ordinal.{0}) (hβ : β < α) (g : ℕ → ℕ),
          (∀ k : ℕ, ih β hβ c.encode (Nat.pair x k) (g k)) ∧ y = Fbase g
      | .s8Inj c => ∃ (β : Ordinal.{0}) (hβ : β < α) (g : ℕ → ℕ),
          (∀ k : ℕ, ih β hβ c.encode (Nat.pair x k) (g k)) ∧ y = kStageMinPair α ih g :=
  Iff.rfl

section StageComparison

private def kTag (e : ℕ) : ℕ := (KCode.decodeTotal e).encode.unpair.1

private def kSub (e : ℕ) : ℕ := (KCode.decodeTotal e).encode.unpair.2

private def kSub₁ (e : ℕ) : ℕ := (kSub e).unpair.1

private def kSub₂ (e : ℕ) : ℕ := (kSub e).unpair.2

private theorem p_kTag : Primrec kTag :=
  (Primrec.fst.comp Primrec.unpair).comp (KCode.primrec_encode.comp KCode.primrec_decodeTotal)

private theorem p_kSub : Primrec kSub :=
  (Primrec.snd.comp Primrec.unpair).comp (KCode.primrec_encode.comp KCode.primrec_decodeTotal)

private theorem p_kSub₁ : Primrec kSub₁ := (Primrec.fst.comp Primrec.unpair).comp p_kSub

private theorem p_kSub₂ : Primrec kSub₂ := (Primrec.snd.comp Primrec.unpair).comp p_kSub

private def disp7Sel (cB cP cC cP0 cPS c9 c8 : KCode) (e x : ℕ) : KCode :=
  let t := kTag e
  if t ≤ 5 then cB else if t = 6 then cP else if t = 7 then cC
  else if t = 8 then if x.unpair.2 = 0 then cP0 else cPS else if t = 9 then c9 else c8

private theorem p_disp7Sel {getE getX : ℕ → ℕ} (hE : Primrec getE) (hX : Primrec getX)
    (cB cP cC cP0 cPS c9 c8 : KCode) :
    Primrec (fun z ↦ (disp7Sel cB cP cC cP0 cPS c9 c8 (getE z) (getX z)).encode) := by
  have ht := p_kTag.comp hE; have hx := (Primrec.snd.comp Primrec.unpair).comp hX
  exact (Primrec.ite (Primrec.nat_le.comp ht (.const 5)) (.const cB.encode) <|
    Primrec.ite (Primrec.eq.comp ht (.const 6)) (.const cP.encode) <|
    Primrec.ite (Primrec.eq.comp ht (.const 7)) (.const cC.encode) <|
    Primrec.ite (Primrec.eq.comp ht (.const 8))
      (Primrec.ite (Primrec.eq.comp hx (.const 0)) (.const cP0.encode) (.const cPS.encode)) <|
    Primrec.ite (Primrec.eq.comp ht (.const 9)) (.const c9.encode) (.const c8.encode)).of_eq
      fun z ↦ by dsimp only [disp7Sel]; split_ifs <;> rfl

private noncomputable def kDispatch7 (getE getX : ℕ → ℕ) (hE : Primrec getE) (hX : Primrec getX)
    (cB cP cC cP0 cPS c9 c8 : KCode) : KCode :=
  kDispatch (fun z ↦ disp7Sel cB cP cC cP0 cPS c9 c8 (getE z) (getX z))
    (p_disp7Sel hE hX cB cP cC cP0 cPS c9 c8)

private theorem kTree_kDispatch7_iff {getE getX : ℕ → ℕ} {hE : Primrec getE} {hX : Primrec getX}
    {cB cP cC cP0 cPS c9 c8 : KCode} {Fbase Finj : (ℕ → ℕ) → ℕ} {z y} :
    KTree Fbase Finj (kDispatch7 getE getX hE hX cB cP cC cP0 cPS c9 c8).encode z y ↔
      KTree Fbase Finj (disp7Sel cB cP cC cP0 cPS c9 c8 (getE z) (getX z)).encode z y :=
  kTree_kDispatch_iff _

private noncomputable def flipBitCode : KCode :=
  primrecCode (Primrec.nat_sub.comp (.const 1) Primrec.id)

private theorem kTree_flipBit_iff {c : KCode} {Fbase Finj : (ℕ → ℕ) → ℕ} {x y} :
    KTree Fbase Finj (KCode.comp flipBitCode c).encode x y ↔
      ∃ v, KTree Fbase Finj c.encode x v ∧ y = 1 - v := by
  simp only [KTree.comp_iff, flipBitCode, kTree_primrecCode_iff]; rfl

private theorem p_fst : Primrec (fun z : ℕ ↦ z.unpair.1) := Primrec.fst.comp Primrec.unpair

private theorem p_snd : Primrec (fun z : ℕ ↦ z.unpair.2) := Primrec.snd.comp Primrec.unpair

private theorem p_snd_fst : Primrec (fun z : ℕ ↦ z.unpair.2.unpair.1) := p_fst.comp p_snd

private theorem p_snd_snd : Primrec (fun z : ℕ ↦ z.unpair.2.unpair.2) := p_snd.comp p_snd

private theorem p_snd_snd_fst : Primrec (fun z : ℕ ↦ z.unpair.2.unpair.2.unpair.1) :=
  p_fst.comp p_snd_snd

private theorem p_snd_snd_snd : Primrec (fun z : ℕ ↦ z.unpair.2.unpair.2.unpair.2) :=
  p_snd.comp p_snd_snd

private theorem prPair {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun z ↦ Nat.pair (f z) (g z)) := Primrec₂.natPair.comp hf hg

private theorem prWrap {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec (fun z ↦ Nat.pair z.unpair.1 (Nat.pair z.unpair.2.unpair.1 (f z))) :=
  prPair p_fst (prPair p_snd_fst hf)

private theorem prWrap0 {f : ℕ → ℕ} (hf : Primrec f) : Primrec (fun z ↦
    Nat.pair z.unpair.1.unpair.1 (Nat.pair z.unpair.1.unpair.2.unpair.1 (f z))) :=
  prPair (p_fst.comp p_fst) (prPair (p_snd_fst.comp p_fst) hf)

private noncomputable def cmpRightCode : KCode :=
  let s1 := p_kSub₁.comp p_snd_snd_fst; let s2 := p_kSub₂.comp p_snd_snd_fst
  let x2a := p_fst.comp p_snd_snd_snd
  let prev := Primrec.nat_sub.comp (p_snd.comp p_snd_snd_snd) (.const 1)
  let hS9 := prWrap p_snd_snd_snd; let hPrec0 := prWrap (prPair s1 x2a)
  let hPair1 := prWrap (prPair s1 p_snd_snd_snd); let hPair2 := prWrap (prPair s2 p_snd_snd_snd)
  let hCompEval := prPair s2 p_snd_snd_snd
  let hComp2 := prWrap0 (prPair (p_kSub₁.comp (p_snd_snd_fst.comp p_fst)) p_snd)
  let hPrecPrev := prWrap (prPair p_snd_snd_fst (prPair x2a prev))
  let hPrecEval := prPair p_snd_snd_fst (prPair x2a prev)
  let hPrecStep := prWrap0 (prPair (p_kSub₂.comp (p_snd_snd_fst.comp p_fst)) (prPair
    (p_fst.comp (p_snd_snd_snd.comp p_fst)) (prPair (Primrec.nat_sub.comp
      (p_snd.comp (p_snd_snd_snd.comp p_fst)) (.const 1)) p_snd)))
  let hS8Body := prWrap0 (prPair (p_kSub.comp (p_snd_snd_fst.comp p_fst))
    (prPair (p_snd_snd_snd.comp p_fst) p_snd))
  kDispatch7 (fun z ↦ z.unpair.2.unpair.2.unpair.1) (fun z ↦ z.unpair.2.unpair.2.unpair.2)
    p_snd_snd_fst p_snd_snd_snd (.const 1) (kIfZero (kCall hPair1) (.const 0) (kCall hPair2))
    (kIfZero (kCall hPair2) (.const 0) (kLet (kCall hCompEval) (kCall hComp2)))
    (kCall hPrec0)
    (kIfZero (kCall hPrecPrev) (.const 0) (kLet (kCall hPrecEval) (kCall hPrecStep)))
    (kCall hS9) (kExists2Shift (kCall hS8Body))

private theorem prCr {f : ℕ → ℕ} (hf : Primrec f) : Primrec (fun z ↦
    Nat.pair cmpRightCode.encode (Nat.pair z.unpair.1 (Nat.pair (f z) z.unpair.2.unpair.2))) :=
  prPair (.const cmpRightCode.encode) (prPair p_fst (prPair hf p_snd_snd))

private theorem prCr0 {f : ℕ → ℕ} (hf : Primrec f) : Primrec (fun z ↦
    Nat.pair cmpRightCode.encode
      (Nat.pair z.unpair.1.unpair.1 (Nat.pair (f z) z.unpair.1.unpair.2.unpair.2))) :=
  prPair (.const cmpRightCode.encode) (prPair (p_fst.comp p_fst) (prPair hf (p_snd_snd.comp p_fst)))

private theorem prChk {e : ℕ → ℕ} (he : Primrec e) :
    Primrec (fun z ↦ if kTag (e z) ≤ 5 then 0 else 1) :=
  Primrec.ite (Primrec.nat_le.comp (p_kTag.comp he) (.const 5)) (.const 0) (.const 1)

private noncomputable def stageCmpBody : KCode :=
  let pE1 := p_fst.comp p_snd_fst; let pX1 := p_snd.comp p_snd_fst
  let x1a := p_fst.comp pX1; let prev := Primrec.nat_sub.comp (p_snd.comp pX1) (.const 1)
  let hS9 := prCr pX1; let hPrec0 := prCr (prPair (p_kSub₁.comp pE1) x1a)
  let hPair1 := prCr (prPair (p_kSub₁.comp pE1) pX1)
  let hPair2 := prCr (prPair (p_kSub₂.comp pE1) pX1)
  let hCompEval := prPair (p_kSub₂.comp pE1) pX1
  let hComp2 := prCr0 (prPair (p_kSub₁.comp (pE1.comp p_fst)) p_snd)
  let hPrecPrev := prCr (prPair pE1 (prPair x1a prev))
  let hPrecEval := prPair pE1 (prPair x1a prev)
  let hPrecStep := prCr0 (prPair (p_kSub₂.comp (pE1.comp p_fst)) (prPair (p_fst.comp
    (pX1.comp p_fst)) (prPair (Primrec.nat_sub.comp (p_snd.comp (pX1.comp p_fst)) (.const 1))
      p_snd)))
  let hS8Body := prCr0 (prPair (p_kSub.comp (pE1.comp p_fst)) (prPair (pX1.comp p_fst) p_snd))
  let nonBase := kDispatch7 (fun z ↦ z.unpair.2.unpair.1.unpair.1)
    (fun z ↦ z.unpair.2.unpair.1.unpair.2) pE1 pX1 (.const 0)
    (kIfZero (kCall hPair1) (kCall hPair2) (.const 1))
    (kIfZero (kCall hPair2) (kLet (kCall hCompEval) (kCall hComp2)) (.const 1)) (kCall hPrec0)
    (kIfZero (kCall hPrecPrev) (kLet (kCall hPrecEval) (kCall hPrecStep)) (.const 1))
    (kCall hS9) (.comp flipBitCode (kExists2Shift (.comp flipBitCode (kCall hS8Body))))
  kIfZero (primrecCode (prChk pE1)) (.const 0)
    (kIfZero (primrecCode (prChk p_snd_snd_fst)) (.const 1) nonBase)

/-- Syntactic Kleene S1–S9 stage-comparison code, oracle-independent. -/
noncomputable def stageCmpCode : KCode := kleeneFixCode stageCmpBody.encode

private theorem kStageEval_primrecCode_eq {f : ℕ → ℕ} (hf : Primrec f)
    {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {x y}
    (h : KStageEval Fbase β (primrecCode hf).encode x y) : y = f x :=
  let ⟨_, _, hγ⟩ := kTree_iff_exists_stage.mp (kTree_primrecCode hf x); KStageEval.det_two h hγ

private theorem kStageEval_id_eq {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {x y}
    (h : KStageEval Fbase β KCode.id.encode x y) : y = x := by
  rw [KStageEval_eq, kStageEvalStep_iff] at h; simpa using h

private theorem kStageEval_const_eq {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {n x y}
    (h : KStageEval Fbase β (KCode.const n).encode x y) : y = n := by
  rw [KStageEval_eq, kStageEvalStep_iff] at h; simpa using h

private theorem kStageEval_right_eq {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {x y}
    (h : KStageEval Fbase β KCode.right.encode x y) : y = x.unpair.2 := by
  rw [KStageEval_eq, kStageEvalStep_iff] at h; simpa using h

private theorem kStageEval_pair_inv {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {c₁ c₂ : KCode}
    {x y} (h : KStageEval Fbase β (KCode.pair c₁ c₂).encode x y) :
    ∃ β₁ < β, ∃ β₂ < β, ∃ y₁ y₂, KStageEval Fbase β₁ c₁.encode x y₁ ∧
      KStageEval Fbase β₂ c₂.encode x y₂ ∧ y = Nat.pair y₁ y₂ := by
  rw [KStageEval_eq, kStageEvalStep_iff] at h; simpa using h

private theorem kStageEval_comp_inv {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {c₁ c₂ : KCode}
    {x y} (h : KStageEval Fbase β (KCode.comp c₁ c₂).encode x y) :
    ∃ β₁ < β, ∃ β₂ < β, ∃ z, KStageEval Fbase β₂ c₂.encode x z ∧
      KStageEval Fbase β₁ c₁.encode z y := by
  rw [KStageEval_eq, kStageEvalStep_iff] at h; simpa using h

private theorem kStageEval_s9_inv {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {x y}
    (h : KStageEval Fbase β KCode.s9.encode x y) :
    ∃ γ < β, KStageEval Fbase γ x.unpair.1 x.unpair.2 y := by
  rw [KStageEval_eq, kStageEvalStep_iff] at h; simpa using h

private theorem kStageEval_smn_inv {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {c : KCode} {a x y}
    (h : KStageEval Fbase β (KCode.smn c a).encode x y) :
    ∃ γ < β, KStageEval Fbase γ c.encode (Nat.pair a x) y := by
  obtain ⟨β₁, hβ₁, _, _, _, hz, hc⟩ := kStageEval_comp_inv h
  obtain ⟨_, _, _, _, _, _, h₁, h₂, hp⟩ := kStageEval_pair_inv hz
  rw [hp, kStageEval_const_eq h₁, kStageEval_id_eq h₂] at hc; exact ⟨β₁, hβ₁, hc⟩

private theorem kStageEval_kleeneFixCode_inv {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {e x y}
    (h : KStageEval Fbase β (kleeneFixCode e).encode x y) :
    ∃ γ < β, KStageEval Fbase γ e (Nat.pair (kleeneFixCode e).encode x) y := by
  obtain ⟨γ₁, hγ₁, h₁⟩ := kStageEval_smn_inv h; obtain ⟨γ₂, hγ₂, h₂⟩ := kStageEval_smn_inv h₁
  obtain ⟨β₁, hβ₁, _, _, _, hz, hs9⟩ := kStageEval_comp_inv h₂
  rw [kStageEval_primrecCode_eq _ hz] at hs9; obtain ⟨γ₃, hγ₃, h₃⟩ := kStageEval_s9_inv hs9
  simp only [Nat.unpair_pair, recStepEncode_def, KCode.decodeTotal_encode] at h₃
  exact ⟨γ₃, lt_trans hγ₃ (lt_trans hβ₁ (lt_trans hγ₂ hγ₁)), h₃⟩

private theorem kStageEval_kDispatch_inv {f : ℕ → KCode} (hf : Primrec (fun x ↦ (f x).encode))
    {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {x y}
    (h : KStageEval Fbase β (kDispatch f hf).encode x y) :
    ∃ γ < β, KStageEval Fbase γ (f x).encode x y := by
  obtain ⟨β₁, hβ₁, _, _, _, hz, hs9⟩ := kStageEval_comp_inv h
  obtain ⟨_, _, _, _, _, _, h₁, h₂, hp⟩ := kStageEval_pair_inv hz
  rw [hp, kStageEval_primrecCode_eq hf h₁, kStageEval_id_eq h₂] at hs9
  obtain ⟨γ, hγ, hg⟩ := kStageEval_s9_inv hs9; simp only [Nat.unpair_pair] at hg
  exact ⟨γ, lt_trans hγ hβ₁, hg⟩

private theorem kStageEval_kCall_inv {f : ℕ → ℕ} (hf : Primrec f) {Fbase : (ℕ → ℕ) → ℕ}
    {β : Ordinal.{0}} {x y} (h : KStageEval Fbase β (kCall hf).encode x y) :
    ∃ γ < β, KStageEval Fbase γ (f x).unpair.1 (f x).unpair.2 y := by
  obtain ⟨β₁, hβ₁, _, _, _, hz, hs9⟩ := kStageEval_comp_inv h
  rw [kStageEval_primrecCode_eq hf hz] at hs9
  obtain ⟨γ, hγ, hg⟩ := kStageEval_s9_inv hs9; exact ⟨γ, lt_trans hγ hβ₁, hg⟩

private theorem kStageEval_kIfZero_inv {cCond cZero cNonzero : KCode} {Fbase : (ℕ → ℕ) → ℕ}
    {β : Ordinal.{0}} {x y} (h : KStageEval Fbase β (kIfZero cCond cZero cNonzero).encode x y) :
    ∃ β₁ < β, ∃ β₂ < β, ∃ b : ℕ, KStageEval Fbase β₁ cCond.encode x b ∧
      ((b = 0 ∧ KStageEval Fbase β₂ cZero.encode x y) ∨
       (b ≠ 0 ∧ KStageEval Fbase β₂ cNonzero.encode x y)) := by
  obtain ⟨βa, hβa, βb, hβb, _, hz, hs⟩ := kStageEval_comp_inv h
  obtain ⟨βc, hβc, _, _, b, _, hc, hid, hp1⟩ := kStageEval_pair_inv hz
  obtain ⟨βs, hβs, _, _, _, hw, hs9⟩ := kStageEval_comp_inv hs
  obtain ⟨_, _, _, _, _, _, hsel, hrt, hp2⟩ := kStageEval_pair_inv hw
  rw [hp2, kStageEval_primrecCode_eq _ hsel, kStageEval_right_eq hrt, hp1,
    kStageEval_id_eq hid] at hs9
  obtain ⟨γ, hγ, hg⟩ := kStageEval_s9_inv hs9; simp only [Nat.unpair_pair] at hg
  refine ⟨βc, lt_trans hβc hβb, γ, lt_trans hγ (lt_trans hβs hβa), b, hc, ?_⟩
  by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] at hg
  · exact .inl ⟨hb, hg⟩
  · exact .inr ⟨hb, hg⟩

private theorem kStageEval_kLet_inv {cFirst cSecond : KCode} {Fbase : (ℕ → ℕ) → ℕ}
    {β : Ordinal.{0}} {x y} (h : KStageEval Fbase β (kLet cFirst cSecond).encode x y) :
    ∃ β₁ < β, ∃ β₂ < β, ∃ z, KStageEval Fbase β₁ cFirst.encode x z ∧
      KStageEval Fbase β₂ cSecond.encode (Nat.pair x z) y := by
  obtain ⟨β₂, hβ₂, βp, hβp, _, hw, h₂⟩ := kStageEval_comp_inv h
  obtain ⟨_, _, β₁, hβ₁, _, z, hid, h₁, hp⟩ := kStageEval_pair_inv hw
  rw [hp, kStageEval_id_eq hid] at h₂; exact ⟨β₁, lt_trans hβ₁ hβp, β₂, hβ₂, z, h₁, h₂⟩

private theorem kStageEval_flipBit_inv {c : KCode} {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}}
    {x y} (h : KStageEval Fbase β (KCode.comp flipBitCode c).encode x y) :
    ∃ γ < β, ∃ v, KStageEval Fbase γ c.encode x v ∧ y = 1 - v := by
  obtain ⟨_, _, γ, hγ, v, hv, hf⟩ := kStageEval_comp_inv h
  exact ⟨γ, hγ, v, hv, kStageEval_primrecCode_eq _ hf⟩

private theorem kStageEval_kExists2Shift_inv {cBody : KCode} {Fbase : (ℕ → ℕ) → ℕ}
    (hEx : HasExists2Prefix Fbase) {β : Ordinal.{0}} {x y}
    (h : KStageEval Fbase β (kExists2Shift cBody).encode x y) :
    ∃ g : ℕ → ℕ, (∀ k : ℕ, ∃ γ < β, KStageEval Fbase γ cBody.encode (Nat.pair x k) (g k)) ∧
      y = kleeneExists2 g := by
  rw [kExists2Shift_def, KStageEval_eq] at h
  simp only [kStageEvalStep_iff, KCode.decodeTotal_encode] at h
  rcases h with ⟨γ, hγ, hseq, hhg, rfl⟩
  have h0 : hseq 0 = 0 := by
    obtain ⟨_, _, hδ⟩ := kStageEval_kDispatch_inv _ (hhg 0)
    simp only [Nat.unpair_pair, ↓reduceIte] at hδ; rw [KStageEval_eq, kStageEvalStep_iff] at hδ
    simpa using hδ
  refine ⟨fun k ↦ hseq (k + 1), fun k ↦ ?_,
    (congrArg Fbase <|
      (funext fun | 0 => h0 | _ + 1 => rfl :
        hseq = fun k ↦ match k with | 0 => 0 | k + 1 => hseq (k + 1))).trans
      (hEx.apply (fun k ↦ hseq (k + 1)))⟩
  obtain ⟨δ₁, hδ₁, hδ⟩ := kStageEval_kDispatch_inv _ (hhg (k + 1))
  simp only [Nat.unpair_pair, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hδ
  obtain ⟨δ₂, hδ₂, _, _, _, hz, hc⟩ := kStageEval_comp_inv hδ
  rw [kStageEval_primrecCode_eq _ hz] at hc; simp only [Nat.unpair_pair, Nat.add_sub_cancel] at hc
  exact ⟨δ₂, lt_trans hδ₂ (lt_trans hδ₁ hγ), hc⟩

private theorem kRank_le_omega_one {Fbase : (ℕ → ℕ) → ℕ} (e x : ℕ) : kRank Fbase e x ≤ ω₁ :=
  (em (∃ y : ℕ, KEval Fbase e x y)).elim (fun h ↦ (kRank_lt_omega_one_iff.mpr h).le)
    fun h ↦ (kRank_eq_omega_one_of_not_converges (not_exists.mp h)).le

private theorem kRank_pair_sub {Fbase : (ℕ → ℕ) → ℕ} {e x} {d₁ d₂ : KCode}
    (he : e = (KCode.pair d₁ d₂).encode) (h : ∃ y, KEval Fbase e x y) :
    kRank Fbase d₁.encode x < kRank Fbase e x ∧ kRank Fbase d₂.encode x < kRank Fbase e x := by
  subst he; obtain ⟨_, _, h₁, h₂, _⟩ := KTree.pair_iff.mp (kTree_iff_kEval.mpr h.choose_spec)
  rw [kRank_pair (kTree_iff_kEval.mp h₁) (kTree_iff_kEval.mp h₂)]
  exact ⟨Order.lt_succ_of_le (le_max_left _ _), Order.lt_succ_of_le (le_max_right _ _)⟩

private theorem kRank_comp_sub {Fbase : (ℕ → ℕ) → ℕ} {e x} {d₁ d₂ : KCode}
    (he : e = (KCode.comp d₁ d₂).encode) (h : ∃ y, KEval Fbase e x y) :
    ∃ z, KEval Fbase d₂.encode x z ∧
      kRank Fbase d₂.encode x < kRank Fbase e x ∧ kRank Fbase d₁.encode z < kRank Fbase e x := by
  subst he; obtain ⟨z, hz, hy⟩ := KTree.comp_iff.mp (kTree_iff_kEval.mpr h.choose_spec)
  have kez := kTree_iff_kEval.mp hz; rw [kRank_comp kez (kTree_iff_kEval.mp hy)]
  exact ⟨z, kez, Order.lt_succ_of_le (le_max_left _ _), Order.lt_succ_of_le (le_max_right _ _)⟩

private theorem kRank_prec0_sub {Fbase : (ℕ → ℕ) → ℕ} {e a} {d₁ d₂ : KCode}
    (he : e = (KCode.prec d₁ d₂).encode) (h : ∃ y, KEval Fbase e (Nat.pair a 0) y) :
    kRank Fbase d₁.encode a < kRank Fbase e (Nat.pair a 0) := by
  subst he; rw [kRank_prec_zero (kTree_iff_kEval.mp (KTree.prec_zero_iff.mp
    (kTree_iff_kEval.mpr h.choose_spec)))]; exact Order.lt_succ _

private theorem kRank_precS_sub {Fbase : (ℕ → ℕ) → ℕ} {e a k} {d₁ d₂ : KCode}
    (he : e = (KCode.prec d₁ d₂).encode) (h : ∃ y, KEval Fbase e (Nat.pair a (k + 1)) y) :
    ∃ r, KEval Fbase e (Nat.pair a k) r ∧
      kRank Fbase e (Nat.pair a k) < kRank Fbase e (Nat.pair a (k + 1)) ∧
      kRank Fbase d₂.encode (Nat.pair a (Nat.pair k r)) < kRank Fbase e (Nat.pair a (k + 1)) := by
  subst he; obtain ⟨r, hr, hy⟩ := KTree.prec_succ_iff.mp (kTree_iff_kEval.mpr h.choose_spec)
  have ker := kTree_iff_kEval.mp hr; rw [kRank_prec_succ ker (kTree_iff_kEval.mp hy)]
  exact ⟨r, ker, Order.lt_succ_of_le (le_max_left _ _), Order.lt_succ_of_le (le_max_right _ _)⟩

private theorem kRank_s9_sub {Fbase : (ℕ → ℕ) → ℕ} {e a b} (he : e = KCode.s9.encode)
    (h : ∃ y, KEval Fbase e (Nat.pair a b) y) :
    kRank Fbase a b < kRank Fbase e (Nat.pair a b) := by
  subst he; have key := kTree_iff_kEval.mp (KTree.s9_iff.mp (kTree_iff_kEval.mpr h.choose_spec))
  simp only [Nat.unpair_pair] at key; rw [kRank_s9 key]; exact Order.lt_succ _

private theorem kRank_pair_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {x} {r : Ordinal.{0}}
    (hr : r < ω₁) : r < kRank Fbase (KCode.pair c₁ c₂).encode x ↔
      r ≤ kRank Fbase c₁.encode x ∨ r ≤ kRank Fbase c₂.encode x :=
  ⟨fun hlt ↦ by_contra fun h ↦ by
    push Not at h; have ⟨_, u₁⟩ := kRank_lt_omega_one_iff.mp (lt_trans h.1 hr)
    have ⟨_, u₂⟩ := kRank_lt_omega_one_iff.mp (lt_trans h.2 hr)
    exact not_le_of_gt (kRank_pair u₁ u₂ ▸ hlt) (Order.succ_le_iff.mpr (max_lt h.1 h.2)),
   fun h ↦ by_contra fun hle ↦ by
    push Not at hle
    obtain ⟨h₁, h₂⟩ := kRank_pair_sub rfl (kRank_lt_omega_one_iff.mp (lt_of_le_of_lt hle hr))
    exact h.elim (fun h ↦ not_le_of_gt (lt_of_lt_of_le h₁ hle) h)
      fun h ↦ not_le_of_gt (lt_of_lt_of_le h₂ hle) h⟩

private theorem kRank_one_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {e x e' x'} {r : Ordinal.{0}}
    (hr : r < ω₁)
    (heq : ∀ y, KEval Fbase e' x' y → kRank Fbase e x = Order.succ (kRank Fbase e' x'))
    (hsub : (∃ y, KEval Fbase e x y) → kRank Fbase e' x' < kRank Fbase e x) :
    r < kRank Fbase e x ↔ r ≤ kRank Fbase e' x' :=
  ⟨fun hlt ↦ by_contra fun h₁ ↦ by
    push Not at h₁; obtain ⟨_, hy⟩ := kRank_lt_omega_one_iff.mp (lt_trans h₁ hr)
    exact not_le_of_gt (heq _ hy ▸ hlt) (Order.succ_le_iff.mpr h₁),
   fun h ↦ by_contra fun hle ↦ by
    push Not at hle
    exact not_le_of_gt
      (lt_of_lt_of_le (hsub (kRank_lt_omega_one_iff.mp (lt_of_le_of_lt hle hr))) hle) h⟩

private theorem kRank_seq_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {e x e₁ x₁} {e₂ x₂ : ℕ → ℕ}
    {r : Ordinal.{0}} (hr : r < ω₁)
    (heq : ∀ z y, KEval Fbase e₁ x₁ z → KEval Fbase (e₂ z) (x₂ z) y →
      kRank Fbase e x = Order.succ (max (kRank Fbase e₁ x₁) (kRank Fbase (e₂ z) (x₂ z))))
    (hsub : (∃ y, KEval Fbase e x y) → ∃ z, KEval Fbase e₁ x₁ z ∧
      kRank Fbase e₁ x₁ < kRank Fbase e x ∧ kRank Fbase (e₂ z) (x₂ z) < kRank Fbase e x) :
    r < kRank Fbase e x ↔
      r ≤ kRank Fbase e₁ x₁ ∨ ∃ z : ℕ, KEval Fbase e₁ x₁ z ∧ r ≤ kRank Fbase (e₂ z) (x₂ z) := by
  refine ⟨fun hlt ↦ (em (r ≤ kRank Fbase e₁ x₁)).elim .inl fun h₁ ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := kRank_lt_omega_one_iff.mp (lt_trans (lt_of_not_ge h₁) hr)
    refine .inr ⟨z, hz, by_contra fun h₂ ↦ ?_⟩
    obtain ⟨_, hy⟩ := kRank_lt_omega_one_iff.mp (lt_trans (lt_of_not_ge h₂) hr)
    exact not_le_of_gt (heq _ _ hz hy ▸ hlt)
      (Order.succ_le_iff.mpr (max_lt (lt_of_not_ge h₁) (lt_of_not_ge h₂)))
  · rintro (h₁ | ⟨z, hz, h₂⟩) <;> by_contra! hle <;>
      obtain ⟨z', hz', hd1, hd2⟩ := hsub (kRank_lt_omega_one_iff.mp (lt_of_le_of_lt hle hr))
    · exact not_le_of_gt (lt_of_lt_of_le hd1 hle) h₁
    · obtain rfl : z' = z := KEval.det hz' hz; exact not_le_of_gt (lt_of_lt_of_le hd2 hle) h₂

private theorem kRank_comp_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {x} {r : Ordinal.{0}}
    (hr : r < ω₁) : r < kRank Fbase (KCode.comp c₁ c₂).encode x ↔
      r ≤ kRank Fbase c₂.encode x ∨
        ∃ z : ℕ, KEval Fbase c₂.encode x z ∧ r ≤ kRank Fbase c₁.encode z :=
  kRank_seq_lt_iff hr (fun _ _ hz hy ↦ kRank_comp hz hy) (kRank_comp_sub rfl)

private theorem kRank_prec_zero_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {a} {r : Ordinal.{0}}
    (hr : r < ω₁) :
    r < kRank Fbase (KCode.prec c₁ c₂).encode (Nat.pair a 0) ↔ r ≤ kRank Fbase c₁.encode a :=
  kRank_one_lt_iff hr (fun _ hy ↦ kRank_prec_zero hy) (kRank_prec0_sub rfl)

private theorem kRank_prec_succ_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {a k}
    {r : Ordinal.{0}} (hr : r < ω₁) :
    r < kRank Fbase (KCode.prec c₁ c₂).encode (Nat.pair a (k + 1)) ↔
      r ≤ kRank Fbase (KCode.prec c₁ c₂).encode (Nat.pair a k) ∨
        ∃ r₀ : ℕ, KEval Fbase (KCode.prec c₁ c₂).encode (Nat.pair a k) r₀ ∧
          r ≤ kRank Fbase c₂.encode (Nat.pair a (Nat.pair k r₀)) :=
  kRank_seq_lt_iff hr (fun _ _ hr₀ hy ↦ kRank_prec_succ hr₀ hy) (kRank_precS_sub rfl)

private theorem kRank_s9_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {e' x'} {r : Ordinal.{0}} (hr : r < ω₁) :
    r < kRank Fbase KCode.s9.encode (Nat.pair e' x') ↔ r ≤ kRank Fbase e' x' :=
  kRank_one_lt_iff hr (fun _ hy ↦ kRank_s9 hy) (kRank_s9_sub rfl)

private abbrev S8Spec (Fbase : (ℕ → ℕ) → ℕ) (e : ℕ) (d : KCode) (x : ℕ) : Prop :=
  (∀ g : ℕ → ℕ, (∀ k, KEval Fbase d.encode (Nat.pair x k) (g k)) → (∃ y, KEval Fbase e x y) ∧
    kRank Fbase e x = Order.succ (⨆ k, kRank Fbase d.encode (Nat.pair x k))) ∧
  (∀ y, KEval Fbase e x y → ∃ g : ℕ → ℕ, ∀ k, KEval Fbase d.encode (Nat.pair x k) (g k))

private theorem kRank_s8_lt_iff {Fbase : (ℕ → ℕ) → ℕ} {e x} {d : KCode} (hs : S8Spec Fbase e d x)
    {r : Ordinal.{0}} (hr : r < ω₁) (hlim : ¬ Order.IsSuccLimit r) :
    r < kRank Fbase e x ↔ ∃ k : ℕ, r ≤ kRank Fbase d.encode (Nat.pair x k) := by
  rw [← not_le]; refine ⟨fun hnot ↦ by_contra fun hall ↦ ?_, fun ⟨k, hk⟩ hle ↦ ?_⟩
  · push Not at hall; choose g hg using fun k ↦ kRank_lt_omega_one_iff.mp (lt_trans (hall k) hr)
    rw [(hs.1 g hg).2, Order.succ_le_iff] at hnot
    exact absurd ((le_iSup_iff_exists_le_of_not_isSuccLimit hlim _).mp
      (le_of_not_gt hnot)).choose_spec (not_le_of_gt (hall _))
  · obtain ⟨y, hy⟩ := kRank_lt_omega_one_iff.mp (lt_of_le_of_lt hle hr)
    obtain ⟨g, hg⟩ := hs.2 y hy; rw [(hs.1 g hg).2, Order.succ_le_iff] at hle
    exact not_le_of_gt (lt_of_le_of_lt (Ordinal.le_iSup _ k) hle) hk

private theorem dec_eq {e} {c : KCode} (hc : c ≠ .zero) (h : KCode.decodeTotal e = c) :
    e = c.encode := (KCode.decodeTotal_eq_iff_of_ne_zero hc).mp h

private theorem kSub_pair {e} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .pair d₁ d₂) :
    kSub₁ e = d₁.encode ∧ kSub₂ e = d₂.encode := by
  simp [kSub₁, kSub₂, kSub, h, kEncode_pair]

private theorem kSub_comp {e} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .comp d₁ d₂) :
    kSub₁ e = d₁.encode ∧ kSub₂ e = d₂.encode := by
  simp [kSub₁, kSub₂, kSub, h, kEncode_comp]

private theorem kSub_prec {e} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .prec d₁ d₂) :
    kSub₁ e = d₁.encode ∧ kSub₂ e = d₂.encode := by
  simp [kSub₁, kSub₂, kSub, h, kEncode_prec]

private theorem kSub_s8Base {e} {d : KCode} (h : KCode.decodeTotal e = .s8Base d) :
    kSub e = d.encode := by simp [kSub, h, kEncode_s8Base]

private theorem kSub_s8Inj {e} {d : KCode} (h : KCode.decodeTotal e = .s8Inj d) :
    kSub e = d.encode := by simp [kSub, h, kEncode_s8Inj]

private theorem kTag_eq {e} {c : KCode} (h : KCode.decodeTotal e = c) :
    kTag e = c.encode.unpair.1 := by simp [kTag, h]
section
variable {cB cP cC cP0 cPS c9 c8 : KCode}
private theorem disp7Sel_base {e x} (h : isBaseCode (KCode.decodeTotal e) = true) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = cB := by simp [disp7Sel, kTag, isBaseCode_iff_tag.mp h]

private theorem disp7Sel_pair {e x} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .pair d₁ d₂) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = cP := by simp [disp7Sel, kTag_eq h, kEncode_pair]

private theorem disp7Sel_comp {e x} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .comp d₁ d₂) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = cC := by simp [disp7Sel, kTag_eq h, kEncode_comp]

private theorem disp7Sel_prec0 {e x} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .prec d₁ d₂)
    (hx : x.unpair.2 = 0) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = cP0 := by simp [disp7Sel, kTag_eq h, kEncode_prec, hx]

private theorem disp7Sel_precS {e x} {d₁ d₂ : KCode} (h : KCode.decodeTotal e = .prec d₁ d₂)
    (hx : x.unpair.2 ≠ 0) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = cPS := by simp [disp7Sel, kTag_eq h, kEncode_prec, hx]

private theorem disp7Sel_s9 {e x} (h : KCode.decodeTotal e = .s9) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = c9 := by simp [disp7Sel, kTag_eq h, kEncode_s9]

private theorem disp7Sel_s8 {e x} (ht : kTag e = 10 ∨ kTag e = 11) :
    disp7Sel cB cP cC cP0 cPS c9 c8 e x = c8 := by rcases ht with h | h <;> simp [disp7Sel, h]
end
private theorem kRank_s8Base_spec {Fbase : (ℕ → ℕ) → ℕ} {e x} {d : KCode}
    (h : KCode.decodeTotal e = .s8Base d) : S8Spec Fbase e d x :=
  have he := dec_eq (by simp) h
  ⟨fun g hg ↦ ⟨⟨Fbase g, he ▸ kTree_iff_kEval.mp (KTree.s8Base fun k ↦ kTree_iff_kEval.mpr (hg k))⟩,
    he ▸ kRank_s8Base hg⟩, fun _ hy ↦
    let ⟨g, hg, _⟩ := KTree.s8Base_iff.mp (kTree_iff_kEval.mpr (he ▸ hy))
    ⟨g, fun k ↦ kTree_iff_kEval.mp (hg k)⟩⟩

private theorem kRank_s8Inj_spec {Fbase : (ℕ → ℕ) → ℕ} {e x} {d : KCode}
    (h : KCode.decodeTotal e = .s8Inj d) : S8Spec Fbase e d x :=
  have he := dec_eq (by simp) h
  ⟨fun g hg ↦ ⟨⟨kStageInj Fbase g, he ▸ kTree_iff_kEval.mp
      (KTree.s8Inj fun k ↦ kTree_iff_kEval.mpr (hg k))⟩, he ▸ kRank_s8Inj hg⟩, fun _ hy ↦
    let ⟨g, hg, _⟩ := KTree.s8Inj_iff.mp (kTree_iff_kEval.mpr (he ▸ hy))
    ⟨g, fun k ↦ kTree_iff_kEval.mp (hg k)⟩⟩

private abbrev CmpCall (Fbase : (ℕ → ℕ) → ℕ) (e₁ x₁ e₂ x₂ b : ℕ) : Prop :=
  KTree Fbase (kStageInj Fbase) stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) b

private abbrev CmpRCall (Fbase : (ℕ → ℕ) → ℕ) (e₁ x₁ e₂ x₂ b : ℕ) : Prop :=
  KTree Fbase (kStageInj Fbase) cmpRightCode.encode
    (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) b

private theorem kStageCmp_right_s8 {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {e₁ x₁ e₂ x₂} {d : KCode} {α : Ordinal.{0}} (hα : α < ω₁) {f : ℕ → ℕ} {hf : Primrec f}
    (hf_eq : ∀ k, f (Nat.pair (Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) k) =
      Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair d.encode (Nat.pair x₂ k))))
    (callL : kRank Fbase e₁ x₁ < α → ∀ e₂' x₂',
      (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂' x₂' → CmpCall Fbase e₁ x₁ e₂' x₂' 0) ∧
      (kRank Fbase e₂' x₂' < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ e₂' x₂' 1))
    (callR : ∀ y₂, kRank Fbase d.encode y₂ < kRank Fbase e₂ x₂ →
      kRank Fbase d.encode y₂ < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ d.encode y₂ 1)
    (leftLt : kRank Fbase e₁ x₁ < kRank Fbase e₂ x₂ → kRank Fbase e₁ x₁ < α)
    (hs : S8Spec Fbase e₂ d x₂)
    (conv2 : kRank Fbase e₂ x₂ ≤ kRank Fbase e₁ x₁ → ∃ y₂, KEval Fbase e₂ x₂ y₂) :
    (kRank Fbase e₁ x₁ < kRank Fbase e₂ x₂ → KTree Fbase (kStageInj Fbase)
      (kExists2Shift (kCall hf)).encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) 0) ∧
    (kRank Fbase e₂ x₂ ≤ kRank Fbase e₁ x₁ → KTree Fbase (kStageInj Fbase)
      (kExists2Shift (kCall hf)).encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) 1) := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have h1 := leftLt hlt; have h1lt := lt_trans h1 hα
    let g k := if kRank Fbase e₁ x₁ ≤ kRank Fbase d.encode (Nat.pair x₂ k) then 0 else 1
    obtain ⟨k, hk⟩ := (kRank_s8_lt_iff hs h1lt
      (not_isSuccLimit_kRank (kRank_lt_omega_one_iff.mp h1lt).choose_spec)).mp hlt
    rw [← (kleeneExists2_eq_zero_iff g).mpr ⟨k, by simp [g, hk]⟩]
    refine kTree_kExists2Shift hEx fun k ↦ (kTree_kCall_iff hf).mpr ?_
    rw [hf_eq k]; dsimp only [g]; split_ifs with hk'
    · simpa using (callL h1 d.encode (Nat.pair x₂ k)).1 hk'
    · simpa using (callL h1 d.encode (Nat.pair x₂ k)).2 (lt_of_not_ge hk')
  · obtain ⟨g, hg⟩ := hs.2 _ (conv2 hle).choose_spec
    rw [← (kleeneExists2_eq_one_iff (fun _ ↦ 1)).mpr fun _ ↦ one_ne_zero]
    refine kTree_kExists2Shift hEx fun k ↦ (kTree_kCall_iff hf).mpr ?_
    have hklt := (kRank_s8_lt_iff hs (kRank_lt_omega_one (hg k))
      (not_isSuccLimit_kRank (hg k))).mpr ⟨k, le_rfl⟩
    rw [hf_eq k]; simpa using callR (Nat.pair x₂ k) hklt (lt_of_lt_of_le hklt hle)

private theorem kStageCmp_right_seq_lt {Fbase : (ℕ → ℕ) → ℕ} {e₁ x₁ eA xA} {eB xB : ℕ → ℕ}
    (callL : ∀ e' x',
      (kRank Fbase e₁ x₁ ≤ kRank Fbase e' x' → CmpCall Fbase e₁ x₁ e' x' 0) ∧
      (kRank Fbase e' x' < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ e' x' 1))
    (hlt_mp : kRank Fbase e₁ x₁ ≤ kRank Fbase eA xA ∨
      ∃ z, KEval Fbase eA xA z ∧ kRank Fbase e₁ x₁ ≤ kRank Fbase (eB z) (xB z)) :
    ∃ b, CmpCall Fbase e₁ x₁ eA xA b ∧ ((b = 0 ∧ True) ∨ (b ≠ 0 ∧ ∃ z,
      KTree Fbase (kStageInj Fbase) eA xA z ∧ CmpCall Fbase e₁ x₁ (eB z) (xB z) 0)) :=
  (em (kRank Fbase e₁ x₁ ≤ kRank Fbase eA xA)).elim
    (fun hk ↦ ⟨0, (callL _ _).1 hk, .inl ⟨rfl, trivial⟩⟩)
    fun hk ↦ let ⟨z, hz, hk₁⟩ := hlt_mp.resolve_left hk
      ⟨1, (callL _ _).2 (lt_of_not_ge hk), .inr ⟨one_ne_zero, z, kTree_iff_kEval.mpr hz,
        (callL _ _).1 hk₁⟩⟩

private theorem kStageCmp_right_step {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {α : Ordinal.{0}} (hα : α < ω₁)
    (ih : ∀ {δ : Ordinal.{0}}, δ < α → ∀ e₁ x₁ e₂ x₂ : ℕ,
      min (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂) ≤ δ →
      (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂ → CmpCall Fbase e₁ x₁ e₂ x₂ 0) ∧
      (kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ e₂ x₂ 1))
    {e₁ x₁ e₂ x₂} (hcond : kRank Fbase e₁ x₁ < α ∨ kRank Fbase e₂ x₂ ≤ α) :
    (kRank Fbase e₁ x₁ < kRank Fbase e₂ x₂ → CmpRCall Fbase e₁ x₁ e₂ x₂ 0) ∧
    (kRank Fbase e₂ x₂ ≤ kRank Fbase e₁ x₁ → CmpRCall Fbase e₁ x₁ e₂ x₂ 1) := by
  have callL : kRank Fbase e₁ x₁ < α → ∀ e₂' x₂',
      (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂' x₂' → CmpCall Fbase e₁ x₁ e₂' x₂' 0) ∧
      (kRank Fbase e₂' x₂' < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ e₂' x₂' 1) :=
    fun h₁ e₂' x₂' ↦ ih (lt_of_le_of_lt (min_le_left _ _) h₁) _ _ _ _ le_rfl
  have callR : ∀ d y₂, kRank Fbase d y₂ < kRank Fbase e₂ x₂ →
      kRank Fbase d y₂ < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ d y₂ 1 := fun d y₂ hd hlt ↦
    (ih (hcond.elim (fun h₁ ↦ lt_of_le_of_lt (min_le_left _ _) h₁)
      (fun h₂ ↦ lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hd h₂))) _ _ _ _ le_rfl).2 hlt
  have leftLt hlt := hcond.elim id (lt_of_lt_of_le hlt ·)
  have lt1 hlt := lt_trans (leftLt hlt) hα
  have conv2 (hle : kRank Fbase e₂ x₂ ≤ kRank Fbase e₁ x₁) : ∃ y₂, KEval Fbase e₂ x₂ y₂ :=
    kRank_lt_omega_one_iff.mp (lt_of_le_of_lt (hcond.elim (le_trans hle ·.le) id) hα)
  have callR2 {d y₂} (hle : kRank Fbase e₂ x₂ ≤ kRank Fbase e₁ x₁)
      (hd : kRank Fbase d y₂ < kRank Fbase e₂ x₂) := callR d y₂ hd (lt_of_lt_of_le hd hle)
  dsimp only [CmpRCall, cmpRightCode]; simp only [kTree_kDispatch7_iff, Nat.unpair_pair]
  cases hdec₂ : KCode.decodeTotal e₂ with
  | zero | succ | left | right | id | const _ =>
    rw [disp7Sel_base (by simp [hdec₂, isBaseCode_def])]; simp only [KTree.const_iff]
    exact ⟨fun hlt ↦ absurd (kRank_eq_zero_of_isBase (Fbase := Fbase) (e := e₂) (x := x₂)
      (by simp [hdec₂, isBaseCode_def]) ▸ hlt) not_lt_bot, fun _ ↦ trivial⟩
  | pair d₁ d₂ =>
    have he₂ := dec_eq (by simp) hdec₂; have ⟨hs1, hs2⟩ := kSub_pair hdec₂
    rw [disp7Sel_pair hdec₂]; simp only [kTree_kIfZero_iff, kTree_kCall_iff, KTree.const_iff,
      Nat.unpair_pair, hs1, hs2]
    exact ⟨fun hlt ↦ (em (kRank Fbase e₁ x₁ ≤ kRank Fbase d₁.encode x₂)).elim
        (fun hk ↦ ⟨0, (callL (leftLt hlt) _ _).1 hk, .inl ⟨rfl, trivial⟩⟩)
        (fun hk ↦ ⟨1, (callL (leftLt hlt) _ _).2 (lt_of_not_ge hk), .inr ⟨one_ne_zero,
          (callL (leftLt hlt) _ _).1 <|
            ((kRank_pair_lt_iff (lt1 hlt)).mp (he₂ ▸ hlt)).resolve_left hk⟩⟩),
      fun hle ↦ let ⟨hd1, hd2⟩ := kRank_pair_sub he₂ (conv2 hle)
        ⟨1, callR2 hle hd1, .inr ⟨one_ne_zero, callR2 hle hd2⟩⟩⟩
  | comp d₁ d₂ =>
    have he₂ := dec_eq (by simp) hdec₂; have ⟨hs1, hs2⟩ := kSub_comp hdec₂
    rw [disp7Sel_comp hdec₂]; simp only [kTree_kIfZero_iff, kTree_kCall_iff, kTree_kLet_iff,
      KTree.const_iff, Nat.unpair_pair, hs1, hs2]
    exact ⟨fun hlt ↦ kStageCmp_right_seq_lt (callL (leftLt hlt))
        ((kRank_comp_lt_iff (lt1 hlt)).mp (he₂ ▸ hlt)),
      fun hle ↦ by
        obtain ⟨z, kez, hd2, hd1⟩ := kRank_comp_sub he₂ (conv2 hle)
        exact ⟨1, callR2 hle hd2, .inr ⟨one_ne_zero, z, kTree_iff_kEval.mpr kez, callR2 hle hd1⟩⟩⟩
  | prec d₁ d₂ =>
    have he₂ := dec_eq (by simp) hdec₂; have ⟨hs1, hs2⟩ := kSub_prec hdec₂
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, x₂ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₂).symm⟩
    cases b₂ with
    | zero =>
      rw [disp7Sel_prec0 hdec₂ (by simp)]; simp only [kTree_kCall_iff, Nat.unpair_pair, hs1]
      exact ⟨fun hlt ↦ (callL (leftLt hlt) d₁.encode a₂).1
          ((kRank_prec_zero_lt_iff (lt1 hlt)).mp (he₂ ▸ hlt)),
        fun hle ↦ callR2 hle (kRank_prec0_sub he₂ (conv2 hle))⟩
    | succ k =>
      rw [disp7Sel_precS hdec₂ (by simp)]; simp only [kTree_kIfZero_iff, kTree_kCall_iff,
        kTree_kLet_iff, KTree.const_iff, Nat.unpair_pair, Nat.add_sub_cancel, hs2]
      exact ⟨fun hlt ↦ he₂.symm ▸ kStageCmp_right_seq_lt (callL (leftLt hlt))
          ((kRank_prec_succ_lt_iff (lt1 hlt)).mp (he₂ ▸ hlt)),
        fun hle ↦ by
          obtain ⟨r, ker, hd1, hd2⟩ := kRank_precS_sub he₂ (conv2 hle)
          exact ⟨1, callR2 hle hd1, .inr ⟨one_ne_zero, r, kTree_iff_kEval.mpr ker, callR2 hle hd2⟩⟩⟩
  | s9 =>
    have he₂ := dec_eq (by simp) hdec₂; rw [disp7Sel_s9 hdec₂]
    simp only [kTree_kCall_iff, Nat.unpair_pair]
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, x₂ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₂).symm⟩
    exact ⟨fun hlt ↦ (callL (leftLt hlt) a₂ b₂).1 ((kRank_s9_lt_iff (lt1 hlt)).mp (he₂ ▸ hlt)),
      fun hle ↦ callR2 hle (kRank_s9_sub he₂ (conv2 hle))⟩
  | s8Base d =>
    rw [disp7Sel_s8 (.inl (by simp [kTag, hdec₂, kEncode_s8Base]))]
    exact kStageCmp_right_s8 hEx hα (fun k ↦ by simp [kSub_s8Base hdec₂])
      callL (callR d.encode) leftLt (kRank_s8Base_spec hdec₂) conv2
  | s8Inj d =>
    rw [disp7Sel_s8 (.inr (by simp [kTag, hdec₂, kEncode_s8Inj]))]
    exact kStageCmp_right_s8 hEx hα (fun k ↦ by simp [kSub_s8Inj hdec₂])
      callL (callR d.encode) leftLt (kRank_s8Inj_spec hdec₂) conv2

private theorem kStageCmp_left_s8 {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {e₁ x₁ e₂ x₂} {d : KCode} {α : Ordinal.{0}} (hα : α < ω₁) {f : ℕ → ℕ} {hf : Primrec f}
    (hf_eq : ∀ k, f (Nat.pair (Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) k) =
      Nat.pair cmpRightCode.encode (Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair d.encode (Nat.pair x₁ k)) (Nat.pair e₂ x₂))))
    (cmpR : ∀ y₁, (kRank Fbase d.encode y₁ < α ∨ kRank Fbase e₂ x₂ ≤ α) →
      (kRank Fbase d.encode y₁ < kRank Fbase e₂ x₂ → CmpRCall Fbase d.encode y₁ e₂ x₂ 0) ∧
      (kRank Fbase e₂ x₂ ≤ kRank Fbase d.encode y₁ → CmpRCall Fbase d.encode y₁ e₂ x₂ 1))
    (hs : S8Spec Fbase e₁ d x₁) (hmin : min (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂) ≤ α) :
    (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂ → KTree Fbase (kStageInj Fbase)
      (KCode.comp flipBitCode (kExists2Shift (KCode.comp flipBitCode (kCall hf)))).encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) 0) ∧
    (kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁ → KTree Fbase (kStageInj Fbase)
      (KCode.comp flipBitCode (kExists2Shift (KCode.comp flipBitCode (kCall hf)))).encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) 1) := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have h1le := min_eq_left hle ▸ hmin
    obtain ⟨g, hg⟩ := hs.2 _ (kRank_lt_omega_one_iff.mp (lt_of_le_of_lt h1le hα)).choose_spec
    refine kTree_flipBit_iff.mpr ⟨1, ?_, rfl⟩
    rw [← (kleeneExists2_eq_one_iff (fun _ ↦ 1)).mpr fun _ ↦ one_ne_zero]
    refine kTree_kExists2Shift hEx fun k ↦
      kTree_flipBit_iff.mpr ⟨0, (kTree_kCall_iff hf).mpr ?_, rfl⟩
    have hklt := (kRank_s8_lt_iff hs (kRank_lt_omega_one (hg k))
      (not_isSuccLimit_kRank (hg k))).mpr ⟨k, le_rfl⟩
    rw [hf_eq k]; simpa using (cmpR _ (.inl (lt_of_lt_of_le hklt h1le))).1 (lt_of_lt_of_le hklt hle)
  · have h2le := min_eq_right hlt.le ▸ hmin; have h2lt := lt_of_le_of_lt h2le hα
    let g k := if kRank Fbase d.encode (Nat.pair x₁ k) < kRank Fbase e₂ x₂ then 1 else 0
    obtain ⟨k, hk⟩ := (kRank_s8_lt_iff hs h2lt
      (not_isSuccLimit_kRank (kRank_lt_omega_one_iff.mp h2lt).choose_spec)).mp hlt
    refine kTree_flipBit_iff.mpr ⟨0, ?_, rfl⟩
    rw [← (kleeneExists2_eq_zero_iff g).mpr ⟨k, by simp [g, not_lt_of_ge hk]⟩]
    refine kTree_kExists2Shift hEx fun k ↦ ?_; dsimp only [g]; split_ifs with hk'
    · refine kTree_flipBit_iff.mpr ⟨0, (kTree_kCall_iff hf).mpr ?_, rfl⟩
      rw [hf_eq k]; simpa using (cmpR _ (.inr h2le)).1 hk'
    · refine kTree_flipBit_iff.mpr ⟨1, (kTree_kCall_iff hf).mpr ?_, rfl⟩
      rw [hf_eq k]; simpa using (cmpR _ (.inr h2le)).2 (le_of_not_gt hk')

private theorem kStageCmp_left_seq_gt {Fbase : (ℕ → ℕ) → ℕ} {e₂ x₂ eA xA} {eB xB : ℕ → ℕ}
    (cmpR0 : ∀ q₁ y₁, kRank Fbase q₁ y₁ < kRank Fbase e₂ x₂ → CmpRCall Fbase q₁ y₁ e₂ x₂ 0)
    (cmpR1 : ∀ q₁ y₁, kRank Fbase e₂ x₂ ≤ kRank Fbase q₁ y₁ → CmpRCall Fbase q₁ y₁ e₂ x₂ 1)
    (hlt_mp : kRank Fbase e₂ x₂ ≤ kRank Fbase eA xA ∨
      ∃ z, KEval Fbase eA xA z ∧ kRank Fbase e₂ x₂ ≤ kRank Fbase (eB z) (xB z)) :
    ∃ b, CmpRCall Fbase eA xA e₂ x₂ b ∧ ((b = 0 ∧ ∃ z, KTree Fbase (kStageInj Fbase) eA xA z ∧
      CmpRCall Fbase (eB z) (xB z) e₂ x₂ 1) ∨ (b ≠ 0 ∧ True)) :=
  (em (kRank Fbase eA xA < kRank Fbase e₂ x₂)).elim
    (fun hk ↦ let ⟨z, hz, hk₁⟩ := hlt_mp.resolve_left (not_le_of_gt hk)
      ⟨0, cmpR0 _ _ hk, .inl ⟨rfl, z, kTree_iff_kEval.mpr hz, cmpR1 _ _ hk₁⟩⟩)
    fun hk ↦ ⟨1, cmpR1 _ _ (le_of_not_gt hk), .inr ⟨one_ne_zero, trivial⟩⟩

/-- Stage comparison recursion theorem: whenever `min (kRank e₁ x₁) (kRank e₂ x₂) ≤ α < ω₁`,
`stageCmpCode` computes `0` if `kRank e₁ x₁ ≤ kRank e₂ x₂` and `1` if
`kRank e₂ x₂ < kRank e₁ x₁`. -/
theorem kStageCmp_aux {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {α : Ordinal.{0}} (hα : α < ω₁) :
    ∀ e₁ x₁ e₂ x₂ : ℕ, min (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂) ≤ α →
      (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂ → KTree Fbase (kStageInj Fbase)
        stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) 0) ∧
      (kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁ → KTree Fbase (kStageInj Fbase)
        stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) 1) := by
  refine (wellFounded_lt.fix (C := fun α : Ordinal.{0} ↦ α < ω₁ → ∀ e₁ x₁ e₂ x₂ : ℕ,
      min (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂) ≤ α →
        (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂ → CmpCall Fbase e₁ x₁ e₂ x₂ 0) ∧
        (kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁ → CmpCall Fbase e₁ x₁ e₂ x₂ 1))
      (fun α ih hα e₁ x₁ e₂ x₂ hmin ↦ ?_)) α hα
  have cmpR {q₁ y₁ q₂ y₂} (hcond : kRank Fbase q₁ y₁ < α ∨ kRank Fbase q₂ y₂ ≤ α) :
      (kRank Fbase q₁ y₁ < kRank Fbase q₂ y₂ → CmpRCall Fbase q₁ y₁ q₂ y₂ 0) ∧
      (kRank Fbase q₂ y₂ ≤ kRank Fbase q₁ y₁ → CmpRCall Fbase q₁ y₁ q₂ y₂ 1) :=
    kStageCmp_right_step hEx hα (fun hδ ↦ ih _ hδ (lt_trans hδ hα)) hcond
  have cmpL {q₁ y₁} (hle : kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂)
      (h₁ : kRank Fbase q₁ y₁ < kRank Fbase e₁ x₁) : CmpRCall Fbase q₁ y₁ e₂ x₂ 0 :=
    (cmpR (.inl (lt_of_lt_of_le h₁ (min_eq_left hle ▸ hmin)))).1 (lt_of_lt_of_le h₁ hle)
  have cmpR2 {q₁ y₁} (hlt : kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁) :=
    cmpR (q₁ := q₁) (y₁ := y₁) (q₂ := e₂) (y₂ := x₂) (.inr (min_eq_right hlt.le ▸ hmin))
  have conv1 (hle : kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂) : ∃ y₁, KEval Fbase e₁ x₁ y₁ :=
    kRank_lt_omega_one_iff.mp (lt_of_le_of_lt (min_eq_left hle ▸ hmin) hα)
  have lt2 (hlt : kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁) : kRank Fbase e₂ x₂ < ω₁ :=
    lt_of_le_of_lt (min_eq_right hlt.le ▸ hmin) hα
  simp only [CmpCall, stageCmpCode, kleene_recursion_theorem_uniform]; dsimp only [stageCmpBody]
  simp only [kTree_kIfZero_iff, kTree_primrecCode_iff, KTree.const_iff, Nat.unpair_pair]
  cases hb₁ : isBaseCode (KCode.decodeTotal e₁) with
  | true =>
    have hr₁ := kRank_eq_zero_of_isBase (Fbase := Fbase) (e := e₁) (x := x₁) hb₁
    exact ⟨fun _ ↦ ⟨0, by simp [kTag, isBaseCode_iff_tag.mp hb₁], .inl ⟨rfl, trivial⟩⟩,
      fun hlt ↦ absurd (hr₁ ▸ hlt) not_lt_bot⟩
  | false =>
    have ht₁ : ¬ kTag e₁ ≤ 5 := fun h ↦ by simp [isBaseCode_iff_tag.mpr h] at hb₁
    cases hb₂ : isBaseCode (KCode.decodeTotal e₂) with
    | true =>
      have hr₂ := kRank_eq_zero_of_isBase (Fbase := Fbase) (e := e₂) (x := x₂) hb₂
      exact ⟨fun hle ↦ absurd (hr₂ ▸ hle) (not_le_of_gt (zero_lt_kRank_of_not_isBase hb₁)),
        fun _ ↦ ⟨1, by simp [ht₁], .inr ⟨one_ne_zero, 0,
          by simp [kTag, isBaseCode_iff_tag.mp hb₂], .inl ⟨rfl, trivial⟩⟩⟩⟩
    | false =>
      have ht₂ : ¬ kTag e₂ ≤ 5 := fun h ↦ by simp [isBaseCode_iff_tag.mpr h] at hb₂
      suffices hnb : (kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂ → KTree Fbase (kStageInj Fbase)
          (kDispatch7 _ _ _ _ _ _ _ _ _ _ _).encode
            (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) 0) ∧
        (kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁ → KTree Fbase (kStageInj Fbase)
          (kDispatch7 _ _ _ _ _ _ _ _ _ _ _).encode
            (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) 1) from
        ⟨fun hle ↦ ⟨1, by simp [ht₁], .inr ⟨one_ne_zero, 1, by simp [ht₂],
            .inr ⟨one_ne_zero, hnb.1 hle⟩⟩⟩,
         fun hlt ↦ ⟨1, by simp [ht₁], .inr ⟨one_ne_zero, 1, by simp [ht₂],
            .inr ⟨one_ne_zero, hnb.2 hlt⟩⟩⟩⟩
      simp only [kTree_kDispatch7_iff, Nat.unpair_pair]
      cases hdec₁ : KCode.decodeTotal e₁ with
      | zero | succ | left | right | id | const _ => simp [hdec₁, isBaseCode_def] at hb₁
      | pair d₁ d₂ =>
        have he₁ := dec_eq (by simp) hdec₁; have ⟨hs1, hs2⟩ := kSub_pair hdec₁
        rw [disp7Sel_pair hdec₁]; simp only [kTree_kIfZero_iff, kTree_kCall_iff, KTree.const_iff,
          Nat.unpair_pair, hs1, hs2]
        exact ⟨fun hle ↦ let ⟨hd1, hd2⟩ := kRank_pair_sub he₁ (conv1 hle)
            ⟨0, cmpL hle hd1, .inl ⟨rfl, cmpL hle hd2⟩⟩,
          fun hlt ↦ (em (kRank Fbase d₁.encode x₁ < kRank Fbase e₂ x₂)).elim
            (fun hk ↦ ⟨0, (cmpR2 hlt).1 hk, .inl ⟨rfl, (cmpR2 hlt).2 <|
              ((kRank_pair_lt_iff (lt2 hlt)).mp (he₁ ▸ hlt)).resolve_left (not_le_of_gt hk)⟩⟩)
            fun hk ↦ ⟨1, (cmpR2 hlt).2 (le_of_not_gt hk), .inr ⟨one_ne_zero, trivial⟩⟩⟩
      | comp d₁ d₂ =>
        have he₁ := dec_eq (by simp) hdec₁; have ⟨hs1, hs2⟩ := kSub_comp hdec₁
        rw [disp7Sel_comp hdec₁]; simp only [kTree_kIfZero_iff, kTree_kCall_iff, kTree_kLet_iff,
          KTree.const_iff, Nat.unpair_pair, hs1, hs2]
        exact ⟨fun hle ↦ by
            obtain ⟨z, kez, hd2, hd1⟩ := kRank_comp_sub he₁ (conv1 hle)
            exact ⟨0, cmpL hle hd2, .inl ⟨rfl, z, kTree_iff_kEval.mpr kez, cmpL hle hd1⟩⟩,
          fun hlt ↦ kStageCmp_left_seq_gt (fun _ _ ↦ (cmpR2 hlt).1) (fun _ _ ↦ (cmpR2 hlt).2)
            ((kRank_comp_lt_iff (lt2 hlt)).mp (he₁ ▸ hlt))⟩
      | prec d₁ d₂ =>
        have he₁ := dec_eq (by simp) hdec₁; have ⟨hs1, hs2⟩ := kSub_prec hdec₁
        obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, x₁ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₁).symm⟩
        cases b₁ with
        | zero =>
          rw [disp7Sel_prec0 hdec₁ (by simp)]; simp only [kTree_kCall_iff, Nat.unpair_pair, hs1]
          exact ⟨fun hle ↦ cmpL hle (kRank_prec0_sub he₁ (conv1 hle)),
            fun hlt ↦ (cmpR2 hlt).2 ((kRank_prec_zero_lt_iff (lt2 hlt)).mp (he₁ ▸ hlt))⟩
        | succ k =>
          rw [disp7Sel_precS hdec₁ (by simp)]; simp only [kTree_kIfZero_iff, kTree_kCall_iff,
            kTree_kLet_iff, KTree.const_iff, Nat.unpair_pair, Nat.add_sub_cancel, hs2]
          exact ⟨fun hle ↦ by
              obtain ⟨r, ker, hd1, hd2⟩ := kRank_precS_sub he₁ (conv1 hle)
              exact ⟨0, cmpL hle hd1, .inl ⟨rfl, r, kTree_iff_kEval.mpr ker, cmpL hle hd2⟩⟩,
            fun hlt ↦ he₁.symm ▸ kStageCmp_left_seq_gt (fun _ _ ↦ (cmpR2 hlt).1)
              (fun _ _ ↦ (cmpR2 hlt).2) ((kRank_prec_succ_lt_iff (lt2 hlt)).mp (he₁ ▸ hlt))⟩
      | s9 =>
        have he₁ := dec_eq (by simp) hdec₁; rw [disp7Sel_s9 hdec₁]
        simp only [kTree_kCall_iff, Nat.unpair_pair]
        obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, x₁ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₁).symm⟩
        exact ⟨fun hle ↦ cmpL hle (kRank_s9_sub he₁ (conv1 hle)),
          fun hlt ↦ (cmpR2 hlt).2 ((kRank_s9_lt_iff (lt2 hlt)).mp (he₁ ▸ hlt))⟩
      | s8Base d =>
        rw [disp7Sel_s8 (.inl (by simp [kTag, hdec₁, kEncode_s8Base]))]
        exact kStageCmp_left_s8 hEx hα (fun k ↦ by simp [stageCmpCode, stageCmpBody,
          kSub_s8Base hdec₁]) (fun _ ↦ cmpR) (kRank_s8Base_spec hdec₁) hmin
      | s8Inj d =>
        rw [disp7Sel_s8 (.inr (by simp [kTag, hdec₁, kEncode_s8Inj]))]
        exact kStageCmp_left_s8 hEx hα (fun k ↦ by simp [stageCmpCode, stageCmpBody,
          kSub_s8Inj hdec₁]) (fun _ ↦ cmpR) (kRank_s8Inj_spec hdec₁) hmin

private theorem kEval_of_isBase {Fbase : (ℕ → ℕ) → ℕ} {e x}
    (hb : isBaseCode (KCode.decodeTotal e) = true) : ∃ y, KEval Fbase e x y :=
  kRank_lt_omega_one_iff.mp <| by
    rw [kRank_eq_zero_of_isBase hb]; exact (Cardinal.isSuccLimit_omega 1).bot_lt

private abbrev StageConvDisj (Fbase : (ℕ → ℕ) → ℕ) (e₁ x₁ e₂ x₂ b : ℕ) : Prop :=
  (b = 0 ∧ ∃ y₁, KEval Fbase e₁ x₁ y₁) ∨ (b = 1 ∧ ∃ y₂, KEval Fbase e₂ x₂ y₂)

private abbrev StageLeftIH (Fbase : (ℕ → ℕ) → ℕ) (β : Ordinal.{0}) : Prop :=
  ∀ {γ : Ordinal.{0}}, γ < β → ∀ q₁ y₁ q₂ y₂ r, KStageEval Fbase γ stageCmpCode.encode
    (Nat.pair (Nat.pair q₁ y₁) (Nat.pair q₂ y₂)) r → StageConvDisj Fbase q₁ y₁ q₂ y₂ r

private abbrev StageRightIH (Fbase : (ℕ → ℕ) → ℕ) (β : Ordinal.{0}) : Prop :=
  ∀ {γ : Ordinal.{0}}, γ < β → ∀ q₁ y₁ q₂ y₂ r, KStageEval Fbase γ cmpRightCode.encode
    (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair q₁ y₁) (Nat.pair q₂ y₂))) r →
    StageConvDisj Fbase q₁ y₁ q₂ y₂ r

private theorem StageConvDisj.mapR {Fbase : (ℕ → ℕ) → ℕ} {e₁ x₁ e₂ x₂ e₂' x₂' b}
    (h : StageConvDisj Fbase e₁ x₁ e₂' x₂' b)
    (f : (∃ y, KEval Fbase e₂' x₂' y) → ∃ y, KEval Fbase e₂ x₂ y) :
    StageConvDisj Fbase e₁ x₁ e₂ x₂ b := h.elim .inl fun ⟨h1, hy⟩ ↦ .inr ⟨h1, f hy⟩

private theorem StageConvDisj.mapL {Fbase : (ℕ → ℕ) → ℕ} {e₁ x₁ e₂ x₂ e₁' x₁' b}
    (h : StageConvDisj Fbase e₁' x₁' e₂ x₂ b)
    (f : (∃ y, KEval Fbase e₁' x₁' y) → ∃ y, KEval Fbase e₁ x₁ y) :
    StageConvDisj Fbase e₁ x₁ e₂ x₂ b := h.elim (fun ⟨h0, hy⟩ ↦ .inl ⟨h0, f hy⟩) .inr

private theorem kEval_of_tree {Fbase : (ℕ → ℕ) → ℕ} {e x y} {c : KCode} (he : e = c.encode)
    (h : KTree Fbase (kStageInj Fbase) c.encode x y) : ∃ z, KEval Fbase e x z :=
  ⟨_, he ▸ kTree_iff_kEval.mp h⟩

private theorem kEval_s8 {Fbase : (ℕ → ℕ) → ℕ} {e x} {d c : KCode} (he : e = c.encode)
    (hs : ∀ g : ℕ → ℕ, (∀ k, KTree Fbase (kStageInj Fbase) d.encode (Nat.pair x k) (g k)) →
      ∃ y, KTree Fbase (kStageInj Fbase) c.encode x y)
    (h : ∀ k, ∃ v, KEval Fbase d.encode (Nat.pair x k) v) : ∃ y, KEval Fbase e x y :=
  let ⟨g, hg⟩ := Classical.axiomOfChoice h
  let ⟨_, hy⟩ := hs g fun k ↦ kTree_iff_kEval.mpr (hg k)
  ⟨_, he ▸ kTree_iff_kEval.mp hy⟩

private theorem kStageEval_chkBase {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} {f : ℕ → ℕ}
    {hf : Primrec f} {b₀ : ℕ} {cNz : KCode} {x b} (e : ℕ)
    (hfe : f x = if kTag e ≤ 5 then 0 else 1)
    (h : KStageEval Fbase β (kIfZero (primrecCode hf) (.const b₀) cNz).encode x b) :
    (isBaseCode (KCode.decodeTotal e) = true ∧ b = b₀) ∨
      (isBaseCode (KCode.decodeTotal e) = false ∧ ∃ δ < β, KStageEval Fbase δ cNz.encode x b) := by
  obtain ⟨_, _, δ, hδ, _, hc, hb⟩ := kStageEval_kIfZero_inv h
  rw [kStageEval_primrecCode_eq _ hc, hfe] at hb
  cases hbe : isBaseCode (KCode.decodeTotal e)
  · have ht : ¬ kTag e ≤ 5 := fun h ↦ by simp [isBaseCode_iff_tag.mpr h] at hbe
    exact hb.elim (fun ⟨h0, _⟩ ↦ by simp [ht] at h0) fun ⟨_, hn⟩ ↦ .inr ⟨rfl, δ, hδ, hn⟩
  · have ht : kTag e ≤ 5 := isBaseCode_iff_tag.mp hbe
    exact hb.elim (fun ⟨_, hz⟩ ↦ .inl ⟨rfl, kStageEval_const_eq hz⟩)
      fun ⟨hn, _⟩ ↦ by simp [ht] at hn

private theorem kStageEval_ifCallZero {Fbase : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (hf : Primrec f)
    {cNz : KCode} {γ : Ordinal.{0}} {x b} (e₁ x₁ e₂ x₂) (ih : StageLeftIH Fbase γ)
    (h : KStageEval Fbase γ (kIfZero (kCall hf) (.const 0) cNz).encode x b)
    (hf_eq : f x = Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) :
    (b = 0 ∧ ∃ y₁, KEval Fbase e₁ x₁ y₁) ∨
      ((∃ y₂, KEval Fbase e₂ x₂ y₂) ∧ ∃ δ < γ, KStageEval Fbase δ cNz.encode x b) := by
  obtain ⟨β₁, hβ₁, β₂, hβ₂, _, hc, hb⟩ := kStageEval_kIfZero_inv h
  obtain ⟨δ, hδ, hc'⟩ := kStageEval_kCall_inv hf hc; rw [hf_eq, Nat.unpair_pair] at hc'
  exact (ih (lt_trans hδ hβ₁) _ _ _ _ _ hc').elim
    (fun ⟨h0, h1⟩ ↦ hb.elim (fun ⟨_, hz⟩ ↦ .inl ⟨kStageEval_const_eq hz, h1⟩) (absurd h0 ·.1))
    fun ⟨h1, h2⟩ ↦ hb.elim (fun ⟨h0, _⟩ ↦ absurd (h0.symm.trans h1) zero_ne_one)
      fun ⟨_, hn⟩ ↦ .inr ⟨h2, β₂, hβ₂, hn⟩

private theorem kStageEval_ifCallOne {Fbase : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (hf : Primrec f)
    {cZ : KCode} {γ : Ordinal.{0}} {x b} (e₁ x₁ e₂ x₂) (ih : StageRightIH Fbase γ)
    (h : KStageEval Fbase γ (kIfZero (kCall hf) cZ (.const 1)).encode x b)
    (hf_eq : f x = Nat.pair cmpRightCode.encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)))) :
    ((∃ y₁, KEval Fbase e₁ x₁ y₁) ∧ ∃ δ < γ, KStageEval Fbase δ cZ.encode x b) ∨
      (b = 1 ∧ ∃ y₂, KEval Fbase e₂ x₂ y₂) := by
  obtain ⟨β₁, hβ₁, β₂, hβ₂, _, hc, hb⟩ := kStageEval_kIfZero_inv h
  obtain ⟨δ, hδ, hc'⟩ := kStageEval_kCall_inv hf hc; rw [hf_eq, Nat.unpair_pair] at hc'
  exact (ih (lt_trans hδ hβ₁) _ _ _ _ _ hc').elim
    (fun ⟨h0, h1⟩ ↦ hb.elim (fun ⟨_, hz⟩ ↦ .inl ⟨h1, β₂, hβ₂, hz⟩) (absurd h0 ·.1))
    fun ⟨h1, h2⟩ ↦ hb.elim (fun ⟨h0, _⟩ ↦ absurd (h0.symm.trans h1) zero_ne_one)
      fun ⟨_, hn⟩ ↦ .inr ⟨kStageEval_const_eq hn, h2⟩

private theorem kStageEval_kLet_call {Fbase : (ℕ → ℕ) → ℕ} {f g : ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec g) {β γ : Ordinal.{0}} (hβγ : γ ≤ β) (hβ : β < ω₁)
    {x b} (e' x') (h : KStageEval Fbase γ (kLet (kCall hf) (kCall hg)).encode x b)
    (hf_eq : f x = Nat.pair e' x') :
    ∃ z, KEval Fbase e' x' z ∧ ∃ δ < γ,
      KStageEval Fbase δ (g (Nat.pair x z)).unpair.1 (g (Nat.pair x z)).unpair.2 b := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, z, hz, hc⟩ := kStageEval_kLet_inv h
  obtain ⟨ζ₁, hζ₁, hz'⟩ := kStageEval_kCall_inv hf hz; rw [hf_eq, Nat.unpair_pair] at hz'
  obtain ⟨ζ₂, hζ₂, hc'⟩ := kStageEval_kCall_inv hg hc
  exact ⟨z, kEval_iff_exists_stage.mpr
    ⟨ζ₁, lt_trans hζ₁ (lt_trans hδ₁ (lt_of_le_of_lt hβγ hβ)), hz'⟩, ζ₂, lt_trans hζ₂ hδ₂, hc'⟩

private theorem kStageCmp_conv_or_right_s8 {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {β : Ordinal.{0}} (ihL : StageLeftIH Fbase β) {e₁ x₁ e₂ x₂ b} (d : KCode) {f : ℕ → ℕ}
    {hf : Primrec f}
    (hf_eq : ∀ k, f (Nat.pair (Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) k) =
      Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair d.encode (Nat.pair x₂ k))))
    (hs8 : (∀ k, ∃ v, KEval Fbase d.encode (Nat.pair x₂ k) v) → ∃ y, KEval Fbase e₂ x₂ y)
    (h : KStageEval Fbase β (kExists2Shift (kCall hf)).encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) b) :
    StageConvDisj Fbase e₁ x₁ e₂ x₂ b := by
  obtain ⟨g, hg, rfl⟩ := kStageEval_kExists2Shift_inv hEx h
  have hdisj k : StageConvDisj Fbase e₁ x₁ d.encode (Nat.pair x₂ k) (g k) := by
    obtain ⟨γ, hγ, hk⟩ := hg k; obtain ⟨δ, hδ, hd⟩ := kStageEval_kCall_inv _ hk
    rw [hf_eq k, Nat.unpair_pair] at hd; exact ihL (lt_trans hδ hγ) _ _ _ _ _ hd
  exact (em (∃ k, g k = 0)).elim
    (fun ⟨k, hk⟩ ↦ (hdisj k).elim (fun ⟨_, h1⟩ ↦ .inl ⟨(kleeneExists2_eq_zero_iff g).mpr ⟨k, hk⟩,
      h1⟩) fun ⟨h1, _⟩ ↦ absurd (hk ▸ h1) zero_ne_one)
    fun hex ↦ .inr ⟨(kleeneExists2_eq_one_iff g).mpr (not_exists.mp hex), hs8 fun k ↦
      (hdisj k).elim (fun ⟨h0, _⟩ ↦ absurd h0 (not_exists.mp hex k)) fun ⟨_, hv⟩ ↦ hv⟩

private theorem kStageCmp_conv_or_right_step {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {β : Ordinal.{0}} (hβ : β < ω₁) (ihL : StageLeftIH Fbase β) {e₁ x₁ e₂ x₂ b}
    (h : KStageEval Fbase β cmpRightCode.encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) b) :
    StageConvDisj Fbase e₁ x₁ e₂ x₂ b := by
  dsimp only [cmpRightCode] at h; obtain ⟨γ, hγ, h⟩ := kStageEval_kDispatch_inv _ h
  simp only [Nat.unpair_pair] at h; have ih : StageLeftIH Fbase γ := fun hδ ↦ ihL (lt_trans hδ hγ)
  cases hdec₂ : KCode.decodeTotal e₂ with
  | zero | succ | left | right | id | const _ =>
    rw [disp7Sel_base (by simp [hdec₂, isBaseCode_def])] at h
    exact .inr ⟨kStageEval_const_eq h, kEval_of_isBase (by simp [hdec₂, isBaseCode_def])⟩
  | pair d₁ d₂ =>
    have he₂ := dec_eq (by simp) hdec₂; have ⟨hs1, hs2⟩ := kSub_pair hdec₂
    rw [disp7Sel_pair hdec₂] at h
    exact (kStageEval_ifCallZero _ e₁ x₁ d₁.encode x₂ ih h
      (by simp [Nat.unpair_pair, hs1])).elim .inl fun ⟨⟨y₁, hy₁⟩, δ, hδ, hc2⟩ ↦ by
      obtain ⟨ζ, hζ, hc2'⟩ := kStageEval_kCall_inv _ hc2; simp only [Nat.unpair_pair, hs2] at hc2'
      exact (ih (lt_trans hζ hδ) _ _ _ _ _ hc2').mapR fun ⟨_, hy₂⟩ ↦
        kEval_of_tree he₂ (KTree.pair (kTree_iff_kEval.mpr hy₁) (kTree_iff_kEval.mpr hy₂))
  | comp d₁ d₂ =>
    have he₂ := dec_eq (by simp) hdec₂; have ⟨hs1, hs2⟩ := kSub_comp hdec₂
    rw [disp7Sel_comp hdec₂] at h
    exact (kStageEval_ifCallZero _ e₁ x₁ d₂.encode x₂ ih h
      (by simp [Nat.unpair_pair, hs2])).elim .inl fun ⟨_, δ, hδ, hl⟩ ↦ by
      obtain ⟨z, hkz, ζ, hζ, hcs⟩ := kStageEval_kLet_call _ _ (le_trans hδ.le hγ.le) hβ
        d₂.encode x₂ hl (by simp [Nat.unpair_pair, hs2])
      simp only [Nat.unpair_pair, hs1] at hcs
      exact (ih (lt_trans hζ hδ) _ _ _ _ _ hcs).mapR fun ⟨_, hw⟩ ↦
        kEval_of_tree he₂ (KTree.comp (kTree_iff_kEval.mpr hkz) (kTree_iff_kEval.mpr hw))
  | prec d₁ d₂ =>
    have he₂ := dec_eq (by simp) hdec₂; have ⟨hs1, hs2⟩ := kSub_prec hdec₂
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, x₂ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₂).symm⟩
    cases b₂ with
    | zero =>
      rw [disp7Sel_prec0 hdec₂ (by simp)] at h
      obtain ⟨δ, hδ, hc⟩ := kStageEval_kCall_inv _ h; simp only [Nat.unpair_pair, hs1] at hc
      exact (ih hδ _ _ _ _ _ hc).mapR fun ⟨_, hy⟩ ↦
        kEval_of_tree he₂ (KTree.prec_zero (kTree_iff_kEval.mpr hy))
    | succ k =>
      rw [disp7Sel_precS hdec₂ (by simp)] at h
      exact (kStageEval_ifCallZero _ e₁ x₁ e₂ (Nat.pair a₂ k) ih h
        (by simp [Nat.unpair_pair])).elim .inl fun ⟨_, δ, hδ, hl⟩ ↦ by
        obtain ⟨r, hkr, ζ, hζ, hcs⟩ := kStageEval_kLet_call _ _ (le_trans hδ.le hγ.le) hβ
          e₂ (Nat.pair a₂ k) hl (by simp [Nat.unpair_pair])
        simp only [Nat.unpair_pair, Nat.add_sub_cancel, hs2] at hcs
        exact (ih (lt_trans hζ hδ) _ _ _ _ _ hcs).mapR fun ⟨_, hw⟩ ↦ kEval_of_tree he₂
          (KTree.prec_succ (kTree_iff_kEval.mpr (he₂ ▸ hkr)) (kTree_iff_kEval.mpr hw))
  | s9 =>
    have he₂ := dec_eq (by simp) hdec₂; rw [disp7Sel_s9 hdec₂] at h
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, x₂ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₂).symm⟩
    obtain ⟨δ, hδ, hc⟩ := kStageEval_kCall_inv _ h; simp only [Nat.unpair_pair] at hc
    exact (ih hδ _ _ _ _ _ hc).mapR fun ⟨_, hy⟩ ↦
      kEval_of_tree he₂ (KTree.s9 (kTree_iff_kEval.mpr hy))
  | s8Base d =>
    rw [disp7Sel_s8 (.inl (by simp [kTag_eq hdec₂, kEncode_s8Base]))] at h
    exact kStageCmp_conv_or_right_s8 hEx ih d (fun k ↦ by simp [kSub_s8Base hdec₂])
      (kEval_s8 (dec_eq (by simp) hdec₂) fun _ hg ↦ ⟨_, KTree.s8Base hg⟩) h
  | s8Inj d =>
    rw [disp7Sel_s8 (.inr (by simp [kTag_eq hdec₂, kEncode_s8Inj]))] at h
    exact kStageCmp_conv_or_right_s8 hEx ih d (fun k ↦ by simp [kSub_s8Inj hdec₂])
      (kEval_s8 (dec_eq (by simp) hdec₂) fun _ hg ↦ ⟨_, KTree.s8Inj hg⟩) h

private theorem kStageCmp_conv_or_left_s8 {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {β : Ordinal.{0}} (ihR : StageRightIH Fbase β) {e₁ x₁ e₂ x₂ b} (d : KCode) {f : ℕ → ℕ}
    {hf : Primrec f}
    (hf_eq : ∀ k, f (Nat.pair (Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) k) =
      Nat.pair cmpRightCode.encode (Nat.pair stageCmpCode.encode
        (Nat.pair (Nat.pair d.encode (Nat.pair x₁ k)) (Nat.pair e₂ x₂))))
    (hs8 : (∀ k, ∃ v, KEval Fbase d.encode (Nat.pair x₁ k) v) → ∃ y, KEval Fbase e₁ x₁ y)
    (h : KStageEval Fbase β (KCode.comp flipBitCode (kExists2Shift
      (KCode.comp flipBitCode (kCall hf)))).encode
      (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂))) b) :
    StageConvDisj Fbase e₁ x₁ e₂ x₂ b := by
  obtain ⟨γf, hγf, y₀, hy₀, rfl⟩ := kStageEval_flipBit_inv h
  obtain ⟨g, hg, rfl⟩ := kStageEval_kExists2Shift_inv hEx hy₀
  have hdisj k : ∃ v, g k = 1 - v ∧ StageConvDisj Fbase d.encode (Nat.pair x₁ k) e₂ x₂ v := by
    obtain ⟨δ, hδ, hk⟩ := hg k; obtain ⟨γ', hγ', v, hv, hgk⟩ := kStageEval_flipBit_inv hk
    obtain ⟨ζ, hζ, hc⟩ := kStageEval_kCall_inv _ hv; rw [hf_eq k, Nat.unpair_pair] at hc
    exact ⟨v, hgk, ihR (lt_trans hζ (lt_trans hγ' (lt_trans hδ hγf))) _ _ _ _ _ hc⟩
  exact (em (∃ k, g k = 0)).elim
    (fun ⟨k, hk⟩ ↦ let ⟨v, hgk, hv⟩ := hdisj k
      hv.elim (fun ⟨h0, _⟩ ↦ absurd (hk ▸ h0 ▸ hgk) (by decide))
        fun ⟨_, hy2⟩ ↦ .inr ⟨by rw [(kleeneExists2_eq_zero_iff g).mpr ⟨k, hk⟩], hy2⟩)
    fun hex ↦ .inl ⟨by rw [(kleeneExists2_eq_one_iff g).mpr (not_exists.mp hex)], hs8 fun k ↦
      let ⟨v, hgk, hv⟩ := hdisj k
      hv.elim (fun ⟨_, hw⟩ ↦ hw)
        fun ⟨h1, _⟩ ↦ absurd (by rw [h1, Nat.sub_self] at hgk; exact hgk) (not_exists.mp hex k)⟩

private theorem kStageCmp_conv_or_left_step {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {β : Ordinal.{0}} (hβ : β < ω₁) (ihR : StageRightIH Fbase β) {e₁ x₁ e₂ x₂ b}
    (h : KStageEval Fbase β stageCmpCode.encode (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) b) :
    StageConvDisj Fbase e₁ x₁ e₂ x₂ b := by
  obtain ⟨γ₀, hγ₀, h⟩ := kStageEval_kleeneFixCode_inv h; dsimp only [stageCmpBody] at h
  rcases kStageEval_chkBase e₁ (by simp [Nat.unpair_pair]) h with ⟨hb, rfl⟩ | ⟨hb₁, β₂, hβ₂, h2⟩
  · exact .inl ⟨rfl, kEval_of_isBase hb⟩
  rcases kStageEval_chkBase e₂ (by simp [Nat.unpair_pair]) h2 with ⟨hb, rfl⟩ | ⟨_, β₄, hβ₄, hnb⟩
  · exact .inr ⟨rfl, kEval_of_isBase hb⟩
  obtain ⟨γ, hγ, hd⟩ := kStageEval_kDispatch_inv _ hnb; simp only [Nat.unpair_pair] at hd
  have hγβ : γ < β := lt_trans hγ (lt_trans hβ₄ (lt_trans hβ₂ hγ₀))
  have ih : StageRightIH Fbase γ := fun hδ ↦ ihR (lt_trans hδ hγβ)
  cases hdec₁ : KCode.decodeTotal e₁ with
  | zero | succ | left | right | id | const _ => simp [hdec₁, isBaseCode_def] at hb₁
  | pair d₁ d₂ =>
    have he₁ := dec_eq (by simp) hdec₁; have ⟨hs1, hs2⟩ := kSub_pair hdec₁
    rw [disp7Sel_pair hdec₁] at hd
    exact (kStageEval_ifCallOne _ d₁.encode x₁ e₂ x₂ ih hd
      (by simp [stageCmpCode, stageCmpBody, Nat.unpair_pair, hs1])).elim
      (fun ⟨⟨y₁, hy₁⟩, δ, hδ, hc2⟩ ↦ by
        obtain ⟨ζ, hζ, hc2'⟩ := kStageEval_kCall_inv _ hc2; simp only [Nat.unpair_pair, hs2] at hc2'
        exact (ih (lt_trans hζ hδ) _ _ _ _ _ hc2').mapL fun ⟨_, hy₂⟩ ↦
          kEval_of_tree he₁ (KTree.pair (kTree_iff_kEval.mpr hy₁) (kTree_iff_kEval.mpr hy₂))) .inr
  | comp d₁ d₂ =>
    have he₁ := dec_eq (by simp) hdec₁; have ⟨hs1, hs2⟩ := kSub_comp hdec₁
    rw [disp7Sel_comp hdec₁] at hd
    exact (kStageEval_ifCallOne _ d₂.encode x₁ e₂ x₂ ih hd
      (by simp [stageCmpCode, stageCmpBody, Nat.unpair_pair, hs2])).elim
      (fun ⟨_, δ, hδ, hl⟩ ↦ by
        obtain ⟨z, hkz, ζ, hζ, hcs⟩ := kStageEval_kLet_call _ _ (le_trans hδ.le hγβ.le) hβ
          d₂.encode x₁ hl (by simp [Nat.unpair_pair, hs2])
        simp only [Nat.unpair_pair, hs1] at hcs
        exact (ih (lt_trans hζ hδ) _ _ _ _ _ hcs).mapL fun ⟨_, hw⟩ ↦
          kEval_of_tree he₁ (KTree.comp (kTree_iff_kEval.mpr hkz) (kTree_iff_kEval.mpr hw))) .inr
  | prec d₁ d₂ =>
    have he₁ := dec_eq (by simp) hdec₁; have ⟨hs1, hs2⟩ := kSub_prec hdec₁
    obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, x₁ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₁).symm⟩
    cases b₁ with
    | zero =>
      rw [disp7Sel_prec0 hdec₁ (by simp)] at hd
      obtain ⟨δ, hδ, hc⟩ := kStageEval_kCall_inv _ hd; simp only [Nat.unpair_pair, hs1] at hc
      exact (ih hδ _ _ _ _ _ hc).mapL fun ⟨_, hy⟩ ↦
        kEval_of_tree he₁ (KTree.prec_zero (kTree_iff_kEval.mpr hy))
    | succ k =>
      rw [disp7Sel_precS hdec₁ (by simp)] at hd
      exact (kStageEval_ifCallOne _ e₁ (Nat.pair a₁ k) e₂ x₂ ih hd
        (by simp [stageCmpCode, stageCmpBody, Nat.unpair_pair])).elim
        (fun ⟨_, δ, hδ, hl⟩ ↦ by
          obtain ⟨r, hkr, ζ, hζ, hcs⟩ := kStageEval_kLet_call _ _ (le_trans hδ.le hγβ.le) hβ
            e₁ (Nat.pair a₁ k) hl (by simp [Nat.unpair_pair])
          simp only [Nat.unpair_pair, Nat.add_sub_cancel, hs2] at hcs
          exact (ih (lt_trans hζ hδ) _ _ _ _ _ hcs).mapL fun ⟨_, hw⟩ ↦ kEval_of_tree he₁
            (KTree.prec_succ (kTree_iff_kEval.mpr (he₁ ▸ hkr)) (kTree_iff_kEval.mpr hw))) .inr
  | s9 =>
    have he₁ := dec_eq (by simp) hdec₁; rw [disp7Sel_s9 hdec₁] at hd
    obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, x₁ = Nat.pair a b := ⟨_, _, (Nat.pair_unpair x₁).symm⟩
    obtain ⟨δ, hδ, hc⟩ := kStageEval_kCall_inv _ hd; simp only [Nat.unpair_pair] at hc
    exact (ih hδ _ _ _ _ _ hc).mapL fun ⟨_, hy⟩ ↦
      kEval_of_tree he₁ (KTree.s9 (kTree_iff_kEval.mpr hy))
  | s8Base d =>
    rw [disp7Sel_s8 (.inl (by simp [kTag_eq hdec₁, kEncode_s8Base]))] at hd
    exact kStageCmp_conv_or_left_s8 hEx ih d
      (fun k ↦ by simp [stageCmpCode, stageCmpBody, kSub_s8Base hdec₁])
      (kEval_s8 (dec_eq (by simp) hdec₁) fun _ hg ↦ ⟨_, KTree.s8Base hg⟩) hd
  | s8Inj d =>
    rw [disp7Sel_s8 (.inr (by simp [kTag_eq hdec₁, kEncode_s8Inj]))] at hd
    exact kStageCmp_conv_or_left_s8 hEx ih d
      (fun k ↦ by simp [stageCmpCode, stageCmpBody, kSub_s8Inj hdec₁])
      (kEval_s8 (dec_eq (by simp) hdec₁) fun _ hg ↦ ⟨_, KTree.s8Inj hg⟩) hd

private theorem kStageCmp_conv_or {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {e₁ x₁ e₂ x₂ b} (h : CmpCall Fbase e₁ x₁ e₂ x₂ b) : StageConvDisj Fbase e₁ x₁ e₂ x₂ b :=
  let hmain : ∀ β : Ordinal.{0}, β < ω₁ →
      (∀ q₁ y₁ q₂ y₂ r, KStageEval Fbase β stageCmpCode.encode
        (Nat.pair (Nat.pair q₁ y₁) (Nat.pair q₂ y₂)) r → StageConvDisj Fbase q₁ y₁ q₂ y₂ r) ∧
      (∀ q₁ y₁ q₂ y₂ r, KStageEval Fbase β cmpRightCode.encode
        (Nat.pair stageCmpCode.encode (Nat.pair (Nat.pair q₁ y₁) (Nat.pair q₂ y₂))) r →
        StageConvDisj Fbase q₁ y₁ q₂ y₂ r) :=
    wellFounded_lt.fix fun _ ih hβ ↦
      ⟨fun _ _ _ _ _ h ↦
          kStageCmp_conv_or_left_step hEx hβ (fun hγ ↦ (ih _ hγ (lt_trans hγ hβ)).2) h,
       fun _ _ _ _ _ h ↦
          kStageCmp_conv_or_right_step hEx hβ (fun hγ ↦ (ih _ hγ (lt_trans hγ hβ)).1) h⟩
  let ⟨β, hβ, hst⟩ := kTree_iff_exists_stage.mp h; (hmain β hβ).1 _ _ _ _ _ hst

/-- Soundness of Kleene's stage-comparison code `stageCmpCode`: if `stageCmpCode` halts on
`((e₁, x₁), (e₂, x₂))` with output `b`, then either `b = 0`, `(e₁, x₁)` converges, and
`kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂`, or `b = 1`, `(e₂, x₂)` converges, and
`kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁`. -/
theorem kStageCmp_sound {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {e₁ x₁ e₂ x₂ b : ℕ} (h : KTree Fbase (kStageInj Fbase) stageCmpCode.encode
      (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) b) :
    (b = 0 ∧ (∃ y₁, KEval Fbase e₁ x₁ y₁) ∧ kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂) ∨
      (b = 1 ∧ (∃ y₂, KEval Fbase e₂ x₂ y₂) ∧ kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁) := by
  have hmin : min (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂) < ω₁ := (kStageCmp_conv_or hEx h).elim
    (fun ⟨_, h1⟩ ↦ lt_of_le_of_lt (min_le_left _ _) (kRank_lt_omega_one_iff.mpr h1))
    fun ⟨_, h2⟩ ↦ lt_of_le_of_lt (min_le_right _ _) (kRank_lt_omega_one_iff.mpr h2)
  have haux := kStageCmp_aux hEx hmin e₁ x₁ e₂ x₂ le_rfl
  rcases le_or_gt (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂) with hle | hlt
  · exact .inl ⟨KTree.det h (haux.1 hle),
      kRank_lt_omega_one_iff.mp (lt_of_le_of_lt (min_eq_left hle).symm.le hmin), hle⟩
  · exact .inr ⟨KTree.det h (haux.2 hlt),
      kRank_lt_omega_one_iff.mp (lt_of_lt_of_le hlt (kRank_le_omega_one _ _)), hlt⟩

/-- Completeness of `stageCmpCode` when `(e₁, x₁)` converges with `kRank e₁ x₁ ≤ kRank e₂ x₂`. -/
theorem kStageCmp_left {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {e₁ x₁ e₂ x₂ : ℕ} (hconv : ∃ y₁, KEval Fbase e₁ x₁ y₁)
    (hle : kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂) :
    KTree Fbase (kStageInj Fbase) stageCmpCode.encode
      (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) 0 :=
  (kStageCmp_aux hEx (kRank_lt_omega_one_iff.mpr hconv) e₁ x₁ e₂ x₂ (min_le_left _ _)).1 hle

/-- Completeness of `stageCmpCode` when `(e₂, x₂)` converges with `kRank e₂ x₂ < kRank e₁ x₁`. -/
theorem kStageCmp_right {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase)
    {e₁ x₁ e₂ x₂ : ℕ} (hconv : ∃ y₂, KEval Fbase e₂ x₂ y₂)
    (hlt : kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁) :
    KTree Fbase (kStageInj Fbase) stageCmpCode.encode
      (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) 1 :=
  (kStageCmp_aux hEx (kRank_lt_omega_one_iff.mpr hconv) e₁ x₁ e₂ x₂ (min_le_right _ _)).2 hlt

/-- Full characterization of `stageCmpCode` convergence and output bit. -/
theorem kStageCmp_iff {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase) {e₁ x₁ e₂ x₂ b : ℕ} :
    KTree Fbase (kStageInj Fbase) stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) b ↔
      (b = 0 ∧ (∃ y₁, KEval Fbase e₁ x₁ y₁) ∧ kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂) ∨
        (b = 1 ∧ (∃ y₂, KEval Fbase e₂ x₂ y₂) ∧ kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁) :=
  ⟨kStageCmp_sound hEx, fun h ↦ h.elim (fun ⟨h0, h1, hle⟩ ↦ h0 ▸ kStageCmp_left hEx h1 hle)
    fun ⟨h1, h2, hlt⟩ ↦ h1 ▸ kStageCmp_right hEx h2 hlt⟩

/-- Kleene Stage Comparison Theorem: whenever at least one of `(e₁, x₁)` or `(e₂, x₂)` converges,
`stageCmpCode` decides whether `kRank e₁ x₁ ≤ kRank e₂ x₂` (`0`) or `kRank e₂ x₂ < kRank e₁ x₁`
(`1`). -/
theorem kStageCmp {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase) {e₁ x₁ e₂ x₂ : ℕ}
    (hconv : (∃ y₁, KEval Fbase e₁ x₁ y₁) ∨ (∃ y₂, KEval Fbase e₂ x₂ y₂)) :
    (KTree Fbase (kStageInj Fbase) stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) 0 ↔
      kRank Fbase e₁ x₁ ≤ kRank Fbase e₂ x₂) ∧
    (KTree Fbase (kStageInj Fbase) stageCmpCode.encode
        (Nat.pair (Nat.pair e₁ x₁) (Nat.pair e₂ x₂)) 1 ↔
      kRank Fbase e₂ x₂ < kRank Fbase e₁ x₁) :=
  ⟨⟨fun h ↦ (kStageCmp_sound hEx h).elim (fun h ↦ h.2.2) (fun h ↦ absurd h.1 zero_ne_one),
    fun hle ↦ kStageCmp_left hEx (hconv.elim id fun h2 ↦
      kRank_lt_omega_one_iff.mp (lt_of_le_of_lt hle (kRank_lt_omega_one_iff.mpr h2))) hle⟩,
   ⟨fun h ↦ (kStageCmp_sound hEx h).elim (fun h ↦ absurd h.1 one_ne_zero) (fun h ↦ h.2.2),
    fun hlt ↦ kStageCmp_right hEx
      (kRank_lt_omega_one_iff.mp (lt_of_lt_of_le hlt (kRank_le_omega_one _ _))) hlt⟩⟩

end StageComparison

section GandySelection

private theorem prNext : Primrec (fun z : ℕ ↦ Nat.pair z.unpair.1 (Nat.pair z.unpair.2.unpair.1
    (Nat.pair z.unpair.2.unpair.2.unpair.1 (Nat.succ z.unpair.2.unpair.2.unpair.2)))) :=
  prPair p_fst (prPair p_snd_fst (prPair p_snd_snd_fst (Primrec.succ.comp p_snd_snd_snd)))

private noncomputable def gandySelectStep : KCode :=
  kIfZero (kCall <| prPair (.const stageCmpCode.encode) (prPair (prPair p_snd_fst p_snd_snd)
    prNext)) (primrecCode p_snd_snd_snd) (kCall prNext)

private noncomputable def gandySelectCore : KCode := kleeneFixCode gandySelectStep.encode

/-- Uniform Gandy selection `KCode` taking `Nat.pair e x` and returning a witness `y` such that
`(e, Nat.pair x y)` converges whenever such a `y` exists. -/
noncomputable def gandySelectCode : KCode :=
  KCode.comp gandySelectCore (primrecCode <| prPair p_fst (prPair p_snd (.const 0)))

/-- Parameterized Gandy selection `KCode` for a fixed index `e`, primitive recursive in `e`. -/
noncomputable def gandySelectFor (e : ℕ) : KCode := KCode.smn gandySelectCode e

/-- Definitional equation for `gandySelectFor`. -/
theorem gandySelectFor_def (e : ℕ) : gandySelectFor e = KCode.smn gandySelectCode e := by
  dsimp only [gandySelectFor]

/-- Characterization of `gandySelectFor e` via `gandySelectCode` in `KTree` for arbitrary
oracles `Fbase` and `Finj`. -/
@[simp] theorem kTree_gandySelectFor_iff {Fbase Finj : (ℕ → ℕ) → ℕ} {e x y : ℕ} :
    KTree Fbase Finj (gandySelectFor e).encode x y ↔
      KTree Fbase Finj gandySelectCode.encode (Nat.pair e x) y := by
  rw [gandySelectFor_def, KTree.smn]

/-- The Gödel encoding of `gandySelectFor e` is primitive recursive in `e`. -/
theorem primrec_gandySelectFor_encode : Primrec (fun e : ℕ ↦ (gandySelectFor e).encode) :=
  KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const gandySelectCode) Primrec.id

private theorem kGandySelect_for_iff {Fbase Finj : (ℕ → ℕ) → ℕ} {e x y} :
    KTree Fbase Finj (gandySelectFor e).encode x y ↔
      KTree Fbase Finj gandySelectCore.encode (Nat.pair e (Nat.pair x 0)) y := by
  simp only [gandySelectFor_def, gandySelectCode, KTree.smn, KTree.comp_iff, kTree_primrecCode_iff,
    Nat.unpair_pair]; exact ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩

private theorem kGandySelect_core_iff {Fbase Finj : (ℕ → ℕ) → ℕ} {e x k y} :
    KTree Fbase Finj gandySelectCore.encode (Nat.pair e (Nat.pair x k)) y ↔
      ∃ b, KTree Fbase Finj stageCmpCode.encode (Nat.pair (Nat.pair e (Nat.pair x k))
        (Nat.pair gandySelectCore.encode (Nat.pair e (Nat.pair x (k + 1))))) b ∧
        ((b = 0 ∧ y = k) ∨ (b ≠ 0 ∧ KTree Fbase Finj gandySelectCore.encode
          (Nat.pair e (Nat.pair x (k + 1))) y)) := by
  rw [gandySelectCore, kleene_recursion_theorem_uniform]; dsimp only [gandySelectStep]
  simp only [kTree_kIfZero_iff, kTree_kCall_iff, kTree_primrecCode_iff, Nat.unpair_pair,
    Nat.succ_eq_add_one]

private theorem kGandySelect_core_sound {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase) :
    ∀ α : Ordinal.{0}, α < ω₁ → ∀ e x k y,
      KStageEval Fbase α gandySelectCore.encode (Nat.pair e (Nat.pair x k)) y →
      ∃ v, KTree Fbase (kStageInj Fbase) e (Nat.pair x y) v := by
  refine wellFounded_lt.fix fun α ih hα e x k y h ↦ ?_
  obtain ⟨γ, hγ, hs⟩ := kStageEval_kleeneFixCode_inv h; dsimp only [gandySelectStep] at hs
  obtain ⟨β₁, hβ₁, β₂, hβ₂, b, hc, hb⟩ := kStageEval_kIfZero_inv hs
  obtain ⟨δ₁, hδ₁, hc'⟩ := kStageEval_kCall_inv _ hc
  simp only [Nat.unpair_pair, Nat.succ_eq_add_one] at hc'
  rcases hb with ⟨rfl, hy⟩ | ⟨_, hnext⟩
  · have hyk : y = k := by simpa [Nat.unpair_pair] using kStageEval_primrecCode_eq _ hy
    exact (kStageCmp_sound hEx (kTree_iff_exists_stage.mpr
      ⟨δ₁, lt_trans hδ₁ (lt_trans hβ₁ (lt_trans hγ hα)), hc'⟩)).elim
      (fun ⟨_, ⟨v, hv⟩, _⟩ ↦ ⟨v, hyk ▸ kTree_iff_kEval.mpr hv⟩) (absurd ·.1 zero_ne_one)
  · obtain ⟨δ₂, hδ₂, hn⟩ := kStageEval_kCall_inv _ hnext
    simp only [Nat.unpair_pair, Nat.succ_eq_add_one] at hn
    exact ih _ (lt_trans hδ₂ (lt_trans hβ₂ hγ)) (lt_trans hδ₂ (lt_trans hβ₂ (lt_trans hγ hα)))
      e x (k + 1) y hn

/-- Soundness of Gandy selection: any output `y` returned by `gandySelectFor e` on `x` witnesses
convergence of `(e, Nat.pair x y)`. -/
theorem kGandySelect_sound {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase) {e x y : ℕ}
    (h : KTree Fbase (kStageInj Fbase) (gandySelectFor e).encode x y) :
    ∃ v, KTree Fbase (kStageInj Fbase) e (Nat.pair x y) v :=
  let ⟨α, hα, hs⟩ := kTree_iff_exists_stage.mp (kGandySelect_for_iff.mp h)
  kGandySelect_core_sound hEx α hα e x 0 y hs

/-- Gandy Selection Theorem: `gandySelectFor e` is a `(kStageInj Fbase)`-computable uniform
selector for the domain `{y | ∃ v, KTree Fbase (kStageInj Fbase) e (Nat.pair x y) v}`. -/
theorem kGandySelect {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase) (e x : ℕ) :
    (∃ y v, KTree Fbase (kStageInj Fbase) e (Nat.pair x y) v) ↔
      ∃ y, KTree Fbase (kStageInj Fbase) (gandySelectFor e).encode x y := by
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨y, kGandySelect_sound hEx hy⟩⟩
  rintro ⟨y₀, v₀, hv₀⟩
  have hstep k (hdisj : (∃ v, KEval Fbase e (Nat.pair x k) v) ∨
      ∃ u, KEval Fbase gandySelectCore.encode (Nat.pair e (Nat.pair x (k + 1))) u) :
      ∃ y, KTree Fbase (kStageInj Fbase) gandySelectCore.encode
        (Nat.pair e (Nat.pair x k)) y := by
    rcases le_or_gt (kRank Fbase e (Nat.pair x k))
        (kRank Fbase gandySelectCore.encode (Nat.pair e (Nat.pair x (k + 1)))) with hle | hlt
    · have hk := hdisj.elim id fun hu ↦
        kRank_lt_omega_one_iff.mp (lt_of_le_of_lt hle (kRank_lt_omega_one_iff.mpr hu))
      exact ⟨k, kGandySelect_core_iff.mpr ⟨0, kStageCmp_left hEx hk hle, .inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨u, hu'⟩ := kRank_lt_omega_one_iff.mp (lt_of_lt_of_le hlt (kRank_le_omega_one _ _))
      exact ⟨u, kGandySelect_core_iff.mpr ⟨1, kStageCmp_right hEx ⟨u, hu'⟩ hlt,
        .inr ⟨one_ne_zero, kTree_iff_kEval.mpr hu'⟩⟩⟩
  have hdown : ∀ d k, (∃ v, KEval Fbase e (Nat.pair x (k + d)) v) →
      ∃ y, KTree Fbase (kStageInj Fbase) gandySelectCore.encode (Nat.pair e (Nat.pair x k)) y :=
    Nat.rec (fun k hk ↦ hstep k (.inl hk)) fun d ih k hk ↦
      let ⟨u, hu⟩ := ih (k + 1) ((by omega : k + 1 + d = k + (d + 1)) ▸ hk)
      hstep k (.inr ⟨u, kTree_iff_kEval.mp hu⟩)
  obtain ⟨y, hy⟩ := hdown y₀ 0 (by simpa using ⟨v₀, kTree_iff_kEval.mp hv₀⟩)
  exact ⟨y, kGandySelect_for_iff.mpr hy⟩

end GandySelection

section TotalSearch

private noncomputable def totalSearchStep : KCode :=
  kIfZero (kCall (prPair p_snd_fst p_snd_snd)) (primrecCode p_snd_snd_snd) (kCall prNext)

private noncomputable def totalSearchCore : KCode := kleeneFixCode totalSearchStep.encode

/-- Uniform Kleene `KCode` implementing unbounded `μ`-search on `Nat.pair e x`, testing
`n = 0, 1, ...` for the least `n` such that `(e, Nat.pair x n)` evaluates to `0`. -/
noncomputable def totalSearchCode : KCode :=
  KCode.comp totalSearchCore (primrecCode <| prPair p_fst (prPair p_snd (.const 0)))

private theorem kleene_total_search_core_of_min (Fbase Finj : (ℕ → ℕ) → ℕ) {e x m}
    (hm0 : KTree Fbase Finj e (Nat.pair x m) 0)
    (hprev : ∀ t < m, ∃ y : ℕ, y ≠ 0 ∧ KTree Fbase Finj e (Nat.pair x t) y) :
    ∀ d n, n + d = m → KTree Fbase Finj totalSearchCore.encode (Nat.pair e (Nat.pair x n)) m
  | 0, n, hn => by
    rw [show n = m by omega, totalSearchCore, kleene_recursion_theorem_uniform]
    dsimp only [totalSearchStep]; simp only [kTree_kIfZero_iff, kTree_kCall_iff,
      kTree_primrecCode_iff, Nat.unpair_pair]; exact ⟨0, hm0, .inl ⟨rfl, trivial⟩⟩
  | d + 1, n, hn => by
    obtain ⟨y, hy0, hy⟩ := hprev n (by omega)
    rw [totalSearchCore, kleene_recursion_theorem_uniform]; dsimp only [totalSearchStep]
    simp only [kTree_kIfZero_iff, kTree_kCall_iff, kTree_primrecCode_iff, Nat.unpair_pair,
      Nat.succ_eq_add_one]
    exact ⟨y, hy, .inr ⟨hy0, kleene_total_search_core_of_min Fbase Finj hm0 hprev d (n + 1)
      (by omega)⟩⟩

/-- If `e` evaluates to `0` at `Nat.pair x m` and to nonzero values at `Nat.pair x t` for all
`t < m`, then `totalSearchCode` returns `m` on `Nat.pair e x`. -/
theorem kleene_total_search_of_min (Fbase Finj : (ℕ → ℕ) → ℕ) {e x m : ℕ}
    (hm0 : KTree Fbase Finj e (Nat.pair x m) 0)
    (hprev : ∀ t < m, ∃ y : ℕ, y ≠ 0 ∧ KTree Fbase Finj e (Nat.pair x t) y) :
    KTree Fbase Finj totalSearchCode.encode (Nat.pair e x) m := by
  simp only [totalSearchCode, KTree.comp_iff, kTree_primrecCode_iff, Nat.unpair_pair]
  exact ⟨_, rfl, kleene_total_search_core_of_min Fbase Finj hm0 hprev m 0 (Nat.zero_add m)⟩

/-- Unbounded `μ`-search for total `KTree` codes: for arbitrary oracles `Fbase`, `Finj`, if `e` is
total on `Nat.pair x ·` and vanishes at some `n`, then `totalSearchCode` computes the least such
`n`. -/
theorem kleene_total_search (Fbase Finj : (ℕ → ℕ) → ℕ) {e x : ℕ}
    (htot : ∀ k : ℕ, ∃ y : ℕ, KTree Fbase Finj e (Nat.pair x k) y)
    (hex : ∃ n : ℕ, KTree Fbase Finj e (Nat.pair x n) 0) :
    KTree Fbase Finj totalSearchCode.encode (Nat.pair e x)
      (@Nat.find (fun n ↦ KTree Fbase Finj e (Nat.pair x n) 0) (Classical.decPred _) hex) :=
  kleene_total_search_of_min Fbase Finj
    (@Nat.find_spec (fun n ↦ KTree Fbase Finj e (Nat.pair x n) 0) (Classical.decPred _) hex)
    fun t ht ↦ let ⟨y, hy⟩ := htot t; ⟨y, fun hy0 ↦
      @Nat.find_min (fun n ↦ KTree Fbase Finj e (Nat.pair x n) 0) (Classical.decPred _) hex t ht
        (hy0 ▸ hy), hy⟩

end TotalSearch

end KleeneS1S9
