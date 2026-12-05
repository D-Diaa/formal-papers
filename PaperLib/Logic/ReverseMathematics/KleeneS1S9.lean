module

public import PaperLib.Logic.ReverseMathematics.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Computability.Primrec.Basic

import Mathlib.Computability.Primrec.List

/-!
# Kleene S1–S9 Staged Evaluation and Self-Consistent Injective Oracle

This module formalizes Kleene's partial recursive functionals (schemes S1–S9) relative to a base
type-2 functional $F_{\mathrm{base}} : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ and a
self-consistent injective oracle $F_{\mathrm{inj}}$ built over $\alpha < \omega_1$, for
$\mathbf{Z}_2^\omega + \mathrm{QF\text{-}AC}^{0,1} + \mathrm{C}_{\mathrm{inj}}$ under standard
Lean axioms (`KCode`, `KStageEval`, `kStageInj`, `KEval`, `KTree`, `kTree_iff_kEval`,
`kStageInj_inj`, `KTree.smn`, `KTree.total_of_primrec`).
-/

@[expose] public section

namespace KleeneS1S9

open scoped Ordinal

section ProgramSyntax
/-- Program codes for Kleene's schemata S1–S9 relative to `Fbase` and `Finj`. -/
inductive KCode : Type
  | zero | succ | left | right | id | const (n : ℕ)
  | pair (c₁ c₂ : KCode) | comp (c₁ c₂ : KCode) | prec (c₁ c₂ : KCode)
  | s9 | s8Base (c : KCode) | s8Inj (c : KCode)
  deriving DecidableEq

/-- Canonical `Inhabited` instance for `KCode`, defaulting to `KCode.zero`. -/
instance instInhabitedKCode : Inhabited KCode := ⟨.zero⟩

/-- Explicit Gödel numbering `KCode → ℕ` using `Nat.pair` tags `0..11`. -/
def KCode.encode : KCode → ℕ
  | .zero => Nat.pair 0 0 | .succ => Nat.pair 1 0 | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0 | .id => Nat.pair 4 0 | .const n => Nat.pair 5 n
  | .pair c₁ c₂ => Nat.pair 6 (Nat.pair c₁.encode c₂.encode)
  | .comp c₁ c₂ => Nat.pair 7 (Nat.pair c₁.encode c₂.encode)
  | .prec c₁ c₂ => Nat.pair 8 (Nat.pair c₁.encode c₂.encode)
  | .s9 => Nat.pair 9 0 | .s8Base c => Nat.pair 10 c.encode | .s8Inj c => Nat.pair 11 c.encode

/-- Partial inverse decoder `ℕ → Option KCode` for `KCode.encode`. -/
def KCode.decode (n : ℕ) : Option KCode :=
  let t := n.unpair.1; let b := n.unpair.2; have hadd := Nat.unpair_add_le n
  if t = 5 then some (.const b)
  else if _ : t = 6 ∨ t = 7 ∨ t = 8 then
    have hlt₁ : b.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le b) (by omega)
    have hlt₂ : b.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le b) (by omega)
    match KCode.decode b.unpair.1, KCode.decode b.unpair.2 with
    | some c₁, some c₂ =>
      some (if t = 6 then .pair c₁ c₂ else if t = 7 then .comp c₁ c₂ else .prec c₁ c₂)
    | _, _ => none
  else if _ : t = 10 ∨ t = 11 then
    have hlt : b < n := by omega
    (KCode.decode b).map (if t = 10 then KCode.s8Base else KCode.s8Inj)
  else if b = 0 then
    if t = 0 then some .zero else if t = 1 then some .succ else if t = 2 then some .left
    else if t = 3 then some .right else if t = 4 then some .id else if t = 9 then some .s9 else none
  else none
termination_by n

/-- Total decoder `ℕ → KCode` defaulting to `KCode.zero` on invalid natural number codes. -/
def KCode.decodeTotal (n : ℕ) : KCode := (KCode.decode n).getD .zero

/-- Decoding the encoding of any `KCode` recovers `some c`. -/
@[simp] theorem KCode.decode_encode (c : KCode) : KCode.decode c.encode = some c := by
  induction c with
  | zero | succ | left | right | id | const _ | s9 => simp [KCode.encode, KCode.decode]
  | pair _ _ ih₁ ih₂ | comp _ _ ih₁ ih₂ | prec _ _ ih₁ ih₂ =>
    rw [KCode.encode, KCode.decode]; simp [ih₁, ih₂]
  | s8Base _ ih | s8Inj _ ih => rw [KCode.encode, KCode.decode]; simp [ih]

/-- Total decoding is a left inverse to `KCode.encode`. -/
@[simp] theorem KCode.decodeTotal_encode (c : KCode) : KCode.decodeTotal c.encode = c := by
  simp [KCode.decodeTotal]

/-- `KCode.encode` is injective. -/
theorem KCode.encode_injective : Function.Injective KCode.encode := fun _ _ h ↦ by
  simpa using congrArg KCode.decodeTotal h

/-- Two `KCode`s have equal encodings if and only if they are equal. -/
@[simp] theorem KCode.encode_inj {c₁ c₂ : KCode} : c₁.encode = c₂.encode ↔ c₁ = c₂ :=
  KCode.encode_injective.eq_iff

/-- Whenever `KCode.decode n = some c`, `c.encode = n`. -/
theorem KCode.encode_decode {n : ℕ} {c : KCode} (h : KCode.decode n = some c) : c.encode = n := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rw [KCode.decode] at h; dsimp only at h; have hadd := Nat.unpair_add_le n
    by_cases h5 : n.unpair.1 = 5
    · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h; rw [KCode.encode, ← h5,
        Nat.pair_unpair]
    by_cases h678 : n.unpair.1 = 6 ∨ n.unpair.1 = 7 ∨ n.unpair.1 = 8
    · simp only [h5, ↓reduceIte, h678, ↓reduceDIte] at h
      have h₁ := lt_of_le_of_lt (Nat.unpair_left_le n.unpair.2) (by omega : n.unpair.2 < n)
      have h₂ := lt_of_le_of_lt (Nat.unpair_right_le n.unpair.2) (by omega : n.unpair.2 < n)
      cases d₁ : KCode.decode n.unpair.2.unpair.1 <;>
        cases d₂ : KCode.decode n.unpair.2.unpair.2 <;>
        simp only [d₁, d₂, Option.some.injEq, reduceCtorEq] at h
      subst h; conv_rhs => rw [← Nat.pair_unpair n, ← Nat.pair_unpair n.unpair.2]
      rcases h678 with ht | ht | ht <;> simp [ht, KCode.encode, ih _ h₁ d₁, ih _ h₂ d₂]
    by_cases h1011 : n.unpair.1 = 10 ∨ n.unpair.1 = 11
    · simp only [h5, ↓reduceIte, h678, ↓reduceDIte, h1011] at h
      cases d₁ : KCode.decode n.unpair.2 <;>
        simp only [d₁, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at h
      subst h; conv_rhs => rw [← Nat.pair_unpair n]
      rcases h1011 with ht | ht <;> simp [ht, KCode.encode, ih _ (by omega) d₁]
    simp only [h5, ↓reduceIte, h678, ↓reduceDIte, h1011] at h; split_ifs at h; all_goals cases h
    all_goals (conv_rhs => rw [← Nat.pair_unpair n]); simp [KCode.encode, *]

/-- For any non-`zero` code `c`, `KCode.decodeTotal e = c` holds iff `e = c.encode`. -/
theorem KCode.decodeTotal_eq_iff_of_ne_zero {e : ℕ} {c : KCode} (hc : c ≠ .zero) :
    KCode.decodeTotal e = c ↔ e = c.encode := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ KCode.decodeTotal_encode c⟩
  cases hdec : KCode.decode e with
  | none => simp [KCode.decodeTotal, hdec] at h; exact absurd h.symm hc
  | some c' => simp only [KCode.decodeTotal, hdec, Option.getD_some] at h; subst h
               exact (KCode.encode_decode hdec).symm

/-- Every `e : ℕ` either decodes to `.zero` or equals `(decodeTotal e).encode`. -/
theorem KCode.decodeTotal_eq_zero_or_encode (e : ℕ) :
    KCode.decodeTotal e = .zero ∨ e = (KCode.decodeTotal e).encode := by
  cases hdec : KCode.decode e with
  | none => left; simp [KCode.decodeTotal, hdec]
  | some c => right; simp [KCode.decodeTotal, hdec, KCode.encode_decode hdec]

private def decodeOptCode (n : ℕ) : ℕ :=
  match KCode.decode n with | none => 0 | some c => c.encode + 1

private def decodeDeps (n : ℕ) : List ℕ :=
  if n.unpair.1 = 0 then [] else [n.unpair.2, n.unpair.2.unpair.1, n.unpair.2.unpair.2]

private def decodeStep (n : ℕ) (xs : List ℕ) : Option ℕ :=
  let t := n.unpair.1; let b := n.unpair.2
  let d₀ := xs.getD 0 0; let d₁ := xs.getD 1 0; let d₂ := xs.getD 2 0
  some <| if t = 5 then Nat.pair 5 b + 1
    else if t = 6 ∨ t = 7 ∨ t = 8 then
      if d₁ = 0 ∨ d₂ = 0 then 0 else Nat.pair t (Nat.pair (d₁ - 1) (d₂ - 1)) + 1
    else if t = 10 ∨ t = 11 then if d₀ = 0 then 0 else Nat.pair t (d₀ - 1) + 1
    else if b = 0 then
      if t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 9 then Nat.pair t 0 + 1 else 0
    else 0

private theorem primrec_decodeDeps : Primrec decodeDeps := by
  have ht := Primrec.fst.comp Primrec.unpair; have hb := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp ht (.const 0)) (.const []) <|
    Primrec.list_cons.comp hb (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp hb))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.unpair.comp hb)) (.const [])))

private theorem primrec₂_decodeStep : Primrec₂ decodeStep := by
  have ht : Primrec (fun p : ℕ × List ℕ ↦ p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hb : Primrec (fun p : ℕ × List ℕ ↦ p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hd (i : ℕ) : Primrec (fun p : ℕ × List ℕ ↦ p.2.getD i 0) :=
    (Primrec.list_getD 0).comp Primrec.snd (.const i)
  have htag (k : ℕ) : PrimrecPred (fun p : ℕ × List ℕ ↦ p.1.unpair.1 = k) :=
    Primrec.eq.comp ht (.const k)
  exact Primrec₂.mk <| Primrec.option_some.comp <| Primrec.ite (htag 5)
    (Primrec.succ.comp (Primrec₂.natPair.comp (.const 5) hb)) <|
    Primrec.ite ((htag 6).or ((htag 7).or (htag 8))) (Primrec.ite ((Primrec.eq.comp (hd 1)
      (.const 0)).or (Primrec.eq.comp (hd 2) (.const 0))) (.const 0) (Primrec.succ.comp
      (Primrec₂.natPair.comp ht (Primrec₂.natPair.comp (Primrec.nat_sub.comp (hd 1) (.const 1))
        (Primrec.nat_sub.comp (hd 2) (.const 1)))))) <|
    Primrec.ite ((htag 10).or (htag 11)) (Primrec.ite (Primrec.eq.comp (hd 0) (.const 0)) (.const 0)
      (Primrec.succ.comp (Primrec₂.natPair.comp ht (Primrec.nat_sub.comp (hd 0) (.const 1))))) <|
    Primrec.ite (Primrec.eq.comp hb (.const 0)) (Primrec.ite ((htag 0).or ((htag 1).or ((htag 2).or
      ((htag 3).or ((htag 4).or (htag 9)))))) (Primrec.succ.comp (Primrec₂.natPair.comp ht
        (.const 0))) (.const 0)) (.const 0)

private theorem decodeStep_eq (n : ℕ) :
    decodeStep n ((decodeDeps n).map decodeOptCode) = some (decodeOptCode n) := by
  dsimp only [decodeStep, decodeDeps, decodeOptCode]; conv_rhs => rw [KCode.decode]; dsimp only
  by_cases h5 : n.unpair.1 = 5; · simp [h5, KCode.encode]
  by_cases h678 : n.unpair.1 = 6 ∨ n.unpair.1 = 7 ∨ n.unpair.1 = 8
  · have hne0 : n.unpair.1 ≠ 0 := by rcases h678 with h | h | h <;> omega
    simp only [h5, ↓reduceIte, h678, ↓reduceDIte, hne0, List.map_cons, List.getD_cons_zero,
      List.getD_cons_succ]
    cases h₁ : KCode.decode n.unpair.2.unpair.1 <;> cases h₂ : KCode.decode n.unpair.2.unpair.2
      <;> first | (simp [decodeOptCode, h₁, h₂]; done) |
        (rcases h678 with ht | ht | ht <;> simp [ht, decodeOptCode, h₁, h₂, KCode.encode])
  by_cases h1011 : n.unpair.1 = 10 ∨ n.unpair.1 = 11
  · have hne0 : n.unpair.1 ≠ 0 := by rcases h1011 with h | h <;> omega
    simp only [h5, ↓reduceIte, h678, ↓reduceDIte, h1011, hne0, List.map_cons, List.getD_cons_zero]
    cases h₁ : KCode.decode n.unpair.2 <;> first | (simp [decodeOptCode, h₁]; done) |
      (rcases h1011 with ht | ht <;> simp [ht, decodeOptCode, h₁, KCode.encode])
  simp only [h5, ↓reduceIte, h678, ↓reduceDIte, h1011]
  by_cases hb : n.unpair.2 = 0; swap; · simp [hb]
  simp only [hb, ↓reduceIte]
  by_cases h09 : n.unpair.1 = 0 ∨ n.unpair.1 = 1 ∨ n.unpair.1 = 2 ∨ n.unpair.1 = 3 ∨
      n.unpair.1 = 4 ∨ n.unpair.1 = 9
  · rcases h09 with ht | ht | ht | ht | ht | ht <;> simp [ht, KCode.encode]
  · simp only [not_or] at h09; rcases h09 with ⟨h0, h1, h2, h3, h4, h9⟩
    simp [h0, h1, h2, h3, h4, h9]

private theorem primrec_decodeOptCode : Primrec decodeOptCode := by
  refine Primrec.nat_omega_rec' decodeOptCode Primrec.id primrec_decodeDeps primrec₂_decodeStep
    ?_ decodeStep_eq
  intro b b' hb'; dsimp only [decodeDeps, id] at hb' ⊢; split_ifs at hb' with ht; · simp at hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  have h₁ := Nat.unpair_add_le b; have h₂ := Nat.unpair_left_le b.unpair.2
  have h₃ := Nat.unpair_right_le b.unpair.2; rcases hb' with rfl | rfl | rfl <;> omega

/-- Canonical `Primcodable` instance on `KCode` backed by `KCode.encode` and `KCode.decode`. -/
instance KCode.instPrimcodable : Primcodable KCode where
  encode := KCode.encode; decode := KCode.decode; encodek := KCode.decode_encode
  prim := by
    exact Primrec.nat_iff.mp <| Primrec.of_eq primrec_decodeOptCode fun n ↦ by
      dsimp only [decodeOptCode]; cases KCode.decode n <;> rfl

/-- `KCode.encode` is primitive recursive. -/
theorem KCode.primrec_encode : Primrec KCode.encode := Primrec.encode (α := KCode)

/-- `KCode.decode` is primitive recursive. -/
theorem KCode.primrec_decode : Primrec KCode.decode := Primrec.decode (α := KCode)

/-- `KCode.decodeTotal` is primitive recursive. -/
theorem KCode.primrec_decodeTotal : Primrec KCode.decodeTotal :=
  Primrec.option_getD.comp KCode.primrec_decode (Primrec.const KCode.zero)

/-- $S^m_n$ specialization operator on `KCode`: fixes the first paired input to `a`. -/
def KCode.smn (c : KCode) (a : ℕ) : KCode := .comp c (.pair (.const a) .id)

/-- `KCode.smn` is primitive recursive in both arguments. -/
theorem KCode.primrec₂_smn : Primrec₂ KCode.smn :=
  Primrec₂.encode_iff.mp <| (Primrec₂.natPair.comp₂ (Primrec₂.const 7) (Primrec₂.natPair.comp₂
    (KCode.primrec_encode.comp₂ Primrec₂.left) (Primrec₂.natPair.comp₂ (Primrec₂.const 6)
      (Primrec₂.natPair.comp₂ (Primrec₂.natPair.comp₂ (Primrec₂.const 5) Primrec₂.right)
        (Primrec₂.const (Nat.pair 4 0)))))).of_eq fun _ _ ↦ rfl

/-- The map `(e, a) ↦ (KCode.smn (KCode.decodeTotal e) a).encode` is primitive recursive. -/
theorem KCode.primrec₂_smn_encode : Primrec₂ (fun e a ↦
    (KCode.smn (KCode.decodeTotal e) a).encode) :=
  KCode.primrec_encode.comp₂ (KCode.primrec₂_smn.comp₂
    (KCode.primrec_decodeTotal.comp Primrec₂.left) Primrec₂.right)
end ProgramSyntax

section StagedEvaluation

/-- Least coded index `p` (at earliest stage `γ < α`) computing `g`, or `0` if absent. -/
noncomputable def kStageMinPair (α : Ordinal.{0})
    (R : ∀ β < α, ℕ → ℕ → ℕ → Prop) (g : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ (γ : Ordinal.{0}) (hγ : γ < α), ∃ p : ℕ,
      ∀ k : ℕ, R γ hγ p.unpair.1 (Nat.pair p.unpair.2 k) (g k) then
    let S : Set Ordinal.{0} :=
      {γ | ∃ hγ : γ < α, ∃ p : ℕ, ∀ k : ℕ, R γ hγ p.unpair.1 (Nat.pair p.unpair.2 k) (g k)}
    have hS : S.Nonempty := let ⟨γ, hγ, hp⟩ := h; ⟨γ, hγ, hp⟩
    @Nat.find (fun p ↦ ∀ k : ℕ, R (wellFounded_lt.min S hS)
      (wellFounded_lt.min_mem S hS).1 p.unpair.1 (Nat.pair p.unpair.2 k) (g k))
      (Classical.decPred _) (wellFounded_lt.min_mem S hS).2
  else 0

/-- Stability of `kStageMinPair` on `R : Ordinal.{0} → ℕ → ℕ → ℕ → Prop` under `α₁ ≤ α₂`. -/
theorem kStageMinPair_eq_of_le_const {α₁ α₂ : Ordinal.{0}} (hα : α₁ ≤ α₂)
    (R : Ordinal.{0} → ℕ → ℕ → ℕ → Prop) {g : ℕ → ℕ}
    (hne : ∃ γ : Ordinal.{0}, γ < α₁ ∧ ∃ p : ℕ,
      ∀ k : ℕ, R γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k)) :
    kStageMinPair α₁ (fun β _ ↦ R β) g = kStageMinPair α₂ (fun β _ ↦ R β) g := by
  classical
  rcases hne with ⟨γ₀, hγ₀, hp₀⟩
  have hne₁ : ∃ (γ : Ordinal.{0}) (_ : γ < α₁), ∃ p : ℕ,
      ∀ k : ℕ, R γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k) := ⟨γ₀, hγ₀, hp₀⟩
  have hne₂ : ∃ (γ : Ordinal.{0}) (_ : γ < α₂), ∃ p : ℕ,
      ∀ k : ℕ, R γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k) := ⟨γ₀, lt_of_lt_of_le hγ₀ hα, hp₀⟩
  dsimp only [kStageMinPair]; simp only [hne₁, hne₂, ↓reduceDIte]
  let S₁ : Set Ordinal.{0} :=
    {γ | ∃ _ : γ < α₁, ∃ p : ℕ, ∀ k : ℕ, R γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k)}
  let S₂ : Set Ordinal.{0} :=
    {γ | ∃ _ : γ < α₂, ∃ p : ℕ, ∀ k : ℕ, R γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k)}
  have hγ₁ := wellFounded_lt.min_mem S₁ ⟨γ₀, hγ₀, hp₀⟩
  have hmin₂ : wellFounded_lt.min S₂ ⟨γ₀, lt_of_lt_of_le hγ₀ hα, hp₀⟩ =
      wellFounded_lt.min S₁ ⟨γ₀, hγ₀, hp₀⟩ :=
    WellFounded.min_eq_of_forall_not_lt wellFounded_lt (s := S₂) ⟨lt_of_lt_of_le hγ₁.1 hα, hγ₁.2⟩
      fun _ hδ hlt ↦ wellFounded_lt.not_lt_min S₁ ⟨lt_trans hlt hγ₁.1, hδ.2⟩ hlt
  exact Nat.find_congr' (by rw [hmin₂])

/-- One step of the transfinite staged Kleene S1–S9 evaluation relation at ordinal `α`. -/
def KStageEvalStep (Fbase : (ℕ → ℕ) → ℕ) (α : Ordinal.{0})
    (ih : ∀ β < α, ℕ → ℕ → ℕ → Prop) (e x y : ℕ) : Prop :=
  match KCode.decodeTotal e with
  | .zero => y = 0 | .succ => y = x + 1 | .left => y = x.unpair.1
  | .right => y = x.unpair.2 | .id => y = x | .const n => y = n
  | .pair c₁ c₂ => ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
      ∃ y₁ y₂, ih β₁ hβ₁ c₁.encode x y₁ ∧ ih β₂ hβ₂ c₂.encode x y₂ ∧ y = Nat.pair y₁ y₂
  | .comp c₁ c₂ => ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
      ∃ z, ih β₂ hβ₂ c₂.encode x z ∧ ih β₁ hβ₁ c₁.encode z y
  | .prec c₁ c₂ => match x.unpair.2 with
      | 0 => ∃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ c₁.encode x.unpair.1 y
      | k + 1 => ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
          ∃ r, ih β₁ hβ₁ (KCode.prec c₁ c₂).encode (Nat.pair x.unpair.1 k) r ∧
            ih β₂ hβ₂ c₂.encode (Nat.pair x.unpair.1 (Nat.pair k r)) y
  | .s9 => ∃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ x.unpair.1 x.unpair.2 y
  | .s8Base c => ∃ (β : Ordinal.{0}) (hβ : β < α) (g : ℕ → ℕ),
      (∀ k : ℕ, ih β hβ c.encode (Nat.pair x k) (g k)) ∧ y = Fbase g
  | .s8Inj c => ∃ (β : Ordinal.{0}) (hβ : β < α) (g : ℕ → ℕ),
      (∀ k : ℕ, ih β hβ c.encode (Nat.pair x k) (g k)) ∧ y = kStageMinPair α ih g

/-- Staged S1–S9 evaluation relation relative to `Fbase` up to ordinal stage `α`. -/
noncomputable def KStageEval (Fbase : (ℕ → ℕ) → ℕ) : Ordinal.{0} → ℕ → ℕ → ℕ → Prop :=
  WellFounded.fix wellFounded_lt (KStageEvalStep Fbase)

/-- Unfolding equation for `KStageEval` via `WellFounded.fix_eq`. -/
theorem KStageEval_eq (Fbase : (ℕ → ℕ) → ℕ) (α : Ordinal.{0}) :
    KStageEval Fbase α = KStageEvalStep Fbase α (fun β _ ↦ KStageEval Fbase β) :=
  WellFounded.fix_eq wellFounded_lt (KStageEvalStep Fbase) α

private theorem kStageEval_of_step {Fbase : (ℕ → ℕ) → ℕ} {α : Ordinal.{0}} {e x y : ℕ}
    (h : KStageEvalStep Fbase α (fun β _ ↦ KStageEval Fbase β) e x y) :
    KStageEval Fbase α e x y := by rw [KStageEval_eq]; exact h

/-- Monotonicity of `KStageEval` with respect to the ordinal stage. -/
theorem KStageEval.mono {Fbase : (ℕ → ℕ) → ℕ} {α₁ α₂ : Ordinal.{0}} (hα : α₁ ≤ α₂)
    {e x y : ℕ} (h : KStageEval Fbase α₁ e x y) : KStageEval Fbase α₂ e x y := by
  have hlt {β : Ordinal.{0}} (hβ : β < α₁) := lt_of_lt_of_le hβ hα
  rw [KStageEval_eq] at h ⊢; dsimp only [KStageEvalStep] at h ⊢
  cases hdec : KCode.decodeTotal e <;> simp only [hdec] at h ⊢
  all_goals try exact h
  · rcases h with ⟨β₁, hβ₁, β₂, hβ₂, _, _, h₁, h₂, rfl⟩
    exact ⟨β₁, hlt hβ₁, β₂, hlt hβ₂, _, _, h₁, h₂, rfl⟩
  · rcases h with ⟨β₁, hβ₁, β₂, hβ₂, _, h₁, h₂⟩; exact ⟨β₁, hlt hβ₁, β₂, hlt hβ₂, _, h₁, h₂⟩
  · cases h₂ : x.unpair.2 <;> simp only [h₂] at h ⊢
    · rcases h with ⟨β, hβ, hb⟩; exact ⟨β, hlt hβ, hb⟩
    · rcases h with ⟨β₁, hβ₁, β₂, hβ₂, _, h₁, h₂'⟩; exact ⟨β₁, hlt hβ₁, β₂, hlt hβ₂, _, h₁, h₂'⟩
  · rcases h with ⟨β, hβ, hb⟩; exact ⟨β, hlt hβ, hb⟩
  · rcases h with ⟨β, hβ, g, hg, rfl⟩; exact ⟨β, hlt hβ, g, hg, rfl⟩
  · rcases h with ⟨β, hβ, g, hg, rfl⟩; rename_i c
    exact ⟨β, hlt hβ, g, hg, kStageMinPair_eq_of_le_const hα (KStageEval Fbase)
      ⟨β, hβ, Nat.pair c.encode x, by simpa using hg⟩⟩

/-- Determinacy (functionality) of `KStageEval` at a fixed ordinal stage `α`. -/
theorem KStageEval.det {Fbase : (ℕ → ℕ) → ℕ} :
    ∀ {α : Ordinal.{0}} {e x y₁ y₂ : ℕ},
      KStageEval Fbase α e x y₁ → KStageEval Fbase α e x y₂ → y₁ = y₂ := by
  intro α; induction α using (wellFounded_lt (α := Ordinal.{0})).induction with
  | h α ih =>
    have ih2 : ∀ {a b : Ordinal.{0}}, a < α → b < α → ∀ {e x y₁ y₂ : ℕ},
        KStageEval Fbase a e x y₁ → KStageEval Fbase b e x y₂ → y₁ = y₂ := by
      intro a b ha hb e x y₁ y₂ h₁ h₂; exact ih _ (max_lt ha hb)
        (KStageEval.mono (le_max_left _ _) h₁) (KStageEval.mono (le_max_right _ _) h₂)
    intro e x y₁ y₂ h₁ h₂; rw [KStageEval_eq] at h₁ h₂; dsimp only [KStageEvalStep] at h₁ h₂
    cases hdec : KCode.decodeTotal e <;> simp only [hdec] at h₁ h₂
    all_goals try exact h₁.trans h₂.symm
    · rcases h₁ with ⟨β₁, hβ₁, β₂, hβ₂, _, _, ha₁, hb₁, rfl⟩
      rcases h₂ with ⟨γ₁, hγ₁, γ₂, hγ₂, _, _, ha₂, hb₂, rfl⟩
      rw [ih2 hβ₁ hγ₁ ha₁ ha₂, ih2 hβ₂ hγ₂ hb₁ hb₂]
    · rcases h₁ with ⟨β₁, hβ₁, β₂, hβ₂, _, ha₁, hb₁⟩
      rcases h₂ with ⟨γ₁, hγ₁, γ₂, hγ₂, _, ha₂, hb₂⟩
      have hz := ih2 hβ₂ hγ₂ ha₁ ha₂; subst hz; exact ih2 hβ₁ hγ₁ hb₁ hb₂
    · cases hxp : x.unpair.2 <;> simp only [hxp] at h₁ h₂
      · rcases h₁ with ⟨β₁, hβ₁, hb₁⟩; rcases h₂ with ⟨β₂, hβ₂, hb₂⟩; exact ih2 hβ₁ hβ₂ hb₁ hb₂
      · rcases h₁ with ⟨β₁, hβ₁, β₂, hβ₂, _, ha₁, hb₁⟩
        rcases h₂ with ⟨γ₁, hγ₁, γ₂, hγ₂, _, ha₂, hb₂⟩
        have hr := ih2 hβ₁ hγ₁ ha₁ ha₂; subst hr; exact ih2 hβ₂ hγ₂ hb₁ hb₂
    · rcases h₁ with ⟨β₁, hβ₁, hb₁⟩; rcases h₂ with ⟨β₂, hβ₂, hb₂⟩; exact ih2 hβ₁ hβ₂ hb₁ hb₂
    · rcases h₁ with ⟨β₁, hβ₁, _, hg₁, rfl⟩; rcases h₂ with ⟨β₂, hβ₂, _, hg₂, rfl⟩
      exact congrArg Fbase (funext fun k ↦ ih2 hβ₁ hβ₂ (hg₁ k) (hg₂ k))
    · rcases h₁ with ⟨β₁, hβ₁, g₁, hg₁, rfl⟩; rcases h₂ with ⟨β₂, hβ₂, g₂, hg₂, rfl⟩
      rw [show g₁ = g₂ from funext fun k ↦ ih2 hβ₁ hβ₂ (hg₁ k) (hg₂ k)]

/-- Cross-stage determinacy of `KStageEval`. -/
theorem KStageEval.det_two {Fbase : (ℕ → ℕ) → ℕ} {α₁ α₂ : Ordinal.{0}} {e x y₁ y₂ : ℕ}
    (h₁ : KStageEval Fbase α₁ e x y₁) (h₂ : KStageEval Fbase α₂ e x y₂) : y₁ = y₂ :=
  KStageEval.det (KStageEval.mono (le_max_left α₁ α₂) h₁)
    (KStageEval.mono (le_max_right α₁ α₂) h₂)

/-- The canonical self-consistent injective oracle `kStageInj Fbase`. -/
noncomputable def kStageInj (Fbase : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ) : ℕ :=
  kStageMinPair ω₁ (fun β _ ↦ KStageEval Fbase β) g

/-- Staged Kleene S1–S9 evaluation at stage `ω₁` relative to `Fbase` and `kStageInj Fbase`. -/
noncomputable def KEval (Fbase : (ℕ → ℕ) → ℕ) (e x y : ℕ) : Prop := KStageEval Fbase ω₁ e x y

/-- Determinacy of `KEval`. -/
theorem KEval.det {Fbase : (ℕ → ℕ) → ℕ} {e x y₁ y₂ : ℕ}
    (h₁ : KEval Fbase e x y₁) (h₂ : KEval Fbase e x y₂) : y₁ = y₂ := KStageEval.det h₁ h₂

/-- At any limit ordinal `α`, convergence at stage `α` reduces to convergence below `α`. -/
theorem KStageEval_limit_iff {Fbase : (ℕ → ℕ) → ℕ} {α : Ordinal.{0}}
    (hα : Order.IsSuccLimit α) {e x y : ℕ} :
    KStageEval Fbase α e x y ↔ ∃ β < α, KStageEval Fbase β e x y := by
  refine ⟨fun h ↦ ?_, fun ⟨β, hβ, hb⟩ ↦ KStageEval.mono (le_of_lt hβ) hb⟩
  have hlim₂ {β₁ β₂ : Ordinal.{0}} (h₁ : β₁ < α) (h₂ : β₂ < α) : max β₁ β₂ + 1 < α ∧
      β₁ < max β₁ β₂ + 1 ∧ β₂ < max β₁ β₂ + 1 :=
    ⟨hα.add_one_lt (max_lt h₁ h₂), (le_max_left _ _).trans_lt (Order.lt_succ _),
      (le_max_right _ _).trans_lt (Order.lt_succ _)⟩
  have mk {β : Ordinal.{0}} (hβ : β < α) (hs : KStageEvalStep Fbase β
      (fun γ _ ↦ KStageEval Fbase γ) e x y) : ∃ γ < α, KStageEval Fbase γ e x y :=
    ⟨β, hβ, kStageEval_of_step hs⟩
  rw [KStageEval_eq] at h; dsimp only [KStageEvalStep] at h
  cases hdec : KCode.decodeTotal e <;> simp only [hdec] at h
  all_goals try exact mk hα.bot_lt <| by simp only [KStageEvalStep, hdec]; exact h
  · rcases h with ⟨β₁, hβ₁, β₂, hβ₂, _, _, h₁, h₂, rfl⟩; obtain ⟨h0, h1, h2⟩ := hlim₂ hβ₁ hβ₂
    exact mk h0 <| by simp only [KStageEvalStep, hdec]; exact ⟨_, h1, _, h2, _, _, h₁, h₂, rfl⟩
  · rcases h with ⟨β₁, hβ₁, β₂, hβ₂, z, h₁, h₂⟩; obtain ⟨h0, h1, h2⟩ := hlim₂ hβ₁ hβ₂
    exact mk h0 <| by simp only [KStageEvalStep, hdec]; exact ⟨_, h1, _, h2, z, h₁, h₂⟩
  · cases hxp : x.unpair.2 <;> simp only [hxp] at h
    · rcases h with ⟨β, hβ, hb⟩; exact mk (hα.add_one_lt hβ) <| by
        simp only [KStageEvalStep, hdec, hxp]; exact ⟨β, Order.lt_succ _, hb⟩
    · rcases h with ⟨β₁, hβ₁, β₂, hβ₂, r, h₁, h₂⟩; obtain ⟨h0, h1, h2⟩ := hlim₂ hβ₁ hβ₂
      exact mk h0 <| by simp only [KStageEvalStep, hdec, hxp]; exact ⟨_, h1, _, h2, r, h₁, h₂⟩
  · rcases h with ⟨β, hβ, hb⟩; exact mk (hα.add_one_lt hβ) <| by
      simp only [KStageEvalStep, hdec]; exact ⟨β, Order.lt_succ _, hb⟩
  · rcases h with ⟨β, hβ, g, hg, rfl⟩; exact mk (hα.add_one_lt hβ) <| by
      simp only [KStageEvalStep, hdec]; exact ⟨β, Order.lt_succ _, g, hg, rfl⟩
  · rcases h with ⟨β, hβ, g, hg, rfl⟩; rename_i c; have hlt := hα.add_one_lt hβ
    exact mk hlt <| by simp only [KStageEvalStep, hdec]; exact ⟨β, Order.lt_succ _, g, hg,
      (kStageMinPair_eq_of_le_const (le_of_lt hlt) (KStageEval Fbase)
        ⟨β, Order.lt_succ _, Nat.pair c.encode x, by simpa using hg⟩).symm⟩

/-- Characterization of `KEval` as convergence at some countable ordinal stage `β < ω₁`. -/
theorem kEval_iff_exists_stage {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ} :
    KEval Fbase e x y ↔ ∃ β < ω₁, KStageEval Fbase β e x y :=
  KStageEval_limit_iff (Cardinal.isSuccLimit_omega 1)

end StagedEvaluation

section ComputationTree

/-- Standard inductive Kleene S1–S9 computation-tree relation `KTree Fbase Finj e x y`. -/
inductive KTree (Fbase Finj : (ℕ → ℕ) → ℕ) : ℕ → ℕ → ℕ → Prop
  | zero {e x : ℕ} (h : KCode.decodeTotal e = .zero) : KTree Fbase Finj e x 0
  | succ {x : ℕ} : KTree Fbase Finj KCode.succ.encode x (x + 1)
  | left {x : ℕ} : KTree Fbase Finj KCode.left.encode x x.unpair.1
  | right {x : ℕ} : KTree Fbase Finj KCode.right.encode x x.unpair.2
  | id {x : ℕ} : KTree Fbase Finj KCode.id.encode x x
  | const {n x : ℕ} : KTree Fbase Finj (KCode.const n).encode x n
  | pair {c₁ c₂ : KCode} {x y₁ y₂ : ℕ} : KTree Fbase Finj c₁.encode x y₁ →
      KTree Fbase Finj c₂.encode x y₂ →
        KTree Fbase Finj (KCode.pair c₁ c₂).encode x (Nat.pair y₁ y₂)
  | comp {c₁ c₂ : KCode} {x z y : ℕ} : KTree Fbase Finj c₂.encode x z →
      KTree Fbase Finj c₁.encode z y → KTree Fbase Finj (KCode.comp c₁ c₂).encode x y
  | prec_zero {c₁ c₂ : KCode} {a y : ℕ} :
      KTree Fbase Finj c₁.encode a y → KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair a 0) y
  | prec_succ {c₁ c₂ : KCode} {a k r y : ℕ} :
      KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair a k) r →
      KTree Fbase Finj c₂.encode (Nat.pair a (Nat.pair k r)) y →
      KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair a (k + 1)) y
  | s9 {e x y : ℕ} : KTree Fbase Finj e x y → KTree Fbase Finj KCode.s9.encode (Nat.pair e x) y
  | s8Base {c : KCode} {x : ℕ} {g : ℕ → ℕ} :
      (∀ k : ℕ, KTree Fbase Finj c.encode (Nat.pair x k) (g k)) →
      KTree Fbase Finj (KCode.s8Base c).encode x (Fbase g)
  | s8Inj {c : KCode} {x : ℕ} {g : ℕ → ℕ} :
      (∀ k : ℕ, KTree Fbase Finj c.encode (Nat.pair x k) (g k)) →
      KTree Fbase Finj (KCode.s8Inj c).encode x (Finj g)

variable {Fbase Finj : (ℕ → ℕ) → ℕ}

/-- Convenience constructor for `KCode.zero` in `KTree`. -/
@[simp] theorem KTree.zero_encode {x : ℕ} : KTree Fbase Finj KCode.zero.encode x 0 :=
  KTree.zero (KCode.decodeTotal_encode .zero)

/-- Unpaired `s9` rule for `KTree`. -/
theorem KTree.s9_unpair {z y : ℕ} (h : KTree Fbase Finj z.unpair.1 z.unpair.2 y) :
    KTree Fbase Finj KCode.s9.encode z y := by simpa only [Nat.pair_unpair] using KTree.s9 h

private theorem kTree_cases_aux {e x y : ℕ} (h : KTree Fbase Finj e x y) :
    match KCode.decodeTotal e with
    | .zero => y = 0 | .succ => y = x + 1 | .left => y = x.unpair.1
    | .right => y = x.unpair.2 | .id => y = x | .const n => y = n
    | .pair c₁ c₂ => ∃ y₁ y₂, KTree Fbase Finj c₁.encode x y₁ ∧ KTree Fbase Finj c₂.encode x y₂ ∧
        y = Nat.pair y₁ y₂
    | .comp c₁ c₂ => ∃ z, KTree Fbase Finj c₂.encode x z ∧ KTree Fbase Finj c₁.encode z y
    | .prec c₁ c₂ => match x.unpair.2 with
        | 0 => KTree Fbase Finj c₁.encode x.unpair.1 y
        | k + 1 => ∃ r, KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair x.unpair.1 k) r ∧
            KTree Fbase Finj c₂.encode (Nat.pair x.unpair.1 (Nat.pair k r)) y
    | .s9 => KTree Fbase Finj x.unpair.1 x.unpair.2 y
    | .s8Base c => ∃ g, (∀ k, KTree Fbase Finj c.encode (Nat.pair x k) (g k)) ∧ y = Fbase g
    | .s8Inj c => ∃ g, (∀ k, KTree Fbase Finj c.encode (Nat.pair x k) (g k)) ∧ y = Finj g := by
  cases h with
  | zero he => simp [he]
  | succ | left | right | id | const => simp
  | pair h₁ h₂ => rw [KCode.decodeTotal_encode]; exact ⟨_, _, h₁, h₂, rfl⟩
  | comp h₁ h₂ => rw [KCode.decodeTotal_encode]; exact ⟨_, h₁, h₂⟩
  | prec_zero h₁ => simpa using h₁
  | prec_succ h₁ h₂ => simpa using ⟨_, h₁, h₂⟩
  | s9 h₁ => simpa using h₁
  | s8Base hg | s8Inj hg => rw [KCode.decodeTotal_encode]; exact ⟨_, hg, rfl⟩

/-- Inversion lemma for `KTree` at codes decoding to `KCode.zero`. -/
theorem KTree.zero_iff {e x y : ℕ} (he : KCode.decodeTotal e = .zero) :
    KTree Fbase Finj e x y ↔ y = 0 :=
  ⟨fun h ↦ by simpa [he] using kTree_cases_aux h, fun hy ↦ hy ▸ KTree.zero he⟩

/-- Inversion lemma for `KTree` at `KCode.succ`. -/
@[simp] theorem KTree.succ_iff {x y : ℕ} : KTree Fbase Finj KCode.succ.encode x y ↔ y = x + 1 :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun hy ↦ hy ▸ KTree.succ⟩

/-- Inversion lemma for `KTree` at `KCode.left`. -/
@[simp] theorem KTree.left_iff {x y : ℕ} :
    KTree Fbase Finj KCode.left.encode x y ↔ y = x.unpair.1 :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun hy ↦ hy ▸ KTree.left⟩

/-- Inversion lemma for `KTree` at `KCode.right`. -/
@[simp] theorem KTree.right_iff {x y : ℕ} :
    KTree Fbase Finj KCode.right.encode x y ↔ y = x.unpair.2 :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun hy ↦ hy ▸ KTree.right⟩

/-- Inversion lemma for `KTree` at `KCode.id`. -/
@[simp] theorem KTree.id_iff {x y : ℕ} : KTree Fbase Finj KCode.id.encode x y ↔ y = x :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun hy ↦ hy ▸ KTree.id⟩

/-- Inversion lemma for `KTree` at `KCode.const n`. -/
@[simp] theorem KTree.const_iff {n x y : ℕ} : KTree Fbase Finj (KCode.const n).encode x y ↔ y = n :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun hy ↦ hy ▸ KTree.const⟩

/-- Inversion lemma for `KTree` at `KCode.pair c₁ c₂`. -/
theorem KTree.pair_iff {c₁ c₂ : KCode} {x y : ℕ} :
    KTree Fbase Finj (KCode.pair c₁ c₂).encode x y ↔ ∃ y₁ y₂,
      KTree Fbase Finj c₁.encode x y₁ ∧ KTree Fbase Finj c₂.encode x y₂ ∧ y = Nat.pair y₁ y₂ :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun ⟨_, _, h₁, h₂, hy⟩ ↦ hy ▸ KTree.pair h₁ h₂⟩

/-- Inversion lemma for `KTree` at `KCode.comp c₁ c₂`. -/
theorem KTree.comp_iff {c₁ c₂ : KCode} {x y : ℕ} :
    KTree Fbase Finj (KCode.comp c₁ c₂).encode x y ↔
      ∃ z, KTree Fbase Finj c₂.encode x z ∧ KTree Fbase Finj c₁.encode z y :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun ⟨_, h₁, h₂⟩ ↦ KTree.comp h₁ h₂⟩

/-- Inversion lemma for `KTree` at `KCode.prec c₁ c₂` in the zero step. -/
theorem KTree.prec_zero_iff {c₁ c₂ : KCode} {a y : ℕ} :
    KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair a 0) y ↔ KTree Fbase Finj c₁.encode a y :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, KTree.prec_zero⟩

/-- Inversion lemma for `KTree` at `KCode.prec c₁ c₂` in the successor step. -/
theorem KTree.prec_succ_iff {c₁ c₂ : KCode} {a k y : ℕ} :
    KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair a (k + 1)) y ↔
      ∃ r, KTree Fbase Finj (KCode.prec c₁ c₂).encode (Nat.pair a k) r ∧
        KTree Fbase Finj c₂.encode (Nat.pair a (Nat.pair k r)) y :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun ⟨_, h₁, h₂⟩ ↦ KTree.prec_succ h₁ h₂⟩

/-- Inversion lemma for `KTree` at `KCode.s9`. -/
theorem KTree.s9_iff {x y : ℕ} :
    KTree Fbase Finj KCode.s9.encode x y ↔ KTree Fbase Finj x.unpair.1 x.unpair.2 y :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, KTree.s9_unpair⟩

/-- Inversion lemma for `KTree` at `KCode.s8Base c`. -/
theorem KTree.s8Base_iff {c : KCode} {x y : ℕ} :
    KTree Fbase Finj (KCode.s8Base c).encode x y ↔
      ∃ g : ℕ → ℕ, (∀ k : ℕ, KTree Fbase Finj c.encode (Nat.pair x k) (g k)) ∧ y = Fbase g :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun ⟨_, hg, hy⟩ ↦ hy ▸ KTree.s8Base hg⟩

/-- Inversion lemma for `KTree` at `KCode.s8Inj c`. -/
theorem KTree.s8Inj_iff {c : KCode} {x y : ℕ} :
    KTree Fbase Finj (KCode.s8Inj c).encode x y ↔
      ∃ g : ℕ → ℕ, (∀ k : ℕ, KTree Fbase Finj c.encode (Nat.pair x k) (g k)) ∧ y = Finj g :=
  ⟨fun h ↦ by simpa using kTree_cases_aux h, fun ⟨_, hg, hy⟩ ↦ hy ▸ KTree.s8Inj hg⟩

/-- Determinacy (functionality) of `KTree` for arbitrary oracles `Fbase` and `Finj`. -/
theorem KTree.det {e x y₁ y₂ : ℕ}
    (h₁ : KTree Fbase Finj e x y₁) (h₂ : KTree Fbase Finj e x y₂) : y₁ = y₂ := by
  induction h₁ generalizing y₂ with
  | zero he => exact ((KTree.zero_iff he).mp h₂).symm
  | succ => exact (KTree.succ_iff.mp h₂).symm
  | left => exact (KTree.left_iff.mp h₂).symm
  | right => exact (KTree.right_iff.mp h₂).symm
  | id => exact (KTree.id_iff.mp h₂).symm
  | const => exact (KTree.const_iff.mp h₂).symm
  | pair _ _ ih₁ ih₂ =>
    rcases KTree.pair_iff.mp h₂ with ⟨_, _, hb₁, hb₂, rfl⟩; rw [ih₁ hb₁, ih₂ hb₂]
  | comp _ _ ih₁ ih₂ =>
    rcases KTree.comp_iff.mp h₂ with ⟨_, hz₁, hz₂⟩; have hz := ih₁ hz₁; subst hz; exact ih₂ hz₂
  | prec_zero _ ih => exact ih (KTree.prec_zero_iff.mp h₂)
  | prec_succ _ _ ih₁ ih₂ =>
    rcases KTree.prec_succ_iff.mp h₂ with ⟨_, hr₁, hr₂⟩; have hr := ih₁ hr₁; subst hr; exact ih₂ hr₂
  | s9 _ ih => exact ih (by simpa using KTree.s9_iff.mp h₂)
  | s8Base _ ih =>
    rcases KTree.s8Base_iff.mp h₂ with ⟨_, hg₂, rfl⟩
    exact congrArg Fbase (funext fun k ↦ ih k (hg₂ k))
  | s8Inj _ ih =>
    rcases KTree.s8Inj_iff.mp h₂ with ⟨_, hg₂, rfl⟩
    exact congrArg Finj (funext fun k ↦ ih k (hg₂ k))

private theorem kTree_to_kEval {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ}
    (h : KTree Fbase (kStageInj Fbase) e x y) : KEval Fbase e x y := by
  induction h with
  | zero he => exact kStageEval_of_step <| by simp only [KStageEvalStep, he]
  | succ | left | right | id | const =>
    exact kStageEval_of_step <| by simp only [KStageEvalStep, KCode.decodeTotal_encode]
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨β₁, hβ₁, hb₁⟩ := kEval_iff_exists_stage.mp ih₁
    obtain ⟨β₂, hβ₂, hb₂⟩ := kEval_iff_exists_stage.mp ih₂
    exact kStageEval_of_step <| by
      simp only [KStageEvalStep, KCode.decodeTotal_encode]
      exact ⟨β₁, hβ₁, β₂, hβ₂, _, _, hb₁, hb₂, rfl⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨β₂, hβ₂, hb₂⟩ := kEval_iff_exists_stage.mp ih₁
    obtain ⟨β₁, hβ₁, hb₁⟩ := kEval_iff_exists_stage.mp ih₂
    exact kStageEval_of_step <| by
      simp only [KStageEvalStep, KCode.decodeTotal_encode]; exact ⟨β₁, hβ₁, β₂, hβ₂, _, hb₂, hb₁⟩
  | prec_zero _ ih | s9 _ ih =>
    obtain ⟨β, hβ, hb⟩ := kEval_iff_exists_stage.mp ih
    exact kStageEval_of_step <| by
      simp only [KStageEvalStep, KCode.decodeTotal_encode, Nat.unpair_pair]; exact ⟨β, hβ, hb⟩
  | prec_succ _ _ ih₁ ih₂ =>
    obtain ⟨β₁, hβ₁, hb₁⟩ := kEval_iff_exists_stage.mp ih₁
    obtain ⟨β₂, hβ₂, hb₂⟩ := kEval_iff_exists_stage.mp ih₂
    exact kStageEval_of_step <| by
      simp only [KStageEvalStep, KCode.decodeTotal_encode, Nat.unpair_pair]
      exact ⟨β₁, hβ₁, β₂, hβ₂, _, hb₁, hb₂⟩
  | s8Base _ ih | s8Inj _ ih =>
    choose β hβ hb using fun k ↦ kEval_iff_exists_stage.mp (ih k)
    exact kStageEval_of_step <| by
      simp only [KStageEvalStep, KCode.decodeTotal_encode]
      exact ⟨⨆ k, β k, Ordinal.iSup_lt_omega_one hβ, _,
        fun k ↦ KStageEval.mono (Ordinal.le_iSup β k) (hb k), rfl⟩

private theorem kStageEval_to_kTree {Fbase : (ℕ → ℕ) → ℕ} :
    ∀ {β : Ordinal.{0}}, β < ω₁ → ∀ {e x y : ℕ},
      KStageEval Fbase β e x y → KTree Fbase (kStageInj Fbase) e x y := by
  intro β; induction β using (wellFounded_lt (α := Ordinal.{0})).induction with
  | h β ih =>
    intro hβ e x y hev; rw [KStageEval_eq] at hev; dsimp only [KStageEvalStep] at hev
    have hlt {γ : Ordinal.{0}} (hγ : γ < β) : γ < ω₁ := lt_trans hγ hβ
    rcases KCode.decodeTotal_eq_zero_or_encode e with hzero | heq
    · simp only [hzero] at hev; subst hev; exact KTree.zero hzero
    · rw [heq] at hev ⊢
      cases hc : KCode.decodeTotal e <;> simp only [hc, KCode.decodeTotal_encode] at hev ⊢
      all_goals try
        subst hev; first | exact KTree.zero_encode | exact KTree.succ | exact KTree.left |
          exact KTree.right | exact KTree.id | exact KTree.const
      · rcases hev with ⟨β₁, hβ₁, β₂, hβ₂, _, _, h₁, h₂, rfl⟩
        exact KTree.pair (ih β₁ hβ₁ (hlt hβ₁) h₁) (ih β₂ hβ₂ (hlt hβ₂) h₂)
      · rcases hev with ⟨β₁, hβ₁, β₂, hβ₂, _, h₁, h₂⟩
        exact KTree.comp (ih β₂ hβ₂ (hlt hβ₂) h₁) (ih β₁ hβ₁ (hlt hβ₁) h₂)
      · rw [← Nat.pair_unpair x]; cases hxp : x.unpair.2 with
        | zero => simp only [hxp] at hev; rcases hev with ⟨γ, hγ, hg⟩
                  exact KTree.prec_zero (ih γ hγ (hlt hγ) hg)
        | succ k => simp only [hxp] at hev; rcases hev with ⟨β₁, hβ₁, β₂, hβ₂, _, h₁, h₂⟩
                    exact KTree.prec_succ (ih β₁ hβ₁ (hlt hβ₁) h₁) (ih β₂ hβ₂ (hlt hβ₂) h₂)
      · rcases hev with ⟨γ, hγ, hg⟩; exact KTree.s9_unpair (ih γ hγ (hlt hγ) hg)
      · rcases hev with ⟨γ, hγ, _, hg, rfl⟩; exact KTree.s8Base fun k ↦ ih γ hγ (hlt hγ) (hg k)
      · rcases hev with ⟨γ, hγ, g, hg, rfl⟩; rename_i c
        rw [kStageMinPair_eq_of_le_const (le_of_lt hβ) (KStageEval Fbase)
          ⟨γ, hγ, Nat.pair c.encode x, by simpa using hg⟩]
        exact KTree.s8Inj fun k ↦ ih γ hγ (hlt hγ) (hg k)

/-- Equivalence between inductive S1–S9 computation trees and staged evaluation `KEval Fbase`. -/
theorem kTree_iff_kEval {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ} :
    KTree Fbase (kStageInj Fbase) e x y ↔ KEval Fbase e x y :=
  ⟨kTree_to_kEval, fun h ↦
    let ⟨_, hβ, hb⟩ := kEval_iff_exists_stage.mp h; kStageEval_to_kTree hβ hb⟩

/-- Equivalence between `KTree Fbase (kStageInj Fbase)` and existence of a stage `β < ω₁`. -/
theorem kTree_iff_exists_stage {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ} :
    KTree Fbase (kStageInj Fbase) e x y ↔ ∃ β < ω₁, KStageEval Fbase β e x y :=
  kTree_iff_kEval.trans kEval_iff_exists_stage

/-- Every `(Fbase, kStageInj Fbase)`-computable `g` is computed by the pair `kStageInj Fbase g`. -/
theorem kStageInj_spec {Fbase : (ℕ → ℕ) → ℕ} {g : ℕ → ℕ}
    (hg : ∃ e x : ℕ, ∀ k : ℕ, KTree Fbase (kStageInj Fbase) e (Nat.pair x k) (g k)) :
    ∀ k : ℕ, KTree Fbase (kStageInj Fbase) (kStageInj Fbase g).unpair.1
      (Nat.pair (kStageInj Fbase g).unpair.2 k) (g k) := by
  classical
  rcases hg with ⟨e, x, hex⟩; choose β hβ hb using fun k ↦ kTree_iff_exists_stage.mp (hex k)
  have hmem : ∃ (γ : Ordinal.{0}) (_ : γ < ω₁), ∃ p : ℕ,
      ∀ k : ℕ, KStageEval Fbase γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k) :=
    ⟨⨆ k, β k, Ordinal.iSup_lt_omega_one hβ, Nat.pair e x, by
      simpa using fun k ↦ KStageEval.mono (Ordinal.le_iSup β k) (hb k)⟩
  dsimp only [kStageInj, kStageMinPair]; simp only [hmem, ↓reduceDIte]
  have hγ₀ := wellFounded_lt.min_mem {γ | ∃ _ : γ < ω₁, ∃ p : ℕ,
    ∀ k, KStageEval Fbase γ p.unpair.1 (Nat.pair p.unpair.2 k) (g k)}
    (let ⟨γ, hγ, hp⟩ := hmem; ⟨γ, hγ, hp⟩)
  exact fun k ↦ kStageEval_to_kTree hγ₀.1 ((@Nat.find_spec _ (Classical.decPred _) hγ₀.2) k)

/-- Injectivity of `kStageInj Fbase` on functions computable from `(Fbase, kStageInj Fbase)`. -/
theorem kStageInj_inj {Fbase : (ℕ → ℕ) → ℕ} {g₁ g₂ : ℕ → ℕ}
    (h₁ : ∃ e x : ℕ, ∀ k : ℕ, KTree Fbase (kStageInj Fbase) e (Nat.pair x k) (g₁ k))
    (h₂ : ∃ e x : ℕ, ∀ k : ℕ, KTree Fbase (kStageInj Fbase) e (Nat.pair x k) (g₂ k))
    (heq : kStageInj Fbase g₁ = kStageInj Fbase g₂) : g₁ = g₂ := by
  have hs₁ := kStageInj_spec h₁; have hs₂ := kStageInj_spec h₂; rw [← heq] at hs₂
  exact funext fun k ↦ KTree.det (hs₁ k) (hs₂ k)

/-- $S^m_n$ theorem for `KTree`: `KCode.smn c a` simulates `c` with first paired argument `a`. -/
@[simp] theorem KTree.smn {c : KCode} {a x y : ℕ} :
    KTree Fbase Finj (KCode.smn c a).encode x y ↔ KTree Fbase Finj c.encode (Nat.pair a x) y := by
  simp only [KCode.smn, KTree.comp_iff, KTree.pair_iff, KTree.const_iff, KTree.id_iff]
  exact ⟨fun ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩ ↦ h, fun h ↦ ⟨Nat.pair a x, ⟨a, x, rfl, rfl, rfl⟩, h⟩⟩

/-- $S^m_n$ theorem for `KTree` at any raw code `e : ℕ` via `KCode.decodeTotal`. -/
theorem KTree.smn_decodeTotal {e a x y : ℕ} :
    KTree Fbase Finj (KCode.smn (KCode.decodeTotal e) a).encode x y ↔
      KTree Fbase Finj e (Nat.pair a x) y := by
  rw [KTree.smn]; rcases KCode.decodeTotal_eq_zero_or_encode e with hzero | heq
  · rw [hzero, KTree.zero_iff (KCode.decodeTotal_encode .zero), KTree.zero_iff hzero]
  · rw [← heq]

private theorem kTree_total_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : KCode, ∀ x : ℕ, KTree Fbase Finj c.encode x (f x) := by
  induction hf with
  | zero => exact ⟨.zero, fun _ ↦ KTree.zero_encode⟩
  | succ => exact ⟨.succ, fun _ ↦ KTree.succ⟩
  | left => exact ⟨.left, fun _ ↦ KTree.left⟩
  | right => exact ⟨.right, fun _ ↦ KTree.right⟩
  | pair _ _ ihf ihg => obtain ⟨cf, hcf⟩ := ihf; obtain ⟨cg, hcg⟩ := ihg
                        exact ⟨.pair cf cg, fun x ↦ KTree.pair (hcf x) (hcg x)⟩
  | comp _ _ ihf ihg => obtain ⟨cf, hcf⟩ := ihf; obtain ⟨cg, hcg⟩ := ihg
                        exact ⟨.comp cf cg, fun x ↦ KTree.comp (hcg x) (hcf _)⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf; obtain ⟨cg, hcg⟩ := ihg; refine ⟨.prec cf cg, fun x ↦ ?_⟩
    rw [← Nat.pair_unpair x]; generalize x.unpair.1 = a; generalize x.unpair.2 = n
    induction n with
    | zero => simpa [Nat.unpaired] using KTree.prec_zero (hcf a)
    | succ k ihk => simpa [Nat.unpaired] using KTree.prec_succ ihk (hcg _)

/-- Every primitive recursive function `ℕ → ℕ` is represented by a `KCode` in `KTree`. -/
theorem KTree.total_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : KCode, ∀ x : ℕ, KTree Fbase Finj c.encode x (f x) :=
  kTree_total_of_natPrimrec (Primrec.nat_iff.mp hf)

/-- Every binary primitive recursive function `ℕ → ℕ → ℕ` is represented by a `KCode`. -/
theorem KTree.total_of_primrec₂ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ c : KCode, ∀ a b : ℕ, KTree Fbase Finj c.encode (Nat.pair a b) (f a b) := by
  obtain ⟨c, hc⟩ :=
    KTree.total_of_primrec (Fbase := Fbase) (Finj := Finj) (Primrec₂.unpaired.mpr hf)
  exact ⟨c, fun a b ↦ by simpa [Nat.unpaired] using hc (Nat.pair a b)⟩
end ComputationTree
end KleeneS1S9
