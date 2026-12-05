module

public import PaperLib.Optimization.GameTheory.BimatrixPPAD.SpernerTiles

/-!
# Constant-Size 30-Flag Combinational Final Block for the 2D Sperner Circuit

This module defines the wire/gate code primitives matching `PaperLib.Computability.Complexity.PPAD`,
a small compositional straight-line De Morgan circuit builder, and the fixed instance-independent
30-flag combinational gate list `finalGateList` implementing `finalColorSpec`.

## Main declarations

- `decodeWireCode`, `decodeGateCode`, `encodeGateCode`, `evalWireCode`, `evalGateCode`,
  `evalGateList`, `evalListWire`, `GateListWF`: natural-number wire/gate code evaluation matching
  `Computability.MultiCircuit`.
- `finalColorSpec`: exact 30-flag Boolean specification of `graphColor`.
- `finalGateList`, `finalOut1`, `finalOut2`, `finalGateCount`, `finalGateList_wf`,
  `finalGateList_spec`: concrete constant-size De Morgan circuit evaluating `finalColorSpec`.

## References

- X. Chen, X. Deng, and S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, Journal of the ACM 56(3), 2009, Article 14, doi:10.1145/1516512.1516516.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open _root_.Computability

/-! ### Wire and Gate Code Primitives -/

/-- Decodes a natural-number wire code `t < 2 + numIn + k` into a stage-`k` Boolean circuit wire
over `Fin numIn` (matching `Computability.encodeWireNat`). -/
def decodeWireCode (numIn k t : ℕ) (ht : t < 2 + numIn + k) :
    BooleanCircuit.Wire (Fin numIn) k :=
  if _h0 : t = 0 then .const false
  else if _h1 : t = 1 then .const true
  else if _h2 : t < 2 + numIn then .input ⟨t - 2, by omega⟩
  else .gate ⟨t - (2 + numIn), by omega⟩

/-- Decodes a gate triple `(op, a, b)` with `a, b < 2 + numIn + k` into a stage-`k` De Morgan gate
(`0 = compl`, `1 = inf`, `2 = sup`). -/
def decodeGateCode (numIn k : ℕ) (g : ℕ × ℕ × ℕ)
    (ha : g.2.1 < 2 + numIn + k) (hb : g.2.2 < 2 + numIn + k) :
    BooleanCircuit.Gate (Fin numIn) k :=
  if g.1 = 0 then .compl (decodeWireCode numIn k g.2.1 ha)
  else if g.1 = 1 then .inf (decodeWireCode numIn k g.2.1 ha) (decodeWireCode numIn k g.2.2 hb)
  else .sup (decodeWireCode numIn k g.2.1 ha) (decodeWireCode numIn k g.2.2 hb)

/-- Encodes a `BooleanCircuit.Gate (Fin n) k` as `(op, a, b) : ℕ × ℕ × ℕ` matching `PPAD.lean`. -/
def encodeGateCode {n k : ℕ} : BooleanCircuit.Gate (Fin n) k → ℕ × ℕ × ℕ
  | .compl w => (0, encodeWireNat w, 0)
  | .inf w₁ w₂ => (1, encodeWireNat w₁, encodeWireNat w₂)
  | .sup w₁ w₂ => (2, encodeWireNat w₁, encodeWireNat w₂)

theorem encodeGateCode_compl {n k : ℕ} (w : BooleanCircuit.Wire (Fin n) k) :
    encodeGateCode (.compl w) = (0, encodeWireNat w, 0) := by rfl

theorem encodeGateCode_inf {n k : ℕ} (w₁ w₂ : BooleanCircuit.Wire (Fin n) k) :
    encodeGateCode (.inf w₁ w₂) = (1, encodeWireNat w₁, encodeWireNat w₂) := by rfl

theorem encodeGateCode_sup {n k : ℕ} (w₁ w₂ : BooleanCircuit.Wire (Fin n) k) :
    encodeGateCode (.sup w₁ w₂) = (2, encodeWireNat w₁, encodeWireNat w₂) := by rfl

/-- Evaluates a wire code `w` in a circuit with input `v : Fin numIn → Bool` and gate-value array
`gv : ℕ → Bool`. -/
def evalWireCode {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (w : ℕ) : Bool :=
  if _h0 : w = 0 then false
  else if _h1 : w = 1 then true
  else if _h2 : w < 2 + numIn then v ⟨w - 2, by omega⟩
  else gv (w - (2 + numIn))

theorem evalWireCode_def {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (w : ℕ) :
    evalWireCode v gv w =
      if _h0 : w = 0 then false
      else if _h1 : w = 1 then true
      else if _h2 : w < 2 + numIn then v ⟨w - 2, by omega⟩
      else gv (w - (2 + numIn)) := by rfl

/-- Evaluates a gate code `(op, a, b)` using `evalWireCode`. -/
def evalGateCode {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then !(evalWireCode v gv g.2.1)
  else if g.1 = 1 then evalWireCode v gv g.2.1 && evalWireCode v gv g.2.2
  else evalWireCode v gv g.2.1 || evalWireCode v gv g.2.2

theorem evalGateCode_def {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) (g : ℕ × ℕ × ℕ) :
    evalGateCode v gv g =
      if g.1 = 0 then !(evalWireCode v gv g.2.1)
      else if g.1 = 1 then evalWireCode v gv g.2.1 && evalWireCode v gv g.2.2
      else evalWireCode v gv g.2.1 || evalWireCode v gv g.2.2 := by rfl

theorem evalVal_decodeWireCode {numIn k : ℕ} (v : Fin numIn → Bool)
    (gv : ℕ → Bool) (w : ℕ) (hw : w < 2 + numIn + k) :
    (decodeWireCode numIn k w hw).evalVal v (fun j : Fin k ↦ gv j.1) =
      evalWireCode v gv w := by
  unfold decodeWireCode evalWireCode
  split_ifs <;> rfl

theorem evalVal_decodeGateCode {numIn k : ℕ} (v : Fin numIn → Bool)
    (gv : ℕ → Bool) (g : ℕ × ℕ × ℕ)
    (ha : g.2.1 < 2 + numIn + k) (hb : g.2.2 < 2 + numIn + k) :
    (decodeGateCode numIn k g ha hb).evalVal v (fun j : Fin k ↦ gv j.1) =
      evalGateCode v gv g := by
  unfold decodeGateCode evalGateCode
  split_ifs <;>
    simp only [BooleanCircuit.Gate.evalVal_compl, BooleanCircuit.Gate.evalVal_inf,
      BooleanCircuit.Gate.evalVal_sup, evalVal_decodeWireCode] <;>
    cases evalWireCode v gv g.2.1 <;> cases evalWireCode v gv g.2.2 <;> rfl

/-- Constant wire `0` evaluates to `false`. -/
@[simp] theorem evalWireCode_zero {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) :
    evalWireCode v gv 0 = false := by rfl

/-- Constant wire `1` evaluates to `true`. -/
@[simp] theorem evalWireCode_one {numIn : ℕ} (v : Fin numIn → Bool) (gv : ℕ → Bool) :
    evalWireCode v gv 1 = true := by rfl

theorem encodeGateCode_wf {n k : ℕ} (g : BooleanCircuit.Gate (Fin n) k) :
    (encodeGateCode g).1 < 3 ∧
      (encodeGateCode g).2.1 < 2 + n + k ∧ (encodeGateCode g).2.2 < 2 + n + k := by
  cases g with
  | compl w => exact ⟨by dsimp [encodeGateCode]; decide, encodeWireNat_lt w,
      by dsimp [encodeGateCode]; omega⟩
  | inf w₁ w₂ => exact ⟨by dsimp [encodeGateCode]; decide, encodeWireNat_lt w₁, encodeWireNat_lt w₂⟩
  | sup w₁ w₂ => exact ⟨by dsimp [encodeGateCode]; decide, encodeWireNat_lt w₁, encodeWireNat_lt w₂⟩

/-- Evaluates a gate list `gs : List (ℕ × ℕ × ℕ)` sequentially on `numIn` inputs by recursion on
gate index `k`. -/
def evalGateList {numIn : ℕ} (gs : List (ℕ × ℕ × ℕ)) (v : Fin numIn → Bool) : ℕ → Bool
  | 0 => evalGateCode v (fun _ ↦ false) (gs.getD 0 (0, 0, 0))
  | k + 1 =>
      let prev := fun j ↦ if j ≤ k then evalGateList gs v j else false
      evalGateCode v prev (gs.getD (k + 1) (0, 0, 0))

/-- Evaluates wire code `w` against a gate list `gs`. -/
def evalListWire {numIn : ℕ} (gs : List (ℕ × ℕ × ℕ)) (v : Fin numIn → Bool) (w : ℕ) : Bool :=
  evalWireCode v (evalGateList gs v) w

theorem evalListWire_def {numIn : ℕ} (gs : List (ℕ × ℕ × ℕ)) (v : Fin numIn → Bool) (w : ℕ) :
    evalListWire gs v w = evalWireCode v (evalGateList gs v) w := by rfl

/-- Well-formedness predicate for a gate list `gs` over `numIn` inputs. -/
def GateListWF (numIn : ℕ) (gs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ k (hk : k < gs.length),
    (gs[k]).1 < 3 ∧ (gs[k]).2.1 < 2 + numIn + k ∧ (gs[k]).2.2 < 2 + numIn + k

theorem evalWireCode_congr {numIn : ℕ} (v : Fin numIn → Bool)
    {gv₁ gv₂ : ℕ → Bool} {k w : ℕ} (hw : w < 2 + numIn + k)
    (h : ∀ j < k, gv₁ j = gv₂ j) :
    evalWireCode v gv₁ w = evalWireCode v gv₂ w := by
  unfold evalWireCode
  split_ifs with h0 h1 h2
  · rfl
  · rfl
  · rfl
  · exact h (w - (2 + numIn)) (by omega)

theorem evalGateCode_congr {numIn : ℕ} (v : Fin numIn → Bool)
    {gv₁ gv₂ : ℕ → Bool} {k : ℕ} {g : ℕ × ℕ × ℕ}
    (ha : g.2.1 < 2 + numIn + k) (hb : g.2.2 < 2 + numIn + k)
    (h : ∀ j < k, gv₁ j = gv₂ j) :
    evalGateCode v gv₁ g = evalGateCode v gv₂ g := by
  unfold evalGateCode
  rw [evalWireCode_congr v ha h, evalWireCode_congr v hb h]

theorem evalGateList_eq {numIn : ℕ} {gs : List (ℕ × ℕ × ℕ)} (hwf : GateListWF numIn gs)
    (v : Fin numIn → Bool) {k : ℕ} (hk : k < gs.length) :
    evalGateList gs v k = evalGateCode v (evalGateList gs v) (gs[k]) := by
  have ⟨_, ha, hb⟩ := hwf k hk
  cases k with
  | zero =>
    rw [evalGateList, List.getD_eq_getElem _ _ hk]
    exact evalGateCode_congr v ha hb (fun j hj ↦ by omega)
  | succ k' =>
    rw [evalGateList, List.getD_eq_getElem _ _ hk]
    exact evalGateCode_congr v ha hb (fun j hj ↦ by simp [show j ≤ k' by omega])

private lemma evalGateList_prefix {numIn : ℕ} {gs₁ gs₂ : List (ℕ × ℕ × ℕ)}
    (hwf₁ : GateListWF numIn gs₁) (hwf₂ : GateListWF numIn gs₂)
    (hpre : ∀ k < gs₁.length, gs₂.getD k (0, 0, 0) = gs₁.getD k (0, 0, 0))
    (hlen : gs₁.length ≤ gs₂.length) (v : Fin numIn → Bool) :
    ∀ k < gs₁.length, evalGateList gs₂ v k = evalGateList gs₁ v k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hk₂ : k < gs₂.length := lt_of_lt_of_le hk hlen
    rw [evalGateList_eq hwf₂ v hk₂, evalGateList_eq hwf₁ v hk]
    have hget : gs₂[k] = gs₁[k] := by
      have := hpre k hk
      rwa [List.getD_eq_getElem _ _ hk₂, List.getD_eq_getElem _ _ hk] at this
    rw [hget]
    have ⟨_, ha, hb⟩ := hwf₁ k hk
    exact evalGateCode_congr v ha hb (fun j hj ↦ ih j hj (lt_trans hj hk))

/-! ### Compositional Builder Monad -/

private structure BState (numIn : ℕ) where
  gates : List (ℕ × ℕ × ℕ)
  wf : GateListWF numIn gates

private abbrev Bld (numIn : ℕ) (α : Type) := BState numIn → α × BState numIn

private def bPure {numIn : ℕ} {α : Type} (a : α) : Bld numIn α := fun s ↦ (a, s)

private def bBind {numIn : ℕ} {α β : Type} (m : Bld numIn α) (f : α → Bld numIn β) :
    Bld numIn β := fun s ↦
  let p := m s; f p.1 p.2

private lemma gateListWF_append_singleton {numIn : ℕ} {gs : List (ℕ × ℕ × ℕ)}
    (hwf : GateListWF numIn gs) {g : ℕ × ℕ × ℕ}
    (hg : g.1 < 3 ∧ g.2.1 < 2 + numIn + gs.length ∧ g.2.2 < 2 + numIn + gs.length) :
    GateListWF numIn (gs ++ [g]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf k hlt
  · have hkeq : k = gs.length := by omega
    subst hkeq
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hg

private def pushGate {numIn : ℕ} (op a b : ℕ) : Bld numIn ℕ := fun s ↦
  let n := 2 + numIn + s.gates.length
  let op' := if op < 3 then op else 0
  let a' := if a < n then a else 0
  let b' := if b < n then b else 0
  let g := (op', a', b')
  have hg : g.1 < 3 ∧ g.2.1 < n ∧ g.2.2 < n := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [g, op', a', b'] <;> split_ifs <;> omega
  (n, ⟨s.gates ++ [g], gateListWF_append_singleton s.wf hg⟩)

private def BState.Extends {numIn : ℕ} (s₁ s₂ : BState numIn) : Prop :=
  s₁.gates.length ≤ s₂.gates.length ∧
    ∀ k < s₁.gates.length, s₂.gates.getD k (0, 0, 0) = s₁.gates.getD k (0, 0, 0)

private lemma BState.Extends.refl {numIn : ℕ} (s : BState numIn) : s.Extends s :=
  ⟨le_refl _, fun _ _ ↦ rfl⟩

private lemma BState.Extends.trans {numIn : ℕ} {s₁ s₂ s₃ : BState numIn}
    (h₁₂ : s₁.Extends s₂) (h₂₃ : s₂.Extends s₃) : s₁.Extends s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun k hk ↦ (h₂₃.2 k (lt_of_lt_of_le hk h₁₂.1)).trans (h₁₂.2 k hk)⟩

private lemma BState.Extends.evalWire {numIn : ℕ} {s₁ s₂ : BState numIn}
    (hext : s₁.Extends s₂) (v : Fin numIn → Bool) {w : ℕ}
    (hw : w < 2 + numIn + s₁.gates.length) :
    evalListWire s₂.gates v w = evalListWire s₁.gates v w := by
  unfold evalListWire
  exact evalWireCode_congr v hw
    (fun j hj ↦ evalGateList_prefix s₁.wf s₂.wf hext.2 hext.1 v j hj)

private structure WireOK {numIn : ℕ} (s : BState numIn) (w : ℕ)
    (f : (Fin numIn → Bool) → Bool) : Prop where
  wf : w < 2 + numIn + s.gates.length
  eval : ∀ v, evalListWire s.gates v w = f v

private lemma WireOK.mono {numIn : ℕ} {s₁ s₂ : BState numIn} {w : ℕ}
    {f : (Fin numIn → Bool) → Bool} (h : WireOK s₁ w f) (he : s₁.Extends s₂) :
    WireOK s₂ w f :=
  ⟨by have := h.wf; have := he.1; omega, fun v ↦ by rw [he.evalWire v h.wf, h.eval v]⟩

private lemma pushGate_spec {numIn : ℕ} (op a b : ℕ) (s : BState numIn)
    (hop : op < 3) (ha : a < 2 + numIn + s.gates.length) (hb : b < 2 + numIn + s.gates.length) :
    let res := pushGate op a b s
    s.Extends res.2 ∧ res.1 < 2 + numIn + res.2.gates.length ∧
      ∀ v : Fin numIn → Bool,
        evalListWire res.2.gates v res.1 =
          evalGateCode v (evalGateList s.gates v) (op, a, b) := by
  dsimp only [pushGate]
  set g : ℕ × ℕ × ℕ := (if op < 3 then op else 0,
    if a < 2 + numIn + s.gates.length then a else 0,
    if b < 2 + numIn + s.gates.length then b else 0)
  have hg : g.1 < 3 ∧ g.2.1 < 2 + numIn + s.gates.length ∧
      g.2.2 < 2 + numIn + s.gates.length := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [g] <;> split_ifs <;> omega
  set s' : BState numIn := ⟨s.gates ++ [g], gateListWF_append_singleton s.wf hg⟩
  have hext : s.Extends s' := by
    refine ⟨by simp [s'], fun k hk ↦ ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [s']; omega), List.getD_eq_getElem _ _ hk,
      List.getElem_append_left hk]
  refine ⟨hext, by simp, fun v ↦ ?_⟩
  unfold evalListWire evalWireCode
  have hge : ¬(2 + numIn + s.gates.length = 0) := by omega
  have hge1 : ¬(2 + numIn + s.gates.length = 1) := by omega
  have hge2 : ¬(2 + numIn + s.gates.length < 2 + numIn) := by omega
  simp only [hge, hge1, hge2, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [evalGateList_eq s'.wf v (by simp [s'])]
  simp only [s', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
    g, hop, ha, hb, ↓reduceIte]
  exact evalGateCode_congr v ha hb (fun j hj ↦ by
    have hpre := evalGateList_prefix s.wf s'.wf hext.2 hext.1 v j hj
    simpa only [s', g, hop, ha, hb, ↓reduceIte] using hpre)

private def bNot {numIn : ℕ} (a : ℕ) : Bld numIn ℕ := pushGate 0 a 0

private def bAnd {numIn : ℕ} (a b : ℕ) : Bld numIn ℕ := pushGate 1 a b

private def bOr {numIn : ℕ} (a b : ℕ) : Bld numIn ℕ := pushGate 2 a b

private def bIte {numIn : ℕ} (c t e : ℕ) : Bld numIn ℕ :=
  bBind (bNot c) fun nc ↦
  bBind (bAnd c t) fun ct ↦
  bBind (bAnd nc e) fun nce ↦
  bOr ct nce

private def bOrList {numIn : ℕ} : List ℕ → Bld numIn ℕ
  | [] => bPure 0
  | [a] => bPure a
  | a :: l => bBind (bOrList l) fun r ↦ bOr a r

private lemma bNot_ok {numIn : ℕ} {a : ℕ} {s : BState numIn} {f : (Fin numIn → Bool) → Bool}
    (ha : WireOK s a f) :
    let r := bNot a s
    s.Extends r.2 ∧ WireOK r.2 r.1 (fun v ↦ !(f v)) := by
  have h := pushGate_spec 0 a 0 s (by decide) ha.wf (by omega)
  refine ⟨h.1, ⟨h.2.1, fun v ↦ ?_⟩⟩
  dsimp only [bNot]; rw [h.2.2 v]
  unfold evalGateCode; simp only [↓reduceIte]
  exact congrArg (!·) (ha.eval v)

private lemma bAnd_ok {numIn : ℕ} {a b : ℕ} {s : BState numIn}
    {fa fb : (Fin numIn → Bool) → Bool} (ha : WireOK s a fa) (hb : WireOK s b fb) :
    let r := bAnd a b s
    s.Extends r.2 ∧ WireOK r.2 r.1 (fun v ↦ fa v && fb v) := by
  have h := pushGate_spec 1 a b s (by decide) ha.wf hb.wf
  refine ⟨h.1, ⟨h.2.1, fun v ↦ ?_⟩⟩
  dsimp only [bAnd]; rw [h.2.2 v]
  unfold evalGateCode; simp only [Nat.reduceEqDiff, ↓reduceIte]
  exact congrArg₂ (· && ·) (ha.eval v) (hb.eval v)

private lemma bOr_ok {numIn : ℕ} {a b : ℕ} {s : BState numIn}
    {fa fb : (Fin numIn → Bool) → Bool} (ha : WireOK s a fa) (hb : WireOK s b fb) :
    let r := bOr a b s
    s.Extends r.2 ∧ WireOK r.2 r.1 (fun v ↦ fa v || fb v) := by
  have h := pushGate_spec 2 a b s (by decide) ha.wf hb.wf
  refine ⟨h.1, ⟨h.2.1, fun v ↦ ?_⟩⟩
  dsimp only [bOr]; rw [h.2.2 v]
  unfold evalGateCode; simp only [Nat.reduceEqDiff, ↓reduceIte]
  exact congrArg₂ (· || ·) (ha.eval v) (hb.eval v)

private lemma bIte_ok {numIn : ℕ} {c t e : ℕ} {s : BState numIn}
    {fc ft fe : (Fin numIn → Bool) → Bool}
    (hc : WireOK s c fc) (ht : WireOK s t ft) (he : WireOK s e fe) :
    let r := bIte c t e s
    s.Extends r.2 ∧ WireOK r.2 r.1 (fun v ↦ if fc v then ft v else fe v) := by
  dsimp only [bIte, bBind]
  have h1 := bNot_ok hc; set r1 := bNot c s
  have h2 := bAnd_ok (hc.mono h1.1) (ht.mono h1.1); set r2 := bAnd c t r1.2
  have h3 := bAnd_ok (h1.2.mono h2.1) (he.mono (h1.1.trans h2.1)); set r3 := bAnd r1.1 e r2.2
  have h4 := bOr_ok (h2.2.mono h3.1) h3.2
  refine ⟨h1.1.trans (h2.1.trans (h3.1.trans h4.1)), ⟨h4.2.wf, fun v ↦ ?_⟩⟩
  rw [h4.2.eval v]
  cases fc v <;> simp

private lemma bOrList_spec {numIn : ℕ} (l : List ℕ) (s : BState numIn)
    (hl : ∀ w ∈ l, w < 2 + numIn + s.gates.length) :
    let r := bOrList l s
    s.Extends r.2 ∧ WireOK r.2 r.1 (fun v ↦ l.any (fun w ↦ evalListWire s.gates v w)) := by
  induction l generalizing s with
  | nil =>
    dsimp only [bOrList, bPure]
    exact ⟨BState.Extends.refl s, ⟨by omega, fun _ ↦ rfl⟩⟩
  | cons a tl ih =>
    cases tl with
    | nil =>
      dsimp only [bOrList, bPure]
      refine ⟨BState.Extends.refl s, ⟨hl a (by simp), fun v ↦ ?_⟩⟩
      simp
    | cons b tl' =>
      dsimp only [bOrList, bBind]
      have htl := ih s (fun w hw ↦ hl w (by simp [hw]))
      set r1 := bOrList (b :: tl') s
      have ha1 : WireOK r1.2 a (fun v ↦ evalListWire s.gates v a) :=
        ⟨by have := htl.1.1; have := hl a (by simp); omega,
         fun v ↦ htl.1.evalWire v (hl a (by simp))⟩
      have h2 := bOr_ok ha1 htl.2
      refine ⟨htl.1.trans h2.1, ⟨h2.2.wf, fun v ↦ ?_⟩⟩
      rw [h2.2.eval v]; simp

/-! ### Pair-of-Wires Representation of `Fin 3` Colors -/

/-- Pair of wire codes representing a `Fin 3` color `(is1, is2)`. -/
abbrev ColW := ℕ × ℕ

/-- Pair-of-wires semantics for a `Fin 3` color: wire 1 is `c = 1`, wire 2 is `c = 2`. -/
def colEval {numIn : ℕ} (gs : List (ℕ × ℕ × ℕ)) (v : Fin numIn → Bool)
    (cw : ColW) (c : Fin 3) : Prop :=
  evalListWire gs v cw.1 = decide (c = 1) ∧ evalListWire gs v cw.2 = decide (c = 2)

private structure ColOK {numIn : ℕ} (s : BState numIn) (cw : ColW)
    (f : (Fin numIn → Bool) → Fin 3) : Prop where
  ok1 : WireOK s cw.1 (fun v ↦ decide (f v = 1))
  ok2 : WireOK s cw.2 (fun v ↦ decide (f v = 2))

private lemma ColOK.mono {numIn : ℕ} {s₁ s₂ : BState numIn} {cw : ColW}
    {f : (Fin numIn → Bool) → Fin 3} (h : ColOK s₁ cw f) (he : s₁.Extends s₂) :
    ColOK s₂ cw f :=
  ⟨h.ok1.mono he, h.ok2.mono he⟩

private def colConst : Fin 3 → ColW
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)

private lemma colConst_ok {numIn : ℕ} (s : BState numIn) (c : Fin 3) :
    ColOK s (colConst c) (fun _ ↦ c) := by
  fin_cases c <;>
    exact ⟨⟨by dsimp [colConst]; omega, fun _ ↦ rfl⟩, ⟨by dsimp [colConst]; omega, fun _ ↦ rfl⟩⟩

private def bMuxCol {numIn : ℕ} (cond : ℕ) (a b : ColW) : Bld numIn ColW :=
  bBind (bIte cond a.1 b.1) fun c1 ↦
  bBind (bIte cond a.2 b.2) fun c2 ↦
  bPure (c1, c2)

private lemma bMuxCol_ok {numIn : ℕ} {cond : ℕ} {a b : ColW} {s : BState numIn}
    {fc : (Fin numIn → Bool) → Bool} {fa fb : (Fin numIn → Bool) → Fin 3}
    (hc : WireOK s cond fc) (ha : ColOK s a fa) (hb : ColOK s b fb) :
    let r := bMuxCol cond a b s
    s.Extends r.2 ∧ ColOK r.2 r.1 (fun v ↦ if fc v then fa v else fb v) := by
  dsimp only [bMuxCol, bBind, bPure]
  have h1 := bIte_ok hc ha.ok1 hb.ok1; set r1 := bIte cond a.1 b.1 s
  have h2 := bIte_ok (hc.mono h1.1) (ha.ok2.mono h1.1) (hb.ok2.mono h1.1)
  refine ⟨h1.1.trans h2.1, ⟨⟨(h1.2.mono h2.1).wf, fun v ↦ ?_⟩, ⟨h2.2.wf, fun v ↦ ?_⟩⟩⟩
  · rw [(h1.2.mono h2.1).eval v]; cases fc v <;> rfl
  · rw [h2.2.eval v]; cases fc v <;> rfl

/-! ### Boolean and Color Expression Compilers -/

private inductive BExpr (ι : Type) where
  | const (b : Bool)
  | var (i : ι)
  | not (e : BExpr ι)
  | and (a b : BExpr ι)
  | or (a b : BExpr ι)

private def evalBExpr {ι : Type} (env : ι → Bool) : BExpr ι → Bool
  | .const b => b
  | .var i => env i
  | .not e => !(evalBExpr env e)
  | .and a b => evalBExpr env a && evalBExpr env b
  | .or a b => evalBExpr env a || evalBExpr env b

private def buildBExpr {numIn : ℕ} {ι : Type} (w : ι → ℕ) : BExpr ι → Bld numIn ℕ
  | .const false => bPure 0
  | .const true => bPure 1
  | .var i => bPure (w i)
  | .not e => bBind (buildBExpr w e) bNot
  | .and a b => bBind (buildBExpr w a) fun wa ↦ bBind (buildBExpr w b) fun wb ↦ bAnd wa wb
  | .or a b => bBind (buildBExpr w a) fun wa ↦ bBind (buildBExpr w b) fun wb ↦ bOr wa wb

private lemma buildBExpr_ok {numIn : ℕ} {ι : Type} {w : ι → ℕ}
    {env : (Fin numIn → Bool) → ι → Bool} {s : BState numIn}
    (hw : ∀ i, WireOK s (w i) (fun v ↦ env v i)) (e : BExpr ι) :
    let r := buildBExpr w e s
    s.Extends r.2 ∧ WireOK r.2 r.1 (fun v ↦ evalBExpr (env v) e) := by
  induction e generalizing s with
  | const b =>
    cases b <;> dsimp only [buildBExpr, bPure] <;>
      exact ⟨BState.Extends.refl s, ⟨by omega, fun _ ↦ rfl⟩⟩
  | var i =>
    exact ⟨BState.Extends.refl s, hw i⟩
  | not e ih =>
    dsimp only [buildBExpr, bBind]
    have h1 := ih hw; set r1 := buildBExpr w e s
    have h2 := bNot_ok h1.2
    exact ⟨h1.1.trans h2.1, h2.2⟩
  | and a b iha ihb =>
    dsimp only [buildBExpr, bBind]
    have h1 := iha hw; set r1 := buildBExpr w a s
    have h2 := ihb (fun i ↦ (hw i).mono h1.1); set r2 := buildBExpr w b r1.2
    have h3 := bAnd_ok (h1.2.mono h2.1) h2.2
    exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2⟩
  | or a b iha ihb =>
    dsimp only [buildBExpr, bBind]
    have h1 := iha hw; set r1 := buildBExpr w a s
    have h2 := ihb (fun i ↦ (hw i).mono h1.1); set r2 := buildBExpr w b r1.2
    have h3 := bOr_ok (h1.2.mono h2.1) h2.2
    exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2⟩

private inductive CExpr (ι κ : Type) where
  | const (c : Fin 3)
  | var (k : κ)
  | mux (cond : BExpr ι) (t f : CExpr ι κ)

private def evalCExpr {ι κ : Type} (env : ι → Bool) (cenv : κ → Fin 3) : CExpr ι κ → Fin 3
  | .const c => c
  | .var k => cenv k
  | .mux cond t f => (evalBExpr env cond).rec (evalCExpr env cenv f) (evalCExpr env cenv t)

private def buildCExpr {numIn : ℕ} {ι κ : Type} (w : ι → ℕ) (cw : κ → ColW) :
    CExpr ι κ → Bld numIn ColW
  | .const c => bPure (colConst c)
  | .var k => bPure (cw k)
  | .mux cond t f =>
      bBind (buildBExpr w cond) fun wc ↦
      bBind (buildCExpr w cw t) fun wt ↦
      bBind (buildCExpr w cw f) fun wf ↦
      bMuxCol wc wt wf

private lemma bool_rec_eq_ite {α : Type*} (b : Bool) (f t : α) :
    b.rec f t = if b = true then t else f := by
  cases b <;> rfl

private lemma buildCExpr_ok {numIn : ℕ} {ι κ : Type} {w : ι → ℕ} {cw : κ → ColW}
    {env : (Fin numIn → Bool) → ι → Bool} {cenv : (Fin numIn → Bool) → κ → Fin 3}
    {s : BState numIn}
    (hw : ∀ i, WireOK s (w i) (fun v ↦ env v i))
    (hcw : ∀ k, ColOK s (cw k) (fun v ↦ cenv v k)) (e : CExpr ι κ) :
    let r := buildCExpr w cw e s
    s.Extends r.2 ∧ ColOK r.2 r.1 (fun v ↦ evalCExpr (env v) (cenv v) e) := by
  induction e generalizing s with
  | const c => exact ⟨BState.Extends.refl s, colConst_ok s c⟩
  | var k => exact ⟨BState.Extends.refl s, hcw k⟩
  | mux cond t f iht ihf =>
    dsimp only [buildCExpr, bBind]
    have h1 := buildBExpr_ok hw cond; set r1 := buildBExpr w cond s
    have h2 := iht (fun i ↦ (hw i).mono h1.1) (fun k ↦ (hcw k).mono h1.1)
    set r2 := buildCExpr w cw t r1.2
    have h3 := ihf (fun i ↦ (hw i).mono (h1.1.trans h2.1))
      (fun k ↦ (hcw k).mono (h1.1.trans h2.1))
    set r3 := buildCExpr w cw f r2.2
    have h4 := bMuxCol_ok (h1.2.mono (h2.1.trans h3.1)) (h2.2.mono h3.1) h3.2
    refine ⟨h1.1.trans (h2.1.trans (h3.1.trans h4.1)),
      ⟨⟨h4.2.ok1.wf, fun v ↦ ?_⟩, ⟨h4.2.ok2.wf, fun v ↦ ?_⟩⟩⟩
    · rw [h4.2.ok1.eval v]; simp only [evalCExpr, bool_rec_eq_ite]
    · rw [h4.2.ok2.eval v]; simp only [evalCExpr, bool_rec_eq_ite]

/-! ### Exact 30-Flag Specification and Constant-Size Final Circuit -/

/-- Decodes a 4-bit unsigned integer from 4 consecutive bits of `f : Fin 30 → Bool`. -/
def flags4 (f : Fin 30 → Bool) (off : ℕ) (h : off + 4 ≤ 30) : ℕ :=
  (if f ⟨off, by omega⟩ then 1 else 0) +
  (if f ⟨off + 1, by omega⟩ then 2 else 0) +
  (if f ⟨off + 2, by omega⟩ then 4 else 0) +
  (if f ⟨off + 3, by omega⟩ then 8 else 0)

/-- Exact semantic specification of the 30-flag constant-size final block.
Flag layout:
- `0..3`: `dx[0..3]`, `4..7`: `dy[0..3]`
- `8`: `xTop`, `9`: `yTop`
- `10`: `xLoZero`, `11`: `yLoZero`, `12`: `xZero`, `13`: `s0Zero`, `14`: `ps0Zero`, `15`: `syZero`
- `16`: `xLoOnes`, `17`: `yLoOnes`
- `18`: `eqSYY`, `19`: `eqPSYY`, `20`: `eqPXX`, `21`: `eqSPXX`, `22`: `eqXY`, `23`: `eqSYX`
- `24`: `ltYX`, `25`: `ltXSY`, `26`: `ltSYX`, `27`: `ltXPX`, `28`: `ltPXY`, `29`: `ltYPX` -/
def finalColorSpec (f : Fin 30 → Bool) : Fin 3 :=
  let dx := flags4 f 0 (by omega)
  let dy := flags4 f 4 (by omega)
  let xTop := f ⟨8, by omega⟩
  let yTop := f ⟨9, by omega⟩
  let xLoZero := f ⟨10, by omega⟩
  let yLoZero := f ⟨11, by omega⟩
  let xZero := f ⟨12, by omega⟩
  let s0Zero := f ⟨13, by omega⟩
  let ps0Zero := f ⟨14, by omega⟩
  let syZero := f ⟨15, by omega⟩
  let xLoOnes := f ⟨16, by omega⟩
  let yLoOnes := f ⟨17, by omega⟩
  let eqSYY := f ⟨18, by omega⟩
  let eqPSYY := f ⟨19, by omega⟩
  let eqPXX := f ⟨20, by omega⟩
  let eqSPXX := f ⟨21, by omega⟩
  let eqXY := f ⟨22, by omega⟩
  let eqSYX := f ⟨23, by omega⟩
  let ltYX := f ⟨24, by omega⟩
  let ltXSY := f ⟨25, by omega⟩
  let ltSYX := f ⟨26, by omega⟩
  let ltXPX := f ⟨27, by omega⟩
  let ltPXY := f ⟨28, by omega⟩
  let ltYPX := f ⟨29, by omega⟩
  let xIs0 := decide (dx = 0) && xLoZero && !xTop
  let yIs0 := decide (dy = 0) && yLoZero && !yTop
  let xIsM := decide (dx = 15) && xLoOnes && xTop
  let yIsM := decide (dy = 15) && yLoOnes && yTop
  let ho0 := !s0Zero && ps0Zero
  let ho := !eqSYY && !syZero && eqPSYY
  let hi := !eqPXX && !xZero && eqSPXX
  let inBoxX := (xTop && xLoZero) || (!xTop && !xLoZero)
  let inBoxY := (yTop && yLoZero) || (!yTop && !yLoZero)
  if xIs0 || yIs0 || xIsM || yIsM then
    if yIs0 then 2 else if xIs0 then 1 else 0
  else if inBoxX && inBoxY then
    let k := if eqXY then tileKindDiag ho0 ho hi ltXSY ltXPX xZero
             else tileKindOff ho hi eqSYX ltYX ltXSY ltSYX ltPXY ltYPX
    tileColor k dx dy
  else
    let xHi0 := !xTop && xLoZero
    let yHi0 := !yTop && yLoZero
    let xHi1 := inBoxX && xZero
    if ho0 then
      if yHi0 && decide (dy = 1) && (xHi0 || (xHi1 && decide (dx ≤ 7))) then 1
      else if yHi0 && decide (dy = 1) && xHi1 && decide (dx = 8) then 2
      else if yHi0 && decide (2 ≤ dy) && xHi1 && decide (dx = 7) then 1
      else if yHi0 && decide (2 ≤ dy) && xHi1 && decide (dx = 8) then 2
      else 0
    else 0

private lemma inputWire_ok {numIn : ℕ} (s : BState numIn) (i : Fin numIn) :
    WireOK s (2 + i.1) (fun v ↦ v i) := by
  refine ⟨by omega, fun v ↦ ?_⟩
  unfold evalListWire evalWireCode
  have h0 : ¬(2 + i.1 = 0) := by omega
  have h1 : ¬(2 + i.1 = 1) := by omega
  have h2 : 2 + i.1 < 2 + numIn := by omega
  simp only [h0, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private def litExpr (j : Fin 30) (b : Bool) : BExpr (Fin 30) :=
  if b then .var j else .not (.var j)

private def match4Expr (off : ℕ) (hoff : off + 4 ≤ 30) (c : Fin 16) : BExpr (Fin 30) :=
  .and (.and (litExpr ⟨off, by omega⟩ (c.1.testBit 0))
             (litExpr ⟨off + 1, by omega⟩ (c.1.testBit 1)))
       (.and (litExpr ⟨off + 2, by omega⟩ (c.1.testBit 2))
             (litExpr ⟨off + 3, by omega⟩ (c.1.testBit 3)))

private lemma match4_bool_aux (c : Fin 16) (b0 b1 b2 b3 : Bool) :
    (((if c.1.testBit 0 then b0 else !b0) && (if c.1.testBit 1 then b1 else !b1)) &&
      ((if c.1.testBit 2 then b2 else !b2) && (if c.1.testBit 3 then b3 else !b3))) =
    decide (((if b0 then 1 else 0) + (if b1 then 2 else 0) +
             (if b2 then 4 else 0) + (if b3 then 8 else 0)) = c.1) := by
  fin_cases c <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma evalBExpr_match4Expr (off : ℕ) (hoff : off + 4 ≤ 30) (c : Fin 16)
    (v : Fin 30 → Bool) :
    evalBExpr v (match4Expr off hoff c) = decide (flags4 v off hoff = c.1) := by
  have hlit : ∀ (j : Fin 30) (b : Bool),
      evalBExpr v (litExpr j b) = if b then v j else !(v j) := by
    intro j b; cases b <;> rfl
  simp only [match4Expr, evalBExpr, hlit, flags4]
  exact match4_bool_aux c (v ⟨off, by omega⟩) (v ⟨off + 1, by omega⟩)
    (v ⟨off + 2, by omega⟩) (v ⟨off + 3, by omega⟩)

private def buildListMap {numIn : ℕ} {α β : Type} (f : α → Bld numIn β) :
    List α → Bld numIn (List (α × β))
  | [] => bPure []
  | a :: l =>
      bBind (f a) fun b ↦
      bBind (buildListMap f l) fun rest ↦
      bPure ((a, b) :: rest)

private lemma buildListMap_ok {numIn : ℕ} {α β : Type} {f : α → Bld numIn β}
    {s₀ : BState numIn} {P : BState numIn → α → β → Prop}
    (hmono : ∀ {s₁ s₂ a b}, s₁.Extends s₂ → P s₁ a b → P s₂ a b)
    (hf : ∀ a st, s₀.Extends st → st.Extends (f a st).2 ∧ P (f a st).2 a (f a st).1)
    (l : List α) (s : BState numIn) (hs : s₀.Extends s) :
    let r := buildListMap f l s
    s.Extends r.2 ∧ r.1.map Prod.fst = l ∧ ∀ p ∈ r.1, P r.2 p.1 p.2 := by
  induction l generalizing s with
  | nil =>
    dsimp only [buildListMap, bPure]
    exact ⟨BState.Extends.refl s, rfl, fun _ h ↦ by simp at h⟩
  | cons a tl ih =>
    dsimp only [buildListMap, bBind, bPure]
    have h1 := hf a s hs; set r1 := f a s
    have h2 := ih r1.2 (hs.trans h1.1); set r2 := buildListMap f tl r1.2
    refine ⟨h1.1.trans h2.1, by simp [h2.2.1], fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hmono h2.1 h1.2
    · exact h2.2.2 p hmem

private lemma find_mem_of_map_fst {α β : Type} [DecidableEq α]
    {l : List (α × β)} {keys : List α} (hmap : l.map Prod.fst = keys)
    {a : α} (ha : a ∈ keys) :
    ∃ p, l.find? (fun p ↦ decide (p.1 = a)) = some p ∧ p ∈ l ∧ p.1 = a := by
  have hex : ∃ p ∈ l, decide (p.1 = a) = true := by
    rw [← hmap, List.mem_map] at ha
    obtain ⟨p, hp, hpa⟩ := ha
    exact ⟨p, hp, decide_eq_true hpa⟩
  have hne : (l.find? (fun p ↦ decide (p.1 = a))).isSome := List.find?_isSome.mpr hex
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hne
  exact ⟨p, hp, List.mem_of_find?_eq_some hp,
    of_decide_eq_true (List.find?_some (p := fun q : α × β ↦ decide (q.1 = a)) hp)⟩

private def buildOneHot4 (off : ℕ) (hoff : off + 4 ≤ 30) : Bld 30 (Fin 16 → ℕ) :=
  bBind (buildListMap (fun c ↦ buildBExpr (fun j : Fin 30 ↦ 2 + j.1) (match4Expr off hoff c))
      (List.finRange 16)) fun pairs ↦
  bPure fun c ↦ (pairs.find? (fun p ↦ decide (p.1 = c))).elim 0 Prod.snd

private lemma buildOneHot4_ok (off : ℕ) (hoff : off + 4 ≤ 30) (s : BState 30) :
    let r := buildOneHot4 off hoff s
    s.Extends r.2 ∧
      ∀ c : Fin 16, WireOK r.2 (r.1 c) (fun v ↦ decide (flags4 v off hoff = c.1)) := by
  dsimp only [buildOneHot4, bBind, bPure]
  have h := buildListMap_ok (s₀ := s)
    (P := fun st (c : Fin 16) w ↦ WireOK st w (fun v ↦ decide (flags4 v off hoff = c.1)))
    (fun he hw ↦ hw.mono he)
    (fun c st _ ↦ by
      have hb := buildBExpr_ok (fun j : Fin 30 ↦ inputWire_ok st j) (match4Expr off hoff c)
      refine ⟨hb.1, ⟨hb.2.wf, fun v ↦ ?_⟩⟩
      rw [hb.2.eval v, evalBExpr_match4Expr])
    (List.finRange 16) s (BState.Extends.refl s)
  refine ⟨h.1, fun c ↦ ?_⟩
  obtain ⟨p, hfind, hmem, hp1⟩ := find_mem_of_map_fst h.2.1 (List.mem_finRange c)
  rw [hfind]; dsimp only [Option.elim]
  simpa [hp1] using h.2.2 p hmem

private def buildTileColorBit (dxW dyW : Fin 16 → ℕ) (k : TileKind) (target : Fin 3) :
    Bld 30 ℕ :=
  let rec goY : List (Fin 16) → Bld 30 (List ℕ)
    | [] => bPure []
    | y :: ys =>
      let xs := (List.finRange 16).filter (fun x ↦ tileColor k x.1 y.1 == target)
      match xs with
      | [] => goY ys
      | _ =>
        bBind (bOrList (xs.map dxW)) fun xOr ↦
        bBind (bAnd (dyW y) xOr) fun rowHit ↦
        bBind (goY ys) fun rest ↦
        bPure (rowHit :: rest)
  bBind (goY (List.finRange 16)) fun rows ↦ bOrList rows

private lemma buildTileColorBit_ok {dxW dyW : Fin 16 → ℕ} {s : BState 30}
    (hdx : ∀ c : Fin 16, WireOK s (dxW c) (fun v ↦ decide (flags4 v 0 (by omega) = c.1)))
    (hdy : ∀ c : Fin 16, WireOK s (dyW c) (fun v ↦ decide (flags4 v 4 (by omega) = c.1)))
    (k : TileKind) (target : Fin 3) :
    let r := buildTileColorBit dxW dyW k target s
    s.Extends r.2 ∧
      WireOK r.2 r.1 (fun v ↦
        decide (tileColor k (flags4 v 0 (by omega)) (flags4 v 4 (by omega)) = target)) := by
  have hgo : ∀ (ys : List (Fin 16)) (st : BState 30), s.Extends st →
      let r := buildTileColorBit.goY dxW dyW k target ys st
      st.Extends r.2 ∧
      (∀ w ∈ r.1, w < 2 + 30 + r.2.gates.length) ∧
      ∀ v, r.1.any (fun w ↦ evalListWire r.2.gates v w) =
        ys.any (fun y ↦ decide (flags4 v 4 (by omega) = y.1) &&
          ((List.finRange 16).filter (fun x ↦ tileColor k x.1 y.1 == target)).any
            (fun x ↦ decide (flags4 v 0 (by omega) = x.1))) := by
    intro ys
    induction ys with
    | nil =>
      intro st _
      dsimp only [buildTileColorBit.goY, bPure]
      exact ⟨BState.Extends.refl st, fun _ h ↦ by simp at h, fun _ ↦ rfl⟩
    | cons y ys ih =>
      intro st hst
      dsimp only [buildTileColorBit.goY]
      set xs := (List.finRange 16).filter (fun x ↦ tileColor k x.1 y.1 == target)
      cases hxs : xs with
      | nil =>
        have hr := ih st hst
        refine ⟨hr.1, hr.2.1, fun v ↦ ?_⟩
        rw [hr.2.2 v, List.any_cons]
        change _ = ((decide (flags4 v 4 (by omega) = y.1) && xs.any _) || _)
        rw [hxs]; simp
      | cons x₀ xs' =>
        dsimp only [bBind, bPure]
        have hxs_wf : ∀ w ∈ (x₀ :: xs').map dxW, w < 2 + 30 + st.gates.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨x, _, rfl⟩
          exact ((hdx x).mono hst).wf
        have h1 := bOrList_spec ((x₀ :: xs').map dxW) st hxs_wf
        set r1 := bOrList ((x₀ :: xs').map dxW) st
        have h2 := bAnd_ok ((hdy y).mono (hst.trans h1.1)) h1.2
        set r2 := bAnd (dyW y) r1.1 r1.2
        have h3 := ih r2.2 (hst.trans (h1.1.trans h2.1))
        set r3 := buildTileColorBit.goY dxW dyW k target ys r2.2
        refine ⟨h1.1.trans (h2.1.trans h3.1), ?_, fun v ↦ ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact (h2.2.mono h3.1).wf
          · exact h3.2.1 w hmem
        · simp only [List.any_cons]
          rw [(h2.2.mono h3.1).eval v, h3.2.2 v]
          have hany : ((x₀ :: xs').map dxW).any (fun w ↦ evalListWire st.gates v w) =
              (x₀ :: xs').any (fun x ↦ decide (flags4 v 0 (by omega) = x.1)) := by
            rw [List.any_map]
            congr 1; funext x
            exact ((hdx x).mono hst).eval v
          rw [hany, ← hxs]
  dsimp only [buildTileColorBit, bBind]
  have h1 := hgo (List.finRange 16) s (BState.Extends.refl s)
  set r1 := buildTileColorBit.goY dxW dyW k target (List.finRange 16) s
  have h2 := bOrList_spec r1.1 r1.2 h1.2.1
  refine ⟨h1.1.trans h2.1, ⟨h2.2.wf, fun v ↦ ?_⟩⟩
  rw [h2.2.eval v, h1.2.2 v]
  have hdx_lt : flags4 v 0 (by omega) < 16 := by
    unfold flags4; split_ifs <;> omega
  have hdy_lt : flags4 v 4 (by omega) < 16 := by
    unfold flags4; split_ifs <;> omega
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    List.mem_filter, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, x, hcol, hx⟩
    rw [hx, hy]; exact hcol
  · intro hcol
    exact ⟨⟨flags4 v 4 (by omega), hdy_lt⟩, rfl, ⟨flags4 v 0 (by omega), hdx_lt⟩, hcol, rfl⟩

private def buildTileColor (dxW dyW : Fin 16 → ℕ) (k : TileKind) : Bld 30 ColW :=
  bBind (buildTileColorBit dxW dyW k 1) fun c1 ↦
  bBind (buildTileColorBit dxW dyW k 2) fun c2 ↦
  bPure (c1, c2)

private lemma buildTileColor_ok {dxW dyW : Fin 16 → ℕ} {s : BState 30}
    (hdx : ∀ c : Fin 16, WireOK s (dxW c) (fun v ↦ decide (flags4 v 0 (by omega) = c.1)))
    (hdy : ∀ c : Fin 16, WireOK s (dyW c) (fun v ↦ decide (flags4 v 4 (by omega) = c.1)))
    (k : TileKind) :
    let r := buildTileColor dxW dyW k s
    s.Extends r.2 ∧
      ColOK r.2 r.1 (fun v ↦ tileColor k (flags4 v 0 (by omega)) (flags4 v 4 (by omega))) := by
  dsimp only [buildTileColor, bBind, bPure]
  have h1 := buildTileColorBit_ok hdx hdy k 1; set r1 := buildTileColorBit dxW dyW k 1 s
  have h2 := buildTileColorBit_ok (fun c ↦ (hdx c).mono h1.1) (fun c ↦ (hdy c).mono h1.1) k 2
  exact ⟨h1.1.trans h2.1, ⟨h1.2.mono h2.1, h2.2⟩⟩

private def allTileKinds : List TileKind :=
  [.empty, .lr, .rl, .bt, .tb, .wn, .nw, .es, .se, .sw, .ne,
   .crossLB, .crossRT, .crossLT, .crossRB, .capS, .capN, .capE, .capW]

private lemma mem_allTileKinds (k : TileKind) : k ∈ allTileKinds := by
  cases k <;> decide

private def buildTileColorOpt (dxW dyW : Fin 16 → ℕ) : TileKind → Bld 30 ColW
  | .empty => bPure (0, 0)
  | k => buildTileColor dxW dyW k

private def buildAllTileColors (dxW dyW : Fin 16 → ℕ) : Bld 30 (TileKind → ColW) :=
  bBind (buildListMap (buildTileColorOpt dxW dyW) allTileKinds) fun pairs ↦
  bPure fun k ↦ (pairs.find? (fun p ↦ decide (p.1 = k))).elim (0, 0) Prod.snd

private lemma buildAllTileColors_ok {dxW dyW : Fin 16 → ℕ} {s : BState 30}
    (hdx : ∀ c : Fin 16, WireOK s (dxW c) (fun v ↦ decide (flags4 v 0 (by omega) = c.1)))
    (hdy : ∀ c : Fin 16, WireOK s (dyW c) (fun v ↦ decide (flags4 v 4 (by omega) = c.1))) :
    let r := buildAllTileColors dxW dyW s
    s.Extends r.2 ∧
      ∀ k : TileKind,
        ColOK r.2 (r.1 k)
          (fun v ↦ tileColor k (flags4 v 0 (by omega)) (flags4 v 4 (by omega))) := by
  dsimp only [buildAllTileColors, bBind, bPure]
  have h := buildListMap_ok (f := buildTileColorOpt dxW dyW) (s₀ := s)
    (P := fun st (k : TileKind) cw ↦
      ColOK st cw (fun v ↦ tileColor k (flags4 v 0 (by omega)) (flags4 v 4 (by omega))))
    (fun he hc ↦ hc.mono he)
    (fun k st hst ↦ by
      cases k with
      | empty =>
        dsimp only [buildTileColorOpt, bPure]
        refine ⟨BState.Extends.refl st, ?_⟩
        simpa only [colConst, tileColor_empty] using colConst_ok st 0
      | _ =>
        dsimp only [buildTileColorOpt]
        exact buildTileColor_ok (fun c ↦ (hdx c).mono hst) (fun c ↦ (hdy c).mono hst) _)
    allTileKinds s (BState.Extends.refl s)
  refine ⟨h.1, fun k ↦ ?_⟩
  obtain ⟨p, hfind, hmem, hp1⟩ := find_mem_of_map_fst h.2.1 (mem_allTileKinds k)
  rw [hfind]; dsimp only [Option.elim]
  simpa [hp1] using h.2.2 p hmem

/-! ### Expression Tree for `finalColorSpec` -/

private inductive FinalVar where
  | flag (j : Fin 30)
  | dxIs (c : Fin 16)
  | dyIs (c : Fin 16)

private def evalFinalVar (v : Fin 30 → Bool) : FinalVar → Bool
  | .flag j => v j
  | .dxIs c => decide (flags4 v 0 (by omega) = c.1)
  | .dyIs c => decide (flags4 v 4 (by omega) = c.1)

private def finalVarWire (dxW dyW : Fin 16 → ℕ) : FinalVar → ℕ
  | .flag j => 2 + j.1
  | .dxIs c => dxW c
  | .dyIs c => dyW c

private def fv (j : ℕ) (hj : j < 30 := by omega) : BExpr FinalVar := .var (.flag ⟨j, hj⟩)

private def dxE (c : ℕ) (hc : c < 16 := by omega) : BExpr FinalVar := .var (.dxIs ⟨c, hc⟩)

private def dyE (c : ℕ) (hc : c < 16 := by omega) : BExpr FinalVar := .var (.dyIs ⟨c, hc⟩)

private def finalCExpr : CExpr FinalVar TileKind :=
  let xTop := fv 8; let yTop := fv 9
  let xLoZero := fv 10; let yLoZero := fv 11; let xZero := fv 12
  let s0Zero := fv 13; let ps0Zero := fv 14; let syZero := fv 15
  let xLoOnes := fv 16; let yLoOnes := fv 17
  let eqSYY := fv 18; let eqPSYY := fv 19; let eqPXX := fv 20; let eqSPXX := fv 21
  let eqXY := fv 22; let eqSYX := fv 23
  let ltYX := fv 24; let ltXSY := fv 25; let ltSYX := fv 26
  let ltXPX := fv 27; let ltPXY := fv 28; let ltYPX := fv 29
  let xIs0 := .and (.and (dxE 0) xLoZero) (.not xTop)
  let yIs0 := .and (.and (dyE 0) yLoZero) (.not yTop)
  let xIsM := .and (.and (dxE 15) xLoOnes) xTop
  let yIsM := .and (.and (dyE 15) yLoOnes) yTop
  let onBdy := .or (.or (.or xIs0 yIs0) xIsM) yIsM
  let ho0 := .and (.not s0Zero) ps0Zero
  let ho := .and (.and (.not eqSYY) (.not syZero)) eqPSYY
  let hi := .and (.and (.not eqPXX) (.not xZero)) eqSPXX
  let inBoxX := .or (.and xTop xLoZero) (.and (.not xTop) (.not xLoZero))
  let inBoxY := .or (.and yTop yLoZero) (.and (.not yTop) (.not yLoZero))
  let inBox := .and inBoxX inBoxY
  -- Diagonal tile color
  let zHo0 := .and xZero ho0
  let hasIn := .or zHo0 hi
  let inTrue := .and (.not zHo0) ltXPX
  let dNoOut := .mux hasIn (.mux inTrue (.var .capN) (.var .capS)) (.var .empty)
  let dBoth := .mux inTrue (.mux ltXSY (.var .ne) (.var .nw)) (.mux ltXSY (.var .se) (.var .sw))
  let dOut := .mux hasIn dBoth (.mux ltXSY (.var .capE) (.var .capW))
  let cDiag := .mux ho dOut dNoOut
  -- Off-diagonal tile color
  let isTurn := .and ho eqSYX
  let cTurn := .mux ltYX (.var .wn) (.var .es)
  let hpT := .and ho (.and ltYX ltXSY)
  let hpF := .and ho (.and ltSYX (.not ltYX))
  let hasHP := .or hpT hpF
  let vpT := .and hi (.and ltPXY ltYX)
  let vpF := .and hi (.and (.not ltYX) ltYPX)
  let hasVP := .or vpT vpF
  let cBothHV := .mux hpT (.mux vpT (.var .crossLB) (.var .crossLT))
                          (.mux vpT (.var .crossRB) (.var .crossRT))
  let cOnlyH := .mux hpT (.var .lr) (.var .rl)
  let cOnlyV := .mux vpT (.var .bt) (.var .tb)
  let cNonTurn := .mux hasHP (.mux hasVP cBothHV cOnlyH) (.mux hasVP cOnlyV (.var .empty))
  let cOff := .mux isTurn cTurn cNonTurn
  let cTile := .mux eqXY cDiag cOff
  -- Margin tail color
  let xHi0 := .and (.not xTop) xLoZero
  let yHi0 := .and (.not yTop) yLoZero
  let xHi1 := .and inBoxX xZero
  let dxLe7 := .not (fv 3)
  let dyGe2 := .not (.or (dyE 0) (dyE 1))
  let mC1 := .and (.and yHi0 (dyE 1)) (.or xHi0 (.and xHi1 dxLe7))
  let mC2 := .and (.and (.and yHi0 (dyE 1)) xHi1) (dxE 8)
  let mC3 := .and (.and (.and yHi0 dyGe2) xHi1) (dxE 7)
  let mC4 := .and (.and (.and yHi0 dyGe2) xHi1) (dxE 8)
  let cMargin := .mux ho0
    (.mux mC1 (.const 1) (.mux mC2 (.const 2) (.mux mC3 (.const 1)
      (.mux mC4 (.const 2) (.const 0)))))
    (.const 0)
  let cBdy := .mux yIs0 (.const 2) (.mux xIs0 (.const 1) (.const 0))
  .mux onBdy cBdy (.mux inBox cTile cMargin)

private lemma flags4_le_seven_aux (b0 b1 b2 b3 : Bool) :
    decide (((if b0 then 1 else 0) + (if b1 then 2 else 0) +
             (if b2 then 4 else 0) + (if b3 then 8 else 0)) ≤ 7) = !b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma flags4_le_seven_iff (v : Fin 30 → Bool) :
    decide (flags4 v 0 (by omega) ≤ 7) = !(v ⟨3, by omega⟩) :=
  flags4_le_seven_aux (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩)

private lemma flags4_ge_two_aux (b0 b1 b2 b3 : Bool) :
    let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
             (if b2 then 4 else 0) + (if b3 then 8 else 0)
    decide (2 ≤ n) = !(decide (n = 0) || decide (n = 1)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private lemma flags4_ge_two_iff (v : Fin 30 → Bool) :
    decide (2 ≤ flags4 v 4 (by omega)) =
      !(decide (flags4 v 4 (by omega) = 0) || decide (flags4 v 4 (by omega) = 1)) :=
  flags4_ge_two_aux (v ⟨4, by omega⟩) (v ⟨5, by omega⟩) (v ⟨6, by omega⟩) (v ⟨7, by omega⟩)

private lemma evalCExpr_diag_eq (ho0 ho hi ltXSY ltXPX xZero : Bool) :
    (if ho then
      if (xZero && ho0) || hi then
        if !(xZero && ho0) && ltXPX then (if ltXSY then TileKind.ne else .nw)
        else (if ltXSY then .se else .sw)
      else (if ltXSY then .capE else .capW)
    else
      if (xZero && ho0) || hi then
        if !(xZero && ho0) && ltXPX then .capN else .capS
      else .empty) =
    tileKindDiag ho0 ho hi ltXSY ltXPX xZero := by
  rw [tileKindDiag_def]
  cases ho0 <;> cases ho <;> cases hi <;> cases ltXSY <;> cases ltXPX <;> cases xZero <;> rfl

private lemma evalCExpr_off_eq (ho hi eqSYX ltYX ltXSY ltSYX ltPXY ltYPX : Bool) :
    (if ho && eqSYX then
      if ltYX then TileKind.wn else .es
    else if (ho && (ltYX && ltXSY)) || (ho && (ltSYX && !ltYX)) then
      if (hi && (ltPXY && ltYX)) || (hi && (!ltYX && ltYPX)) then
        if ho && (ltYX && ltXSY) then
          if hi && (ltPXY && ltYX) then .crossLB else .crossLT
        else
          if hi && (ltPXY && ltYX) then .crossRB else .crossRT
      else
        if ho && (ltYX && ltXSY) then .lr else .rl
    else if (hi && (ltPXY && ltYX)) || (hi && (!ltYX && ltYPX)) then
      if hi && (ltPXY && ltYX) then .bt else .tb
    else .empty) =
    tileKindOff ho hi eqSYX ltYX ltXSY ltSYX ltPXY ltYPX := by
  rw [tileKindOff_def]
  cases ho <;> cases hi <;> cases eqSYX <;> cases ltYX <;>
    cases ltXSY <;> cases ltSYX <;> cases ltPXY <;> cases ltYPX <;> rfl

private lemma apply_ite_bool {α β : Type*} (f : α → β) (b : Bool) (x y : α) :
    (if b = true then f x else f y) = f (if b = true then x else y) := by
  cases b <;> rfl

private lemma evalCExpr_finalCExpr (v : Fin 30 → Bool) :
    evalCExpr (evalFinalVar v)
      (fun k ↦ tileColor k (flags4 v 0 (by omega)) (flags4 v 4 (by omega))) finalCExpr =
      finalColorSpec v := by
  simp only [finalCExpr, finalColorSpec, evalCExpr, evalBExpr, evalFinalVar, fv, dxE, dyE,
    bool_rec_eq_ite, ← flags4_le_seven_iff v, ← flags4_ge_two_iff v,
    apply_ite_bool (fun k ↦ tileColor k (flags4 v 0 (by omega)) (flags4 v 4 (by omega))),
    evalCExpr_diag_eq, evalCExpr_off_eq]

private def buildFinalCircuit : Bld 30 ColW :=
  bBind (buildOneHot4 0 (by omega)) fun dxW ↦
  bBind (buildOneHot4 4 (by omega)) fun dyW ↦
  bBind (buildAllTileColors dxW dyW) fun tileW ↦
  buildCExpr (finalVarWire dxW dyW) tileW finalCExpr

private def finalBuilt : ColW × BState 30 :=
  buildFinalCircuit ⟨[], fun _ hk ↦ by simp at hk⟩

/-- The constant list of De Morgan gate triples for the 30-flag final combinational block. -/
def finalGateList : List (ℕ × ℕ × ℕ) := finalBuilt.2.gates

/-- Output wire code `1` (`color = 1`) of `finalGateList`. -/
def finalOut1 : ℕ := finalBuilt.1.1

/-- Output wire code `2` (`color = 2`) of `finalGateList`. -/
def finalOut2 : ℕ := finalBuilt.1.2

/-- Number of gates in `finalGateList`. -/
def finalGateCount : ℕ := finalGateList.length

theorem finalGateCount_def : finalGateCount = finalGateList.length := by rfl

theorem finalGateList_wf : GateListWF 30 finalGateList := by
  unfold finalGateList
  exact finalBuilt.2.wf

theorem finalGateList_wf_get {k : ℕ} (hk : k < finalGateList.length) :
    (finalGateList[k]).1 < 3 ∧ (finalGateList[k]).2.1 < 32 + k ∧
      (finalGateList[k]).2.2 < 32 + k :=
  finalGateList_wf k hk

private lemma finalBuilt_ok : ColOK finalBuilt.2 finalBuilt.1 finalColorSpec := by
  dsimp only [finalBuilt, buildFinalCircuit, bBind]
  set s0 : BState 30 := ⟨[], fun _ hk ↦ by simp at hk⟩
  have h1 := buildOneHot4_ok 0 (by omega) s0; set r1 := buildOneHot4 0 (by omega) s0
  have h2 := buildOneHot4_ok 4 (by omega) r1.2; set r2 := buildOneHot4 4 (by omega) r1.2
  have h3 := buildAllTileColors_ok (fun c ↦ (h1.2 c).mono h2.1) h2.2
  set r3 := buildAllTileColors r1.1 r2.1 r2.2
  have hvar : ∀ x : FinalVar,
      WireOK r3.2 (finalVarWire r1.1 r2.1 x) (fun v ↦ evalFinalVar v x) := by
    intro x
    cases x with
    | flag j => exact inputWire_ok r3.2 j
    | dxIs c => exact (h1.2 c).mono (h2.1.trans h3.1)
    | dyIs c => exact (h2.2 c).mono h3.1
  have h4 := buildCExpr_ok hvar h3.2 finalCExpr
  exact ⟨⟨h4.2.ok1.wf, fun v ↦ by rw [h4.2.ok1.eval v, evalCExpr_finalCExpr]⟩,
         ⟨h4.2.ok2.wf, fun v ↦ by rw [h4.2.ok2.eval v, evalCExpr_finalCExpr]⟩⟩

theorem finalOut1_lt : finalOut1 < 2 + 30 + finalGateCount := by
  unfold finalOut1 finalGateCount finalGateList
  exact finalBuilt_ok.ok1.wf

theorem finalOut2_lt : finalOut2 < 2 + 30 + finalGateCount := by
  unfold finalOut2 finalGateCount finalGateList
  exact finalBuilt_ok.ok2.wf

/-- Exact semantic correctness of the constant-size 30-flag final circuit. -/
theorem finalGateList_spec (v : Fin 30 → Bool) :
    evalListWire finalGateList v finalOut1 = decide (finalColorSpec v = 1) ∧
    evalListWire finalGateList v finalOut2 = decide (finalColorSpec v = 2) := by
  unfold finalGateList finalOut1 finalOut2
  exact ⟨finalBuilt_ok.ok1.eval v, finalBuilt_ok.ok2.eval v⟩

theorem flags4_def (f : Fin 30 → Bool) (off : ℕ) (h : off + 4 ≤ 30) :
    flags4 f off h =
      (if f ⟨off, by omega⟩ then 1 else 0) +
      (if f ⟨off + 1, by omega⟩ then 2 else 0) +
      (if f ⟨off + 2, by omega⟩ then 4 else 0) +
      (if f ⟨off + 3, by omega⟩ then 8 else 0) := by rfl

theorem finalColorSpec_def (f : Fin 30 → Bool) :
    finalColorSpec f =
      (let dx := flags4 f 0 (by omega)
       let dy := flags4 f 4 (by omega)
       let xTop := f ⟨8, by omega⟩
       let yTop := f ⟨9, by omega⟩
       let xLoZero := f ⟨10, by omega⟩
       let yLoZero := f ⟨11, by omega⟩
       let xZero := f ⟨12, by omega⟩
       let s0Zero := f ⟨13, by omega⟩
       let ps0Zero := f ⟨14, by omega⟩
       let syZero := f ⟨15, by omega⟩
       let xLoOnes := f ⟨16, by omega⟩
       let yLoOnes := f ⟨17, by omega⟩
       let eqSYY := f ⟨18, by omega⟩
       let eqPSYY := f ⟨19, by omega⟩
       let eqPXX := f ⟨20, by omega⟩
       let eqSPXX := f ⟨21, by omega⟩
       let eqXY := f ⟨22, by omega⟩
       let eqSYX := f ⟨23, by omega⟩
       let ltYX := f ⟨24, by omega⟩
       let ltXSY := f ⟨25, by omega⟩
       let ltSYX := f ⟨26, by omega⟩
       let ltXPX := f ⟨27, by omega⟩
       let ltPXY := f ⟨28, by omega⟩
       let ltYPX := f ⟨29, by omega⟩
       let xIs0 := decide (dx = 0) && xLoZero && !xTop
       let yIs0 := decide (dy = 0) && yLoZero && !yTop
       let xIsM := decide (dx = 15) && xLoOnes && xTop
       let yIsM := decide (dy = 15) && yLoOnes && yTop
       let onBdy := xIs0 || yIs0 || xIsM || yIsM
       let ho0 := !s0Zero && ps0Zero
       let ho := !eqSYY && !syZero && eqPSYY
       let hi := !eqPXX && !xZero && eqSPXX
       let inBoxX := (xTop && xLoZero) || (!xTop && !xLoZero)
       let inBoxY := (yTop && yLoZero) || (!yTop && !yLoZero)
       let inBox := inBoxX && inBoxY
       if onBdy then
         if yIs0 then 2 else if xIs0 then 1 else 0
       else if inBox then
         let kind := if eqXY then tileKindDiag ho0 ho hi ltXSY ltXPX xZero
                     else tileKindOff ho hi eqSYX ltYX ltXSY ltSYX ltPXY ltYPX
         tileColor kind dx dy
       else
         let xHi0 := !xTop && xLoZero
         let yHi0 := !yTop && yLoZero
         let xHi1 := inBoxX && xZero
         if ho0 then
           if yHi0 && decide (dy = 1) && (xHi0 || (xHi1 && decide (dx ≤ 7))) then 1
           else if yHi0 && decide (dy = 1) && xHi1 && decide (dx = 8) then 2
           else if yHi0 && decide (2 ≤ dy) && xHi1 && decide (dx = 7) then 1
           else if yHi0 && decide (2 ≤ dy) && xHi1 && decide (dx = 8) then 2
           else 0
         else 0) := by rfl

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
