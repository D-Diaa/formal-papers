/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Layered Witness Towers and Polish-Prefix Cardinality Bounds for First-Order Completeness

Develops the universe-uniform layered variable-supply tower (`VarTower L V k`, `VarLimit L V`)
over the infinite symbol alphabet `Sym L V` (`μ = #(Sym L V) ≥ ℵ₀`), stage subsupplies
`LayerSubset L V k m` and fresh-witness slices `LayerDiff L V k m`, Polish-prefix injectivity for
first-order terms (`termPrefix`, `termPrefix_append_inj`, `list_map_termPrefix_append_inj`), and
cardinal bounds (`card_layer_le_sym`, `card_termToken_le_sym`, `card_list_le_sym`,
`sym_le_card_layerDiff`) shared across Henkin-style first-order Kripke completeness proofs.

## Main definitions

- `PaperLib.QuantifiedModal.Sym`, `VarTower`, `VarLimit`, `varTowerCast`, `varTowerToLimit`
- `PaperLib.QuantifiedModal.LayerSubset`, `Layer`, `LayerDiff`, `layerStep`, `layerToTower`,
  `baseToLayerZero`, `towerCastToLayerZero`, `symToLayerDiff`
- `PaperLib.QuantifiedModal.TermToken`, `termPrefix`

## Main results

- `PaperLib.QuantifiedModal.termPrefix_append_inj`, `list_map_termPrefix_append_inj`
- `PaperLib.QuantifiedModal.card_list_le_sym`, `card_varTower_le_sym`, `card_layer_le_sym`,
  `sym_le_card_layerDiff`, `card_termToken_le_sym`
- `PaperLib.QuantifiedModal.list_subset_chain_sUnion`

## References

- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge University
  Press, 2000.

## Tags

witness tower, Henkin construction, Polish prefix, cardinal bound, first-order completeness
-/

public section

universe u u' v w

namespace PaperLib

namespace QuantifiedModal

open FirstOrder FirstOrder.Language

/-- Chain-union compactness helper for finite lists over arbitrary types. -/
theorem list_subset_chain_sUnion {τ : Type*} {c : Set (Set τ)}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) :
    ∀ fs : List τ, (∀ x ∈ fs, x ∈ ⋃₀ c) → ∃ S ∈ c, ∀ x ∈ fs, x ∈ S
  | [], _ => let ⟨S, hS⟩ := hcne; ⟨S, hS, fun _ hm ↦ False.elim (List.not_mem_nil hm)⟩
  | x :: fs, hx => by
    obtain ⟨S₁, hS₁, hx₁⟩ := hx x List.mem_cons_self
    obtain ⟨S₂, hS₂, hfs₂⟩ := list_subset_chain_sUnion hc hcne fs
      fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    rcases hc.total hS₁ hS₂ with hsub | hsub
    · refine ⟨S₂, hS₂, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hsub hx₁
      · exact hfs₂ y hy'
    · refine ⟨S₁, hS₁, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx₁
      · exact hsub (hfs₂ y hy')

/-- Symbol alphabet `Sym L V` supplying infinite fresh variables of cardinality `μ ≥ ℵ₀`. -/
abbrev Sym (L : Language.{u, v}) (V : Type u') : Type max u v u' :=
  (Σ l : ℕ, L.Functions l) ⊕ (Σ l : ℕ, L.Relations l) ⊕ V ⊕ ℕ

/-- Layered variable supply `V_k = V ⊕ (Fin (k + 1) × ℕ × Sym L V)`. -/
abbrev VarTower (L : Language.{u, v}) (V : Type u') (k : ℕ) : Type max u v u' :=
  V ⊕ (Fin (k + 1) × ℕ × Sym L V)

/-- Ambient union variable supply `V_∞ = V ⊕ (ℕ × ℕ × Sym L V)`. -/
abbrev VarLimit (L : Language.{u, v}) (V : Type u') : Type max u v u' :=
  V ⊕ (ℕ × ℕ × Sym L V)

/-- Canonical layer inclusion `ι_{k ≤ m} : V_k → V_m`. -/
@[expose] def varTowerCast {L : Language.{u, v}} {V : Type u'} {k m : ℕ} (h : k ≤ m) :
    VarTower L V k → VarTower L V m :=
  Sum.map id fun ⟨i, r, s⟩ ↦ ⟨Fin.castLE (Nat.succ_le_succ h) i, r, s⟩

lemma varTowerCast_injective {L : Language.{u, v}} {V : Type u'} {k m : ℕ} (h : k ≤ m) :
    Function.Injective (varTowerCast (L := L) (V := V) h) := by
  intro x y hxy
  rcases x with v | ⟨i, r, s⟩ <;> rcases y with v' | ⟨i', r', s'⟩
  · simp only [varTowerCast, Sum.map_inl, Sum.inl.injEq] at hxy; exact congrArg Sum.inl hxy
  · simp [varTowerCast] at hxy
  · simp [varTowerCast] at hxy
  · simp only [varTowerCast, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hxy
    rcases hxy with ⟨hi, rfl, rfl⟩
    exact congrArg Sum.inr (congrArg (fun j ↦ (j, r, s)) (Fin.castLE_injective _ hi))

@[simp] lemma varTowerCast_refl {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    varTowerCast (L := L) (V := V) (le_refl k) = id := by
  ext x; rcases x with _ | ⟨⟨_, _⟩, _, _⟩ <;> rfl

lemma varTowerCast_comp {L : Language.{u, v}} {V : Type u'} {k m r : ℕ}
    (hkm : k ≤ m) (hmr : m ≤ r) :
    varTowerCast (L := L) (V := V) hmr ∘ varTowerCast hkm =
      varTowerCast (hkm.trans hmr) := by
  ext x; rcases x with _ | ⟨⟨_, _⟩, _, _⟩ <;> rfl

/-- Canonical inclusion `ι_k : V_k → V_∞`. -/
@[expose] def varTowerToLimit {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    VarTower L V k → VarLimit L V :=
  Sum.map id fun ⟨i, r, s⟩ ↦ ⟨i.val, r, s⟩

lemma varTowerToLimit_injective {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    Function.Injective (varTowerToLimit (L := L) (V := V) k) := by
  intro x y hxy
  rcases x with _ | ⟨i, r, s⟩ <;> rcases y with _ | ⟨i', r', s'⟩
  · simp only [varTowerToLimit, Sum.map_inl, Sum.inl.injEq] at hxy; exact congrArg Sum.inl hxy
  · simp [varTowerToLimit] at hxy
  · simp [varTowerToLimit] at hxy
  · simp only [varTowerToLimit, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hxy
    rcases hxy with ⟨hi, rfl, rfl⟩
    exact congrArg Sum.inr (congrArg (fun j ↦ (j, r, s)) (Fin.ext hi))

@[simp] lemma varTowerToLimit_comp_cast {L : Language.{u, v}} {V : Type u'} {k m : ℕ}
    (hkm : k ≤ m) :
    varTowerToLimit (L := L) (V := V) m ∘ varTowerCast hkm = varTowerToLimit k := by
  ext x; rcases x with _ | ⟨_, _, _⟩ <;> rfl

/-- Stage-`m` witness subsupply `U_{k, m} ⊆ V_k`: elements from `V`, earlier layers `< k`, or
stage indices `≤ m` in layer `k`. -/
@[expose] def LayerSubset (L : Language.{u, v}) (V : Type u') (k m : ℕ) : Set (VarTower L V k) :=
  {x | match x with | .inl _ => True | .inr ⟨i, r, _⟩ => i.val < k ∨ r ≤ m}

/-- Carrier type `{x : VarTower L V k // x ∈ LayerSubset L V k m}` of stage `m` in layer `k`. -/
abbrev Layer (L : Language.{u, v}) (V : Type u') (k m : ℕ) : Type max u v u' :=
  {x : VarTower L V k // x ∈ LayerSubset L V k m}

/-- Fresh-witness slice `U_{k, m + 1} \ U_{k, m}` at stage `m` in layer `k`. -/
abbrev LayerDiff (L : Language.{u, v}) (V : Type u') (k m : ℕ) : Type max u v u' :=
  {x : VarTower L V k // x ∈ LayerSubset L V k (m + 1) ∧ x ∉ LayerSubset L V k m}

lemma layerSubset_mono {L : Language.{u, v}} {V : Type u'} {k m m' : ℕ} (hmm' : m ≤ m') :
    LayerSubset L V k m ⊆ LayerSubset L V k m' := by
  intro x hx
  rcases x with _ | ⟨i, r, s⟩
  · trivial
  · rcases hx with hi | hr
    · exact Or.inl hi
    · exact Or.inr (hr.trans hmm')

/-- Stage inclusion `U_{k, m} ↪ U_{k, m'}` for `m ≤ m'`. -/
@[expose] def layerStep {L : Language.{u, v}} {V : Type u'} {k m m' : ℕ} (hmm' : m ≤ m') :
    Layer L V k m → Layer L V k m' :=
  fun x ↦ ⟨x.1, layerSubset_mono hmm' x.2⟩

lemma layerStep_injective {L : Language.{u, v}} {V : Type u'} {k m m' : ℕ} (hmm' : m ≤ m') :
    Function.Injective (layerStep (L := L) (V := V) (k := k) hmm') :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : Layer L V k m' ↦ z.1) h)

/-- Canonical inclusion `U_{k, m} ↪ V_k`. -/
@[expose] def layerToTower {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    Layer L V k m → VarTower L V k :=
  Subtype.val

lemma layerToTower_injective {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    Function.Injective (layerToTower (L := L) (V := V) k m) :=
  Subtype.val_injective

@[simp] lemma layerToTower_comp_layerStep {L : Language.{u, v}} {V : Type u'} {k m m' : ℕ}
    (hmm' : m ≤ m') :
    layerToTower (L := L) (V := V) k m' ∘ layerStep hmm' = layerToTower k m := rfl

lemma varTowerCast_mem_layerSubset_zero {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    (x : VarTower L V k) :
    varTowerCast (Nat.le_succ k) x ∈ LayerSubset L V (k + 1) 0 := by
  rcases x with _ | ⟨i, r, s⟩
  · trivial
  · exact Or.inl i.isLt

lemma mem_layerSubset_of_varTower {L : Language.{u, v}} {V : Type u'} (k : ℕ)
    (x : VarTower L V k) : ∃ m : ℕ, x ∈ LayerSubset L V k m := by
  rcases x with _ | ⟨_, r, _⟩
  · exact ⟨0, trivial⟩
  · exact ⟨r, Or.inr le_rfl⟩

/-- Canonical injection from `V` into `U_{0, 0}` via `Sum.inl`. -/
@[expose] def baseToLayerZero {L : Language.{u, v}} {V : Type u'} : V → Layer L V 0 0 :=
  fun v ↦ ⟨.inl v, trivial⟩

lemma baseToLayerZero_injective {L : Language.{u, v}} {V : Type u'} :
    Function.Injective (baseToLayerZero (L := L) (V := V)) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)

/-- Canonical injection from `V_k` into `U_{k + 1, 0}` via `varTowerCast`. -/
@[expose] def towerCastToLayerZero {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    VarTower L V k → Layer L V (k + 1) 0 :=
  fun x ↦ ⟨varTowerCast (Nat.le_succ k) x, varTowerCast_mem_layerSubset_zero k x⟩

lemma towerCastToLayerZero_injective {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    Function.Injective (towerCastToLayerZero (L := L) (V := V) k) :=
  fun _ _ h ↦ varTowerCast_injective (Nat.le_succ k) (congrArg Subtype.val h)

/-- Fresh witness injection `Sym L V ↪ LayerDiff L V k m`. -/
@[expose] def symToLayerDiff {L : Language.{u, v}} {V : Type u'} (k m : ℕ) (s : Sym L V) :
    LayerDiff L V k m :=
  ⟨.inr ⟨⟨k, Nat.lt_succ_self k⟩, m + 1, s⟩, Or.inr le_rfl, by
    change ¬ (k < k ∨ m + 1 ≤ m); omega⟩

lemma symToLayerDiff_injective {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    Function.Injective (symToLayerDiff (L := L) (V := V) k m) := by
  intro s₁ s₂ h
  have h1 := congrArg Subtype.val h
  simp only [symToLayerDiff, Sum.inr.injEq, Prod.mk.injEq] at h1
  exact h1.2.2

/-- Canonical embedding of `ℕ` into `Sym L V`. -/
@[expose] def natSym {L : Language.{u, v}} {V : Type u'} (n : ℕ) : Sym L V :=
  .inr (.inr (.inr n))

lemma natSym_injective {L : Language.{u, v}} {V : Type u'} :
    Function.Injective (natSym (L := L) (V := V)) :=
  fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))

instance instInfiniteSym (L : Language.{u, v}) (V : Type u') : Infinite (Sym L V) :=
  Infinite.of_injective natSym natSym_injective

/-- Token alphabet for Polish-prefix serialization of first-order terms. -/
inductive TermToken (L : Language.{u, v}) (U : Type w) : Type max u w where
  /-- Free-variable token. -/
  | fvar (x : U) : TermToken L U
  /-- Bound-variable token. -/
  | bvar (i : ℕ) : TermToken L U
  /-- Function-symbol token of arity `l`. -/
  | func {l : ℕ} (f : L.Functions l) : TermToken L U

/-- Polish-prefix traversal of a first-order term `t : L.Term (U ⊕ Fin n)`. -/
@[expose] def termPrefix {L : Language.{u, v}} {U : Type w} {n : ℕ} :
    L.Term (U ⊕ Fin n) → List (TermToken L U)
  | .var (.inl x) => [.fvar x]
  | .var (.inr i) => [.bvar i.val]
  | .func f ts => .func f :: (List.ofFn fun i ↦ termPrefix (ts i)).flatten

private lemma termPrefix_append_aux {L : Language.{u, v}} {U : Type w} {n : ℕ} :
    ∀ (t₁ t₂ : L.Term (U ⊕ Fin n)) (r₁ r₂ : List (TermToken L U)),
      termPrefix t₁ ++ r₁ = termPrefix t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  intro t₁
  induction t₁ with
  | var x₁ =>
    intro t₂ r₁ r₂ h
    cases t₂ with
    | var x₂ =>
      rcases x₁ with u₁ | i₁ <;> rcases x₂ with u₂ | i₂
      · simp only [termPrefix, List.cons_append, List.cons.injEq, TermToken.fvar.injEq] at h
        exact ⟨congrArg Term.var (congrArg Sum.inl h.1), h.2⟩
      · simp only [termPrefix, List.cons_append, List.cons.injEq, reduceCtorEq, false_and] at h
      · simp only [termPrefix, List.cons_append, List.cons.injEq, reduceCtorEq, false_and] at h
      · simp only [termPrefix, List.cons_append, List.cons.injEq, TermToken.bvar.injEq] at h
        exact ⟨congrArg Term.var (congrArg Sum.inr (Fin.ext h.1)), h.2⟩
    | func f₂ ts₂ => rcases x₁ with u₁ | i₁ <;> simp [termPrefix] at h
  | func f₁ ts₁ ih =>
    intro t₂ r₁ r₂ h
    cases t₂ with
    | var x₂ => rcases x₂ with u₂ | i₂ <;> simp [termPrefix] at h
    | func f₂ ts₂ =>
      simp only [termPrefix, List.cons_append, List.cons.injEq, TermToken.func.injEq] at h
      rcases h with ⟨⟨rfl, hfeq⟩, htail⟩
      cases hfeq
      have hvec : ∀ (k : ℕ) (a₁ a₂ : Fin k → L.Term (U ⊕ Fin n))
          (ihk : ∀ i : Fin k, ∀ t₂ r₁ r₂,
            termPrefix (a₁ i) ++ r₁ = termPrefix t₂ ++ r₂ → a₁ i = t₂ ∧ r₁ = r₂)
          {s₁ s₂ : List (TermToken L U)},
          (List.ofFn fun i ↦ termPrefix (a₁ i)).flatten ++ s₁ =
            (List.ofFn fun i ↦ termPrefix (a₂ i)).flatten ++ s₂ →
          a₁ = a₂ ∧ s₁ = s₂ := by
        intro k
        induction k with
        | zero =>
          intro a₁ a₂ _ s₁ s₂ h0
          simp only [List.ofFn_zero, List.flatten_nil, List.nil_append] at h0
          exact ⟨funext fun i ↦ Fin.elim0 i, h0⟩
        | succ k ih_len =>
          intro a₁ a₂ ihk s₁ s₂ hlen
          simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at hlen
          obtain ⟨hhead, hrest⟩ := ihk 0 (a₂ 0) _ _ hlen
          obtain ⟨htail', hr⟩ := ih_len (fun j ↦ a₁ j.succ) (fun j ↦ a₂ j.succ)
            (fun j ↦ ihk j.succ) hrest
          exact ⟨funext (Fin.cases hhead fun j ↦ congrFun htail' j), hr⟩
      obtain ⟨hts, hr⟩ := hvec _ ts₁ ts₂ ih htail
      exact ⟨congrArg (Term.func f₁) hts, hr⟩

/-- Polish-prefix injectivity for first-order terms. -/
theorem termPrefix_append_inj {L : Language.{u, v}} {U : Type w} {n : ℕ}
    {t₁ t₂ : L.Term (U ⊕ Fin n)} {r₁ r₂ : List (TermToken L U)}
    (h : termPrefix t₁ ++ r₁ = termPrefix t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ :=
  termPrefix_append_aux t₁ t₂ r₁ r₂ h

/-- Helper peeling mapped `TermToken` prefixes under an injective wrapper into `List β`. -/
theorem list_map_termPrefix_append_inj {L : Language.{u, v}} {U : Type w} {β : Type*}
    {f : TermToken L U → β} (hf : Function.Injective f) {n : ℕ}
    {t₁ t₂ : L.Term (U ⊕ Fin n)} {u₁ u₂ : List β}
    (h : (termPrefix t₁).map f ++ u₁ = (termPrefix t₂).map f ++ u₂) :
    t₁ = t₂ ∧ u₁ = u₂ := by
  have peel : ∀ (xs ys : List (TermToken L U)) (us vs : List β),
      xs.map f ++ us = ys.map f ++ vs →
      ∃ ws, (xs ++ ws = ys ∧ us = ws.map f ++ vs) ∨
            (xs = ys ++ ws ∧ ws.map f ++ us = vs) := by
    intro xs
    induction xs with
    | nil => intro ys us vs hxy; exact ⟨ys, Or.inl ⟨rfl, by simpa using hxy⟩⟩
    | cons x xs ihx =>
      intro ys us vs hxy
      rcases ys with _ | ⟨y, ys⟩
      · exact ⟨x :: xs, Or.inr ⟨rfl, by simpa using hxy⟩⟩
      · simp only [List.map_cons, List.cons_append, List.cons.injEq] at hxy
        obtain rfl : x = y := hf hxy.1
        obtain ⟨ws, hw | hw⟩ := ihx ys us vs hxy.2
        · exact ⟨ws, Or.inl ⟨by simp [hw.1], hw.2⟩⟩
        · exact ⟨ws, Or.inr ⟨by simp [hw.1], hw.2⟩⟩
  obtain ⟨ws, hw | hw⟩ := peel (termPrefix t₁) (termPrefix t₂) u₁ u₂ h
  · obtain ⟨rfl, rfl⟩ := termPrefix_append_inj (t₁ := t₁) (t₂ := t₂)
      (r₁ := ws) (r₂ := []) (by simpa using hw.1)
    exact ⟨rfl, by simpa using hw.2⟩
  · obtain ⟨rfl, hnil⟩ := termPrefix_append_inj (t₁ := t₁) (t₂ := t₂)
      (r₁ := []) (r₂ := ws) (by simpa using hw.1)
    have : ws = [] := hnil.symm
    subst this
    exact ⟨rfl, by simpa using hw.2⟩

/-- Cardinality bound for lists over any alphabet bounded by `#(Sym L V)`. -/
theorem card_list_le_sym {L : Language.{u, v}} {V : Type u'}
    {α : Type max u v u'} (hα : Cardinal.mk α ≤ Cardinal.mk (Sym L V)) :
    Cardinal.mk (List α) ≤ Cardinal.mk (Sym L V) :=
  (Cardinal.mk_list_le_max α).trans (max_le (Cardinal.aleph0_le_mk (Sym L V)) hα)

/-- Embeds `VarTower L V k` into `Sym L V × Sym L V × Sym L V × Sym L V`. -/
theorem card_varTower_le_sym {L : Language.{u, v}} {V : Type u'} (k : ℕ) :
    Cardinal.mk (VarTower L V k) ≤ Cardinal.mk (Sym L V) := by
  let enc : VarTower L V k → Sym L V × Sym L V × Sym L V × Sym L V
    | .inl v => (natSym 0, .inr (.inr (.inl v)), natSym 0, natSym 0)
    | .inr ⟨i, r, s⟩ => (natSym 1, natSym i.val, natSym r, s)
  have henc : Function.Injective enc := by
    intro x y h
    rcases x with v | ⟨i, r, s⟩ <;> rcases y with v' | ⟨i', r', s'⟩ <;>
      simp only [enc, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h.2.1)))
    · exact absurd (natSym_injective h.1) (by decide)
    · exact absurd (natSym_injective h.1) (by decide)
    · rcases h with ⟨_, hi, hr, rfl⟩
      exact congrArg Sum.inr (by simp [Fin.ext (natSym_injective hi), natSym_injective hr])
  have hmul : Cardinal.mk (Sym L V × Sym L V × Sym L V × Sym L V) ≤ Cardinal.mk (Sym L V) := by
    have hinf : Cardinal.aleph0 ≤ Cardinal.mk (Sym L V) := Cardinal.aleph0_le_mk _
    have h2 : Cardinal.mk (Sym L V) * Cardinal.mk (Sym L V) = Cardinal.mk (Sym L V) :=
      Cardinal.mul_eq_self hinf
    simp only [Cardinal.mk_prod, Cardinal.lift_id, h2, le_rfl]
  exact (Cardinal.mk_le_of_injective henc).trans hmul

/-- Cardinality of `Layer L V k m` is at most `#(Sym L V)`. -/
theorem card_layer_le_sym {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    Cardinal.mk (Layer L V k m) ≤ Cardinal.mk (Sym L V) :=
  (Cardinal.mk_subtype_le _).trans (card_varTower_le_sym k)

/-- `#(Sym L V) ≤ #(LayerDiff L V k m)` via `symToLayerDiff`. -/
theorem sym_le_card_layerDiff {L : Language.{u, v}} {V : Type u'} (k m : ℕ) :
    Cardinal.mk (Sym L V) ≤ Cardinal.mk (LayerDiff L V k m) :=
  Cardinal.mk_le_of_injective (symToLayerDiff_injective k m)

/-- Cardinality of `TermToken L U` is at most `#(Sym L V)` whenever `#U ≤ #(Sym L V)`. -/
theorem card_termToken_le_sym {L : Language.{u, v}} {V : Type u'}
    {U : Type max u v u'} (hU : Cardinal.mk U ≤ Cardinal.mk (Sym L V)) :
    Cardinal.mk (TermToken L U) ≤ Cardinal.mk (Sym L V) := by
  let enc : TermToken L U → Sym L V ⊕ Sym L V ⊕ U
    | .fvar x => .inr (.inr x)
    | .bvar i => .inr (.inl (natSym i))
    | .func f => .inl (.inl ⟨_, f⟩)
  have henc : Function.Injective enc := by
    intro a b h
    cases a <;> cases b <;>
      simp only [enc, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, reduceCtorEq] at h
    · subst h; rfl
    · exact congrArg TermToken.bvar (natSym_injective h)
    · rcases h with ⟨rfl, heq⟩; cases heq; rfl
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk (Sym L V) := Cardinal.aleph0_le_mk _
  have hsum1 : Cardinal.mk (Sym L V ⊕ U) ≤ Cardinal.mk (Sym L V) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le le_rfl hU) hinf)
  have hsum2 : Cardinal.mk (Sym L V ⊕ Sym L V ⊕ U) ≤ Cardinal.mk (Sym L V) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le le_rfl hsum1) hinf)
  exact (Cardinal.mk_le_of_injective henc).trans hsum2

end QuantifiedModal

end PaperLib
