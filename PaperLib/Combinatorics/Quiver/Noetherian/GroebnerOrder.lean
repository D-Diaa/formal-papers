/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import Mathlib.Data.List.Lex
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

/-!
# Lexicographic Gröbner Path Orders and Separating Quiver Witnesses

This module develops lexicographic Gröbner linear orders on outgoing paths and fixed-endpoint
path sets, together with separating quiver witnesses for left/right Noetherianity and finiteness,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lexicographic Gröbner linear orders (`PaperLib.Quiver.LexOutPath`,
   `PaperLib.Quiver.LexPath`)**: given a linear order on bundled arrows `Quiver.Total V`, pulling
   back the reversed lexicographic order on `List (Quiver.Total V)` defines linear orders on
   `PaperLib.Quiver.LexOutPath V x` (with greatest element `⊤`) and
   `PaperLib.Quiver.LexPath V x y` that refine the prefix order on `Quiver.OutPath V x`.
2. **Gröbner order transfer and strict right-composition monotonicity**: when
   `Order.IsNoetherianPoset (Quiver.OutPath V x)` holds, `PaperLib.Quiver.LexOutPath V x` and
   every `PaperLib.Quiver.LexPath V x y` are Noetherian linear orders (`WellFoundedGT`, so every
   nonempty subset has a maximal element), and strict inequality `p₁ < p₂` in
   `PaperLib.Quiver.LexPath V x y` is preserved under right composition: `p₁.comp ω < p₂.comp ω`.
3. **Separating quiver witnesses**: `TauCeti.Quiver.OneLoop` and `Quiver.DisjointTwoLoopsQuiver`
   (left and right Noetherian, neither left nor right finite), `PaperLib.Quiver.TwoLoopQuiver` and
   `Quiver.CompleteTwoQuiver` (neither left nor right Noetherian), `Quiver.NatRay` (infinite
   vertices, left Noetherian, right finite, not left finite), and `PaperLib.Quiver.InFanQuiver`
   (left finite, not right Noetherian).

## Main definitions

* `PaperLib.Quiver.LexOutPath`, `PaperLib.Quiver.LexOutPath.equivOutPath`: outgoing paths
  equipped with the reversed lexicographic linear order refining prefix extension.
* `PaperLib.Quiver.LexPath`, `PaperLib.Quiver.LexPath.equivPath`,
  `PaperLib.Quiver.LexPath.toLexOutPath`, `PaperLib.Quiver.LexPath.toLexOutPathOrderEmbedding`:
  fixed-endpoint paths equipped with the restricted lexicographic linear order.
* `PaperLib.Quiver.TwoLoopQuiver`: the one-vertex two-loop quiver.
* `PaperLib.Quiver.InFanQuiver`, `PaperLib.Quiver.InFanQuiver.hub`,
  `PaperLib.Quiver.InFanQuiver.leaf`, `PaperLib.Quiver.InFanQuiver.arrow`: the countable incoming
  fan quiver on `Option ℕ`.

## Main results

* `PaperLib.Quiver.LexOutPath.instLinearOrder`, `PaperLib.Quiver.LexOutPath.instOrderTop`,
  `PaperLib.Quiver.LexOutPath.lt_of_outPath_lt`, `PaperLib.Quiver.LexOutPath.le_of_outPath_le`,
  `PaperLib.Quiver.LexOutPath.instIsNoetherianPoset`,
  `PaperLib.Quiver.LexOutPath.instWellFoundedGT`: Gröbner linear order and Noetherian transfer on
  outgoing paths.
* `PaperLib.Quiver.LexPath.instIsNoetherianPoset`, `PaperLib.Quiver.LexPath.instWellFoundedGT`,
  `PaperLib.Quiver.LexPath.exists_maximal_of_nonempty`,
  `PaperLib.Quiver.LexPath.comp_lt_comp_of_lt`: Noetherian transfer, maximal elements in nonempty
  subsets, and strict right-composition monotonicity `(G1)` on fixed-endpoint paths.
* `PaperLib.Quiver.isLeftNoetherian_oneLoop`, `PaperLib.Quiver.isRightNoetherian_oneLoop`,
  `PaperLib.Quiver.not_isLeftFinite_oneLoop`, `PaperLib.Quiver.not_isRightFinite_oneLoop`,
  `PaperLib.Quiver.isLeftNoetherian_disjointTwoLoopsQuiver`,
  `PaperLib.Quiver.isRightNoetherian_disjointTwoLoopsQuiver`,
  `PaperLib.Quiver.not_isLeftFinite_disjointTwoLoopsQuiver`,
  `PaperLib.Quiver.not_isRightFinite_disjointTwoLoopsQuiver`,
  `PaperLib.Quiver.not_isLeftNoetherian_twoLoopQuiver`,
  `PaperLib.Quiver.not_isRightNoetherian_twoLoopQuiver`,
  `PaperLib.Quiver.not_isLeftNoetherian_completeTwoQuiver`,
  `PaperLib.Quiver.not_isRightNoetherian_completeTwoQuiver`,
  `PaperLib.Quiver.isLeftNoetherian_natRay`, `PaperLib.Quiver.isRightFinite_natRay`,
  `PaperLib.Quiver.isRightNoetherian_natRay`, `PaperLib.Quiver.not_isLeftFinite_natRay`,
  `PaperLib.Quiver.isLeftFinite_inFanQuiver`, `PaperLib.Quiver.isLeftNoetherian_inFanQuiver`,
  `PaperLib.Quiver.not_isRightNoetherian_inFanQuiver`,
  `PaperLib.Quiver.not_isRightFinite_inFanQuiver`: separating Noetherian and finiteness witnesses.

## References

* G. M. Bergman, *The diamond lemma for ring theory*, Adv. Math. 29 (1978), 178–218,
  doi:10.1016/0001-8708(78)90010-5.
* E. L. Green, *Multiplicative bases, Gröbner bases, and right Gröbner bases*, J. Symbolic Comput.
  29 (2000), 601–623, doi:10.1006/jsco.1999.0324.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications 90, Cambridge University Press, 2002, doi:10.1017/cbo9781107326019.
* A. Alahmadi, H. Alsulami, S. K. Jain, and E. Zelmanov, *Leavitt path algebras of finite
  Gelfand–Kirillov dimension*, J. Algebra Appl. 11 (2012), no. 6, 1250225,
  doi:10.1142/s0219498812502258.
* G. Abrams, P. Ara, and M. Siles Molina, *Leavitt Path Algebras*, Lecture Notes in Mathematics
  2191, Springer, 2017, doi:10.1007/978-1-4471-7344-1.

## Tags

quiver, Groebner order, Noetherian poset, lexicographic order, separating witnesses
-/

public section

open Opposite OrderDual Set

universe u v

namespace PaperLib

open _root_.Quiver

namespace Quiver

/-! ### 1. Lexicographic Gröbner Linear Orders -/

/-- Type synonym for `OutPath V x` equipped with the reversed lexicographic linear order induced by
a linear order on `Total V` (refining the right-extension prefix partial order on `OutPath V x`). -/
@[ext]
structure LexOutPath (V : Type u) [_root_.Quiver.{v} V] (x : V) : Type (max u v) where
  /-- Underlying element of `OutPath V x`. -/
  toOutPath : OutPath V x

namespace LexOutPath

section Basic

variable {V : Type u} [_root_.Quiver.{v} V] {x : V}

/-- Canonical bijection `LexOutPath V x ≃ OutPath V x`. -/
@[expose, simps] def equivOutPath (V : Type u) [_root_.Quiver.{v} V] (x : V) :
    LexOutPath V x ≃ OutPath V x where
  toFun := LexOutPath.toOutPath
  invFun := LexOutPath.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `LexOutPath.toOutPath` is injective. -/
lemma toOutPath_injective : Function.Injective (LexOutPath.toOutPath (V := V) (x := x)) :=
  fun _ _ h ↦ LexOutPath.ext h

end Basic

section LinearOrder

variable {V : Type u} [_root_.Quiver.{v} V] {x : V} [LinearOrder (Total V)]

/-- Reversed lexicographic linear order on `LexOutPath V x`: `p < q` iff
`List.Lex (· < ·) q.toOutPath.path.toTotalList p.toOutPath.path.toTotalList`. -/
instance instLinearOrder : LinearOrder (LexOutPath V x) :=
  LinearOrder.lift' (fun p : LexOutPath V x ↦ toDual p.toOutPath.path.toTotalList)
    fun _ _ h ↦ LexOutPath.ext (OutPath.toTotalList_injective (ofDual.injective h))

/-- Characterization of `≤` on `LexOutPath V x` via reversed arrow-list order. -/
@[grind =] theorem le_iff {p q : LexOutPath V x} :
    p ≤ q ↔ q.toOutPath.path.toTotalList ≤ p.toOutPath.path.toTotalList := Iff.rfl

/-- Characterization of `<` on `LexOutPath V x` via `List.Lex`. -/
@[grind =] theorem lt_iff {p q : LexOutPath V x} :
    p < q ↔ List.Lex (· < ·) q.toOutPath.path.toTotalList p.toOutPath.path.toTotalList := by
  change toDual p.toOutPath.path.toTotalList < toDual q.toOutPath.path.toTotalList ↔ _
  rw [OrderDual.toDual_lt_toDual]
  exact List.lt_iff_lex_lt _ _

/-- The stationary outgoing path `⟨⊤⟩` is the greatest element `⊤` of `LexOutPath V x`. -/
instance instOrderTop : OrderTop (LexOutPath V x) where
  top := ⟨⊤⟩
  le_top p := by
    rw [le_iff]
    change (⊤ : OutPath V x).path.toTotalList ≤ p.toOutPath.path.toTotalList
    rw [OutPath.top_path, Path.toTotalList_nil]
    rcases p.toOutPath.path.toTotalList with _ | ⟨a, l⟩
    · exact le_rfl
    · exact le_of_lt ((List.lt_iff_lex_lt [] (a :: l)).mpr List.Lex.nil)

/-- Definition of `⊤` on `LexOutPath V x`. -/
lemma top_def : (⊤ : LexOutPath V x) = ⟨⊤⟩ := rfl

/-- The underlying `OutPath` of `⊤ : LexOutPath V x` is `⊤`. -/
@[simp, grind =] lemma toOutPath_top : (⊤ : LexOutPath V x).toOutPath = ⊤ := rfl

/-- `LexOutPath V x` strictly refines the prefix order on `OutPath V x`:
`p < q` in `OutPath V x` implies `⟨p⟩ < ⟨q⟩` in `LexOutPath V x`. -/
theorem lt_of_outPath_lt {p q : OutPath V x} (h : p < q) : (⟨p⟩ : LexOutPath V x) < ⟨q⟩ := by
  obtain ⟨r, hrpos, hr⟩ := OutPath.lt_iff_exists_pos.mp h
  rw [lt_iff, hr, Path.toTotalList_comp]
  have hrne : r.toTotalList ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [Path.length_toTotalList, List.length_nil] at hlen
    omega
  rcases hrt : r.toTotalList with _ | ⟨a, l⟩
  · exact absurd hrt hrne
  · simpa only [List.append_nil] using
      List.Lex.append_left (· < ·) List.Lex.nil q.path.toTotalList

/-- `LexOutPath V x` refines the prefix order on `OutPath V x`:
`p ≤ q` in `OutPath V x` implies `⟨p⟩ ≤ ⟨q⟩` in `LexOutPath V x`. -/
theorem le_of_outPath_le {p q : OutPath V x} (h : p ≤ q) : (⟨p⟩ : LexOutPath V x) ≤ ⟨q⟩ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (lt_of_outPath_lt hlt).le

/-- When `OutPath V x` is Noetherian, the lexicographic linear order `LexOutPath V x` is a
Noetherian poset. -/
instance instIsNoetherianPoset [Order.IsNoetherianPoset (OutPath V x)] :
    Order.IsNoetherianPoset (LexOutPath V x) := by
  let instOut : PartialOrder (LexOutPath V x) := PartialOrder.lift toOutPath toOutPath_injective
  let e : LexOutPath V x ≃o OutPath V x :=
    { toEquiv := equivOutPath V x
      map_rel_iff' := Iff.rfl }
  have hOut : @Order.IsNoetherianPoset (LexOutPath V x) instOut.toPreorder :=
    (@OrderIso.isNoetherianPoset_iff _ _ instOut.toPreorder _ e).mpr ‹_›
  exact Order.IsNoetherianPoset.of_le_imp instOut.toPreorder instLinearOrder.toPreorder
    (fun _ _ h ↦ le_of_outPath_le h) hOut

/-- When `OutPath V x` is Noetherian, `LexOutPath V x` satisfies the ascending chain condition
`WellFoundedGT`. -/
instance instWellFoundedGT [Order.IsNoetherianPoset (OutPath V x)] :
    WellFoundedGT (LexOutPath V x) :=
  Order.IsNoetherianPoset.to_wellFoundedGT

end LinearOrder

end LexOutPath

/-- Type synonym for `Quiver.Path x y` equipped with the reversed lexicographic linear order
restricted from `LexOutPath V x`. -/
@[ext]
structure LexPath (V : Type u) [_root_.Quiver.{v} V] (x y : V) : Type (max u v) where
  /-- Underlying directed path in `Path x y`. -/
  toPath : Path x y

namespace LexPath

section Basic

variable {V : Type u} [_root_.Quiver.{v} V] {x y : V}

/-- Canonical bijection `LexPath V x y ≃ Path x y`. -/
@[expose, simps] def equivPath (V : Type u) [_root_.Quiver.{v} V] (x y : V) :
    LexPath V x y ≃ Path x y where
  toFun := LexPath.toPath
  invFun := LexPath.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `LexPath.toPath` is injective. -/
lemma toPath_injective : Function.Injective (LexPath.toPath (V := V) (x := x) (y := y)) :=
  fun _ _ h ↦ LexPath.ext h

/-- Inject `LexPath V x y` into `LexOutPath V x`. -/
@[expose] def toLexOutPath (p : LexPath V x y) : LexOutPath V x := ⟨⟨y, p.toPath⟩⟩

/-- `LexPath.toLexOutPath` is injective. -/
lemma toLexOutPath_injective : Function.Injective (toLexOutPath (V := V) (x := x) (y := y)) :=
  fun _ _ h ↦ LexPath.ext (eq_of_heq (OutPath.mk.inj (congrArg LexOutPath.toOutPath h)).2)

private lemma eq_heq_of_length_eq_of_subsingleton_star
    (hsub : ∀ {w : V}, Path y w → Subsingleton (Star w)) :
    ∀ {n : ℕ} {u₁ u₂ : V} (p₁ : Path y u₁) (p₂ : Path y u₂),
      p₁.length = n → p₂.length = n → u₁ = u₂ ∧ p₁ ≍ p₂
  | 0, u₁, u₂, p₁, p₂, h₁, h₂ => by
    obtain rfl := p₁.eq_of_length_zero h₁; obtain rfl := p₂.eq_of_length_zero h₂
    obtain rfl := p₁.eq_nil_of_length_zero h₁; obtain rfl := p₂.eq_nil_of_length_zero h₂
    exact ⟨rfl, HEq.rfl⟩
  | n + 1, u₁, u₂, p₁, p₂, h₁, h₂ => by
    cases p₁ with
    | nil => simp at h₁
    | @cons w₁ _ q₁ e₁ =>
      cases p₂ with
      | nil => simp at h₂
      | @cons w₂ _ q₂ e₂ =>
        simp only [Path.length_cons, Nat.succ_inj] at h₁ h₂
        obtain ⟨rfl, hq⟩ := eq_heq_of_length_eq_of_subsingleton_star hsub q₁ q₂ h₁ h₂
        obtain rfl := eq_of_heq hq
        obtain ⟨rfl, he⟩ := Sigma.mk.inj (@Subsingleton.elim _ (hsub q₁) ⟨u₁, e₁⟩ ⟨u₂, e₂⟩)
        obtain rfl := eq_of_heq he
        exact ⟨rfl, HEq.rfl⟩

private lemma exists_comp_of_le_length_of_subsingleton_star
    (hsub : ∀ {w : V}, Path y w → Subsingleton (Star w))
    {u v : V} (a : Path y u) (b : Path y v) (hlen : a.length ≤ b.length) :
    ∃ r : Path u v, b = a.comp r := by
  obtain ⟨w, b₁, b₂, hb, hb₁⟩ := b.exists_eq_comp_of_le_length hlen
  obtain ⟨rfl, hba⟩ := eq_heq_of_length_eq_of_subsingleton_star hsub b₁ a hb₁ rfl
  obtain rfl := eq_of_heq hba
  exact ⟨b₂, hb⟩

end Basic

section LinearOrder

variable {V : Type u} [_root_.Quiver.{v} V] {x y : V} [LinearOrder (Total V)]

/-- Linear order on `LexPath V x y` induced from `LexOutPath V x`. -/
instance instLinearOrder : LinearOrder (LexPath V x y) :=
  LinearOrder.lift' toLexOutPath toLexOutPath_injective

/-- Canonical order embedding `LexPath V x y ↪o LexOutPath V x`. -/
@[expose] def toLexOutPathOrderEmbedding : LexPath V x y ↪o LexOutPath V x where
  toFun := toLexOutPath
  inj' := toLexOutPath_injective
  map_rel_iff' := Iff.rfl

/-- Characterization of `≤` on `LexPath V x y` via reversed arrow-list order. -/
@[grind =] theorem le_iff {p q : LexPath V x y} :
    p ≤ q ↔ q.toPath.toTotalList ≤ p.toPath.toTotalList := Iff.rfl

/-- Characterization of `<` on `LexPath V x y` via `List.Lex`. -/
@[grind =] theorem lt_iff {p q : LexPath V x y} :
    p < q ↔ List.Lex (· < ·) q.toPath.toTotalList p.toPath.toTotalList :=
  LexOutPath.lt_iff

/-- When `OutPath V x` is Noetherian, every fixed-endpoint path order `LexPath V x y` is a
Noetherian linear order. -/
instance instIsNoetherianPoset [Order.IsNoetherianPoset (OutPath V x)] :
    Order.IsNoetherianPoset (LexPath V x y) :=
  (toLexOutPathOrderEmbedding (V := V) (x := x) (y := y)).isNoetherianPoset

/-- When `OutPath V x` is Noetherian, `LexPath V x y` satisfies `WellFoundedGT`. -/
instance instWellFoundedGT [Order.IsNoetherianPoset (OutPath V x)] :
    WellFoundedGT (LexPath V x y) :=
  Order.IsNoetherianPoset.to_wellFoundedGT

/-- When `OutPath V x` is Noetherian, every nonempty subset of `LexPath V x y` has a
maximal element. -/
theorem exists_maximal_of_nonempty [Order.IsNoetherianPoset (OutPath V x)]
    {s : Set (LexPath V x y)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ a ∈ s, a ≤ m := by
  obtain ⟨m, hm⟩ := exists_maximal_of_wellFoundedGT (· ∈ s) hs
  exact ⟨m, hm.1, fun a ha ↦ (le_total a m).elim id fun hma ↦ hm.2 ha hma⟩

private lemma list_lex_append_or_isPrefix {α : Type*} [LinearOrder α] :
    ∀ {l₂ l₁ : List α} (w : List α), List.Lex (· < ·) l₂ l₁ →
      List.Lex (· < ·) (l₂ ++ w) (l₁ ++ w) ∨ ∃ t : List α, t ≠ [] ∧ l₁ = l₂ ++ t
  | [], [], _, h => by cases h
  | [], b :: t₁, _, _ => Or.inr ⟨b :: t₁, List.cons_ne_nil _ _, rfl⟩
  | _ :: _, [], _, h => by cases h
  | a :: t₂, b :: t₁, w, h => by
    cases h with
    | rel hab => exact Or.inl (List.Lex.rel hab)
    | cons htail =>
      rcases list_lex_append_or_isPrefix w htail with hlex | ⟨t, htne, hteq⟩
      · exact Or.inl (List.Lex.cons hlex)
      · exact Or.inr ⟨t, htne, by simp [hteq]⟩

/-- **Strict right-composition monotonicity `(G1)`**: when `OutPath V x` is Noetherian, the
lexicographic linear order satisfies `p₁ < p₂ → p₁.comp ω < p₂.comp ω` for every continuation
`ω : Path y z`. -/
theorem comp_lt_comp_of_lt [Order.IsNoetherianPoset (OutPath V x)] {z : V}
    {p₁ p₂ : LexPath V x y} (ω : Path y z) (h : p₁ < p₂) :
    (⟨p₁.toPath.comp ω⟩ : LexPath V x z) < ⟨p₂.toPath.comp ω⟩ := by
  rw [lt_iff] at h ⊢
  simp only [Path.toTotalList_comp]
  rcases list_lex_append_or_isPrefix ω.toTotalList h with hlex | ⟨t, htne, hteq⟩
  · exact hlex
  · have hpre : (⟨y, p₁.toPath⟩ : OutPath V x) < ⟨y, p₂.toPath⟩ := by
      rw [lt_iff_le_and_ne]
      refine ⟨OutPath.le_iff_isPrefix_toTotalList.mpr ⟨t, hteq.symm⟩, fun heq ↦ ?_⟩
      have hlist := congrArg (fun q : OutPath V x ↦ q.path.toTotalList) heq
      dsimp only at hlist
      have hlen := congrArg List.length (hlist.symm.trans hteq)
      simp only [List.length_append] at hlen
      exact htne (List.length_eq_zero_iff.mp (by omega))
    obtain ⟨c, hcpos, hc⟩ := OutPath.lt_iff_exists_pos.mp hpre
    have hsub : ∀ {w : V}, Path y w → Subsingleton (Star w) := fun q ↦
      subsingleton_star_of_reachable_of_cycle ‹Order.IsNoetherianPoset (OutPath V x)›
        p₂.toPath hcpos q
    obtain ⟨c', hc'⟩ := exists_comp_of_le_length_of_subsingleton_star hsub ω (c.comp ω) (by simp)
    have hc'pos : 0 < c'.length := by
      have hlen := congrArg Path.length hc'
      rw [Path.length_comp, Path.length_comp] at hlen; omega
    have hlt_out : (⟨z, p₁.toPath.comp ω⟩ : OutPath V x) < ⟨z, p₂.toPath.comp ω⟩ := by
      refine OutPath.lt_iff_exists_pos.mpr ⟨c', hc'pos, ?_⟩
      dsimp only at hc ⊢
      rw [hc, Path.comp_assoc, hc', ← Path.comp_assoc]
    simpa only [LexOutPath.lt_iff, Path.toTotalList_comp] using LexOutPath.lt_of_outPath_lt hlt_out

end LinearOrder

end LexPath

/-! ### 2. Separating Quiver Witnesses -/

/-- The one-vertex two-loop quiver (`• ⇉ •` on one vertex). -/
inductive TwoLoopQuiver : Type
  | vertex
  deriving DecidableEq

namespace TwoLoopQuiver

instance instUnique : Unique TwoLoopQuiver where
  default := vertex
  uniq x := by cases x; rfl

instance instFintype : Fintype TwoLoopQuiver :=
  ⟨{vertex}, fun x ↦ by cases x; exact Finset.mem_singleton_self _⟩

instance instQuiver : _root_.Quiver.{0} TwoLoopQuiver where
  Hom _ _ := Bool

instance instFiniteHom (a b : TwoLoopQuiver) : Finite (a ⟶ b) :=
  inferInstanceAs (Finite Bool)

end TwoLoopQuiver

/-- The countable incoming fan quiver `F_in` on `Option ℕ` (`some n → none` for each `n : ℕ` and
no other arrows). -/
@[expose] def InFanQuiver : Type := Option ℕ

namespace InFanQuiver

/-- Hub vertex (`none`) of `InFanQuiver`. -/
@[expose] def hub : InFanQuiver := Option.none

/-- Leaf vertex (`some n`) of `InFanQuiver`. -/
@[expose] def leaf (n : ℕ) : InFanQuiver := Option.some n

instance instQuiver : _root_.Quiver.{0} InFanQuiver where
  Hom a b := match (a : Option ℕ), (b : Option ℕ) with
    | some _, none => Unit
    | _, _ => PEmpty

/-- Unique incoming arrow `leaf n ⟶ hub` in `InFanQuiver`. -/
@[expose] def arrow (n : ℕ) : leaf n ⟶ hub := ()

instance instInfinite : Infinite InFanQuiver :=
  inferInstanceAs (Infinite (Option ℕ))

instance instNontrivial : Nontrivial InFanQuiver :=
  inferInstance

/-- Every vertex of `InFanQuiver` is either `hub` or `leaf n` for some `n : ℕ`. -/
lemma eq_hub_or_exists_leaf (x : InFanQuiver) : x = hub ∨ ∃ n : ℕ, x = leaf n :=
  Option.eq_none_or_eq_some x

end InFanQuiver

section SeparatingWitnesses

private lemma isLeftNoetherian_of_finite_of_unique_star {V : Type*} [_root_.Quiver V]
    (hV : Finite V) (hhom : ∀ a b : V, Finite (a ⟶ b)) (hstar : ∀ v : V, Unique (Star v)) :
    IsLeftNoetherian V :=
  @isLeftNoetherian_iff_of_finite V _ hV |>.mpr ⟨hhom, fun v _ ↦ ⟨hstar v⟩⟩

private lemma not_isLeftNoetherian_of_cycle_two_star {V : Type*} [_root_.Quiver V] [Finite V]
    {v : V} (hcyc : LiesOnOrientedCycle v) {s₁ s₂ : Star v} (hne : s₁ ≠ s₂) :
    ¬ IsLeftNoetherian V := fun h ↦ by
  obtain ⟨u⟩ := (isLeftNoetherian_iff_of_finite.mp h).2 v hcyc
  exact hne (u.uniq s₁ |>.trans (u.uniq s₂).symm)

private def selfLoopPath {V : Type*} [_root_.Quiver V] {v : V} (e : v ⟶ v) : ℕ → Path v v
  | 0 => Path.nil
  | n + 1 => (selfLoopPath e n).cons e

private lemma length_selfLoopPath {V : Type*} [_root_.Quiver V] {v : V} (e : v ⟶ v) (n : ℕ) :
    (selfLoopPath e n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [selfLoopPath, ih]

private lemma not_isLeftFinite_of_selfLoop {V : Type*} [_root_.Quiver V] (v : V) (e : v ⟶ v) :
    ¬ IsLeftFinite V := by
  intro hlf
  have hfin : Finite (OutPath V v) := hlf v
  have hinj : Function.Injective (fun n : ℕ ↦ (⟨v, selfLoopPath e n⟩ : OutPath V v)) := by
    intro a b hab
    have h := congrArg (fun p : OutPath V v ↦ p.path.length) hab
    simpa [length_selfLoopPath] using h
  exact (Infinite.of_injective _ hinj).not_finite hfin

/-- The one-vertex Jordan loop quiver `TauCeti.Quiver.OneLoop` is left Noetherian. -/
theorem isLeftNoetherian_oneLoop : IsLeftNoetherian TauCeti.Quiver.OneLoop :=
  isLeftNoetherian_of_finite_of_unique_star inferInstance (fun _ _ ↦ inferInstance) fun v ↦ by
    cases v
    exact
      { default := ⟨.vertex, TauCeti.Quiver.OneLoop.loop⟩
        uniq := fun ⟨w, e⟩ ↦ by cases w; cases e; rfl }

/-- The one-vertex Jordan loop quiver `TauCeti.Quiver.OneLoop` is right Noetherian. -/
theorem isRightNoetherian_oneLoop : IsRightNoetherian TauCeti.Quiver.OneLoop :=
  isRightNoetherian_iff_isLeftNoetherian_op.mpr <|
    isLeftNoetherian_of_finite_of_unique_star
      (Finite.of_equiv _ equivToOpposite)
      (fun a b ↦ @Finite.of_subsingleton (a ⟶ b)
        ⟨fun e₁ e₂ ↦ by cases e₁; cases e₂; rfl⟩)
      fun v ↦ by
        rcases v with ⟨⟨⟩⟩
        exact
          { default := ⟨op .vertex, @_root_.Quiver.Hom.op TauCeti.Quiver.OneLoop _ .vertex .vertex
              TauCeti.Quiver.OneLoop.loop⟩
            uniq := fun ⟨w, e⟩ ↦ by
              rcases w with ⟨⟨⟩⟩
              obtain rfl : e = @_root_.Quiver.Hom.op TauCeti.Quiver.OneLoop _ .vertex .vertex
                  TauCeti.Quiver.OneLoop.loop := rfl
              rfl }

/-- `TauCeti.Quiver.OneLoop` is not left finite. -/
theorem not_isLeftFinite_oneLoop : ¬ IsLeftFinite TauCeti.Quiver.OneLoop :=
  not_isLeftFinite_of_selfLoop .vertex TauCeti.Quiver.OneLoop.loop

/-- `TauCeti.Quiver.OneLoop` is not right finite. -/
theorem not_isRightFinite_oneLoop : ¬ IsRightFinite TauCeti.Quiver.OneLoop := by
  rw [isRightFinite_iff_isLeftFinite_op]
  exact not_isLeftFinite_of_selfLoop (op .vertex)
    (@_root_.Quiver.Hom.op TauCeti.Quiver.OneLoop _ .vertex .vertex TauCeti.Quiver.OneLoop.loop)

/-- `Quiver.DisjointTwoLoopsQuiver` (`[Nontrivial]`) is left Noetherian. -/
theorem isLeftNoetherian_disjointTwoLoopsQuiver : IsLeftNoetherian DisjointTwoLoopsQuiver :=
  isLeftNoetherian_of_finite_of_unique_star inferInstance (fun _ _ ↦ inferInstance) fun v ↦
    { default := ⟨v, ⟨rfl⟩⟩
      uniq := fun ⟨w, ⟨hw⟩⟩ ↦ by cases hw; rfl }

/-- `Quiver.DisjointTwoLoopsQuiver` (`[Nontrivial]`) is right Noetherian. -/
theorem isRightNoetherian_disjointTwoLoopsQuiver : IsRightNoetherian DisjointTwoLoopsQuiver :=
  isRightNoetherian_iff_isLeftNoetherian_op.mpr <|
    isLeftNoetherian_of_finite_of_unique_star
      (Finite.of_equiv _ equivToOpposite)
      (fun a b ↦ @Finite.of_subsingleton (a ⟶ b) ⟨fun e₁ e₂ ↦ by
        rcases e₁ with ⟨⟨_⟩⟩; rcases e₂ with ⟨⟨_⟩⟩; rfl⟩)
      fun v ↦ by
        rcases v with ⟨v⟩
        exact
          { default := ⟨op v, @_root_.Quiver.Hom.op DisjointTwoLoopsQuiver _ v v ⟨rfl⟩⟩
            uniq := fun ⟨w, e⟩ ↦ by
              rcases w with ⟨w⟩
              rcases e with ⟨⟨h⟩⟩; dsimp at h; subst h; rfl }

/-- `Quiver.DisjointTwoLoopsQuiver` is not left finite. -/
theorem not_isLeftFinite_disjointTwoLoopsQuiver : ¬ IsLeftFinite DisjointTwoLoopsQuiver :=
  not_isLeftFinite_of_selfLoop (false : DisjointTwoLoopsQuiver) ⟨rfl⟩

/-- `Quiver.DisjointTwoLoopsQuiver` is not right finite. -/
theorem not_isRightFinite_disjointTwoLoopsQuiver : ¬ IsRightFinite DisjointTwoLoopsQuiver := by
  rw [isRightFinite_iff_isLeftFinite_op]
  let v : DisjointTwoLoopsQuiver := false
  exact not_isLeftFinite_of_selfLoop (op v)
    (@_root_.Quiver.Hom.op DisjointTwoLoopsQuiver _ v v ⟨rfl⟩)

/-- `PaperLib.Quiver.TwoLoopQuiver` fails to be left Noetherian. -/
theorem not_isLeftNoetherian_twoLoopQuiver : ¬ IsLeftNoetherian TwoLoopQuiver :=
  not_isLeftNoetherian_of_cycle_two_star
    ⟨@_root_.Quiver.Hom.toPath TwoLoopQuiver _ .vertex .vertex true, by simp⟩
    (s₁ := ⟨.vertex, (false : TwoLoopQuiver.vertex ⟶ .vertex)⟩) (s₂ := ⟨.vertex, true⟩)
    fun he ↦ Bool.false_ne_true (eq_of_heq (Sigma.mk.inj he).2)

/-- `PaperLib.Quiver.TwoLoopQuiver` fails to be right Noetherian. -/
theorem not_isRightNoetherian_twoLoopQuiver : ¬ IsRightNoetherian TwoLoopQuiver := by
  rw [isRightNoetherian_iff_isLeftNoetherian_op]
  let _ : Finite TwoLoopQuiverᵒᵖ := Finite.of_equiv _ equivToOpposite
  let v : TwoLoopQuiverᵒᵖ := op .vertex
  let ef : v ⟶ v := @_root_.Quiver.Hom.op TwoLoopQuiver _ .vertex .vertex false
  let et : v ⟶ v := @_root_.Quiver.Hom.op TwoLoopQuiver _ .vertex .vertex true
  exact not_isLeftNoetherian_of_cycle_two_star
    ⟨@_root_.Quiver.Hom.toPath TwoLoopQuiverᵒᵖ _ v v et, by simp⟩
    (s₁ := ⟨v, ef⟩) (s₂ := ⟨v, et⟩)
    fun he ↦ Bool.false_ne_true (congrArg _root_.Quiver.Hom.unop (eq_of_heq (Sigma.mk.inj he).2))

/-- `Quiver.CompleteTwoQuiver` (`[Nontrivial]`) fails to be left Noetherian. -/
theorem not_isLeftNoetherian_completeTwoQuiver : ¬ IsLeftNoetherian CompleteTwoQuiver :=
  let v : CompleteTwoQuiver := false
  let w : CompleteTwoQuiver := true
  not_isLeftNoetherian_of_cycle_two_star
    ⟨@_root_.Quiver.Hom.toPath CompleteTwoQuiver _ v v (), by simp⟩
    (s₁ := ⟨v, (() : v ⟶ v)⟩) (s₂ := ⟨w, (() : v ⟶ w)⟩)
    fun he ↦ Bool.false_ne_true (Sigma.mk.inj he).1

/-- `Quiver.CompleteTwoQuiver` (`[Nontrivial]`) fails to be right Noetherian. -/
theorem not_isRightNoetherian_completeTwoQuiver : ¬ IsRightNoetherian CompleteTwoQuiver := by
  rw [isRightNoetherian_iff_isLeftNoetherian_op]
  let _ : Finite CompleteTwoQuiverᵒᵖ := Finite.of_equiv _ equivToOpposite
  let v₀ : CompleteTwoQuiver := false
  let w₀ : CompleteTwoQuiver := true
  let v : CompleteTwoQuiverᵒᵖ := op v₀
  let w : CompleteTwoQuiverᵒᵖ := op w₀
  let evv : v ⟶ v := @_root_.Quiver.Hom.op CompleteTwoQuiver _ v₀ v₀ ()
  let evw : v ⟶ w := @_root_.Quiver.Hom.op CompleteTwoQuiver _ w₀ v₀ ()
  exact not_isLeftNoetherian_of_cycle_two_star
    ⟨@_root_.Quiver.Hom.toPath CompleteTwoQuiverᵒᵖ _ v v evv, by simp⟩
    (s₁ := ⟨v, evv⟩) (s₂ := ⟨w, evw⟩)
    fun he ↦ Bool.false_ne_true (congrArg Opposite.unop (Sigma.mk.inj he).1)

/-- `Quiver.NatRay` (`[Nontrivial]`, `[Infinite]`) is left Noetherian. -/
theorem isLeftNoetherian_natRay : IsLeftNoetherian NatRay := fun x ↦ by
  rw [isNoetherianPoset_outPath_iff_finite_star_and_branching]
  refine ⟨fun p ↦
    @Finite.of_subsingleton _ (@Unique.instSubsingleton _ (NatRay.uniqueStar p.target)), ?_⟩
  have hsub : {p : OutPath NatRay x | Nontrivial (Star p.target)} = ∅ := by
    ext p; refine ⟨fun hp ↦ ?_, False.elim⟩
    exact (not_nontrivial_iff_subsingleton.mpr
      (@Unique.instSubsingleton _ (NatRay.uniqueStar p.target))) hp
  rw [hsub]; exact Set.finite_empty

private lemma natRay_path_unique : ∀ {a b : NatRay} (p₁ p₂ : Path a b), p₁ = p₂ := by
  intro a b p₁
  induction p₁ with
  | nil =>
    intro p₂
    have h0 : p₂.length = 0 := by have := NatRay.val_eq_add_length p₂; omega
    exact (p₂.eq_nil_of_length_zero h0).symm
  | @cons y _ q₁ e₁ ih =>
    intro p₂
    cases p₂ with
    | nil =>
      have := NatRay.val_eq_add_length q₁
      rcases e₁ with ⟨he₁⟩
      omega
    | @cons y' _ q₂ e₂ =>
      rcases e₁ with ⟨he₁⟩; rcases e₂ with ⟨he₂⟩
      have hy : y = y' := NatRay.ext (by omega)
      subst hy; obtain rfl := ih q₂; rfl

/-- `Quiver.NatRay` is right finite (every incoming path poset `InPath NatRay x` is finite). -/
theorem isRightFinite_natRay : IsRightFinite NatRay := fun x ↦ by
  let f : InPath NatRay x → Fin (x.val + 1) := fun p ↦
    ⟨p.source.val, Nat.lt_succ_of_le (by have := NatRay.val_eq_add_length p.path; omega)⟩
  refine Finite.of_injective f fun p₁ p₂ hp ↦ ?_
  have hs : p₁.source = p₂.source := NatRay.ext (congrArg Fin.val hp)
  rcases p₁ with ⟨s₁, q₁⟩; rcases p₂ with ⟨s₂, q₂⟩
  dsimp at hs; subst hs; rw [natRay_path_unique q₁ q₂]

/-- `Quiver.NatRay` is right Noetherian. -/
theorem isRightNoetherian_natRay : IsRightNoetherian NatRay :=
  isRightFinite_natRay.isRightNoetherian

/-- `Quiver.NatRay` is not left finite (`OutPath NatRay ⟨0⟩` is infinite). -/
theorem not_isLeftFinite_natRay : ¬ IsLeftFinite NatRay := fun h ↦ by
  have hfin : Finite (OutPath NatRay ⟨0⟩) := h ⟨0⟩
  let f : ℕ → OutPath NatRay ⟨0⟩ := fun n ↦ ⟨⟨0 + n⟩, NatRay.pathAdd 0 n⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg (fun p : OutPath NatRay ⟨0⟩ ↦ p.target.val) hab
    simpa [f] using h
  exact (Infinite.of_injective f hinj).not_finite hfin

private lemma inFanQuiver_path_hub_eq {a : InFanQuiver} (p : Path InFanQuiver.hub a) :
    a = InFanQuiver.hub ∧ HEq p (Path.nil : Path InFanQuiver.hub InFanQuiver.hub) := by
  induction p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | @cons _ _ _ e ih =>
    obtain ⟨rfl, _⟩ := ih
    exact PEmpty.elim e

private lemma inFanQuiver_path_leaf_cases (n : ℕ) {a : InFanQuiver}
    (p : Path (InFanQuiver.leaf n) a) :
    (a = InFanQuiver.leaf n ∧
      HEq p (Path.nil : Path (InFanQuiver.leaf n) (InFanQuiver.leaf n))) ∨
      (a = InFanQuiver.hub ∧
        HEq p (@_root_.Quiver.Hom.toPath InFanQuiver _ (InFanQuiver.leaf n) InFanQuiver.hub
          (InFanQuiver.arrow n))) := by
  induction p with
  | nil => exact Or.inl ⟨rfl, HEq.rfl⟩
  | @cons _ z _ e ih =>
    rcases ih with ⟨rfl, hq⟩ | ⟨rfl, _⟩
    · obtain rfl := eq_of_heq hq
      rcases InFanQuiver.eq_hub_or_exists_leaf z with rfl | ⟨m, rfl⟩
      · obtain rfl : e = InFanQuiver.arrow n := rfl
        exact Or.inr ⟨rfl, HEq.rfl⟩
      · exact PEmpty.elim e
    · exact PEmpty.elim e

/-- `PaperLib.Quiver.InFanQuiver` (`[Nontrivial]`, `[Infinite]`) is left finite. -/
theorem isLeftFinite_inFanQuiver : IsLeftFinite InFanQuiver := fun x ↦ by
  rcases InFanQuiver.eq_hub_or_exists_leaf x with rfl | ⟨n, rfl⟩
  · refine @Finite.of_subsingleton (OutPath InFanQuiver InFanQuiver.hub) ⟨fun p₁ p₂ ↦ ?_⟩
    obtain ⟨h₁, hp₁⟩ := inFanQuiver_path_hub_eq p₁.path
    obtain ⟨h₂, hp₂⟩ := inFanQuiver_path_hub_eq p₂.path
    exact OutPath.ext (h₁.trans h₂.symm) (hp₁.trans hp₂.symm)
  · let f : OutPath InFanQuiver (InFanQuiver.leaf n) → Bool := fun p ↦
      match (p.target : Option ℕ) with | none => false | some _ => true
    refine Finite.of_injective f fun p₁ p₂ hp ↦ ?_
    rcases inFanQuiver_path_leaf_cases n p₁.path with ⟨h₁, hp₁⟩ | ⟨h₁, hp₁⟩ <;>
      rcases inFanQuiver_path_leaf_cases n p₂.path with ⟨h₂, hp₂⟩ | ⟨h₂, hp₂⟩
    · exact OutPath.ext (h₁.trans h₂.symm) (hp₁.trans hp₂.symm)
    · exfalso; dsimp [f] at hp; rw [h₁, h₂] at hp; cases hp
    · exfalso; dsimp [f] at hp; rw [h₁, h₂] at hp; cases hp
    · exact OutPath.ext (h₁.trans h₂.symm) (hp₁.trans hp₂.symm)

/-- `PaperLib.Quiver.InFanQuiver` is left Noetherian. -/
theorem isLeftNoetherian_inFanQuiver : IsLeftNoetherian InFanQuiver :=
  isLeftFinite_inFanQuiver.isLeftNoetherian

/-- `PaperLib.Quiver.InFanQuiver` fails to be right Noetherian. -/
theorem not_isRightNoetherian_inFanQuiver : ¬ IsRightNoetherian InFanQuiver := by
  rw [isRightNoetherian_iff_isLeftNoetherian_op]
  intro h
  have hstar : Finite (Star (op InFanQuiver.hub)) :=
    (isNoetherianPoset_outPath_iff_finite_star_and_branching.mp (h (op InFanQuiver.hub))).1 ⊤
  let f : ℕ → Star (op InFanQuiver.hub) := fun n ↦
    ⟨op (InFanQuiver.leaf n),
      @_root_.Quiver.Hom.op InFanQuiver _ (InFanQuiver.leaf n) InFanQuiver.hub
        (InFanQuiver.arrow n)⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg (fun s : Star (op InFanQuiver.hub) ↦ (s.1.unop : Option ℕ)) hab
    exact Option.some.inj h
  exact (Infinite.of_injective f hinj).not_finite hstar

/-- `PaperLib.Quiver.InFanQuiver` fails to be right finite. -/
theorem not_isRightFinite_inFanQuiver : ¬ IsRightFinite InFanQuiver :=
  fun h ↦ not_isRightNoetherian_inFanQuiver h.isRightNoetherian

end SeparatingWitnesses

end Quiver

end PaperLib
