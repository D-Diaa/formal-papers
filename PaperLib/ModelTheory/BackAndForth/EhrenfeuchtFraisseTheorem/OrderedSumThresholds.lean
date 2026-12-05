module

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisseTheorem.EhrenfeuchtFraisseGame
public import PaperLib.ModelTheory.LinearOrder.StrictOrder

import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.Tactic.FinCases

/-!
# Feferman–Vaught Ordered-Sum EF Composition and Finite Linear-Order Thresholds

This module develops lexicographic ordered sums `OrderedSum` in `Language.strictOrder`,
Feferman–Vaught ordered-sum composition for `k`-round Ehrenfeucht–Fraïssé games and rank-`k`
elementary equivalence (`orderedSum_efDuplicatorWins`, `orderedSum_rankKElemEquiv`), the exact
`finOrderThreshold k = 2 ^ k - 1` classification of finite strict and non-strict linear orders
(`fin_strictOrder_efDuplicatorWins_iff`, `fin_strictOrder_rankKElemEquiv_iff`,
`fin_order_rankKElemEquiv_iff`), and first-order non-definability of even cardinality
(`not_firstOrder_definable_evenCardinality`), all proved under standard Lean axioms.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace PaperLib.ModelTheory.HintikkaEFPreservation

public section

universe w w' w'' w₃

/-! ### Lexicographic ordered-sum EF composition -/

/-- Lexicographic ordered sum on `DisjointSum M₁ M₂` for `Language.strictOrder`. -/
@[ext]
structure OrderedSum (M₁ : Type w) (M₂ : Type w') : Type (max w w') where
  /-- Underlying point in `DisjointSum M₁ M₂`. -/
  toDisjoint : DisjointSum M₁ M₂

namespace OrderedSum

/-- Left injection into `OrderedSum M₁ M₂`. -/
@[expose] def inl {M₁ : Type w} {M₂ : Type w'} (x : M₁) : OrderedSum M₁ M₂ := ⟨.inl x⟩

/-- Right injection into `OrderedSum M₁ M₂`. -/
@[expose] def inr {M₁ : Type w} {M₂ : Type w'} (y : M₂) : OrderedSum M₁ M₂ := ⟨.inr y⟩

@[simp] theorem toDisjoint_inl {M₁ : Type w} {M₂ : Type w'} (x : M₁) :
    (inl x : OrderedSum M₁ M₂).toDisjoint = .inl x := rfl

@[simp] theorem toDisjoint_inr {M₁ : Type w} {M₂ : Type w'} (y : M₂) :
    (inr y : OrderedSum M₁ M₂).toDisjoint = .inr y := rfl

theorem inl_injective {M₁ : Type w} {M₂ : Type w'} :
    Function.Injective (inl : M₁ → OrderedSum M₁ M₂) := fun _ _ h ↦
  DisjointSum.inl_injective (congrArg toDisjoint h)

theorem inr_injective {M₁ : Type w} {M₂ : Type w'} :
    Function.Injective (inr : M₂ → OrderedSum M₁ M₂) := fun _ _ h ↦
  DisjointSum.inr_injective (congrArg toDisjoint h)

@[simp] theorem inl_ne_inr {M₁ : Type w} {M₂ : Type w'} (x : M₁) (y : M₂) :
    (inl x : OrderedSum M₁ M₂) ≠ inr y := fun h ↦
  DisjointSum.inl_ne_inr x y (congrArg toDisjoint h)

@[simp] theorem inr_ne_inl {M₁ : Type w} {M₂ : Type w'} (y : M₂) (x : M₁) :
    (inr y : OrderedSum M₁ M₂) ≠ inl x := fun h ↦
  DisjointSum.inr_ne_inl y x (congrArg toDisjoint h)

/-- Canonical `Language.strictOrder`-structure on `OrderedSum M₁ M₂` placing every element of `M₁`
strictly below every element of `M₂`. -/
instance instStructureStrictOrder {M₁ : Type w} {M₂ : Type w'}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂] :
    Language.strictOrder.Structure (OrderedSum M₁ M₂) where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => match (x 0).toDisjoint, (x 1).toDisjoint with
      | .inl a₁, .inl a₂ =>
        Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt ![a₁, a₂]
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False
      | .inr b₁, .inr b₂ =>
        Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt ![b₁, b₂]

end OrderedSum

@[simp] theorem orderedSum_relMap_inl_inl {M₁ : Type w} {M₂ : Type w'}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂] (a₁ a₂ : M₁) :
    Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
        ![(OrderedSum.inl a₁ : OrderedSum M₁ M₂), OrderedSum.inl a₂] ↔
      Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt ![a₁, a₂] := Iff.rfl

@[simp] theorem orderedSum_relMap_inl_inr {M₁ : Type w} {M₂ : Type w'}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂] (a : M₁) (b : M₂) :
    Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
      ![(OrderedSum.inl a : OrderedSum M₁ M₂), OrderedSum.inr b] := trivial

@[simp] theorem orderedSum_relMap_inr_inl {M₁ : Type w} {M₂ : Type w'}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂] (b : M₂) (a : M₁) :
    ¬ Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
      ![(OrderedSum.inr b : OrderedSum M₁ M₂), OrderedSum.inl a] := id

@[simp] theorem orderedSum_relMap_inr_inr {M₁ : Type w} {M₂ : Type w'}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂] (b₁ b₂ : M₂) :
    Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
        ![(OrderedSum.inr b₁ : OrderedSum M₁ M₂), OrderedSum.inr b₂] ↔
      Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt ![b₁, b₂] := Iff.rfl

private def orderedSumDom {M₁ : Type w} {M₂ : Type w'} (d₁ : Set M₁) (d₂ : Set M₂) :
    Set (OrderedSum M₁ M₂) :=
  { x | match x.toDisjoint with | .inl u => u ∈ d₁ | .inr v => v ∈ d₂ }

private theorem orderedSumDom_finite {M₁ : Type w} {M₂ : Type w'} {d₁ : Set M₁} {d₂ : Set M₂}
    (h₁ : d₁.Finite) (h₂ : d₂.Finite) : (orderedSumDom d₁ d₂).Finite := by
  have heq : orderedSumDom d₁ d₂ = OrderedSum.inl '' d₁ ∪ OrderedSum.inr '' d₂ := by
    ext ⟨u | v⟩ <;> simp [orderedSumDom, OrderedSum.inl, OrderedSum.inr]
  rw [heq]; exact (h₁.image _).union (h₂.image _)

private def orderedSumEquiv {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    {d₁ : Set M₁} {c₁ : Set N₁} {d₂ : Set M₂} {c₂ : Set N₂} (e₁ : d₁ ≃ c₁) (e₂ : d₂ ≃ c₂) :
    ↥(orderedSumDom d₁ d₂) ≃ ↥(orderedSumDom c₁ c₂) where
  toFun | ⟨⟨.inl u⟩, hu⟩ => ⟨OrderedSum.inl (e₁ ⟨u, hu⟩ : N₁), (e₁ ⟨u, hu⟩).2⟩
        | ⟨⟨.inr v⟩, hv⟩ => ⟨OrderedSum.inr (e₂ ⟨v, hv⟩ : N₂), (e₂ ⟨v, hv⟩).2⟩
  invFun | ⟨⟨.inl u⟩, hu⟩ => ⟨OrderedSum.inl (e₁.symm ⟨u, hu⟩ : M₁), (e₁.symm ⟨u, hu⟩).2⟩
         | ⟨⟨.inr v⟩, hv⟩ => ⟨OrderedSum.inr (e₂.symm ⟨v, hv⟩ : M₂), (e₂.symm ⟨v, hv⟩).2⟩
  left_inv := fun | ⟨⟨.inl _⟩, _⟩ => by simp [OrderedSum.inl]
                  | ⟨⟨.inr _⟩, _⟩ => by simp [OrderedSum.inr]
  right_inv := fun | ⟨⟨.inl _⟩, _⟩ => by simp [OrderedSum.inl]
                   | ⟨⟨.inr _⟩, _⟩ => by simp [OrderedSum.inr]

private lemma orderedSum_map_rel_pair {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂]
    [Language.strictOrder.Structure N₁] [Language.strictOrder.Structure N₂]
    (f₁ : FinitePartialIso Language.strictOrder M₁ N₁)
    (f₂ : FinitePartialIso Language.strictOrder M₂ N₂)
    (x₀ x₁ : orderedSumDom f₁.dom f₂.dom) :
    Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
        ![(x₀ : OrderedSum M₁ M₂), (x₁ : OrderedSum M₁ M₂)] ↔
      Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
        ![(orderedSumEquiv f₁.toEquiv f₂.toEquiv x₀ : OrderedSum N₁ N₂),
          (orderedSumEquiv f₁.toEquiv f₂.toEquiv x₁ : OrderedSum N₁ N₂)] := by
  rcases x₀ with ⟨⟨u₀ | v₀⟩, h0⟩ <;> rcases x₁ with ⟨⟨u₁ | v₁⟩, h1⟩
  · change Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt ![u₀, u₁] ↔
      Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
        ![(f₁.toEquiv ⟨u₀, h0⟩ : N₁), (f₁.toEquiv ⟨u₁, h1⟩ : N₁)]
    convert f₁.map_rel StrictOrderRel.lt ![⟨u₀, h0⟩, ⟨u₁, h1⟩] ![.var 0, .var 1] using 2 <;>
      ext i <;> fin_cases i <;> rfl
  · exact iff_of_true trivial trivial
  · exact iff_of_false id id
  · change Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt ![v₀, v₁] ↔
      Structure.RelMap (L := Language.strictOrder) StrictOrderRel.lt
        ![(f₂.toEquiv ⟨v₀, h0⟩ : N₂), (f₂.toEquiv ⟨v₁, h1⟩ : N₂)]
    convert f₂.map_rel StrictOrderRel.lt ![⟨v₀, h0⟩, ⟨v₁, h1⟩] ![.var 0, .var 1] using 2 <;>
      ext i <;> fin_cases i <;> rfl

/-- Lexicographic sum of two finite partial `Language.strictOrder`-isomorphisms. -/
def FinitePartialIso.orderedSum {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂]
    [Language.strictOrder.Structure N₁] [Language.strictOrder.Structure N₂]
    (f₁ : FinitePartialIso Language.strictOrder M₁ N₁)
    (f₂ : FinitePartialIso Language.strictOrder M₂ N₂) :
    FinitePartialIso Language.strictOrder (OrderedSum M₁ M₂) (OrderedSum N₁ N₂) where
  dom := orderedSumDom f₁.dom f₂.dom
  cod := orderedSumDom f₁.cod f₂.cod
  dom_finite := orderedSumDom_finite f₁.dom_finite f₂.dom_finite
  toEquiv := orderedSumEquiv f₁.toEquiv f₂.toEquiv
  map_term_eq {n} a t₁ t₂ := by
    obtain ⟨i, rfl⟩ := relTerm_var_eq (L := Language.strictOrder) t₁
    obtain ⟨j, rfl⟩ := relTerm_var_eq (L := Language.strictOrder) t₂
    simp only [Term.realize_var]
    exact ⟨fun h ↦ congrArg Subtype.val
      (congrArg (orderedSumEquiv f₁.toEquiv f₂.toEquiv) (Subtype.ext h)),
      fun h ↦ congrArg Subtype.val
        ((orderedSumEquiv f₁.toEquiv f₂.toEquiv).injective (Subtype.ext h))⟩
  map_rel {n l} R a ts := by
    cases l with | zero => exact isEmptyElim R | succ l =>
      obtain ⟨hl, hR⟩ := Language.strictOrder.rel_eq_ltSymb R
      have hln : l = 1 := by omega
      subst hln; cases hR
      obtain ⟨i₀, hi₀⟩ := relTerm_var_eq (L := Language.strictOrder) (ts 0)
      obtain ⟨i₁, hi₁⟩ := relTerm_var_eq (L := Language.strictOrder) (ts 1)
      have hts : ts = ![Term.var i₀, Term.var i₁] := by ext k; fin_cases k <;> assumption
      subst hts
      have hL : (fun i : Fin 2 ↦ Term.realize (fun j ↦ (a j : OrderedSum M₁ M₂))
            ((![(Term.var i₀ : Language.strictOrder.Term _), Term.var i₁] : Fin 2 → _) i)) =
          ![(a i₀ : OrderedSum M₁ M₂), (a i₁ : OrderedSum M₁ M₂)] := by
        ext i; fin_cases i <;> rfl
      have hR : (fun i : Fin 2 ↦ Term.realize (fun j ↦
            (orderedSumEquiv f₁.toEquiv f₂.toEquiv (a j) : OrderedSum N₁ N₂))
            ((![(Term.var i₀ : Language.strictOrder.Term _), Term.var i₁] : Fin 2 → _) i)) =
          ![(orderedSumEquiv f₁.toEquiv f₂.toEquiv (a i₀) : OrderedSum N₁ N₂),
            (orderedSumEquiv f₁.toEquiv f₂.toEquiv (a i₁) : OrderedSum N₁ N₂)] := by
        ext i; fin_cases i <;> rfl
      change Structure.RelMap (L := Language.strictOrder) (StrictOrderRel.lt :
          Language.strictOrder.Relations 2) _ ↔
        Structure.RelMap (L := Language.strictOrder) (StrictOrderRel.lt :
          Language.strictOrder.Relations 2) _
      rw [hL, hR]
      exact orderedSum_map_rel_pair f₁ f₂ (a i₀) (a i₁)

private theorem orderedSum_le_orderedSum {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂]
    [Language.strictOrder.Structure N₁] [Language.strictOrder.Structure N₂]
    {f₁ g₁ : FinitePartialIso Language.strictOrder M₁ N₁}
    {f₂ g₂ : FinitePartialIso Language.strictOrder M₂ N₂}
    (h₁ : f₁ ≤ g₁) (h₂ : f₂ ≤ g₂) :
    FinitePartialIso.orderedSum f₁ f₂ ≤ FinitePartialIso.orderedSum g₁ g₂ := by
  refine ⟨fun | ⟨.inl _⟩, hx => h₁.1 hx | ⟨.inr _⟩, hx => h₂.1 hx, fun x ↦ ?_⟩
  rcases x with ⟨⟨u | v⟩, hx⟩
  · exact congrArg OrderedSum.inl (FinitePartialIso.toEquiv_apply_of_le h₁ hx).symm
  · exact congrArg OrderedSum.inr (FinitePartialIso.toEquiv_apply_of_le h₂ hx).symm

/-- **Feferman–Vaught ordered-sum composition for EF games**: if Duplicator wins `k` rounds
between `M₁, N₁` and between `M₂, N₂` in `Language.strictOrder`, then Duplicator wins `k` rounds
between `OrderedSum M₁ M₂` and `OrderedSum N₁ N₂`. -/
theorem orderedSum_efDuplicatorWins {k : ℕ}
    {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂]
    [Language.strictOrder.Structure N₁] [Language.strictOrder.Structure N₂]
    (h₁ : EFDuplicatorWins Language.strictOrder k M₁ N₁)
    (h₂ : EFDuplicatorWins Language.strictOrder k M₂ N₂) :
    EFDuplicatorWins Language.strictOrder k (OrderedSum M₁ M₂) (OrderedSum N₁ N₂) :=
  efDuplicatorWins_prod FinitePartialIso.orderedSum orderedSum_le_orderedSum
    (fun _ _ ⟨x⟩ ↦ match x with
      | .inl u => Or.inl ⟨u, fun _ hu ↦ hu⟩ | .inr v => Or.inr ⟨v, fun _ hv ↦ hv⟩)
    (fun _ _ ⟨y⟩ ↦ match y with
      | .inl u => Or.inl ⟨u, fun _ hu ↦ hu⟩ | .inr v => Or.inr ⟨v, fun _ hv ↦ hv⟩) h₁ h₂

/-- **Feferman–Vaught ordered-sum composition for rank-`k` elementary equivalence** in
`Language.strictOrder`. -/
theorem orderedSum_rankKElemEquiv {k : ℕ}
    {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [Language.strictOrder.Structure M₁] [Language.strictOrder.Structure M₂]
    [Language.strictOrder.Structure N₁] [Language.strictOrder.Structure N₂]
    (h₁ : RankKElemEquiv Language.strictOrder k M₁ N₁)
    (h₂ : RankKElemEquiv Language.strictOrder k M₂ N₂) :
    RankKElemEquiv Language.strictOrder k (OrderedSum M₁ M₂) (OrderedSum N₁ N₂) :=
  ehrenfeuchtFraisse_iff_rankKElemEquiv.mp (orderedSum_efDuplicatorWins
    (ehrenfeuchtFraisse_iff_rankKElemEquiv.mpr h₁) (ehrenfeuchtFraisse_iff_rankKElemEquiv.mpr h₂))

/-! ### Finite linear-order `2 ^ k - 1` Ehrenfeucht–Fraïssé classification -/

/-- Threshold length `2 ^ k - 1` up to which finite linear orders are distinguished by
`k`-round Ehrenfeucht–Fraïssé games. -/
@[expose] def finOrderThreshold (k : ℕ) : ℕ := 2 ^ k - 1

/-- Definitional unfolding of `finOrderThreshold`. -/
theorem finOrderThreshold_def (k : ℕ) : finOrderThreshold k = 2 ^ k - 1 := rfl

@[simp] theorem finOrderThreshold_zero : finOrderThreshold 0 = 0 := rfl

@[simp] theorem finOrderThreshold_succ (k : ℕ) :
    finOrderThreshold (k + 1) = 2 * finOrderThreshold k + 1 := by
  simp only [finOrderThreshold]
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

private lemma strictOrderIso_lt_iff {M : Type w} {N : Type w'} [LT M] [LT N]
    [Language.strictOrder.Structure M] [Language.strictOrder.Structure N]
    [Language.strictOrder.StrictOrderedStructure M]
    [Language.strictOrder.StrictOrderedStructure N]
    (f : FinitePartialIso Language.strictOrder M N) (u v : f.dom) :
    (u : M) < (v : M) ↔ (f.toEquiv u : N) < (f.toEquiv v : N) := by
  have hm := f.map_rel (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) ![u, v]
    ![Term.var 0, Term.var 1]
  rw [(strictOrderedStructure_iff Language.strictOrder M).mp inferInstance,
    (strictOrderedStructure_iff Language.strictOrder N).mp inferInstance] at hm
  simpa only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hm

private lemma strictOrder_map_rel_of_lt {M : Type w} {N : Type w'} [LT M] [LT N]
    [Language.strictOrder.Structure M] [Language.strictOrder.Structure N]
    [Language.strictOrder.StrictOrderedStructure M]
    [Language.strictOrder.StrictOrderedStructure N]
    {d : Set M} {c : Set N} (e : d ≃ c)
    (hlt : ∀ u v : d, (u : M) < (v : M) ↔ (e u : N) < (e v : N))
    {n l : ℕ} (R : Language.strictOrder.Relations l) (a : Fin n → d)
    (ts : Fin l → Language.strictOrder.Term (Fin n)) :
    Structure.RelMap (L := Language.strictOrder) R
        (fun i ↦ (ts i).realize (fun j ↦ (a j : M))) ↔
      Structure.RelMap (L := Language.strictOrder) R
        (fun i ↦ (ts i).realize (fun j ↦ (e (a j) : N))) := by
  cases l with | zero => exact isEmptyElim R | succ l =>
    obtain ⟨hl, hR⟩ := Language.strictOrder.rel_eq_ltSymb R
    have hln : l = 1 := by omega
    subst hln; cases hR
    obtain ⟨i₀, hi₀⟩ := relTerm_var_eq (L := Language.strictOrder) (ts 0)
    obtain ⟨i₁, hi₁⟩ := relTerm_var_eq (L := Language.strictOrder) (ts 1)
    have hts : ts = ![Term.var i₀, Term.var i₁] := by ext k; fin_cases k <;> assumption
    subst hts
    change Structure.RelMap (L := Language.strictOrder) IsStrictOrdered.ltSymb _ ↔
      Structure.RelMap (L := Language.strictOrder) IsStrictOrdered.ltSymb _
    rw [(strictOrderedStructure_iff Language.strictOrder M).mp inferInstance,
      (strictOrderedStructure_iff Language.strictOrder N).mp inferInstance]
    simpa only [Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hlt (a i₀) (a i₁)

private noncomputable def extendStrictOrderIso {M : Type w} {N : Type w'}
    [LinearOrder M] [LinearOrder N]
    [Language.strictOrder.Structure M] [Language.strictOrder.Structure N]
    [Language.strictOrder.StrictOrderedStructure M]
    [Language.strictOrder.StrictOrderedStructure N]
    (f : FinitePartialIso Language.strictOrder M N)
    {x : M} {y : N} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hord : ∀ u : f.dom, (u : M) < x ↔ (f.toEquiv u : N) < y) :
    FinitePartialIso Language.strictOrder M N := by
  classical
  exact (
  let e : ↥(insert x f.dom) ≃ ↥(insert y f.cod) :=
    { toFun := fun u ↦ if hu : (u : M) ∈ f.dom then
          ⟨f.toEquiv ⟨u, hu⟩, Set.mem_insert_of_mem y (f.toEquiv ⟨u, hu⟩).2⟩
        else ⟨y, Set.mem_insert y f.cod⟩
      invFun := fun v ↦ if hv : (v : N) ∈ f.cod then
          ⟨f.toEquiv.symm ⟨v, hv⟩, Set.mem_insert_of_mem x (f.toEquiv.symm ⟨v, hv⟩).2⟩
        else ⟨x, Set.mem_insert x f.dom⟩
      left_inv := fun u ↦ by
        by_cases hu : (u : M) ∈ f.dom
        · dsimp only
          rw [dite_eq_left hu, dite_eq_left (f.toEquiv ⟨u, hu⟩).2]
          apply Subtype.ext; dsimp only
          have h1 := congrArg Subtype.val (f.toEquiv.symm_apply_apply ⟨u.1, hu⟩)
          simpa only [Subtype.eta] using h1
        · have hux : (u : M) = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
          dsimp only
          rw [dite_eq_right hu, dite_eq_right hy]
          exact Subtype.ext hux.symm
      right_inv := fun v ↦ by
        by_cases hv : (v : N) ∈ f.cod
        · dsimp only
          rw [dite_eq_left hv, dite_eq_left (f.toEquiv.symm ⟨v, hv⟩).2]
          apply Subtype.ext; dsimp only
          have h1 := congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨v.1, hv⟩)
          simpa only [Subtype.eta] using h1
        · have hvy : (v : N) = y := (Set.mem_insert_iff.mp v.2).resolve_right hv
          dsimp only
          rw [dite_eq_right hv, dite_eq_right hx]
          exact Subtype.ext hvy.symm }
  { dom := insert x f.dom, cod := insert y f.cod, dom_finite := f.dom_finite.insert x
    toEquiv := e
    map_term_eq {n} a t₁ t₂ := by
      obtain ⟨i, rfl⟩ := relTerm_var_eq (L := Language.strictOrder) t₁
      obtain ⟨j, rfl⟩ := relTerm_var_eq (L := Language.strictOrder) t₂
      simp only [Term.realize_var]
      exact ⟨fun h ↦ congrArg Subtype.val (congrArg e (Subtype.ext h)),
        fun h ↦ congrArg Subtype.val (e.injective (Subtype.ext h))⟩
    map_rel {n l} R a ts := by
      refine strictOrder_map_rel_of_lt e (fun u v ↦ ?_) R a ts
      by_cases hu : (u : M) ∈ f.dom <;> by_cases hv : (v : M) ∈ f.dom
      · dsimp only [e, Equiv.coe_fn_mk]
        rw [dite_eq_left hu, dite_eq_left hv]
        exact strictOrderIso_lt_iff f ⟨u, hu⟩ ⟨v, hv⟩
      · have hvx : (v : M) = x := (Set.mem_insert_iff.mp v.2).resolve_right hv
        dsimp only [e, Equiv.coe_fn_mk]
        rw [dite_eq_left hu, dite_eq_right hv]
        dsimp only
        rw [hvx]
        exact hord ⟨u, hu⟩
      · have hux : (u : M) = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
        dsimp only [e, Equiv.coe_fn_mk]
        rw [dite_eq_right hu, dite_eq_left hv]
        dsimp only
        rw [hux]
        have hne1 : x ≠ v := fun h ↦ hx (h ▸ hv)
        have hne2 : y ≠ (f.toEquiv ⟨v, hv⟩ : N) :=
          fun h ↦ hy (h ▸ (f.toEquiv ⟨v, hv⟩).2)
        have ho := hord ⟨v, hv⟩
        grind
      · have hux : (u : M) = x := (Set.mem_insert_iff.mp u.2).resolve_right hu
        have hvx : (v : M) = x := (Set.mem_insert_iff.mp v.2).resolve_right hv
        dsimp only [e, Equiv.coe_fn_mk]
        rw [dite_eq_right hu, dite_eq_right hv]
        dsimp only
        simp only [hux, hvx, lt_self_iff_false] })

private lemma extendStrictOrderIso_apply_mem {M : Type w} {N : Type w'}
    [LinearOrder M] [LinearOrder N]
    [Language.strictOrder.Structure M] [Language.strictOrder.Structure N]
    [Language.strictOrder.StrictOrderedStructure M]
    [Language.strictOrder.StrictOrderedStructure N]
    (f : FinitePartialIso Language.strictOrder M N)
    {x : M} {y : N} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hord : ∀ u : f.dom, (u : M) < x ↔ (f.toEquiv u : N) < y) (u : f.dom) :
    ((extendStrictOrderIso f hx hy hord).toEquiv
      ⟨u.1, Set.mem_insert_of_mem x u.2⟩ : N) = (f.toEquiv u : N) := by
  classical
  change ((dite ((u : M) ∈ f.dom)
    (fun hu ↦ ⟨f.toEquiv ⟨u, hu⟩, Set.mem_insert_of_mem y (f.toEquiv ⟨u, hu⟩).2⟩)
    (fun _ ↦ ⟨y, Set.mem_insert y f.cod⟩) : ↥(insert y f.cod)) : N) = (f.toEquiv u : N)
  rw [dite_eq_left u.2]

private lemma extendStrictOrderIso_apply_self {M : Type w} {N : Type w'}
    [LinearOrder M] [LinearOrder N]
    [Language.strictOrder.Structure M] [Language.strictOrder.Structure N]
    [Language.strictOrder.StrictOrderedStructure M]
    [Language.strictOrder.StrictOrderedStructure N]
    (f : FinitePartialIso Language.strictOrder M N)
    {x : M} {y : N} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hord : ∀ u : f.dom, (u : M) < x ↔ (f.toEquiv u : N) < y) :
    ((extendStrictOrderIso f hx hy hord).toEquiv ⟨x, Set.mem_insert x f.dom⟩ : N) = y := by
  classical
  change ((dite (x ∈ f.dom)
    (fun hu ↦ ⟨f.toEquiv ⟨x, hu⟩, Set.mem_insert_of_mem y (f.toEquiv ⟨x, hu⟩).2⟩)
    (fun _ ↦ ⟨y, Set.mem_insert y f.cod⟩) : ↥(insert y f.cod)) : N) = y
  rw [dite_eq_right hx]

private lemma extendStrictOrderIso_le {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]
    [Language.strictOrder.Structure M] [Language.strictOrder.Structure N]
    [Language.strictOrder.StrictOrderedStructure M]
    [Language.strictOrder.StrictOrderedStructure N]
    (f : FinitePartialIso Language.strictOrder M N)
    {x : M} {y : N} (hx : x ∉ f.dom) (hy : y ∉ f.cod)
    (hord : ∀ u : f.dom, (u : M) < x ↔ (f.toEquiv u : N) < y) :
    f ≤ extendStrictOrderIso f hx hy hord := by
  refine ⟨Set.subset_insert x f.dom, fun u ↦ ?_⟩
  exact (extendStrictOrderIso_apply_mem f hx hy hord u).symm

private noncomputable def extDom (m : ℕ) {n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) : Finset ℤ :=
  insert (-1 : ℤ) (insert (m : ℤ) (f.dom_finite.toFinset.image (fun u : Fin m ↦ (u.1 : ℤ))))

private lemma mem_extDom_iff {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)} {a : ℤ} :
    a ∈ extDom m f ↔ a = -1 ∨ a = (m : ℤ) ∨ ∃ u : Fin m, u ∈ f.dom ∧ (u.1 : ℤ) = a := by
  simp [extDom, eq_comm]

private lemma extDom_bounds {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)} {a : ℤ}
    (ha : a ∈ extDom m f) : -1 ≤ a ∧ a ≤ m := by
  rcases mem_extDom_iff.mp ha with rfl | rfl | ⟨u, _, rfl⟩ <;> omega

private noncomputable def mapExt {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) (a : ℤ) : ℤ := by
  classical
  exact if a = -1 then -1
    else if h : ∃ u : Fin m, u ∈ f.dom ∧ (u.1 : ℤ) = a then
      ((f.toEquiv ⟨h.choose, h.choose_spec.1⟩).1 : ℤ)
    else (n : ℤ)

private lemma mapExt_neg_one {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) : mapExt f (-1) = -1 := by
  rw [mapExt, ite_eq_left rfl]

private lemma mapExt_nat {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) :
    mapExt f (m : ℤ) = (n : ℤ) := by
  classical
  have h1 : (m : ℤ) ≠ -1 := by omega
  have h2 : ¬ ∃ u : Fin m, u ∈ f.dom ∧ (u.1 : ℤ) = (m : ℤ) := fun ⟨_u, _, _hu⟩ ↦ by omega
  rw [mapExt, ite_eq_right h1, dite_eq_right h2]

private lemma mapExt_val {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) {u : Fin m} (hu : u ∈ f.dom) :
    mapExt f (u.1 : ℤ) = ((f.toEquiv ⟨u, hu⟩).1 : ℤ) := by
  classical
  have h1 : (u.1 : ℤ) ≠ -1 := by omega
  have h2 : ∃ w : Fin m, w ∈ f.dom ∧ (w.1 : ℤ) = (u.1 : ℤ) := ⟨u, hu, rfl⟩
  rw [mapExt, ite_eq_right h1, dite_eq_left h2]
  have hw : (⟨h2.choose, h2.choose_spec.1⟩ : f.dom) = ⟨u, hu⟩ :=
    Subtype.ext (Fin.ext (Int.ofNat.inj h2.choose_spec.2))
  rw [hw]

private lemma mapExt_mem {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) {a : ℤ}
    (ha : a ∈ extDom m f) : mapExt f a ∈ extDom n f.symm := by
  rcases mem_extDom_iff.mp ha with rfl | rfl | ⟨u, hu, rfl⟩
  · rw [mapExt_neg_one]; exact mem_extDom_iff.mpr (Or.inl rfl)
  · rw [mapExt_nat]; exact mem_extDom_iff.mpr (Or.inr (Or.inl rfl))
  · rw [mapExt_val f hu]
    exact mem_extDom_iff.mpr (Or.inr (Or.inr ⟨f.toEquiv ⟨u, hu⟩,
      f.symm_dom.symm ▸ (f.toEquiv ⟨u, hu⟩).2, rfl⟩))

private lemma mapExt_symm {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) {a : ℤ}
    (ha : a ∈ extDom m f) : mapExt f.symm (mapExt f a) = a := by
  rcases mem_extDom_iff.mp ha with rfl | rfl | ⟨u, hu, rfl⟩
  · simp [mapExt_neg_one]
  · simp [mapExt_nat]
  · rw [mapExt_val f hu]
    have hv : (f.toEquiv ⟨u, hu⟩ : Fin n) ∈ f.symm.dom :=
      f.symm_dom.symm ▸ (f.toEquiv ⟨u, hu⟩).2
    rw [mapExt_val f.symm hv]
    have hval : (f.symm.toEquiv ⟨(f.toEquiv ⟨u, hu⟩ : Fin n), hv⟩ : Fin m) = u := by simp
    exact congrArg (fun x : Fin m ↦ (x.1 : ℤ)) hval

private lemma mapExt_lt_of_lt {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) {a b : ℤ}
    (ha : a ∈ extDom m f) (hb : b ∈ extDom m f) (hab : a < b) : mapExt f a < mapExt f b := by
  rcases mem_extDom_iff.mp ha with rfl | rfl | ⟨u, hu, rfl⟩ <;>
    rcases mem_extDom_iff.mp hb with rfl | rfl | ⟨v, hv, rfl⟩
  · omega
  · simp [mapExt_neg_one, mapExt_nat]; omega
  · simp [mapExt_neg_one, mapExt_val f hv]; omega
  · omega
  · omega
  · omega
  · omega
  · simp only [mapExt_val f hu, mapExt_nat]
    exact Int.ofNat_lt.mpr (f.toEquiv ⟨u, hu⟩ : Fin n).2
  · simp only [mapExt_val f hu, mapExt_val f hv]
    exact Int.ofNat_lt.mpr ((strictOrderIso_lt_iff f ⟨u, hu⟩ ⟨v, hv⟩).mp
      (Fin.lt_def.mpr (Int.ofNat_lt.mp hab)))

private lemma mapExt_lt_iff {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) {a b : ℤ}
    (ha : a ∈ extDom m f) (hb : b ∈ extDom m f) : a < b ↔ mapExt f a < mapExt f b :=
  ⟨mapExt_lt_of_lt f ha hb, fun h ↦ by
    have h' := mapExt_lt_of_lt f.symm (mapExt_mem f ha) (mapExt_mem f hb) h
    rwa [mapExt_symm f ha, mapExt_symm f hb] at h'⟩

private lemma mapExt_of_le {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    {f g : FinitePartialIso Language.strictOrder (Fin m) (Fin n)} (h : f ≤ g) {a : ℤ}
    (ha : a ∈ extDom m f) : a ∈ extDom m g ∧ mapExt g a = mapExt f a := by
  rcases mem_extDom_iff.mp ha with rfl | rfl | ⟨u, hu, rfl⟩
  · exact ⟨mem_extDom_iff.mpr (Or.inl rfl), by simp [mapExt_neg_one]⟩
  · exact ⟨mem_extDom_iff.mpr (Or.inr (Or.inl rfl)), by simp [mapExt_nat]⟩
  · have hg := h.1 hu
    refine ⟨mem_extDom_iff.mpr (Or.inr (Or.inr ⟨u, hg, rfl⟩)), ?_⟩
    rw [mapExt_val g hg, mapExt_val f hu]
    exact congrArg (fun x : Fin n ↦ (x.1 : ℤ)) (FinitePartialIso.toEquiv_apply_of_le h hu)

private def gapLen (a b : ℤ) : ℕ := (b - a - 1).toNat

private def IsAdjGap (m : ℕ) {n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) (a b : ℤ) : Prop :=
  a ∈ extDom m f ∧ b ∈ extDom m f ∧ a < b ∧ ∀ z ∈ extDom m f, ¬ (a < z ∧ z < b)

private lemma isAdjGap_symm {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)} {a b : ℤ}
    (h : IsAdjGap m f a b) : IsAdjGap n f.symm (mapExt f a) (mapExt f b) := by
  refine ⟨mapExt_mem f h.1, mapExt_mem f h.2.1, (mapExt_lt_iff f h.1 h.2.1).mp h.2.2.1, ?_⟩
  intro w hw ⟨hw1, hw2⟩
  have hwm : mapExt f.symm w ∈ extDom m f := by simpa using mapExt_mem f.symm hw
  have h1 := (mapExt_lt_iff f.symm (mapExt_mem f h.1) hw).mp hw1
  have h2 := (mapExt_lt_iff f.symm hw (mapExt_mem f h.2.1)).mp hw2
  rw [mapExt_symm f h.1] at h1; rw [mapExt_symm f h.2.1] at h2
  exact h.2.2.2 (mapExt f.symm w) hwm ⟨h1, h2⟩

private lemma exists_adjGap_of_notMem {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)} {x : Fin m} (hx : x ∉ f.dom) :
    ∃ a b : ℤ, IsAdjGap m f a b ∧ a < (x.1 : ℤ) ∧ (x.1 : ℤ) < b := by
  let L := (extDom m f).filter (· < (x.1 : ℤ))
  let R := (extDom m f).filter ((x.1 : ℤ) < ·)
  have hLne : L.Nonempty := ⟨-1, Finset.mem_filter.mpr ⟨mem_extDom_iff.mpr (Or.inl rfl), by omega⟩⟩
  have hRne : R.Nonempty :=
    ⟨(m : ℤ), Finset.mem_filter.mpr ⟨mem_extDom_iff.mpr (Or.inr (Or.inl rfl)), by omega⟩⟩
  let a := L.max' hLne; let b := R.min' hRne
  have ha := Finset.mem_filter.mp (L.max'_mem hLne)
  have hb := Finset.mem_filter.mp (R.min'_mem hRne)
  refine ⟨a, b, ⟨ha.1, hb.1, ha.2.trans hb.2, fun z hz ⟨hza, hzb⟩ ↦ ?_⟩, ha.2, hb.2⟩
  have hzx : z ≠ (x.1 : ℤ) := by
    rintro rfl
    rcases mem_extDom_iff.mp hz with h | h | ⟨u, hu, hu'⟩
    · omega
    · omega
    · exact hx (Fin.ext (Int.ofNat.inj hu'.symm) ▸ hu)
  rcases lt_or_gt_of_ne hzx with hlt | hgt
  · exact absurd (L.le_max' z (Finset.mem_filter.mpr ⟨hz, hlt⟩)) (not_le_of_gt hza)
  · exact absurd (R.min'_le z (Finset.mem_filter.mpr ⟨hz, hgt⟩)) (not_le_of_gt hzb)

private lemma isAdjGap_extend_cases {m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    {f g : FinitePartialIso Language.strictOrder (Fin m) (Fin n)} {x : Fin m}
    (hdom : g.dom = insert x f.dom) {a b p q : ℤ} (hab : IsAdjGap m f a b)
    (hax : a < (x.1 : ℤ)) (hxb : (x.1 : ℤ) < b) (hpq : IsAdjGap m g p q) :
    (p = a ∧ q = (x.1 : ℤ)) ∨ (p = (x.1 : ℤ) ∧ q = b) ∨
      (IsAdjGap m f p q ∧ p ≠ (x.1 : ℤ) ∧ q ≠ (x.1 : ℤ)) := by
  have hext : ∀ z, z ∈ extDom m g ↔ z = (x.1 : ℤ) ∨ z ∈ extDom m f := fun z ↦ by
    simp only [mem_extDom_iff, hdom, Set.mem_insert_iff]
    constructor
    · rintro (rfl | rfl | ⟨u, rfl | hu, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩))
    · rintro (rfl | h)
      · exact Or.inr (Or.inr ⟨x, Or.inl rfl, rfl⟩)
      · rcases h with rfl | rfl | ⟨u, hu, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨u, Or.inr hu, rfl⟩)
  rcases (hext p).mp hpq.1 with rfl | hp <;> rcases (hext q).mp hpq.2.1 with rfl | hq
  · exact absurd hpq.2.2.1 (lt_irrefl _)
  · refine Or.inr (Or.inl ⟨rfl, le_antisymm ?_ ?_⟩)
    · by_contra hlt; push Not at hlt
      exact hpq.2.2.2 b ((hext b).mpr (Or.inr hab.2.1)) ⟨hxb, hlt⟩
    · by_contra hlt; push Not at hlt
      have hqa : a < q := by
        by_contra hqa; push Not at hqa
        have : q < (x.1 : ℤ) := lt_of_le_of_lt hqa hax
        exact absurd hpq.2.2.1 (not_lt_of_gt this)
      exact hab.2.2.2 q hq ⟨hqa, hlt⟩
  · refine Or.inl ⟨le_antisymm ?_ ?_, rfl⟩
    · by_contra hlt; push Not at hlt
      exact hab.2.2.2 p hp ⟨hlt, lt_trans hpq.2.2.1 hxb⟩
    · by_contra hlt; push Not at hlt
      exact hpq.2.2.2 a ((hext a).mpr (Or.inr hab.1)) ⟨hlt, hax⟩
  · have hpne : p ≠ (x.1 : ℤ) := fun h ↦ hab.2.2.2 _ (h ▸ hp) ⟨hax, hxb⟩
    have hqne : q ≠ (x.1 : ℤ) := fun h ↦ hab.2.2.2 _ (h ▸ hq) ⟨hax, hxb⟩
    exact Or.inr (Or.inr ⟨⟨hp, hq, hpq.2.2.1, fun z hz hzw ↦
      hpq.2.2.2 z ((hext z).mpr (Or.inr hz)) hzw⟩, hpne, hqne⟩)

private def gapCond (k m n : ℕ)
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    (i : Fin (k + 1)) (f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)) : Prop :=
  ∀ a b : ℤ, IsAdjGap m f a b →
    min (gapLen a b) (finOrderThreshold i.1) =
      min (gapLen (mapExt f a) (mapExt f b)) (finOrderThreshold i.1)

private lemma gapCond_symm {k m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    {i : Fin (k + 1)} {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)}
    (hf : gapCond k m n i f) : gapCond k n m i f.symm := by
  intro a b hab
  have hab' := isAdjGap_symm hab
  rw [FinitePartialIso.symm_symm] at hab'
  have heq := hf (mapExt f.symm a) (mapExt f.symm b) hab'
  have ha := mapExt_symm f.symm hab.1
  have hb := mapExt_symm f.symm hab.2.1
  rw [FinitePartialIso.symm_symm] at ha hb
  rw [ha, hb] at heq
  exact heq.symm

private lemma gapCond_mono {k m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    {i j : Fin (k + 1)} (hij : i ≤ j) {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)}
    (hf : gapCond k m n j f) : gapCond k m n i f := by
  intro a b hab
  have hT : finOrderThreshold i.1 ≤ finOrderThreshold j.1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hij) 1
  have := congrArg (min · (finOrderThreshold i.1)) (hf a b hab)
  simpa only [min_assoc, min_eq_right hT] using this

private lemma gapCond_forth {k m n : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    (i : Fin k) {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)}
    (hf : gapCond k m n i.succ f) (x : Fin m) :
    ∃ g, gapCond k m n i.castSucc g ∧ f ≤ g ∧ x ∈ g.dom := by
  by_cases hx : x ∈ f.dom
  · exact ⟨f, gapCond_mono (Fin.castSucc_le_succ i) hf, le_rfl, hx⟩
  · obtain ⟨a, b, hab, hax, hxb⟩ := exists_adjGap_of_notMem hx
    let a' := mapExt f a; let b' := mapExt f b
    let l₁ := gapLen a x.1; let r₁ := gapLen x.1 b; let d₂ := gapLen a' b'
    let T := finOrderThreshold i.1
    have hgap1 : gapLen a b = l₁ + 1 + r₁ := by
      dsimp only [l₁, r₁, gapLen]; omega
    have hm := hf a b hab
    rw [Fin.val_succ, finOrderThreshold_succ, hgap1] at hm
    let δ := if l₁ < T then l₁ else if r₁ < T then d₂ - 1 - r₁ else T
    have hδ : δ < d₂ ∧ min l₁ T = min δ T ∧ min r₁ T = min (d₂ - 1 - δ) T := by
      dsimp only [δ, d₂, gapLen, T] at hm ⊢; split_ifs <;> omega
    have ha'b' := (mapExt_lt_iff f hab.1 hab.2.1).mp hab.2.2.1
    have ha'bnd := extDom_bounds (mapExt_mem f hab.1)
    have hb'bnd := extDom_bounds (mapExt_mem f hab.2.1)
    let y : Fin n := ⟨(a' + 1 + δ).toNat, by simp only [d₂, gapLen] at hδ ⊢; omega⟩
    have hyval : (y.1 : ℤ) = a' + 1 + δ := by simp [y]; omega
    have ha'y : a' < (y.1 : ℤ) := by omega
    have hyb' : (y.1 : ℤ) < b' := by simp only [d₂, gapLen] at hδ; omega
    have hy : y ∉ f.cod := by
      intro hyc
      have hym : (y.1 : ℤ) ∈ extDom n f.symm :=
        mem_extDom_iff.mpr (Or.inr (Or.inr ⟨y, f.symm_dom.symm ▸ hyc, rfl⟩))
      have hzm := mapExt_mem f.symm hym
      rw [FinitePartialIso.symm_symm] at hzm
      have h1 := (mapExt_lt_iff f.symm (mapExt_mem f hab.1) hym).mp ha'y
      have h2 := (mapExt_lt_iff f.symm hym (mapExt_mem f hab.2.1)).mp hyb'
      rw [mapExt_symm f hab.1] at h1; rw [mapExt_symm f hab.2.1] at h2
      exact hab.2.2.2 _ hzm ⟨h1, h2⟩
    have hord : ∀ u : f.dom, (u : Fin m) < x ↔ (f.toEquiv u : Fin n) < y := by
      intro ⟨u, hu⟩
      have hum := mem_extDom_iff.mpr (Or.inr (Or.inr ⟨u, hu, rfl⟩))
      have hunot : ¬ (a < (u.1 : ℤ) ∧ (u.1 : ℤ) < b) := hab.2.2.2 _ hum
      have hfu := mapExt_val f hu
      have _ha'y' : mapExt f a < (y.1 : ℤ) := ha'y
      have _hyb'' : (y.1 : ℤ) < mapExt f b := hyb'
      rcases le_or_gt (u.1 : ℤ) a with hua | hau
      · have hua' := (lt_or_eq_of_le hua).elim
          (fun h ↦ ((mapExt_lt_iff f hum hab.1).mp h).le) (fun h ↦ by rw [h])
        rw [hfu] at hua'
        have hlt1 : u.1 < x.1 := by omega
        have hlt2 : (f.toEquiv ⟨u, hu⟩ : Fin n).1 < y.1 := by omega
        exact iff_of_true (Fin.lt_def.mpr hlt1) (Fin.lt_def.mpr hlt2)
      · have hbu : b ≤ (u.1 : ℤ) := by omega
        have hbu' := (lt_or_eq_of_le hbu).elim
          (fun h ↦ ((mapExt_lt_iff f hab.2.1 hum).mp h).le) (fun h ↦ by rw [h])
        rw [hfu] at hbu'
        have hn1 : ¬ u.1 < x.1 := by omega
        have hn2 : ¬ (f.toEquiv ⟨u, hu⟩ : Fin n).1 < y.1 := by omega
        exact iff_of_false hn1 hn2
    let g := extendStrictOrderIso f hx hy hord
    have hfg := extendStrictOrderIso_le f hx hy hord
    have hg_x : mapExt g (x.1 : ℤ) = (y.1 : ℤ) := by
      rw [mapExt_val g (Set.mem_insert x f.dom)]
      exact congrArg (fun z : Fin n ↦ (z.1 : ℤ)) (extendStrictOrderIso_apply_self f hx hy hord)
    have hg1 : gapLen a' (y.1 : ℤ) = δ := by simp [gapLen, hyval]; omega
    have hg2 : gapLen (y.1 : ℤ) b' = d₂ - 1 - δ := by simp [gapLen, d₂, hyval]; omega
    refine ⟨g, fun p q hpq ↦ ?_, hfg, Set.mem_insert x f.dom⟩
    rcases isAdjGap_extend_cases (g := g) rfl hab hax hxb hpq with
      ⟨hpa, hqx⟩ | ⟨hpx, hqb⟩ | ⟨hpq', _, _⟩
    · rw [hpa, hqx, (mapExt_of_le hfg hab.1).2, hg_x]
      change min l₁ T = min (gapLen a' (y.1 : ℤ)) T
      rw [hg1]; exact hδ.2.1
    · rw [hpx, hqb, hg_x, (mapExt_of_le hfg hab.2.1).2]
      change min r₁ T = min (gapLen (y.1 : ℤ) b') T
      rw [hg2]; exact hδ.2.2
    · rw [(mapExt_of_le hfg hpq'.1).2, (mapExt_of_le hfg hpq'.2.1).2]
      exact gapCond_mono (Fin.castSucc_le_succ i) hf p q hpq'

private lemma fin_strictOrder_efDuplicatorWins_of_eq {k m n : ℕ}
    (hmn : min m (finOrderThreshold k) = min n (finOrderThreshold k)) :
    @EFDuplicatorWins Language.strictOrder k (Fin m) (Fin n)
      (strictOrderStructure _) (strictOrderStructure _) := by
  let _ := strictOrderStructure (Fin m); let _ := strictOrderStructure (Fin n)
  refine ⟨fun i ↦ { f | gapCond k m n i f }, ⟨FinitePartialIso.empty, fun a b hab ↦ ?_⟩,
    fun _ _ hij _ hf ↦ gapCond_mono hij hf, fun i f hf x ↦ gapCond_forth i hf x, fun i f hf y ↦ ?_⟩
  · have hmem : ∀ z, z ∈ extDom m (FinitePartialIso.empty :
        FinitePartialIso Language.strictOrder (Fin m) (Fin n)) ↔ z = -1 ∨ z = (m : ℤ) := by
      intro z; rw [mem_extDom_iff]; simp
    have hlt := hab.2.2.1
    rcases (hmem a).mp hab.1 with rfl | rfl <;> rcases (hmem b).mp hab.2.1 with rfl | rfl
    · omega
    · simp only [gapLen, mapExt_neg_one, mapExt_nat]
      rw [show ((m : ℤ) - (-1) - 1).toNat = m by omega,
        show ((n : ℤ) - (-1) - 1).toNat = n by omega]
      exact hmn
    · omega
    · omega
  · obtain ⟨g, hg, hfg, hyg⟩ := gapCond_forth i (gapCond_symm hf) y
    exact ⟨g.symm, by simpa using gapCond_symm hg, FinitePartialIso.symm_le_iff.mp hfg,
      (FinitePartialIso.symm_cod g).symm ▸ hyg⟩

private lemma interval_le_of_adj {m n r : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)}
    (hadj : ∀ a b : ℤ, IsAdjGap m f a b →
      min (gapLen a b) (finOrderThreshold r) ≤ gapLen (mapExt f a) (mapExt f b)) :
    ∀ (d : ℕ) (p q : ℤ), p ∈ extDom m f → q ∈ extDom m f → p < q →
      gapLen p q = d →
      min (gapLen p q) (finOrderThreshold r) ≤ gapLen (mapExt f p) (mapExt f q) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p q hp hq hpq rfl
    by_cases hmid : ∃ z ∈ extDom m f, p < z ∧ z < q
    · let S := (extDom m f).filter (fun z ↦ p < z ∧ z < q)
      have hSne : S.Nonempty := let ⟨z, hz, h⟩ := hmid; ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩
      obtain ⟨z, hz_eq⟩ : ∃ z, z = S.min' hSne := ⟨_, rfl⟩
      have hz := Finset.mem_filter.mp (hz_eq ▸ S.min'_mem hSne)
      have hapz : IsAdjGap m f p z := ⟨hp, hz.1, hz.2.1, fun w hw ⟨hwp, hwz⟩ ↦
        absurd (hz_eq ▸ S.min'_le w (Finset.mem_filter.mpr ⟨hw, hwp, hwz.trans hz.2.2⟩))
          (not_le_of_gt hwz)⟩
      have h1 := hadj p z hapz
      have h2 := ih (gapLen z q) (by simp only [gapLen]; omega) z q hz.1 hq hz.2.2 rfl
      have hlt1 := (mapExt_lt_iff f hp hz.1).mp hz.2.1
      have hlt2 := (mapExt_lt_iff f hz.1 hq).mp hz.2.2
      simp only [gapLen] at h1 h2 ⊢; omega
    · have hadj' : IsAdjGap m f p q := ⟨hp, hq, hpq, fun z hz hzw ↦ hmid ⟨z, hz, hzw⟩⟩
      exact hadj p q hadj'

private lemma fin_strictOrder_gap_le :
    ∀ (r m n : ℕ)
      [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
      [Language.strictOrder.StrictOrderedStructure (Fin m)]
      [Language.strictOrder.StrictOrderedStructure (Fin n)]
      (I : Fin (r + 1) → Set (FinitePartialIso Language.strictOrder (Fin m) (Fin n))),
      IsPartialIsoSystem r I →
      ∀ f ∈ I ⟨r, Nat.lt_succ_self r⟩, ∀ a b : ℤ, IsAdjGap m f a b →
        min (gapLen a b) (finOrderThreshold r) ≤ gapLen (mapExt f a) (mapExt f b) := by
  intro r
  induction r with
  | zero => intro m n _ _ _ _ I _ f _ a b _; simp
  | succ r ih =>
    intro m n _ _ _ _ I hI f hf a b hab
    by_contra hlt; push Not at hlt
    let d₁ := gapLen a b; let a' := mapExt f a; let b' := mapExt f b; let d₂ := gapLen a' b'
    let T := finOrderThreshold r
    have hlt1 : d₂ < d₁ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2 : d₂ < 2 * T + 1 := by
      simpa only [finOrderThreshold_succ] using lt_of_lt_of_le hlt (min_le_right _ _)
    have habnd := extDom_bounds hab.1; have hbbnd := extDom_bounds hab.2.1
    have _ha'bnd := extDom_bounds (mapExt_mem f hab.1)
    have _hb'bnd := extDom_bounds (mapExt_mem f hab.2.1)
    by_cases hd2 : d₂ ≤ T
    · let x : Fin m := ⟨(a + 1 + d₂).toNat, by simp only [d₁, gapLen] at hlt1; omega⟩
      have hxval : (x.1 : ℤ) = a + 1 + d₂ := by simp [x]; omega
      have hax : a < (x.1 : ℤ) := by omega
      have hxb : (x.1 : ℤ) < b := by simp only [d₁, gapLen] at hlt1; omega
      obtain ⟨g, hg, hfg, hxg⟩ := hI.forth ⟨r, Nat.lt_succ_self r⟩ f hf x
      have ihg := ih m n _ (hI.mono (Nat.le_succ r)) g hg
      have hga := mapExt_of_le hfg hab.1; have hgb := mapExt_of_le hfg hab.2.1
      have hgx : (x.1 : ℤ) ∈ extDom m g := mem_extDom_iff.mpr (Or.inr (Or.inr ⟨x, hxg, rfl⟩))
      have hlex : gapLen a x.1 = d₂ := by simp [gapLen, hxval]; omega
      have hle := interval_le_of_adj ihg (gapLen a x.1) a x.1 hga.1 hgx hax rfl
      have h1 := (mapExt_lt_iff g hga.1 hgx).mp hax
      have h2 := (mapExt_lt_iff g hgx hgb.1).mp hxb
      rw [hga.2, hlex] at hle; rw [hga.2] at h1; rw [hgb.2] at h2
      dsimp only [T] at hd2
      simp only [gapLen, d₂, a', b'] at hle hd2 ⊢; omega
    · let x : Fin m := ⟨(a + 1 + T).toNat, by simp only [d₁, gapLen, T] at hlt1 ⊢; omega⟩
      have hxval : (x.1 : ℤ) = a + 1 + T := by simp [x]; omega
      have hax : a < (x.1 : ℤ) := by omega
      have hxb : (x.1 : ℤ) < b := by simp only [d₁, gapLen] at hlt1; omega
      obtain ⟨g, hg, hfg, hxg⟩ := hI.forth ⟨r, Nat.lt_succ_self r⟩ f hf x
      have ihg := ih m n _ (hI.mono (Nat.le_succ r)) g hg
      have hga := mapExt_of_le hfg hab.1; have hgb := mapExt_of_le hfg hab.2.1
      have hgx : (x.1 : ℤ) ∈ extDom m g := mem_extDom_iff.mpr (Or.inr (Or.inr ⟨x, hxg, rfl⟩))
      have hlex1 : gapLen a x.1 = T := by simp [gapLen, hxval]; omega
      have hlex2 : gapLen x.1 b = d₁ - 1 - T := by simp [gapLen, d₁, hxval]; omega
      have hle1 := interval_le_of_adj ihg (gapLen a x.1) a x.1 hga.1 hgx hax rfl
      have hle2 := interval_le_of_adj ihg (gapLen x.1 b) x.1 b hgx hgb.1 hxb rfl
      have h1 := (mapExt_lt_iff g hga.1 hgx).mp hax
      have h2 := (mapExt_lt_iff g hgx hgb.1).mp hxb
      rw [hga.2, hlex1] at hle1; rw [hgb.2, hlex2] at hle2
      rw [hga.2] at h1; rw [hgb.2] at h2
      have hle1' : finOrderThreshold r ≤ gapLen (mapExt f a) (mapExt g x.1) := by
        dsimp only [T] at hle1; simpa only [min_self] using hle1
      have hle2' : min (d₁ - 1 - finOrderThreshold r) (finOrderThreshold r) ≤
          gapLen (mapExt g x.1) (mapExt f b) := hle2
      have hgap2 : gapLen (mapExt f a) (mapExt g x.1) + 1 +
          gapLen (mapExt g x.1) (mapExt f b) = d₂ := by
        simp only [gapLen, d₂, a', b']; omega
      dsimp only [T] at hd2 hlt2
      omega

private lemma interval_eq_of_lt {m n k : ℕ}
    [Language.strictOrder.Structure (Fin m)] [Language.strictOrder.Structure (Fin n)]
    [Language.strictOrder.StrictOrderedStructure (Fin m)]
    [Language.strictOrder.StrictOrderedStructure (Fin n)]
    {f : FinitePartialIso Language.strictOrder (Fin m) (Fin n)}
    (heq : gapCond k m n ⟨k, Nat.lt_succ_self k⟩ f) :
    ∀ (d : ℕ) (p q : ℤ), p ∈ extDom m f → q ∈ extDom m f → p < q →
      gapLen p q = d → d < finOrderThreshold k →
      gapLen p q = gapLen (mapExt f p) (mapExt f q) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p q hp hq hpq rfl hdT
    by_cases hmid : ∃ z ∈ extDom m f, p < z ∧ z < q
    · let S := (extDom m f).filter (fun z ↦ p < z ∧ z < q)
      have hSne : S.Nonempty := let ⟨z, hz, h⟩ := hmid; ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩
      obtain ⟨z, hz_eq⟩ : ∃ z, z = S.min' hSne := ⟨_, rfl⟩
      have hz := Finset.mem_filter.mp (hz_eq ▸ S.min'_mem hSne)
      have hapz : IsAdjGap m f p z := ⟨hp, hz.1, hz.2.1, fun w hw ⟨hwp, hwz⟩ ↦
        absurd (hz_eq ▸ S.min'_le w (Finset.mem_filter.mpr ⟨hw, hwp, hwz.trans hz.2.2⟩))
          (not_le_of_gt hwz)⟩
      have h1 := heq p z hapz
      dsimp only at h1
      have h2 := ih (gapLen z q) (by simp only [gapLen]; omega) z q hz.1 hq hz.2.2 rfl
        (by simp only [gapLen] at hdT ⊢; omega)
      have hlt1 := (mapExt_lt_iff f hp hz.1).mp hz.2.1
      have hlt2 := (mapExt_lt_iff f hz.1 hq).mp hz.2.2
      simp only [gapLen] at hdT h1 h2 ⊢; omega
    · have hstep := heq p q ⟨hp, hq, hpq, fun z hz hzw ↦ hmid ⟨z, hz, hzw⟩⟩
      dsimp only at hstep
      omega

/-- **EF game classification for finite strict linear orders**: Duplicator wins the `k`-round
game in `Language.strictOrder` between `Fin m` and `Fin n` iff
`min m (finOrderThreshold k) = min n (finOrderThreshold k)`. -/
theorem fin_strictOrder_efDuplicatorWins_iff {k m n : ℕ} :
    @EFDuplicatorWins Language.strictOrder k (Fin m) (Fin n)
      (strictOrderStructure _) (strictOrderStructure _) ↔
      min m (finOrderThreshold k) = min n (finOrderThreshold k) := by
  let _ := strictOrderStructure (Fin m); let _ := strictOrderStructure (Fin n)
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fin_strictOrder_efDuplicatorWins_of_eq⟩
  obtain ⟨f, hf⟩ := hI.nonempty
  have h1 := fin_strictOrder_gap_le k m n I hI f hf
  have h2 := fin_strictOrder_gap_le k n m _ hI.symm f.symm (by simpa using hf)
  have hcond : gapCond k m n ⟨k, Nat.lt_succ_self k⟩ f := by
    intro a b hab
    have hle1 := h1 a b hab
    have hle2 := h2 (mapExt f a) (mapExt f b) (isAdjGap_symm hab)
    rw [mapExt_symm f hab.1, mapExt_symm f hab.2.1] at hle2
    change min (gapLen a b) (finOrderThreshold k) =
      min (gapLen (mapExt f a) (mapExt f b)) (finOrderThreshold k)
    omega
  have hm0 : (-1 : ℤ) ∈ extDom m f := mem_extDom_iff.mpr (Or.inl rfl)
  have hm1 : (m : ℤ) ∈ extDom m f := mem_extDom_iff.mpr (Or.inr (Or.inl rfl))
  have hn0 : (-1 : ℤ) ∈ extDom n f.symm := mem_extDom_iff.mpr (Or.inl rfl)
  have hn1 : (n : ℤ) ∈ extDom n f.symm := mem_extDom_iff.mpr (Or.inr (Or.inl rfl))
  by_cases hmT : m < finOrderThreshold k
  · have := interval_eq_of_lt hcond m (-1) m hm0 hm1 (by omega) (by simp [gapLen]) hmT
    simp only [gapLen, mapExt_neg_one, mapExt_nat] at this; omega
  · by_cases hnT : n < finOrderThreshold k
    · have := interval_eq_of_lt (gapCond_symm hcond) n (-1) n hn0 hn1 (by omega)
        (by simp [gapLen]) hnT
      simp only [gapLen, mapExt_neg_one, mapExt_nat] at this; omega
    · omega

/-- **Rank-`k` elementary equivalence for finite strict linear orders**. -/
theorem fin_strictOrder_rankKElemEquiv_iff {k m n : ℕ} :
    @RankKElemEquiv Language.strictOrder k (Fin m) (Fin n)
      (strictOrderStructure _) (strictOrderStructure _) ↔
      min m (finOrderThreshold k) = min n (finOrderThreshold k) :=
  let _ := strictOrderStructure (Fin m); let _ := strictOrderStructure (Fin n)
  ehrenfeuchtFraisse_iff_rankKElemEquiv.symm.trans fin_strictOrder_efDuplicatorWins_iff

private lemma orderIso_le_iff {M : Type w} {N : Type w'} [LE M] [LE N]
    [Language.order.Structure M] [Language.order.Structure N]
    [Language.order.OrderedStructure M] [Language.order.OrderedStructure N]
    (f : FinitePartialIso Language.order M N) (u v : f.dom) :
    (u : M) ≤ (v : M) ↔ (f.toEquiv u : N) ≤ (f.toEquiv v : N) := by
  have hm := f.map_rel (IsOrdered.leSymb : Language.order.Relations 2) ![u, v]
    ![Term.var 0, Term.var 1]
  simpa only [OrderedStructure.relMap_leSymb, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hm

private def strictOrderIsoToOrderIso {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]
    (f : @FinitePartialIso Language.strictOrder M N
      (strictOrderStructure M) (strictOrderStructure N)) :
    @FinitePartialIso Language.order M N (orderStructure M) (orderStructure N) :=
  let _ := strictOrderStructure M; let _ := strictOrderStructure N
  let _ := orderStructure M; let _ := orderStructure N
  { dom := f.dom
    cod := f.cod
    dom_finite := f.dom_finite
    toEquiv := f.toEquiv
    map_term_eq {n} a t₁ t₂ := by
      obtain ⟨i, rfl⟩ := relTerm_var_eq (L := Language.order) t₁
      obtain ⟨j, rfl⟩ := relTerm_var_eq (L := Language.order) t₂
      simp only [Term.realize_var]
      exact ⟨fun h ↦ congrArg Subtype.val (congrArg f.toEquiv (Subtype.ext h)),
        fun h ↦ congrArg Subtype.val (f.toEquiv.injective (Subtype.ext h))⟩
    map_rel {n l} R a ts := by
      cases l with | zero => cases R | succ l =>
        cases R
        obtain ⟨i₀, hi₀⟩ := relTerm_var_eq (L := Language.order) (ts 0)
        obtain ⟨i₁, hi₁⟩ := relTerm_var_eq (L := Language.order) (ts 1)
        have hts : ts = ![Term.var i₀, Term.var i₁] := by ext k; fin_cases k <;> assumption
        subst hts
        change Structure.RelMap (L := Language.order) IsOrdered.leSymb _ ↔
          Structure.RelMap (L := Language.order) IsOrdered.leSymb _
        simp only [OrderedStructure.relMap_leSymb, Term.realize_var, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have heq : (a i₀ : M) = (a i₁ : M) ↔
            (f.toEquiv (a i₀) : N) = (f.toEquiv (a i₁) : N) := by
          constructor <;> intro h
          · exact congrArg Subtype.val (congrArg f.toEquiv (Subtype.ext h))
          · exact congrArg Subtype.val (f.toEquiv.injective (Subtype.ext h))
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, strictOrderIso_lt_iff f (a i₀) (a i₁), heq] }

private def orderIsoToStrictOrderIso {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]
    (f : @FinitePartialIso Language.order M N (orderStructure M) (orderStructure N)) :
    @FinitePartialIso Language.strictOrder M N
      (strictOrderStructure M) (strictOrderStructure N) :=
  let _ := strictOrderStructure M; let _ := strictOrderStructure N
  let _ := orderStructure M; let _ := orderStructure N
  { dom := f.dom
    cod := f.cod
    dom_finite := f.dom_finite
    toEquiv := f.toEquiv
    map_term_eq {n} a t₁ t₂ := by
      obtain ⟨i, rfl⟩ := relTerm_var_eq (L := Language.strictOrder) t₁
      obtain ⟨j, rfl⟩ := relTerm_var_eq (L := Language.strictOrder) t₂
      simp only [Term.realize_var]
      exact ⟨fun h ↦ congrArg Subtype.val (congrArg f.toEquiv (Subtype.ext h)),
        fun h ↦ congrArg Subtype.val (f.toEquiv.injective (Subtype.ext h))⟩
    map_rel {n l} R a ts := strictOrder_map_rel_of_lt f.toEquiv (fun u v ↦ by
      rw [lt_iff_le_not_ge, lt_iff_le_not_ge, orderIso_le_iff f u v,
        orderIso_le_iff f v u]) R a ts }

/-- **Rank-`k` elementary equivalence for finite linear orders** in `Language.order`:
`RankKElemEquiv Language.order k (Fin m) (Fin n)` holds iff
`min m (finOrderThreshold k) = min n (finOrderThreshold k)`. -/
theorem fin_order_rankKElemEquiv_iff {k m n : ℕ} :
    @RankKElemEquiv Language.order k (Fin m) (Fin n) (orderStructure _) (orderStructure _) ↔
      min m (finOrderThreshold k) = min n (finOrderThreshold k) := by
  let _ := orderStructure (Fin m); let _ := orderStructure (Fin n)
  let _ := strictOrderStructure (Fin m); let _ := strictOrderStructure (Fin n)
  rw [← ehrenfeuchtFraisse_iff_rankKElemEquiv, ← fin_strictOrder_efDuplicatorWins_iff]
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨fun i ↦ orderIsoToStrictOrderIso '' I i,
      let ⟨f, hf⟩ := hI.nonempty; ⟨_, f, hf, rfl⟩,
      fun _ _ hij _ ⟨f, hf, hfe⟩ ↦ ⟨f, hI.antitone hij hf, hfe⟩, ?_, ?_⟩
    · rintro i _ ⟨f, hf, rfl⟩ x; obtain ⟨g, hg, hfg, hx⟩ := hI.forth i f hf x
      exact ⟨_, ⟨g, hg, rfl⟩, hfg, hx⟩
    · rintro i _ ⟨f, hf, rfl⟩ y; obtain ⟨g, hg, hfg, hy⟩ := hI.back i f hf y
      exact ⟨_, ⟨g, hg, rfl⟩, hfg, hy⟩
  · rintro ⟨I, hI⟩
    refine ⟨fun i ↦ strictOrderIsoToOrderIso '' I i,
      let ⟨f, hf⟩ := hI.nonempty; ⟨_, f, hf, rfl⟩,
      fun _ _ hij _ ⟨f, hf, hfe⟩ ↦ ⟨f, hI.antitone hij hf, hfe⟩, ?_, ?_⟩
    · rintro i _ ⟨f, hf, rfl⟩ x; obtain ⟨g, hg, hfg, hx⟩ := hI.forth i f hf x
      exact ⟨_, ⟨g, hg, rfl⟩, hfg, hx⟩
    · rintro i _ ⟨f, hf, rfl⟩ y; obtain ⟨g, hg, hfg, hy⟩ := hI.back i f hf y
      exact ⟨_, ⟨g, hg, rfl⟩, hfg, hy⟩

/-- **Even cardinality is not first-order definable** in `Language.empty`. -/
theorem not_firstOrder_definable_evenCardinality :
    ¬ ∃ φ : Language.empty.Sentence,
      ∀ n : ℕ, @Sentence.Realize Language.empty (Fin n) Language.emptyStructure φ ↔ Even n := by
  rintro ⟨φ, hφ⟩
  let k := φ.quantifierRank
  have heq : @RankKElemEquiv Language.empty k (Fin k) (Fin (k + 1))
      Language.emptyStructure Language.emptyStructure := by
    let _ : Language.empty.Structure (Fin k) := Language.emptyStructure
    let _ : Language.empty.Structure (Fin (k + 1)) := Language.emptyStructure
    rw [rankKElemEquiv_iff_boundedRankEquiv, boundedRankEquiv_empty_elim0_iff]
    simp [ENat.card_eq_coe_fintype_card]
  have hev : Even k ↔ Even (k + 1) := (hφ k).symm.trans ((heq φ le_rfl).trans (hφ (k + 1)))
  exact absurd (hev.trans Nat.even_add_one) (by tauto)

/-- **Non-vacuity and separation witness for `OrderedSum` and `finOrderThreshold`**: exhibits
explicit intra- and cross-summand strict-order relations on `OrderedSum (Fin 3) (Fin 3)`,
`2`-round Ehrenfeucht–Fraïssé equivalence between `OrderedSum (Fin 3) (Fin 3)` and
`OrderedSum (Fin 4) (Fin 4)` via `orderedSum_efDuplicatorWins` and `orderedSum_rankKElemEquiv`,
and separation between `Fin 2` and `Fin 3` at `k = 2` rounds. -/
private theorem orderedSum_strictOrder_ef_witness :
    @Structure.RelMap Language.strictOrder (OrderedSum (Fin 3) (Fin 3))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 3)) (strictOrderStructure (Fin 3)))
      2 StrictOrderRel.lt ![OrderedSum.inl (0 : Fin 3), OrderedSum.inl 1] ∧
    @Structure.RelMap Language.strictOrder (OrderedSum (Fin 3) (Fin 3))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 3)) (strictOrderStructure (Fin 3)))
      2 StrictOrderRel.lt ![OrderedSum.inl (2 : Fin 3), OrderedSum.inr 0] ∧
    ¬ @Structure.RelMap Language.strictOrder (OrderedSum (Fin 3) (Fin 3))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 3)) (strictOrderStructure (Fin 3)))
      2 StrictOrderRel.lt ![OrderedSum.inr (0 : Fin 3), OrderedSum.inl 2] ∧
    @EFDuplicatorWins Language.strictOrder 2
      (OrderedSum (Fin 3) (Fin 3)) (OrderedSum (Fin 4) (Fin 4))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 3)) (strictOrderStructure (Fin 3)))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 4)) (strictOrderStructure (Fin 4))) ∧
    @RankKElemEquiv Language.strictOrder 2
      (OrderedSum (Fin 3) (Fin 3)) (OrderedSum (Fin 4) (Fin 4))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 3)) (strictOrderStructure (Fin 3)))
      (@OrderedSum.instStructureStrictOrder _ _
        (strictOrderStructure (Fin 4)) (strictOrderStructure (Fin 4))) ∧
    ¬ @EFDuplicatorWins Language.strictOrder 2 (Fin 2) (Fin 3)
      (strictOrderStructure (Fin 2)) (strictOrderStructure (Fin 3)) := by
  let _ := strictOrderStructure (Fin 2)
  let _ := strictOrderStructure (Fin 3)
  let _ := strictOrderStructure (Fin 4)
  have h34 : @EFDuplicatorWins Language.strictOrder 2 (Fin 3) (Fin 4)
      (strictOrderStructure _) (strictOrderStructure _) := by
    rw [fin_strictOrder_efDuplicatorWins_iff]
    simp [finOrderThreshold]
  have hef := orderedSum_efDuplicatorWins h34 h34
  refine ⟨?_, ?_, ?_, hef, ehrenfeuchtFraisse_iff_rankKElemEquiv.mp hef, ?_⟩
  · rw [orderedSum_relMap_inl_inl]
    change Structure.RelMap (L := Language.strictOrder) IsStrictOrdered.ltSymb
      ![(0 : Fin 3), 1]
    rw [(strictOrderedStructure_iff Language.strictOrder (Fin 3)).mp inferInstance]
    decide
  · exact orderedSum_relMap_inl_inr (2 : Fin 3) (0 : Fin 3)
  · exact orderedSum_relMap_inr_inl (0 : Fin 3) (2 : Fin 3)
  · rw [fin_strictOrder_efDuplicatorWins_iff]
    simp [finOrderThreshold]

end

end PaperLib.ModelTheory.HintikkaEFPreservation
