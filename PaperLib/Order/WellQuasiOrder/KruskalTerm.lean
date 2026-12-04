/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.WellQuasiOrder.Higman
public import PaperLib.Order.WellQuasiOrder.Kruskal
public import PaperLib.Order.WellQuasiOrder.MaximalOrderAlgebra
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Higman Word Posets, Schmidt's Maximal Order Type Bound, and Ranked Kruskal Terms

This module develops the order-theoretic carrier `Order.HigmanWord W` for scattered dominated
subwords, proves Diana Schmidt's upper bound on the maximal order type of `Order.HigmanWord W`, and
constructs ranked first-order Kruskal term algebras `Order.KruskalTerm W` together with their rose
tree order embeddings and unary Higman-word decomposition under standard Lean axioms:

1. **Higman word posets (`Order.HigmanWord`)**: type wrapper over `List W` equipped with the
   scattered dominated subword order `Order.DominatedSubword (· ≤ ·)`, canonical list equivalence
   `Order.HigmanWord.ofList`, lifted `Preorder`, `PartialOrder`, and `WellQuasiOrderedLE`
   instances, functorial order embeddings and order isomorphisms, and exact maximal order type
   evaluations on empty (`1`) and singleton (`ω`) alphabets.
2. **Schmidt's maximal order type bound**: elementary transfinite and structural induction proof of
   `Order.maximalOrderType_higmanWord_le`, showing that for every well-quasi-ordered partially
   ordered set `W`,
   $$o(\mathrm{HigmanWord}(W)) \le \omega^{\omega^{o(W) + 1}}.$$
3. **Ranked Kruskal terms (`Order.KruskalTerm`)**: inductive term algebra over an arity-indexed
   family `W : Fin (n + 1) → Type u`, homeomorphic subterm-and-congruence embedding
   `Order.KruskalTerm.Embed`, injective order-reflecting encoding `Order.KruskalTerm.toRoseTree`
   into `Order.RoseTree (Σ k : Fin (n + 1), W k)`, lifted `Preorder`, `PartialOrder`, and
   `WellQuasiOrderedLE` instances via Kruskal's tree theorem, the unary ($n = 1$) order isomorphism
   `Order.kruskalTermOneOrderIso` ($T(W_0, W_1) \simeq_o \mathrm{HigmanWord}(W_1) \times W_0$),
   and non-vacuity and separation witnesses.

## Main declarations

- `Order.HigmanWord`, `Order.HigmanWord.ext`, `Order.HigmanWord.ext_iff`,
  `Order.HigmanWord.ofList`, `Order.HigmanWord.toList_ofList`, `Order.HigmanWord.ofList_toList`,
  `Order.HigmanWord.ofList_symm_apply`, `Order.HigmanWord.instInhabited`,
  `Order.HigmanWord.instUnique`, `Order.HigmanWord.instNontrivial`, `Order.HigmanWord.instLE`,
  `Order.HigmanWord.le_iff_dominatedSubword`, `Order.HigmanWord.ofList_le_ofList_iff`,
  `Order.HigmanWord.nil_le`, `Order.HigmanWord.le_nil_iff`, `Order.HigmanWord.cons_le_cons_iff`,
  `Order.HigmanWord.singleton_le_iff`, `Order.HigmanWord.length_le_of_le`,
  `Order.HigmanWord.instPreorder`, `Order.HigmanWord.instPartialOrder`,
  `Order.HigmanWord.instWellQuasiOrderedLE`, `Order.HigmanWord.mapOrderEmbedding`,
  `Order.HigmanWord.mapOrderIso`.
- `Order.maximalOrderType_higmanWord_of_isEmpty`, `Order.maximalOrderType_higmanWord_pempty`,
  `Order.maximalOrderType_higmanWord_of_unique`, `Order.maximalOrderType_higmanWord_punit`,
  `Order.maximalOrderType_higmanWord_le`.
- `Order.KruskalTerm`, `Order.KruskalTerm.arity`, `Order.KruskalTerm.arity_app`,
  `Order.KruskalTerm.size`, `Order.KruskalTerm.size_app`, `Order.KruskalTerm.size_pos`,
  `Order.KruskalTerm.size_arg_lt`, `Order.KruskalTerm.Embed`, `Order.KruskalTerm.instLE`,
  `Order.KruskalTerm.le_iff_embed`, `Order.KruskalTerm.embed_app_iff`,
  `Order.KruskalTerm.app_le_app_iff`, `Order.KruskalTerm.app_zero_le_app_zero_iff`.
- `Order.KruskalTerm.toRoseTree`, `Order.KruskalTerm.toRoseTree_app`,
  `Order.KruskalTerm.toRoseTree_injective`, `Order.KruskalTerm.embed_iff_treeEmbed_toRoseTree`,
  `Order.KruskalTerm.le_iff_treeEmbed_toRoseTree`, `Order.KruskalTerm.toRoseTreeRelEmbedding`,
  `Order.KruskalTerm.instPreorder`, `Order.KruskalTerm.instPartialOrder`,
  `Order.KruskalTerm.instWellQuasiOrderedLE`, `Order.KruskalTerm.toRoseTreeOrderEmbedding`,
  `Order.KruskalTerm.pairLE`, `Order.KruskalTerm.instLEPair`,
  `Order.KruskalTerm.instPreorderPair`, `Order.KruskalTerm.instPartialOrderPair`,
  `Order.KruskalTerm.instWellQuasiOrderedLEPair`.
- `Order.kruskalTermOneOrderIso`, `Order.maximalOrderType_kruskalTerm_one`,
  `Order.maximalOrderType_kruskalTerm_one_le`, `Order.higmanWord_le_nat_witness`,
  `Order.not_higmanWord_le_nat_witness`, `Order.kruskalTerm_subterm_le_witness`,
  `Order.kruskalTerm_cong_le_witness`, `Order.not_kruskalTerm_le_witness`,
  `Order.exists_nontrivial_kruskalTerm_lt`.

## References

- Diana Schmidt, *Well-Partial Orderings and their Maximal Order Types*, in *Trends in Logic*,
  Springer (2020; originally Habilitationsschrift, 1979), doi:10.1007/978-3-030-30229-0_13.
- Dick H. J. de Jongh and Rohit Parikh, *Well-partial orderings and hierarchies*, Indagationes
  Mathematicae (Proceedings) (1977), doi:10.1016/1385-7258(77)90067-1.
- Joseph B. Kruskal, *Well-Quasi-Ordering, The Tree Theorem, and Vazsonyi's Conjecture*,
  Transactions of the American Mathematical Society (1960), doi:10.1090/s0002-9947-1960-0111704-1.
-/

public section

open Function
open scoped Cardinal Ordinal

universe u v

namespace Order

/-! ### Part 1: Higman Word Posets and Schmidt's Maximal Order Type Bound -/

/-- Type wrapper on `List W` equipping finite words over `W` with the scattered dominated subword
order `Order.DominatedSubword (· ≤ ·)`. -/
@[ext]
structure HigmanWord (W : Type u) : Type u where
  /-- Underlying list of letters of a `HigmanWord`. -/
  toList : List W

namespace HigmanWord

section CarrierAPI

variable {W : Type u} {V : Type v}

/-- Canonical equivalence between `List W` and `Order.HigmanWord W`. -/
@[expose]
def ofList : List W ≃ HigmanWord W where
  toFun := HigmanWord.mk
  invFun := HigmanWord.toList
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toList_ofList (w : List W) : (ofList w).toList = w := rfl

@[simp, grind =]
theorem ofList_toList (u : HigmanWord W) : ofList u.toList = u := rfl

@[simp, grind =]
theorem ofList_symm_apply (u : HigmanWord W) : ofList.symm u = u.toList := rfl

/-- The empty word provides the default element of `Order.HigmanWord W`. -/
instance instInhabited (W : Type u) : Inhabited (HigmanWord W) := ⟨ofList []⟩

/-- Over an empty alphabet `W`, `Order.HigmanWord W` has the empty word as its unique element. -/
instance instUnique (W : Type u) [IsEmpty W] : Unique (HigmanWord W) where
  default := ofList []
  uniq u := by
    cases h : u.toList with
    | nil => exact HigmanWord.ext h
    | cons a _ => exact isEmptyElim a

/-- Over a nonempty alphabet `W`, `Order.HigmanWord W` is nontrivial. -/
instance instNontrivial (W : Type u) [Nonempty W] : Nontrivial (HigmanWord W) := by
  obtain ⟨a⟩ := ‹Nonempty W›
  refine ⟨⟨ofList [], ofList [a], fun h ↦ ?_⟩⟩
  have h' := congrArg toList h
  simp at h'

/-- Scattered dominated subword order on `Order.HigmanWord W`. -/
instance instLE (W : Type u) [LE W] : LE (HigmanWord W) where
  le u v := DominatedSubword (· ≤ ·) u.toList v.toList

/-- Characterization of `(· ≤ ·)` on `Order.HigmanWord W` via `Order.DominatedSubword`. -/
@[grind =]
theorem le_iff_dominatedSubword [LE W] {u v : HigmanWord W} :
    u ≤ v ↔ DominatedSubword (· ≤ ·) u.toList v.toList := Iff.rfl

/-- Characterization of `(· ≤ ·)` on `Order.HigmanWord.ofList` via `Order.DominatedSubword`. -/
@[grind =]
theorem ofList_le_ofList_iff [LE W] {u v : List W} :
    ofList u ≤ ofList v ↔ DominatedSubword (· ≤ ·) u v := Iff.rfl

/-- The empty word `ofList []` is the least element of `Order.HigmanWord W`. -/
@[simp, grind .]
theorem nil_le [LE W] (u : HigmanWord W) : ofList [] ≤ u :=
  dominatedSubword_nil_left _ u.toList

/-- A word `u : Order.HigmanWord W` satisfies `u ≤ ofList []` if and only if `u = ofList []`. -/
@[simp, grind =]
theorem le_nil_iff [LE W] {u : HigmanWord W} : u ≤ ofList [] ↔ u = ofList [] := by
  rw [le_iff_dominatedSubword, toList_ofList, dominatedSubword_nil_right_iff]
  exact ⟨HigmanWord.ext, fun h ↦ congrArg toList h⟩

/-- Head-tail recurrence for `(· ≤ ·)` on `Order.HigmanWord W`. -/
@[simp, grind =]
theorem cons_le_cons_iff [LE W] {a b : W} {u v : List W} :
    ofList (a :: u) ≤ ofList (b :: v) ↔
      a ≤ b ∧ ofList u ≤ ofList v ∨ ofList (a :: u) ≤ ofList v :=
  dominatedSubword_cons_cons_iff

/-- A singleton word `ofList [a]` embeds into `u` if and only if some letter `b ∈ u.toList`
dominates `a`. -/
@[grind =]
theorem singleton_le_iff [LE W] {a : W} {u : HigmanWord W} :
    ofList [a] ≤ u ↔ ∃ b ∈ u.toList, a ≤ b :=
  dominatedSubword_singleton_left_iff

/-- Dominated subword order implies word-length inequality. -/
theorem length_le_of_le [LE W] {u v : HigmanWord W} (h : u ≤ v) :
    u.toList.length ≤ v.toList.length :=
  DominatedSubword.length_le h

/-- `Order.HigmanWord W` inherits a `Preorder` from any `Preorder W`. -/
instance instPreorder (W : Type u) [Preorder W] : Preorder (HigmanWord W) where
  le := (· ≤ ·)
  lt u v := u ≤ v ∧ ¬ v ≤ u
  le_refl u := DominatedSubword.refl u.toList
  le_trans _ _ _ huv hvw := DominatedSubword.trans huv hvw
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- `Order.HigmanWord W` inherits a `PartialOrder` from any `PartialOrder W`. -/
instance instPartialOrder (W : Type u) [PartialOrder W] : PartialOrder (HigmanWord W) where
  le_antisymm _ _ huv hvu := HigmanWord.ext (DominatedSubword.antisymm huv hvu)

/-- By Higman's Lemma, `Order.HigmanWord W` is well-quasi-ordered whenever `W` is
well-quasi-ordered. -/
instance instWellQuasiOrderedLE (W : Type u) [LE W] [WellQuasiOrderedLE W] :
    WellQuasiOrderedLE (HigmanWord W) :=
  ⟨(wellQuasiOrdered_dominatedSubword_le (α := W)).onFun toList fun _ _ h ↦ h⟩

/-- Functorial `OrderEmbedding` on `Order.HigmanWord` induced by an `OrderEmbedding` `W ↪o V`. -/
def mapOrderEmbedding [Preorder W] [Preorder V] (e : W ↪o V) :
    HigmanWord W ↪o HigmanWord V where
  toFun u := ofList (u.toList.map e)
  inj' _ _ h := HigmanWord.ext (List.map_injective_iff.mpr e.injective (congrArg toList h))
  map_rel_iff' := dominatedSubword_map_iff e

/-- Functorial `OrderIso` on `Order.HigmanWord` induced by an `OrderIso` `W ≃o V`. -/
def mapOrderIso [Preorder W] [Preorder V] (e : W ≃o V) :
    HigmanWord W ≃o HigmanWord V where
  toFun u := ofList (u.toList.map e)
  invFun v := ofList (v.toList.map e.symm)
  left_inv u := HigmanWord.ext (by simp [Function.comp_def])
  right_inv v := HigmanWord.ext (by simp [Function.comp_def])
  map_rel_iff' := dominatedSubword_map_iff e.toRelEmbedding

end CarrierAPI

end HigmanWord

section HigmanWordBounds

/-- Over an empty alphabet `W`, `Order.HigmanWord W` has maximal order type `1`. -/
@[simp]
theorem maximalOrderType_higmanWord_of_isEmpty (W : Type u) [PartialOrder W]
    [WellQuasiOrderedLE W] [IsEmpty W] :
    maximalOrderType (HigmanWord W) = 1 := by
  let iso : HigmanWord W ≃o PUnit.{u + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ HigmanWord.ofList []
      left_inv := fun u ↦ Subsingleton.elim _ u
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u₁ u₂} ↦
        ⟨fun _ ↦ Subsingleton.elim (HigmanWord.ofList []) u₁ ▸ HigmanWord.nil_le u₂,
          fun _ ↦ le_rfl⟩ }
  rw [maximalOrderType_congr iso, maximalOrderType_of_linearOrder]
  simp

/-- Benchmark identity: `maximalOrderType (HigmanWord PEmpty) = 1`. -/
theorem maximalOrderType_higmanWord_pempty.{w} :
    maximalOrderType (HigmanWord PEmpty.{w + 1}) = 1 :=
  maximalOrderType_higmanWord_of_isEmpty PEmpty.{w + 1}

private lemma unique_list_eq_replicate {W : Type u} [Unique W] (u : List W) :
    u = List.replicate u.length default := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons, List.replicate_succ, Unique.eq_default a, ← ih]

private lemma dominatedSubword_replicate_of_le {W : Type u} [Preorder W] (a : W)
    {m n : ℕ} (h : m ≤ n) :
    DominatedSubword (· ≤ ·) (List.replicate m a) (List.replicate n a) := by
  induction h with
  | refl => exact DominatedSubword.refl _
  | step _ ih =>
    rw [List.replicate_succ]
    exact .cons_right a ih

private lemma unique_dominatedSubword_iff_length_le {W : Type u} [Preorder W] [Unique W]
    {u v : List W} :
    DominatedSubword (· ≤ ·) u v ↔ u.length ≤ v.length := by
  refine ⟨DominatedSubword.length_le, fun hlen ↦ ?_⟩
  rw [unique_list_eq_replicate u, unique_list_eq_replicate v]
  exact dominatedSubword_replicate_of_le default hlen

/-- Over a singleton alphabet `W` (`[Unique W]`), `Order.HigmanWord W` is order-isomorphic to `ℕ`
via word length and therefore has maximal order type `ω`. -/
theorem maximalOrderType_higmanWord_of_unique (W : Type u) [PartialOrder W]
    [WellQuasiOrderedLE W] [Unique W] :
    maximalOrderType (HigmanWord W) = ω := by
  let toIio (u : HigmanWord W) : Set.Iio (ω : Ordinal.{u}) :=
    ⟨(u.toList.length : Ordinal.{u}), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 _)⟩
  have hsurj : ∀ x : Set.Iio (ω : Ordinal.{u}), ∃ n : ℕ, (n : Ordinal.{u}) = x.1 :=
    fun x ↦ by
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Set.mem_Iio.mp x.2)
      exact ⟨n, hn.symm⟩
  let invIio (x : Set.Iio (ω : Ordinal.{u})) : HigmanWord W :=
    HigmanWord.ofList (List.replicate (hsurj x).choose default)
  let isoIio : HigmanWord W ≃o Set.Iio (ω : Ordinal.{u}) :=
    { toFun := toIio
      invFun := invIio
      left_inv := fun u ↦ HigmanWord.ext (by
        dsimp only [invIio, toIio, HigmanWord.toList_ofList]
        have hn : ((hsurj ⟨(u.toList.length : Ordinal.{u}),
            Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 _)⟩).choose : Ordinal.{u}) =
            (u.toList.length : Ordinal.{u}) :=
          (hsurj _).choose_spec
        rw [Nat.cast_inj.mp hn]
        exact (unique_list_eq_replicate u.toList).symm)
      right_inv := fun x ↦ Subtype.ext (by
        change (((HigmanWord.ofList (List.replicate (hsurj x).choose default)).toList.length : ℕ) :
          Ordinal.{u}) = x.1
        rw [HigmanWord.toList_ofList, List.length_replicate]
        exact (hsurj x).choose_spec)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change (u₁.toList.length : Ordinal.{u}) ≤ (u₂.toList.length : Ordinal.{u}) ↔ u₁ ≤ u₂
        rw [Nat.cast_le, HigmanWord.le_iff_dominatedSubword,
          unique_dominatedSubword_iff_length_le] }
  let isoToType : HigmanWord W ≃o (ω : Ordinal.{u}).ToType :=
    isoIio.trans Ordinal.ToType.mk
  rw [maximalOrderType_congr isoToType, maximalOrderType_of_linearOrder, Ordinal.type_toType]

/-- Benchmark identity: `maximalOrderType (HigmanWord PUnit) = ω`. -/
@[simp]
theorem maximalOrderType_higmanWord_punit.{w} :
    maximalOrderType (HigmanWord PUnit.{w + 1}) = ω :=
  maximalOrderType_higmanWord_of_unique PUnit.{w + 1}

private def splitNotDom {W : Type u} [LE W] (a : W) [DecidablePred (a ≤ ·)] (v : List W) :
    ∀ (u : List W), ¬ DominatedSubword (· ≤ ·) (a :: v) u →
      HigmanWord {x : W // ¬ a ≤ x} ⊕
        (HigmanWord {x : W // ¬ a ≤ x} × {x : W // a ≤ x} ×
          {z : HigmanWord W // ¬ HigmanWord.ofList v ≤ z})
  | [], _ => Sum.inl (HigmanWord.ofList [])
  | x :: xs, hu =>
    if hx : a ≤ x then
      Sum.inr (HigmanWord.ofList [], ⟨x, hx⟩,
        ⟨HigmanWord.ofList xs, fun hvs ↦ hu (.cons₂ hx hvs)⟩)
    else
      match splitNotDom a v xs (fun hxs ↦ hu (.cons_right x hxs)) with
      | Sum.inl p => Sum.inl (HigmanWord.ofList (⟨x, hx⟩ :: p.toList))
      | Sum.inr (p, b, s) => Sum.inr (HigmanWord.ofList (⟨x, hx⟩ :: p.toList), b, s)

private def reconstructNotDom {W : Type u} [LE W] (a : W) (v : List W) :
    HigmanWord {x : W // ¬ a ≤ x} ⊕
      (HigmanWord {x : W // ¬ a ≤ x} × {x : W // a ≤ x} ×
        {z : HigmanWord W // ¬ HigmanWord.ofList v ≤ z}) → List W
  | Sum.inl p => p.toList.map Subtype.val
  | Sum.inr (p, b, s) => p.toList.map Subtype.val ++ b.1 :: s.1.toList

private lemma reconstructNotDom_splitNotDom {W : Type u} [LE W] (a : W) [DecidablePred (a ≤ ·)]
    (v : List W) (u : List W) (hu : ¬ DominatedSubword (· ≤ ·) (a :: v) u) :
    reconstructNotDom a v (splitNotDom a v u hu) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [splitNotDom]
    split_ifs with hx
    · rfl
    · have ih' := ih (fun hxs ↦ hu (.cons_right x hxs))
      rcases hsp : splitNotDom a v xs (fun hxs ↦ hu (.cons_right x hxs)) with p | ⟨p, b, s⟩
      · rw [hsp] at ih'
        simp only [reconstructNotDom, HigmanWord.toList_ofList, List.map_cons]
        exact congrArg (x :: ·) ih'
      · rw [hsp] at ih'
        simp only [reconstructNotDom, HigmanWord.toList_ofList, List.map_cons, List.cons_append]
        exact congrArg (x :: ·) ih'

private lemma reconstructNotDom_mono {W : Type u} [Preorder W] (a : W) (v : List W)
    {t₁ t₂ : HigmanWord {x : W // ¬ a ≤ x} ⊕
      (HigmanWord {x : W // ¬ a ≤ x} × {x : W // a ≤ x} ×
        {z : HigmanWord W // ¬ HigmanWord.ofList v ≤ z})}
    (hle : t₁ ≤ t₂) :
    DominatedSubword (· ≤ ·) (reconstructNotDom a v t₁) (reconstructNotDom a v t₂) := by
  rcases t₁ with p₁ | ⟨p₁, b₁, s₁⟩ <;> rcases t₂ with p₂ | ⟨p₂, b₂, s₂⟩
  · have hp : p₁ ≤ p₂ := Sum.inl_le_inl_iff.mp hle
    exact DominatedSubword.map (φ := Subtype.val) (fun _ _ h ↦ h) hp
  · exact False.elim (Sum.not_inl_le_inr hle)
  · exact False.elim (Sum.not_inr_le_inl hle)
  · have hr := Sum.inr_le_inr_iff.mp hle
    have hp : DominatedSubword (· ≤ ·) p₁.toList p₂.toList := hr.1
    have hb : b₁.1 ≤ b₂.1 := hr.2.1
    have hs : DominatedSubword (· ≤ ·) s₁.1.toList s₂.1.toList := hr.2.2
    exact (DominatedSubword.map (φ := Subtype.val) (fun _ _ h ↦ h) hp).append
      (DominatedSubword.cons₂ (r := (· ≤ ·)) hb hs)

/-- **Schmidt's Higman Word Maximal Order Type Bound**: for every well-quasi-ordered partially
ordered set `W`, the maximal order type of `Order.HigmanWord W` satisfies
$$o(\mathrm{HigmanWord}(W)) \le \omega^{\omega^{o(W) + 1}}.$$ -/
theorem maximalOrderType_higmanWord_le (W : Type u) [PartialOrder W] [WellQuasiOrderedLE W] :
    maximalOrderType (HigmanWord W) ≤ ω ^ (ω ^ (maximalOrderType W + 1)) := by
  suffices ∀ (α : Ordinal.{u}) (V : Type u) [PartialOrder V] [WellQuasiOrderedLE V],
      maximalOrderType V = α → maximalOrderType (HigmanWord V) ≤ ω ^ (ω ^ (α + 1)) from
    this (maximalOrderType W) W rfl
  -- Step 1: Outer strong transfinite induction on `α = maximalOrderType V`.
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih_α =>
    intro V _ _ hV
    let Λ : Ordinal.{u} := ω ^ (ω ^ (α + 1))
    rw [maximalOrderType_eq_iSup_compl_Ici (HigmanWord V)]
    refine Ordinal.iSup_le fun u ↦ Order.add_one_le_of_lt ?_
    suffices ∀ w : List V, maximalOrderType {z : HigmanWord V // ¬ HigmanWord.ofList w ≤ z} < Λ by
      simpa only [HigmanWord.ofList_toList] using this u.toList
    -- Step 2: Inner structural induction on the forbidden word `w : List V`.
    intro w
    induction w with
    | nil =>
      have : IsEmpty {z : HigmanWord V // ¬ HigmanWord.ofList [] ≤ z} :=
        ⟨fun ⟨z, hz⟩ ↦ hz (HigmanWord.nil_le z)⟩
      rw [maximalOrderType_of_isEmpty]
      exact Ordinal.opow_pos _ Ordinal.omega0_pos
    | cons a v ih_v =>
      classical
      let Va := {x : V // ¬ a ≤ x}
      let Ia := {x : V // a ≤ x}
      let Cv := {z : HigmanWord V // ¬ HigmanWord.ofList v ≤ z}
      let Cav := {z : HigmanWord V // ¬ HigmanWord.ofList (a :: v) ≤ z}
      let Target := HigmanWord Va ⊕ (HigmanWord Va × Ia × Cv)
      let f (z : Cav) : Target := splitNotDom a v z.1.toList z.2
      let g : Target → List V := reconstructNotDom a v
      have hgf (z : Cav) : g (f z) = z.1.toList :=
        reconstructNotDom_splitNotDom a v z.1.toList z.2
      have hf_inj : Injective f := fun z₁ z₂ h ↦
        Subtype.ext (HigmanWord.ext ((hgf z₁).symm.trans ((congrArg g h).trans (hgf z₂))))
      have hf_refl : ∀ ⦃z₁ z₂ : Cav⦄, f z₁ ≤ f z₂ → z₁ ≤ z₂ := fun z₁ z₂ hle ↦ by
        change DominatedSubword (· ≤ ·) z₁.1.toList z₂.1.toList
        rw [← hgf z₁, ← hgf z₂]
        exact reconstructNotDom_mono a v hle
      -- Step 3: Bound `maximalOrderType Cav` by Hessenberg sum/product and close under `Λ`.
      have hCav_le : maximalOrderType Cav ≤
          Ordinal.nadd (maximalOrderType (HigmanWord Va))
            (Ordinal.nmul (maximalOrderType (HigmanWord Va))
              (Ordinal.nmul (maximalOrderType Ia) (maximalOrderType Cv))) := by
        calc maximalOrderType Cav
            ≤ maximalOrderType Target := maximalOrderType_le_of_injective_le_imp hf_inj hf_refl
          _ = Ordinal.nadd (maximalOrderType (HigmanWord Va))
                (maximalOrderType (HigmanWord Va × Ia × Cv)) :=
              maximalOrderType_sum _ _
          _ = Ordinal.nadd (maximalOrderType (HigmanWord Va))
                (Ordinal.nmul (maximalOrderType (HigmanWord Va))
                  (Ordinal.nmul (maximalOrderType Ia) (maximalOrderType Cv))) := by
              rw [maximalOrderType_prod, maximalOrderType_prod]
      let β := maximalOrderType Va
      have hβ_lt : β < α := hV ▸ maximalOrderType_compl_Ici_lt a
      have hβ1_lt : β + 1 < α + 1 := (Order.add_one_le_of_lt hβ_lt).trans_lt (lt_add_one α)
      have hWa_lt : maximalOrderType (HigmanWord Va) < Λ := by
        refine (ih_α β hβ_lt Va rfl).trans_lt ?_
        exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hβ1_lt)
      have hIa_lt : maximalOrderType Ia < Λ := by
        let embIa : Ia ↪o V := ⟨Function.Embedding.subtype _, Iff.rfl⟩
        have hIa_le : maximalOrderType Ia ≤ α :=
          hV ▸ maximalOrderType_le_of_orderEmbedding embIa
        have hα_lt : α < Λ :=
          (lt_add_one α).trans_le ((Ordinal.right_le_opow (α + 1) Ordinal.one_lt_omega0).trans
            (Ordinal.right_le_opow (ω ^ (α + 1)) Ordinal.one_lt_omega0))
        exact hIa_le.trans_lt hα_lt
      have hmul1_lt : Ordinal.nmul (maximalOrderType Ia) (maximalOrderType Cv) < Λ :=
        Ordinal.nmul_lt_omega0_opow_omega0_opow hIa_lt ih_v
      have hmul2_lt : Ordinal.nmul (maximalOrderType (HigmanWord Va))
          (Ordinal.nmul (maximalOrderType Ia) (maximalOrderType Cv)) < Λ :=
        Ordinal.nmul_lt_omega0_opow_omega0_opow hWa_lt hmul1_lt
      exact hCav_le.trans_lt (Ordinal.nadd_lt_omega0_opow hWa_lt hmul2_lt)

end HigmanWordBounds

/-! ### Part 2: Ranked Kruskal Terms $T(W_0, \dots, W_n)$ -/

/-- Ranked first-order Kruskal terms $T(W_0, \dots, W_n)$ over an arity-indexed family of symbol
types `W : Fin (n + 1) → Type u`: a term `.app k sym args` applies a `k`-ary symbol `sym : W k` to
a tuple `args : Fin k.val → KruskalTerm W` of `k.val` argument subterms. -/
inductive KruskalTerm {n : ℕ} (W : Fin (n + 1) → Type u) : Type u
  /-- Apply a symbol `sym : W k` of arity `k.val` to `args : Fin k.val → KruskalTerm W`. -/
  | app (k : Fin (n + 1)) (sym : W k) (args : Fin k.val → KruskalTerm W) : KruskalTerm W

namespace KruskalTerm

section TermStructure

variable {n : ℕ} {W : Fin (n + 1) → Type u}

/-- Root arity index `k : Fin (n + 1)` of a ranked Kruskal term. -/
@[expose]
def arity : KruskalTerm W → Fin (n + 1)
  | .app k _ _ => k

@[simp, grind =]
theorem arity_app (k : Fin (n + 1)) (sym : W k) (args : Fin k.val → KruskalTerm W) :
    (app k sym args).arity = k := rfl

/-- Syntactic node count (`size`) of a ranked Kruskal term. -/
@[expose]
def size : KruskalTerm W → ℕ
  | .app _ _ args => 1 + (List.ofFn fun i ↦ (args i).size).sum

@[simp, grind =]
theorem size_app (k : Fin (n + 1)) (sym : W k) (args : Fin k.val → KruskalTerm W) :
    (app k sym args).size = 1 + (List.ofFn fun i ↦ (args i).size).sum := rfl

/-- Every ranked Kruskal term has strictly positive size. -/
theorem size_pos (t : KruskalTerm W) : 0 < t.size := by
  cases t; simp

/-- Every immediate argument subterm `args i` has strictly smaller size than `app k sym args`. -/
theorem size_arg_lt (k : Fin (n + 1)) (sym : W k) (args : Fin k.val → KruskalTerm W)
    (i : Fin k.val) : (args i).size < (app k sym args).size := by
  rw [size_app]
  have hmem : (args i).size ∈ List.ofFn (fun j : Fin k.val ↦ (args j).size) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

/-- Homeomorphic ranked-term embedding on `Order.KruskalTerm W`: `app k a ts` embeds into
`app ℓ b us` when either `app k a ts` embeds into one of the immediate subterms `us i` (`subterm`)
or `k = ℓ`, `a ≤ b` in `W k`, and `ts i` embeds into `us i` for every argument position `i`
(`cong`). -/
inductive Embed [∀ k, LE (W k)] : KruskalTerm W → KruskalTerm W → Prop
  /-- Subterm rule: embed `t` into the `i`-th argument `us i` of `app ℓ b us`. -/
  | subterm {t : KruskalTerm W} {ℓ : Fin (n + 1)} {b : W ℓ} {us : Fin ℓ.val → KruskalTerm W}
      (i : Fin ℓ.val) : Embed t (us i) → Embed t (.app ℓ b us)
  /-- Arity-matching congruence rule: dominate the head symbol in `W k` and embed all `k.val`
  arguments coordinatewise. -/
  | cong {k : Fin (n + 1)} {a b : W k} {ts us : Fin k.val → KruskalTerm W} :
      a ≤ b → (∀ i : Fin k.val, Embed (ts i) (us i)) → Embed (.app k a ts) (.app k b us)

/-- Canonical `LE` instance on `Order.KruskalTerm W` given by `Order.KruskalTerm.Embed`. -/
instance instLE [∀ k, LE (W k)] : LE (KruskalTerm W) := ⟨Embed⟩

/-- Definitional equivalence between `(· ≤ ·)` and `Order.KruskalTerm.Embed`. -/
@[grind =]
theorem le_iff_embed [∀ k, LE (W k)] {t₁ t₂ : KruskalTerm W} :
    t₁ ≤ t₂ ↔ Embed t₁ t₂ := Iff.rfl

/-- Constructor-level characterization of `Order.KruskalTerm.Embed` between applications. -/
theorem embed_app_iff [∀ k, LE (W k)] {k ℓ : Fin (n + 1)} {a : W k} {b : W ℓ}
    {ts : Fin k.val → KruskalTerm W} {us : Fin ℓ.val → KruskalTerm W} :
    Embed (.app k a ts) (.app ℓ b us) ↔
      (∃ i : Fin ℓ.val, Embed (.app k a ts) (us i)) ∨
        ∃ h : k = ℓ, (h ▸ a) ≤ b ∧
          ∀ i : Fin k.val, Embed (ts i) (us (i.cast (congrArg Fin.val h))) := by
  constructor
  · intro h
    cases h with
    | subterm i hi => exact Or.inl ⟨i, hi⟩
    | cong hab hargs => exact Or.inr ⟨rfl, hab, hargs⟩
  · rintro (⟨i, hi⟩ | ⟨rfl, hab, hargs⟩)
    · exact .subterm i hi
    · exact .cong hab hargs

/-- Constructor-level characterization of `(· ≤ ·)` on `Order.KruskalTerm W`. -/
theorem app_le_app_iff [∀ k, LE (W k)] {k ℓ : Fin (n + 1)} {a : W k} {b : W ℓ}
    {ts : Fin k.val → KruskalTerm W} {us : Fin ℓ.val → KruskalTerm W} :
    app k a ts ≤ app ℓ b us ↔
      (∃ i : Fin ℓ.val, app k a ts ≤ us i) ∨
        ∃ h : k = ℓ, (h ▸ a) ≤ b ∧
          ∀ i : Fin k.val, ts i ≤ us (i.cast (congrArg Fin.val h)) :=
  embed_app_iff

/-- Two nullary constant terms (`k = 0`) satisfy `app 0 a ts ≤ app 0 b us` if and only if `a ≤ b`
in `W 0`. -/
@[simp, grind =]
theorem app_zero_le_app_zero_iff [∀ k, LE (W k)] {a b : W 0}
    {ts us : Fin (0 : Fin (n + 1)).val → KruskalTerm W} :
    app 0 a ts ≤ app 0 b us ↔ a ≤ b := by
  rw [app_le_app_iff]
  refine ⟨?_, fun hab ↦ Or.inr ⟨rfl, hab, fun i ↦ Fin.elim0 i⟩⟩
  rintro (⟨i, _⟩ | ⟨h, hab, _⟩)
  · exact Fin.elim0 i
  · have hrfl : h = rfl := rfl
    subst hrfl
    exact hab

/-- Canonical encoding of ranked Kruskal terms into finite labeled rose trees
`Order.RoseTree (Σ k : Fin (n + 1), W k)`. -/
@[expose]
def toRoseTree : KruskalTerm W → RoseTree (Σ k : Fin (n + 1), W k)
  | .app k a ts => .node ⟨k, a⟩ (List.ofFn fun i : Fin k.val ↦ toRoseTree (ts i))

@[simp, grind =]
theorem toRoseTree_app (k : Fin (n + 1)) (a : W k) (ts : Fin k.val → KruskalTerm W) :
    (app k a ts).toRoseTree = .node ⟨k, a⟩ (List.ofFn fun i : Fin k.val ↦ (ts i).toRoseTree) :=
  rfl

/-- `Order.KruskalTerm.toRoseTree` is injective. -/
theorem toRoseTree_injective : Injective (toRoseTree (W := W)) := by
  intro t₁
  induction t₁ with
  | app k a ts ih =>
    intro t₂ heq
    cases t₂ with
    | app ℓ b us =>
      rw [toRoseTree_app, toRoseTree_app, RoseTree.ext_iff] at heq
      rcases heq with ⟨hlbl, hcs⟩
      simp only [RoseTree.label_node, RoseTree.children_node] at hlbl hcs
      have hk : k = ℓ := congrArg Sigma.fst hlbl
      subst hk
      have ha : a = b := eq_of_heq (Sigma.mk.inj hlbl).2
      subst ha
      congr 1
      funext i
      exact ih i (congrFun (List.ofFn_inj.mp hcs) i)

/-- `Order.KruskalTerm.Embed` coincides with homeomorphic rose-tree embedding `Order.TreeEmbed`
over the disjoint-sum label order on `Σ k : Fin (n + 1), W k`. -/
theorem embed_iff_treeEmbed_toRoseTree [∀ k, LE (W k)] {t₁ t₂ : KruskalTerm W} :
    Embed t₁ t₂ ↔ TreeEmbed (· ≤ ·) t₁.toRoseTree t₂.toRoseTree := by
  induction t₂ generalizing t₁ with
  | app ℓ b us ih =>
    cases t₁ with
    | app k a ts =>
      rw [embed_app_iff, toRoseTree_app, toRoseTree_app, treeEmbed_node_right_iff]
      refine Iff.trans (or_congr ?_ ?_) or_comm
      · constructor
        · rintro ⟨i, hi⟩
          exact ⟨(us i).toRoseTree, List.mem_ofFn.mpr ⟨i, rfl⟩, (ih i).mp hi⟩
        · rintro ⟨c, hc, htc⟩
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
          exact ⟨i, (ih i).mpr htc⟩
      · constructor
        · rintro ⟨h, hab, hargs⟩
          subst h
          simp only [RoseTree.label_node, RoseTree.children_node]
          refine ⟨Sigma.mk_le_mk_iff.mpr hab, ?_⟩
          have hf₂ : List.Forall₂ (TreeEmbed (· ≤ ·))
              (List.ofFn fun j : Fin k.val ↦ (ts j).toRoseTree)
              (List.ofFn fun j : Fin k.val ↦ (us j).toRoseTree) := by
            rw [List.forall₂_iff_get]
            refine ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩
            simp only [List.get_eq_getElem, List.getElem_ofFn]
            have hi' : i < k.val := by simpa using hi₁
            exact (ih ⟨i, hi'⟩).mp (hargs ⟨i, hi'⟩)
          exact hf₂.dominatedSubword
        · intro ⟨hlbl, hcs⟩
          simp only [RoseTree.label_node, RoseTree.children_node] at hlbl hcs
          have hlbl' := Sigma.le_def.mp hlbl
          dsimp only at hlbl'
          rcases hlbl' with ⟨hk, hab⟩
          subst hk
          refine ⟨rfl, hab, fun i ↦ (ih i).mpr ?_⟩
          have hf₂ : List.Forall₂ (TreeEmbed (· ≤ ·))
              (List.ofFn fun j : Fin k.val ↦ (ts j).toRoseTree)
              (List.ofFn fun j : Fin k.val ↦ (us j).toRoseTree) :=
            forall₂_iff_dominatedSubword_and_length_eq.mpr ⟨hcs, by simp⟩
          rw [List.forall₂_iff_get] at hf₂
          have hget := hf₂.2 i.val (by simp) (by simp)
          simpa only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta] using hget

/-- `(· ≤ ·)` on `Order.KruskalTerm W` is equivalent to `Order.TreeEmbed (· ≤ ·)` on
`Order.KruskalTerm.toRoseTree`. -/
theorem le_iff_treeEmbed_toRoseTree [∀ k, LE (W k)] {t₁ t₂ : KruskalTerm W} :
    t₁ ≤ t₂ ↔ TreeEmbed (· ≤ ·) t₁.toRoseTree t₂.toRoseTree :=
  embed_iff_treeEmbed_toRoseTree

/-- Relation embedding from `(KruskalTerm W, Embed)` into
`(RoseTree (Σ k, W k), TreeEmbed (· ≤ ·))`. -/
def toRoseTreeRelEmbedding [∀ k, LE (W k)] :
    (Embed : KruskalTerm W → KruskalTerm W → Prop) ↪r
      (TreeEmbed (· ≤ ·) : RoseTree (Σ k, W k) → RoseTree (Σ k, W k) → Prop) where
  toFun := toRoseTree
  inj' := toRoseTree_injective
  map_rel_iff' := embed_iff_treeEmbed_toRoseTree.symm

/-- `Order.KruskalTerm W` forms a `Preorder` whenever each symbol type `W k` is a `Preorder`. -/
instance instPreorder [∀ k, Preorder (W k)] : Preorder (KruskalTerm W) where
  le := Embed
  lt t₁ t₂ := Embed t₁ t₂ ∧ ¬ Embed t₂ t₁
  le_refl t := embed_iff_treeEmbed_toRoseTree.mpr (TreeEmbed.refl t.toRoseTree)
  le_trans _ _ _ h₁₂ h₂₃ :=
    embed_iff_treeEmbed_toRoseTree.mpr
      (TreeEmbed.trans (embed_iff_treeEmbed_toRoseTree.mp h₁₂)
        (embed_iff_treeEmbed_toRoseTree.mp h₂₃))
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- `Order.KruskalTerm W` forms a `PartialOrder` whenever each symbol type `W k` is a
`PartialOrder`. -/
instance instPartialOrder [∀ k, PartialOrder (W k)] : PartialOrder (KruskalTerm W) where
  le_antisymm _ _ h₁₂ h₂₁ :=
    toRoseTree_injective
      (TreeEmbed.antisymm (embed_iff_treeEmbed_toRoseTree.mp h₁₂)
        (embed_iff_treeEmbed_toRoseTree.mp h₂₁))

/-- **Kruskal's Theorem for Ranked Terms**: whenever every symbol type `W k` (`k : Fin (n + 1)`) is
well-quasi-ordered, `Order.KruskalTerm W` is well-quasi-ordered. -/
instance instWellQuasiOrderedLE [∀ k, LE (W k)] [∀ k, WellQuasiOrderedLE (W k)] :
    WellQuasiOrderedLE (KruskalTerm W) :=
  ⟨toRoseTreeRelEmbedding.wellQuasiOrdered wellQuasiOrdered_treeEmbed_le⟩

/-- `Order.KruskalTerm.toRoseTree` as an `OrderEmbedding` into `Order.RoseTree (Σ k, W k)` equipped
with the homeomorphic tree-embedding preorder. -/
def toRoseTreeOrderEmbedding [∀ k, Preorder (W k)] :
    let _ : Preorder (RoseTree (Σ k : Fin (n + 1), W k)) :=
      { le := TreeEmbed (· ≤ ·)
        le_refl := TreeEmbed.refl
        le_trans := fun _ _ _ ↦ TreeEmbed.trans }
    KruskalTerm W ↪o RoseTree (Σ k : Fin (n + 1), W k) :=
  let _ : Preorder (RoseTree (Σ k : Fin (n + 1), W k)) :=
    { le := TreeEmbed (· ≤ ·)
      le_refl := TreeEmbed.refl
      le_trans := fun _ _ _ ↦ TreeEmbed.trans }
  { toFun := toRoseTree
    inj' := toRoseTree_injective
    map_rel_iff' := le_iff_treeEmbed_toRoseTree.symm }

end TermStructure

section PairInstances

/-- Arity-indexed `LE` family on the two-element signature `![W₀, W₁]`. -/
@[expose, instance_reducible]
def pairLE (W₀ W₁ : Type u) [h₀ : LE W₀] [h₁ : LE W₁] : ∀ k : Fin 2, LE (![W₀, W₁] k) :=
  Fin.cases h₀ (Fin.cases h₁ fun i ↦ Fin.elim0 i)

@[instance_reducible]
private def pairPreorder (W₀ W₁ : Type u) [h₀ : Preorder W₀] [h₁ : Preorder W₁] :
    ∀ k : Fin 2, Preorder (![W₀, W₁] k) :=
  Fin.cases h₀ (Fin.cases h₁ fun i ↦ Fin.elim0 i)

@[instance_reducible]
private def pairPartialOrder (W₀ W₁ : Type u) [h₀ : PartialOrder W₀] [h₁ : PartialOrder W₁] :
    ∀ k : Fin 2, PartialOrder (![W₀, W₁] k) :=
  Fin.cases h₀ (Fin.cases h₁ fun i ↦ Fin.elim0 i)

private lemma pairPreorder_toLE_eq (W₀ W₁ : Type u) [Preorder W₀] [Preorder W₁] :
    (fun k ↦ (pairPreorder W₀ W₁ k).toLE) = pairLE W₀ W₁ := by
  funext k
  rcases k with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · omega

private lemma pairPartialOrder_toLE_eq (W₀ W₁ : Type u) [PartialOrder W₀] [PartialOrder W₁] :
    (fun k ↦ (pairPartialOrder W₀ W₁ k).toLE) = pairLE W₀ W₁ := by
  funext k
  rcases k with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · omega

/-- Canonical `LE` instance on unary ranked Kruskal terms `Order.KruskalTerm ![W₀, W₁]`. -/
instance instLEPair (W₀ W₁ : Type u) [LE W₀] [LE W₁] : LE (KruskalTerm ![W₀, W₁]) :=
  @instLE 1 ![W₀, W₁] (pairLE W₀ W₁)

/-- Canonical `Preorder` instance on unary ranked Kruskal terms `Order.KruskalTerm ![W₀, W₁]`. -/
instance instPreorderPair (W₀ W₁ : Type u) [Preorder W₀] [Preorder W₁] :
    Preorder (KruskalTerm ![W₀, W₁]) where
  le := (instLEPair W₀ W₁).le
  lt t₁ t₂ := (instLEPair W₀ W₁).le t₁ t₂ ∧ ¬ (instLEPair W₀ W₁).le t₂ t₁
  le_refl t := by
    change @Embed 1 ![W₀, W₁] (pairLE W₀ W₁) t t
    rw [← pairPreorder_toLE_eq W₀ W₁]
    exact @le_refl _ (@instPreorder 1 ![W₀, W₁] (pairPreorder W₀ W₁)) t
  le_trans t₁ t₂ t₃ h₁₂ h₂₃ := by
    have h₁₂' : @Embed 1 ![W₀, W₁] (pairLE W₀ W₁) t₁ t₂ := h₁₂
    have h₂₃' : @Embed 1 ![W₀, W₁] (pairLE W₀ W₁) t₂ t₃ := h₂₃
    change @Embed 1 ![W₀, W₁] (pairLE W₀ W₁) t₁ t₃
    rw [← pairPreorder_toLE_eq W₀ W₁] at h₁₂' h₂₃' ⊢
    exact @le_trans _ (@instPreorder 1 ![W₀, W₁] (pairPreorder W₀ W₁)) t₁ t₂ t₃ h₁₂' h₂₃'
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Canonical `PartialOrder` instance on unary ranked Kruskal terms
`Order.KruskalTerm ![W₀, W₁]`. -/
instance instPartialOrderPair (W₀ W₁ : Type u) [PartialOrder W₀] [PartialOrder W₁] :
    PartialOrder (KruskalTerm ![W₀, W₁]) where
  toPreorder := instPreorderPair W₀ W₁
  le_antisymm t₁ t₂ h₁₂ h₂₁ := by
    have h₁₂' : @Embed 1 ![W₀, W₁] (pairLE W₀ W₁) t₁ t₂ := h₁₂
    have h₂₁' : @Embed 1 ![W₀, W₁] (pairLE W₀ W₁) t₂ t₁ := h₂₁
    rw [← pairPartialOrder_toLE_eq W₀ W₁] at h₁₂' h₂₁'
    exact @le_antisymm _ (@instPartialOrder 1 ![W₀, W₁] (pairPartialOrder W₀ W₁)) t₁ t₂ h₁₂' h₂₁'

/-- Canonical `WellQuasiOrderedLE` instance on unary ranked Kruskal terms
`Order.KruskalTerm ![W₀, W₁]`. -/
instance instWellQuasiOrderedLEPair (W₀ W₁ : Type u) [LE W₀] [LE W₁]
    [hw₀ : WellQuasiOrderedLE W₀] [hw₁ : WellQuasiOrderedLE W₁] :
    WellQuasiOrderedLE (KruskalTerm ![W₀, W₁]) :=
  let hw : ∀ k : Fin 2, @WellQuasiOrderedLE (![W₀, W₁] k) (pairLE W₀ W₁ k) :=
    Fin.cases hw₀ (Fin.cases hw₁ fun i ↦ Fin.elim0 i)
  @instWellQuasiOrderedLE 1 ![W₀, W₁] (pairLE W₀ W₁) hw

end PairInstances

end KruskalTerm

section UnaryKruskalTerms

private abbrev idx0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩

private abbrev idx1 : Fin 2 := ⟨1, Nat.one_lt_two⟩

private def unaryToPair {W₀ W₁ : Type u} : KruskalTerm ![W₀, W₁] → List W₁ × W₀
  | .app ⟨0, _⟩ c _ => ([], c)
  | .app ⟨1, _⟩ f args =>
    let p := unaryToPair (args ⟨0, Nat.zero_lt_one⟩)
    (f :: p.1, p.2)

private def pairToUnary {W₀ W₁ : Type u} : List W₁ → W₀ → KruskalTerm ![W₀, W₁]
  | [], c => .app idx0 c Fin.elim0
  | f :: w, c => .app idx1 f (fun _ ↦ pairToUnary w c)

private lemma unaryToPair_pairToUnary {W₀ W₁ : Type u} (w : List W₁) (c : W₀) :
    unaryToPair (pairToUnary w c) = (w, c) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    change (f :: (unaryToPair (pairToUnary w c)).1, (unaryToPair (pairToUnary w c)).2) =
      (f :: w, c)
    rw [ih]

private lemma pairToUnary_unaryToPair {W₀ W₁ : Type u} (t : KruskalTerm ![W₀, W₁]) :
    pairToUnary (unaryToPair t).1 (unaryToPair t).2 = t := by
  induction t with
  | app k sym args ih =>
    rcases k with ⟨_ | _ | k, hk⟩
    · change KruskalTerm.app idx0 sym Fin.elim0 = KruskalTerm.app idx0 sym args
      congr 1
      funext i
      exact Fin.elim0 i
    · change KruskalTerm.app idx1 sym
          (fun _ ↦ pairToUnary (unaryToPair (args ⟨0, Nat.zero_lt_one⟩)).1
            (unaryToPair (args ⟨0, Nat.zero_lt_one⟩)).2) =
        KruskalTerm.app idx1 sym args
      congr 1
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]
      exact ih ⟨0, Nat.zero_lt_one⟩
    · omega

private lemma pairToUnary_le_iff {W₀ W₁ : Type u} [Preorder W₀] [Preorder W₁]
    (w₁ w₂ : List W₁) (c₁ c₂ : W₀) :
    pairToUnary w₁ c₁ ≤ pairToUnary w₂ c₂ ↔
      DominatedSubword (· ≤ ·) w₁ w₂ ∧ c₁ ≤ c₂ := by
  let instVec : ∀ k : Fin 2, LE (![W₀, W₁] k) := KruskalTerm.pairLE W₀ W₁
  induction w₂ generalizing w₁ with
  | nil =>
    cases w₁ with
    | nil =>
      refine (@KruskalTerm.embed_app_iff 1 ![W₀, W₁] instVec idx0 idx0 c₁ c₂
        Fin.elim0 Fin.elim0).trans ?_
      rw [dominatedSubword_nil_right_iff]
      refine ⟨?_, fun ⟨_, hc⟩ ↦ Or.inr ⟨rfl, hc, fun i ↦ Fin.elim0 i⟩⟩
      rintro (⟨i, _⟩ | ⟨h, hc, _⟩)
      · exact Fin.elim0 i
      · have hrfl : h = rfl := rfl
        subst hrfl
        exact ⟨rfl, hc⟩
    | cons f₁ u₁ =>
      refine (@KruskalTerm.embed_app_iff 1 ![W₀, W₁] instVec idx1 idx0 f₁ c₂
        (fun _ ↦ pairToUnary u₁ c₁) Fin.elim0).trans ?_
      rw [dominatedSubword_nil_right_iff]
      refine ⟨?_, fun ⟨h, _⟩ ↦ by nomatch h⟩
      rintro (⟨i, _⟩ | ⟨h, _⟩)
      · exact Fin.elim0 i
      · nomatch h
  | cons f₂ u₂ ih =>
    cases w₁ with
    | nil =>
      refine (@KruskalTerm.embed_app_iff 1 ![W₀, W₁] instVec idx0 idx1 c₁ f₂
        Fin.elim0 (fun _ ↦ pairToUnary u₂ c₂)).trans ?_
      simp only [dominatedSubword_nil_left, true_and]
      constructor
      · rintro (⟨_, hi⟩ | ⟨h, _⟩)
        · exact ((ih []).mp hi).2
        · nomatch h
      · intro hc
        exact Or.inl ⟨⟨0, Nat.zero_lt_one⟩, (ih []).mpr ⟨dominatedSubword_nil_left _ u₂, hc⟩⟩
    | cons f₁ u₁ =>
      refine (@KruskalTerm.embed_app_iff 1 ![W₀, W₁] instVec idx1 idx1 f₁ f₂
        (fun _ ↦ pairToUnary u₁ c₁) (fun _ ↦ pairToUnary u₂ c₂)).trans ?_
      rw [dominatedSubword_cons_cons_iff]
      constructor
      · rintro (⟨_, hi⟩ | ⟨h, hf, hargs⟩)
        · obtain ⟨hsub, hc⟩ := (ih (f₁ :: u₁)).mp hi
          exact ⟨Or.inr hsub, hc⟩
        · have hrfl : h = rfl := rfl
          subst hrfl
          obtain ⟨hsub, hc⟩ := (ih u₁).mp (hargs ⟨0, Nat.zero_lt_one⟩)
          exact ⟨Or.inl ⟨hf, hsub⟩, hc⟩
      · rintro ⟨⟨hf, hsub⟩ | hsub, hc⟩
        · exact Or.inr ⟨rfl, hf, fun _ ↦ (ih u₁).mpr ⟨hsub, hc⟩⟩
        · exact Or.inl ⟨⟨0, Nat.zero_lt_one⟩, (ih (f₁ :: u₁)).mpr ⟨hsub, hc⟩⟩

/-- **Unary Ranked-Term Order Isomorphism**: for $n = 1$, the ranked Kruskal term poset
`Order.KruskalTerm ![W₀, W₁]` over nullary constants `W₀` and unary function symbols `W₁` is
order-isomorphic to `Order.HigmanWord W₁ × W₀` via $f_1(f_2(\dots(c)\dots)) \mapsto
([f_1, f_2, \dots], c)$. -/
def kruskalTermOneOrderIso (W₀ W₁ : Type u) [Preorder W₀] [Preorder W₁] :
    KruskalTerm ![W₀, W₁] ≃o HigmanWord W₁ × W₀ where
  toFun t := (HigmanWord.ofList (unaryToPair t).1, (unaryToPair t).2)
  invFun p := pairToUnary p.1.toList p.2
  left_inv t := by
    dsimp only [HigmanWord.toList_ofList]
    exact pairToUnary_unaryToPair t
  right_inv p := by
    rcases p with ⟨w, c⟩
    dsimp only
    rw [unaryToPair_pairToUnary]
    exact Prod.ext (HigmanWord.ofList_toList w) rfl
  map_rel_iff' := fun {t₁ t₂} ↦ by
    change HigmanWord.ofList (unaryToPair t₁).1 ≤ HigmanWord.ofList (unaryToPair t₂).1 ∧
        (unaryToPair t₁).2 ≤ (unaryToPair t₂).2 ↔ t₁ ≤ t₂
    rw [HigmanWord.ofList_le_ofList_iff, ← pairToUnary_le_iff,
      pairToUnary_unaryToPair, pairToUnary_unaryToPair]

/-- Exact maximal order type formula for unary ranked Kruskal terms $T(W_0, W_1)$. -/
@[simp]
theorem maximalOrderType_kruskalTerm_one (W₀ W₁ : Type u) [PartialOrder W₀] [PartialOrder W₁]
    [WellQuasiOrderedLE W₀] [WellQuasiOrderedLE W₁] :
    maximalOrderType (KruskalTerm ![W₀, W₁]) =
      Ordinal.nmul (maximalOrderType (HigmanWord W₁)) (maximalOrderType W₀) := by
  rw [maximalOrderType_congr (kruskalTermOneOrderIso W₀ W₁), maximalOrderType_prod]

/-- Upper bound on the maximal order type of unary ranked Kruskal terms $T(W_0, W_1)$ combining
`Order.kruskalTermOneOrderIso`, `Order.maximalOrderType_prod`, and Schmidt's bound
`Order.maximalOrderType_higmanWord_le`. -/
theorem maximalOrderType_kruskalTerm_one_le (W₀ W₁ : Type u) [PartialOrder W₀] [PartialOrder W₁]
    [WellQuasiOrderedLE W₀] [WellQuasiOrderedLE W₁] :
    maximalOrderType (KruskalTerm ![W₀, W₁]) ≤
      Ordinal.nmul (ω ^ (ω ^ (maximalOrderType W₁ + 1))) (maximalOrderType W₀) := by
  rw [maximalOrderType_kruskalTerm_one]
  exact Ordinal.nmul_le_nmul_right (maximalOrderType W₀) (maximalOrderType_higmanWord_le W₁)

end UnaryKruskalTerms

section Witnesses

/-- Concrete positive witness on `Order.HigmanWord ℕ`: `ofList [1, 3] ≤ ofList [0, 2, 5]`. -/
theorem higmanWord_le_nat_witness :
    (HigmanWord.ofList [1, 3] : HigmanWord ℕ) ≤ HigmanWord.ofList [0, 2, 5] :=
  dominatedSubword_le_nat_witness

/-- Concrete negative witness on `Order.HigmanWord ℕ`: `¬ (ofList [4, 1] ≤ ofList [2, 5])`. -/
theorem not_higmanWord_le_nat_witness :
    ¬ ((HigmanWord.ofList [4, 1] : HigmanWord ℕ) ≤ HigmanWord.ofList [2, 5]) :=
  not_dominatedSubword_le_nat_witness

/-- Subterm-embedding witness on ranked Kruskal terms over `(Fin 3 → Type)` with `ℕ`-labeled
constants, unary symbols, and binary symbols. -/
theorem kruskalTerm_subterm_le_witness :
    let W : Fin 3 → Type := fun _ ↦ ℕ
    let c : KruskalTerm W := .app 0 2 Fin.elim0
    let u : KruskalTerm W := .app 1 5 (fun _ ↦ c)
    let b : KruskalTerm W := .app 2 0 ![.app 0 1 Fin.elim0, u]
    c ≤ b := by
  intro W c u
  exact KruskalTerm.Embed.subterm (ℓ := (2 : Fin 3)) ⟨1, by decide⟩
    (KruskalTerm.Embed.subterm (ℓ := (1 : Fin 3)) ⟨0, by decide⟩ (le_refl c))

/-- Arity-matching congruence witness on binary ranked Kruskal terms over `ℕ`. -/
theorem kruskalTerm_cong_le_witness :
    let W : Fin 3 → Type := fun _ ↦ ℕ
    let t₁ : KruskalTerm W := .app 2 1 ![.app 0 2 Fin.elim0, .app 0 4 Fin.elim0]
    let t₂ : KruskalTerm W := .app 2 3 ![.app 0 3 Fin.elim0, .app 0 5 Fin.elim0]
    t₁ ≤ t₂ := by
  intro W
  refine KruskalTerm.Embed.cong (by decide) fun i ↦ ?_
  rcases i with ⟨_ | _ | i, hi⟩
  · exact KruskalTerm.Embed.cong (by decide) fun j ↦ Fin.elim0 j
  · exact KruskalTerm.Embed.cong (by decide) fun j ↦ Fin.elim0 j
  · omega

/-- Negative comparison witness on binary ranked Kruskal terms over `ℕ`: swapping left and right
arguments breaks ordered congruence embedding. -/
theorem not_kruskalTerm_le_witness :
    let W : Fin 3 → Type := fun _ ↦ ℕ
    let t₁ : KruskalTerm W := .app 2 0 ![.app 0 4 Fin.elim0, .app 0 1 Fin.elim0]
    let t₂ : KruskalTerm W := .app 2 5 ![.app 0 2 Fin.elim0, .app 0 5 Fin.elim0]
    ¬ (t₁ ≤ t₂) := by
  intro W t₁ t₂ h
  rcases KruskalTerm.app_le_app_iff.mp h with ⟨i, hi⟩ | ⟨hEq, _, hargs⟩
  · rcases i with ⟨_ | _ | i, hi_lt⟩
    · rcases KruskalTerm.app_le_app_iff.mp hi with ⟨j, _⟩ | ⟨hEq, _⟩
      · exact Fin.elim0 j
      · nomatch hEq
    · rcases KruskalTerm.app_le_app_iff.mp hi with ⟨j, _⟩ | ⟨hEq, _⟩
      · exact Fin.elim0 j
      · nomatch hEq
    · omega
  · have hrfl : hEq = rfl := rfl
    subst hrfl
    have h0 := hargs ⟨0, by decide⟩
    change KruskalTerm.app (W := W) 0 (4 : ℕ) Fin.elim0 ≤
      KruskalTerm.app (W := W) 0 (2 : ℕ) Fin.elim0 at h0
    have h42 : (4 : ℕ) ≤ 2 := KruskalTerm.app_zero_le_app_zero_iff.mp h0
    omega

/-- Non-vacuity witness exhibiting a strict inequality `t₁ < t₂` on ranked Kruskal terms. -/
theorem exists_nontrivial_kruskalTerm_lt :
    ∃ t₁ t₂ : KruskalTerm (fun _ : Fin 3 ↦ ℕ), t₁ < t₂ := by
  let W : Fin 3 → Type := fun _ ↦ ℕ
  let t₁ : KruskalTerm W := .app 0 0 Fin.elim0
  let t₂ : KruskalTerm W := .app 0 1 Fin.elim0
  refine ⟨t₁, t₂, lt_of_le_of_ne ?_ ?_⟩
  · exact KruskalTerm.app_zero_le_app_zero_iff.mpr (by decide)
  · intro h
    have hle : t₂ ≤ t₁ := h ▸ le_rfl
    have h10 : (1 : ℕ) ≤ 0 := KruskalTerm.app_zero_le_app_zero_iff.mp hle
    exact Nat.not_succ_le_zero 0 h10

end Witnesses

end Order
