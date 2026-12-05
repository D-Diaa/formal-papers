/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.OmegaCategory.OmegaPlusCat
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.Set.Card

/-!
# Strict Three-Categories of Monotone Order Traces

This module constructs the single-sorted strict $3$-category of monotone order traces over any
nonempty partially ordered set `W`, establishes its strict non-identity preservation law across
all compositions, and proves well-foundedness and quantitative finite-chain bounds for strict
$2$-cell reductions:
1. **Strict Non-Identity Preservation
   (`PaperLib.CategoryTheory.StreetOmegaPlusCat.PreservesStrictNonId`)**:
   `PreservesStrictNonId D n` states that no $k$-composite ($k \le n$) of a non-$n$-cell collapses
   to an $n$-cell.
2. **Order-Trace Cells and Strictly Pointwise Order (`OrderTraceCell`, `OrderTraceMap`)**:
   Cells `PaperLib.CategoryTheory.OrderTraceCell W` carry `arity : ℕ` and strictly monotone
   self-maps `srcMap, tgtMap` of `Fin arity → W` with `tgtMap = srcMap ∨ ∀ x, tgtMap x < srcMap x`.
   For `[Nonempty W]`, `<₂` (`PaperLib.CategoryTheory.OrderTraceCell.StrictPtwLT`) is irreflexive
   and asymmetric, equipping bundled $2$-cells `PaperLib.CategoryTheory.OrderTraceMap W n` with a
   genuine `PartialOrder`.
3. **Single-Sorted Strict $3$-Category (`orderTraceCat`, `orderTraceCatObj`)**:
   Cartesian wire product (`comp 0`), sequential composition (`comp 1`), and vertical reduction
   transitivity (`comp 2`) form `PaperLib.CategoryTheory.orderTraceCat W` with
   `CategoryTheory.IsStrictNCat 3 (orderTraceCat W)`, bundled object
   `PaperLib.CategoryTheory.orderTraceCatObj W : CategoryTheory.StrictNCat.{u} 3`, and
   `PaperLib.CategoryTheory.orderTraceCat_preservesStrictNonId`.
4. **Well-Foundedness, Finite-Chain Cardinality Bounds, and `ℕ` Witnesses**:
   Under `[WellFoundedLT W]`, `<₂` on `OrderTraceMap W n` is well-founded
   (`PaperLib.CategoryTheory.orderTrace_lt₂_wellFounded`). Under finite strict initial segments
   `{ w : W | w < w₀ }.Finite`, every $m$-step `<₂`-decreasing chain satisfies
   `m ≤ { y : Fin n → W | y < c 0 x₀ }.ncard` and
   `m + 1 ≤ ∏ i : Fin n, ({ w : W | w < c 0 x₀ i }.ncard + 1)`, with sharpness and wire-swap
   whiskering witnesses on `orderTraceCat ℕ`.

## Main definitions

- `PaperLib.CategoryTheory.StreetOmegaPlusCat.PreservesStrictNonId`: strict non-identity
  preservation predicate under $k$-composition ($k \le n$).
- `PaperLib.CategoryTheory.OrderTraceCell`,
  `PaperLib.CategoryTheory.OrderTraceCell.StrictPtwLT`,
  `PaperLib.CategoryTheory.OrderTraceCell.StrictPtwLE`,
  `PaperLib.CategoryTheory.OrderTraceCell.castArity`,
  `PaperLib.CategoryTheory.OrderTraceCell.prodMap`: monotone order-trace cells and strictly
  pointwise order relations.
- `PaperLib.CategoryTheory.OrderTraceCell.idZero`, `PaperLib.CategoryTheory.OrderTraceCell.idOne`,
  `PaperLib.CategoryTheory.OrderTraceCell.idTwo`,
  `PaperLib.CategoryTheory.OrderTraceCell.compZero`,
  `PaperLib.CategoryTheory.OrderTraceCell.compOne`,
  `PaperLib.CategoryTheory.OrderTraceCell.compTwo`: cell identities and levelwise compositions.
- `PaperLib.CategoryTheory.orderTraceCat`,
  `PaperLib.CategoryTheory.instIsStrictNCatOrderTraceCat`,
  `PaperLib.CategoryTheory.orderTraceCatObj`: single-sorted strict $3$-category structure and
  bundled object in `StrictNCat.{u} 3`.
- `PaperLib.CategoryTheory.OrderTraceMap`,
  `PaperLib.CategoryTheory.OrderTraceMap.instPartialOrder`,
  `PaperLib.CategoryTheory.OrderTraceMap.instWellFoundedLT`: bundled $2$-cells with strictly
  pointwise partial order and well-foundedness.

## Main results

- `PaperLib.CategoryTheory.OrderTraceCell.ext`,
  `PaperLib.CategoryTheory.OrderTraceCell.fun_heq_of_arity_eq`: extensionality criteria for
  order-trace cells.
- `PaperLib.CategoryTheory.orderTraceCat_preservesStrictNonId`: strict non-identity preservation
  at dimension $2$ in `orderTraceCat W`.
- `PaperLib.CategoryTheory.orderTrace_lt₂_wellFounded`,
  `PaperLib.CategoryTheory.orderTrace_ncard_pi_le`,
  `PaperLib.CategoryTheory.orderTrace_ncard_pi_lt`,
  `PaperLib.CategoryTheory.orderTrace_chain_length_le_ncard`,
  `PaperLib.CategoryTheory.orderTrace_chain_length_add_one_le_prod`: well-foundedness and
  quantitative initial-segment chain bounds.
- `PaperLib.CategoryTheory.not_isStrictNCat_two_orderTraceCat_nat`,
  `PaperLib.CategoryTheory.natShift_chain_length_eq_ncard`,
  `PaperLib.CategoryTheory.not_isNCell_two_natSwapWhisker`: non-degeneracy, bound sharpness, and
  wire-swap whiskering witnesses over `ℕ`.

## References

- Y. Guiraud, *Termination orders for three-dimensional rewriting*, J. Pure Appl. Algebra **207**
  (2006), no. 2, 341–371, DOI: 10.1016/j.jpaa.2005.10.011.
- F. Métayer, *Resolutions by polygraphs*, Theory Appl. Categ. **11** (2003), 148–184,
  DOI: 10.70930/tac/867l8axg.
- R. Street, *The algebra of oriented simplexes*, J. Pure Appl. Algebra **49** (1987), no. 3,
  283–335, DOI: 10.1016/0022-4049(87)90137-x.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe u

namespace StreetOmegaPlusCat

variable {C : Type*}

/-- Predicate on a single-sorted $\omega^+$-category `D` at dimension `n` asserting that strict
non-$n$-cells are preserved under every $k$-composition for $k \le n$; contrapositively, whenever
$k \le n$ and `D.comp k a b h` is an $n$-cell, both `a` and `b` are $n$-cells. -/
@[expose]
def PreservesStrictNonId (D : StreetOmegaPlusCat C) (n : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ n → ∀ ⦃a b : C⦄ (h : D.src k a = D.tgt k b),
    D.IsNCell n (D.comp k a b h) → D.IsNCell n a ∧ D.IsNCell n b

lemma preservesStrictNonId_def (D : StreetOmegaPlusCat C) (n : ℕ) :
    PreservesStrictNonId D n = (∀ ⦃k : ℕ⦄, k ≤ n → ∀ ⦃a b : C⦄ (h : D.src k a = D.tgt k b),
      D.IsNCell n (D.comp k a b h) → D.IsNCell n a ∧ D.IsNCell n b) := rfl

lemma preservesStrictNonId_iff (D : StreetOmegaPlusCat C) (n : ℕ) :
    PreservesStrictNonId D n ↔ ∀ ⦃k : ℕ⦄, k ≤ n → ∀ ⦃a b : C⦄ (h : D.src k a = D.tgt k b),
      D.IsNCell n (D.comp k a b h) → D.IsNCell n a ∧ D.IsNCell n b := Iff.rfl

lemma PreservesStrictNonId.isNCell_comp_iff {D : StreetOmegaPlusCat C} {n k : ℕ}
    (hD : PreservesStrictNonId D n) (hk : k ≤ n) {a b : C} (h : D.src k a = D.tgt k b) :
    D.IsNCell n (D.comp k a b h) ↔ D.IsNCell n a ∧ D.IsNCell n b :=
  ⟨hD hk h, fun ⟨ha, hb⟩ ↦ D.isNCell_comp k ha hb h⟩

/-- Left composition with a non-$n$-cell at level $k \le n$ yields a non-$n$-cell. -/
lemma PreservesStrictNonId.not_isNCell_comp_left {D : StreetOmegaPlusCat C} {n k : ℕ}
    (hD : PreservesStrictNonId D n) (hk : k ≤ n) {a b : C} (h : D.src k a = D.tgt k b)
    (ha : ¬ D.IsNCell n a) : ¬ D.IsNCell n (D.comp k a b h) := fun hc ↦ ha (hD hk h hc).1

/-- Right composition with a non-$n$-cell at level $k \le n$ yields a non-$n$-cell. -/
lemma PreservesStrictNonId.not_isNCell_comp_right {D : StreetOmegaPlusCat C} {n k : ℕ}
    (hD : PreservesStrictNonId D n) (hk : k ≤ n) {a b : C} (h : D.src k a = D.tgt k b)
    (hb : ¬ D.IsNCell n b) : ¬ D.IsNCell n (D.comp k a b h) := fun hc ↦ hb (hD hk h hc).2

end StreetOmegaPlusCat

/-- A cell in the single-sorted strict $3$-category of monotone order traces over a partially
ordered carrier `W`, carrying `arity : ℕ` and strictly monotone maps `srcMap, tgtMap` on
`Fin arity → W` with `tgtMap = srcMap` or `∀ x, tgtMap x < srcMap x`. -/
structure OrderTraceCell (W : Type u) [PartialOrder W] : Type u where
  /-- Cartesian wire arity $n \in \mathbb{N}$ of the cell. -/
  arity : ℕ
  /-- Source strictly monotone map `(Fin arity → W) → (Fin arity → W)`. -/
  srcMap : (Fin arity → W) → (Fin arity → W)
  /-- Target strictly monotone map `(Fin arity → W) → (Fin arity → W)`. -/
  tgtMap : (Fin arity → W) → (Fin arity → W)
  /-- Strict monotonicity of `srcMap` under the product partial order on `Fin arity → W`. -/
  srcMono : StrictMono srcMap
  /-- Strict monotonicity of `tgtMap` under the product partial order on `Fin arity → W`. -/
  tgtMono : StrictMono tgtMap
  /-- Either `tgtMap = srcMap` or `tgtMap` is strictly smaller than `srcMap` at every tuple. -/
  le_ptw : tgtMap = srcMap ∨ ∀ x, tgtMap x < srcMap x

namespace OrderTraceCell

section BareType

variable {W : Type u} {m n : ℕ}

/-- Heterogeneous equality criterion for wire-tuple maps across equal arities `h : m = n`. -/
lemma fun_heq_of_arity_eq {F : (Fin m → W) → (Fin m → W)} {G : (Fin n → W) → (Fin n → W)}
    (h : m = n) (heq : ∀ (x : Fin m → W) (i : Fin m),
      F x i = G (x ∘ Fin.cast h.symm) (Fin.cast h i)) : HEq F G := by
  subst h; exact heq_of_eq (funext fun x ↦ funext fun i ↦ heq x i)

/-- Transport a self-map of `Fin m → W` along an arity equality `h : m = n`. -/
@[expose]
def castArity (h : m = n) (f : (Fin m → W) → (Fin m → W)) : (Fin n → W) → (Fin n → W) :=
  fun x ↦ f (x ∘ Fin.cast h) ∘ Fin.cast h.symm

lemma castArity_def (h : m = n) (f : (Fin m → W) → (Fin m → W)) :
    castArity h f = fun x ↦ f (x ∘ Fin.cast h) ∘ Fin.cast h.symm := rfl

@[simp, grind =] lemma castArity_rfl (f : (Fin n → W) → (Fin n → W)) : castArity rfl f = f := rfl

@[simp, grind =] lemma castArity_apply (h : m = n) (f : (Fin m → W) → (Fin m → W))
    (x : Fin n → W) (i : Fin n) :
    castArity h f x i = f (x ∘ Fin.cast h) (Fin.cast h.symm i) := rfl

lemma castArity_heq (h : m = n) (f : (Fin m → W) → (Fin m → W)) : HEq (castArity h f) f := by
  subst h; rfl

@[simp, grind =] lemma castArity_id (h : m = n) :
    castArity h (_root_.id : (Fin m → W) → (Fin m → W)) = _root_.id := by subst h; rfl

lemma eq_castArity_of_heq {f : (Fin m → W) → (Fin m → W)} {g : (Fin n → W) → (Fin n → W)}
    (h : m = n) (hfg : HEq f g) : f = castArity h.symm g := by subst h; exact eq_of_heq hfg

/-- Cartesian product of wire-tuple self-maps (`f` on `[0, m)` and `g` on `[m, m + n)`). -/
@[expose]
def prodMap (f : (Fin m → W) → (Fin m → W)) (g : (Fin n → W) → (Fin n → W)) :
    (Fin (m + n) → W) → (Fin (m + n) → W) :=
  fun x ↦ Fin.append (f (fun i ↦ x (Fin.castAdd n i))) (g (fun j ↦ x (Fin.natAdd m j)))

lemma prodMap_def (f : (Fin m → W) → (Fin m → W)) (g : (Fin n → W) → (Fin n → W)) :
    prodMap f g =
      fun x ↦ Fin.append (f (fun i ↦ x (Fin.castAdd n i))) (g (fun j ↦ x (Fin.natAdd m j))) := rfl

@[simp, grind =] lemma prodMap_apply_castAdd (f : (Fin m → W) → (Fin m → W))
    (g : (Fin n → W) → (Fin n → W)) (x : Fin (m + n) → W) (i : Fin m) :
    prodMap f g x (Fin.castAdd n i) = f (fun k ↦ x (Fin.castAdd n k)) i := Fin.append_left _ _ i

@[simp, grind =] lemma prodMap_apply_natAdd (f : (Fin m → W) → (Fin m → W))
    (g : (Fin n → W) → (Fin n → W)) (x : Fin (m + n) → W) (j : Fin n) :
    prodMap f g x (Fin.natAdd m j) = g (fun k ↦ x (Fin.natAdd m k)) j := Fin.append_right _ _ j

@[simp, grind =] lemma prodMap_append (f : (Fin m → W) → (Fin m → W))
    (g : (Fin n → W) → (Fin n → W)) (u : Fin m → W) (v : Fin n → W) :
    prodMap f g (Fin.append u v) = Fin.append (f u) (g v) := by
  have hu : (fun i ↦ Fin.append u v (Fin.castAdd n i)) = u := funext (Fin.append_left u v)
  have hv : (fun j ↦ Fin.append u v (Fin.natAdd m j)) = v := funext (Fin.append_right u v)
  dsimp only [prodMap]; rw [hu, hv]

@[simp, grind =] lemma prodMap_id (m n : ℕ) :
    prodMap (_root_.id : (Fin m → W) → (Fin m → W)) (_root_.id : (Fin n → W) → (Fin n → W)) =
      _root_.id :=
  funext fun _ ↦ funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))

lemma prodMap_comp (f₁ f₂ : (Fin m → W) → (Fin m → W)) (g₁ g₂ : (Fin n → W) → (Fin n → W)) :
    prodMap (f₁ ∘ f₂) (g₁ ∘ g₂) = prodMap f₁ g₁ ∘ prodMap f₂ g₂ :=
  funext fun _ ↦ funext (Fin.addCases
    (fun i ↦ by simp only [Function.comp_apply, prodMap_apply_castAdd])
    (fun j ↦ by simp only [Function.comp_apply, prodMap_apply_natAdd]))

private lemma prodMap_zero_left_heq (f : (Fin 0 → W) → (Fin 0 → W))
    (g : (Fin n → W) → (Fin n → W)) : HEq (prodMap f g) g := by
  refine fun_heq_of_arity_eq (Nat.zero_add n) fun x ↦
    Fin.addCases (fun i₀ ↦ Fin.elim0 i₀) fun j ↦ ?_
  rw [prodMap_apply_natAdd, (funext fun k ↦ congrArg x (Fin.ext (Nat.zero_add k.1)) :
    (fun k ↦ x (Fin.natAdd 0 k)) = x ∘ Fin.cast (Nat.zero_add n).symm),
    ← (Fin.ext (Nat.zero_add j.1).symm : j = Fin.cast (Nat.zero_add n) (Fin.natAdd 0 j))]

private lemma prodMap_zero_right_heq (f : (Fin m → W) → (Fin m → W))
    (g : (Fin 0 → W) → (Fin 0 → W)) : HEq (prodMap f g) f := by
  refine fun_heq_of_arity_eq (Nat.add_zero m) fun x ↦
    Fin.addCases (fun i₀ ↦ ?_) fun j₀ ↦ Fin.elim0 j₀
  rw [prodMap_apply_castAdd, (funext fun _ ↦ congrArg x (Fin.ext rfl) :
    (fun k ↦ x (Fin.castAdd 0 k)) = x ∘ Fin.cast (Nat.add_zero m).symm),
    ← (Fin.ext rfl : i₀ = Fin.cast (Nat.add_zero m) (Fin.castAdd 0 i₀))]

private lemma prodMap_assoc_heq {p q r : ℕ} (f : (Fin p → W) → (Fin p → W))
    (g : (Fin q → W) → (Fin q → W)) (k : (Fin r → W) → (Fin r → W)) :
    HEq (prodMap (prodMap f g) k) (prodMap f (prodMap g k)) := by
  refine fun_heq_of_arity_eq (Nat.add_assoc p q r) fun x ↦ Fin.addCases (fun ij ↦ ?_) (fun l ↦ ?_)
  · rw [prodMap_apply_castAdd]; refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) ij
    · rw [prodMap_apply_castAdd, (Fin.ext rfl : Fin.cast (Nat.add_assoc p q r)
        (Fin.castAdd r (Fin.castAdd q i₀)) = Fin.castAdd (q + r) i₀), prodMap_apply_castAdd]
      exact congrFun (congrArg f (funext fun _ ↦ congrArg x (Fin.ext rfl))) i₀
    · rw [prodMap_apply_natAdd, (Fin.ext rfl : Fin.cast (Nat.add_assoc p q r)
        (Fin.castAdd r (Fin.natAdd p j₀)) = Fin.natAdd p (Fin.castAdd r j₀)),
        prodMap_apply_natAdd, prodMap_apply_castAdd]
      exact congrFun (congrArg g (funext fun _ ↦ congrArg x (Fin.ext rfl))) j₀
  · rw [prodMap_apply_natAdd, (Fin.ext (Nat.add_assoc p q l.1) : Fin.cast (Nat.add_assoc p q r)
      (Fin.natAdd (p + q) l) = Fin.natAdd p (Fin.natAdd q l)), prodMap_apply_natAdd,
      prodMap_apply_natAdd]
    exact congrFun (congrArg k (funext fun u ↦ congrArg x (Fin.ext (Nat.add_assoc p q u.1)))) l
end BareType

section PartialOrder
variable {W : Type u} [PartialOrder W] {m n : ℕ}
lemma mk_arity (n : ℕ) (s t : (Fin n → W) → (Fin n → W)) (hs : StrictMono s)
    (ht : StrictMono t) (hle : t = s ∨ ∀ x, t x < s x) :
    (OrderTraceCell.mk n s t hs ht hle).arity = n := rfl

lemma mk_srcMap (n : ℕ) (s t : (Fin n → W) → (Fin n → W)) (hs : StrictMono s)
    (ht : StrictMono t) (hle : t = s ∨ ∀ x, t x < s x) :
    (OrderTraceCell.mk n s t hs ht hle).srcMap = s := rfl

lemma mk_tgtMap (n : ℕ) (s t : (Fin n → W) → (Fin n → W)) (hs : StrictMono s)
    (ht : StrictMono t) (hle : t = s ∨ ∀ x, t x < s x) :
    (OrderTraceCell.mk n s t hs ht hle).tgtMap = t := rfl

/-- Two `OrderTraceCell`s are equal if they have equal `arity` and `HEq` `srcMap` and `tgtMap`. -/
@[ext] lemma ext {a b : OrderTraceCell W} (har : a.arity = b.arity)
    (hsrc : HEq a.srcMap b.srcMap) (htgt : HEq a.tgtMap b.tgtMap) : a = b := by
  rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
  dsimp only at har hsrc htgt; subst har; cases hsrc; cases htgt; rfl

lemma ext_eval {a b : OrderTraceCell W} (har : a.arity = b.arity)
    (hsrc : ∀ (x : Fin a.arity → W) (i : Fin a.arity),
      a.srcMap x i = b.srcMap (x ∘ Fin.cast har.symm) (Fin.cast har i))
    (htgt : ∀ (x : Fin a.arity → W) (i : Fin a.arity),
      a.tgtMap x i = b.tgtMap (x ∘ Fin.cast har.symm) (Fin.cast har i)) : a = b :=
  ext har (fun_heq_of_arity_eq har hsrc) (fun_heq_of_arity_eq har htgt)

/-- Strictly pointwise strict order `f <₂ g` (`∀ x, f x < g x`) on self-maps of `Fin n → W`. -/
@[expose]
def StrictPtwLT (f g : (Fin n → W) → (Fin n → W)) : Prop := ∀ x : Fin n → W, f x < g x

lemma strictPtwLT_def (f g : (Fin n → W) → (Fin n → W)) :
    StrictPtwLT f g = ∀ x : Fin n → W, f x < g x := rfl

lemma strictPtwLT_iff (f g : (Fin n → W) → (Fin n → W)) :
    StrictPtwLT f g ↔ ∀ x : Fin n → W, f x < g x := Iff.rfl

/-- Strictly pointwise reflexive-strict order `f ≤₂ g` (`f = g ∨ ∀ x, f x < g x`). -/
@[expose]
def StrictPtwLE (f g : (Fin n → W) → (Fin n → W)) : Prop := f = g ∨ StrictPtwLT f g

lemma strictPtwLE_def (f g : (Fin n → W) → (Fin n → W)) :
    StrictPtwLE f g = (f = g ∨ StrictPtwLT f g) := rfl

lemma strictPtwLE_iff (f g : (Fin n → W) → (Fin n → W)) :
    StrictPtwLE f g ↔ f = g ∨ ∀ x : Fin n → W, f x < g x := Iff.rfl

lemma StrictPtwLT.trans {f g h : (Fin n → W) → (Fin n → W)}
    (hfg : StrictPtwLT f g) (hgh : StrictPtwLT g h) : StrictPtwLT f h :=
  fun x ↦ (hfg x).trans (hgh x)

lemma StrictPtwLT.strictPtwLE {f g : (Fin n → W) → (Fin n → W)} (hfg : StrictPtwLT f g) :
    StrictPtwLE f g := Or.inr hfg

lemma StrictPtwLE.refl (f : (Fin n → W) → (Fin n → W)) : StrictPtwLE f f := Or.inl rfl

lemma StrictPtwLE.le_apply {f g : (Fin n → W) → (Fin n → W)} (hfg : StrictPtwLE f g)
    (x : Fin n → W) : f x ≤ g x := by rcases hfg with rfl | hlt; exacts [le_rfl, (hlt x).le]

lemma StrictPtwLT.trans_le {f g h : (Fin n → W) → (Fin n → W)}
    (hfg : StrictPtwLT f g) (hgh : StrictPtwLE g h) : StrictPtwLT f h := by
  rcases hgh with rfl | hgh; exacts [hfg, hfg.trans hgh]

lemma StrictPtwLE.trans_lt {f g h : (Fin n → W) → (Fin n → W)}
    (hfg : StrictPtwLE f g) (hgh : StrictPtwLT g h) : StrictPtwLT f h := by
  rcases hfg with rfl | hfg; exacts [hgh, hfg.trans hgh]

lemma StrictPtwLE.trans {f g h : (Fin n → W) → (Fin n → W)}
    (hfg : StrictPtwLE f g) (hgh : StrictPtwLE g h) : StrictPtwLE f h := by
  rcases hfg with rfl | hfg; exacts [hgh, (hfg.trans_le hgh).strictPtwLE]

lemma castArity_strictMono (h : m = n) {f : (Fin m → W) → (Fin m → W)} (hf : StrictMono f) :
    StrictMono (castArity h f) := by subst h; exact hf

lemma StrictPtwLT.castArity (h : m = n) {f g : (Fin m → W) → (Fin m → W)} (hfg : StrictPtwLT f g) :
    StrictPtwLT (OrderTraceCell.castArity h f) (OrderTraceCell.castArity h g) := by
  subst h; exact hfg

lemma StrictPtwLE.castArity (h : m = n) {f g : (Fin m → W) → (Fin m → W)} (hfg : StrictPtwLE f g) :
    StrictPtwLE (OrderTraceCell.castArity h f) (OrderTraceCell.castArity h g) := by
  subst h; exact hfg

/-- Cartesian product `OrderTraceCell.prodMap f g` preserves strict monotonicity with respect to
the product partial order. -/
theorem prodMap_strictMono {f : (Fin m → W) → (Fin m → W)} {g : (Fin n → W) → (Fin n → W)}
    (hf : StrictMono f) (hg : StrictMono g) : StrictMono (prodMap f g) := by
  intro x y hxy; rw [Pi.lt_def] at hxy ⊢; obtain ⟨hle, k₀, hk₀⟩ := hxy
  have hle₁ : (fun i ↦ x (Fin.castAdd n i)) ≤ (fun i ↦ y (Fin.castAdd n i)) :=
    fun i ↦ hle (Fin.castAdd n i)
  have hle₂ : (fun j ↦ x (Fin.natAdd m j)) ≤ (fun j ↦ y (Fin.natAdd m j)) :=
    fun j ↦ hle (Fin.natAdd m j)
  refine ⟨Fin.addCases (fun i ↦ by simpa only [prodMap_apply_castAdd] using hf.monotone hle₁ i)
    (fun j ↦ by simpa only [prodMap_apply_natAdd] using hg.monotone hle₂ j), ?_⟩
  refine Fin.addCases (fun i₀ (hi₀ : x (Fin.castAdd n i₀) < y (Fin.castAdd n i₀)) ↦ ?_)
    (fun j₀ (hj₀ : x (Fin.natAdd m j₀) < y (Fin.natAdd m j₀)) ↦ ?_) k₀ hk₀
  · obtain ⟨_, i₁, hi₁⟩ := Pi.lt_def.mp (hf (Pi.lt_def.mpr ⟨hle₁, i₀, hi₀⟩))
    exact ⟨Fin.castAdd n i₁, by simpa only [prodMap_apply_castAdd] using hi₁⟩
  · obtain ⟨_, j₁, hj₁⟩ := Pi.lt_def.mp (hg (Pi.lt_def.mpr ⟨hle₂, j₀, hj₀⟩))
    exact ⟨Fin.natAdd m j₁, by simpa only [prodMap_apply_natAdd] using hj₁⟩

lemma StrictPtwLT.prodMap_left {f₁ f₂ : (Fin m → W) → (Fin m → W)}
    {g₁ g₂ : (Fin n → W) → (Fin n → W)} (hf : StrictPtwLT f₁ f₂) (hg : StrictPtwLE g₁ g₂) :
    StrictPtwLT (prodMap f₁ g₁) (prodMap f₂ g₂) := fun x ↦ by
  obtain ⟨hf_le, i₀, hi₀⟩ := Pi.lt_def.mp (hf (fun i ↦ x (Fin.castAdd n i)))
  have hg_le := hg.le_apply (fun j ↦ x (Fin.natAdd m j))
  exact Pi.lt_def.mpr ⟨Fin.addCases (fun i ↦ by simpa only [prodMap_apply_castAdd] using hf_le i)
    (fun j ↦ by simpa only [prodMap_apply_natAdd] using hg_le j),
    Fin.castAdd n i₀, by simpa only [prodMap_apply_castAdd] using hi₀⟩

lemma StrictPtwLT.prodMap_right {f₁ f₂ : (Fin m → W) → (Fin m → W)}
    {g₁ g₂ : (Fin n → W) → (Fin n → W)} (hf : StrictPtwLE f₁ f₂) (hg : StrictPtwLT g₁ g₂) :
    StrictPtwLT (prodMap f₁ g₁) (prodMap f₂ g₂) := fun x ↦ by
  have hf_le := hf.le_apply (fun i ↦ x (Fin.castAdd n i))
  obtain ⟨hg_le, j₀, hj₀⟩ := Pi.lt_def.mp (hg (fun j ↦ x (Fin.natAdd m j)))
  exact Pi.lt_def.mpr ⟨Fin.addCases (fun i ↦ by simpa only [prodMap_apply_castAdd] using hf_le i)
    (fun j ↦ by simpa only [prodMap_apply_natAdd] using hg_le j),
    Fin.natAdd m j₀, by simpa only [prodMap_apply_natAdd] using hj₀⟩

lemma StrictPtwLE.prodMap {f₁ f₂ : (Fin m → W) → (Fin m → W)}
    {g₁ g₂ : (Fin n → W) → (Fin n → W)} (hf : StrictPtwLE f₁ f₂) (hg : StrictPtwLE g₁ g₂) :
    StrictPtwLE (OrderTraceCell.prodMap f₁ g₁) (OrderTraceCell.prodMap f₂ g₂) := by
  rcases hf with rfl | hf_lt
  · rcases hg with rfl | hg_lt
    exacts [Or.inl rfl, Or.inr (StrictPtwLT.prodMap_right (StrictPtwLE.refl f₁) hg_lt)]
  · exact Or.inr (hf_lt.prodMap_left hg)

lemma StrictPtwLT.comp_right {f₁ f₂ g₁ g₂ : (Fin n → W) → (Fin n → W)} (hf_mono : StrictMono f₂)
    (hf : StrictPtwLE f₁ f₂) (hg : StrictPtwLT g₁ g₂) : StrictPtwLT (f₁ ∘ g₁) (f₂ ∘ g₂) :=
  fun x ↦ by
    rcases hf with rfl | hf_lt; exacts [hf_mono (hg x), (hf_lt (g₁ x)).trans (hf_mono (hg x))]

lemma StrictPtwLT.comp_left {f₁ f₂ g₁ g₂ : (Fin n → W) → (Fin n → W)} (hf_mono : StrictMono f₂)
    (hf : StrictPtwLT f₁ f₂) (hg : StrictPtwLE g₁ g₂) : StrictPtwLT (f₁ ∘ g₁) (f₂ ∘ g₂) :=
  fun x ↦ by rcases hg with rfl | hg_lt; exacts [hf (g₁ x), (hf (g₁ x)).trans (hf_mono (hg_lt x))]

lemma StrictPtwLE.comp {f₁ f₂ g₁ g₂ : (Fin n → W) → (Fin n → W)} (hf_mono : StrictMono f₂)
    (hf : StrictPtwLE f₁ f₂) (hg : StrictPtwLE g₁ g₂) : StrictPtwLE (f₁ ∘ g₁) (f₂ ∘ g₂) := by
  rcases hf with rfl | hf_lt
  · rcases hg with rfl | hg_lt
    exacts [Or.inl rfl, Or.inr (StrictPtwLT.comp_right hf_mono (StrictPtwLE.refl f₁) hg_lt)]
  · exact Or.inr (hf_lt.comp_left hf_mono hg)

lemma strictPtwLE_tgtMap_srcMap (a : OrderTraceCell W) : StrictPtwLE a.tgtMap a.srcMap := a.le_ptw
end PartialOrder

section NonemptyOrder
variable {W : Type u} [PartialOrder W] [Nonempty W] {n : ℕ}
/-- When `W` is nonempty, `<₂` (`StrictPtwLT`) is irreflexive at every arity `n : ℕ`. -/
theorem StrictPtwLT.irrefl (f : (Fin n → W) → (Fin n → W)) : ¬ StrictPtwLT f f := by
  obtain ⟨w₀⟩ := ‹Nonempty W›; exact fun h ↦ lt_irrefl (f fun _ ↦ w₀) (h fun _ ↦ w₀)

lemma StrictPtwLT.ne {f g : (Fin n → W) → (Fin n → W)} (h : StrictPtwLT f g) : f ≠ g := by
  rintro rfl; exact StrictPtwLT.irrefl f h

/-- When `W` is nonempty, `<₂` (`StrictPtwLT`) is asymmetric at every arity `n : ℕ`. -/
theorem StrictPtwLT.asymm {f g : (Fin n → W) → (Fin n → W)} (hfg : StrictPtwLT f g) :
    ¬ StrictPtwLT g f := fun hgf ↦ StrictPtwLT.irrefl f (hfg.trans hgf)

/-- `IsStrictOrder` instance for `StrictPtwLT` over a nonempty partial order `W`. -/
@[expose]
instance instIsStrictOrderStrictPtwLT (n : ℕ) :
    IsStrictOrder ((Fin n → W) → (Fin n → W)) StrictPtwLT where
  irrefl := StrictPtwLT.irrefl; trans _ _ _ := StrictPtwLT.trans

/-- Antisymmetry of `≤₂` (`StrictPtwLE`) over a nonempty partial order `W`. -/
theorem StrictPtwLE.antisymm {f g : (Fin n → W) → (Fin n → W)}
    (hfg : StrictPtwLE f g) (hgf : StrictPtwLE g f) : f = g := by
  rcases hfg with rfl | hfg; · rfl
  rcases hgf with rfl | hgf; exacts [rfl, False.elim (hfg.asymm hgf)]

/-- `IsPartialOrder` instance for `StrictPtwLE` over a nonempty partial order `W`. -/
@[expose]
instance instIsPartialOrderStrictPtwLE (n : ℕ) :
    IsPartialOrder ((Fin n → W) → (Fin n → W)) StrictPtwLE where
  refl := StrictPtwLE.refl; trans _ _ _ := StrictPtwLE.trans; antisymm _ _ := StrictPtwLE.antisymm

lemma strictPtwLT_iff_le_not_ge (f g : (Fin n → W) → (Fin n → W)) :
    StrictPtwLT f g ↔ StrictPtwLE f g ∧ ¬ StrictPtwLE g f :=
  ⟨fun h ↦ ⟨h.strictPtwLE, by rintro (rfl | hgf); exacts [StrictPtwLT.irrefl _ h, h.asymm hgf]⟩,
   fun ⟨hle, hnge⟩ ↦ hle.resolve_left fun hfg ↦ hnge (hfg ▸ StrictPtwLE.refl f)⟩
end NonemptyOrder

section CellsAndLevels
variable {W : Type u} [PartialOrder W]
/-- The unique $0$-cell of `OrderTraceCell W` (`arity = 0` and identity maps). -/
@[expose]
def idZero : OrderTraceCell W := ⟨0, _root_.id, _root_.id, strictMono_id, strictMono_id, Or.inl rfl⟩

lemma idZero_def : (idZero : OrderTraceCell W) =
    ⟨0, _root_.id, _root_.id, strictMono_id, strictMono_id, Or.inl rfl⟩ := rfl

@[simp, grind =] lemma idZero_arity : (idZero : OrderTraceCell W).arity = 0 := rfl

@[simp, grind =] lemma idZero_srcMap : (idZero : OrderTraceCell W).srcMap = _root_.id := rfl

@[simp, grind =] lemma idZero_tgtMap : (idZero : OrderTraceCell W).tgtMap = _root_.id := rfl

/-- `OrderTraceCell W` is inhabited by `OrderTraceCell.idZero`. -/
instance instInhabited : Inhabited (OrderTraceCell W) := ⟨idZero⟩

lemma eq_idZero_iff (a : OrderTraceCell W) : a = idZero ↔ a.arity = 0 :=
  ⟨fun h ↦ h ▸ rfl, fun har ↦ ext_eval har (fun _ i ↦ Fin.elim0 (Fin.cast har i))
    (fun _ i ↦ Fin.elim0 (Fin.cast har i))⟩

/-- Identity $1$-cell on $n$ wires (`arity = n`, `srcMap = id`, `tgtMap = id`). -/
@[expose]
def idOne (n : ℕ) : OrderTraceCell W :=
  ⟨n, _root_.id, _root_.id, strictMono_id, strictMono_id, Or.inl rfl⟩

lemma idOne_def (n : ℕ) : (idOne n : OrderTraceCell W) =
    ⟨n, _root_.id, _root_.id, strictMono_id, strictMono_id, Or.inl rfl⟩ := rfl

@[simp, grind =] lemma idOne_arity (n : ℕ) : (idOne n : OrderTraceCell W).arity = n := rfl

@[simp, grind =] lemma idOne_srcMap (n : ℕ) : (idOne n : OrderTraceCell W).srcMap = _root_.id := rfl

@[simp, grind =] lemma idOne_tgtMap (n : ℕ) : (idOne n : OrderTraceCell W).tgtMap = _root_.id := rfl

@[simp, grind =] lemma idOne_zero : (idOne 0 : OrderTraceCell W) = idZero := rfl

@[simp, grind =] lemma idOne_inj {m n : ℕ} : (idOne m : OrderTraceCell W) = idOne n ↔ m = n :=
  ⟨congrArg OrderTraceCell.arity, congrArg idOne⟩

lemma idOne_arity_eq_iff (a : OrderTraceCell W) :
    idOne a.arity = a ↔ a.srcMap = _root_.id ∧ a.tgtMap = _root_.id := by
  rcases a with ⟨n, s, t, hs, ht, hle⟩
  refine ⟨fun h ↦ ?_, fun ⟨hs_id, ht_id⟩ ↦ ext rfl (heq_of_eq hs_id.symm) (heq_of_eq ht_id.symm)⟩
  injection h with _ hs' ht'; exact ⟨hs'.symm, ht'.symm⟩

/-- Identity $2$-cell (`srcMap = tgtMap = f`) associated to a strictly monotone self-map `f`. -/
@[expose]
def idTwo {n : ℕ} (f : (Fin n → W) → (Fin n → W)) (hf : StrictMono f) : OrderTraceCell W :=
  ⟨n, f, f, hf, hf, Or.inl rfl⟩

lemma idTwo_def {n : ℕ} (f : (Fin n → W) → (Fin n → W)) (hf : StrictMono f) :
    idTwo f hf = ⟨n, f, f, hf, hf, Or.inl rfl⟩ := rfl

@[simp, grind =] lemma idTwo_arity {n : ℕ} (f : (Fin n → W) → (Fin n → W)) (hf : StrictMono f) :
    (idTwo f hf).arity = n := rfl

@[simp, grind =] lemma idTwo_srcMap {n : ℕ} (f : (Fin n → W) → (Fin n → W)) (hf : StrictMono f) :
    (idTwo f hf).srcMap = f := rfl

@[simp, grind =] lemma idTwo_tgtMap {n : ℕ} (f : (Fin n → W) → (Fin n → W)) (hf : StrictMono f) :
    (idTwo f hf).tgtMap = f := rfl

@[simp, grind =] lemma idTwo_id (n : ℕ) :
    idTwo (_root_.id : (Fin n → W) → (Fin n → W)) strictMono_id = idOne n := rfl

lemma idTwo_eq_idTwo_iff {m n : ℕ} {f : (Fin m → W) → (Fin m → W)} (hf : StrictMono f)
    {g : (Fin n → W) → (Fin n → W)} (hg : StrictMono g) :
    idTwo f hf = idTwo g hg ↔ m = n ∧ HEq f g := by
  refine ⟨fun h ↦ ?_, fun ⟨hmn, hfg⟩ ↦ ext hmn hfg hfg⟩
  have hmn : m = n := congrArg OrderTraceCell.arity h; subst hmn
  injection h with _ hfg _; exact ⟨rfl, heq_of_eq hfg⟩

@[simp] lemma idTwo_srcMap_eq_iff (a : OrderTraceCell W) :
    idTwo a.srcMap a.srcMono = a ↔ a.tgtMap = a.srcMap := by
  rcases a with ⟨n, s, t, hs, ht, hle⟩
  refine ⟨fun h ↦ ?_, fun hts ↦ ext rfl HEq.rfl (heq_of_eq hts.symm)⟩
  injection h with _ _ ht'; exact ht'.symm

@[simp] lemma idTwo_tgtMap_eq_iff (a : OrderTraceCell W) :
    idTwo a.tgtMap a.tgtMono = a ↔ a.tgtMap = a.srcMap := by
  rcases a with ⟨n, s, t, hs, ht, hle⟩
  refine ⟨fun h ↦ ?_, fun hts ↦ ext rfl (heq_of_eq hts) HEq.rfl⟩
  injection h with _ hs' _

/-- Level-$0$ (horizontal/parallel) composition of `OrderTraceCell`s in functional order: `b` acts
on `[0, b.arity)` and `a` acts on `[b.arity, b.arity + a.arity)`. -/
@[expose]
def compZero (a b : OrderTraceCell W) : OrderTraceCell W :=
  ⟨b.arity + a.arity, prodMap b.srcMap a.srcMap, prodMap b.tgtMap a.tgtMap,
    prodMap_strictMono b.srcMono a.srcMono, prodMap_strictMono b.tgtMono a.tgtMono,
    b.strictPtwLE_tgtMap_srcMap.prodMap a.strictPtwLE_tgtMap_srcMap⟩

lemma compZero_def (a b : OrderTraceCell W) :
    compZero a b = ⟨b.arity + a.arity, prodMap b.srcMap a.srcMap, prodMap b.tgtMap a.tgtMap,
      prodMap_strictMono b.srcMono a.srcMono, prodMap_strictMono b.tgtMono a.tgtMono,
      b.strictPtwLE_tgtMap_srcMap.prodMap a.strictPtwLE_tgtMap_srcMap⟩ := rfl

@[simp, grind =] lemma compZero_arity (a b : OrderTraceCell W) :
    (compZero a b).arity = b.arity + a.arity := rfl

@[simp, grind =] lemma compZero_srcMap (a b : OrderTraceCell W) :
    (compZero a b).srcMap = prodMap b.srcMap a.srcMap := rfl

@[simp, grind =] lemma compZero_tgtMap (a b : OrderTraceCell W) :
    (compZero a b).tgtMap = prodMap b.tgtMap a.tgtMap := rfl

@[simp, grind =] lemma compZero_idZero_right (a : OrderTraceCell W) : compZero a idZero = a :=
  ext (Nat.zero_add a.arity) (prodMap_zero_left_heq idZero.srcMap a.srcMap)
    (prodMap_zero_left_heq idZero.tgtMap a.tgtMap)

@[simp, grind =] lemma compZero_idZero_left (a : OrderTraceCell W) : compZero idZero a = a :=
  ext (Nat.add_zero a.arity) (prodMap_zero_right_heq a.srcMap idZero.srcMap)
    (prodMap_zero_right_heq a.tgtMap idZero.tgtMap)

lemma compZero_assoc (a b c : OrderTraceCell W) :
    compZero a (compZero b c) = compZero (compZero a b) c :=
  ext (Nat.add_assoc c.arity b.arity a.arity)
    (prodMap_assoc_heq c.srcMap b.srcMap a.srcMap) (prodMap_assoc_heq c.tgtMap b.tgtMap a.tgtMap)

/-- Level-$1$ (sequential) composition of `OrderTraceCell`s in functional order (`b` followed by
`a`, transported along `hab : a.arity = b.arity`). -/
@[expose]
def compOne (a b : OrderTraceCell W) (hab : a.arity = b.arity) : OrderTraceCell W :=
  ⟨a.arity, a.srcMap ∘ castArity hab.symm b.srcMap, a.tgtMap ∘ castArity hab.symm b.tgtMap,
    a.srcMono.comp (castArity_strictMono hab.symm b.srcMono),
    a.tgtMono.comp (castArity_strictMono hab.symm b.tgtMono),
    a.strictPtwLE_tgtMap_srcMap.comp a.srcMono (b.strictPtwLE_tgtMap_srcMap.castArity hab.symm)⟩

lemma compOne_def (a b : OrderTraceCell W) (hab : a.arity = b.arity) :
    compOne a b hab =
      ⟨a.arity, a.srcMap ∘ castArity hab.symm b.srcMap, a.tgtMap ∘ castArity hab.symm b.tgtMap,
        a.srcMono.comp (castArity_strictMono hab.symm b.srcMono),
        a.tgtMono.comp (castArity_strictMono hab.symm b.tgtMono), (compOne a b hab).le_ptw⟩ := rfl

@[simp, grind =] lemma compOne_arity (a b : OrderTraceCell W) (hab : a.arity = b.arity) :
    (compOne a b hab).arity = a.arity := rfl

@[simp, grind =] lemma compOne_srcMap (a b : OrderTraceCell W) (hab : a.arity = b.arity) :
    (compOne a b hab).srcMap = a.srcMap ∘ castArity hab.symm b.srcMap := rfl

@[simp, grind =] lemma compOne_tgtMap (a b : OrderTraceCell W) (hab : a.arity = b.arity) :
    (compOne a b hab).tgtMap = a.tgtMap ∘ castArity hab.symm b.tgtMap := rfl

lemma compOne_assoc (a b c : OrderTraceCell W) (hab : a.arity = b.arity)
    (hbc : b.arity = c.arity) :
    compOne a (compOne b c hbc) hab = compOne (compOne a b hab) c (hab.trans hbc) := by
  rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
  rcases c with ⟨nc, _, _, _, _, _⟩; dsimp only at hab hbc; subst hab hbc; rfl

/-- Level-$2$ (vertical reduction) composition of `OrderTraceCell`s in functional order: given
`a.arity = b.arity` and `HEq a.srcMap b.tgtMap`, composes `b` (`b.srcMap` to `b.tgtMap`) followed
by `a` (`a.srcMap` to `a.tgtMap`). -/
@[expose]
def compTwo [Nonempty W] (a b : OrderTraceCell W) (hab : a.arity = b.arity)
    (hmap : HEq a.srcMap b.tgtMap) : OrderTraceCell W :=
  ⟨a.arity, castArity hab.symm b.srcMap, a.tgtMap, castArity_strictMono hab.symm b.srcMono,
    a.tgtMono, (instIsPartialOrderStrictPtwLE a.arity).trans _ _ _
      (eq_castArity_of_heq hab hmap ▸ a.strictPtwLE_tgtMap_srcMap)
      (b.strictPtwLE_tgtMap_srcMap.castArity hab.symm)⟩

lemma compTwo_def [Nonempty W] (a b : OrderTraceCell W) (hab : a.arity = b.arity)
    (hmap : HEq a.srcMap b.tgtMap) :
    compTwo a b hab hmap = ⟨a.arity, castArity hab.symm b.srcMap, a.tgtMap,
      castArity_strictMono hab.symm b.srcMono, a.tgtMono, (compTwo a b hab hmap).le_ptw⟩ := rfl

@[simp, grind =] lemma compTwo_arity [Nonempty W] (a b : OrderTraceCell W)
    (hab : a.arity = b.arity) (hmap : HEq a.srcMap b.tgtMap) :
    (compTwo a b hab hmap).arity = a.arity := rfl

@[simp, grind =] lemma compTwo_srcMap [Nonempty W] (a b : OrderTraceCell W)
    (hab : a.arity = b.arity) (hmap : HEq a.srcMap b.tgtMap) :
    (compTwo a b hab hmap).srcMap = castArity hab.symm b.srcMap := rfl

@[simp, grind =] lemma compTwo_tgtMap [Nonempty W] (a b : OrderTraceCell W)
    (hab : a.arity = b.arity) (hmap : HEq a.srcMap b.tgtMap) :
    (compTwo a b hab hmap).tgtMap = a.tgtMap := rfl

lemma compTwo_assoc [Nonempty W] (a b c : OrderTraceCell W) (hab : a.arity = b.arity)
    (hmap_ab : HEq a.srcMap b.tgtMap) (hbc : b.arity = c.arity)
    (hmap_bc : HEq b.srcMap c.tgtMap) :
    compTwo a (compTwo b c hbc hmap_bc) hab hmap_ab =
      compTwo (compTwo a b hab hmap_ab) c (hab.trans hbc)
        ((castArity_heq hab.symm b.srcMap).trans hmap_bc) := by
  rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
  rcases c with ⟨nc, _, _, _, _, _⟩; dsimp only at hab hbc; subst hab hbc; rfl

/-- Level-$0$ single-sorted $1$-category structure on `OrderTraceCell W`. -/
@[expose]
def levelZero : StreetOneCat (OrderTraceCell W) where
  src _ := idZero; tgt _ := idZero; comp a b _ := compZero a b
  src_src _ := rfl; tgt_src _ := rfl; tgt_tgt _ := rfl; src_tgt _ := rfl
  src_comp _ := rfl; tgt_comp_eq _ := rfl
  comp_right_id {a v} hv _ := by rw [← hv]; exact compZero_idZero_right a
  comp_left_id {u a} hu _ := by rw [← hu]; exact compZero_idZero_left a
  comp_assoc' _ _ _ _ := compZero_assoc _ _ _

/-- Level-$1$ single-sorted $1$-category structure on `OrderTraceCell W`. -/
@[expose]
def levelOne : StreetOneCat (OrderTraceCell W) where
  src a := idOne a.arity; tgt a := idOne a.arity; comp a b h := compOne a b (idOne_inj.mp h)
  src_src _ := rfl; tgt_src _ := rfl; tgt_tgt _ := rfl; src_tgt _ := rfl
  src_comp h := h; tgt_comp_eq _ := rfl
  comp_right_id {a v} hv _ := by
    obtain ⟨hv_src, hv_tgt⟩ := (idOne_arity_eq_iff v).mp hv
    refine ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · rw [compOne_srcMap, hv_src, castArity_id, Function.comp_id]
    · rw [compOne_tgtMap, hv_tgt, castArity_id, Function.comp_id]
  comp_left_id {u a} hu h := by
    obtain ⟨hu_src, hu_tgt⟩ := (idOne_arity_eq_iff u).mp hu
    have hua : u.arity = a.arity := idOne_inj.mp h
    refine ext hua ?_ ?_
    · rw [compOne_srcMap, hu_src, Function.id_comp]; exact castArity_heq hua.symm a.srcMap
    · rw [compOne_tgtMap, hu_tgt, Function.id_comp]; exact castArity_heq hua.symm a.tgtMap
  comp_assoc' hab hbc _ _ := compOne_assoc _ _ _ (idOne_inj.mp hab) (idOne_inj.mp hbc)

/-- Level-$2$ single-sorted $1$-category structure on `OrderTraceCell W`. -/
@[expose]
def levelTwo [Nonempty W] : StreetOneCat (OrderTraceCell W) where
  src a := idTwo a.srcMap a.srcMono; tgt a := idTwo a.tgtMap a.tgtMono
  comp a b h :=
    compTwo a b ((idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp h).1
      ((idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp h).2
  src_src _ := rfl; tgt_src _ := rfl; tgt_tgt _ := rfl; src_tgt _ := rfl
  src_comp {a b} h := by
    have hab : a.arity = b.arity := ((idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp h).1
    exact (idTwo_eq_idTwo_iff _ b.srcMono).mpr ⟨hab, castArity_heq hab.symm b.srcMap⟩
  tgt_comp_eq _ := rfl
  comp_right_id {a v} hv h := by
    have hv_eq : v.tgtMap = v.srcMap := (idTwo_tgtMap_eq_iff v).mp hv
    obtain ⟨hav, hmap⟩ := (idTwo_eq_idTwo_iff a.srcMono v.tgtMono).mp h
    rcases a with ⟨na, _, _, _, _, _⟩; rcases v with ⟨nv, _, _, _, _, _⟩
    dsimp only at hv_eq hav hmap; subst hav; cases hmap; subst hv_eq; rfl
  comp_left_id {u a} hu h := by
    have hu_eq : u.tgtMap = u.srcMap := (idTwo_srcMap_eq_iff u).mp hu
    obtain ⟨hua, hmap⟩ := (idTwo_eq_idTwo_iff u.srcMono a.tgtMono).mp h
    rcases u with ⟨nu, _, _, _, _, _⟩; rcases a with ⟨na, _, _, _, _, _⟩
    dsimp only at hu_eq hua hmap; subst hua; cases hmap; subst hu_eq; rfl
  comp_assoc' {a b c} hab hbc _ _ :=
    compTwo_assoc a b c ((idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp hab).1
      ((idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp hab).2
      ((idTwo_eq_idTwo_iff b.srcMono c.tgtMono).mp hbc).1
      ((idTwo_eq_idTwo_iff b.srcMono c.tgtMono).mp hbc).2

private lemma isStreetTwoCat_levelZero_levelOne :
    IsStreetTwoCat (levelZero (W := W)) (levelOne (W := W)) := by
  rw [isStreetTwoCat_iff_minimal]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun a b _ ↦ ⟨rfl, ext rfl (heq_of_eq (prodMap_id b.arity a.arity).symm)
      (heq_of_eq (prodMap_id b.arity a.arity).symm)⟩,
    fun a b _ ↦ ⟨rfl, ext rfl (heq_of_eq (prodMap_id b.arity a.arity).symm)
      (heq_of_eq (prodMap_id b.arity a.arity).symm)⟩,
    fun a b c d hab hcd _ ↦ ⟨rfl, rfl,
      congrArg idOne (congr_arg₂ (· + ·) (idOne_inj.mp hcd) (idOne_inj.mp hab)), ?_⟩⟩
  have hab_ar : a.arity = b.arity := idOne_inj.mp hab
  have hcd_ar : c.arity = d.arity := idOne_inj.mp hcd
  rcases a with ⟨na, sa, ta, _, _, _⟩; rcases b with ⟨nb, sb, tb, _, _, _⟩
  rcases c with ⟨nc, sc, tc, _, _, _⟩; rcases d with ⟨nd, sd, td, _, _, _⟩
  dsimp only at hab_ar hcd_ar; subst hab_ar hcd_ar
  exact ext rfl (heq_of_eq (prodMap_comp sc sd sa sb)) (heq_of_eq (prodMap_comp tc td ta tb))

private lemma isStreetTwoCat_levelZero_levelTwo [Nonempty W] :
    IsStreetTwoCat (levelZero (W := W)) (levelTwo (W := W)) := by
  rw [isStreetTwoCat_iff_minimal]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ _ ↦ ⟨rfl, ext rfl HEq.rfl HEq.rfl⟩, fun _ _ _ ↦ ⟨rfl, ext rfl HEq.rfl HEq.rfl⟩,
    fun a b c d hab hcd _ ↦ ?_⟩
  obtain ⟨hab_ar, hab_map⟩ := (idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp hab
  obtain ⟨hcd_ar, hcd_map⟩ := (idTwo_eq_idTwo_iff c.srcMono d.tgtMono).mp hcd
  rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
  rcases c with ⟨nc, _, _, _, _, _⟩; rcases d with ⟨nd, _, _, _, _, _⟩
  dsimp only at hab_ar hcd_ar hab_map hcd_map; subst hab_ar hcd_ar; cases hab_map; cases hcd_map
  exact ⟨rfl, rfl, rfl, ext rfl HEq.rfl HEq.rfl⟩

private lemma isStreetTwoCat_levelOne_levelTwo [Nonempty W] :
    IsStreetTwoCat (levelOne (W := W)) (levelTwo (W := W)) := by
  rw [isStreetTwoCat_iff_minimal]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun a b hab ↦ ⟨hab, ?_⟩, fun a b hab ↦ ⟨hab, ?_⟩, fun a b c d hab hcd hac ↦ ?_⟩
  · have hab_ar : a.arity = b.arity := idOne_inj.mp hab
    rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
    dsimp only at hab_ar; subst hab_ar; exact ext rfl HEq.rfl HEq.rfl
  · have hab_ar : a.arity = b.arity := idOne_inj.mp hab
    rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
    dsimp only at hab_ar; subst hab_ar; exact ext rfl HEq.rfl HEq.rfl
  · obtain ⟨hab_ar, hab_map⟩ := (idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp hab
    obtain ⟨hcd_ar, hcd_map⟩ := (idTwo_eq_idTwo_iff c.srcMono d.tgtMono).mp hcd
    have hac_ar : a.arity = c.arity := idOne_inj.mp hac
    rcases a with ⟨na, _, _, _, _, _⟩; rcases b with ⟨nb, _, _, _, _, _⟩
    rcases c with ⟨nc, _, _, _, _, _⟩; rcases d with ⟨nd, _, _, _, _, _⟩
    dsimp only at hab_ar hcd_ar hac_ar hab_map hcd_map
    subst hab_ar hcd_ar hac_ar; cases hab_map; cases hcd_map
    exact ⟨rfl, rfl, rfl, ext rfl HEq.rfl HEq.rfl⟩

end CellsAndLevels

end OrderTraceCell

/-- Single-sorted strict $3$-category structure (`StreetOmegaPlusCat`) on `OrderTraceCell W` for
any nonempty partially ordered set `W`, with parallel wire product at level `0`, sequential
composition at level `1`, vertical reduction transitivity at level `2`, and discrete levels
`m + 3`. -/
@[expose]
def orderTraceCat (W : Type u) [PartialOrder W] [Nonempty W] :
    StreetOmegaPlusCat (OrderTraceCell W) where
  level | 0 => OrderTraceCell.levelZero | 1 => OrderTraceCell.levelOne
        | 2 => OrderTraceCell.levelTwo | _ + 3 => StreetOneCat.discrete (OrderTraceCell W)
  twoCat {m n} hmn := by
    match m, n with
    | 0, 1 => exact OrderTraceCell.isStreetTwoCat_levelZero_levelOne
    | 0, 2 => exact OrderTraceCell.isStreetTwoCat_levelZero_levelTwo
    | 1, 2 => exact OrderTraceCell.isStreetTwoCat_levelOne_levelTwo
    | _, _ + 3 => exact isStreetTwoCat_discrete_right _
    | _, 0 => exact absurd hmn (Nat.not_lt_zero _)
    | 1, 1 => exact absurd hmn (Nat.lt_irrefl 1)
    | _ + 2, 1 => exact absurd hmn (by omega)
    | 2, 2 => exact absurd hmn (Nat.lt_irrefl 2)
    | _ + 3, 2 => exact absurd hmn (by omega)

lemma orderTraceCat_def (W : Type u) [PartialOrder W] [Nonempty W] :
    orderTraceCat W =
      { level := fun | 0 => OrderTraceCell.levelZero | 1 => OrderTraceCell.levelOne
                     | 2 => OrderTraceCell.levelTwo
                     | _ + 3 => StreetOneCat.discrete (OrderTraceCell W)
        twoCat := (orderTraceCat W).twoCat } := rfl

section OrderTraceCatAPI
variable {W : Type u} [PartialOrder W] [Nonempty W]
@[simp, grind =] lemma orderTraceCat_src_zero (a : OrderTraceCell W) :
    (orderTraceCat W).src 0 a = OrderTraceCell.idZero := rfl

@[simp, grind =] lemma orderTraceCat_tgt_zero (a : OrderTraceCell W) :
    (orderTraceCat W).tgt 0 a = OrderTraceCell.idZero := rfl

@[simp, grind =] lemma orderTraceCat_comp_zero (a b : OrderTraceCell W)
    (h : (orderTraceCat W).src 0 a = (orderTraceCat W).tgt 0 b) :
    (orderTraceCat W).comp 0 a b h = OrderTraceCell.compZero a b := rfl

@[simp, grind =] lemma orderTraceCat_src_one (a : OrderTraceCell W) :
    (orderTraceCat W).src 1 a = OrderTraceCell.idOne a.arity := rfl

@[simp, grind =] lemma orderTraceCat_tgt_one (a : OrderTraceCell W) :
    (orderTraceCat W).tgt 1 a = OrderTraceCell.idOne a.arity := rfl

@[simp, grind =] lemma orderTraceCat_comp_one (a b : OrderTraceCell W)
    (h : (orderTraceCat W).src 1 a = (orderTraceCat W).tgt 1 b) :
    (orderTraceCat W).comp 1 a b h = OrderTraceCell.compOne a b (OrderTraceCell.idOne_inj.mp h) :=
  rfl

@[simp, grind =] lemma orderTraceCat_src_two (a : OrderTraceCell W) :
    (orderTraceCat W).src 2 a = OrderTraceCell.idTwo a.srcMap a.srcMono := rfl

@[simp, grind =] lemma orderTraceCat_tgt_two (a : OrderTraceCell W) :
    (orderTraceCat W).tgt 2 a = OrderTraceCell.idTwo a.tgtMap a.tgtMono := rfl

@[simp, grind =] lemma orderTraceCat_comp_two (a b : OrderTraceCell W)
    (h : (orderTraceCat W).src 2 a = (orderTraceCat W).tgt 2 b) :
    (orderTraceCat W).comp 2 a b h =
      OrderTraceCell.compTwo a b ((OrderTraceCell.idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp h).1
        ((OrderTraceCell.idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp h).2 := rfl

@[simp, grind =] lemma orderTraceCat_src_add_three (m : ℕ) (a : OrderTraceCell W) :
    (orderTraceCat W).src (m + 3) a = a := rfl

@[simp, grind =] lemma orderTraceCat_tgt_add_three (m : ℕ) (a : OrderTraceCell W) :
    (orderTraceCat W).tgt (m + 3) a = a := rfl

@[simp, grind =] lemma orderTraceCat_comp_add_three (m : ℕ) (a b : OrderTraceCell W)
    (h : (orderTraceCat W).src (m + 3) a = (orderTraceCat W).tgt (m + 3) b) :
    (orderTraceCat W).comp (m + 3) a b h = a := rfl

@[grind =] lemma isNCell_zero_orderTraceCat_iff (a : OrderTraceCell W) :
    (orderTraceCat W).IsNCell 0 a ↔ a = OrderTraceCell.idZero := by
  rw [StreetOmegaPlusCat.isNCell_iff, orderTraceCat_src_zero, eq_comm]

@[grind =] lemma isNCell_one_orderTraceCat_iff (a : OrderTraceCell W) :
    (orderTraceCat W).IsNCell 1 a ↔ a.srcMap = _root_.id ∧ a.tgtMap = _root_.id := by
  rw [StreetOmegaPlusCat.isNCell_iff, orderTraceCat_src_one]
  exact OrderTraceCell.idOne_arity_eq_iff a

@[grind =] lemma isNCell_two_orderTraceCat_iff (a : OrderTraceCell W) :
    (orderTraceCat W).IsNCell 2 a ↔ a.tgtMap = a.srcMap := by
  rw [StreetOmegaPlusCat.isNCell_iff, orderTraceCat_src_two]
  exact OrderTraceCell.idTwo_srcMap_eq_iff a

lemma not_isNCell_two_orderTraceCat_iff (a : OrderTraceCell W) :
    ¬ (orderTraceCat W).IsNCell 2 a ↔ ∀ x, a.tgtMap x < a.srcMap x := by
  rw [isNCell_two_orderTraceCat_iff]
  exact ⟨fun hne ↦ a.le_ptw.resolve_left hne, fun hlt ↦ OrderTraceCell.StrictPtwLT.ne hlt⟩

lemma isNCell_add_three_orderTraceCat (m : ℕ) (a : OrderTraceCell W) :
    (orderTraceCat W).IsNCell (m + 3) a := rfl

/-- `orderTraceCat W` is a single-sorted strict $3$-category. -/
@[expose]
instance instIsStrictNCatOrderTraceCat : IsStrictNCat 3 (orderTraceCat W) := ⟨fun _ ↦ rfl⟩

/-- `orderTraceCat W` is a cellular strict $\omega$-category. -/
@[expose]
instance instIsOmegaCatOrderTraceCat : IsOmegaCat (orderTraceCat W) :=
  instIsStrictNCatOrderTraceCat.isOmegaCat

/-- If `k ≤ 2` and `(orderTraceCat W).comp k a b h` is a $2$-cell, then both `a` and `b` are
$2$-cells. -/
theorem orderTraceCat_isNCell_two_of_comp {k : ℕ} (hk : k ≤ 2) {a b : OrderTraceCell W}
    (h : (orderTraceCat W).src k a = (orderTraceCat W).tgt k b)
    (hcomp : (orderTraceCat W).IsNCell 2 ((orderTraceCat W).comp k a b h)) :
    (orderTraceCat W).IsNCell 2 a ∧ (orderTraceCat W).IsNCell 2 b := by
  by_contra hnot
  rw [not_and_or, not_isNCell_two_orderTraceCat_iff, not_isNCell_two_orderTraceCat_iff] at hnot
  match k, hk with
  | 0, _ =>
    rw [orderTraceCat_comp_zero, isNCell_two_orderTraceCat_iff,
      OrderTraceCell.compZero_tgtMap, OrderTraceCell.compZero_srcMap] at hcomp
    rcases hnot with ha | hb
    · exact (OrderTraceCell.StrictPtwLT.prodMap_right b.strictPtwLE_tgtMap_srcMap ha).ne hcomp
    · exact (OrderTraceCell.StrictPtwLT.prodMap_left hb a.strictPtwLE_tgtMap_srcMap).ne hcomp
  | 1, _ =>
    have hab : a.arity = b.arity := OrderTraceCell.idOne_inj.mp h
    rw [orderTraceCat_comp_one, isNCell_two_orderTraceCat_iff,
      OrderTraceCell.compOne_tgtMap, OrderTraceCell.compOne_srcMap] at hcomp
    rcases hnot with ha | hb
    · exact (OrderTraceCell.StrictPtwLT.comp_left a.srcMono ha
        (b.strictPtwLE_tgtMap_srcMap.castArity hab.symm)).ne hcomp
    · exact (OrderTraceCell.StrictPtwLT.comp_right a.srcMono a.strictPtwLE_tgtMap_srcMap
        (OrderTraceCell.StrictPtwLT.castArity hab.symm hb)).ne hcomp
  | 2, _ =>
    obtain ⟨hab, hmap⟩ := (OrderTraceCell.idTwo_eq_idTwo_iff a.srcMono b.tgtMono).mp h
    rw [orderTraceCat_comp_two, isNCell_two_orderTraceCat_iff,
      OrderTraceCell.compTwo_tgtMap, OrderTraceCell.compTwo_srcMap] at hcomp
    have heq := OrderTraceCell.eq_castArity_of_heq hab hmap
    rcases hnot with ha | hb
    · exact (OrderTraceCell.StrictPtwLT.trans_le (heq ▸ ha)
        (b.strictPtwLE_tgtMap_srcMap.castArity hab.symm)).ne hcomp
    · exact (OrderTraceCell.StrictPtwLE.trans_lt (heq ▸ a.strictPtwLE_tgtMap_srcMap)
        (OrderTraceCell.StrictPtwLT.castArity hab.symm hb)).ne hcomp

/-- `orderTraceCat W` satisfies `StreetOmegaPlusCat.PreservesStrictNonId 2`: every $0$-, $1$-, or
$2$-composite involving a strict $3$-cell reduction remains a strict $3$-cell reduction. -/
theorem orderTraceCat_preservesStrictNonId :
    StreetOmegaPlusCat.PreservesStrictNonId (orderTraceCat W) 2 :=
  fun _ hk _ _ h hcomp ↦ orderTraceCat_isNCell_two_of_comp hk h hcomp
end OrderTraceCatAPI
/-- Bundled object of `StrictNCat.{u} 3` corresponding to `orderTraceCat W`. -/
@[expose]
def orderTraceCatObj (W : Type u) [PartialOrder W] [Nonempty W] : StrictNCat.{u} 3 :=
  StrictNCat.of 3 (OrderTraceCell W) (orderTraceCat W)

lemma orderTraceCatObj_def (W : Type u) [PartialOrder W] [Nonempty W] :
    orderTraceCatObj W = StrictNCat.of 3 (OrderTraceCell W) (orderTraceCat W) := rfl

@[simp, grind =] lemma orderTraceCatObj_carrier (W : Type u) [PartialOrder W] [Nonempty W] :
    (orderTraceCatObj W).Carrier = OrderTraceCell W := rfl

@[simp, grind =] lemma orderTraceCatObj_str (W : Type u) [PartialOrder W] [Nonempty W] :
    (orderTraceCatObj W).str = orderTraceCat W := rfl

/-- Bundled $2$-cell of fixed arity `n` in `orderTraceCat W`, consisting of a strictly monotone
self-map of `Fin n → W`. Equipped with the strictly pointwise partial order `≤₂` when `W` is
nonempty. -/
@[ext] structure OrderTraceMap (W : Type u) [PartialOrder W] (n : ℕ) : Type u where
  /-- Underlying wire-tuple map `(Fin n → W) → (Fin n → W)`. -/
  toFun : (Fin n → W) → (Fin n → W)
  /-- Strict monotonicity with respect to the product partial order on `Fin n → W`. -/
  strictMono : StrictMono toFun

namespace OrderTraceMap
section Basic
variable {W : Type u} [PartialOrder W] {n : ℕ}
/-- Coercion of an `OrderTraceMap W n` to its underlying function `(Fin n → W) → (Fin n → W)`. -/
instance instCoeFun : CoeFun (OrderTraceMap W n) (fun _ ↦ (Fin n → W) → (Fin n → W)) :=
  ⟨OrderTraceMap.toFun⟩

/-- `OrderTraceMap W n` is inhabited by the identity map. -/
instance instInhabited : Inhabited (OrderTraceMap W n) := ⟨⟨_root_.id, strictMono_id⟩⟩

@[simp] lemma mk_apply (f : (Fin n → W) → (Fin n → W)) (hf : StrictMono f) (x : Fin n → W) :
    (OrderTraceMap.mk f hf) x = f x := rfl
end Basic

section PartialOrder
variable {W : Type u} [PartialOrder W] [Nonempty W] {n : ℕ}
/-- Strictly pointwise partial order `≤₂` on `OrderTraceMap W n`: `f < g` means `∀ x, f x < g x`
and `f ≤ g` means `f = g ∨ ∀ x, f x < g x`. -/
instance instPartialOrder : PartialOrder (OrderTraceMap W n) where
  le f g := OrderTraceCell.StrictPtwLE f.toFun g.toFun
  lt f g := OrderTraceCell.StrictPtwLT f.toFun g.toFun
  le_refl f := OrderTraceCell.StrictPtwLE.refl f.toFun
  le_trans _ _ _ hfg hgh := hfg.trans hgh
  le_antisymm _ _ hfg hgf := OrderTraceMap.ext (hfg.antisymm hgf)
  lt_iff_le_not_ge f g := OrderTraceCell.strictPtwLT_iff_le_not_ge f.toFun g.toFun

lemma lt_iff (f g : OrderTraceMap W n) :
    f < g ↔ ∀ x : Fin n → W, f x < g x := Iff.rfl

lemma le_iff (f g : OrderTraceMap W n) :
    f ≤ g ↔ f = g ∨ ∀ x : Fin n → W, f x < g x :=
  ⟨fun h ↦ h.imp (fun heq ↦ OrderTraceMap.ext heq) _root_.id,
   by rintro (rfl | hlt); exacts [Or.inl rfl, Or.inr hlt]⟩

/-- Construct a cell in `OrderTraceCell W` from `f g : OrderTraceMap W n` with `g ≤ f`. -/
@[expose]
def cellOfLE {f g : OrderTraceMap W n} (hle : g ≤ f) : OrderTraceCell W :=
  ⟨n, f.toFun, g.toFun, f.strictMono, g.strictMono, ((le_iff g f).mp hle).imp (congrArg toFun) id⟩

lemma cellOfLE_def {f g : OrderTraceMap W n} (hle : g ≤ f) :
    cellOfLE hle = ⟨n, f.toFun, g.toFun, f.strictMono, g.strictMono, (cellOfLE hle).le_ptw⟩ := rfl

@[simp, grind =] lemma cellOfLE_arity {f g : OrderTraceMap W n} (hle : g ≤ f) :
    (cellOfLE hle).arity = n := rfl

@[simp, grind =] lemma cellOfLE_srcMap {f g : OrderTraceMap W n} (hle : g ≤ f) :
    (cellOfLE hle).srcMap = f.toFun := rfl

@[simp, grind =] lemma cellOfLE_tgtMap {f g : OrderTraceMap W n} (hle : g ≤ f) :
    (cellOfLE hle).tgtMap = g.toFun := rfl

@[grind =] lemma isNCell_two_cellOfLE_iff {f g : OrderTraceMap W n} (hle : g ≤ f) :
    (orderTraceCat W).IsNCell 2 (cellOfLE hle) ↔ g = f := by
  rw [isNCell_two_orderTraceCat_iff, cellOfLE_tgtMap, cellOfLE_srcMap]
  exact ⟨OrderTraceMap.ext, congrArg toFun⟩
end PartialOrder
end OrderTraceMap

/-- Well-foundedness of `<₂` (`OrderTraceCell.StrictPtwLT`) on self-maps of `Fin n → W` when `W`
is nonempty and `[WellFoundedLT W]`. -/
theorem OrderTraceCell.strictPtwLT_wellFounded (W : Type u) [PartialOrder W] [Nonempty W]
    [WellFoundedLT W] (n : ℕ) : WellFounded (OrderTraceCell.StrictPtwLT (W := W) (n := n)) := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine Subrelation.wf (fun {f g} (h : OrderTraceCell.StrictPtwLT f g) ↦ h fun _ ↦ w₀) ?_
  exact InvImage.wf (fun f : (Fin n → W) → (Fin n → W) ↦ f fun _ ↦ w₀) wellFounded_lt

/-- `WellFoundedLT` instance on bundled $2$-cells `OrderTraceMap W n` of fixed arity `n` when
`[WellFoundedLT W]`. -/
@[expose]
instance OrderTraceMap.instWellFoundedLT (W : Type u) [PartialOrder W] [Nonempty W]
    [WellFoundedLT W] (n : ℕ) : WellFoundedLT (OrderTraceMap W n) :=
  InvImage.wf OrderTraceMap.toFun (OrderTraceCell.strictPtwLT_wellFounded W n)

/-- Well-foundedness of the strictly pointwise order `<₂` on $2$-cells (`OrderTraceMap W n`) of any
fixed arity `n` when `[WellFoundedLT W]`. -/
theorem orderTrace_lt₂_wellFounded (W : Type u) [PartialOrder W] [Nonempty W] [WellFoundedLT W]
    (n : ℕ) : WellFounded (· < · : OrderTraceMap W n → OrderTraceMap W n → Prop) := wellFounded_lt

section FiniteInitialSegments
variable {W : Type u} [PartialOrder W]
lemma orderTrace_finite_pi_le {n : ℕ} (hfin : ∀ w₀ : W, { w : W | w < w₀ }.Finite)
    (z : Fin n → W) : { y : Fin n → W | y ≤ z }.Finite := by
  have hcoord : ∀ i : Fin n, { w : W | w ≤ z i }.Finite := fun i ↦ by
    have heq : { w : W | w ≤ z i } = insert (z i) { w : W | w < z i } := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, le_iff_eq_or_lt]
    rw [heq]; exact (hfin (z i)).insert (z i)
  exact (Set.Finite.pi' hcoord).subset fun y hy i ↦ hy i

lemma orderTrace_finite_pi_lt {n : ℕ} (hfin : ∀ w₀ : W, { w : W | w < w₀ }.Finite)
    (z : Fin n → W) : { y : Fin n → W | y < z }.Finite :=
  (orderTrace_finite_pi_le hfin z).subset fun _ (hy : _ < z) ↦ hy.le

/-- Exact cardinality formula `{ y : Fin n → W | y ≤ z }.ncard =
∏ i : Fin n, ({ w : W | w < z i }.ncard + 1)` under finite strict initial segments. -/
theorem orderTrace_ncard_pi_le {n : ℕ} (hfin : ∀ w₀ : W, { w : W | w < w₀ }.Finite)
    (z : Fin n → W) :
    { y : Fin n → W | y ≤ z }.ncard = ∏ i : Fin n, ({ w : W | w < z i }.ncard + 1) := by
  classical
  let t : Fin n → Finset W := fun i ↦ ((hfin (z i)).insert (z i)).toFinset
  have hcoe : ((Fintype.piFinset t : Finset (Fin n → W)) : Set (Fin n → W)) =
      { y : Fin n → W | y ≤ z } := by
    ext y; simp only [Finset.mem_coe, Fintype.mem_piFinset, t, Set.Finite.mem_toFinset,
      Set.mem_insert_iff, Set.mem_ofPred_eq, ← le_iff_eq_or_lt]
    exact Pi.le_def.symm
  rw [← hcoe, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    Set.ncard_insert_of_notMem (fun h : z i < z i ↦ lt_irrefl (z i) h) (hfin (z i))]

/-- Exact cardinality relation `{ y : Fin n → W | y < z }.ncard + 1 =
∏ i : Fin n, ({ w : W | w < z i }.ncard + 1)` under finite strict initial segments. -/
theorem orderTrace_ncard_pi_lt {n : ℕ} (hfin : ∀ w₀ : W, { w : W | w < w₀ }.Finite)
    (z : Fin n → W) :
    { y : Fin n → W | y < z }.ncard + 1 = ∏ i : Fin n, ({ w : W | w < z i }.ncard + 1) := by
  have hins : insert z { y : Fin n → W | y < z } = { y : Fin n → W | y ≤ z } := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, le_iff_eq_or_lt]
  rw [← orderTrace_ncard_pi_le hfin z, ← hins,
    Set.ncard_insert_of_notMem (fun h : z < z ↦ lt_irrefl z h) (orderTrace_finite_pi_lt hfin z)]

private lemma strictAnti_eval_of_strictPtwLT_chain {n m : ℕ}
    {c : Fin (m + 1) → ((Fin n → W) → (Fin n → W))}
    (hc : ∀ k : Fin m, OrderTraceCell.StrictPtwLT (c k.succ) (c k.castSucc))
    (x₀ : Fin n → W) : StrictAnti (fun k : Fin (m + 1) ↦ c k x₀) := by
  have hstep : ∀ (a b : ℕ) (hb : b < m + 1) (hab : a < b),
      c ⟨b, hb⟩ x₀ < c ⟨a, Nat.lt_trans hab hb⟩ x₀ := by
    intro a b; induction b with
    | zero => intro _ hab; exact absurd hab (Nat.not_lt_zero a)
    | succ b ih =>
      intro hb hab; have hsucc := hc ⟨b, Nat.lt_of_succ_lt_succ hb⟩ x₀
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      exacts [hsucc, hsucc.trans (ih (Nat.lt_of_succ_lt hb) hlt)]
  exact fun i j hij ↦ hstep i.1 j.1 j.2 hij
end FiniteInitialSegments

section NonemptyFiniteBounds
variable {W : Type u} [PartialOrder W] [Nonempty W]
/-- Every strictly `<₂`-decreasing chain `c : Fin (m + 1) → OrderTraceMap W n` of `m` reduction
steps satisfies `m ≤ { y : Fin n → W | y < c 0 x₀ }.ncard` for any `x₀ : Fin n → W` when strict
initial segments of `W` are finite. -/
theorem orderTrace_chain_length_le_ncard {n m : ℕ} {c : Fin (m + 1) → OrderTraceMap W n}
    (hfin : ∀ w₀ : W, { w : W | w < w₀ }.Finite) (hc : ∀ k : Fin m, c k.succ < c k.castSucc)
    (x₀ : Fin n → W) : m ≤ { y : Fin n → W | y < c 0 x₀ }.ncard := by
  have hanti := strictAnti_eval_of_strictPtwLT_chain (c := fun k ↦ (c k).toFun) hc x₀
  have hinj : Function.Injective (fun k : Fin m ↦ c k.succ x₀) :=
    fun _ _ hij ↦ Fin.succ_injective _ (hanti.injective hij)
  have hrange : Set.range (fun k : Fin m ↦ c k.succ x₀) ⊆ { y : Fin n → W | y < c 0 x₀ } := by
    rintro _ ⟨k, rfl⟩; exact hanti (Fin.succ_pos k)
  calc
    m = (Set.univ : Set (Fin m)).ncard := by simp
    _ = (Set.range (fun k : Fin m ↦ c k.succ x₀)).ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj]
    _ ≤ { y : Fin n → W | y < c 0 x₀ }.ncard :=
      Set.ncard_le_ncard hrange (orderTrace_finite_pi_lt hfin (c 0 x₀))

/-- Product initial-segment bound for `<₂`-decreasing chains in `OrderTraceMap W n`: a chain of `m`
strict steps from `c 0` satisfies `m + 1 ≤ ∏ i : Fin n, ({ w : W | w < c 0 x₀ i }.ncard + 1)`. -/
theorem orderTrace_chain_length_add_one_le_prod {n m : ℕ} {c : Fin (m + 1) → OrderTraceMap W n}
    (hfin : ∀ w₀ : W, { w : W | w < w₀ }.Finite) (hc : ∀ k : Fin m, c k.succ < c k.castSucc)
    (x₀ : Fin n → W) : m + 1 ≤ ∏ i : Fin n, ({ w : W | w < c 0 x₀ i }.ncard + 1) := by
  rw [← orderTrace_ncard_pi_lt hfin (c 0 x₀)]
  exact Nat.add_le_add_right (orderTrace_chain_length_le_ncard hfin hc x₀) 1
end NonemptyFiniteBounds

section NatWitnesses
/-- Strictly monotone unary shift map `x ↦ fun i ↦ x i + c` on `Fin 1 → ℕ`. -/
@[expose]
def natShiftMap (c : ℕ) : OrderTraceMap ℕ 1 where
  toFun x i := x i + c
  strictMono _ _ hxy := by
    rw [Pi.lt_def] at hxy ⊢; obtain ⟨hle, i₀, hi₀⟩ := hxy
    exact ⟨fun i ↦ Nat.add_le_add_right (hle i) c, i₀, Nat.add_lt_add_right hi₀ c⟩

lemma natShiftMap_def (c : ℕ) :
    natShiftMap c = ⟨fun x i ↦ x i + c, (natShiftMap c).strictMono⟩ := rfl

@[simp, grind =] lemma natShiftMap_apply (c : ℕ) (x : Fin 1 → ℕ) (i : Fin 1) :
    natShiftMap c x i = x i + c := rfl

lemma natShiftMap_lt_iff {a b : ℕ} : natShiftMap a < natShiftMap b ↔ a < b := by
  rw [OrderTraceMap.lt_iff]; refine ⟨fun h ↦ ?_, fun hab x ↦ Pi.lt_def.mpr
    ⟨fun i ↦ Nat.add_le_add_left hab.le (x i), 0, Nat.add_lt_add_left hab (x 0)⟩⟩
  obtain ⟨_, _, hi⟩ := Pi.lt_def.mp (h fun _ ↦ 0)
  simpa only [natShiftMap_apply, zero_add] using hi

/-- Concrete strict $3$-cell in `orderTraceCat ℕ` reducing `natShiftMap 2` to `natShiftMap 1`. -/
@[expose]
def natShiftRed : OrderTraceCell ℕ :=
  OrderTraceMap.cellOfLE (natShiftMap_lt_iff.mpr (by omega : 1 < 2)).le

lemma natShiftRed_def :
    natShiftRed = OrderTraceMap.cellOfLE (natShiftMap_lt_iff.mpr (by omega : 1 < 2)).le := rfl

/-- Non-degeneracy witness: `orderTraceCat ℕ` is a genuine strict $3$-category that is not a strict
$2$-category (`¬ IsStrictNCat 2 (orderTraceCat ℕ)`). -/
theorem not_isStrictNCat_two_orderTraceCat_nat : ¬ IsStrictNCat 2 (orderTraceCat ℕ) := by
  rw [isStrictNCat_iff]; intro h
  have htwo := (OrderTraceMap.isNCell_two_cellOfLE_iff _).mp (natShiftRed_def ▸ h natShiftRed)
  have h12 : (1 : ℕ) = 2 := by
    simpa only [natShiftMap_apply, zero_add] using
      congrFun (congrFun (congrArg OrderTraceMap.toFun htwo) (fun _ ↦ 0)) 0
  omega

private lemma finite_lt_nat (w₀ : ℕ) : { w : ℕ | w < w₀ }.Finite := Set.finite_Iio w₀

private lemma ncard_lt_nat (w₀ : ℕ) : { w : ℕ | w < w₀ }.ncard = w₀ := by
  have heq : { w : ℕ | w < w₀ } = ((Finset.range w₀ : Finset ℕ) : Set ℕ) := by
    ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
  rw [heq, Set.ncard_coe_finset, Finset.card_range]

/-- Sharpness witness for `orderTrace_chain_length_le_ncard` on `orderTraceCat ℕ`: the $2$-step
strictly decreasing chain `natShiftMap 2 > natShiftMap 1 > natShiftMap 0` attains the exact upper
bound `{ y : Fin 1 → ℕ | y < natShiftMap 2 (fun _ ↦ 0) }.ncard = 2`. -/
theorem natShift_chain_length_eq_ncard :
    ∃ c : Fin 3 → OrderTraceMap ℕ 1,
      (∀ k : Fin 2, c k.succ < c k.castSucc) ∧
      { y : Fin 1 → ℕ | y < c 0 (fun _ ↦ 0) }.ncard = 2 := by
  refine ⟨fun k ↦ natShiftMap (2 - k.1), fun k ↦ natShiftMap_lt_iff.mpr ?_, ?_⟩
  · rw [Fin.val_succ, Fin.val_castSucc]; omega
  · simp only [Fin.val_zero, Nat.sub_zero]
    have hcard := orderTrace_ncard_pi_lt finite_lt_nat (natShiftMap 2 (fun _ ↦ 0))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      natShiftMap_apply, zero_add, ncard_lt_nat] at hcard
    omega

/-- Coordinate-permuting strictly monotone binary map `(x₀, x₁) ↦ (x₁ + c + 1, x₀ + c)` on
`Fin 2 → ℕ`, modeling a reversible 2-wire swap gate with additive move cost. -/
@[expose]
def natSwapCostMap (c : ℕ) : OrderTraceMap ℕ 2 where
  toFun x i := if i.1 = 0 then x 1 + c + 1 else x 0 + c
  strictMono _ _ hxy := by
    rw [Pi.lt_def] at hxy ⊢; obtain ⟨hle, i₀, hi₀⟩ := hxy; refine ⟨fun i ↦ ?_, ?_⟩
    · rcases i with ⟨_ | i, _⟩
      exacts [Nat.add_le_add_right (Nat.add_le_add_right (hle 1) c) 1,
        Nat.add_le_add_right (hle 0) c]
    · rcases i₀ with ⟨_ | _ | i₀, hi⟩
      · exact ⟨1, Nat.add_lt_add_right hi₀ c⟩
      · exact ⟨0, Nat.add_lt_add_right (Nat.add_lt_add_right hi₀ c) 1⟩
      · omega

lemma natSwapCostMap_def (c : ℕ) :
    natSwapCostMap c =
      ⟨fun x i ↦ if i.1 = 0 then x 1 + c + 1 else x 0 + c, (natSwapCostMap c).strictMono⟩ := rfl

lemma natSwapCostMap_zero_lt_one : natSwapCostMap 0 < natSwapCostMap 1 := by
  rw [OrderTraceMap.lt_iff]; intro x; refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩
  · rcases i with ⟨_ | i, _⟩
    · change x 1 + 0 + 1 ≤ x 1 + 1 + 1; omega
    · change x 0 + 0 ≤ x 0 + 1; omega
  · change x 1 + 0 + 1 < x 1 + 1 + 1; omega

/-- Strict binary $3$-cell in `orderTraceCat ℕ` reducing `natSwapCostMap 1` to
`natSwapCostMap 0`. -/
@[expose]
def natSwapRed : OrderTraceCell ℕ := OrderTraceMap.cellOfLE natSwapCostMap_zero_lt_one.le

lemma natSwapRed_def : natSwapRed = OrderTraceMap.cellOfLE natSwapCostMap_zero_lt_one.le := rfl

/-- Horizontal $3$-wire whiskering witness on `orderTraceCat ℕ`: composing the $2$-wire swap
reduction `natSwapRed` in parallel (`comp 0`) with a $1$-wire identity cell produces a strict
$3$-wire reduction (`arity = 3` and `¬ IsNCell 2`). -/
theorem not_isNCell_two_natSwapWhisker :
    ((orderTraceCat ℕ).comp 0 natSwapRed (OrderTraceCell.idOne 1) rfl).arity = 3 ∧
      ¬ (orderTraceCat ℕ).IsNCell 2
        ((orderTraceCat ℕ).comp 0 natSwapRed (OrderTraceCell.idOne 1) rfl) := by
  refine ⟨rfl, orderTraceCat_preservesStrictNonId.not_isNCell_comp_left (by omega) rfl ?_⟩
  rw [natSwapRed_def, OrderTraceMap.isNCell_two_cellOfLE_iff]
  exact natSwapCostMap_zero_lt_one.ne
end NatWitnesses

end PaperLib.CategoryTheory
