/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.CompleteSublattice

/-!
# Product Bilattices, Knowledge Orders, and Sub-Bilattices

Given two partially ordered sets or lattices $L_1$ and $L_2$, `PaperLib.ProductBilattice L₁ L₂`
equips the Cartesian product $L_1 \times L_2$ with two fundamental lattice orders:

1. **Twisted (truth) order (`≤`)**:
   $(p_1, q_1) \le (p_2, q_2) \iff p_1 \le p_2 \land q_2 \le q_1$,
   joining the first coordinate and meeting the second under `⊔`/`sSup`, and dually under
   `⊓`/`sInf`, with bounds $\bot = \langle \bot, \top \rangle$ and
   $\top = \langle \top, \bot \rangle$, canonical equivalence
   `PaperLib.ProductBilattice.equivProd`, order isomorphism
   `PaperLib.ProductBilattice.orderIsoProdDual`, and dual-swap isomorphism
   `PaperLib.ProductBilattice.swapOrderIso`.
2. **Knowledge (information/product) order (`PaperLib.ProductBilattice.klLE`)**:
   $\langle p_1, q_1 \rangle \le_k \langle p_2, q_2 \rangle \iff p_1 \le p_2 \land q_1 \le q_2$,
   with binary join `PaperLib.ProductBilattice.klSup`, binary meet
   `PaperLib.ProductBilattice.klInf`, arbitrary suprema `PaperLib.ProductBilattice.klSSup` and
   infima `PaperLib.ProductBilattice.klSInf`, corners `PaperLib.ProductBilattice.lowerCorner`
   ($\langle \bot, \bot \rangle$) and `PaperLib.ProductBilattice.upperCorner`
   ($\langle \top, \top \rangle$), interlacing monotonicity laws, and all six distributive bilattice
   laws mixing the twisted and knowledge lattice operations.
3. **Sub-bilattices and lower-cornered sublattices**:
   True sub-bilattices (`PaperLib.ProductBilattice.IsSubbilattice`,
   `PaperLib.ProductBilattice.IsBoundedSubbilattice`,
   `PaperLib.ProductBilattice.IsCompleteSubbilattice`) closed under both orders (and all four bounds
   in the bounded/complete cases), together with lower-cornered twisted sublattices
   (`PaperLib.ProductBilattice.IsLowerCorneredSublattice`,
   `PaperLib.ProductBilattice.IsCompleteLowerCorneredSublattice`), sublattice bundles, closure under
   intersections and products, hierarchy bridges, and separation witnesses.

All definitions and results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProductBilattice`, `PaperLib.ProductBilattice.equivProd`,
  `PaperLib.ProductBilattice.orderIsoProdDual`, `PaperLib.ProductBilattice.swapOrderIso`: twisted
  product bilattice carrier, order/lattice instances, and canonical order isomorphisms.
- `PaperLib.ProductBilattice.lowerCorner`, `PaperLib.ProductBilattice.upperCorner`,
  `PaperLib.ProductBilattice.klLE`, `PaperLib.ProductBilattice.klSup`,
  `PaperLib.ProductBilattice.klInf`, `PaperLib.ProductBilattice.klSSup`,
  `PaperLib.ProductBilattice.klSInf`: knowledge-order corners, relation, and lattice operations.
- `PaperLib.ProductBilattice.IsSubbilattice`,
  `PaperLib.ProductBilattice.IsBoundedSubbilattice`,
  `PaperLib.ProductBilattice.IsCompleteSubbilattice`: sub-bilattice predicates closed under both
  twisted and knowledge lattice operations.
- `PaperLib.ProductBilattice.IsLowerCorneredSublattice`,
  `PaperLib.ProductBilattice.IsCompleteLowerCorneredSublattice`: lower-cornered twisted sublattice
  predicates.

## Main results

- `PaperLib.ProductBilattice.instLattice`, `PaperLib.ProductBilattice.instDistribLattice`,
  `PaperLib.ProductBilattice.instBoundedOrder`, `PaperLib.ProductBilattice.instCompleteLattice`:
  twisted lattice, distributive, bounded, and complete lattice structures on
  `PaperLib.ProductBilattice L₁ L₂`.
- `PaperLib.ProductBilattice.sup_klLE_sup`, `PaperLib.ProductBilattice.inf_klLE_inf`,
  `PaperLib.ProductBilattice.klSup_le_klSup`, `PaperLib.ProductBilattice.klInf_le_klInf`,
  `PaperLib.ProductBilattice.inf_klSup_distrib`, `PaperLib.ProductBilattice.klInf_sup_distrib`,
  `PaperLib.ProductBilattice.sup_klInf_distrib`, `PaperLib.ProductBilattice.klSup_inf_distrib`,
  `PaperLib.ProductBilattice.klInf_klSup_distrib`,
  `PaperLib.ProductBilattice.klSup_klInf_distrib`: bilattice interlacing and distributive laws.
- `PaperLib.ProductBilattice.IsCompleteSubbilattice.isBoundedSubbilattice`,
  `PaperLib.ProductBilattice.IsBoundedSubbilattice.isLowerCorneredSublattice`,
  `PaperLib.ProductBilattice.IsCompleteSubbilattice.isCompleteLowerCorneredSublattice`,
  `PaperLib.ProductBilattice.isSubbilattice_iInter`,
  `PaperLib.ProductBilattice.isCompleteSubbilattice_iInter`,
  `PaperLib.ProductBilattice.exists_isSubbilattice_not_isBoundedSubbilattice`,
  `PaperLib.ProductBilattice.exists_isCompleteLowerCorneredSublattice_not_isSubbilattice`:
  hierarchy bridges, closure properties, and strict separation witnesses.

## References

- F. Bou, R. Jansana, and U. Rivieccio, *Varieties of interlaced bilattices*, Algebra Universalis
  **66** (2011), 115–141, `doi:10.1007/s00012-011-0151-2`.
- M. Fitting, *Bilattices and the semantics of logic programming*, J. Logic Programming **11**
  (1991), 91–116, `MR1133379`, `Zbl 0757.68028`.
- B. Mobasher, D. Pigozzi, G. Slutzki, and G. Voutsadakis, *A duality theory for bilattices*,
  Algebra Universalis **43** (2000), 109–125, `doi:10.1007/s000120050149`.
- U. Rivieccio, *An Algebraic Study of Bilattice-based Logics*, PhD thesis, Universitat de
  Barcelona, 2010, `doi:10.48550/arxiv.1010.2552`, `arXiv:1010.2552`.

## Tags

bilattice, product bilattice, twisted order, knowledge order, sub-bilattice, distributive bilattice
-/

public section

namespace PaperLib

/- Safe global instances below: `ProductBilattice` is a new carrier defined in this module. -/

/-- The **twisted product bilattice** $L_1 \times_{\preceq} L_2$ of two types $L_1$ and $L_2$. -/
@[ext] structure ProductBilattice (L₁ L₂ : Type*) where
  /-- The first coordinate of an element of `ProductBilattice L₁ L₂`. -/
  fst : L₁
  /-- The second coordinate of an element of `ProductBilattice L₁ L₂`. -/
  snd : L₂

namespace ProductBilattice

section ProductBilatticeOrder

variable {L₁ L₂ : Type*}

/-- Canonical bijection between `ProductBilattice L₁ L₂` and $L_1 \times L_2$. -/
@[expose] def equivProd : ProductBilattice L₁ L₂ ≃ L₁ × L₂ where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivProd_apply (x : ProductBilattice L₁ L₂) : equivProd x = (x.fst, x.snd) := rfl

@[simp, grind =]
lemma equivProd_symm_apply (x : L₁ × L₂) : equivProd.symm x = ⟨x.fst, x.snd⟩ := rfl

lemma equivProd_def :
    (equivProd : ProductBilattice L₁ L₂ ≃ L₁ × L₂) =
      ⟨fun x ↦ (x.fst, x.snd), fun x ↦ ⟨x.fst, x.snd⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp] lemma fst_equivProd_symm (x : L₁ × L₂) : (equivProd.symm x).fst = x.fst := rfl

@[simp] lemma snd_equivProd_symm (x : L₁ × L₂) : (equivProd.symm x).snd = x.snd := rfl

instance instInhabited [Inhabited L₁] [Inhabited L₂] : Inhabited (ProductBilattice L₁ L₂) :=
  ⟨⟨default, default⟩⟩

instance instNonempty [Nonempty L₁] [Nonempty L₂] : Nonempty (ProductBilattice L₁ L₂) :=
  Nonempty.map equivProd.symm inferInstance

instance instSubsingleton [Subsingleton L₁] [Subsingleton L₂] :
    Subsingleton (ProductBilattice L₁ L₂) := equivProd.injective.subsingleton

instance instNontrivialLeft [Nontrivial L₁] [Nonempty L₂] : Nontrivial (ProductBilattice L₁ L₂) :=
  equivProd.symm.injective.nontrivial

instance instNontrivialRight [Nonempty L₁] [Nontrivial L₂] : Nontrivial (ProductBilattice L₁ L₂) :=
  equivProd.symm.injective.nontrivial

/-- Explicit decidable equality on `ProductBilattice L₁ L₂` from decidable equality on factors. -/
@[expose, instance_reducible]
def decidableEq [DecidableEq L₁] [DecidableEq L₂] : DecidableEq (ProductBilattice L₁ L₂) :=
  fun x y ↦ decidable_of_iff (x.fst = y.fst ∧ x.snd = y.snd) ProductBilattice.ext_iff.symm

attribute [instance] decidableEq

instance instLE [LE L₁] [LE L₂] : LE (ProductBilattice L₁ L₂) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd

/-- Coordinatewise characterization of `≤` on `ProductBilattice L₁ L₂`. -/
lemma le_def [LE L₁] [LE L₂] {x y : ProductBilattice L₁ L₂} :
    x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd := Iff.rfl

@[simp, grind =] lemma mk_le_mk [LE L₁] [LE L₂] {p₁ p₂ : L₁} {q₁ q₂ : L₂} :
    (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) ≤ ⟨p₂, q₂⟩ ↔ p₁ ≤ p₂ ∧ q₂ ≤ q₁ := Iff.rfl

instance instPreorder [Preorder L₁] [Preorder L₂] : Preorder (ProductBilattice L₁ L₂) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.left.trans h₂.left, h₂.right.trans h₁.right⟩

/-- The first projection `ProductBilattice.fst` is monotone with respect to the twisted order. -/
lemma fst_mono [Preorder L₁] [Preorder L₂] : Monotone (@fst L₁ L₂) := fun _ _ h ↦ h.left

/-- The second projection `ProductBilattice.snd` is antitone with respect to the twisted order. -/
lemma snd_anti [Preorder L₁] [Preorder L₂] : Antitone (@snd L₁ L₂) := fun _ _ h ↦ h.right

lemma lt_def [Preorder L₁] [Preorder L₂] {x y : ProductBilattice L₁ L₂} :
    x < y ↔ (x.fst ≤ y.fst ∧ y.snd ≤ x.snd) ∧ ¬(y.fst ≤ x.fst ∧ x.snd ≤ y.snd) :=
  lt_iff_le_not_ge

instance instPartialOrder [PartialOrder L₁] [PartialOrder L₂] :
    PartialOrder (ProductBilattice L₁ L₂) where
  le_antisymm _ _ h₁ h₂ :=
    ProductBilattice.ext (le_antisymm h₁.left h₂.left) (le_antisymm h₂.right h₁.right)

/-- Strict inequality in `ProductBilattice L₁ L₂` characterized coordinatewise. -/
lemma lt_iff [PartialOrder L₁] [PartialOrder L₂] {x y : ProductBilattice L₁ L₂} :
    x < y ↔ x.fst < y.fst ∧ y.snd ≤ x.snd ∨ x.fst ≤ y.fst ∧ y.snd < x.snd := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hnot⟩ ↦ ?_, ?_⟩
  · by_cases h₁' : y.fst ≤ x.fst
    · exact Or.inr ⟨h₁, lt_of_le_not_ge h₂ fun h₂' ↦ hnot ⟨h₁', h₂'⟩⟩
    · exact Or.inl ⟨lt_of_le_not_ge h₁ h₁', h₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨⟨h₁.le, h₂⟩, fun h ↦ h₁.not_ge h.left⟩
    · exact ⟨⟨h₁, h₂.le⟩, fun h ↦ h₂.not_ge h.right⟩

/-- Coordinatewise characterization of strict inequality between pairs. -/
lemma mk_lt_mk [PartialOrder L₁] [PartialOrder L₂] {p₁ p₂ : L₁} {q₁ q₂ : L₂} :
    (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) < ⟨p₂, q₂⟩ ↔
      p₁ < p₂ ∧ q₂ ≤ q₁ ∨ p₁ ≤ p₂ ∧ q₂ < q₁ := lt_iff

/-- Canonical order isomorphism $L_1 \times_{\preceq} L_2 \simeq_o L_1 \times L_2^{\mathrm{op}}$. -/
@[expose] def orderIsoProdDual [LE L₁] [LE L₂] : ProductBilattice L₁ L₂ ≃o L₁ × L₂ᵒᵈ where
  toFun x := (x.fst, OrderDual.toDual x.snd)
  invFun x := ⟨x.fst, OrderDual.ofDual x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma orderIsoProdDual_apply [LE L₁] [LE L₂] (x : ProductBilattice L₁ L₂) :
    orderIsoProdDual x = (x.fst, OrderDual.toDual x.snd) := rfl

@[simp, grind =] lemma orderIsoProdDual_symm_apply [LE L₁] [LE L₂] (x : L₁ × L₂ᵒᵈ) :
    orderIsoProdDual.symm x = ⟨x.fst, OrderDual.ofDual x.snd⟩ := rfl

lemma orderIsoProdDual_def [LE L₁] [LE L₂] :
    (orderIsoProdDual : ProductBilattice L₁ L₂ ≃o L₁ × L₂ᵒᵈ) =
      ⟨⟨fun x ↦ (x.fst, OrderDual.toDual x.snd), fun x ↦ ⟨x.fst, OrderDual.ofDual x.snd⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ := rfl

/-- Canonical dual-swap order isomorphism
$(L_1 \times_{\preceq} L_2)^{\mathrm{op}} \simeq_o L_2 \times_{\preceq} L_1$. -/
@[expose] def swapOrderIso [LE L₁] [LE L₂] :
    (ProductBilattice L₁ L₂)ᵒᵈ ≃o ProductBilattice L₂ L₁ where
  toFun x := ⟨(OrderDual.ofDual x).snd, (OrderDual.ofDual x).fst⟩
  invFun y := OrderDual.toDual ⟨y.snd, y.fst⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm

@[simp, grind =] lemma swapOrderIso_apply [LE L₁] [LE L₂] (x : (ProductBilattice L₁ L₂)ᵒᵈ) :
    swapOrderIso x = ⟨(OrderDual.ofDual x).snd, (OrderDual.ofDual x).fst⟩ := rfl

@[simp, grind =] lemma swapOrderIso_symm_apply [LE L₁] [LE L₂] (y : ProductBilattice L₂ L₁) :
    swapOrderIso.symm y = OrderDual.toDual ⟨y.snd, y.fst⟩ := rfl

lemma swapOrderIso_def [LE L₁] [LE L₂] :
    (swapOrderIso : (ProductBilattice L₁ L₂)ᵒᵈ ≃o ProductBilattice L₂ L₁) =
      ⟨⟨fun x ↦ ⟨(OrderDual.ofDual x).snd, (OrderDual.ofDual x).fst⟩,
        fun y ↦ OrderDual.toDual ⟨y.snd, y.fst⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, and_comm⟩ := rfl

end ProductBilatticeOrder

section ProductBilatticeLattice

variable {L₁ L₂ : Type*}

instance instMax [Max L₁] [Min L₂] : Max (ProductBilattice L₁ L₂) where
  max x y := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd⟩

instance instMin [Min L₁] [Max L₂] : Min (ProductBilattice L₁ L₂) where
  min x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd⟩

lemma sup_def [Max L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    x ⊔ y = ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd⟩ := rfl

lemma inf_def [Min L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    x ⊓ y = ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd⟩ := rfl

@[simp, grind =] lemma mk_sup_mk [Max L₁] [Min L₂] (p₁ p₂ : L₁) (q₁ q₂ : L₂) :
    (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) ⊔ ⟨p₂, q₂⟩ = ⟨p₁ ⊔ p₂, q₁ ⊓ q₂⟩ := rfl

@[simp, grind =] lemma mk_inf_mk [Min L₁] [Max L₂] (p₁ p₂ : L₁) (q₁ q₂ : L₂) :
    (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) ⊓ ⟨p₂, q₂⟩ = ⟨p₁ ⊓ p₂, q₁ ⊔ q₂⟩ := rfl

@[simp, grind =] lemma fst_sup [Max L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    (x ⊔ y).fst = x.fst ⊔ y.fst := rfl

@[simp, grind =] lemma snd_sup [Max L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    (x ⊔ y).snd = x.snd ⊓ y.snd := rfl

@[simp, grind =] lemma fst_inf [Min L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    (x ⊓ y).fst = x.fst ⊓ y.fst := rfl

@[simp, grind =] lemma snd_inf [Min L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    (x ⊓ y).snd = x.snd ⊔ y.snd := rfl

instance instSemilatticeSup [SemilatticeSup L₁] [SemilatticeInf L₂] :
    SemilatticeSup (ProductBilattice L₁ L₂) where
  sup := Max.max
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.left h₂.left, le_inf h₁.right h₂.right⟩

instance instSemilatticeInf [SemilatticeInf L₁] [SemilatticeSup L₂] :
    SemilatticeInf (ProductBilattice L₁ L₂) where
  inf := Min.min
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.left h₂.left, sup_le h₁.right h₂.right⟩

instance instLattice [Lattice L₁] [Lattice L₂] : Lattice (ProductBilattice L₁ L₂) where
  __ := instSemilatticeSup
  __ := instSemilatticeInf

instance instDistribLattice [DistribLattice L₁] [DistribLattice L₂] :
    DistribLattice (ProductBilattice L₁ L₂) where
  le_sup_inf _ _ _ := ⟨le_sup_inf, inf_sup_le⟩

instance instBot [Bot L₁] [Top L₂] : Bot (ProductBilattice L₁ L₂) where bot := ⟨⊥, ⊤⟩

instance instTop [Top L₁] [Bot L₂] : Top (ProductBilattice L₁ L₂) where top := ⟨⊤, ⊥⟩

lemma bot_def [Bot L₁] [Top L₂] : (⊥ : ProductBilattice L₁ L₂) = ⟨⊥, ⊤⟩ := rfl

lemma top_def [Top L₁] [Bot L₂] : (⊤ : ProductBilattice L₁ L₂) = ⟨⊤, ⊥⟩ := rfl

@[simp, grind =] lemma fst_bot [Bot L₁] [Top L₂] : (⊥ : ProductBilattice L₁ L₂).fst = ⊥ := rfl

@[simp, grind =] lemma snd_bot [Bot L₁] [Top L₂] : (⊥ : ProductBilattice L₁ L₂).snd = ⊤ := rfl

@[simp, grind =] lemma fst_top [Top L₁] [Bot L₂] : (⊤ : ProductBilattice L₁ L₂).fst = ⊤ := rfl

@[simp, grind =] lemma snd_top [Top L₁] [Bot L₂] : (⊤ : ProductBilattice L₁ L₂).snd = ⊥ := rfl

/-- The lower corner $\langle \bot, \bot \rangle$ of `ProductBilattice L₁ L₂`. -/
@[expose] def lowerCorner [Bot L₁] [Bot L₂] : ProductBilattice L₁ L₂ := ⟨⊥, ⊥⟩

/-- The upper corner $\langle \top, \top \rangle$ of `ProductBilattice L₁ L₂`. -/
@[expose] def upperCorner [Top L₁] [Top L₂] : ProductBilattice L₁ L₂ := ⟨⊤, ⊤⟩

lemma lowerCorner_def [Bot L₁] [Bot L₂] : (lowerCorner : ProductBilattice L₁ L₂) = ⟨⊥, ⊥⟩ := rfl

lemma upperCorner_def [Top L₁] [Top L₂] : (upperCorner : ProductBilattice L₁ L₂) = ⟨⊤, ⊤⟩ := rfl

@[simp, grind =]
lemma fst_lowerCorner [Bot L₁] [Bot L₂] : (lowerCorner : ProductBilattice L₁ L₂).fst = ⊥ := rfl

@[simp, grind =]
lemma snd_lowerCorner [Bot L₁] [Bot L₂] : (lowerCorner : ProductBilattice L₁ L₂).snd = ⊥ := rfl

@[simp, grind =]
lemma fst_upperCorner [Top L₁] [Top L₂] : (upperCorner : ProductBilattice L₁ L₂).fst = ⊤ := rfl

@[simp, grind =]
lemma snd_upperCorner [Top L₁] [Top L₂] : (upperCorner : ProductBilattice L₁ L₂).snd = ⊤ := rfl

lemma equivProd_bot [Bot L₁] [Top L₂] : equivProd (⊥ : ProductBilattice L₁ L₂) = (⊥, ⊤) := rfl

lemma equivProd_top [Top L₁] [Bot L₂] : equivProd (⊤ : ProductBilattice L₁ L₂) = (⊤, ⊥) := rfl

lemma equivProd_lowerCorner [Bot L₁] [Bot L₂] :
    equivProd (lowerCorner : ProductBilattice L₁ L₂) = (⊥, ⊥) := rfl

lemma equivProd_upperCorner [Top L₁] [Top L₂] :
    equivProd (upperCorner : ProductBilattice L₁ L₂) = (⊤, ⊤) := rfl

lemma equivProd_sup [Max L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    equivProd (x ⊔ y) = (x.fst ⊔ y.fst, x.snd ⊓ y.snd) := rfl

lemma equivProd_inf [Min L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    equivProd (x ⊓ y) = (x.fst ⊓ y.fst, x.snd ⊔ y.snd) := rfl

/-- Product-order comparison of images under `ProductBilattice.equivProd`. -/
lemma equivProd_le_equivProd_iff [LE L₁] [LE L₂] (x y : ProductBilattice L₁ L₂) :
    equivProd x ≤ equivProd y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := Iff.rfl

/-- Joining `lowerCorner` and `upperCorner` in `ProductBilattice L₁ L₂` yields $\top$. -/
@[simp, grind =]
lemma lowerCorner_sup_upperCorner [SemilatticeSup L₁] [Bot L₁] [OrderTop L₁]
    [SemilatticeInf L₂] [OrderBot L₂] [Top L₂] :
    (lowerCorner : ProductBilattice L₁ L₂) ⊔ upperCorner = ⊤ := by
  ext <;> simp only [fst_sup, snd_sup, fst_top, snd_top, fst_lowerCorner, snd_lowerCorner,
    fst_upperCorner, snd_upperCorner, sup_top_eq, bot_inf_eq]

/-- Meeting `lowerCorner` and `upperCorner` in `ProductBilattice L₁ L₂` yields $\bot$. -/
@[simp, grind =]
lemma lowerCorner_inf_upperCorner [SemilatticeInf L₁] [OrderBot L₁] [Top L₁]
    [SemilatticeSup L₂] [Bot L₂] [OrderTop L₂] :
    (lowerCorner : ProductBilattice L₁ L₂) ⊓ upperCorner = ⊥ := by
  ext <;> simp only [fst_inf, snd_inf, fst_bot, snd_bot, fst_lowerCorner, snd_lowerCorner,
    fst_upperCorner, snd_upperCorner, bot_inf_eq, sup_top_eq]

instance instOrderBot [LE L₁] [LE L₂] [OrderBot L₁] [OrderTop L₂] :
    OrderBot (ProductBilattice L₁ L₂) where bot_le _ := ⟨bot_le, le_top⟩

instance instOrderTop [LE L₁] [LE L₂] [OrderTop L₁] [OrderBot L₂] :
    OrderTop (ProductBilattice L₁ L₂) where le_top _ := ⟨le_top, bot_le⟩

instance instBoundedOrder [LE L₁] [LE L₂] [BoundedOrder L₁] [BoundedOrder L₂] :
    BoundedOrder (ProductBilattice L₁ L₂) where
  __ := instOrderTop
  __ := instOrderBot

instance instSupSet [SupSet L₁] [InfSet L₂] : SupSet (ProductBilattice L₁ L₂) where
  sSup S := ⟨sSup (fst '' S), sInf (snd '' S)⟩

instance instInfSet [InfSet L₁] [SupSet L₂] : InfSet (ProductBilattice L₁ L₂) where
  sInf S := ⟨sInf (fst '' S), sSup (snd '' S)⟩

lemma sSup_def [SupSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    sSup S = ⟨sSup (fst '' S), sInf (snd '' S)⟩ := rfl

lemma sInf_def [InfSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    sInf S = ⟨sInf (fst '' S), sSup (snd '' S)⟩ := rfl

@[simp, grind =] lemma fst_sSup [SupSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (sSup S).fst = sSup (fst '' S) := rfl

@[simp, grind =] lemma snd_sSup [SupSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (sSup S).snd = sInf (snd '' S) := rfl

@[simp, grind =] lemma fst_sInf [InfSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (sInf S).fst = sInf (fst '' S) := rfl

@[simp, grind =] lemma snd_sInf [InfSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (sInf S).snd = sSup (snd '' S) := rfl

@[simp, grind =]
lemma fst_iSup {ι : Sort*} [SupSet L₁] [InfSet L₂] (f : ι → ProductBilattice L₁ L₂) :
    (⨆ i, f i).fst = ⨆ i, (f i).fst := by rw [iSup, fst_sSup, ← Set.range_comp]; rfl

@[simp, grind =]
lemma snd_iSup {ι : Sort*} [SupSet L₁] [InfSet L₂] (f : ι → ProductBilattice L₁ L₂) :
    (⨆ i, f i).snd = ⨅ i, (f i).snd := by rw [iSup, snd_sSup, ← Set.range_comp]; rfl

@[simp, grind =]
lemma fst_iInf {ι : Sort*} [InfSet L₁] [SupSet L₂] (f : ι → ProductBilattice L₁ L₂) :
    (⨅ i, f i).fst = ⨅ i, (f i).fst := by rw [iInf, fst_sInf, ← Set.range_comp]; rfl

@[simp, grind =]
lemma snd_iInf {ι : Sort*} [InfSet L₁] [SupSet L₂] (f : ι → ProductBilattice L₁ L₂) :
    (⨅ i, f i).snd = ⨆ i, (f i).snd := by rw [iInf, snd_sInf, ← Set.range_comp]; rfl

/-- Indexed supremum of coordinate pairs in `ProductBilattice L₁ L₂`. -/
lemma iSup_mk {ι : Sort*} [SupSet L₁] [InfSet L₂] (p : ι → L₁) (q : ι → L₂) :
    (⨆ i, (⟨p i, q i⟩ : ProductBilattice L₁ L₂)) = ⟨⨆ i, p i, ⨅ i, q i⟩ :=
  ProductBilattice.ext (fst_iSup _) (snd_iSup _)

/-- Indexed infimum of coordinate pairs in `ProductBilattice L₁ L₂`. -/
lemma iInf_mk {ι : Sort*} [InfSet L₁] [SupSet L₂] (p : ι → L₁) (q : ι → L₂) :
    (⨅ i, (⟨p i, q i⟩ : ProductBilattice L₁ L₂)) = ⟨⨅ i, p i, ⨆ i, q i⟩ :=
  ProductBilattice.ext (fst_iInf _) (snd_iInf _)

instance instCompleteLattice [CompleteLattice L₁] [CompleteLattice L₂] :
    CompleteLattice (ProductBilattice L₁ L₂) where
  __ := instBoundedOrder
  isLUB_sSup _ :=
    ⟨fun _ hx ↦ ⟨le_sSup ⟨_, hx, rfl⟩, sInf_le ⟨_, hx, rfl⟩⟩,
      fun _ hb ↦ ⟨sSup_le fun _ ⟨_, hx, h⟩ ↦ h ▸ (hb hx).left,
        le_sInf fun _ ⟨_, hx, h⟩ ↦ h ▸ (hb hx).right⟩⟩
  isGLB_sInf _ :=
    ⟨fun _ hx ↦ ⟨sInf_le ⟨_, hx, rfl⟩, le_sSup ⟨_, hx, rfl⟩⟩,
      fun _ hb ↦ ⟨le_sInf fun _ ⟨_, hx, h⟩ ↦ h ▸ (hb hx).left,
        sSup_le fun _ ⟨_, hx, h⟩ ↦ h ▸ (hb hx).right⟩⟩

end ProductBilatticeLattice

section KnowledgeOrder

variable {L₁ L₂ : Type*}

/-- The **knowledge (information/product) order** $\le_k$ on `ProductBilattice L₁ L₂`. -/
@[expose] def klLE [LE L₁] [LE L₂] (x y : ProductBilattice L₁ L₂) : Prop :=
  x.fst ≤ y.fst ∧ x.snd ≤ y.snd

lemma klLE_def [LE L₁] [LE L₂] :
    (klLE : ProductBilattice L₁ L₂ → ProductBilattice L₁ L₂ → Prop) =
      fun x y ↦ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := rfl

/-- Coordinatewise characterization of `ProductBilattice.klLE`. -/
lemma klLE_iff [LE L₁] [LE L₂] {x y : ProductBilattice L₁ L₂} :
    klLE x y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := Iff.rfl

@[simp, grind =] lemma mk_klLE_mk [LE L₁] [LE L₂] {p₁ p₂ : L₁} {q₁ q₂ : L₂} :
    klLE (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) ⟨p₂, q₂⟩ ↔ p₁ ≤ p₂ ∧ q₁ ≤ q₂ := Iff.rfl

/-- `ProductBilattice.klLE` coincides with the product order via `ProductBilattice.equivProd`. -/
lemma klLE_iff_equivProd_le [LE L₁] [LE L₂] {x y : ProductBilattice L₁ L₂} :
    klLE x y ↔ equivProd x ≤ equivProd y := Iff.rfl

/-- Explicit decidability of `ProductBilattice.klLE` from decidable orders on the factors. -/
@[expose, instance_reducible]
def decidableKlLE [LE L₁] [LE L₂]
    [DecidableRel (· ≤ · : L₁ → L₁ → Prop)] [DecidableRel (· ≤ · : L₂ → L₂ → Prop)] :
    DecidableRel (klLE : ProductBilattice L₁ L₂ → ProductBilattice L₁ L₂ → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.fst ≤ y.fst ∧ x.snd ≤ y.snd))

attribute [instance] decidableKlLE

/-- Reflexivity of `ProductBilattice.klLE` when both factors are preorders. -/
lemma klLE_refl [Preorder L₁] [Preorder L₂] (x : ProductBilattice L₁ L₂) : klLE x x :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `ProductBilattice.klLE` when both factors are preorders. -/
lemma klLE_trans [Preorder L₁] [Preorder L₂] {x y z : ProductBilattice L₁ L₂}
    (h₁ : klLE x y) (h₂ : klLE y z) : klLE x z := ⟨h₁.left.trans h₂.left, h₁.right.trans h₂.right⟩

/-- Antisymmetry of `ProductBilattice.klLE` when both factors are partial orders. -/
lemma klLE_antisymm [PartialOrder L₁] [PartialOrder L₂] {x y : ProductBilattice L₁ L₂}
    (h₁ : klLE x y) (h₂ : klLE y x) : x = y :=
  ProductBilattice.ext (le_antisymm h₁.left h₂.left) (le_antisymm h₁.right h₂.right)

/-- First coordinate projection is monotone with respect to `ProductBilattice.klLE`. -/
lemma klLE_fst_mono [LE L₁] [LE L₂] {x y : ProductBilattice L₁ L₂} (h : klLE x y) :
    x.fst ≤ y.fst := h.left

/-- Second coordinate projection is monotone with respect to `ProductBilattice.klLE`. -/
lemma klLE_snd_mono [LE L₁] [LE L₂] {x y : ProductBilattice L₁ L₂} (h : klLE x y) :
    x.snd ≤ y.snd := h.right

/-- Knowledge (information) binary join on `ProductBilattice L₁ L₂`. -/
@[expose] def klSup [Max L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) : ProductBilattice L₁ L₂ :=
  ⟨x.fst ⊔ y.fst, x.snd ⊔ y.snd⟩

lemma klSup_def [Max L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    klSup x y = ⟨x.fst ⊔ y.fst, x.snd ⊔ y.snd⟩ := rfl

@[simp, grind =] lemma mk_klSup_mk [Max L₁] [Max L₂] (p₁ p₂ : L₁) (q₁ q₂ : L₂) :
    klSup (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) ⟨p₂, q₂⟩ = ⟨p₁ ⊔ p₂, q₁ ⊔ q₂⟩ := rfl

@[simp, grind =] lemma fst_klSup [Max L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    (klSup x y).fst = x.fst ⊔ y.fst := rfl

@[simp, grind =] lemma snd_klSup [Max L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    (klSup x y).snd = x.snd ⊔ y.snd := rfl

lemma equivProd_klSup [Max L₁] [Max L₂] (x y : ProductBilattice L₁ L₂) :
    equivProd (klSup x y) = (x.fst ⊔ y.fst, x.snd ⊔ y.snd) := rfl

/-- Left knowledge-order inclusion into `ProductBilattice.klSup`. -/
lemma le_klSup_left [SemilatticeSup L₁] [SemilatticeSup L₂] (x y : ProductBilattice L₁ L₂) :
    klLE x (klSup x y) := ⟨le_sup_left, le_sup_left⟩

/-- Right knowledge-order inclusion into `ProductBilattice.klSup`. -/
lemma le_klSup_right [SemilatticeSup L₁] [SemilatticeSup L₂] (x y : ProductBilattice L₁ L₂) :
    klLE y (klSup x y) := ⟨le_sup_right, le_sup_right⟩

/-- Least-upper-bound introduction for `ProductBilattice.klSup`. -/
lemma klSup_le [SemilatticeSup L₁] [SemilatticeSup L₂] {x y z : ProductBilattice L₁ L₂}
    (h₁ : klLE x z) (h₂ : klLE y z) : klLE (klSup x y) z :=
  ⟨sup_le h₁.left h₂.left, sup_le h₁.right h₂.right⟩

/-- Least-upper-bound equivalence for `ProductBilattice.klSup`. -/
lemma klSup_le_iff [SemilatticeSup L₁] [SemilatticeSup L₂] {x y z : ProductBilattice L₁ L₂} :
    klLE (klSup x y) z ↔ klLE x z ∧ klLE y z :=
  ⟨fun h ↦ ⟨klLE_trans (le_klSup_left x y) h, klLE_trans (le_klSup_right x y) h⟩,
    fun h ↦ klSup_le h.left h.right⟩

/-- Commutativity of `ProductBilattice.klSup`. -/
lemma klSup_comm [SemilatticeSup L₁] [SemilatticeSup L₂] (x y : ProductBilattice L₁ L₂) :
    klSup x y = klSup y x := ProductBilattice.ext (sup_comm x.fst y.fst) (sup_comm x.snd y.snd)

/-- Associativity of `ProductBilattice.klSup`. -/
lemma klSup_assoc [SemilatticeSup L₁] [SemilatticeSup L₂] (x y z : ProductBilattice L₁ L₂) :
    klSup (klSup x y) z = klSup x (klSup y z) :=
  ProductBilattice.ext (sup_assoc x.fst y.fst z.fst) (sup_assoc x.snd y.snd z.snd)

/-- Idempotence of `ProductBilattice.klSup`. -/
@[simp] lemma klSup_idem [SemilatticeSup L₁] [SemilatticeSup L₂] (x : ProductBilattice L₁ L₂) :
    klSup x x = x := ProductBilattice.ext (sup_idem x.fst) (sup_idem x.snd)

/-- Knowledge (information) binary meet on `ProductBilattice L₁ L₂`. -/
@[expose] def klInf [Min L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) : ProductBilattice L₁ L₂ :=
  ⟨x.fst ⊓ y.fst, x.snd ⊓ y.snd⟩

lemma klInf_def [Min L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    klInf x y = ⟨x.fst ⊓ y.fst, x.snd ⊓ y.snd⟩ := rfl

@[simp, grind =] lemma mk_klInf_mk [Min L₁] [Min L₂] (p₁ p₂ : L₁) (q₁ q₂ : L₂) :
    klInf (⟨p₁, q₁⟩ : ProductBilattice L₁ L₂) ⟨p₂, q₂⟩ = ⟨p₁ ⊓ p₂, q₁ ⊓ q₂⟩ := rfl

@[simp, grind =] lemma fst_klInf [Min L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    (klInf x y).fst = x.fst ⊓ y.fst := rfl

@[simp, grind =] lemma snd_klInf [Min L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    (klInf x y).snd = x.snd ⊓ y.snd := rfl

lemma equivProd_klInf [Min L₁] [Min L₂] (x y : ProductBilattice L₁ L₂) :
    equivProd (klInf x y) = (x.fst ⊓ y.fst, x.snd ⊓ y.snd) := rfl

/-- Left knowledge-order projection from `ProductBilattice.klInf`. -/
lemma klInf_le_left [SemilatticeInf L₁] [SemilatticeInf L₂] (x y : ProductBilattice L₁ L₂) :
    klLE (klInf x y) x := ⟨inf_le_left, inf_le_left⟩

/-- Right knowledge-order projection from `ProductBilattice.klInf`. -/
lemma klInf_le_right [SemilatticeInf L₁] [SemilatticeInf L₂] (x y : ProductBilattice L₁ L₂) :
    klLE (klInf x y) y := ⟨inf_le_right, inf_le_right⟩

/-- Greatest-lower-bound introduction for `ProductBilattice.klInf`. -/
lemma le_klInf [SemilatticeInf L₁] [SemilatticeInf L₂] {x y z : ProductBilattice L₁ L₂}
    (h₁ : klLE z x) (h₂ : klLE z y) : klLE z (klInf x y) :=
  ⟨le_inf h₁.left h₂.left, le_inf h₁.right h₂.right⟩

/-- Greatest-lower-bound equivalence for `ProductBilattice.klInf`. -/
lemma le_klInf_iff [SemilatticeInf L₁] [SemilatticeInf L₂] {x y z : ProductBilattice L₁ L₂} :
    klLE z (klInf x y) ↔ klLE z x ∧ klLE z y :=
  ⟨fun h ↦ ⟨klLE_trans h (klInf_le_left x y), klLE_trans h (klInf_le_right x y)⟩,
    fun h ↦ le_klInf h.left h.right⟩

/-- Commutativity of `ProductBilattice.klInf`. -/
lemma klInf_comm [SemilatticeInf L₁] [SemilatticeInf L₂] (x y : ProductBilattice L₁ L₂) :
    klInf x y = klInf y x := ProductBilattice.ext (inf_comm x.fst y.fst) (inf_comm x.snd y.snd)

/-- Associativity of `ProductBilattice.klInf`. -/
lemma klInf_assoc [SemilatticeInf L₁] [SemilatticeInf L₂] (x y z : ProductBilattice L₁ L₂) :
    klInf (klInf x y) z = klInf x (klInf y z) :=
  ProductBilattice.ext (inf_assoc x.fst y.fst z.fst) (inf_assoc x.snd y.snd z.snd)

/-- Idempotence of `ProductBilattice.klInf`. -/
@[simp] lemma klInf_idem [SemilatticeInf L₁] [SemilatticeInf L₂] (x : ProductBilattice L₁ L₂) :
    klInf x x = x := ProductBilattice.ext (inf_idem x.fst) (inf_idem x.snd)

/-- `lowerCorner` is the least element for `ProductBilattice.klLE`. -/
lemma lowerCorner_klLE [LE L₁] [LE L₂] [OrderBot L₁] [OrderBot L₂]
    (x : ProductBilattice L₁ L₂) : klLE lowerCorner x := ⟨bot_le, bot_le⟩

/-- `upperCorner` is the greatest element for `ProductBilattice.klLE`. -/
lemma klLE_upperCorner [LE L₁] [LE L₂] [OrderTop L₁] [OrderTop L₂]
    (x : ProductBilattice L₁ L₂) : klLE x upperCorner := ⟨le_top, le_top⟩

/-- Knowledge join of `lowerCorner` and `upperCorner` equals `upperCorner`. -/
@[simp, grind =]
lemma lowerCorner_klSup_upperCorner [SemilatticeSup L₁] [Bot L₁] [OrderTop L₁]
    [SemilatticeSup L₂] [Bot L₂] [OrderTop L₂] :
    klSup (lowerCorner : ProductBilattice L₁ L₂) upperCorner = upperCorner := by
  ext <;> simp only [fst_klSup, snd_klSup, fst_lowerCorner, snd_lowerCorner,
    fst_upperCorner, snd_upperCorner, sup_top_eq]

/-- Knowledge meet of `lowerCorner` and `upperCorner` equals `lowerCorner`. -/
@[simp, grind =]
lemma lowerCorner_klInf_upperCorner [SemilatticeInf L₁] [OrderBot L₁] [Top L₁]
    [SemilatticeInf L₂] [OrderBot L₂] [Top L₂] :
    klInf (lowerCorner : ProductBilattice L₁ L₂) upperCorner = lowerCorner := by
  ext <;> simp only [fst_klInf, snd_klInf, fst_lowerCorner, snd_lowerCorner,
    fst_upperCorner, snd_upperCorner, bot_inf_eq]

/-- Knowledge join of $\bot$ and $\top$ yields `upperCorner`. -/
@[simp, grind =]
lemma bot_klSup_top [SemilatticeSup L₁] [Bot L₁] [OrderTop L₁]
    [SemilatticeSup L₂] [Bot L₂] [OrderTop L₂] :
    klSup (⊥ : ProductBilattice L₁ L₂) ⊤ = upperCorner := by
  ext <;> simp only [fst_klSup, snd_klSup, fst_bot, snd_bot, fst_top, snd_top,
    fst_upperCorner, snd_upperCorner, sup_top_eq, top_sup_eq]

/-- Knowledge meet of $\bot$ and $\top$ yields `lowerCorner`. -/
@[simp, grind =]
lemma bot_klInf_top [SemilatticeInf L₁] [OrderBot L₁] [Top L₁]
    [SemilatticeInf L₂] [OrderBot L₂] [Top L₂] :
    klInf (⊥ : ProductBilattice L₁ L₂) ⊤ = lowerCorner := by
  ext <;> simp only [fst_klInf, snd_klInf, fst_bot, snd_bot, fst_top, snd_top,
    fst_lowerCorner, snd_lowerCorner, bot_inf_eq, inf_bot_eq]

/-- Arbitrary knowledge supremum on `ProductBilattice L₁ L₂`. -/
@[expose] def klSSup [SupSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    ProductBilattice L₁ L₂ := ⟨sSup (fst '' S), sSup (snd '' S)⟩

/-- Arbitrary knowledge infimum on `ProductBilattice L₁ L₂`. -/
@[expose] def klSInf [InfSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    ProductBilattice L₁ L₂ := ⟨sInf (fst '' S), sInf (snd '' S)⟩

lemma klSSup_def [SupSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    klSSup S = ⟨sSup (fst '' S), sSup (snd '' S)⟩ := rfl

lemma klSInf_def [InfSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    klSInf S = ⟨sInf (fst '' S), sInf (snd '' S)⟩ := rfl

@[simp, grind =] lemma fst_klSSup [SupSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (klSSup S).fst = sSup (fst '' S) := rfl

@[simp, grind =] lemma snd_klSSup [SupSet L₁] [SupSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (klSSup S).snd = sSup (snd '' S) := rfl

@[simp, grind =] lemma fst_klSInf [InfSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (klSInf S).fst = sInf (fst '' S) := rfl

@[simp, grind =] lemma snd_klSInf [InfSet L₁] [InfSet L₂] (S : Set (ProductBilattice L₁ L₂)) :
    (klSInf S).snd = sInf (snd '' S) := rfl

/-- The arbitrary knowledge supremum of the empty set is `lowerCorner`. -/
@[simp] lemma klSSup_empty [CompleteLattice L₁] [CompleteLattice L₂] :
    klSSup (∅ : Set (ProductBilattice L₁ L₂)) = lowerCorner := by ext <;> simp

/-- The arbitrary knowledge infimum of the empty set is `upperCorner`. -/
@[simp] lemma klSInf_empty [CompleteLattice L₁] [CompleteLattice L₂] :
    klSInf (∅ : Set (ProductBilattice L₁ L₂)) = upperCorner := by ext <;> simp

/-- Every element of $S$ lies below `ProductBilattice.klSSup S` in the knowledge order. -/
lemma le_klSSup_of_mem [CompleteLattice L₁] [CompleteLattice L₂]
    {S : Set (ProductBilattice L₁ L₂)} {x : ProductBilattice L₁ L₂} (hx : x ∈ S) :
    klLE x (klSSup S) := ⟨le_sSup ⟨x, hx, rfl⟩, le_sSup ⟨x, hx, rfl⟩⟩

/-- Least-upper-bound property for `ProductBilattice.klSSup`. -/
lemma klSSup_le [CompleteLattice L₁] [CompleteLattice L₂]
    {S : Set (ProductBilattice L₁ L₂)} {b : ProductBilattice L₁ L₂}
    (hb : ∀ x ∈ S, klLE x b) : klLE (klSSup S) b :=
  ⟨sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ (hb x hx).left,
    sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ (hb x hx).right⟩

/-- `ProductBilattice.klSInf S` lies below every element of $S$ in the knowledge order. -/
lemma klSInf_le_of_mem [CompleteLattice L₁] [CompleteLattice L₂]
    {S : Set (ProductBilattice L₁ L₂)} {x : ProductBilattice L₁ L₂} (hx : x ∈ S) :
    klLE (klSInf S) x := ⟨sInf_le ⟨x, hx, rfl⟩, sInf_le ⟨x, hx, rfl⟩⟩

/-- Greatest-lower-bound property for `ProductBilattice.klSInf`. -/
lemma le_klSInf [CompleteLattice L₁] [CompleteLattice L₂]
    {S : Set (ProductBilattice L₁ L₂)} {b : ProductBilattice L₁ L₂}
    (hb : ∀ x ∈ S, klLE b x) : klLE b (klSInf S) :=
  ⟨le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ (hb x hx).left,
    le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ (hb x hx).right⟩

section BilatticeLaws

variable [Lattice L₁] [Lattice L₂]

/-- Interlacing monotonicity of twisted join `⊔` with respect to `ProductBilattice.klLE`. -/
lemma sup_klLE_sup {x₁ x₂ y₁ y₂ : ProductBilattice L₁ L₂}
    (h₁ : klLE x₁ y₁) (h₂ : klLE x₂ y₂) : klLE (x₁ ⊔ x₂) (y₁ ⊔ y₂) :=
  ⟨sup_le_sup h₁.left h₂.left, inf_le_inf h₁.right h₂.right⟩

/-- Interlacing monotonicity of twisted meet `⊓` with respect to `ProductBilattice.klLE`. -/
lemma inf_klLE_inf {x₁ x₂ y₁ y₂ : ProductBilattice L₁ L₂}
    (h₁ : klLE x₁ y₁) (h₂ : klLE x₂ y₂) : klLE (x₁ ⊓ x₂) (y₁ ⊓ y₂) :=
  ⟨inf_le_inf h₁.left h₂.left, sup_le_sup h₁.right h₂.right⟩

/-- Interlacing monotonicity of `ProductBilattice.klSup` with respect to `≤`. -/
lemma klSup_le_klSup {x₁ x₂ y₁ y₂ : ProductBilattice L₁ L₂}
    (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) : klSup x₁ x₂ ≤ klSup y₁ y₂ :=
  ⟨sup_le_sup h₁.left h₂.left, sup_le_sup h₁.right h₂.right⟩

/-- Interlacing monotonicity of `ProductBilattice.klInf` with respect to `≤`. -/
lemma klInf_le_klInf {x₁ x₂ y₁ y₂ : ProductBilattice L₁ L₂}
    (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) : klInf x₁ x₂ ≤ klInf y₁ y₂ :=
  ⟨inf_le_inf h₁.left h₂.left, inf_le_inf h₁.right h₂.right⟩

end BilatticeLaws

section DistribBilatticeLaws

variable [DistribLattice L₁] [DistribLattice L₂]

/-- Distributive bilattice law: $x \sqcap (y \oplus z) = (x \sqcap y) \oplus (x \sqcap z)$. -/
lemma inf_klSup_distrib (x y z : ProductBilattice L₁ L₂) :
    x ⊓ klSup y z = klSup (x ⊓ y) (x ⊓ z) :=
  ProductBilattice.ext (inf_sup_left x.fst y.fst z.fst) (sup_sup_distrib_left x.snd y.snd z.snd)

/-- Distributive bilattice law: $x \otimes (y \sqcup z) = (x \otimes y) \sqcup (x \otimes z)$. -/
lemma klInf_sup_distrib (x y z : ProductBilattice L₁ L₂) :
    klInf x (y ⊔ z) = klInf x y ⊔ klInf x z :=
  ProductBilattice.ext (inf_sup_left x.fst y.fst z.fst) (inf_inf_distrib_left x.snd y.snd z.snd)

/-- Distributive bilattice law: $x \sqcup (y \otimes z) = (x \sqcup y) \otimes (x \sqcup z)$. -/
lemma sup_klInf_distrib (x y z : ProductBilattice L₁ L₂) :
    x ⊔ klInf y z = klInf (x ⊔ y) (x ⊔ z) :=
  ProductBilattice.ext (sup_inf_left x.fst y.fst z.fst) (inf_inf_distrib_left x.snd y.snd z.snd)

/-- Distributive bilattice law: $x \oplus (y \sqcap z) = (x \oplus y) \sqcap (x \oplus z)$. -/
lemma klSup_inf_distrib (x y z : ProductBilattice L₁ L₂) :
    klSup x (y ⊓ z) = klSup x y ⊓ klSup x z :=
  ProductBilattice.ext (sup_inf_left x.fst y.fst z.fst) (sup_sup_distrib_left x.snd y.snd z.snd)

/-- Distributive bilattice law: $x \otimes (y \oplus z) = (x \otimes y) \oplus (x \otimes z)$. -/
lemma klInf_klSup_distrib (x y z : ProductBilattice L₁ L₂) :
    klInf x (klSup y z) = klSup (klInf x y) (klInf x z) :=
  ProductBilattice.ext (inf_sup_left x.fst y.fst z.fst) (inf_sup_left x.snd y.snd z.snd)

/-- Distributive bilattice law: $x \oplus (y \otimes z) = (x \oplus y) \otimes (x \oplus z)$. -/
lemma klSup_klInf_distrib (x y z : ProductBilattice L₁ L₂) :
    klSup x (klInf y z) = klInf (klSup x y) (klSup x z) :=
  ProductBilattice.ext (sup_inf_left x.fst y.fst z.fst) (sup_inf_left x.snd y.snd z.snd)

end DistribBilatticeLaws

end KnowledgeOrder

section Subbilattices

section General

variable {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]

/-- A subset $B \subseteq L_1 \times_{\preceq} L_2$ is a **sub-bilattice** if it is closed under
both the twisted (`⊔`, `⊓`) and knowledge (`klSup`, `klInf`) operations. -/
@[expose] def IsSubbilattice (B : Set (ProductBilattice L₁ L₂)) : Prop :=
  IsSublattice B ∧
    (∀ ⦃x y : ProductBilattice L₁ L₂⦄, x ∈ B → y ∈ B → klSup x y ∈ B) ∧
    ∀ ⦃x y : ProductBilattice L₁ L₂⦄, x ∈ B → y ∈ B → klInf x y ∈ B

/-- Definitional unfolding of `ProductBilattice.IsSubbilattice`. -/
lemma isSubbilattice_iff {B : Set (ProductBilattice L₁ L₂)} :
    IsSubbilattice B ↔
      IsSublattice B ∧
        (∀ ⦃x y : ProductBilattice L₁ L₂⦄, x ∈ B → y ∈ B → klSup x y ∈ B) ∧
        ∀ ⦃x y : ProductBilattice L₁ L₂⦄, x ∈ B → y ∈ B → klInf x y ∈ B := Iff.rfl

namespace IsSubbilattice

lemma isSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B) : IsSublattice B :=
  hB.left

lemma supClosed {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B) : SupClosed B :=
  hB.left.supClosed

lemma infClosed {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B) : InfClosed B :=
  hB.left.infClosed

lemma sup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊔ y ∈ B := hB.supClosed hx hy

lemma inf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊓ y ∈ B := hB.infClosed hx hy

lemma klSup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : klSup x y ∈ B := hB.right.left hx hy

lemma klInf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : klInf x y ∈ B :=
  hB.right.right hx hy

/-- Turn a sub-bilattice into a bundled twisted `Sublattice`. -/
def toSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B) :
    Sublattice (ProductBilattice L₁ L₂) := Sublattice.ofIsSublattice B hB.isSublattice

lemma toSublattice_def {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B) :
    hB.toSublattice = Sublattice.ofIsSublattice B hB.isSublattice := by unfold toSublattice; rfl

@[simp, grind =] lemma mem_toSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsSubbilattice B)
    {x : ProductBilattice L₁ L₂} : x ∈ hB.toSublattice ↔ x ∈ B := Iff.rfl

/-- The intersection of two sub-bilattices is a sub-bilattice. -/
lemma inter {B₁ B₂ : Set (ProductBilattice L₁ L₂)}
    (h₁ : IsSubbilattice B₁) (h₂ : IsSubbilattice B₂) : IsSubbilattice (B₁ ∩ B₂) :=
  ⟨h₁.isSublattice.inter h₂.isSublattice,
    fun _ _ hx hy ↦ ⟨h₁.klSup_mem hx.left hy.left, h₂.klSup_mem hx.right hy.right⟩,
    fun _ _ hx hy ↦ ⟨h₁.klInf_mem hx.left hy.left, h₂.klInf_mem hx.right hy.right⟩⟩

end IsSubbilattice

/-- The full carrier `Set.univ` is a sub-bilattice of `ProductBilattice L₁ L₂`. -/
lemma isSubbilattice_univ : IsSubbilattice (Set.univ : Set (ProductBilattice L₁ L₂)) :=
  ⟨isSublattice_univ, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Arbitrary indexed intersections of sub-bilattices are sub-bilattices. -/
lemma isSubbilattice_iInter {ι : Sort*} {B : ι → Set (ProductBilattice L₁ L₂)}
    (hB : ∀ i, IsSubbilattice (B i)) : IsSubbilattice (⋂ i, B i) :=
  ⟨isSublattice_iInter fun i ↦ (hB i).isSublattice,
    fun _ _ hx hy ↦ Set.mem_iInter.mpr fun i ↦
      (hB i).klSup_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i),
    fun _ _ hx hy ↦ Set.mem_iInter.mpr fun i ↦
      (hB i).klInf_mem (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i)⟩

/-- The Cartesian product $S_1 \times S_2$ of two sublattices is a sub-bilattice. -/
lemma isSubbilattice_prod {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsSublattice S₁)
    (hS₂ : IsSublattice S₂) :
    IsSubbilattice {x : ProductBilattice L₁ L₂ | x.fst ∈ S₁ ∧ x.snd ∈ S₂} :=
  ⟨⟨fun _ ha _ hb ↦ ⟨hS₁.supClosed ha.left hb.left, hS₂.infClosed ha.right hb.right⟩,
      fun _ ha _ hb ↦ ⟨hS₁.infClosed ha.left hb.left, hS₂.supClosed ha.right hb.right⟩⟩,
    fun _ _ ha hb ↦ ⟨hS₁.supClosed ha.left hb.left, hS₂.supClosed ha.right hb.right⟩,
    fun _ _ ha hb ↦ ⟨hS₁.infClosed ha.left hb.left, hS₂.infClosed ha.right hb.right⟩⟩

end General

section Bounded

variable {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]

/-- A subset $B \subseteq L_1 \times_{\preceq} L_2$ is a **bounded sub-bilattice** if it is a
sub-bilattice containing $\bot$, $\top$, `lowerCorner`, and `upperCorner`. -/
@[expose] def IsBoundedSubbilattice (B : Set (ProductBilattice L₁ L₂)) : Prop :=
  IsSubbilattice B ∧ (⊥ : ProductBilattice L₁ L₂) ∈ B ∧ (⊤ : ProductBilattice L₁ L₂) ∈ B ∧
    lowerCorner ∈ B ∧ upperCorner ∈ B

/-- Definitional unfolding of `ProductBilattice.IsBoundedSubbilattice`. -/
lemma isBoundedSubbilattice_iff {B : Set (ProductBilattice L₁ L₂)} :
    IsBoundedSubbilattice B ↔
      IsSubbilattice B ∧ (⊥ : ProductBilattice L₁ L₂) ∈ B ∧ (⊤ : ProductBilattice L₁ L₂) ∈ B ∧
        lowerCorner ∈ B ∧ upperCorner ∈ B := Iff.rfl

namespace IsBoundedSubbilattice

lemma isSubbilattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    IsSubbilattice B := hB.left

lemma isSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    IsSublattice B := hB.isSubbilattice.isSublattice

lemma supClosed {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) : SupClosed B :=
  hB.isSubbilattice.supClosed

lemma infClosed {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) : InfClosed B :=
  hB.isSubbilattice.infClosed

lemma sup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊔ y ∈ B :=
  hB.isSubbilattice.sup_mem hx hy

lemma inf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊓ y ∈ B :=
  hB.isSubbilattice.inf_mem hx hy

lemma klSup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : klSup x y ∈ B :=
  hB.isSubbilattice.klSup_mem hx hy

lemma klInf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : klInf x y ∈ B :=
  hB.isSubbilattice.klInf_mem hx hy

lemma bot_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    (⊥ : ProductBilattice L₁ L₂) ∈ B := hB.right.left

lemma top_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    (⊤ : ProductBilattice L₁ L₂) ∈ B := hB.right.right.left

lemma lowerCorner_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    lowerCorner ∈ B := hB.right.right.right.left

lemma upperCorner_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    upperCorner ∈ B := hB.right.right.right.right

/-- Turn a bounded sub-bilattice into a bundled twisted `Sublattice`. -/
def toSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    Sublattice (ProductBilattice L₁ L₂) := hB.isSubbilattice.toSublattice

lemma toSublattice_def {B : Set (ProductBilattice L₁ L₂)} (hB : IsBoundedSubbilattice B) :
    hB.toSublattice = Sublattice.ofIsSublattice B hB.isSublattice := by
  unfold toSublattice IsSubbilattice.toSublattice; rfl

@[simp, grind =] lemma mem_toSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsBoundedSubbilattice B) {x : ProductBilattice L₁ L₂} : x ∈ hB.toSublattice ↔ x ∈ B :=
  Iff.rfl

/-- The intersection of two bounded sub-bilattices is a bounded sub-bilattice. -/
lemma inter {B₁ B₂ : Set (ProductBilattice L₁ L₂)}
    (h₁ : IsBoundedSubbilattice B₁) (h₂ : IsBoundedSubbilattice B₂) :
    IsBoundedSubbilattice (B₁ ∩ B₂) :=
  ⟨h₁.isSubbilattice.inter h₂.isSubbilattice, ⟨h₁.bot_mem, h₂.bot_mem⟩,
    ⟨h₁.top_mem, h₂.top_mem⟩, ⟨h₁.lowerCorner_mem, h₂.lowerCorner_mem⟩,
    ⟨h₁.upperCorner_mem, h₂.upperCorner_mem⟩⟩

end IsBoundedSubbilattice

/-- The full carrier `Set.univ` is a bounded sub-bilattice of `ProductBilattice L₁ L₂`. -/
lemma isBoundedSubbilattice_univ :
    IsBoundedSubbilattice (Set.univ : Set (ProductBilattice L₁ L₂)) :=
  ⟨isSubbilattice_univ, trivial, trivial, trivial, trivial⟩

/-- Arbitrary indexed intersections of bounded sub-bilattices are bounded sub-bilattices. -/
lemma isBoundedSubbilattice_iInter {ι : Sort*} {B : ι → Set (ProductBilattice L₁ L₂)}
    (hB : ∀ i, IsBoundedSubbilattice (B i)) : IsBoundedSubbilattice (⋂ i, B i) :=
  ⟨isSubbilattice_iInter fun i ↦ (hB i).isSubbilattice,
    Set.mem_iInter.mpr fun i ↦ (hB i).bot_mem, Set.mem_iInter.mpr fun i ↦ (hB i).top_mem,
    Set.mem_iInter.mpr fun i ↦ (hB i).lowerCorner_mem,
    Set.mem_iInter.mpr fun i ↦ (hB i).upperCorner_mem⟩

/-- The Cartesian product $S_1 \times S_2$ of bounded sublattices is a bounded sub-bilattice. -/
lemma isBoundedSubbilattice_prod {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsSublattice S₁)
    (hS₂ : IsSublattice S₂) (hbot₁ : ⊥ ∈ S₁) (htop₁ : ⊤ ∈ S₁) (hbot₂ : ⊥ ∈ S₂) (htop₂ : ⊤ ∈ S₂) :
    IsBoundedSubbilattice {x : ProductBilattice L₁ L₂ | x.fst ∈ S₁ ∧ x.snd ∈ S₂} :=
  ⟨isSubbilattice_prod hS₁ hS₂, ⟨hbot₁, htop₂⟩, ⟨htop₁, hbot₂⟩, ⟨hbot₁, hbot₂⟩, ⟨htop₁, htop₂⟩⟩

end Bounded

section Complete

variable {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]

/-- A subset $B \subseteq L_1 \times_{\preceq} L_2$ of a complete product bilattice is a
**complete sub-bilattice** if it is closed under arbitrary `sSup`, `sInf`, `klSSup`, and
`klSInf`. -/
@[expose] def IsCompleteSubbilattice (B : Set (ProductBilattice L₁ L₂)) : Prop :=
  (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sSup S ∈ B) ∧
    (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sInf S ∈ B) ∧
    (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → klSSup S ∈ B) ∧
    ∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → klSInf S ∈ B

/-- Definitional unfolding of `ProductBilattice.IsCompleteSubbilattice`. -/
lemma isCompleteSubbilattice_iff {B : Set (ProductBilattice L₁ L₂)} :
    IsCompleteSubbilattice B ↔
      (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sSup S ∈ B) ∧
        (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sInf S ∈ B) ∧
        (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → klSSup S ∈ B) ∧
        ∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → klSInf S ∈ B := Iff.rfl

namespace IsCompleteSubbilattice

lemma sSup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {S : Set (ProductBilattice L₁ L₂)} (hS : S ⊆ B) : sSup S ∈ B := hB.left hS

lemma sInf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {S : Set (ProductBilattice L₁ L₂)} (hS : S ⊆ B) : sInf S ∈ B := hB.right.left hS

lemma klSSup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {S : Set (ProductBilattice L₁ L₂)} (hS : S ⊆ B) : klSSup S ∈ B := hB.right.right.left hS

lemma klSInf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {S : Set (ProductBilattice L₁ L₂)} (hS : S ⊆ B) : klSInf S ∈ B := hB.right.right.right hS

lemma iSup_mem {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {f : ι → ProductBilattice L₁ L₂} (hf : ∀ i, f i ∈ B) : ⨆ i, f i ∈ B :=
  hB.sSup_mem (Set.range_subset_iff.mpr hf)

lemma iInf_mem {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {f : ι → ProductBilattice L₁ L₂} (hf : ∀ i, f i ∈ B) : ⨅ i, f i ∈ B :=
  hB.sInf_mem (Set.range_subset_iff.mpr hf)

/-- Turn a complete sub-bilattice into a bundled twisted `CompleteSublattice`. -/
def toCompleteSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    CompleteSublattice (ProductBilattice L₁ L₂) := CompleteSublattice.mk' B hB.left hB.right.left

lemma toCompleteSublattice_def {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    hB.toCompleteSublattice = CompleteSublattice.mk' B hB.left hB.right.left := by
  unfold toCompleteSublattice; rfl

@[simp, grind =] lemma mem_toCompleteSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteSubbilattice B) {x : ProductBilattice L₁ L₂} :
    x ∈ hB.toCompleteSublattice ↔ x ∈ B := Iff.rfl

lemma bot_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    (⊥ : ProductBilattice L₁ L₂) ∈ B := by
  simpa only [sSup_empty] using hB.sSup_mem (Set.empty_subset B)

lemma top_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    (⊤ : ProductBilattice L₁ L₂) ∈ B := by
  simpa only [sInf_empty] using hB.sInf_mem (Set.empty_subset B)

lemma lowerCorner_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    lowerCorner ∈ B := by simpa only [klSSup_empty] using hB.klSSup_mem (Set.empty_subset B)

lemma upperCorner_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    upperCorner ∈ B := by simpa only [klSInf_empty] using hB.klSInf_mem (Set.empty_subset B)

lemma sup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊔ y ∈ B := by
  simpa only [sSup_pair] using hB.sSup_mem (Set.pair_subset hx hy)

lemma inf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊓ y ∈ B := by
  simpa only [sInf_pair] using hB.sInf_mem (Set.pair_subset hx hy)

lemma klSup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : klSup x y ∈ B := by
  have hmem := hB.klSSup_mem (Set.pair_subset hx hy)
  have heq : klSSup ({x, y} : Set (ProductBilattice L₁ L₂)) = klSup x y := by
    ext <;> simp only [fst_klSSup, snd_klSSup, fst_klSup, snd_klSup, Set.image_pair, sSup_pair]
  rwa [heq] at hmem

lemma klInf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : klInf x y ∈ B := by
  have hmem := hB.klSInf_mem (Set.pair_subset hx hy)
  have heq : klSInf ({x, y} : Set (ProductBilattice L₁ L₂)) = klInf x y := by
    ext <;> simp only [fst_klSInf, snd_klSInf, fst_klInf, snd_klInf, Set.image_pair, sInf_pair]
  rwa [heq] at hmem

/-- Every complete sub-bilattice is a bounded sub-bilattice. -/
lemma isBoundedSubbilattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    IsBoundedSubbilattice B :=
  ⟨⟨⟨fun _ hx _ hy ↦ hB.sup_mem hx hy, fun _ hx _ hy ↦ hB.inf_mem hx hy⟩,
      fun _ _ hx hy ↦ hB.klSup_mem hx hy, fun _ _ hx hy ↦ hB.klInf_mem hx hy⟩,
    hB.bot_mem, hB.top_mem, hB.lowerCorner_mem, hB.upperCorner_mem⟩

/-- Every complete sub-bilattice is a sub-bilattice. -/
lemma isSubbilattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteSubbilattice B) :
    IsSubbilattice B := hB.isBoundedSubbilattice.isSubbilattice

/-- The intersection of two complete sub-bilattices is a complete sub-bilattice. -/
lemma inter {B₁ B₂ : Set (ProductBilattice L₁ L₂)}
    (h₁ : IsCompleteSubbilattice B₁) (h₂ : IsCompleteSubbilattice B₂) :
    IsCompleteSubbilattice (B₁ ∩ B₂) :=
  ⟨fun _ hS ↦ ⟨h₁.sSup_mem (hS.trans Set.inter_subset_left),
      h₂.sSup_mem (hS.trans Set.inter_subset_right)⟩,
    fun _ hS ↦ ⟨h₁.sInf_mem (hS.trans Set.inter_subset_left),
      h₂.sInf_mem (hS.trans Set.inter_subset_right)⟩,
    fun _ hS ↦ ⟨h₁.klSSup_mem (hS.trans Set.inter_subset_left),
      h₂.klSSup_mem (hS.trans Set.inter_subset_right)⟩,
    fun _ hS ↦ ⟨h₁.klSInf_mem (hS.trans Set.inter_subset_left),
      h₂.klSInf_mem (hS.trans Set.inter_subset_right)⟩⟩

end IsCompleteSubbilattice

/-- The full carrier `Set.univ` is a complete sub-bilattice of `ProductBilattice L₁ L₂`. -/
lemma isCompleteSubbilattice_univ :
    IsCompleteSubbilattice (Set.univ : Set (ProductBilattice L₁ L₂)) :=
  ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Arbitrary indexed intersections of complete sub-bilattices are complete sub-bilattices. -/
lemma isCompleteSubbilattice_iInter {ι : Sort*} {B : ι → Set (ProductBilattice L₁ L₂)}
    (hB : ∀ i, IsCompleteSubbilattice (B i)) : IsCompleteSubbilattice (⋂ i, B i) :=
  ⟨fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hB i).sSup_mem (hS.trans (Set.iInter_subset B i)),
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hB i).sInf_mem (hS.trans (Set.iInter_subset B i)),
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hB i).klSSup_mem (hS.trans (Set.iInter_subset B i)),
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hB i).klSInf_mem (hS.trans (Set.iInter_subset B i))⟩

/-- The Cartesian product of two complete sublattices is a complete sub-bilattice. -/
lemma isCompleteSubbilattice_prod (S₁ : CompleteSublattice L₁) (S₂ : CompleteSublattice L₂) :
    IsCompleteSubbilattice {x : ProductBilattice L₁ L₂ | x.fst ∈ S₁ ∧ x.snd ∈ S₂} :=
  ⟨fun _ hS ↦ ⟨S₁.sSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).left),
      S₂.sInfClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).right)⟩,
    fun _ hS ↦ ⟨S₁.sInfClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).left),
      S₂.sSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).right)⟩,
    fun _ hS ↦ ⟨S₁.sSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).left),
      S₂.sSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).right)⟩,
    fun _ hS ↦ ⟨S₁.sInfClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).left),
      S₂.sInfClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).right)⟩⟩

end Complete

end Subbilattices

section LowerCorneredSublattices

section Bounded

variable {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]

/-- A subset $B \subseteq L_1 \times_{\preceq} L_2$ is a **lower-cornered sublattice** if it is
closed under binary twisted join $\sqcup$ and meet $\sqcap$, and contains $\bot$, $\top$, and
`lowerCorner` ($\langle \bot, \bot \rangle$). -/
@[expose] def IsLowerCorneredSublattice (B : Set (ProductBilattice L₁ L₂)) : Prop :=
  IsSublattice B ∧ (⊥ : ProductBilattice L₁ L₂) ∈ B ∧ (⊤ : ProductBilattice L₁ L₂) ∈ B ∧
    lowerCorner ∈ B

/-- Definitional unfolding of `ProductBilattice.IsLowerCorneredSublattice`. -/
lemma isLowerCorneredSublattice_iff {B : Set (ProductBilattice L₁ L₂)} :
    IsLowerCorneredSublattice B ↔
      IsSublattice B ∧ (⊥ : ProductBilattice L₁ L₂) ∈ B ∧ (⊤ : ProductBilattice L₁ L₂) ∈ B ∧
        lowerCorner ∈ B := Iff.rfl

namespace IsLowerCorneredSublattice

lemma isSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    IsSublattice B := hB.left

lemma supClosed {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    SupClosed B := hB.left.supClosed

lemma infClosed {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    InfClosed B := hB.left.infClosed

lemma sup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊔ y ∈ B := hB.supClosed hx hy

lemma inf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B)
    {x y : ProductBilattice L₁ L₂} (hx : x ∈ B) (hy : y ∈ B) : x ⊓ y ∈ B := hB.infClosed hx hy

lemma bot_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    (⊥ : ProductBilattice L₁ L₂) ∈ B := hB.right.left

lemma top_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    (⊤ : ProductBilattice L₁ L₂) ∈ B := hB.right.right.left

lemma lowerCorner_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    lowerCorner ∈ B := hB.right.right.right

/-- Turn a lower-cornered sublattice into a bundled `Sublattice`. -/
def toSublattice {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    Sublattice (ProductBilattice L₁ L₂) := Sublattice.ofIsSublattice B hB.isSublattice

lemma toSublattice_def {B : Set (ProductBilattice L₁ L₂)} (hB : IsLowerCorneredSublattice B) :
    hB.toSublattice = Sublattice.ofIsSublattice B hB.isSublattice := by unfold toSublattice; rfl

@[simp, grind =] lemma mem_toSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsLowerCorneredSublattice B) {x : ProductBilattice L₁ L₂} :
    x ∈ hB.toSublattice ↔ x ∈ B := Iff.rfl

/-- The intersection of two lower-cornered sublattices is a lower-cornered sublattice. -/
lemma inter {B₁ B₂ : Set (ProductBilattice L₁ L₂)}
    (h₁ : IsLowerCorneredSublattice B₁) (h₂ : IsLowerCorneredSublattice B₂) :
    IsLowerCorneredSublattice (B₁ ∩ B₂) :=
  ⟨h₁.isSublattice.inter h₂.isSublattice, ⟨h₁.bot_mem, h₂.bot_mem⟩, ⟨h₁.top_mem, h₂.top_mem⟩,
    ⟨h₁.lowerCorner_mem, h₂.lowerCorner_mem⟩⟩

end IsLowerCorneredSublattice

/-- Every bounded sub-bilattice is in particular a lower-cornered sublattice. -/
lemma IsBoundedSubbilattice.isLowerCorneredSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsBoundedSubbilattice B) : IsLowerCorneredSublattice B :=
  ⟨hB.isSublattice, hB.bot_mem, hB.top_mem, hB.lowerCorner_mem⟩

/-- The full carrier `Set.univ` is a lower-cornered sublattice of `ProductBilattice L₁ L₂`. -/
lemma isLowerCorneredSublattice_univ :
    IsLowerCorneredSublattice (Set.univ : Set (ProductBilattice L₁ L₂)) :=
  ⟨isSublattice_univ, trivial, trivial, trivial⟩

/-- Arbitrary indexed intersections of lower-cornered sublattices are lower-cornered. -/
lemma isLowerCorneredSublattice_iInter {ι : Sort*} {B : ι → Set (ProductBilattice L₁ L₂)}
    (hB : ∀ i, IsLowerCorneredSublattice (B i)) : IsLowerCorneredSublattice (⋂ i, B i) :=
  ⟨isSublattice_iInter fun i ↦ (hB i).isSublattice,
    Set.mem_iInter.mpr fun i ↦ (hB i).bot_mem, Set.mem_iInter.mpr fun i ↦ (hB i).top_mem,
    Set.mem_iInter.mpr fun i ↦ (hB i).lowerCorner_mem⟩

/-- The Cartesian product $S_1 \times S_2$ of bounded sublattices is a lower-cornered sublattice. -/
lemma isLowerCorneredSublattice_prod {S₁ : Set L₁} {S₂ : Set L₂} (hS₁ : IsSublattice S₁)
    (hS₂ : IsSublattice S₂) (hbot₁ : ⊥ ∈ S₁) (htop₁ : ⊤ ∈ S₁) (hbot₂ : ⊥ ∈ S₂) (htop₂ : ⊤ ∈ S₂) :
    IsLowerCorneredSublattice {x : ProductBilattice L₁ L₂ | x.fst ∈ S₁ ∧ x.snd ∈ S₂} :=
  ⟨⟨fun _ ha _ hb ↦ ⟨hS₁.supClosed ha.left hb.left, hS₂.infClosed ha.right hb.right⟩,
      fun _ ha _ hb ↦ ⟨hS₁.infClosed ha.left hb.left, hS₂.supClosed ha.right hb.right⟩⟩,
    ⟨hbot₁, htop₂⟩, ⟨htop₁, hbot₂⟩, ⟨hbot₁, hbot₂⟩⟩

end Bounded

section Complete

variable {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]

/-- A subset $B \subseteq L_1 \times_{\preceq} L_2$ of a complete product bilattice is a
**complete lower-cornered sublattice** if it contains `lowerCorner` and is closed under arbitrary
twisted suprema `sSup` and infima `sInf`. -/
@[expose] def IsCompleteLowerCorneredSublattice (B : Set (ProductBilattice L₁ L₂)) : Prop :=
  lowerCorner ∈ B ∧ (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sSup S ∈ B) ∧
    ∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sInf S ∈ B

/-- Definitional unfolding of `ProductBilattice.IsCompleteLowerCorneredSublattice`. -/
lemma isCompleteLowerCorneredSublattice_iff {B : Set (ProductBilattice L₁ L₂)} :
    IsCompleteLowerCorneredSublattice B ↔
      lowerCorner ∈ B ∧ (∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sSup S ∈ B) ∧
        ∀ ⦃S : Set (ProductBilattice L₁ L₂)⦄, S ⊆ B → sInf S ∈ B := Iff.rfl

namespace IsCompleteLowerCorneredSublattice

lemma lowerCorner_mem {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) : lowerCorner ∈ B := hB.left

lemma sSup_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteLowerCorneredSublattice B)
    {S : Set (ProductBilattice L₁ L₂)} (hS : S ⊆ B) : sSup S ∈ B := hB.right.left hS

lemma sInf_mem {B : Set (ProductBilattice L₁ L₂)} (hB : IsCompleteLowerCorneredSublattice B)
    {S : Set (ProductBilattice L₁ L₂)} (hS : S ⊆ B) : sInf S ∈ B := hB.right.right hS

lemma iSup_mem {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) {f : ι → ProductBilattice L₁ L₂}
    (hf : ∀ i, f i ∈ B) : ⨆ i, f i ∈ B := hB.sSup_mem (Set.range_subset_iff.mpr hf)

lemma iInf_mem {ι : Sort*} {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) {f : ι → ProductBilattice L₁ L₂}
    (hf : ∀ i, f i ∈ B) : ⨅ i, f i ∈ B := hB.sInf_mem (Set.range_subset_iff.mpr hf)

/-- Turn a complete lower-cornered sublattice into a bundled `CompleteSublattice`. -/
def toCompleteSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) : CompleteSublattice (ProductBilattice L₁ L₂) :=
  CompleteSublattice.mk' B hB.right.left hB.right.right

lemma toCompleteSublattice_def {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) :
    hB.toCompleteSublattice = CompleteSublattice.mk' B hB.right.left hB.right.right := by
  unfold toCompleteSublattice; rfl

@[simp, grind =] lemma mem_toCompleteSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) {x : ProductBilattice L₁ L₂} :
    x ∈ hB.toCompleteSublattice ↔ x ∈ B := Iff.rfl

/-- Every complete lower-cornered sublattice is a lower-cornered sublattice. -/
lemma isLowerCorneredSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteLowerCorneredSublattice B) : IsLowerCorneredSublattice B :=
  ⟨hB.toCompleteSublattice.isSublattice, hB.toCompleteSublattice.bot_mem,
    hB.toCompleteSublattice.top_mem, hB.lowerCorner_mem⟩

/-- The intersection of two complete lower-cornered sublattices is complete lower-cornered. -/
lemma inter {B₁ B₂ : Set (ProductBilattice L₁ L₂)}
    (h₁ : IsCompleteLowerCorneredSublattice B₁) (h₂ : IsCompleteLowerCorneredSublattice B₂) :
    IsCompleteLowerCorneredSublattice (B₁ ∩ B₂) :=
  ⟨⟨h₁.lowerCorner_mem, h₂.lowerCorner_mem⟩,
    fun _ hS ↦ ⟨h₁.sSup_mem (hS.trans Set.inter_subset_left),
      h₂.sSup_mem (hS.trans Set.inter_subset_right)⟩,
    fun _ hS ↦ ⟨h₁.sInf_mem (hS.trans Set.inter_subset_left),
      h₂.sInf_mem (hS.trans Set.inter_subset_right)⟩⟩

end IsCompleteLowerCorneredSublattice

/-- Every complete sub-bilattice is in particular a complete lower-cornered sublattice. -/
lemma IsCompleteSubbilattice.isCompleteLowerCorneredSublattice {B : Set (ProductBilattice L₁ L₂)}
    (hB : IsCompleteSubbilattice B) : IsCompleteLowerCorneredSublattice B :=
  ⟨hB.lowerCorner_mem, hB.left, hB.right.left⟩

/-- The full carrier `Set.univ` is a complete lower-cornered sublattice. -/
lemma isCompleteLowerCorneredSublattice_univ :
    IsCompleteLowerCorneredSublattice (Set.univ : Set (ProductBilattice L₁ L₂)) :=
  ⟨trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Arbitrary indexed intersections of complete lower-cornered sublattices are complete
lower-cornered. -/
lemma isCompleteLowerCorneredSublattice_iInter {ι : Sort*}
    {B : ι → Set (ProductBilattice L₁ L₂)}
    (hB : ∀ i, IsCompleteLowerCorneredSublattice (B i)) :
    IsCompleteLowerCorneredSublattice (⋂ i, B i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (hB i).lowerCorner_mem,
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hB i).sSup_mem (hS.trans (Set.iInter_subset B i)),
    fun _ hS ↦ Set.mem_iInter.mpr fun i ↦ (hB i).sInf_mem (hS.trans (Set.iInter_subset B i))⟩

/-- The Cartesian product of two complete sublattices is a complete lower-cornered sublattice. -/
lemma isCompleteLowerCorneredSublattice_prod (S₁ : CompleteSublattice L₁)
    (S₂ : CompleteSublattice L₂) :
    IsCompleteLowerCorneredSublattice {x : ProductBilattice L₁ L₂ | x.fst ∈ S₁ ∧ x.snd ∈ S₂} :=
  ⟨⟨S₁.bot_mem, S₂.bot_mem⟩,
    fun _ hS ↦ ⟨S₁.sSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).left),
      S₂.sInfClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).right)⟩,
    fun _ hS ↦ ⟨S₁.sInfClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).left),
      S₂.sSupClosed (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).right)⟩⟩

end Complete

end LowerCorneredSublattices

section NonVacuityWitnesses

private def zeroOneSet : Set (ProductBilattice (Set ℕ) (Set ℕ)) := {x | 0 ∈ x.fst → 1 ∈ x.fst}

private lemma isCompleteSubbilattice_zeroOneSet : IsCompleteSubbilattice zeroOneSet where
  left S hS h0 := by
    rw [fst_sSup, Set.sSup_eq_sUnion, Set.mem_sUnion] at h0 ⊢
    rcases h0 with ⟨_, ⟨x, hx, rfl⟩, h0x⟩; exact ⟨x.fst, ⟨x, hx, rfl⟩, hS hx h0x⟩
  right :=
    ⟨fun S hS h0 ↦ by
        rw [fst_sInf, Set.sInf_eq_sInter, Set.mem_sInter] at h0 ⊢
        rintro _ ⟨x, hx, rfl⟩; exact hS hx (h0 x.fst ⟨x, hx, rfl⟩),
      fun S hS h0 ↦ by
        rw [fst_klSSup, Set.sSup_eq_sUnion, Set.mem_sUnion] at h0 ⊢
        rcases h0 with ⟨_, ⟨x, hx, rfl⟩, h0x⟩; exact ⟨x.fst, ⟨x, hx, rfl⟩, hS hx h0x⟩,
      fun S hS h0 ↦ by
        rw [fst_klSInf, Set.sInf_eq_sInter, Set.mem_sInter] at h0 ⊢
        rintro _ ⟨x, hx, rfl⟩; exact hS hx (h0 x.fst ⟨x, hx, rfl⟩)⟩

private lemma zeroOneSet_nonempty : zeroOneSet.Nonempty :=
  ⟨lowerCorner, isCompleteSubbilattice_zeroOneSet.lowerCorner_mem⟩

private lemma zeroOneSet_ne_univ : zeroOneSet ≠ Set.univ := fun h ↦
  absurd ((h.symm ▸ Set.mem_univ (⟨{0}, ∅⟩ : ProductBilattice (Set ℕ) (Set ℕ)))
    (Set.mem_singleton 0)) (by simp)

private def zeroMemBothSet : Set (ProductBilattice (Set ℕ) (Set ℕ)) :=
  {x | 0 ∈ x.fst ∧ 0 ∈ x.snd}

private lemma isSubbilattice_zeroMemBothSet : IsSubbilattice zeroMemBothSet :=
  ⟨⟨fun _ hx _ hy ↦ ⟨Or.inl hx.left, ⟨hx.right, hy.right⟩⟩,
      fun _ hx _ hy ↦ ⟨⟨hx.left, hy.left⟩, Or.inl hx.right⟩⟩,
    fun _ _ hx _ ↦ ⟨Or.inl hx.left, Or.inl hx.right⟩,
    fun _ _ hx hy ↦ ⟨⟨hx.left, hy.left⟩, ⟨hx.right, hy.right⟩⟩⟩

private lemma not_isBoundedSubbilattice_zeroMemBothSet :
    ¬IsBoundedSubbilattice zeroMemBothSet := fun hB ↦ hB.bot_mem.left

private def disjointSet : Set (ProductBilattice (Set ℕ) (Set ℕ)) := {x | Disjoint x.fst x.snd}

private lemma isCompleteLowerCorneredSublattice_disjointSet :
    IsCompleteLowerCorneredSublattice disjointSet where
  left := by simp [disjointSet]
  right :=
    ⟨fun S hS ↦ Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
        rw [fst_sSup, Set.sSup_eq_sUnion, Set.mem_sUnion] at hn₁
        rw [snd_sSup, Set.sInf_eq_sInter, Set.mem_sInter] at hn₂
        rcases hn₁ with ⟨_, ⟨x, hx, rfl⟩, hnx⟩
        exact Set.disjoint_left.mp (hS hx) hnx (hn₂ x.snd ⟨x, hx, rfl⟩),
      fun S hS ↦ Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
        rw [fst_sInf, Set.sInf_eq_sInter, Set.mem_sInter] at hn₁
        rw [snd_sInf, Set.sSup_eq_sUnion, Set.mem_sUnion] at hn₂
        rcases hn₂ with ⟨_, ⟨x, hx, rfl⟩, hnx⟩
        exact Set.disjoint_left.mp (hS hx) (hn₁ x.fst ⟨x, hx, rfl⟩) hnx⟩

private lemma disjointSet_nonempty : disjointSet.Nonempty :=
  ⟨⊥, isCompleteLowerCorneredSublattice_disjointSet.isLowerCorneredSublattice.bot_mem⟩

private lemma disjointSet_ne_univ : disjointSet ≠ Set.univ := fun h ↦
  Set.disjoint_iff.mp (h.symm ▸ Set.mem_univ (⟨{0}, {0}⟩ : ProductBilattice (Set ℕ) (Set ℕ)))
    ⟨Set.mem_singleton 0, Set.mem_singleton 0⟩

private lemma not_isSubbilattice_disjointSet : ¬IsSubbilattice disjointSet := fun hB ↦ by
  have hx : (⟨{0}, ∅⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ disjointSet := by simp [disjointSet]
  have hy : (⟨∅, {0}⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ disjointSet := by simp [disjointSet]
  exact Set.disjoint_iff.mp (hB.klSup_mem hx hy)
    ⟨Or.inl (Set.mem_singleton 0), Or.inr (Set.mem_singleton 0)⟩

private def diagCornerSet : Set (ProductBilattice (Set ℕ) (Set ℕ)) :=
  {x | x = ⊥ ∨ x = ⊤ ∨ x.fst = x.snd}

private lemma not_isSublattice_diagCornerSet : ¬IsSublattice diagCornerSet := fun hB ↦ by
  have h0 : (⟨{0}, {0}⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ diagCornerSet := Or.inr (Or.inr rfl)
  have h1 : (⟨{1}, {1}⟩ : ProductBilattice (Set ℕ) (Set ℕ)) ∈ diagCornerSet := Or.inr (Or.inr rfl)
  rcases hB.supClosed h0 h1 with hbot | htop | heq
  · exact absurd (by simp : (0 : ℕ) ∈ (⟨{0}, {0}⟩ ⊔ ⟨{1}, {1}⟩ :
      ProductBilattice (Set ℕ) (Set ℕ)).fst) (by simp [hbot])
  · exact absurd (by simp [htop] : (2 : ℕ) ∈ (⟨{0}, {0}⟩ ⊔ ⟨{1}, {1}⟩ :
      ProductBilattice (Set ℕ) (Set ℕ)).fst) (by simp)
  · have h : (0 : ℕ) ∈ (⟨{0}, {0}⟩ ⊔ ⟨{1}, {1}⟩ : ProductBilattice (Set ℕ) (Set ℕ)).fst := by simp
    rw [heq] at h; simp at h

/-- Positive nontriviality witness for `IsCompleteSubbilattice` on nontrivial complete lattices. -/
theorem exists_nontrivial_isCompleteSubbilattice : ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁)
    (_ : CompleteLattice L₂) (_ : Nontrivial L₁) (_ : Nontrivial L₂)
    (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty) (_ : B ≠ Set.univ),
    IsCompleteSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, zeroOneSet,
    zeroOneSet_nonempty, zeroOneSet_ne_univ, isCompleteSubbilattice_zeroOneSet⟩

/-- Negative non-tautology witness for `IsCompleteSubbilattice` on nontrivial complete lattices. -/
theorem exists_not_isCompleteSubbilattice : ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁)
    (_ : CompleteLattice L₂) (_ : Nontrivial L₁) (_ : Nontrivial L₂)
    (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty), ¬IsCompleteSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, diagCornerSet,
    ⟨⊥, Or.inl rfl⟩, fun h ↦ not_isSublattice_diagCornerSet h.isSubbilattice.isSublattice⟩

/-- Positive nontriviality witness for `IsBoundedSubbilattice` on nontrivial bounded lattices. -/
theorem exists_nontrivial_isBoundedSubbilattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁)
    (_ : BoundedOrder L₁) (_ : Lattice L₂) (_ : BoundedOrder L₂) (_ : Nontrivial L₁)
    (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty) (_ : B ≠ Set.univ),
    IsBoundedSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, zeroOneSet, zeroOneSet_nonempty, zeroOneSet_ne_univ,
    isCompleteSubbilattice_zeroOneSet.isBoundedSubbilattice⟩

/-- Negative non-tautology witness for `IsBoundedSubbilattice` on nontrivial bounded lattices. -/
theorem exists_not_isBoundedSubbilattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁)
    (_ : BoundedOrder L₁) (_ : Lattice L₂) (_ : BoundedOrder L₂) (_ : Nontrivial L₁)
    (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty),
    ¬IsBoundedSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, diagCornerSet, ⟨⊥, Or.inl rfl⟩,
    fun h ↦ not_isSublattice_diagCornerSet h.isSublattice⟩

/-- Positive nontriviality witness for `IsSubbilattice` on nontrivial lattices. -/
theorem exists_nontrivial_isSubbilattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁) (_ : Lattice L₂)
    (_ : Nontrivial L₁) (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty)
    (_ : B ≠ Set.univ), IsSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, zeroOneSet,
    zeroOneSet_nonempty, zeroOneSet_ne_univ, isCompleteSubbilattice_zeroOneSet.isSubbilattice⟩

/-- Negative non-tautology witness for `IsSubbilattice` on nontrivial lattices. -/
theorem exists_not_isSubbilattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁) (_ : Lattice L₂)
    (_ : Nontrivial L₁) (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty),
    ¬IsSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, diagCornerSet,
    ⟨⊥, Or.inl rfl⟩, fun h ↦ not_isSublattice_diagCornerSet h.isSublattice⟩

/-- Positive nontriviality witness for `IsCompleteLowerCorneredSublattice`. -/
theorem exists_nontrivial_isCompleteLowerCorneredSublattice : ∃ (L₁ L₂ : Type)
    (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁) (_ : Nontrivial L₂)
    (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty) (_ : B ≠ Set.univ),
    IsCompleteLowerCorneredSublattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, disjointSet,
    disjointSet_nonempty, disjointSet_ne_univ, isCompleteLowerCorneredSublattice_disjointSet⟩

/-- Negative non-tautology witness for `IsCompleteLowerCorneredSublattice`. -/
theorem exists_not_isCompleteLowerCorneredSublattice : ∃ (L₁ L₂ : Type)
    (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁) (_ : Nontrivial L₂)
    (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty), ¬IsCompleteLowerCorneredSublattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, diagCornerSet,
    ⟨⊥, Or.inl rfl⟩,
    fun h ↦ not_isSublattice_diagCornerSet h.isLowerCorneredSublattice.isSublattice⟩

/-- Positive nontriviality witness for `IsLowerCorneredSublattice`. -/
theorem exists_nontrivial_isLowerCorneredSublattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁)
    (_ : BoundedOrder L₁) (_ : Lattice L₂) (_ : BoundedOrder L₂) (_ : Nontrivial L₁)
    (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty) (_ : B ≠ Set.univ),
    IsLowerCorneredSublattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, disjointSet, disjointSet_nonempty, disjointSet_ne_univ,
    isCompleteLowerCorneredSublattice_disjointSet.isLowerCorneredSublattice⟩

/-- Negative non-tautology witness for `IsLowerCorneredSublattice`. -/
theorem exists_not_isLowerCorneredSublattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁)
    (_ : BoundedOrder L₁) (_ : Lattice L₂) (_ : BoundedOrder L₂) (_ : Nontrivial L₁)
    (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty),
    ¬IsLowerCorneredSublattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, diagCornerSet, ⟨⊥, Or.inl rfl⟩,
    fun h ↦ not_isSublattice_diagCornerSet h.isSublattice⟩

/-- Strict separation witness: a nonempty sub-bilattice need not be a bounded sub-bilattice. -/
theorem exists_isSubbilattice_not_isBoundedSubbilattice : ∃ (L₁ L₂ : Type) (_ : Lattice L₁)
    (_ : BoundedOrder L₁) (_ : Lattice L₂) (_ : BoundedOrder L₂) (_ : Nontrivial L₁)
    (_ : Nontrivial L₂) (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty),
    IsSubbilattice B ∧ ¬IsBoundedSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, zeroMemBothSet, ⟨⟨{0}, {0}⟩, Set.mem_singleton 0, Set.mem_singleton 0⟩,
    isSubbilattice_zeroMemBothSet, not_isBoundedSubbilattice_zeroMemBothSet⟩

/-- Strict separation witness: a nonempty complete lower-cornered sublattice need not be a
sub-bilattice. -/
theorem exists_isCompleteLowerCorneredSublattice_not_isSubbilattice : ∃ (L₁ L₂ : Type)
    (_ : CompleteLattice L₁) (_ : CompleteLattice L₂) (_ : Nontrivial L₁) (_ : Nontrivial L₂)
    (B : Set (ProductBilattice L₁ L₂)) (_ : B.Nonempty),
    IsCompleteLowerCorneredSublattice B ∧ ¬IsSubbilattice B :=
  ⟨Set ℕ, Set ℕ, inferInstance, inferInstance, inferInstance, inferInstance, disjointSet,
    disjointSet_nonempty, isCompleteLowerCorneredSublattice_disjointSet,
    not_isSubbilattice_disjointSet⟩

end NonVacuityWitnesses

end ProductBilattice

end PaperLib
