module

public import PaperLib.LowDimTopology.Plumbing.Relabeling

import PaperLib.LowDimTopology.Plumbing.Basic
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Disjoint Unions of Plumbing Graphs: Forms, $\mathrm{Spin}^c$ Orbits, and Weights

Geometrically, the disjoint union `P₁.disjointUnion P₂ : PlumbingGraph (V₁ ⊕ V₂)` of two finite
plumbing graphs models the boundary connected sum $X(P_1) \natural X(P_2)$ of the plumbed
four-manifolds and the oriented connected sum $Y(P_1) \# Y(P_2)$ of their plumbed three-manifold
boundaries. Building on the vertex-relabeling equivalences in
`PaperLib.LowDimTopology.Plumbing.Relabeling`, this module develops:

1. **Disjoint union (`PlumbingGraph.disjointUnion`) and monoidal structure**: coproduct plumbing
   graphs with zero cross edges and sum framings, commutativity (`map_sumComm_disjointUnion`),
   associativity (`map_sumAssoc_disjointUnion`), and empty-plumbing unit laws.
2. **Block-diagonal splitting of matrices, forms, definiteness, and determinants**:
   `intersectionMatrix_disjointUnion` via `Matrix.fromBlocks`, determinant multiplicativity,
   orthogonal splitting of `intersectionForm` along `LinearEquiv.sumArrowLequivProdArrow`, and the
   exact equivalence `(P₁.disjointUnion P₂).IsNegativeDefinite ↔ P₁.IsNegativeDefinite ∧
   P₂.IsNegativeDefinite`.
3. **Splitting of characteristic covectors, $\mathrm{Spin}^c$ orbits, and weights**:
   `characteristicVectorsDisjointUnionEquiv`, `characteristicOrbitsDisjointUnionEquiv`, pointwise
   additivity of `characteristicWeight`, and `sInfCharacteristicWeight_disjointUnion` on
   negative-definite plumbings.

## Main declarations

- `TauCeti.PlumbingGraph.disjointUnion`, `TauCeti.PlumbingGraph.emptyPlumbing`,
  `TauCeti.PlumbingGraph.map_sumCongr_disjointUnion`,
  `TauCeti.PlumbingGraph.map_sumComm_disjointUnion`,
  `TauCeti.PlumbingGraph.map_sumAssoc_disjointUnion`,
  `TauCeti.PlumbingGraph.map_emptySum_disjointUnion`,
  `TauCeti.PlumbingGraph.map_sumEmpty_disjointUnion`:
  disjoint union of plumbing graphs and symmetric monoidal laws up to canonical relabeling.
- `TauCeti.PlumbingGraph.intersectionMatrix_disjointUnion`,
  `TauCeti.PlumbingGraph.det_intersectionMatrix_disjointUnion`,
  `TauCeti.PlumbingGraph.det_neg_intersectionMatrix_disjointUnion`,
  `TauCeti.PlumbingGraph.intersectionForm_disjointUnion`,
  `TauCeti.PlumbingGraph.intersectionForm_disjointUnion_eq_sumArrowLequivProdArrow`,
  `TauCeti.PlumbingGraph.isNegativeDefinite_disjointUnion_iff`:
  block-diagonal intersection matrix, determinant multiplicativity, orthogonal form splitting, and
  negative-definiteness characterization.
- `TauCeti.PlumbingGraph.sumElimCharacteristic`,
  `TauCeti.PlumbingGraph.characteristicVectorsDisjointUnionEquiv`,
  `TauCeti.PlumbingGraph.characteristicOrbitsDisjointUnionEquiv`,
  `TauCeti.PlumbingGraph.characteristicWeight_disjointUnion_sumElim`,
  `TauCeti.PlumbingGraph.sInfCharacteristicWeight_disjointUnion`:
  product decomposition of characteristic covectors and $\mathrm{Spin}^c$ orbits, weight additivity,
  and minimal-weight additivity on negative-definite plumbings.
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### Part 1: Disjoint Union of Plumbing Graphs and Monoidal Laws -/

section DisjointUnion

variable {V₁ V₂ V₃ W₁ W₂ : Type*}

private local instance instDecidableSumAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    DecidableRel (G₁.sum G₂).Adj
  | Sum.inl u, Sum.inl v => d₁ u v
  | Sum.inr u, Sum.inr v => d₂ u v
  | Sum.inl _, Sum.inr _ => isFalse (by simp)
  | Sum.inr _, Sum.inl _ => isFalse (by simp)

/-- The **disjoint union** of two plumbing graphs `P₁` and `P₂` on `V₁ ⊕ V₂`, with no edges
between `V₁` and `V₂` and vertex framing `Sum.elim P₁.weight P₂.weight`. -/
def disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    PlumbingGraph (V₁ ⊕ V₂) where
  toSimpleGraph := P₁.toSimpleGraph.sum P₂.toSimpleGraph
  decidableAdj := inferInstance
  weight := Sum.elim P₁.weight P₂.weight

/-- The weight function of `P₁.disjointUnion P₂` is `Sum.elim P₁.weight P₂.weight`. -/
theorem disjointUnion_weight (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).weight = Sum.elim P₁.weight P₂.weight := by rfl

/-- Evaluating `(P₁.disjointUnion P₂).weight` on a left vertex `Sum.inl u` returns
`P₁.weight u`. -/
@[simp, grind =] theorem disjointUnion_weight_inl (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (u : V₁) : (P₁.disjointUnion P₂).weight (Sum.inl u) = P₁.weight u := by rfl

/-- Evaluating `(P₁.disjointUnion P₂).weight` on a right vertex `Sum.inr v` returns
`P₂.weight v`. -/
@[simp, grind =] theorem disjointUnion_weight_inr (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (v : V₂) : (P₁.disjointUnion P₂).weight (Sum.inr v) = P₂.weight v := by rfl

/-- Two left vertices are adjacent in `P₁.disjointUnion P₂` iff they are adjacent in `P₁`. -/
@[simp, grind =] theorem disjointUnion_adj_inl_inl (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (u v : V₁) :
    (P₁.disjointUnion P₂).toSimpleGraph.Adj (Sum.inl u) (Sum.inl v) ↔
      P₁.toSimpleGraph.Adj u v := SimpleGraph.sum_adj_inl

/-- Two right vertices are adjacent in `P₁.disjointUnion P₂` iff they are adjacent in `P₂`. -/
@[simp, grind =] theorem disjointUnion_adj_inr_inr (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (u v : V₂) :
    (P₁.disjointUnion P₂).toSimpleGraph.Adj (Sum.inr u) (Sum.inr v) ↔
      P₂.toSimpleGraph.Adj u v := SimpleGraph.sum_adj_inr

/-- No left vertex is adjacent to a right vertex in `P₁.disjointUnion P₂`. -/
@[simp] theorem disjointUnion_not_adj_inl_inr (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (u : V₁) (v : V₂) : ¬ (P₁.disjointUnion P₂).toSimpleGraph.Adj (Sum.inl u) (Sum.inr v) :=
  SimpleGraph.not_adj_sum_inl_inr u v

/-- No right vertex is adjacent to a left vertex in `P₁.disjointUnion P₂`. -/
@[simp] theorem disjointUnion_not_adj_inr_inl (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (u : V₂) (v : V₁) : ¬ (P₁.disjointUnion P₂).toSimpleGraph.Adj (Sum.inr u) (Sum.inl v) := by
  simp [disjointUnion]

/-- Complete characterization of adjacency in `P₁.disjointUnion P₂`. -/
theorem disjointUnion_adj_iff (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) (x y : V₁ ⊕ V₂) :
    (P₁.disjointUnion P₂).toSimpleGraph.Adj x y ↔
      (∃ u v : V₁, x = Sum.inl u ∧ y = Sum.inl v ∧ P₁.toSimpleGraph.Adj u v) ∨
        (∃ u v : V₂, x = Sum.inr u ∧ y = Sum.inr v ∧ P₂.toSimpleGraph.Adj u v) := by
  cases x <;> cases y <;> simp

/-- The unique empty plumbing graph on an empty vertex type `E`. -/
def emptyPlumbing (E : Type*) [IsEmpty E] : PlumbingGraph E where
  toSimpleGraph := ⊥
  decidableAdj := inferInstance
  weight := isEmptyElim

/-- Any two plumbing graphs on an empty vertex type coincide. -/
instance instSubsingletonOfIsEmpty {E : Type*} [IsEmpty E] : Subsingleton (PlumbingGraph E) :=
  ⟨fun P Q ↦ PlumbingGraph.ext (by ext u; exact isEmptyElim u) (funext isEmptyElim)⟩

/-- Naturality of `PlumbingGraph.disjointUnion` with respect to `Equiv.sumCongr`. -/
@[simp] theorem map_sumCongr_disjointUnion (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂)
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).map (Equiv.sumCongr e₁ e₂) =
      (P₁.map e₁).disjointUnion (P₂.map e₂) :=
  PlumbingGraph.ext (by ext x y; cases x <;> cases y <;> simp)
    (by funext x; cases x <;> simp)

/-- **Commutativity of disjoint union**: relabeling `P₁.disjointUnion P₂` along `Equiv.sumComm`
yields `P₂.disjointUnion P₁`. -/
@[simp] theorem map_sumComm_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).map (Equiv.sumComm V₁ V₂) = P₂.disjointUnion P₁ :=
  PlumbingGraph.ext (by ext x y; cases x <;> cases y <;> simp)
    (by funext x; cases x <;> simp)

/-- **Associativity of disjoint union**: relabeling `(P₁.disjointUnion P₂).disjointUnion P₃` along
`Equiv.sumAssoc` yields `P₁.disjointUnion (P₂.disjointUnion P₃)`. -/
@[simp] theorem map_sumAssoc_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (P₃ : PlumbingGraph V₃) :
    ((P₁.disjointUnion P₂).disjointUnion P₃).map (Equiv.sumAssoc V₁ V₂ V₃) =
      P₁.disjointUnion (P₂.disjointUnion P₃) :=
  PlumbingGraph.ext
    (by ext x y; rcases x with u₁ | (u₂ | u₃) <;> rcases y with v₁ | (v₂ | v₃) <;> simp)
    (by funext x; rcases x with u₁ | (u₂ | u₃) <;> simp)

/-- **Left unit law for disjoint union**: any plumbing graph on an empty vertex type acts as a left
unit up to `Equiv.emptySum`. -/
@[simp] theorem map_emptySum_disjointUnion {E : Type*} [IsEmpty E] (P₀ : PlumbingGraph E)
    (P : PlumbingGraph V₁) : (P₀.disjointUnion P).map (Equiv.emptySum E V₁) = P :=
  PlumbingGraph.ext (by ext x y; simp) (by funext x; simp)

/-- **Right unit law for disjoint union**: any plumbing graph on an empty vertex type acts as a
right unit up to `Equiv.sumEmpty`. -/
@[simp] theorem map_sumEmpty_disjointUnion {E : Type*} [IsEmpty E] (P : PlumbingGraph V₁)
    (P₀ : PlumbingGraph E) : (P.disjointUnion P₀).map (Equiv.sumEmpty V₁ E) = P :=
  PlumbingGraph.ext (by ext x y; simp) (by funext x; simp)

end DisjointUnion

/-! ### Part 2: Block-Diagonal Matrix, Orthogonal Form Splitting, and Definiteness -/

section MatrixAndForm

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]

/-- **Block-diagonal intersection matrix**: the intersection matrix of `P₁.disjointUnion P₂` is
`Matrix.fromBlocks P₁.intersectionMatrix 0 0 P₂.intersectionMatrix`. -/
@[simp]
theorem intersectionMatrix_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).intersectionMatrix =
      Matrix.fromBlocks P₁.intersectionMatrix 0 0 P₂.intersectionMatrix := by
  ext x y; cases x <;> cases y <;> simp [intersectionMatrix_apply]

section Finite

variable [Fintype V₁] [Fintype V₂]

/-- **Multiplicativity of intersection-matrix determinant** on `P₁.disjointUnion P₂`. -/
theorem det_intersectionMatrix_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).intersectionMatrix.det =
      P₁.intersectionMatrix.det * P₂.intersectionMatrix.det := by
  rw [intersectionMatrix_disjointUnion, Matrix.det_fromBlocks_zero₂₁]

/-- **Multiplicativity of negated intersection-matrix determinant** on `P₁.disjointUnion P₂`. -/
theorem det_neg_intersectionMatrix_disjointUnion (P₁ : PlumbingGraph V₁)
    (P₂ : PlumbingGraph V₂) :
    (-(P₁.disjointUnion P₂).intersectionMatrix).det =
      (-P₁.intersectionMatrix).det * (-P₂.intersectionMatrix).det := by
  rw [intersectionMatrix_disjointUnion, Matrix.fromBlocks_neg, neg_zero, neg_zero,
    Matrix.det_fromBlocks_zero₂₁]

/-- Blockwise action of `(P₁.disjointUnion P₂).intersectionMatrix` on `Sum.elim x₁ x₂`. -/
theorem mulVec_intersectionMatrix_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ) :
    (P₁.disjointUnion P₂).intersectionMatrix *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (P₁.intersectionMatrix *ᵥ x₁) (P₂.intersectionMatrix *ᵥ x₂) := by
  simp [Matrix.fromBlocks_mulVec]

/-- **Orthogonal splitting of the intersection form** on `P₁.disjointUnion P₂`. -/
theorem intersectionForm_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (x y : V₁ ⊕ V₂ → ℤ) :
    (P₁.disjointUnion P₂).intersectionForm x y =
      P₁.intersectionForm (x ∘ Sum.inl) (y ∘ Sum.inl) +
        P₂.intersectionForm (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  rw [intersectionForm_apply, intersectionForm_apply, intersectionForm_apply,
    intersectionMatrix_disjointUnion]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Function.comp_apply]
  ring_nf
  simp only [Finset.sum_const_zero, add_zero, zero_add]

/-- Orthogonal splitting of `intersectionForm` expressed through
`LinearEquiv.sumArrowLequivProdArrow`. -/
theorem intersectionForm_disjointUnion_eq_sumArrowLequivProdArrow
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) (x y : V₁ ⊕ V₂ → ℤ) :
    (P₁.disjointUnion P₂).intersectionForm x y =
      P₁.intersectionForm (LinearEquiv.sumArrowLequivProdArrow V₁ V₂ ℤ ℤ x).1
          (LinearEquiv.sumArrowLequivProdArrow V₁ V₂ ℤ ℤ y).1 +
        P₂.intersectionForm (LinearEquiv.sumArrowLequivProdArrow V₁ V₂ ℤ ℤ x).2
          (LinearEquiv.sumArrowLequivProdArrow V₁ V₂ ℤ ℤ y).2 :=
  intersectionForm_disjointUnion P₁ P₂ x y

/-- Orthogonal splitting of `(P₁.disjointUnion P₂).intersectionForm` on `Sum.elim` vectors. -/
@[simp]
theorem intersectionForm_disjointUnion_sumElim (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (x₁ y₁ : V₁ → ℤ) (x₂ y₂ : V₂ → ℤ) :
    (P₁.disjointUnion P₂).intersectionForm (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) =
      P₁.intersectionForm x₁ y₁ + P₂.intersectionForm x₂ y₂ :=
  intersectionForm_disjointUnion P₁ P₂ (Sum.elim x₁ x₂) (Sum.elim y₁ y₂)

/-- Vectors supported on `V₁` and `V₂` are orthogonal under
`(P₁.disjointUnion P₂).intersectionForm`. -/
theorem intersectionForm_disjointUnion_inl_inr (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (x₁ : V₁ → ℤ) (y₂ : V₂ → ℤ) :
    (P₁.disjointUnion P₂).intersectionForm (Sum.elim x₁ 0) (Sum.elim 0 y₂) = 0 := by
  rw [intersectionForm_disjointUnion_sumElim]; simp

end Finite

/-- **Negative-definiteness of a disjoint union**: `P₁.disjointUnion P₂` is negative definite if
and only if both `P₁` and `P₂` are negative definite. -/
@[simp, grind =]
theorem isNegativeDefinite_disjointUnion_iff [Finite V₁] [Finite V₂]
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).IsNegativeDefinite ↔
      P₁.IsNegativeDefinite ∧ P₂.IsNegativeDefinite := by
  cases nonempty_fintype V₁
  cases nonempty_fintype V₂
  rw [isNegativeDefinite_iff_forall_intersectionForm_self_neg,
    isNegativeDefinite_iff_forall_intersectionForm_self_neg,
    isNegativeDefinite_iff_forall_intersectionForm_self_neg]
  constructor
  · intro h
    refine ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩
    · obtain ⟨u, hu⟩ := Function.ne_iff.mp hx₁
      simpa using h (Sum.elim x₁ 0) fun h0 ↦ hu (congrFun h0 (Sum.inl u))
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp hx₂
      simpa using h (Sum.elim 0 x₂) fun h0 ↦ hv (congrFun h0 (Sum.inr v))
  · rintro ⟨h₁, h₂⟩ x hx
    have h₁' : P₁.IsNegativeDefinite :=
      isNegativeDefinite_iff_forall_intersectionForm_self_neg.mpr h₁
    have h₂' : P₂.IsNegativeDefinite :=
      isNegativeDefinite_iff_forall_intersectionForm_self_neg.mpr h₂
    rw [intersectionForm_disjointUnion]
    obtain ⟨u | v, hz⟩ := Function.ne_iff.mp hx
    · linarith [h₁ (x ∘ Sum.inl) (fun h0 ↦ hz (congrFun h0 u)),
        h₂'.intersectionForm_self_nonpos (x ∘ Sum.inr)]
    · linarith [h₁'.intersectionForm_self_nonpos (x ∘ Sum.inl),
        h₂ (x ∘ Sum.inr) (fun h0 ↦ hz (congrFun h0 v))]

end MatrixAndForm

/-! ### Part 3: Characteristic Covectors, Spin^c Orbits, Weights, and Minimal Weights -/

section CharacteristicAndWeight

variable {V₁ V₂ : Type*}

/-- The canonical characteristic covector of `P₁.disjointUnion P₂` is `Sum.elim` of those of `P₁`
and `P₂`. -/
@[simp] theorem canonicalCharacteristic_disjointUnion (P₁ : PlumbingGraph V₁)
    (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).canonicalCharacteristic =
      Sum.elim P₁.canonicalCharacteristic P₂.canonicalCharacteristic := by
  funext z; cases z <;> simp [canonicalCharacteristic_apply]

/-- A covector `k` is characteristic on `P₁.disjointUnion P₂` iff its restrictions to `V₁` and `V₂`
are characteristic on `P₁` and `P₂`. -/
@[simp, grind =]
theorem isCharacteristicVector_disjointUnion_iff (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k : V₁ ⊕ V₂ → ℤ) :
    (P₁.disjointUnion P₂).IsCharacteristicVector k ↔
      P₁.IsCharacteristicVector (k ∘ Sum.inl) ∧ P₂.IsCharacteristicVector (k ∘ Sum.inr) := by
  rw [isCharacteristicVector_iff, isCharacteristicVector_iff, isCharacteristicVector_iff]
  refine ⟨fun h ↦ ⟨fun u ↦ h (Sum.inl u), fun v ↦ h (Sum.inr v)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ (u | v)
  · exact h₁ u
  · exact h₂ v

/-- `Sum.elim k₁ k₂` is characteristic on `P₁.disjointUnion P₂` iff `k₁` and `k₂` are
characteristic on `P₁` and `P₂`. -/
theorem isCharacteristicVector_disjointUnion_sumElim_iff
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) (k₁ : V₁ → ℤ) (k₂ : V₂ → ℤ) :
    (P₁.disjointUnion P₂).IsCharacteristicVector (Sum.elim k₁ k₂) ↔
      P₁.IsCharacteristicVector k₁ ∧ P₂.IsCharacteristicVector k₂ :=
  isCharacteristicVector_disjointUnion_iff P₁ P₂ (Sum.elim k₁ k₂)

/-- Combine characteristic covectors `k₁` on `P₁` and `k₂` on `P₂` into a characteristic covector
on `P₁.disjointUnion P₂`. -/
def sumElimCharacteristic (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    (P₁.disjointUnion P₂).characteristicVectors :=
  ⟨Sum.elim k₁.val k₂.val,
    (isCharacteristicVector_disjointUnion_sumElim_iff P₁ P₂ k₁.val k₂.val).mpr
      ⟨k₁.property, k₂.property⟩⟩

/-- The underlying vector of `P₁.sumElimCharacteristic P₂ k₁ k₂` is `Sum.elim k₁.val k₂.val`. -/
@[simp] theorem sumElimCharacteristic_val (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    (P₁.sumElimCharacteristic P₂ k₁ k₂).val = Sum.elim k₁.val k₂.val := by rfl

/-- **Characteristic-covector product equivalence**: characteristic covectors on
`P₁.disjointUnion P₂` decompose canonically as pairs of characteristic covectors on `P₁`
and `P₂`. -/
def characteristicVectorsDisjointUnionEquiv (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).characteristicVectors ≃
      P₁.characteristicVectors × P₂.characteristicVectors where
  toFun k :=
    (⟨k.val ∘ Sum.inl, ((isCharacteristicVector_disjointUnion_iff P₁ P₂ k.val).mp k.property).1⟩,
     ⟨k.val ∘ Sum.inr, ((isCharacteristicVector_disjointUnion_iff P₁ P₂ k.val).mp k.property).2⟩)
  invFun p := P₁.sumElimCharacteristic P₂ p.1 p.2
  left_inv k := by ext z; cases z <;> rfl
  right_inv p := by ext <;> rfl

/-- The first component of `characteristicVectorsDisjointUnionEquiv` restricts `k` to `V₁`. -/
@[simp] theorem characteristicVectorsDisjointUnionEquiv_apply_fst_val
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k : (P₁.disjointUnion P₂).characteristicVectors) (u : V₁) :
    (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1.val u = k.val (Sum.inl u) := by rfl

/-- The second component of `characteristicVectorsDisjointUnionEquiv` restricts `k` to `V₂`. -/
@[simp] theorem characteristicVectorsDisjointUnionEquiv_apply_snd_val
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k : (P₁.disjointUnion P₂).characteristicVectors) (v : V₂) :
    (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2.val v = k.val (Sum.inr v) := by rfl

/-- The inverse of `characteristicVectorsDisjointUnionEquiv` is `sumElimCharacteristic`. -/
@[simp] theorem characteristicVectorsDisjointUnionEquiv_symm_apply
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    (P₁.characteristicVectorsDisjointUnionEquiv P₂).symm (k₁, k₂) =
      P₁.sumElimCharacteristic P₂ k₁ k₂ := by rfl

/-- `sumElimCharacteristic` combines the canonical characteristic covectors of `P₁` and `P₂` into
the canonical characteristic covector of `P₁.disjointUnion P₂`. -/
@[simp]
theorem sumElimCharacteristic_canonicalCharacteristic
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    P₁.sumElimCharacteristic P₂
        ⟨P₁.canonicalCharacteristic, P₁.isCharacteristicVector_canonicalCharacteristic⟩
        ⟨P₂.canonicalCharacteristic, P₂.isCharacteristicVector_canonicalCharacteristic⟩ =
      ⟨(P₁.disjointUnion P₂).canonicalCharacteristic,
        (P₁.disjointUnion P₂).isCharacteristicVector_canonicalCharacteristic⟩ := by
  ext z; cases z <;> simp

/-- `sumElimCharacteristic` commutes with $\mathrm{Spin}^c$ conjugation. -/
@[simp]
theorem conjugate_sumElimCharacteristic (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    (P₁.disjointUnion P₂).conjugate (P₁.sumElimCharacteristic P₂ k₁ k₂) =
      P₁.sumElimCharacteristic P₂ (P₁.conjugate k₁) (P₂.conjugate k₂) := by
  ext z; cases z <;> simp

/-- `characteristicVectorsDisjointUnionEquiv` intertwines $\mathrm{Spin}^c$ conjugation with
componentwise conjugation. -/
@[simp]
theorem characteristicVectorsDisjointUnionEquiv_conjugate
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k : (P₁.disjointUnion P₂).characteristicVectors) :
    P₁.characteristicVectorsDisjointUnionEquiv P₂ ((P₁.disjointUnion P₂).conjugate k) =
      (P₁.conjugate (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1,
        P₂.conjugate (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2) := by
  ext z <;> simp

section Finite

variable [DecidableEq V₁] [DecidableEq V₂] [Fintype V₁] [Fintype V₂]

/-- $\mathrm{Spin}^c$ equivalence on `P₁.disjointUnion P₂` splits coordinatewise onto `P₁` and
`P₂`. -/
@[simp]
theorem isSpinCEquivalent_disjointUnion_iff (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k l : (P₁.disjointUnion P₂).characteristicVectors) :
    (P₁.disjointUnion P₂).IsSpinCEquivalent k l ↔
      P₁.IsSpinCEquivalent (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1
          (P₁.characteristicVectorsDisjointUnionEquiv P₂ l).1 ∧
        P₂.IsSpinCEquivalent (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2
          (P₁.characteristicVectorsDisjointUnionEquiv P₂ l).2 := by
  rw [isSpinCEquivalent_iff, isSpinCEquivalent_iff, isSpinCEquivalent_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hmul : (P₁.disjointUnion P₂).intersectionMatrix *ᵥ x =
        Sum.elim (P₁.intersectionMatrix *ᵥ (x ∘ Sum.inl))
          (P₂.intersectionMatrix *ᵥ (x ∘ Sum.inr)) := by
      simp [Matrix.fromBlocks_mulVec]
    refine ⟨⟨x ∘ Sum.inl, funext fun u ↦ ?_⟩, ⟨x ∘ Sum.inr, funext fun v ↦ ?_⟩⟩
    · have hu := congrFun hx (Sum.inl u); rw [hmul] at hu; exact hu
    · have hv := congrFun hx (Sum.inr v); rw [hmul] at hv; exact hv
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    refine ⟨Sum.elim x₁ x₂, funext fun z ↦ ?_⟩
    rw [mulVec_intersectionMatrix_disjointUnion]
    cases z with
    | inl u => exact congrFun hx₁ u
    | inr v => exact congrFun hx₂ v

/-- Two `sumElimCharacteristic` covectors are $\mathrm{Spin}^c$-equivalent iff their components
are $\mathrm{Spin}^c$-equivalent. -/
theorem isSpinCEquivalent_sumElimCharacteristic_iff (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ l₁ : P₁.characteristicVectors) (k₂ l₂ : P₂.characteristicVectors) :
    (P₁.disjointUnion P₂).IsSpinCEquivalent
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (P₁.sumElimCharacteristic P₂ l₁ l₂) ↔
      P₁.IsSpinCEquivalent k₁ l₁ ∧ P₂.IsSpinCEquivalent k₂ l₂ :=
  isSpinCEquivalent_disjointUnion_iff P₁ P₂ _ _

/-- **Characteristic-orbit ($\mathrm{Spin}^c$) product equivalence**: characteristic orbits on
`P₁.disjointUnion P₂` decompose canonically as
`P₁.characteristicOrbits × P₂.characteristicOrbits`. -/
def characteristicOrbitsDisjointUnionEquiv (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) :
    (P₁.disjointUnion P₂).characteristicOrbits ≃
      P₁.characteristicOrbits × P₂.characteristicOrbits where
  toFun := Quotient.lift
    (fun k ↦
      (P₁.characteristicOrbit (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1,
       P₂.characteristicOrbit (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2))
    fun k l h ↦ by
      have h' := (isSpinCEquivalent_disjointUnion_iff P₁ P₂ k l).mp
        ((spinCSetoid_equiv_iff (P₁.disjointUnion P₂) k l).mp h)
      exact Prod.ext ((P₁.characteristicOrbit_eq_iff _ _).mpr h'.1)
        ((P₂.characteristicOrbit_eq_iff _ _).mpr h'.2)
  invFun p := Quotient.lift₂
    (fun k₁ k₂ ↦ (P₁.disjointUnion P₂).characteristicOrbit (P₁.sumElimCharacteristic P₂ k₁ k₂))
    (fun k₁ k₂ l₁ l₂ h₁ h₂ ↦ ((P₁.disjointUnion P₂).characteristicOrbit_eq_iff _ _).mpr <|
      (isSpinCEquivalent_sumElimCharacteristic_iff P₁ P₂ k₁ l₁ k₂ l₂).mpr
        ⟨(spinCSetoid_equiv_iff P₁ k₁ l₁).mp h₁,
         (spinCSetoid_equiv_iff P₂ k₂ l₂).mp h₂⟩) p.1 p.2
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ k =>
      simp only [Quotient.lift_mk, characteristicOrbit_eq_mk]
      exact congrArg (Quotient.mk _)
        ((P₁.characteristicVectorsDisjointUnionEquiv P₂).symm_apply_apply k)
  right_inv p := by
    rcases p with ⟨q₁, q₂⟩
    induction q₁ using Quotient.inductionOn with
    | _ k₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ k₂ =>
        simp only [characteristicOrbit_eq_mk, Quotient.lift_mk]
        rfl

/-- Forward evaluation of `characteristicOrbitsDisjointUnionEquiv` on a characteristic orbit. -/
@[simp]
theorem characteristicOrbitsDisjointUnionEquiv_characteristicOrbit
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k : (P₁.disjointUnion P₂).characteristicVectors) :
    P₁.characteristicOrbitsDisjointUnionEquiv P₂ ((P₁.disjointUnion P₂).characteristicOrbit k) =
      (P₁.characteristicOrbit (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1,
       P₂.characteristicOrbit (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2) := by
  simp only [characteristicOrbitsDisjointUnionEquiv, Equiv.coe_fn_mk, characteristicOrbit_eq_mk,
    Quotient.lift_mk]

/-- Inverse evaluation of `characteristicOrbitsDisjointUnionEquiv` on a pair of orbits. -/
@[simp]
theorem characteristicOrbitsDisjointUnionEquiv_symm_characteristicOrbit
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    (P₁.characteristicOrbitsDisjointUnionEquiv P₂).symm
        (P₁.characteristicOrbit k₁, P₂.characteristicOrbit k₂) =
      (P₁.disjointUnion P₂).characteristicOrbit (P₁.sumElimCharacteristic P₂ k₁ k₂) := by
  simp only [characteristicOrbitsDisjointUnionEquiv, Equiv.coe_fn_symm_mk,
    characteristicOrbit_eq_mk, Quotient.lift₂_mk]

/-- Additivity of `characteristicWeightNumerator` across `P₁.disjointUnion P₂`. -/
theorem characteristicWeightNumerator_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k x : V₁ ⊕ V₂ → ℤ) :
    (P₁.disjointUnion P₂).characteristicWeightNumerator k x =
      P₁.characteristicWeightNumerator (k ∘ Sum.inl) (x ∘ Sum.inl) +
        P₂.characteristicWeightNumerator (k ∘ Sum.inr) (x ∘ Sum.inr) := by
  rw [characteristicWeightNumerator_def, characteristicWeightNumerator_def,
    characteristicWeightNumerator_def, intersectionForm_disjointUnion, Fintype.sum_sum_type]
  simp only [Function.comp_apply]; ring

/-- Additivity of `characteristicWeightNumerator` on `Sum.elim` covectors and lattice vectors. -/
@[simp]
theorem characteristicWeightNumerator_disjointUnion_sumElim
    (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂) (k₁ x₁ : V₁ → ℤ) (k₂ x₂ : V₂ → ℤ) :
    (P₁.disjointUnion P₂).characteristicWeightNumerator (Sum.elim k₁ k₂) (Sum.elim x₁ x₂) =
      P₁.characteristicWeightNumerator k₁ x₁ + P₂.characteristicWeightNumerator k₂ x₂ :=
  characteristicWeightNumerator_disjointUnion P₁ P₂ (Sum.elim k₁ k₂) (Sum.elim x₁ x₂)

/-- **Additivity of characteristic weights** on `P₁.disjointUnion P₂`. -/
theorem characteristicWeight_disjointUnion (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k : (P₁.disjointUnion P₂).characteristicVectors) (x : V₁ ⊕ V₂ → ℤ) :
    (P₁.disjointUnion P₂).characteristicWeight k x =
      P₁.characteristicWeight (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1 (x ∘ Sum.inl) +
        P₂.characteristicWeight (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2
          (x ∘ Sum.inr) := by
  have h12 := (P₁.disjointUnion P₂).two_mul_characteristicWeight k x
  have h1 := P₁.two_mul_characteristicWeight
    (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1 (x ∘ Sum.inl)
  have h2 := P₂.two_mul_characteristicWeight
    (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2 (x ∘ Sum.inr)
  have hnum := characteristicWeightNumerator_disjointUnion P₁ P₂ k.val x
  change (P₁.disjointUnion P₂).characteristicWeightNumerator k.val x =
    P₁.characteristicWeightNumerator (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).1.val
      (x ∘ Sum.inl) +
    P₂.characteristicWeightNumerator (P₁.characteristicVectorsDisjointUnionEquiv P₂ k).2.val
      (x ∘ Sum.inr) at hnum
  omega

/-- Additivity of `characteristicWeight` on `sumElimCharacteristic` covectors and `Sum.elim`
lattice vectors. -/
@[simp]
theorem characteristicWeight_disjointUnion_sumElim (P₁ : PlumbingGraph V₁) (P₂ : PlumbingGraph V₂)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors)
    (x₁ : V₁ → ℤ) (x₂ : V₂ → ℤ) :
    (P₁.disjointUnion P₂).characteristicWeight
        (P₁.sumElimCharacteristic P₂ k₁ k₂) (Sum.elim x₁ x₂) =
      P₁.characteristicWeight k₁ x₁ + P₂.characteristicWeight k₂ x₂ :=
  characteristicWeight_disjointUnion P₁ P₂ (P₁.sumElimCharacteristic P₂ k₁ k₂) (Sum.elim x₁ x₂)

/-- **Additivity of minimal characteristic weights** (`sInfCharacteristicWeight`) across a
disjoint union of negative-definite plumbing graphs. -/
theorem sInfCharacteristicWeight_disjointUnion {P₁ : PlumbingGraph V₁} {P₂ : PlumbingGraph V₂}
    (h₁ : P₁.IsNegativeDefinite) (h₂ : P₂.IsNegativeDefinite)
    (k₁ : P₁.characteristicVectors) (k₂ : P₂.characteristicVectors) :
    (P₁.disjointUnion P₂).sInfCharacteristicWeight (P₁.sumElimCharacteristic P₂ k₁ k₂) =
      P₁.sInfCharacteristicWeight k₁ + P₂.sInfCharacteristicWeight k₂ := by
  have h₁₂ : (P₁.disjointUnion P₂).IsNegativeDefinite :=
    (isNegativeDefinite_disjointUnion_iff P₁ P₂).mpr ⟨h₁, h₂⟩
  apply le_antisymm
  · obtain ⟨x₁, hx₁⟩ := P₁.exists_characteristicWeight_eq_sInfCharacteristicWeight k₁
    obtain ⟨x₂, hx₂⟩ := P₂.exists_characteristicWeight_eq_sInfCharacteristicWeight k₂
    calc (P₁.disjointUnion P₂).sInfCharacteristicWeight (P₁.sumElimCharacteristic P₂ k₁ k₂)
        ≤ (P₁.disjointUnion P₂).characteristicWeight
            (P₁.sumElimCharacteristic P₂ k₁ k₂) (Sum.elim x₁ x₂) :=
          (P₁.disjointUnion P₂).sInfCharacteristicWeight_le h₁₂ _ (Sum.elim x₁ x₂)
      _ = P₁.sInfCharacteristicWeight k₁ + P₂.sInfCharacteristicWeight k₂ := by
          rw [characteristicWeight_disjointUnion_sumElim, hx₁, hx₂]
  · refine (P₁.disjointUnion P₂).le_sInfCharacteristicWeight _ fun x ↦ ?_
    rw [characteristicWeight_disjointUnion]
    exact add_le_add (P₁.sInfCharacteristicWeight_le h₁ k₁ (x ∘ Sum.inl))
      (P₂.sInfCharacteristicWeight_le h₂ k₂ (x ∘ Sum.inr))

end Finite

end CharacteristicAndWeight

end PlumbingGraph

end TauCeti
