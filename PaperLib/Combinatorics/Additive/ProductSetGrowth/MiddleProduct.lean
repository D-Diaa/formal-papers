module

public import PaperLib.Combinatorics.Additive.PlunneckeGraph
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Cayley Plünnecke Graphs and Ruzsa's Non-Abelian Middle-Product Inequality

This module establishes Ruzsa's sharp two-sided middle-product Plünnecke inequality in arbitrary
(not necessarily abelian) groups by combining `_root_.Relation.IsPlunneckeCommutative` from
`PaperLib.Combinatorics.Additive.PlunneckeGraph` with a two-sided Cayley union graph, layer-cake
supermultiplicativity under Cartesian products, and dyadic tensor-power amplification under standard
Lean axioms:

1. **Two-sided Cayley union Plünnecke graph (`PaperLib.Relation.twoSidedCayleyG₁`,
   `PaperLib.Relation.twoSidedCayleyG₂`)**: for finite subsets `A, B, C ⊆ G` of any group, left
   multiplication by `C` and right multiplication by `B` commute by associativity `(c * a) * b =
   c * (a * b)`. Consequently, the three-layer directed graph `A → (C * A) ⊕ (A * B) → C * A * B`
   satisfies `_root_.Relation.IsPlunneckeCommutative`, yielding a nonempty `X ⊆ A` with
   `#(C * X * B) * #A ^ 2 ≤ (#(C * A) + #(A * B)) ^ 2 * #X`.
2. **Cartesian-product supermultiplicativity
   (`PaperLib.Finset.mul_card_le_card_prod_triple_mul`)**: via superlevel sets of fiber
   cardinalities, uniform triple-product lower bounds `∀ X₁ ⊆ A₁, μ₁ * #X₁ ≤ #(C₁ * X₁ * B₁)` and
   `∀ X₂ ⊆ A₂, μ₂ * #X₂ ≤ #(C₂ * X₂ * B₂)` multiply across direct products `G₁ × G₂`.
3. **Ruzsa's non-abelian middle-product theorem
   (`PaperLib.Finset.exists_nonempty_card_mul_mul_mul_sq_le`,
   `PaperLib.Finset.exists_nonempty_card_mul_mul_le_of_le`)**: balancing `C * A` and `A * B` against
   an auxiliary `ℤ × ℤ` factor and iterating dyadic squaring `G ↦ G × G` eliminates the additive
   sum loss `(α₁ + α₂)²`, proving the sharp bound `∃ X ⊆ A, X.Nonempty ∧ #(C * X * B) ≤ α₁ * α₂ *
   #X` whenever `#(A * B) ≤ α₁ * #A` and `#(C * A) ≤ α₂ * #A`.

## Main definitions

* `PaperLib.Relation.twoSidedCayleyG₁`, `PaperLib.Relation.twoSidedCayleyG₂`: the first and second
  bipartite layers of the two-sided Cayley union graph on `A`, `(C * A) ⊕ (A * B)`, and `C * A * B`,
  with unfolding and branch lemmas `PaperLib.Relation.twoSidedCayleyG₁_def`,
  `PaperLib.Relation.twoSidedCayleyG₁_inl`, `PaperLib.Relation.twoSidedCayleyG₁_inr`,
  `PaperLib.Relation.twoSidedCayleyG₂_def`, `PaperLib.Relation.twoSidedCayleyG₂_inl`, and
  `PaperLib.Relation.twoSidedCayleyG₂_inr`.

## Main results

* `PaperLib.Relation.isPlunneckeCommutative_twoSidedCayley`: Plünnecke commutativity of the
  two-sided Cayley union graph in any group.
* `PaperLib.Finset.exists_nonempty_card_mul_mul_le_add_sq`: direct Plünnecke-graph consequence
  `#(C * X * B) * #A ^ 2 ≤ (#(C * A) + #(A * B)) ^ 2 * #X`.
* `PaperLib.Finset.mul_card_le_card_prod_triple_mul`: layer-cake supermultiplicativity of
  triple-product magnification ratios across group direct products `G₁ × G₂`.
* `PaperLib.Finset.exists_nonempty_card_mul_mul_mul_sq_le`,
  `PaperLib.Finset.exists_nonempty_card_add_add_mul_sq_le`,
  `PaperLib.Finset.exists_nonempty_card_mul_mul_le_of_le`,
  `PaperLib.Finset.exists_nonempty_card_add_add_le_of_le`: Ruzsa's sharp non-abelian middle-product
  inequality in division-free and real-parameter forms.

## References

* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica **28** (2008),
  547–594, doi:10.1007/s00493-008-2271-7.
* N. Alon and P. Erdős, *An application of graph theory to additive number theory*, European J.
  Combin. **6** (1985), 201–203, doi:10.1016/s0195-6698(85)80027-5.
* M. B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Springer, 1996, doi:10.1007/978-1-4757-3845-2.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace PaperLib

namespace Relation

section TwoSidedCayley

variable {G : Type*} [Group G] [DecidableEq G]

/-- First bipartite layer of the two-sided Cayley union graph for `A, B, C ⊆ G`, sending `x ∈ A`
to `Sum.inl u` (`u ∈ C * A`) when `u * x⁻¹ ∈ C` and to `Sum.inr v` (`v ∈ A * B`) when
`x⁻¹ * v ∈ B`. -/
@[expose]
def twoSidedCayleyG₁ (A B C : Finset G) (x : {x : G // x ∈ A}) :
    ({u : G // u ∈ C * A} ⊕ {v : G // v ∈ A * B}) → Prop
  | Sum.inl u => (u : G) * (x : G)⁻¹ ∈ C
  | Sum.inr v => (x : G)⁻¹ * (v : G) ∈ B

/-- Definitional unfolding of `PaperLib.Relation.twoSidedCayleyG₁`. -/
theorem twoSidedCayleyG₁_def (A B C : Finset G) (x : {x : G // x ∈ A})
    (y : {u : G // u ∈ C * A} ⊕ {v : G // v ∈ A * B}) :
    twoSidedCayleyG₁ A B C x y =
      match y with
      | Sum.inl u => (u : G) * (x : G)⁻¹ ∈ C
      | Sum.inr v => (x : G)⁻¹ * (v : G) ∈ B :=
  rfl

@[simp]
theorem twoSidedCayleyG₁_inl (A B C : Finset G) (x : {x : G // x ∈ A})
    (u : {u : G // u ∈ C * A}) :
    twoSidedCayleyG₁ A B C x (Sum.inl u) ↔ (u : G) * (x : G)⁻¹ ∈ C :=
  Iff.rfl

@[simp]
theorem twoSidedCayleyG₁_inr (A B C : Finset G) (x : {x : G // x ∈ A})
    (v : {v : G // v ∈ A * B}) :
    twoSidedCayleyG₁ A B C x (Sum.inr v) ↔ (x : G)⁻¹ * (v : G) ∈ B :=
  Iff.rfl

/-- Second bipartite layer of the two-sided Cayley union graph for `A, B, C ⊆ G`, sending
`Sum.inl u` (`u ∈ C * A`) to `w ∈ C * A * B` when `u⁻¹ * w ∈ B` and sending `Sum.inr v`
(`v ∈ A * B`) to `w` when `w * v⁻¹ ∈ C`. -/
@[expose]
def twoSidedCayleyG₂ (A B C : Finset G)
    (y : {u : G // u ∈ C * A} ⊕ {v : G // v ∈ A * B}) (w : {w : G // w ∈ C * A * B}) : Prop :=
  match y with
  | Sum.inl u => (u : G)⁻¹ * (w : G) ∈ B
  | Sum.inr v => (w : G) * (v : G)⁻¹ ∈ C

/-- Definitional unfolding of `PaperLib.Relation.twoSidedCayleyG₂`. -/
theorem twoSidedCayleyG₂_def (A B C : Finset G)
    (y : {u : G // u ∈ C * A} ⊕ {v : G // v ∈ A * B}) (w : {w : G // w ∈ C * A * B}) :
    twoSidedCayleyG₂ A B C y w =
      match y with
      | Sum.inl u => (u : G)⁻¹ * (w : G) ∈ B
      | Sum.inr v => (w : G) * (v : G)⁻¹ ∈ C :=
  rfl

@[simp]
theorem twoSidedCayleyG₂_inl (A B C : Finset G) (u : {u : G // u ∈ C * A})
    (w : {w : G // w ∈ C * A * B}) :
    twoSidedCayleyG₂ A B C (Sum.inl u) w ↔ (u : G)⁻¹ * (w : G) ∈ B :=
  Iff.rfl

@[simp]
theorem twoSidedCayleyG₂_inr (A B C : Finset G) (v : {v : G // v ∈ A * B})
    (w : {w : G // w ∈ C * A * B}) :
    twoSidedCayleyG₂ A B C (Sum.inr v) w ↔ (w : G) * (v : G)⁻¹ ∈ C :=
  Iff.rfl

/-- In any (not necessarily abelian) group `G`, the two-sided Cayley union graph
`A → (C * A) ⊕ (A * B) → C * A * B` is Plünnecke commutative by group associativity. -/
theorem isPlunneckeCommutative_twoSidedCayley (A B C : Finset G) :
    _root_.Relation.IsPlunneckeCommutative (twoSidedCayleyG₁ A B C)
      (twoSidedCayleyG₂ A B C) := by
  refine ⟨?_, ?_⟩
  · intro a₁ a₂ ha₁₂ n a₀ hinj ha₀
    cases a₁ with
    | inl u =>
      have hb : (u : G)⁻¹ * (a₂ : G) ∈ B := ha₁₂
      refine ⟨fun i ↦ Sum.inr ⟨(a₀ i : G) * ((u : G)⁻¹ * (a₂ : G)),
        mul_mem_mul (a₀ i).2 hb⟩, ?_, ?_, ?_⟩
      · intro i j hij
        apply hinj
        apply Subtype.ext
        have hval : (a₀ i : G) * ((u : G)⁻¹ * (a₂ : G)) =
            (a₀ j : G) * ((u : G)⁻¹ * (a₂ : G)) :=
          congrArg Subtype.val (Sum.inr.inj hij)
        exact mul_right_cancel hval
      · intro i
        simp [hb]
      · intro i
        simp only [twoSidedCayleyG₂_inr, mul_inv_rev, inv_inv]
        have hci : (u : G) * (a₀ i : G)⁻¹ ∈ C := ha₀ i
        have heq : (a₂ : G) * (((a₂ : G)⁻¹ * (u : G)) * (a₀ i : G)⁻¹) =
            (u : G) * (a₀ i : G)⁻¹ := by
          group
        rwa [heq]
    | inr v =>
      have hc : (a₂ : G) * (v : G)⁻¹ ∈ C := ha₁₂
      refine ⟨fun i ↦ Sum.inl ⟨((a₂ : G) * (v : G)⁻¹) * (a₀ i : G),
        mul_mem_mul hc (a₀ i).2⟩, ?_, ?_, ?_⟩
      · intro i j hij
        apply hinj
        apply Subtype.ext
        have hval : ((a₂ : G) * (v : G)⁻¹) * (a₀ i : G) =
            ((a₂ : G) * (v : G)⁻¹) * (a₀ j : G) :=
          congrArg Subtype.val (Sum.inl.inj hij)
        exact mul_left_cancel hval
      · intro i
        simp [hc]
      · intro i
        simp only [twoSidedCayleyG₂_inl, mul_inv_rev, inv_inv]
        have hbi : (a₀ i : G)⁻¹ * (v : G) ∈ B := ha₀ i
        have heq : ((a₀ i : G)⁻¹ * ((v : G) * (a₂ : G)⁻¹)) * (a₂ : G) =
            (a₀ i : G)⁻¹ * (v : G) := by
          group
        rwa [heq]
  · intro a₁ a₀ ha₀₁ n a₂ hinj ha₂
    cases a₁ with
    | inl u =>
      have hc : (u : G) * (a₀ : G)⁻¹ ∈ C := ha₀₁
      refine ⟨fun i ↦ Sum.inr ⟨(a₀ : G) * ((u : G)⁻¹ * (a₂ i : G)),
        mul_mem_mul a₀.2 (ha₂ i)⟩, ?_, ?_, ?_⟩
      · intro i j hij
        apply hinj
        apply Subtype.ext
        have hval : (a₀ : G) * ((u : G)⁻¹ * (a₂ i : G)) =
            (a₀ : G) * ((u : G)⁻¹ * (a₂ j : G)) :=
          congrArg Subtype.val (Sum.inr.inj hij)
        exact mul_left_cancel (mul_left_cancel hval)
      · intro i
        change twoSidedCayleyG₂ A B C _ (a₂ i)
        simp only [twoSidedCayleyG₂_inr, mul_inv_rev, inv_inv]
        have heq : (a₂ i : G) * (((a₂ i : G)⁻¹ * (u : G)) * (a₀ : G)⁻¹) =
            (u : G) * (a₀ : G)⁻¹ := by
          group
        rwa [heq]
      · intro i
        change twoSidedCayleyG₁ A B C a₀ _
        have hbi : (u : G)⁻¹ * (a₂ i : G) ∈ B := ha₂ i
        simp [hbi]
    | inr v =>
      have hb : (a₀ : G)⁻¹ * (v : G) ∈ B := ha₀₁
      refine ⟨fun i ↦ Sum.inl ⟨((a₂ i : G) * (v : G)⁻¹) * (a₀ : G),
        mul_mem_mul (ha₂ i) a₀.2⟩, ?_, ?_, ?_⟩
      · intro i j hij
        apply hinj
        apply Subtype.ext
        have hval : ((a₂ i : G) * (v : G)⁻¹) * (a₀ : G) =
            ((a₂ j : G) * (v : G)⁻¹) * (a₀ : G) :=
          congrArg Subtype.val (Sum.inl.inj hij)
        exact mul_right_cancel (mul_right_cancel hval)
      · intro i
        change twoSidedCayleyG₂ A B C _ (a₂ i)
        simp only [twoSidedCayleyG₂_inl, mul_inv_rev, inv_inv]
        have heq : ((a₀ : G)⁻¹ * ((v : G) * (a₂ i : G)⁻¹)) * (a₂ i : G) =
            (a₀ : G)⁻¹ * (v : G) := by
          group
        rwa [heq]
      · intro i
        change twoSidedCayleyG₁ A B C a₀ _
        have hci : (a₂ i : G) * (v : G)⁻¹ ∈ C := ha₂ i
        simp [hci]

end TwoSidedCayley

end Relation

namespace Finset

/-! ### 2. Sum-Form Bound and Cartesian-Product Supermultiplicativity -/

section SumFormAndSupermult

/-- Direct consequence of `PaperLib.Relation.isPlunneckeCommutative_twoSidedCayley`: for any
nonempty `A ⊆ G` and any `B, C ⊆ G`, there exists a nonempty `X ⊆ A` such that
`#(C * X * B) * #A ^ 2 ≤ (#(C * A) + #(A * B)) ^ 2 * #X`. -/
theorem exists_nonempty_card_mul_mul_le_add_sq {G : Type*} [Group G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B C : Finset G) :
    ∃ X ⊆ A, X.Nonempty ∧
      #(C * X * B) * #A ^ 2 ≤ (#(C * A) + #(A * B)) ^ 2 * #X := by
  classical
  have huniv_ne : (Finset.univ : Finset {x : G // x ∈ A}).Nonempty :=
    ⟨⟨hA.choose, hA.choose_spec⟩, mem_univ _⟩
  obtain ⟨X₀, _, hX₀_ne, _, _, hbound⟩ :=
    (Relation.isPlunneckeCommutative_twoSidedCayley A B C).exists_subset_magnification_le huniv_ne
  let subEmb : {x : G // x ∈ A} ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let X : Finset G := X₀.map subEmb
  have hXA : X ⊆ A := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact u.2
  have hX_ne : X.Nonempty := ⟨subEmb hX₀_ne.choose, mem_map_of_mem subEmb hX₀_ne.choose_spec⟩
  have hcard_X : #X = #X₀ := card_map subEmb
  have hsub : C * X * B ⊆ C * A * B :=
    mul_subset_mul (mul_subset_mul Subset.rfl hXA) Subset.rfl
  have hCXB_le : #(C * X * B) ≤
      #(_root_.Relation.forwardImage (Relation.twoSidedCayleyG₂ A B C)
        (_root_.Relation.forwardImage (Relation.twoSidedCayleyG₁ A B C) X₀)) := by
    let emb : {w : G // w ∈ C * X * B} ↪
        {w : G // w ∈ C * A * B} :=
      ⟨fun w ↦ ⟨w.1, hsub w.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    rw [← card_attach (s := C * X * B), ← card_map emb]
    refine card_le_card fun w hw ↦ ?_
    obtain ⟨w₀, _, rfl⟩ := mem_map.mp hw
    obtain ⟨cx, hcx, b, hb, hw_eq⟩ := mem_mul.mp w₀.2
    obtain ⟨c, hc, x, hx, rfl⟩ := mem_mul.mp hcx
    obtain ⟨x₀, hx₀, rfl⟩ := mem_map.mp hx
    let u₁ : {u : G // u ∈ C * A} := ⟨c * (x₀ : G), mul_mem_mul hc x₀.2⟩
    have hu₁ :
        Sum.inl u₁ ∈ _root_.Relation.forwardImage (Relation.twoSidedCayleyG₁ A B C) X₀ := by
      rw [_root_.Relation.mem_forwardImage_iff]
      refine ⟨x₀, hx₀, ?_⟩
      simp only [Relation.twoSidedCayleyG₁_inl]
      have heq_c : (u₁ : G) * (x₀ : G)⁻¹ = c := by
        dsimp [u₁, subEmb]
        group
      rwa [heq_c]
    rw [_root_.Relation.mem_forwardImage_iff]
    refine ⟨Sum.inl u₁, hu₁, ?_⟩
    simp only [Relation.twoSidedCayleyG₂_inl]
    have hval : (emb w₀ : G) = c * (x₀ : G) * b := hw_eq.symm
    rw [hval]
    have heq : (u₁ : G)⁻¹ * (c * (x₀ : G) * b) = b := by
      dsimp [u₁, subEmb]
      group
    rwa [heq]
  have himg_le :
      #(_root_.Relation.forwardImage (Relation.twoSidedCayleyG₁ A B C) Finset.univ) ≤
        #(C * A) + #(A * B) := by
    calc
      #(_root_.Relation.forwardImage (Relation.twoSidedCayleyG₁ A B C) Finset.univ)
        ≤ Fintype.card ({u : G // u ∈ C * A} ⊕ {v : G // v ∈ A * B}) := Finset.card_le_univ _
      _ = Fintype.card {u : G // u ∈ C * A} + Fintype.card {v : G // v ∈ A * B} :=
          Fintype.card_sum
      _ = #(C * A) + #(A * B) := by rw [Fintype.card_coe, Fintype.card_coe]
  have huniv_card : #(Finset.univ : Finset {x : G // x ∈ A}) = #A := by
    rw [card_univ, Fintype.card_coe]
  refine ⟨X, hXA, hX_ne, ?_⟩
  calc
    #(C * X * B) * #A ^ 2
      ≤ #(_root_.Relation.forwardImage (Relation.twoSidedCayleyG₂ A B C)
          (_root_.Relation.forwardImage (Relation.twoSidedCayleyG₁ A B C) X₀)) *
          #(Finset.univ : Finset {x : G // x ∈ A}) ^ 2 := by
        rw [huniv_card]
        exact Nat.mul_le_mul_right _ hCXB_le
    _ ≤ #X₀ *
          #(_root_.Relation.forwardImage (Relation.twoSidedCayleyG₁ A B C) Finset.univ) ^ 2 :=
        hbound
    _ ≤ #X * (#(C * A) + #(A * B)) ^ 2 := by
        rw [← hcard_X]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left himg_le 2)
    _ = (#(C * A) + #(A * B)) ^ 2 * #X := mul_comm _ _

/-- **Cartesian-product supermultiplicativity of triple-product magnification**: if every subset
of `A₁` expands under `(C₁, B₁)` by at least `μ₁ ≥ 0` and every subset of `A₂` expands under
`(C₂, B₂)` by at least `μ₂ ≥ 0`, then every subset `Z ⊆ A₁ ×ˢ A₂` expands under
`(C₁ ×ˢ C₂, B₁ ×ˢ B₂)` by at least `μ₁ * μ₂`. -/
@[to_additive add_card_le_card_prod_triple_add
  /-- **Cartesian-product supermultiplicativity of triple-sum magnification**: if every subset of
  `A₁` expands under `(C₁, B₁)` by at least `μ₁ ≥ 0` and every subset of `A₂` expands under
  `(C₂, B₂)` by at least `μ₂ ≥ 0`, then every subset `Z ⊆ A₁ ×ˢ A₂` expands under
  `(C₁ ×ˢ C₂, B₁ ×ˢ B₂)` by at least `μ₁ * μ₂`. -/]
theorem mul_card_le_card_prod_triple_mul {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [DecidableEq G₁] [DecidableEq G₂] {A₁ B₁ C₁ : Finset G₁} {A₂ B₂ C₂ : Finset G₂}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁)
    (h₁ : ∀ ⦃X₁ : Finset G₁⦄, X₁ ⊆ A₁ → μ₁ * (#X₁ : ℝ) ≤ (#(C₁ * X₁ * B₁) : ℝ))
    (h₂ : ∀ ⦃X₂ : Finset G₂⦄, X₂ ⊆ A₂ → μ₂ * (#X₂ : ℝ) ≤ (#(C₂ * X₂ * B₂) : ℝ))
    {Z : Finset (G₁ × G₂)} (hZ : Z ⊆ A₁ ×ˢ A₂) :
    (μ₁ * μ₂) * (#Z : ℝ) ≤ (#((C₁ ×ˢ C₂) * Z * (B₁ ×ˢ B₂)) : ℝ) := by
  let W : Finset (G₁ × G₂) := (C₁ ×ˢ C₂) * Z * (B₁ ×ˢ B₂)
  let S : G₂ → Finset G₁ := fun y ↦ A₁.filter fun x ↦ (x, y) ∈ Z
  have hZ_eq : Z = A₂.biUnion fun y ↦
      (S y).map ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨x, y⟩
    simp only [mem_biUnion, mem_map, mem_filter, S]
    constructor
    · intro hz
      obtain ⟨hx, hy⟩ := mem_product.mp (hZ hz)
      exact ⟨y, hy, x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨y', _, x', ⟨_, hz⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hz
  have hZ_sum : #Z = ∑ y ∈ A₂, #(S y) := by
    rw [hZ_eq, card_biUnion]
    · refine sum_congr rfl fun y _ ↦ card_map _
    · intro y₁ _ y₂ _ hne s hs₁ hs₂ p hp
      obtain ⟨x₁, _, heq₁⟩ := mem_map.mp (hs₁ hp)
      obtain ⟨x₂, _, heq₂⟩ := mem_map.mp (hs₂ hp)
      exact (hne ((Prod.mk.inj (heq₁.trans heq₂.symm)).2)).elim
  let U : ℕ → Finset G₂ := fun t ↦ A₂.filter fun y ↦ t ≤ #(S y)
  have hU_sum : ∑ t ∈ Icc 1 (#A₁), #(U t) = #Z := by
    have hswap : ∑ t ∈ Icc 1 (#A₁), #(U t) = ∑ y ∈ A₂, #(S y) := by
      simp_rw [U, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← card_filter]
      have hSy_le : #(S y) ≤ #A₁ := card_le_card (filter_subset _ A₁)
      have hIcc : (Icc 1 (#A₁)).filter (fun t ↦ t ≤ #(S y)) = Icc 1 (#(S y)) := by
        ext t
        simp only [mem_filter, mem_Icc]
        omega
      rw [hIcc, Nat.card_Icc]
      omega
    exact hswap.trans hZ_sum.symm
  let J : G₂ → Finset ℕ := fun w ↦ (Icc 1 (#A₁)).filter fun t ↦ w ∈ C₂ * U t * B₂
  have hJ_sum : ∑ w ∈ C₂ * A₂ * B₂, #(J w) = ∑ t ∈ Icc 1 (#A₁), #(C₂ * U t * B₂) := by
    simp_rw [J, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← card_filter]
    have hsub_t : C₂ * U t * B₂ ⊆ C₂ * A₂ * B₂ :=
      mul_subset_mul (mul_subset_mul Subset.rfl (filter_subset _ A₂)) Subset.rfl
    have hfil : (C₂ * A₂ * B₂).filter (fun w ↦ w ∈ C₂ * U t * B₂) = C₂ * U t * B₂ := by
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hw ↦ hsub_t hw
    rw [hfil]
  have hW_sub : W ⊆ (C₁ * A₁ * B₁) ×ˢ (C₂ * A₂ * B₂) := by
    intro p hp
    obtain ⟨cz, hcz, b, hb, rfl⟩ := mem_mul.mp hp
    obtain ⟨c, hc, z, hz, rfl⟩ := mem_mul.mp hcz
    obtain ⟨hc₁, hc₂⟩ := mem_product.mp hc
    obtain ⟨hz₁, hz₂⟩ := mem_product.mp (hZ hz)
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
    exact mem_product.mpr ⟨mul_mem_mul (mul_mem_mul hc₁ hz₁) hb₁,
      mul_mem_mul (mul_mem_mul hc₂ hz₂) hb₂⟩
  let F : G₂ → Finset G₁ := fun w ↦ (C₁ * A₁ * B₁).filter fun u ↦ (u, w) ∈ W
  have hW_eq : W = (C₂ * A₂ * B₂).biUnion fun w ↦
      (F w).map ⟨fun u ↦ (u, w), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨u, w⟩
    simp only [mem_biUnion, mem_map, mem_filter, F]
    constructor
    · intro hw
      obtain ⟨hu_mem, hw_mem⟩ := mem_product.mp (hW_sub hw)
      exact ⟨w, hw_mem, u, ⟨hu_mem, hw⟩, rfl⟩
    · rintro ⟨w', _, u', ⟨_, hw⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hw
  have hW_sum : #W = ∑ w ∈ C₂ * A₂ * B₂, #(F w) := by
    rw [hW_eq, card_biUnion]
    · refine sum_congr rfl fun w _ ↦ card_map _
    · intro w₁ _ w₂ _ hne s hs₁ hs₂ p hp
      obtain ⟨u₁, _, heq₁⟩ := mem_map.mp (hs₁ hp)
      obtain ⟨u₂, _, heq₂⟩ := mem_map.mp (hs₂ hp)
      exact (hne ((Prod.mk.inj (heq₁.trans heq₂.symm)).2)).elim
  have hF_ge : ∀ w ∈ C₂ * A₂ * B₂, μ₁ * (#(J w) : ℝ) ≤ (#(F w) : ℝ) := by
    intro w _
    obtain hJe | hJ_ne := (J w).eq_empty_or_nonempty
    · rw [hJe, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · let m : ℕ := (J w).max' hJ_ne
      have hm_mem : m ∈ J w := max'_mem (J w) hJ_ne
      obtain ⟨hm_Icc, hw_mem⟩ := mem_filter.mp hm_mem
      have hm_ge : 1 ≤ m := (mem_Icc.mp hm_Icc).1
      have hJ_sub : J w ⊆ Icc 1 m := by
        intro t ht
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ht).1).1, le_max' (J w) t ht⟩
      have hJ_le_m : #(J w) ≤ m := by
        calc
          #(J w) ≤ #(Icc 1 m) := card_le_card hJ_sub
          _ = m := by rw [Nat.card_Icc]; omega
      obtain ⟨cy, hcy, b₂, hb₂, hw_eq⟩ := mem_mul.mp hw_mem
      obtain ⟨c₂, hc₂, y, hyU, hcy_eq⟩ := mem_mul.mp hcy
      obtain ⟨_, hm_le_Sy⟩ := mem_filter.mp hyU
      have hJ_le_Sy : (#(J w) : ℝ) ≤ (#(S y) : ℝ) := by
        exact_mod_cast le_trans hJ_le_m hm_le_Sy
      have hCSB_sub : C₁ * S y * B₁ ⊆ F w := by
        intro u hu
        obtain ⟨cx, hcx, b₁, hb₁, rfl⟩ := mem_mul.mp hu
        obtain ⟨c₁, hc₁, x, hxS, rfl⟩ := mem_mul.mp hcx
        obtain ⟨hxA₁, hxyZ⟩ := mem_filter.mp hxS
        refine mem_filter.mpr ⟨mul_mem_mul (mul_mem_mul hc₁ hxA₁) hb₁, ?_⟩
        have hprod_eq :
            ((c₁, c₂) * (x, y) * (b₁, b₂) : G₁ × G₂) = (c₁ * x * b₁, w) := by
          rw [← hw_eq, ← hcy_eq]
          rfl
        rw [← hprod_eq]
        exact mul_mem_mul (mul_mem_mul (mem_product.mpr ⟨hc₁, hc₂⟩) hxyZ)
          (mem_product.mpr ⟨hb₁, hb₂⟩)
      calc
        μ₁ * (#(J w) : ℝ) ≤ μ₁ * (#(S y) : ℝ) := mul_le_mul_of_nonneg_left hJ_le_Sy hμ₁
        _ ≤ (#(C₁ * S y * B₁) : ℝ) := h₁ (filter_subset _ A₁)
        _ ≤ (#(F w) : ℝ) := Nat.cast_le.mpr (card_le_card hCSB_sub)
  calc
    (μ₁ * μ₂) * (#Z : ℝ)
      = μ₁ * (μ₂ * (∑ t ∈ Icc 1 (#A₁), (#(U t) : ℝ))) := by
        rw [← Nat.cast_sum, hU_sum]
        ring
    _ = μ₁ * ∑ t ∈ Icc 1 (#A₁), μ₂ * (#(U t) : ℝ) := by rw [mul_sum]
    _ ≤ μ₁ * ∑ t ∈ Icc 1 (#A₁), (#(C₂ * U t * B₂) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun t _ ↦ h₂ (filter_subset _ A₂)) hμ₁
    _ = μ₁ * ∑ w ∈ C₂ * A₂ * B₂, (#(J w) : ℝ) := by
        rw [← Nat.cast_sum, ← hJ_sum, Nat.cast_sum]
    _ = ∑ w ∈ C₂ * A₂ * B₂, μ₁ * (#(J w) : ℝ) := by rw [mul_sum]
    _ ≤ ∑ w ∈ C₂ * A₂ * B₂, (#(F w) : ℝ) := sum_le_sum hF_ge
    _ = (#W : ℝ) := by rw [← Nat.cast_sum, hW_sum]

end SumFormAndSupermult

/-! ### 3. Dyadic Tensor-Power Amplification and Ruzsa's Middle-Product Theorem -/

section RuzsaMiddle

@[to_additive]
private lemma prod_mul_prod {G₁ G₂ : Type*} [Mul G₁] [Mul G₂] [DecidableEq G₁] [DecidableEq G₂]
    (S₁ T₁ : Finset G₁) (S₂ T₂ : Finset G₂) :
    (S₁ ×ˢ S₂) * (T₁ ×ˢ T₂) = (S₁ * T₁) ×ˢ (S₂ * T₂) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_mul, mem_product]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, ⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨⟨s₁, hs₁, t₁, ht₁, rfl⟩, ⟨s₂, hs₂, t₂, ht₂, rfl⟩⟩
  · rintro ⟨⟨s₁, hs₁, t₁, ht₁, rfl⟩, ⟨s₂, hs₂, t₂, ht₂, rfl⟩⟩
    exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, (t₁, t₂), ⟨ht₁, ht₂⟩, rfl⟩

private lemma base_mul_sq_le_four_mul {G : Type*} [Group G] [DecidableEq G]
    {A B C : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hlow : ∀ ⦃X : Finset G⦄, X ⊆ A → μ * (#X : ℝ) ≤ (#(C * X * B) : ℝ)) :
    μ * (#A : ℝ) ^ 2 ≤ 4 * ((#(A * B) : ℝ) * (#(C * A) : ℝ)) := by
  let p : ℕ := #(A * B)
  let q : ℕ := #(C * A)
  have hp_pos : 0 < p := (hA.mul hB).card_pos
  have hq_pos : 0 < q := (hC.mul hA).card_pos
  let A₂ : Finset (Multiplicative (ℤ × ℤ)) := 1
  let fC : ℕ → Multiplicative (ℤ × ℤ) := fun i ↦ Multiplicative.ofAdd ((i : ℤ), (0 : ℤ))
  let fB : ℕ → Multiplicative (ℤ × ℤ) := fun j ↦ Multiplicative.ofAdd ((0 : ℤ), (j : ℤ))
  have hfC_inj : Function.Injective fC := fun _ _ h ↦
    Nat.cast_injective (Prod.mk.inj (Multiplicative.toAdd.injective h)).1
  have hfB_inj : Function.Injective fB := fun _ _ h ↦
    Nat.cast_injective (Prod.mk.inj (Multiplicative.toAdd.injective h)).2
  let C₂ : Finset (Multiplicative (ℤ × ℤ)) := (Finset.range p).image fC
  let B₂ : Finset (Multiplicative (ℤ × ℤ)) := (Finset.range q).image fB
  have hA₂_card : #A₂ = 1 := card_one
  have hCA₂_card : #(C₂ * A₂) = p := by
    rw [mul_one, card_image_of_injective _ hfC_inj, card_range]
  have hAB₂_card : #(A₂ * B₂) = q := by
    rw [one_mul, card_image_of_injective _ hfB_inj, card_range]
  have hCB₂_card : #(C₂ * B₂) = p * q := by
    have hprod_rng : p * q = #(Finset.range p ×ˢ Finset.range q) := by
      rw [card_product, card_range, card_range]
    rw [hprod_rng]
    refine (card_bij (fun (ij : ℕ × ℕ) _ ↦ Multiplicative.ofAdd ((ij.1 : ℤ), (ij.2 : ℤ)))
      (fun ij hij ↦ ?_) (fun ij₁ _ ij₂ _ heq ↦ ?_) (fun w hw ↦ ?_)).symm
    · obtain ⟨hi, hj⟩ := mem_product.mp hij
      have hmul_eq : fC ij.1 * fB ij.2 = Multiplicative.ofAdd ((ij.1 : ℤ), (ij.2 : ℤ)) := by
        dsimp [fC, fB]
        rw [← ofAdd_add]
        simp
      rw [← hmul_eq]
      exact mul_mem_mul (mem_image_of_mem fC hi) (mem_image_of_mem fB hj)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Multiplicative.toAdd.injective heq)
      ext
      · exact Nat.cast_injective h1
      · exact Nat.cast_injective h2
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      refine ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, ?_⟩
      dsimp [fC, fB]
      rw [← ofAdd_add]
      simp
  have hlow₂ : ∀ ⦃X₂ : Finset (Multiplicative (ℤ × ℤ))⦄, X₂ ⊆ A₂ →
      ((p * q : ℕ) : ℝ) * (#X₂ : ℝ) ≤ (#(C₂ * X₂ * B₂) : ℝ) := by
    intro X₂ hX₂
    have hX₂_sub : X₂ ⊆ {1} := hX₂
    rcases subset_singleton_iff.mp hX₂_sub with rfl | rfl
    · simp
    · change ((p * q : ℕ) : ℝ) * (#A₂ : ℝ) ≤ (#(C₂ * A₂ * B₂) : ℝ)
      rw [mul_one C₂, hCB₂_card, hA₂_card, Nat.cast_one, mul_one]
  have hA_prod_ne : (A ×ˢ A₂).Nonempty := hA.product Finset.one_nonempty
  obtain ⟨Z, hZ_sub, hZ_ne, hZ_upper⟩ :=
    exists_nonempty_card_mul_mul_le_add_sq hA_prod_ne (B ×ˢ B₂) (C ×ˢ C₂)
  have hZ_lower := mul_card_le_card_prod_triple_mul hμ hlow hlow₂ hZ_sub
  have hcard_CA : #((C ×ˢ C₂) * (A ×ˢ A₂)) = q * p := by
    rw [prod_mul_prod, card_product, hCA₂_card]
  have hcard_AB : #((A ×ˢ A₂) * (B ×ˢ B₂)) = p * q := by
    rw [prod_mul_prod, card_product, hAB₂_card]
  have hcard_AA : #(A ×ˢ A₂) = #A := by
    rw [card_product, hA₂_card, mul_one]
  rw [hcard_CA, hcard_AB, hcard_AA] at hZ_upper
  have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr hZ_ne.card_pos
  have hpq_pos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp_pos hq_pos)
  have hupper_real :
      (#((C ×ˢ C₂) * Z * (B ×ˢ B₂)) : ℝ) * (#A : ℝ) ^ 2 ≤
        4 * ((p * q : ℕ) : ℝ) ^ 2 * (#Z : ℝ) := by
    have hnat_eq : (q * p + p * q) ^ 2 = 4 * (p * q) ^ 2 := by ring
    rw [hnat_eq] at hZ_upper
    exact_mod_cast hZ_upper
  have hcomb :
      (μ * (#A : ℝ) ^ 2) * (((p * q : ℕ) : ℝ) * (#Z : ℝ)) ≤
        (4 * ((p * q : ℕ) : ℝ)) * (((p * q : ℕ) : ℝ) * (#Z : ℝ)) := by
    calc
      (μ * (#A : ℝ) ^ 2) * (((p * q : ℕ) : ℝ) * (#Z : ℝ))
        = ((μ * ((p * q : ℕ) : ℝ)) * (#Z : ℝ)) * (#A : ℝ) ^ 2 := by ring
      _ ≤ (#((C ×ˢ C₂) * Z * (B ×ˢ B₂)) : ℝ) * (#A : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hZ_lower (sq_nonneg _)
      _ ≤ 4 * ((p * q : ℕ) : ℝ) ^ 2 * (#Z : ℝ) := hupper_real
      _ = (4 * ((p * q : ℕ) : ℝ)) * (((p * q : ℕ) : ℝ) * (#Z : ℝ)) := by ring
  have hcancel := le_of_mul_le_mul_right hcomb (mul_pos hpq_pos hZ_pos)
  simpa [Nat.cast_mul, p, q] using hcancel

private lemma pow_two_pow_mul_le_four_mul_pow :
    ∀ (k : ℕ) {G : Type*} [Group G] [DecidableEq G] {A B C : Finset G},
      A.Nonempty → B.Nonempty → C.Nonempty →
      ∀ {μ : ℝ}, 0 ≤ μ →
        (∀ ⦃X : Finset G⦄, X ⊆ A → μ * (#X : ℝ) ≤ (#(C * X * B) : ℝ)) →
        (μ * (#A : ℝ) ^ 2) ^ (2 ^ k) ≤
          4 * ((#(A * B) : ℝ) * (#(C * A) : ℝ)) ^ (2 ^ k)
  | 0, _, _, _, _, _, _, hA, hB, hC, _, hμ, hlow => by
    simpa using base_mul_sq_le_four_mul hA hB hC hμ hlow
  | k + 1, _, _, _, A, B, C, hA, hB, hC, μ, hμ, hlow => by
    have hlow_sq : ∀ ⦃Z : Finset (_ × _)⦄, Z ⊆ A ×ˢ A →
        (μ ^ 2) * (#Z : ℝ) ≤ (#((C ×ˢ C) * Z * (B ×ˢ B)) : ℝ) := by
      intro Z hZ
      simpa [sq] using mul_card_le_card_prod_triple_mul hμ hlow hlow hZ
    have hstep := pow_two_pow_mul_le_four_mul_pow k (hA.product hA) (hB.product hB)
      (hC.product hC) (sq_nonneg μ) hlow_sq
    have hcard_AA : (#(A ×ˢ A) : ℝ) ^ 2 = ((#A : ℝ) ^ 2) ^ 2 := by
      rw [card_product, Nat.cast_mul]
      ring
    have hcard_AB : (#((A ×ˢ A) * (B ×ˢ B)) : ℝ) = (#(A * B) : ℝ) ^ 2 := by
      rw [prod_mul_prod, card_product, Nat.cast_mul]
      ring
    have hcard_CA : (#((C ×ˢ C) * (A ×ˢ A)) : ℝ) = (#(C * A) : ℝ) ^ 2 := by
      rw [prod_mul_prod, card_product, Nat.cast_mul]
      ring
    rw [hcard_AA, hcard_AB, hcard_CA] at hstep
    have hlhs : (μ ^ 2 * ((#A : ℝ) ^ 2) ^ 2) ^ (2 ^ k) = (μ * (#A : ℝ) ^ 2) ^ (2 ^ (k + 1)) := by
      rw [← mul_pow, ← pow_mul, ← pow_succ']
    have hrhs : ((#(A * B) : ℝ) ^ 2 * (#(C * A) : ℝ) ^ 2) ^ (2 ^ k) =
        ((#(A * B) : ℝ) * (#(C * A) : ℝ)) ^ (2 ^ (k + 1)) := by
      rw [← mul_pow, ← pow_mul, ← pow_succ']
    rwa [hlhs, hrhs] at hstep

/-- **Ruzsa's non-abelian middle-product inequality** (division-free natural-number form): for any
group `G`, any nonempty finite set `A ⊆ G`, and any finite sets `B, C ⊆ G`, there exists a nonempty
subset `X ⊆ A` such that `#(C * X * B) * #A ^ 2 ≤ #(A * B) * #(C * A) * #X`. -/
theorem exists_nonempty_card_mul_mul_mul_sq_le {G : Type*} [Group G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B C : Finset G) :
    ∃ X ⊆ A, X.Nonempty ∧ #(C * X * B) * #A ^ 2 ≤ #(A * B) * #(C * A) * #X := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · exact ⟨A, Subset.rfl, hA, by simp⟩
  obtain rfl | hC := C.eq_empty_or_nonempty
  · exact ⟨A, Subset.rfl, hA, by simp⟩
  by_contra! hcontra
  let a : ℝ := (#A : ℝ)
  let M : ℝ := (#(A * B) : ℝ) * (#(C * A) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr (hA.mul hB).card_pos)
    (Nat.cast_pos.mpr (hC.mul hA).card_pos)
  let μ : ℝ := (M + 1 / a) / a ^ 2
  have hμ_nonneg : 0 ≤ μ := by positivity
  have hμ_mul : μ * a ^ 2 = M + 1 / a := div_mul_cancel₀ (M + 1 / a) (pow_pos ha_pos 2).ne'
  have hlow : ∀ ⦃X : Finset G⦄, X ⊆ A → μ * (#X : ℝ) ≤ (#(C * X * B) : ℝ) := by
    intro X hXA
    obtain rfl | hX_ne := X.eq_empty_or_nonempty
    · simp
    · have hlt_nat : #(A * B) * #(C * A) * #X + 1 ≤ #(C * X * B) * #A ^ 2 :=
        Nat.succ_le_of_lt (hcontra X hXA hX_ne)
      have hlt_real : M * (#X : ℝ) + 1 ≤ (#(C * X * B) : ℝ) * a ^ 2 := by
        dsimp [M, a]
        exact_mod_cast hlt_nat
      have hX_le_a : (#X : ℝ) / a ≤ 1 := by
        rw [div_le_one ha_pos]
        exact Nat.cast_le.mpr (card_le_card hXA)
      have hmul_a2 : (μ * (#X : ℝ)) * a ^ 2 ≤ (#(C * X * B) : ℝ) * a ^ 2 := by
        calc
          (μ * (#X : ℝ)) * a ^ 2 = (μ * a ^ 2) * (#X : ℝ) := by ring
          _ = (M + 1 / a) * (#X : ℝ) := by rw [hμ_mul]
          _ = M * (#X : ℝ) + (#X : ℝ) / a := by ring
          _ ≤ M * (#X : ℝ) + 1 := by linarith
          _ ≤ (#(C * X * B) : ℝ) * a ^ 2 := hlt_real
      exact le_of_mul_le_mul_right hmul_a2 (pow_pos ha_pos 2)
  let r : ℝ := (M + 1 / a) / M
  have hr_gt_one : 1 < r := by
    dsimp [r]
    rw [lt_div_iff₀ hM_pos, one_mul]
    linarith [one_div_pos.mpr ha_pos]
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        1 + ((m + 1 : ℕ) : ℝ) * (r - 1)
          ≤ (1 + (m : ℝ) * (r - 1)) * (1 + (r - 1)) := by
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (r - 1))]
        _ ≤ r ^ m * r := by
            have hr1 : 1 + (r - 1) = r := by ring
            rw [hr1]
            exact mul_le_mul_of_nonneg_right ih (by linarith)
        _ = r ^ (m + 1) := (pow_succ r m).symm
  obtain ⟨n, hn_nat⟩ := exists_nat_gt (4 / (r - 1))
  have hr_sub_pos : 0 < r - 1 := by linarith
  have hn : 4 < r ^ n := by
    have hmul_gt : 4 < (n : ℝ) * (r - 1) := (div_lt_iff₀ hr_sub_pos).mp hn_nat
    linarith [hbern n]
  have hstep := pow_two_pow_mul_le_four_mul_pow n hA hB hC hμ_nonneg hlow
  change (μ * a ^ 2) ^ (2 ^ n) ≤ 4 * M ^ (2 ^ n) at hstep
  rw [hμ_mul] at hstep
  have hr_pow_le : r ^ (2 ^ n) ≤ 4 := by
    dsimp [r]
    rw [div_pow, div_le_iff₀ (pow_pos hM_pos (2 ^ n))]
    exact hstep
  have hn_le_two_pow : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hr_n_le : r ^ n ≤ r ^ (2 ^ n) := pow_le_pow_right₀ hr_gt_one.le hn_le_two_pow
  linarith

/-- **Ruzsa's middle-sum inequality** (division-free natural-number form): for any additive group
`G`, any nonempty finite set `A ⊆ G`, and any finite sets `B, C ⊆ G`, there exists a nonempty
subset `X ⊆ A` such that `#(C + X + B) * #A ^ 2 ≤ #(A + B) * #(C + A) * #X`. -/
theorem exists_nonempty_card_add_add_mul_sq_le {G : Type*} [AddGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B C : Finset G) :
    ∃ X ⊆ A, X.Nonempty ∧ #(C + X + B) * #A ^ 2 ≤ #(A + B) * #(C + A) * #X := by
  let e : G ↪ Multiplicative G := Multiplicative.ofAdd.toEmbedding
  let e_inv : Multiplicative G ↪ G := Multiplicative.toAdd.toEmbedding
  have hmap_add : ∀ S T : Finset G, (S.map e) * (T.map e) = (S + T).map e := by
    intro S T
    ext u
    simp only [mem_mul, mem_map, e, Equiv.toEmbedding_apply, mem_add]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨s + t, ⟨s, hs, t, ht, rfl⟩, ofAdd_add s t⟩
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd s, ⟨s, hs, rfl⟩,
        Multiplicative.ofAdd t, ⟨t, ht, rfl⟩, (ofAdd_add s t).symm⟩
  obtain ⟨X_mul, hX_sub, hX_ne, hbound⟩ :=
    exists_nonempty_card_mul_mul_mul_sq_le (hA.map (f := e)) (B.map e) (C.map e)
  let X : Finset G := X_mul.map e_inv
  have hX_map : X.map e = X_mul := by
    ext u
    simp [X, e, e_inv]
  have hXA : X ⊆ A := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨a, ha, hau⟩ := mem_map.mp (hX_sub hu)
    have heq : e_inv u = a := by
      rw [← hau]
      rfl
    rwa [heq]
  have hX_nonempty : X.Nonempty := ⟨e_inv hX_ne.choose, mem_map_of_mem e_inv hX_ne.choose_spec⟩
  refine ⟨X, hXA, hX_nonempty, ?_⟩
  rw [← hX_map, hmap_add C X, hmap_add (C + X) B, hmap_add A B, hmap_add C A,
    card_map, card_map, card_map, card_map, card_map] at hbound
  exact hbound

attribute [to_additive existing exists_nonempty_card_add_add_mul_sq_le]
  exists_nonempty_card_mul_mul_mul_sq_le

/-- **Ruzsa's non-abelian middle-product theorem**: if `A` is nonempty, `#(A * B) ≤ α₁ * #A`, and
`#(C * A) ≤ α₂ * #A`, then there exists a nonempty `X ⊆ A` such that
`#(C * X * B) ≤ α₁ * α₂ * #X`. -/
@[to_additive
  /-- **Ruzsa's middle-sum theorem**: if `A` is nonempty, `#(A + B) ≤ α₁ * #A`, and
  `#(C + A) ≤ α₂ * #A`, then there exists a nonempty `X ⊆ A` such that
  `#(C + X + B) ≤ α₁ * α₂ * #X`. -/]
theorem exists_nonempty_card_mul_mul_le_of_le {G : Type*} [Group G] [DecidableEq G]
    {A B C : Finset G} {α₁ α₂ : ℝ} (hA : A.Nonempty)
    (hAB : (#(A * B) : ℝ) ≤ α₁ * (#A : ℝ)) (hCA : (#(C * A) : ℝ) ≤ α₂ * (#A : ℝ)) :
    ∃ X ⊆ A, X.Nonempty ∧ (#(C * X * B) : ℝ) ≤ α₁ * α₂ * (#X : ℝ) := by
  obtain ⟨X, hXA, hX_ne, hnat⟩ := exists_nonempty_card_mul_mul_mul_sq_le hA B C
  refine ⟨X, hXA, hX_ne, ?_⟩
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hα₁_nonneg : 0 ≤ α₁ :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hAB) hA_pos
  have hreal : (#(C * X * B) : ℝ) * (#A : ℝ) ^ 2 ≤
      (#(A * B) : ℝ) * (#(C * A) : ℝ) * (#X : ℝ) := by
    exact_mod_cast hnat
  have hmul : (#(C * X * B) : ℝ) * (#A : ℝ) ^ 2 ≤ (α₁ * α₂ * (#X : ℝ)) * (#A : ℝ) ^ 2 := by
    calc
      (#(C * X * B) : ℝ) * (#A : ℝ) ^ 2
        ≤ (#(A * B) : ℝ) * (#(C * A) : ℝ) * (#X : ℝ) := hreal
      _ ≤ (α₁ * (#A : ℝ)) * (α₂ * (#A : ℝ)) * (#X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hAB hCA (Nat.cast_nonneg _) (mul_nonneg hα₁_nonneg (Nat.cast_nonneg _)))
            (Nat.cast_nonneg _)
      _ = (α₁ * α₂ * (#X : ℝ)) * (#A : ℝ) ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul (pow_pos hA_pos 2)

end RuzsaMiddle

end Finset

end PaperLib
