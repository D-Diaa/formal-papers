module

public import PaperLib.SetTheory.Cardinal.EndExtensionTree

import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Nat
import Mathlib.Order.SuccPred.Limit
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Aronszajn Trees and ZFC Constructions of $\mathbb{Z}$- and $\mathbb{N}$-Valued Aronszajn Trees

Develops (under standard Lean axioms) the theory of Aronszajn trees (`Order.IsAronszajnTree`) and
constructs Aronszajn subtrees of `EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ` and
`EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ` consisting of finite-to-one transfinite
sequences:

1. **Definition, API, and witnesses (`Order.IsAronszajnTree`)**:
   An Aronszajn tree is an $\omega_1$-tree whose countable ordinal levels are all countable and
   whose chains are all countable. We provide the characterization lemmas, projection accessors,
   cardinality `#T = ℵ₁`, the Suslin criterion (`isSuslinTree_of_countable_antichain`),
   transfer across order isomorphisms (`OrderIso.isAronszajnTree_iff`), and negative witnesses
   (`ω₁`, `ULift ℕ`, and the full ambient tree `EndExtensionTree (Cardinal.aleph 1).ord.ToType ℕ`).
2. **ZFC construction of a finite-to-one `ℤ`-valued Aronszajn tree**:
   By transfinite recursion (`SuccOrder.limitRecOn`) along `(Cardinal.aleph 1).ord.ToType`, we
   construct countable nonempty levels `L α` of finite-to-one sequences closed under all
   restrictions, one-step extensions `s.snoc z`, and finite-avoidance extensions on intervals
   `[γ, α)`. Using countable cofinal `ω`-sequences at limit ordinals and diagonalization against
   `Finset ℤ ∪ [-k, k]`, the resulting subtree `Order.aronszajnIntSubtree` is an Aronszajn tree
   closed under restrictions and `snoc` with finite preimages.
3. **Transport to `ℕ`-valued Aronszajn trees and existence**:
   Transporting `Order.aronszajnIntSubtree` along `Equiv.intEquivNat` yields the canonical
   `ℕ`-valued Aronszajn subtree `Order.aronszajnNatSubtree` and establishes the universe-polymorphic
   ZFC existence theorem `Order.exists_aronszajnTree`.

## Main declarations

- **Aronszajn trees**: `Order.IsAronszajnTree`, `Order.isAronszajnTree_def`,
  `Order.isAronszajnTree_iff`, `Order.isAronszajnTree_of_isOmega1Tree`,
  `Order.IsAronszajnTree.isOmega1Tree`, `Order.IsAronszajnTree.isSetTheoreticTree`,
  `Order.IsAronszajnTree.countable_treeLevel`, `Order.IsAronszajnTree.countable_of_isTreeChain`,
  `Order.IsAronszajnTree.treeHeight_lt_omega_one`, `Order.IsAronszajnTree.uncountable`,
  `Order.IsAronszajnTree.mk_eq_aleph_one`,
  `Order.IsAronszajnTree.isSuslinTree_of_countable_antichain`, `OrderIso.isAronszajnTree_iff`.
- **Negative witnesses**: `Order.not_isAronszajnTree_omega1`,
  `Order.not_isAronszajnTree_ulift_nat`, `Order.not_isAronszajnTree_endExtensionTree_nat`.
- **`ℤ`-valued Aronszajn subtree**: `Order.aronszajnIntSubtree`,
  `Order.isAronszajnTree_aronszajnIntSubtree`, `Order.finite_preimage_aronszajnIntSubtree`,
  `Order.snoc_mem_aronszajnIntSubtree`, `Order.restrict_mem_aronszajnIntSubtree`,
  `Order.empty_mem_aronszajnIntSubtree`, `Order.exists_extend_aronszajnIntSubtree`.
- **`ℕ`-valued Aronszajn subtree & existence**: `Order.aronszajnNatSubtree`,
  `Order.isAronszajnTree_aronszajnNatSubtree`, `Order.finite_preimage_aronszajnNatSubtree`,
  `Order.snoc_mem_aronszajnNatSubtree`, `Order.restrict_mem_aronszajnNatSubtree`,
  `Order.empty_mem_aronszajnNatSubtree`, `Order.exists_extend_aronszajnNatSubtree`,
  `Order.exists_aronszajnTree`.
-/

public section

universe u v

open Cardinal Ordinal

namespace Order

/-! ### 1. Aronszajn Trees: Definition, Basic API, Transfer, and Negative Witnesses -/

/-- A partial order `T` is an **Aronszajn tree** if it is an $\omega_1$-tree whose levels below
`ω₁` are all countable and in which every chain is countable. -/
def IsAronszajnTree (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : IsOmega1Tree T,
    (∀ α < ω₁, (treeLevel h.isSetTheoreticTree α).Countable) ∧
      (∀ C : Set T, IsTreeChain C → C.Countable)

/-- Definitional unfolding of `Order.IsAronszajnTree`. -/
theorem isAronszajnTree_def (T : Type u) [PartialOrder T] :
    IsAronszajnTree T =
      (∃ h : IsOmega1Tree T,
        (∀ α < ω₁, (treeLevel h.isSetTheoreticTree α).Countable) ∧
          (∀ C : Set T, IsTreeChain C → C.Countable)) := by
  rfl

section AronszajnDefinition

variable {T : Type u} [PartialOrder T]

/-- Characterization of `Order.IsAronszajnTree`. -/
@[simp, grind =]
theorem isAronszajnTree_iff :
    IsAronszajnTree T ↔
      ∃ h : IsOmega1Tree T,
        (∀ α < ω₁, (treeLevel h.isSetTheoreticTree α).Countable) ∧
          (∀ C : Set T, IsTreeChain C → C.Countable) := Iff.rfl

/-- Constructor for `Order.IsAronszajnTree` from an `Order.IsOmega1Tree` witness. -/
theorem isAronszajnTree_of_isOmega1Tree (h : IsOmega1Tree T)
    (hlev : ∀ α < ω₁, (treeLevel h.isSetTheoreticTree α).Countable)
    (hchain : ∀ C : Set T, IsTreeChain C → C.Countable) : IsAronszajnTree T :=
  ⟨h, hlev, hchain⟩

/-- An Aronszajn tree is an $\omega_1$-tree. -/
theorem IsAronszajnTree.isOmega1Tree (h : IsAronszajnTree T) : IsOmega1Tree T := h.1

/-- An Aronszajn tree is a set-theoretic tree. -/
theorem IsAronszajnTree.isSetTheoreticTree (h : IsAronszajnTree T) : IsSetTheoreticTree T :=
  h.1.isSetTheoreticTree

/-- Every countable ordinal level `α < ω₁` of an Aronszajn tree is countable. -/
theorem IsAronszajnTree.countable_treeLevel (h : IsAronszajnTree T) {α : Ordinal.{u}}
    (hα : α < ω₁) : (treeLevel h.isSetTheoreticTree α).Countable := h.2.1 α hα

/-- Every chain in an Aronszajn tree is countable. -/
theorem IsAronszajnTree.countable_of_isTreeChain (h : IsAronszajnTree T) {C : Set T}
    (hC : IsTreeChain C) : C.Countable := h.2.2 C hC

/-- Every node in an Aronszajn tree has height strictly below `ω₁`. -/
theorem IsAronszajnTree.treeHeight_lt_omega_one (h : IsAronszajnTree T) (t : T) :
    treeHeight h.isSetTheoreticTree t < ω₁ := h.isOmega1Tree.treeHeight_lt_omega_one t

/-- Every Aronszajn tree is uncountable. -/
theorem IsAronszajnTree.uncountable (h : IsAronszajnTree T) : Uncountable T :=
  h.isOmega1Tree.uncountable

/-- Every Aronszajn tree has cardinality exactly `ℵ₁`. -/
theorem IsAronszajnTree.mk_eq_aleph_one (h : IsAronszajnTree T) : #T = Cardinal.aleph 1 :=
  h.isOmega1Tree.mk_eq_aleph_one h.2.1

/-- An Aronszajn tree whose antichains are all countable is a Suslin tree. -/
theorem IsAronszajnTree.isSuslinTree_of_countable_antichain (h : IsAronszajnTree T)
    (hanti : ∀ A : Set T, IsTreeAntichain A → A.Countable) : IsSuslinTree T :=
  h.isOmega1Tree.isSuslinTree_of_countable h.2.2 hanti

end AronszajnDefinition

end Order

namespace OrderIso

open Order

private lemma isAronszajnTree_forward {S : Type u} {T : Type v} [PartialOrder S] [PartialOrder T]
    (e : S ≃o T) (hS : IsAronszajnTree S) : IsAronszajnTree T := by
  have hST_S : IsSetTheoreticTree S := hS.isSetTheoreticTree
  have hST_T : IsSetTheoreticTree T := (isSetTheoreticTree_iff_of_orderIso e).mp hST_S
  have hht_lift : ∀ s : S,
      Ordinal.lift.{v, u} (treeHeight hST_S s) = Ordinal.lift.{u, v} (treeHeight hST_T (e s)) :=
    fun s ↦ by
      rw [treeHeight_eq_type, treeHeight_eq_type]
      have hws : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hST_S s
      have hwt : IsWellOrder (Set.Iio (e s)) (fun x y ↦ x.1 < y.1) := hST_T (e s)
      let f : @RelIso (Set.Iio s) (Set.Iio (e s))
          (fun x y ↦ x.1 < y.1) (fun x y ↦ x.1 < y.1) :=
        { toFun := fun x ↦ ⟨e x.1, e.lt_iff_lt.mpr x.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, by simpa using e.symm.lt_iff_lt.mpr y.2⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
          map_rel_iff' := fun {a b} ↦ e.lt_iff_lt }
      exact (@Ordinal.lift_type_eq.{u, v, 0} (Set.Iio s) (Set.Iio (e s)) _ _ hws hwt).mpr ⟨f⟩
  have hω_eq : Ordinal.lift.{v, u} (ω₁ : Ordinal.{u}) = Ordinal.lift.{u, v} (ω₁ : Ordinal.{v}) := by
    rw [Ordinal.lift_omega, Ordinal.lift_omega]; simp
  have hlev_img : ∀ α < (ω₁ : Ordinal.{v}), ∃ β < (ω₁ : Ordinal.{u}),
      treeLevel hST_T α = e '' treeLevel hST_S β := by
    intro α hα
    have hα_lt : Ordinal.lift.{u, v} α < Ordinal.lift.{v, u} (ω₁ : Ordinal.{u}) := by
      rw [hω_eq]; exact Ordinal.lift_lt.mpr hα
    obtain ⟨β, hβ, hβα⟩ := Ordinal.lt_lift_iff.mp hα_lt
    refine ⟨β, hβ, ?_⟩
    ext t
    simp only [mem_treeLevel_iff, Set.mem_image]
    constructor
    · intro ht
      refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
      have hEq : Ordinal.lift.{v, u} (treeHeight hST_S (e.symm t)) = Ordinal.lift.{v, u} β := by
        rw [hht_lift (e.symm t), e.apply_symm_apply t, ht, hβα]
      exact Ordinal.lift_inj.mp hEq
    · rintro ⟨s, hs, rfl⟩
      have hEq : Ordinal.lift.{u, v} (treeHeight hST_T (e s)) = Ordinal.lift.{u, v} α := by
        rw [← hht_lift s, hs, hβα]
      exact Ordinal.lift_inj.mp hEq
  have hOm1 : IsOmega1Tree T := by
    refine isOmega1Tree_iff.mpr ⟨hST_T, fun α hα ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_⟩
    · obtain ⟨β, hβ, hEq⟩ := hlev_img α hα
      rw [hEq]
      exact (hS.isOmega1Tree.isKappaTree.treeLevel_nonempty
        (by simpa [Cardinal.ord_aleph] using hβ)).image e
    · have hlt : Ordinal.lift.{u, v} (treeHeight hST_T t) <
          Ordinal.lift.{u, v} (ω₁ : Ordinal.{v}) := by
        rw [← hω_eq, ← e.apply_symm_apply t, ← hht_lift (e.symm t)]
        exact Ordinal.lift_lt.mpr (hS.treeHeight_lt_omega_one (e.symm t))
      exact (Ordinal.lift_lt.mp hlt).ne (mem_treeLevel_iff.mp ht)
  refine isAronszajnTree_of_isOmega1Tree hOm1 (fun α hα ↦ ?_) (fun C hC ↦ ?_)
  · obtain ⟨β, hβ, hEq⟩ := hlev_img α hα
    rw [hEq]
    exact (hS.countable_treeLevel hβ).image e
  · have hC' : IsTreeChain (e.symm '' C) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun hEq ↦ hne (congrArg e.symm hEq)
      exact (isTreeChain_iff.mp hC hx hy hxy).imp
        (fun h ↦ e.symm.le_iff_le.mpr h) (fun h ↦ e.symm.le_iff_le.mpr h)
    have hcnt : (e.symm '' C).Countable := hS.countable_of_isTreeChain hC'
    have himg : e '' (e.symm '' C) = C := by
      rw [Set.image_image]; simp [e.apply_symm_apply]
    exact himg ▸ hcnt.image e

/-- Order-isomorphic partial orders are simultaneously Aronszajn trees (across arbitrary
universes). -/
theorem isAronszajnTree_iff {S : Type u} {T : Type v} [PartialOrder S] [PartialOrder T]
    (e : S ≃o T) : IsAronszajnTree S ↔ IsAronszajnTree T :=
  ⟨isAronszajnTree_forward e, isAronszajnTree_forward e.symm⟩

end OrderIso

namespace Order

section NegativeWitnesses

/-- `(Cardinal.aleph 1).ord.ToType` is not an Aronszajn tree (it is an uncountable chain). -/
theorem not_isAronszajnTree_omega1 : ¬ IsAronszajnTree (Cardinal.aleph.{u} 1).ord.ToType := by
  intro h
  have hchain : IsTreeChain (Set.univ : Set (Cardinal.aleph.{u} 1).ord.ToType) :=
    fun x _ y _ _ ↦ le_total x y
  exact (not_countable_iff.mpr h.uncountable)
    (Set.countable_univ_iff.mp (h.countable_of_isTreeChain hchain))

/-- `ULift ℕ` is not an Aronszajn tree (it is countable, hence not an $\omega_1$-tree). -/
theorem not_isAronszajnTree_ulift_nat : ¬ IsAronszajnTree (ULift.{u} ℕ) :=
  fun h ↦ not_isOmega1Tree_ulift_nat h.isOmega1Tree

/-- The full ambient tree `EndExtensionTree (Cardinal.aleph 1).ord.ToType ℕ` is not an Aronszajn
tree (the constant-`0` branch forms an uncountable chain). -/
theorem not_isAronszajnTree_endExtensionTree_nat :
    ¬ IsAronszajnTree (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) := by
  intro h
  let f : (Cardinal.aleph.{u} 1).ord.ToType →
      EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ :=
    fun x ↦ ⟨x, fun _ ↦ 0⟩
  have hf_inj : Function.Injective f := fun _ _ hEq ↦ congrArg EndExtensionTree.len hEq
  have hchain : IsTreeChain (Set.range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    rcases le_total x y with hle | hle
    · exact .inl ⟨hle, fun _ _ ↦ rfl⟩
    · exact .inr ⟨hle, fun _ _ ↦ rfl⟩
  have hcnt : (Set.range f).Countable := h.countable_of_isTreeChain hchain
  have _ : Countable (Set.range f) := hcnt.to_subtype
  have hdom : Countable (Cardinal.aleph.{u} 1).ord.ToType :=
    Function.Injective.countable (f := Set.rangeFactorization f)
      (fun _ _ hEq ↦ hf_inj (congrArg Subtype.val hEq))
  exact (not_countable_iff.mpr isOmega1Tree_aleph_one_ord_toType.uncountable) hdom

end NegativeWitnesses

/-! ### 2. ZFC Construction of a Finite-to-One `ℤ`-Valued Aronszajn Subtree -/

private abbrev Omega1Idx : Type u := (Cardinal.aleph.{u} 1).ord.ToType

private lemma countable_Iio_omega1Idx (α : Omega1Idx.{u}) : Countable (Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have htype : (Ordinal.type (α := Set.Iio α) LT.lt).card = #(Set.Iio α) :=
    Ordinal.card_type (α := Set.Iio α) LT.lt
  rw [Ordinal.type_Iio_lt α] at htype
  rw [← htype]
  have hlt : (Ordinal.typein (α := Omega1Idx.{u}) LT.lt α).card < Cardinal.aleph.{u} 1 :=
    Cardinal.lt_ord.mp (Ordinal.typein_lt_self α)
  exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hlt)

private lemma noMaxOrder_omega1Idx : NoMaxOrder Omega1Idx.{u} :=
  Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

private lemma exists_cofinal_seq_below {lam : Omega1Idx.{u}} (hlim : IsSuccLimit lam)
    (γ : Omega1Idx.{u}) (hγ : γ < lam) :
    ∃ β : ℕ → Omega1Idx.{u}, β 0 = γ ∧ StrictMono β ∧ (∀ n : ℕ, β n < lam) ∧
      (∀ δ : Omega1Idx.{u}, δ < lam → ∃ n : ℕ, δ < β n) := by
  have : Countable (Set.Iio lam) := countable_Iio_omega1Idx lam
  have : Nonempty (Set.Iio lam) := ⟨⟨γ, hγ⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio lam)
  let β : ℕ → Omega1Idx.{u} := Nat.rec γ fun n prev ↦ max (Order.succ prev) (e n).1
  have hlt : ∀ n : ℕ, β n < lam := by
    intro n
    induction n with
    | zero => exact hγ
    | succ n ih => exact max_lt (hlim.succ_lt ih) (e n).2
  have hmono : StrictMono β := by
    have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
    exact strictMono_nat_of_lt_succ fun n ↦ (Order.lt_succ (β n)).trans_le (le_max_left _ _)
  refine ⟨β, rfl, hmono, hlt, fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨δ, hδ⟩
  have hle : δ ≤ β (n + 1) := by
    change δ ≤ max (Order.succ (β n)) (e n).1
    exact (congrArg Subtype.val hn).symm.le.trans (le_max_right _ _)
  exact ⟨n + 2, hle.trans_lt (hmono (Nat.lt_succ_self (n + 1)))⟩

private noncomputable def omega1Zero : Omega1Idx.{u} :=
  Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact Cardinal.aleph_pos 1)⟩

private lemma omega1Zero_le (α : Omega1Idx.{u}) : omega1Zero.{u} ≤ α := by
  change Ordinal.ToType.mk ⟨0, _⟩ ≤ α
  rw [← (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).apply_symm_apply α,
    (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).le_iff_le]
  exact Subtype.mk_le_mk.mpr _root_.zero_le

private noncomputable def emptyIntTree : EndExtensionTree Omega1Idx.{u} ℤ :=
  ⟨omega1Zero.{u}, fun i ↦ (not_lt_of_ge (omega1Zero_le i.1) i.2).elim⟩

private lemma emptyIntTree_len_le (α : Omega1Idx.{u}) : emptyIntTree.{u}.len ≤ α :=
  omega1Zero_le α

private lemma isMin_emptyIntTree_len : IsMin (emptyIntTree.{u}.len) :=
  fun _ _ ↦ emptyIntTree_len_le _

private def GoodPrefix (lam : Omega1Idx.{u})
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ)) : Prop :=
  (∀ (δ : Omega1Idx.{u}) (hδ : δ < lam), (prev δ hδ).Nonempty ∧ (prev δ hδ).Countable) ∧
  (∀ (δ : Omega1Idx.{u}) (hδ : δ < lam) (s : EndExtensionTree Omega1Idx.{u} ℤ),
    s ∈ prev δ hδ → s.len = δ) ∧
  (∀ (δ : Omega1Idx.{u}) (hδ : δ < lam) (s : EndExtensionTree Omega1Idx.{u} ℤ),
    s ∈ prev δ hδ → ∀ z : ℤ, {i : Set.Iio s.len | s.val i = z}.Finite) ∧
  (∀ (δ₁ δ₂ : Omega1Idx.{u}) (hδ₂ : δ₂ < lam) (h₁₂ : δ₁ ≤ δ₂)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (_hs : s ∈ prev δ₂ hδ₂) (hlen : δ₁ ≤ s.len),
    s.restrict δ₁ hlen ∈ prev δ₁ (h₁₂.trans_lt hδ₂)) ∧
  (∀ (δ₁ δ₂ : Omega1Idx.{u}) (hδ₂ : δ₂ < lam) (h₁₂ : δ₁ < δ₂)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (_hs : s ∈ prev δ₁ (h₁₂.trans hδ₂)) (F : Finset ℤ),
    ∃ t ∈ prev δ₂ hδ₂, s ≤ t ∧
      ∀ (i : Omega1Idx.{u}) (_hi1 : δ₁ ≤ i) (hi2 : i < t.len), t.val ⟨i, hi2⟩ ∉ F)

private noncomputable def limitApproxSeq (lam : Omega1Idx.{u})
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ))
    (hgood : GoodPrefix lam prev) (γ : Omega1Idx.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (hs : s ∈ prev γ hγ) (F : Finset ℤ)
    (β : ℕ → Omega1Idx.{u}) (hβ0 : β 0 = γ) (hβ_mono : StrictMono β)
    (hβ_lt : ∀ n : ℕ, β n < lam) :
    ∀ n : ℕ, {x : EndExtensionTree Omega1Idx.{u} ℤ // x ∈ prev (β n) (hβ_lt n)}
  | 0 => ⟨s, hβ0 ▸ hs⟩
  | n + 1 =>
    let un := limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt n
    let hEx := hgood.2.2.2.2 (β n) (β (n + 1)) (hβ_lt (n + 1))
      (hβ_mono (Nat.lt_succ_self n)) un.1 un.2 (F ∪ Finset.Icc (-(n : ℤ)) n)
    ⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩

private lemma limitApproxSeq_mono (lam : Omega1Idx.{u})
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ))
    (hgood : GoodPrefix lam prev) (γ : Omega1Idx.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (hs : s ∈ prev γ hγ) (F : Finset ℤ)
    (β : ℕ → Omega1Idx.{u}) (hβ0 : β 0 = γ) (hβ_mono : StrictMono β)
    (hβ_lt : ∀ n : ℕ, β n < lam) :
    Monotone (fun n ↦ (limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt n).1) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  let un := limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt n
  let hEx := hgood.2.2.2.2 (β n) (β (n + 1)) (hβ_lt (n + 1))
    (hβ_mono (Nat.lt_succ_self n)) un.1 un.2 (F ∪ Finset.Icc (-(n : ℤ)) n)
  exact (Classical.choose_spec hEx).2.1

private lemma limitApproxSeq_avoids (lam : Omega1Idx.{u})
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ))
    (hgood : GoodPrefix lam prev) (γ : Omega1Idx.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (hs : s ∈ prev γ hγ) (F : Finset ℤ)
    (β : ℕ → Omega1Idx.{u}) (hβ0 : β 0 = γ) (hβ_mono : StrictMono β)
    (hβ_lt : ∀ n : ℕ, β n < lam) (n : ℕ) {i : Omega1Idx.{u}}
    (hi1 : β n ≤ i)
    (hi2 : i < (limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt (n + 1)).1.len) :
    (limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt (n + 1)).1.val ⟨i, hi2⟩ ∉
      F ∪ Finset.Icc (-(n : ℤ)) n := by
  let un := limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt n
  let hEx := hgood.2.2.2.2 (β n) (β (n + 1)) (hβ_lt (n + 1))
    (hβ_mono (Nat.lt_succ_self n)) un.1 un.2 (F ∪ Finset.Icc (-(n : ℤ)) n)
  exact (Classical.choose_spec hEx).2.2 i hi1 hi2

private noncomputable def limitBranch (lam : Omega1Idx.{u}) (hlim : IsSuccLimit lam)
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ))
    (hgood : GoodPrefix lam prev) (γ : Omega1Idx.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (hs : s ∈ prev γ hγ) (F : Finset ℤ) :
    EndExtensionTree Omega1Idx.{u} ℤ :=
  let hseq := exists_cofinal_seq_below hlim γ hγ
  let β := hseq.choose
  have hβ0 : β 0 = γ := hseq.choose_spec.1
  have hβ_mono : StrictMono β := hseq.choose_spec.2.1
  have hβ_lt : ∀ n : ℕ, β n < lam := hseq.choose_spec.2.2.1
  have hcof : ∀ δ : Omega1Idx.{u}, δ < lam → ∃ n : ℕ, δ < β n := hseq.choose_spec.2.2.2
  let u := limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt
  have hlen : ∀ j : Set.Iio lam, j.1 < (u (Classical.choose (hcof j.1 j.2))).1.len := fun j ↦ by
    rw [hgood.2.1 _ _ (u _).1 (u _).2]
    exact Classical.choose_spec (hcof j.1 j.2)
  EndExtensionTree.branchUnion lam (fun j ↦ (u (Classical.choose (hcof j.1 j.2))).1) hlen

private lemma limitBranch_len (lam : Omega1Idx.{u}) (hlim : IsSuccLimit lam)
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ))
    (hgood : GoodPrefix lam prev) (γ : Omega1Idx.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (hs : s ∈ prev γ hγ) (F : Finset ℤ) :
    (limitBranch lam hlim prev hgood γ hγ s hs F).len = lam := rfl

private lemma limitBranch_props (lam : Omega1Idx.{u}) (hlim : IsSuccLimit lam)
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ))
    (hgood : GoodPrefix lam prev) (γ : Omega1Idx.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1Idx.{u} ℤ) (hs : s ∈ prev γ hγ) (F : Finset ℤ) :
    let b := limitBranch lam hlim prev hgood γ hγ s hs F
    s ≤ b ∧
    (∀ z : ℤ, {i : Set.Iio b.len | b.val i = z}.Finite) ∧
    (∀ (δ : Omega1Idx.{u}) (hδ : δ < lam) (hlen : δ ≤ b.len),
      b.restrict δ hlen ∈ prev δ hδ) ∧
    (∀ (i : Omega1Idx.{u}) (_hi1 : γ ≤ i) (hi2 : i < b.len), b.val ⟨i, hi2⟩ ∉ F) := by
  classical
  dsimp only
  let hseq := exists_cofinal_seq_below hlim γ hγ
  let β := hseq.choose
  have hβ0 : β 0 = γ := hseq.choose_spec.1
  have hβ_mono : StrictMono β := hseq.choose_spec.2.1
  have hβ_lt : ∀ n : ℕ, β n < lam := hseq.choose_spec.2.2.1
  have hcof : ∀ δ : Omega1Idx.{u}, δ < lam → ∃ n : ℕ, δ < β n := hseq.choose_spec.2.2.2
  let u := limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt
  have hu_len : ∀ n : ℕ, (u n).1.len = β n := fun n ↦ hgood.2.1 _ _ (u n).1 (u n).2
  have hu_mono : Monotone (fun n ↦ (u n).1) :=
    limitApproxSeq_mono lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt
  have hlen : ∀ j : Set.Iio lam, j.1 < (u (Classical.choose (hcof j.1 j.2))).1.len := fun j ↦ by
    rw [hu_len]; exact Classical.choose_spec (hcof j.1 j.2)
  let b := EndExtensionTree.branchUnion lam (fun j ↦ (u (Classical.choose (hcof j.1 j.2))).1) hlen
  have hu_le : ∀ n : ℕ, (u n).1 ≤ b := fun n ↦ by
    have hle_n : (u n).1.len ≤ lam := by rw [hu_len]; exact (hβ_lt n).le
    refine ⟨hle_n, fun i hi ↦ ?_⟩
    let j : Set.Iio lam := ⟨i, hi.trans_le hle_n⟩
    change (u n).1.val ⟨i, hi⟩ = (u (Classical.choose (hcof j.1 j.2))).1.val ⟨i, hlen j⟩
    rcases le_total n (Classical.choose (hcof j.1 j.2)) with hle | hle
    · exact EndExtensionTree.val_eq_of_le (hu_mono hle) hi
    · exact (EndExtensionTree.val_eq_of_le (hu_mono hle) (hlen j)).symm
  have hs_le : s ≤ b := by simpa [u, limitApproxSeq] using hu_le 0
  have hstep_find : ∀ (i : Omega1Idx.{u}) (hi1 : γ ≤ i) (hi2 : i < lam),
      ∃ n : ℕ, ∃ (hin1 : i < β (n + 1)), β n ≤ i ∧
        b.val ⟨i, hi2⟩ = (u (n + 1)).1.val ⟨i, (hu_len (n + 1)).symm ▸ hin1⟩ := by
    intro i hi1 hi2
    let m := Nat.find (hcof i hi2)
    have hm_lt : i < β m := Nat.find_spec (hcof i hi2)
    have hm_ne : m ≠ 0 := fun hm0 ↦ by
      rw [hm0, hβ0] at hm_lt
      exact (hi1.trans_lt hm_lt).false
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hlt_n_m : n < m := by rw [hn]; exact Nat.lt_succ_self n
    have hnot : ¬ (i < β n) := Nat.find_min (hcof i hi2) hlt_n_m
    have hbn_le : β n ≤ i := not_lt.mp hnot
    have hin1 : i < β (n + 1) := by
      have hm_eq : m = n + 1 := hn.trans (Nat.succ_eq_add_one n)
      rwa [← hm_eq]
    have hlt_succ : i < (u (n + 1)).1.len := by rw [hu_len]; exact hin1
    refine ⟨n, hin1, hbn_le, ?_⟩
    exact (EndExtensionTree.val_eq_of_le (hu_le (n + 1)) hlt_succ).symm
  refine ⟨hs_le, ?_, ?_, ?_⟩
  · intro z
    let k : ℕ := z.natAbs
    have hzk : z ∈ Finset.Icc (-(k : ℤ)) k := by
      simp only [Finset.mem_Icc, k]
      omega
    have hsub : {i : Set.Iio b.len | b.val i = z} ⊆
        (fun j : Set.Iio (u k).1.len ↦
          ⟨j.1, j.2.trans_le (EndExtensionTree.len_le_of_le (hu_le k))⟩) ''
          {j : Set.Iio (u k).1.len | (u k).1.val j = z} := by
      rintro ⟨i, hi⟩ hval
      have hilam : i < lam := hi
      by_cases hik : i < β k
      · have hik' : i < (u k).1.len := by rw [hu_len]; exact hik
        refine ⟨⟨i, hik'⟩, ?_, rfl⟩
        change (u k).1.val ⟨i, hik'⟩ = z
        rw [EndExtensionTree.val_eq_of_le (hu_le k) hik']
        exact hval
      · exfalso
        have hki : β k ≤ i := not_lt.mp hik
        have hγi : γ ≤ i := (hβ0 ▸ hβ_mono.monotone (Nat.zero_le k)).trans hki
        obtain ⟨n, hin1, hbn, hb_eq⟩ := hstep_find i hγi hilam
        have hkn : k ≤ n := by
          by_contra hlt
          have hnk : n + 1 ≤ k := not_le.mp hlt
          exact (hki.trans_lt (hin1.trans_le (hβ_mono.monotone hnk))).false
        have hzn : z ∈ F ∪ Finset.Icc (-(n : ℤ)) n := by
          refine Finset.mem_union_right F ?_
          simp only [Finset.mem_Icc] at hzk ⊢
          omega
        have hav := limitApproxSeq_avoids lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt n
          hbn ((hu_len (n + 1)).symm ▸ hin1)
        have hEq : (limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt (n + 1)).1.val
            ⟨i, (hu_len (n + 1)).symm ▸ hin1⟩ = z :=
          hb_eq.symm.trans hval
        exact hav (hEq ▸ hzn)
    exact ((hgood.2.2.1 (β k) (hβ_lt k) (u k).1 (u k).2 z).image _).subset hsub
  · intro δ hδ hlen
    obtain ⟨n, hδn⟩ := hcof δ hδ
    have hδlen : δ ≤ (u n).1.len := by rw [hu_len]; exact hδn.le
    change b.restrict δ hlen ∈ prev δ hδ
    rw [← EndExtensionTree.restrict_eq_restrict_of_le (hu_le n) hδlen]
    exact hgood.2.2.2.1 δ (β n) (hβ_lt n) hδn.le (u n).1 (u n).2 hδlen
  · intro i hi1 hi2
    obtain ⟨n, hin1, hbn, hb_eq⟩ := hstep_find i hi1 hi2
    have hav := limitApproxSeq_avoids lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt n
      hbn ((hu_len (n + 1)).symm ▸ hin1)
    intro hiF
    apply hav
    have hEq : (limitApproxSeq lam prev hgood γ hγ s hs F β hβ0 hβ_mono hβ_lt (n + 1)).1.val
        ⟨i, (hu_len (n + 1)).symm ▸ hin1⟩ = b.val ⟨i, hi2⟩ := hb_eq.symm
    rw [hEq]
    exact Finset.mem_union_left _ hiF

private def LimitTriple (lam : Omega1Idx.{u})
    (prev : ∀ δ : Omega1Idx.{u}, δ < lam → Set (EndExtensionTree Omega1Idx.{u} ℤ)) : Type u :=
  Σ (γ : Set.Iio lam), (prev γ.1 γ.2) × Finset ℤ

private noncomputable def aronszajnIntLevel (α : Omega1Idx.{u}) :
    Set (EndExtensionTree Omega1Idx.{u} ℤ) :=
  SuccOrder.limitRecOn α
    (fun _ _ ↦ {emptyIntTree})
    (fun _ _ S ↦ {t | ∃ s ∈ S, ∃ z : ℤ, t = s.snoc z})
    (fun lam hlim prev ↦ by
      classical
      exact if h : GoodPrefix lam prev then
        Set.range (fun p : LimitTriple lam prev ↦
          limitBranch lam hlim prev h p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      else ∅)

private def LevelProps (α : Omega1Idx.{u}) : Prop :=
  ((aronszajnIntLevel α).Nonempty ∧ (aronszajnIntLevel α).Countable) ∧
  (∀ s ∈ aronszajnIntLevel α, s.len = α) ∧
  (∀ s ∈ aronszajnIntLevel α, ∀ z : ℤ, {i : Set.Iio s.len | s.val i = z}.Finite) ∧
  (∀ γ ≤ α, ∀ s ∈ aronszajnIntLevel α, ∀ hlen : γ ≤ s.len,
    s.restrict γ hlen ∈ aronszajnIntLevel γ) ∧
  (∀ γ < α, ∀ s ∈ aronszajnIntLevel γ, ∀ F : Finset ℤ,
    ∃ t ∈ aronszajnIntLevel α, s ≤ t ∧
      ∀ (i : Omega1Idx.{u}) (_hi1 : γ ≤ i) (hi2 : i < t.len), t.val ⟨i, hi2⟩ ∉ F)

private lemma levelProps_all (α : Omega1Idx.{u}) : LevelProps α := by
  classical
  refine WellFoundedLT.induction α fun α ih ↦ ?_
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hmin | ⟨δ, rfl⟩ | hlim
  · have hbot : α = emptyIntTree.len := (hmin.eq_of_le (emptyIntTree_len_le α)).symm
    have hL : aronszajnIntLevel α = {emptyIntTree} := by
      dsimp only [aronszajnIntLevel]
      rw [SuccOrder.limitRecOn_isMin _ _ _ hmin]
    dsimp only [LevelProps]
    rw [hL]
    refine ⟨⟨⟨emptyIntTree, rfl⟩, Set.countable_singleton _⟩, ?_, ?_, ?_, ?_⟩
    · rintro s rfl; exact hbot.symm
    · rintro s rfl z
      have hemp : {i : Set.Iio emptyIntTree.{u}.len | emptyIntTree.{u}.val i = z} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i _ ↦
          not_lt_of_ge (emptyIntTree_len_le i.1) i.2
      rw [hemp]; exact Set.finite_empty
    · intro γ hγ s hs hlen
      rw [Set.mem_singleton_iff] at hs
      subst hs
      have hγbot : γ = emptyIntTree.len := le_antisymm (hbot ▸ hγ) (emptyIntTree_len_le γ)
      subst hγbot
      rw [show aronszajnIntLevel emptyIntTree.len = {emptyIntTree} from hbot ▸ hL,
        Set.mem_singleton_iff]
      exact EndExtensionTree.ext rfl fun _ hi ↦ (not_lt_of_ge (emptyIntTree_len_le _) hi).elim
    · intro γ hγ; exact (not_lt_of_ge (emptyIntTree_len_le γ) (hbot ▸ hγ)).elim
  · have hL : aronszajnIntLevel (Order.succ δ) =
        {t | ∃ s ∈ aronszajnIntLevel δ, ∃ z : ℤ, t = s.snoc z} := by
      dsimp only [aronszajnIntLevel]
      rw [SuccOrder.limitRecOn_succ]
    have ihδ := ih δ (Order.lt_succ δ)
    dsimp only [LevelProps]
    rw [hL]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := ihδ.1.1
      exact ⟨s.snoc 0, s, hs, 0, rfl⟩
    · have : Countable (aronszajnIntLevel δ) := ihδ.1.2.to_subtype
      let φ : (aronszajnIntLevel δ) × ℤ → EndExtensionTree Omega1Idx.{u} ℤ :=
        fun p ↦ p.1.1.snoc p.2
      have hsub : {t | ∃ s ∈ aronszajnIntLevel δ, ∃ z : ℤ, t = s.snoc z} ⊆ Set.range φ := by
        rintro t ⟨s, hs, z, rfl⟩; exact ⟨⟨⟨s, hs⟩, z⟩, rfl⟩
      exact (Set.countable_range φ).mono hsub
    · rintro t ⟨s, hs, z, rfl⟩
      rw [EndExtensionTree.snoc_len, ihδ.2.1 s hs]
    · rintro t ⟨s, hs, z, rfl⟩ w
      have hsub : {i : Set.Iio (s.snoc z).len | (s.snoc z).val i = w} ⊆
          insert ⟨s.len, Order.lt_succ s.len⟩
            ((fun j : Set.Iio s.len ↦ ⟨j.1, j.2.trans_le (Order.le_succ s.len)⟩) ''
              {j : Set.Iio s.len | s.val j = w}) := by
        rintro ⟨i, hi⟩ hval
        have hi' : i < Order.succ s.len := (EndExtensionTree.snoc_len s z) ▸ hi
        rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hi') with hil | rfl
        · refine Set.mem_insert_of_mem _ ⟨⟨i, hil⟩, ?_, rfl⟩
          change s.val ⟨i, hil⟩ = w
          rw [← EndExtensionTree.snoc_val_lt s z hil]
          exact hval
        · exact Set.mem_insert _ _
      exact (((ihδ.2.2.1 s hs w).image _).insert _).subset hsub
    · intro γ hγ t ht hlen
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · have htlen : t.len = Order.succ δ := by
          rcases ht with ⟨s, hs, z, rfl⟩
          rw [EndExtensionTree.snoc_len, ihδ.2.1 s hs]
        have hres : t.restrict (Order.succ δ) hlen = t :=
          EndExtensionTree.ext htlen.symm fun _ _ ↦ rfl
        rw [hres, hL]
        exact ht
      · have hγδ : γ ≤ δ := Order.lt_succ_iff.mp hlt
        rcases ht with ⟨s, hs, z, rfl⟩
        have hslen : s.len = δ := ihδ.2.1 s hs
        have hγs : γ ≤ s.len := hslen ▸ hγδ
        have hreq : (s.snoc z).restrict γ hlen = s.restrict γ hγs :=
          EndExtensionTree.ext rfl fun i hi ↦ EndExtensionTree.snoc_val_lt s z (hi.trans_le hγs)
        rw [hreq]
        exact ihδ.2.2.2.1 γ hγδ s hs hγs
    · intro γ hγ u hu F
      obtain ⟨z₀, hz₀⟩ := (Set.infinite_univ.sdiff F.finite_toSet).nonempty
      have hz₀F : z₀ ∉ F := hz₀.2
      have hγδ : γ ≤ δ := Order.lt_succ_iff.mp hγ
      rcases eq_or_lt_of_le hγδ with rfl | hlt
      · refine ⟨u.snoc z₀, ⟨u, hu, z₀, rfl⟩, EndExtensionTree.le_snoc u z₀, ?_⟩
        intro i hi1 hi2
        have hulen : u.len = γ := ihδ.2.1 u hu
        have hi2' : i < Order.succ γ := by rw [← hulen]; exact hi2
        have hi_le : i ≤ γ := Order.lt_succ_iff.mp hi2'
        have rfl_i : i = u.len := (le_antisymm hi_le hi1).trans hulen.symm
        subst rfl_i
        have hval : (u.snoc z₀).val ⟨u.len, hi2⟩ = z₀ := EndExtensionTree.snoc_val_self u z₀
        rw [hval]
        exact hz₀F
      · obtain ⟨s, hs, hus, hsav⟩ := ihδ.2.2.2.2 γ hlt u hu F
        refine ⟨s.snoc z₀, ⟨s, hs, z₀, rfl⟩, hus.trans (EndExtensionTree.le_snoc s z₀), ?_⟩
        intro i hi1 hi2
        have hslen : s.len = δ := ihδ.2.1 s hs
        have hi2' : i < Order.succ δ := by rw [← hslen]; exact hi2
        rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hi2') with hid | hid
        · have his : i < s.len := hslen ▸ hid
          rw [EndExtensionTree.snoc_val_lt s z₀ his]
          exact hsav i hi1 his
        · have his : i = s.len := hid.trans hslen.symm
          subst his
          have hval : (s.snoc z₀).val ⟨s.len, hi2⟩ = z₀ := EndExtensionTree.snoc_val_self s z₀
          rw [hval]
          exact hz₀F
  · have hgood : GoodPrefix α (fun δ _ ↦ aronszajnIntLevel δ) :=
      ⟨fun δ hδ ↦ (ih δ hδ).1, fun δ hδ ↦ (ih δ hδ).2.1, fun δ hδ ↦ (ih δ hδ).2.2.1,
       fun δ₁ δ₂ hδ₂ h₁₂ ↦ (ih δ₂ hδ₂).2.2.2.1 δ₁ h₁₂,
       fun δ₁ δ₂ hδ₂ h₁₂ ↦ (ih δ₂ hδ₂).2.2.2.2 δ₁ h₁₂⟩
    have hL : aronszajnIntLevel α =
        Set.range (fun p : LimitTriple α (fun δ _ ↦ aronszajnIntLevel δ) ↦
          limitBranch α hlim (fun δ _ ↦ aronszajnIntLevel δ) hgood
            p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
      dsimp only [aronszajnIntLevel]
      rw [SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hlim]
      exact dite_eq_left_of_eq_true (eq_true hgood)
    dsimp only [LevelProps]
    rw [hL]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have h0lt : emptyIntTree.len < α :=
        lt_of_le_of_ne (emptyIntTree_len_le α) fun h ↦ hlim.not_isMin (h ▸ isMin_emptyIntTree_len)
      obtain ⟨s₀, hs₀⟩ := (ih emptyIntTree.len h0lt).1.1
      exact ⟨_, ⟨⟨⟨emptyIntTree.len, h0lt⟩, ⟨s₀, hs₀⟩, ∅⟩, rfl⟩⟩
    · have : Countable (Set.Iio α) := countable_Iio_omega1Idx α
      have : ∀ γ : Set.Iio α, Countable (aronszajnIntLevel γ.1) := fun γ ↦
        (ih γ.1 γ.2).1.2.to_subtype
      have : Countable (LimitTriple α (fun δ _ ↦ aronszajnIntLevel δ)) :=
        instCountableSigma
      exact Set.countable_range _
    · rintro _ ⟨p, rfl⟩
      exact limitBranch_len α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2
    · rintro _ ⟨p, rfl⟩ z
      exact (limitBranch_props α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2).2.1 z
    · rintro γ hγ _ ⟨p, rfl⟩ hlen
      rcases eq_or_lt_of_le hγ with hγeq | hlt
      · rw [show aronszajnIntLevel γ = aronszajnIntLevel α from congrArg aronszajnIntLevel hγeq, hL]
        refine ⟨p, EndExtensionTree.ext ?_ fun _ _ ↦ rfl⟩
        rw [EndExtensionTree.restrict_len, hγeq]
        exact (limitBranch_len α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2).symm
      · exact (limitBranch_props α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2).2.2.1
          γ hlt hlen
    · intro γ hγ s hs F
      let p : LimitTriple α (fun δ _ ↦ aronszajnIntLevel δ) := ⟨⟨γ, hγ⟩, ⟨s, hs⟩, F⟩
      have hp := limitBranch_props α hlim (fun δ _ ↦ aronszajnIntLevel δ) hgood γ hγ s hs F
      exact ⟨_, ⟨p, rfl⟩, hp.1, hp.2.2.2⟩

/-- Canonical ZFC `ℤ`-valued Aronszajn subtree inside
`EndExtensionTree (Cardinal.aleph 1).ord.ToType ℤ`, built by transfinite recursion from countable
levels of finite-to-one transfinite sequences. -/
noncomputable def aronszajnIntSubtree :
    Set (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ) :=
  ⋃ α : (Cardinal.aleph.{u} 1).ord.ToType, aronszajnIntLevel α

private lemma mem_aronszajnIntSubtree_iff_mem_level
    {s : EndExtensionTree Omega1Idx.{u} ℤ} :
    s ∈ aronszajnIntSubtree.{u} ↔ s ∈ aronszajnIntLevel s.len := by
  refine ⟨?_, fun h ↦ Set.mem_iUnion.mpr ⟨s.len, h⟩⟩
  rintro ⟨_, ⟨α, rfl⟩, hs⟩
  simpa [(levelProps_all α).2.1 s hs] using hs

/-- The empty sequence belongs to `Order.aronszajnIntSubtree`. -/
theorem empty_mem_aronszajnIntSubtree
    (inst : OrderBot (Cardinal.aleph.{u} 1).ord.ToType) :
    (@EndExtensionTree.empty (Cardinal.aleph.{u} 1).ord.ToType _ ℤ inst) ∈
      aronszajnIntSubtree.{u} := by
  let _ := inst
  have hbot : (⊥ : Omega1Idx.{u}) = emptyIntTree.{u}.len :=
    le_antisymm bot_le (emptyIntTree_len_le ⊥)
  have hemp_eq : (EndExtensionTree.empty : EndExtensionTree Omega1Idx.{u} ℤ) = emptyIntTree.{u} :=
    EndExtensionTree.ext hbot fun _ hi ↦ (not_lt_bot hi).elim
  have hmem : emptyIntTree.{u} ∈ aronszajnIntLevel emptyIntTree.{u}.len := by
    dsimp only [aronszajnIntLevel]
    rw [SuccOrder.limitRecOn_isMin _ _ _ isMin_emptyIntTree_len]
    exact Set.mem_singleton _
  rw [hemp_eq]
  exact Set.mem_iUnion.mpr ⟨emptyIntTree.{u}.len, hmem⟩

/-- Every node in `Order.aronszajnIntSubtree` is finite-to-one. -/
theorem finite_preimage_aronszajnIntSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ}
    (hs : s ∈ aronszajnIntSubtree.{u}) (z : ℤ) :
    {i : Set.Iio s.len | s.val i = z}.Finite :=
  (levelProps_all s.len).2.2.1 s (mem_aronszajnIntSubtree_iff_mem_level.mp hs) z

/-- `Order.aronszajnIntSubtree` is closed under all initial-segment restrictions. -/
theorem restrict_mem_aronszajnIntSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ}
    (hs : s ∈ aronszajnIntSubtree.{u})
    {γ : (Cardinal.aleph.{u} 1).ord.ToType} (hγ : γ ≤ s.len) :
    s.restrict γ hγ ∈ aronszajnIntSubtree.{u} :=
  Set.mem_iUnion.mpr
    ⟨γ, (levelProps_all s.len).2.2.2.1 γ hγ s (mem_aronszajnIntSubtree_iff_mem_level.mp hs) hγ⟩

/-- `Order.aronszajnIntSubtree` is closed under one-step extensions `s.snoc z` for all `z : ℤ`. -/
theorem snoc_mem_aronszajnIntSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ}
    (hs : s ∈ aronszajnIntSubtree.{u}) (z : ℤ) :
    s.snoc z ∈ aronszajnIntSubtree.{u} := by
  have hsucc : aronszajnIntLevel (Order.succ s.len) =
      {t | ∃ s' ∈ aronszajnIntLevel s.len, ∃ z' : ℤ, t = s'.snoc z'} := by
    have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
    dsimp only [aronszajnIntLevel]
    rw [SuccOrder.limitRecOn_succ]
  refine Set.mem_iUnion.mpr ⟨Order.succ s.len, ?_⟩
  rw [hsucc]
  exact ⟨s, mem_aronszajnIntSubtree_iff_mem_level.mp hs, z, rfl⟩

/-- Finite-avoidance extension property for `Order.aronszajnIntSubtree`: every node `s` extends
to any higher length `β > s.len` while avoiding any finite set `F : Finset ℤ` on `[s.len, β)`. -/
theorem exists_extend_aronszajnIntSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ}
    (hs : s ∈ aronszajnIntSubtree.{u})
    {β : (Cardinal.aleph.{u} 1).ord.ToType} (hβ : s.len < β) (F : Finset ℤ) :
    ∃ t ∈ aronszajnIntSubtree.{u}, t.len = β ∧ s ≤ t ∧
      ∀ (i : (Cardinal.aleph.{u} 1).ord.ToType) (_hi1 : s.len ≤ i) (hi2 : i < t.len),
        t.val ⟨i, hi2⟩ ∉ F := by
  obtain ⟨t, htL, hst, hav⟩ :=
    (levelProps_all β).2.2.2.2 s.len hβ s (mem_aronszajnIntSubtree_iff_mem_level.mp hs) F
  exact ⟨t, Set.mem_iUnion.mpr ⟨β, htL⟩, (levelProps_all β).2.1 t htL, hst, hav⟩

private noncomputable def predOrderIsoIioInt (s : aronszajnIntSubtree.{u}) :
    Set.Iio s ≃o Set.Iio s.1.len where
  toFun t := ⟨t.1.1.len, EndExtensionTree.len_lt_of_lt t.2⟩
  invFun γ := ⟨⟨s.1.restrict γ.1 γ.2.le, restrict_mem_aronszajnIntSubtree s.2 γ.2.le⟩,
    EndExtensionTree.restrict_lt s.1 γ.2⟩
  left_inv t := Subtype.ext (Subtype.ext (EndExtensionTree.eq_restrict_of_le t.2.le))
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {t₁ t₂} ↦
    ⟨fun h ↦ by
      change t₁.1.1 ≤ t₂.1.1
      rw [← EndExtensionTree.eq_restrict_of_le t₁.2.le,
        ← EndExtensionTree.eq_restrict_of_le t₂.2.le]
      exact (EndExtensionTree.restrict_le_restrict_iff s.1 _ _).mpr h,
    fun h ↦ EndExtensionTree.len_le_of_le h⟩

private lemma treeHeight_aronszajnIntSubtree (s : aronszajnIntSubtree.{u}) :
    treeHeight ((isSetTheoreticTree_endExtensionTree Omega1Idx.{u} ℤ).subtype
      aronszajnIntSubtree.{u}) s = Ordinal.typein LT.lt s.1.len := by
  let hT := (isSetTheoreticTree_endExtensionTree Omega1Idx.{u} ℤ).subtype aronszajnIntSubtree.{u}
  rw [treeHeight_eq_type]
  have hws : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hT s
  have hwt : IsWellOrder (Set.Iio s.1.len) LT.lt := inferInstance
  let e := predOrderIsoIioInt s
  let hri : @RelIso (Set.Iio s) (Set.Iio s.1.len) (fun x y ↦ x.1 < y.1) LT.lt :=
    { toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }
  exact ((@Ordinal.type_eq (Set.Iio s) (Set.Iio s.1.len) _ _ hws hwt).mpr ⟨hri⟩).trans
    (Ordinal.type_Iio_lt s.1.len)

/-- `Order.aronszajnIntSubtree` is an Aronszajn tree in ZFC (under standard Lean axioms). -/
theorem isAronszajnTree_aronszajnIntSubtree : IsAronszajnTree (aronszajnIntSubtree.{u}) := by
  classical
  let hT : IsSetTheoreticTree (aronszajnIntSubtree.{u}) :=
    (isSetTheoreticTree_endExtensionTree Omega1Idx.{u} ℤ).subtype aronszajnIntSubtree.{u}
  have hOm1 : IsOmega1Tree (aronszajnIntSubtree.{u}) := by
    refine isOmega1Tree_iff.mpr ⟨hT, fun α hα ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
    · have hα' : α < Ordinal.type (α := Omega1Idx.{u}) LT.lt := by
        rwa [Ordinal.type_toType, Cardinal.ord_aleph]
      let γ : Omega1Idx.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
      obtain ⟨s, hsL⟩ := (levelProps_all γ).1.1
      have hmem : s ∈ aronszajnIntSubtree.{u} := Set.mem_iUnion.mpr ⟨γ, hsL⟩
      refine ⟨⟨s, hmem⟩, ?_⟩
      rw [mem_treeLevel_iff, treeHeight_aronszajnIntSubtree, (levelProps_all γ).2.1 s hsL]
      exact Ordinal.typein_enum LT.lt hα'
    · rw [mem_treeLevel_iff, treeHeight_aronszajnIntSubtree] at hs
      exact (Ordinal.typein_lt_self s.1.len).ne (hs.trans (Cardinal.ord_aleph 1).symm)
  have hlev : ∀ α < ω₁, (treeLevel hOm1.isSetTheoreticTree α).Countable := by
    intro α hα
    have hα' : α < Ordinal.type (α := Omega1Idx.{u}) LT.lt := by
      rwa [Ordinal.type_toType, Cardinal.ord_aleph]
    let γ : Omega1Idx.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
    have hsub : Subtype.val '' treeLevel hOm1.isSetTheoreticTree α ⊆ aronszajnIntLevel γ := by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_treeLevel_iff, treeHeight_aronszajnIntSubtree] at hs
      have hslen : s.1.len = γ := Ordinal.typein_injective LT.lt
        (hs.trans (Ordinal.typein_enum LT.lt hα').symm)
      rw [← hslen]
      exact mem_aronszajnIntSubtree_iff_mem_level.mp s.2
    exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
      ((levelProps_all γ).1.2.mono hsub)
  refine isAronszajnTree_of_isOmega1Tree hOm1 hlev fun C hC ↦ ?_
  by_contra hunc
  have hbound_not : ¬ ∃ β < ω₁, ∀ x ∈ C, treeHeight hOm1.isSetTheoreticTree x < β := by
    intro ⟨β, hβ, hxb⟩
    have hcnt_iff := TauCeti.countable_iff_exists_lt_omega_one_forall_lt (s := C)
      (fun x _ ↦ hOm1.treeHeight_lt_omega_one x) hlev
    exact hunc (hcnt_iff.mpr ⟨β, hβ, hxb⟩)
  push Not at hbound_not
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  have hex : ∀ γ : Omega1Idx.{u}, ∃ t ∈ C, γ < t.1.len := fun γ ↦ by
    have hlt : Ordinal.typein LT.lt (Order.succ γ) < (ω₁ : Ordinal.{u}) := by
      simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self (Order.succ γ)
    obtain ⟨t, htC, hle⟩ := hbound_not (Ordinal.typein LT.lt (Order.succ γ)) hlt
    rw [treeHeight_aronszajnIntSubtree,
      (Ordinal.typein (α := Omega1Idx.{u}) LT.lt).le_iff_le] at hle
    exact ⟨t, htC, (Order.lt_succ γ).trans_le hle⟩
  choose tC htC_mem htC_len using hex
  let g : Omega1Idx.{u} → ℤ := fun γ ↦ (tC γ).1.val ⟨γ, htC_len γ⟩
  have huniv : (Set.univ : Set Omega1Idx.{u}) = ⋃ z : ℤ, g ⁻¹' {z} := by
    ext γ; simp
  have hex_z : ∃ z : ℤ, ¬ (g ⁻¹' {z}).Countable := by
    by_contra! hall
    have hcnt_univ : (Set.univ : Set Omega1Idx.{u}).Countable := by
      rw [huniv]; exact Set.countable_iUnion hall
    exact (not_countable_iff.mpr isOmega1Tree_aleph_one_ord_toType.uncountable)
      (Set.countable_univ_iff.mp hcnt_univ)
  obtain ⟨z, hz_unc⟩ := hex_z
  have hz_inf : (g ⁻¹' {z}).Infinite := fun hfin ↦ hz_unc hfin.countable
  let emb0 : ℕ ↪ ↥(g ⁻¹' {z}) := hz_inf.natEmbedding
  obtain ⟨f, hf_mem⟩ : ∃ f : ℕ ↪ Omega1Idx.{u}, ∀ n : ℕ, f n ∈ g ⁻¹' {z} :=
    ⟨emb0.trans (Function.Embedding.subtype _), fun n ↦ (emb0 n).2⟩
  have hrange_cnt : (Set.range (fun n : ℕ ↦ Ordinal.typein LT.lt (f n))).Countable :=
    Set.countable_range _
  obtain ⟨β, hβ, hβ_bound⟩ := hrange_cnt.exists_lt_omega_one_forall_lt (r := id) (by
    rintro o ⟨n, rfl⟩
    simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self (f n))
  have hβ' : β < Ordinal.type (α := Omega1Idx.{u}) LT.lt := by
    rwa [Ordinal.type_toType, Cardinal.ord_aleph]
  let δ : Omega1Idx.{u} := Ordinal.enum LT.lt ⟨β, hβ'⟩
  have hf_lt_δ : ∀ n : ℕ, f n < δ := fun n ↦ by
    rw [← (Ordinal.typein (α := Omega1Idx.{u}) LT.lt).lt_iff_lt,
      Ordinal.typein_enum LT.lt hβ']
    exact hβ_bound _ ⟨n, rfl⟩
  let u := tC δ
  have huC : u ∈ C := htC_mem δ
  have hfn_lt_u : ∀ n : ℕ, f n < u.1.len := fun n ↦ (hf_lt_δ n).trans (htC_len δ)
  have hval_z : ∀ n : ℕ, u.1.val ⟨f n, hfn_lt_u n⟩ = z := fun n ↦ by
    have hmem_n : tC (f n) ∈ C := htC_mem (f n)
    have hcomp : tC (f n) ≤ u ∨ u ≤ tC (f n) := by
      by_cases hEq : tC (f n) = u
      · exact .inl hEq.le
      · exact isTreeChain_iff.mp hC hmem_n huC hEq
    have hval_eq : u.1.val ⟨f n, hfn_lt_u n⟩ = (tC (f n)).1.val ⟨f n, htC_len (f n)⟩ := by
      rcases hcomp with hle | hle
      · exact (EndExtensionTree.val_eq_of_le hle (htC_len (f n))).symm
      · exact EndExtensionTree.val_eq_of_le hle (hfn_lt_u n)
    exact hval_eq.trans (hf_mem n)
  let emb : ℕ ↪ {i : Set.Iio u.1.len | u.1.val i = z} :=
    { toFun := fun n ↦ ⟨⟨f n, hfn_lt_u n⟩, hval_z n⟩
      inj' := fun m n hEq ↦ f.injective (congrArg (fun x ↦ x.1.1) hEq) }
  have hinf_fib : {i : Set.Iio u.1.len | u.1.val i = z}.Infinite :=
    Set.infinite_of_injective_forall_mem (Subtype.coe_injective.comp emb.injective)
      fun n ↦ (emb n).2
  exact hinf_fib (finite_preimage_aronszajnIntSubtree u.2 z)

/-! ### 3. Transport to `ℕ`-Valued Aronszajn Subtree and Existence -/

private def endExtensionMapOrderIso {α : Type u} [PartialOrder α] {β γ : Type*} (e : β ≃ γ) :
    EndExtensionTree α β ≃o EndExtensionTree α γ where
  toFun s := ⟨s.len, e ∘ s.val⟩
  invFun t := ⟨t.len, e.symm ∘ t.val⟩
  left_inv _s := EndExtensionTree.ext rfl fun _ _ ↦ e.symm_apply_apply _
  right_inv _t := EndExtensionTree.ext rfl fun _ _ ↦ e.apply_symm_apply _
  map_rel_iff' := fun {_s₁ _s₂} ↦
    ⟨fun ⟨hle, h⟩ ↦ ⟨hle, fun i hi ↦ e.injective (h i hi)⟩,
     fun ⟨hle, h⟩ ↦ ⟨hle, fun i hi ↦ congrArg e (h i hi)⟩⟩

private lemma endExtensionMapOrderIso_snoc {α : Type u} [PartialOrder α] [SuccOrder α]
    {β γ : Type*} (e : β ≃ γ) (s : EndExtensionTree α β) (b : β) :
    endExtensionMapOrderIso e (s.snoc b) = (endExtensionMapOrderIso e s).snoc (e b) := by
  classical
  refine EndExtensionTree.ext rfl fun i hi ↦ ?_
  change e (if h : i < s.len then s.val ⟨i, h⟩ else b) =
    if h : i < s.len then e (s.val ⟨i, h⟩) else e b
  split_ifs <;> rfl

private lemma endExtensionMapOrderIso_restrict {α : Type u} [PartialOrder α] {β γ : Type*}
    (e : β ≃ γ) (s : EndExtensionTree α β) {δ : α} (hδ : δ ≤ s.len) :
    endExtensionMapOrderIso e (s.restrict δ hδ) =
      (endExtensionMapOrderIso e s).restrict δ hδ := rfl

private def subtypeOrderIsoOfAmbient {A B : Type u} [PartialOrder A] [PartialOrder B]
    (e : A ≃o B) (S : Set A) : S ≃o (e '' S) where
  toFun x := ⟨e x.1, Set.mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩; simpa only [← hxy, e.symm_apply_apply] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := fun {x₁ x₂} ↦ e.le_iff_le

/-- Canonical ZFC `ℕ`-valued Aronszajn subtree inside
`EndExtensionTree (Cardinal.aleph 1).ord.ToType ℕ`, obtained by transporting
`Order.aronszajnIntSubtree` along `Equiv.intEquivNat : ℤ ≃ ℕ`. -/
noncomputable def aronszajnNatSubtree :
    Set (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ) :=
  endExtensionMapOrderIso Equiv.intEquivNat '' aronszajnIntSubtree.{u}

/-- `Order.aronszajnNatSubtree` is an Aronszajn tree in ZFC (under standard Lean axioms). -/
theorem isAronszajnTree_aronszajnNatSubtree : IsAronszajnTree (aronszajnNatSubtree.{u}) :=
  (OrderIso.isAronszajnTree_iff
    (subtypeOrderIsoOfAmbient (endExtensionMapOrderIso Equiv.intEquivNat)
      aronszajnIntSubtree.{u})).mp isAronszajnTree_aronszajnIntSubtree

/-- The empty sequence belongs to `Order.aronszajnNatSubtree`. -/
theorem empty_mem_aronszajnNatSubtree
    (inst : OrderBot (Cardinal.aleph.{u} 1).ord.ToType) :
    (@EndExtensionTree.empty (Cardinal.aleph.{u} 1).ord.ToType _ ℕ inst) ∈
      aronszajnNatSubtree.{u} := by
  let _ := inst
  refine ⟨EndExtensionTree.empty, empty_mem_aronszajnIntSubtree inst, ?_⟩
  exact EndExtensionTree.ext rfl fun _ hi ↦ (not_lt_bot hi).elim

/-- Every node in `Order.aronszajnNatSubtree` is finite-to-one. -/
theorem finite_preimage_aronszajnNatSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ}
    (hs : s ∈ aronszajnNatSubtree.{u}) (n : ℕ) :
    {i : Set.Iio s.len | s.val i = n}.Finite := by
  rcases hs with ⟨t, ht, rfl⟩
  have heq : {i : Set.Iio (endExtensionMapOrderIso Equiv.intEquivNat t).len |
        (endExtensionMapOrderIso Equiv.intEquivNat t).val i = n} =
      {i : Set.Iio t.len | t.val i = Equiv.intEquivNat.symm n} := by
    ext i
    change Equiv.intEquivNat (t.val i) = n ↔ t.val i = Equiv.intEquivNat.symm n
    exact Equiv.intEquivNat.eq_symm_apply.symm
  rw [heq]
  exact finite_preimage_aronszajnIntSubtree ht (Equiv.intEquivNat.symm n)

/-- `Order.aronszajnNatSubtree` is closed under all initial-segment restrictions. -/
theorem restrict_mem_aronszajnNatSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ}
    (hs : s ∈ aronszajnNatSubtree.{u})
    {γ : (Cardinal.aleph.{u} 1).ord.ToType} (hγ : γ ≤ s.len) :
    s.restrict γ hγ ∈ aronszajnNatSubtree.{u} := by
  rcases hs with ⟨t, ht, rfl⟩
  refine ⟨t.restrict γ hγ, restrict_mem_aronszajnIntSubtree ht hγ, ?_⟩
  exact endExtensionMapOrderIso_restrict Equiv.intEquivNat t hγ

/-- `Order.aronszajnNatSubtree` is closed under one-step extensions `s.snoc n` for all `n : ℕ`. -/
theorem snoc_mem_aronszajnNatSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ}
    (hs : s ∈ aronszajnNatSubtree.{u}) (n : ℕ) :
    s.snoc n ∈ aronszajnNatSubtree.{u} := by
  rcases hs with ⟨t, ht, rfl⟩
  refine ⟨t.snoc (Equiv.intEquivNat.symm n), snoc_mem_aronszajnIntSubtree ht _, ?_⟩
  rw [endExtensionMapOrderIso_snoc, Equiv.apply_symm_apply]

/-- Finite-avoidance extension property for `Order.aronszajnNatSubtree`. -/
theorem exists_extend_aronszajnNatSubtree
    {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℕ}
    (hs : s ∈ aronszajnNatSubtree.{u})
    {β : (Cardinal.aleph.{u} 1).ord.ToType} (hβ : s.len < β) (F : Finset ℕ) :
    ∃ t ∈ aronszajnNatSubtree.{u}, t.len = β ∧ s ≤ t ∧
      ∀ (i : (Cardinal.aleph.{u} 1).ord.ToType) (_hi1 : s.len ≤ i) (hi2 : i < t.len),
        t.val ⟨i, hi2⟩ ∉ F := by
  classical
  rcases hs with ⟨u, hu, rfl⟩
  obtain ⟨v, hv, hvlen, huv, hav⟩ :=
    exists_extend_aronszajnIntSubtree hu hβ (F.image Equiv.intEquivNat.symm)
  refine ⟨endExtensionMapOrderIso Equiv.intEquivNat v, ⟨v, hv, rfl⟩, hvlen,
    (endExtensionMapOrderIso Equiv.intEquivNat).le_iff_le.mpr huv, fun i hi1 hi2 hiF ↦ ?_⟩
  apply hav i hi1 hi2
  exact Finset.mem_image.mpr ⟨(endExtensionMapOrderIso Equiv.intEquivNat v).val ⟨i, hi2⟩, hiF,
    Equiv.intEquivNat.symm_apply_apply _⟩

/-- **Existence of Aronszajn trees in ZFC**: in every universe `u`, there exists a partial order
`T : Type u` satisfying `Order.IsAronszajnTree T` (proved under standard Lean axioms). -/
theorem exists_aronszajnTree :
    ∃ (T : Type u) (_ : PartialOrder T), IsAronszajnTree T :=
  ⟨aronszajnNatSubtree.{u}, inferInstance, isAronszajnTree_aronszajnNatSubtree⟩

end Order
