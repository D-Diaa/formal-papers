module

public import PaperLib.Algebra.BrauerGroup.Involution
public import PaperLib.Order.PartialOrder.SeriesParallel.Decomposition
public import PaperLib.RingTheory.NoncommutativeGeometry.RelativeOneForms
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Connected Posets, Involution Trisections, and Noncommutative Square-Zero Idealizations

Order-theoretic, anti-automorphism, and noncommutative square-zero idealization infrastructure
underlying finitary incidence algebras and their Nagata idealizations:

1. **Connected posets, anti-isomorphisms, and the BFS trisection** (`OrderIso`, `Order`):
   anti-isomorphism composition/inversion (`OrderIso.antiCompAnti`, `OrderIso.isoCompAnti`,
   `OrderIso.antiCompIso`, `OrderIso.antiSymm`), connected orders (`Order.IsConnected`,
   `Order.IsConnected.eq_of_le_imp_eq`, `OrderIso.isConnected_iff`,
   `OrderIso.isConnected_dual_iff`, `Order.IsConnected.of_exists_comparable`), poset involutions
   (`Order.IsPosetInvolution`, `Order.IsPosetInvolution.eq_of_le_of_fixed`), and Zorn-lemma
   existence of BFS trisections (`Order.PosetInvolutionTrisection`,
   `Order.exists_posetInvolutionTrisection`, `Order.IsPosetInvolution.trisection`,
   `Order.PosetInvolutionTrisection.six_cases_of_le`).
2. **Inner algebra automorphisms and involutions** (`AlgEquiv`): unit conjugation and the normal
   inner subgroup (`AlgEquiv.conj`, `AlgEquiv.conjHom`, `AlgEquiv.innerSubgroup`,
   `AlgEquiv.instNormalInnerSubgroup`, `AlgEquiv.IsInner`, `AlgEquiv.conj_eq_conj_iff_mem_center`,
   `AlgEquiv.conj_eq_conj_iff_mem_subring_center`), anti-isomorphism helpers
   (`AlgEquiv.antiCompAnti`, `AlgEquiv.antiSymm`), and involutions (`AlgEquiv.IsInvolution`,
   `AlgEquiv.antiAutUnit`, `AlgEquiv.isInvolution_conjAntiAut_iff`,
   `AlgEquiv.isInvolution_conjAntiAut_of_eq_or_eq_neg`,
   `AlgEquiv.eq_or_eq_neg_of_isInvolution_conjAntiAut`,
   `AlgEquiv.exists_conj_intertwine_iff_exists_conjAntiAut`).
3. **Semilinear/anti-semilinear bimodule maps, inner derivations, and `TrivSqZeroExt`**
   (`Bimodule`, `TauCeti.BimoduleDerivation`, `TrivSqZeroExt`): `Bimodule.IsSemilinear` and
   `Bimodule.IsAntiSemilinear`, inner derivations (`PaperLib.BimoduleDerivation.inner`,
   `PaperLib.BimoduleDerivation.innerLinearMap`, `PaperLib.BimoduleDerivation.innerSubmodule`),
   centers (`TrivSqZeroExt.mem_center_iff`, `TrivSqZeroExt.mem_subalgebra_center_iff`), Peirce
   conjugation (`TrivSqZeroExt.peirceConjUnit`, `TrivSqZeroExt.peirceConjUnit_mul_inl_fst_mul_inv`),
   lifts (`TrivSqZeroExt.algEquivOfSemilinear`, `TrivSqZeroExt.antiAlgEquivOfAntiSemilinear`,
   `TrivSqZeroExt.derivationAut`, `TrivSqZeroExt.conjBimodule`,
   `TrivSqZeroExt.conj_eq_derivationAut_trans_algEquivOfSemilinear`), and block decompositions
   (`TrivSqZeroExt.eq_derivationAut_trans_algEquivOfSemilinear`,
   `TrivSqZeroExt.eq_derivationAut_trans_antiAlgEquivOfAntiSemilinear`).

## Main declarations

* `Order.IsConnected`, `OrderIso.antiCompAnti`, `OrderIso.isoCompAnti`, `OrderIso.antiCompIso`,
  `OrderIso.antiSymm`, `Order.IsPosetInvolution`, `Order.PosetInvolutionTrisection`,
  `Order.exists_posetInvolutionTrisection`, `Order.PosetInvolutionTrisection.six_cases_of_le`
* `AlgEquiv.conj`, `AlgEquiv.conjHom`, `AlgEquiv.innerSubgroup`, `AlgEquiv.IsInner`,
  `AlgEquiv.conj_eq_conj_iff_mem_center`, `AlgEquiv.IsInvolution`, `AlgEquiv.antiAutUnit`,
  `AlgEquiv.isInvolution_conjAntiAut_iff`, `AlgEquiv.eq_or_eq_neg_of_isInvolution_conjAntiAut`,
  `AlgEquiv.exists_conj_intertwine_iff_exists_conjAntiAut`
* `Bimodule.IsSemilinear`, `Bimodule.IsAntiSemilinear`, `PaperLib.BimoduleDerivation.inner`,
  `PaperLib.BimoduleDerivation.innerLinearMap`, `PaperLib.BimoduleDerivation.innerSubmodule`
* `TrivSqZeroExt.mem_center_iff`, `TrivSqZeroExt.peirceConjUnit`,
  `TrivSqZeroExt.peirceConjUnit_mul_inl_fst_mul_inv`, `TrivSqZeroExt.algEquivOfSemilinear`,
  `TrivSqZeroExt.antiAlgEquivOfAntiSemilinear`, `TrivSqZeroExt.derivationAut`,
  `TrivSqZeroExt.conjBimodule`, `TrivSqZeroExt.conj_eq_derivationAut_trans_algEquivOfSemilinear`,
  `TrivSqZeroExt.eq_derivationAut_trans_algEquivOfSemilinear`,
  `TrivSqZeroExt.eq_derivationAut_trans_antiAlgEquivOfAntiSemilinear`
-/

public section

namespace PaperLib

/-! ### 1. Poset anti-isomorphisms, connected orders, and the BFS involution trisection -/

namespace OrderIso
open _root_.OrderIso
section AntiIso
variable {X Y Z : Type*} [LE X] [LE Y] [LE Z]

/-- Compose `μ₁ : X ≃o Yᵒᵈ` and `μ₂ : Y ≃o Zᵒᵈ` into `X ≃o Z`. -/
def antiCompAnti (μ₁ : X ≃o Yᵒᵈ) (μ₂ : Y ≃o Zᵒᵈ) : X ≃o Z :=
  μ₁.trans (μ₂.dual.trans (OrderIso.dualDual Z).symm)

theorem antiCompAnti_def (μ₁ : X ≃o Yᵒᵈ) (μ₂ : Y ≃o Zᵒᵈ) :
    antiCompAnti μ₁ μ₂ = μ₁.trans (μ₂.dual.trans (OrderIso.dualDual Z).symm) := (rfl)

@[simp, grind =] theorem antiCompAnti_apply (μ₁ : X ≃o Yᵒᵈ) (μ₂ : Y ≃o Zᵒᵈ) (x : X) :
    antiCompAnti μ₁ μ₂ x = OrderDual.ofDual (μ₂ (OrderDual.ofDual (μ₁ x))) := (rfl)

@[simp, grind =] theorem antiCompAnti_symm_apply (μ₁ : X ≃o Yᵒᵈ) (μ₂ : Y ≃o Zᵒᵈ) (z : Z) :
    (antiCompAnti μ₁ μ₂).symm z = μ₁.symm (OrderDual.toDual (μ₂.symm (OrderDual.toDual z))) := (rfl)

/-- Precompose an order anti-isomorphism `μ : Y ≃o Zᵒᵈ` with `α : X ≃o Y`. -/
def isoCompAnti (α : X ≃o Y) (μ : Y ≃o Zᵒᵈ) : X ≃o Zᵒᵈ := α.trans μ

theorem isoCompAnti_def (α : X ≃o Y) (μ : Y ≃o Zᵒᵈ) : isoCompAnti α μ = α.trans μ := (rfl)

@[simp, grind =] theorem isoCompAnti_apply (α : X ≃o Y) (μ : Y ≃o Zᵒᵈ) (x : X) :
    isoCompAnti α μ x = μ (α x) := (rfl)

@[simp, grind =] theorem isoCompAnti_symm_apply (α : X ≃o Y) (μ : Y ≃o Zᵒᵈ) (z : Zᵒᵈ) :
    (isoCompAnti α μ).symm z = α.symm (μ.symm z) := (rfl)

/-- Postcompose an order anti-isomorphism `μ : X ≃o Yᵒᵈ` with `β : Y ≃o Z`. -/
def antiCompIso (μ : X ≃o Yᵒᵈ) (β : Y ≃o Z) : X ≃o Zᵒᵈ := μ.trans β.dual

theorem antiCompIso_def (μ : X ≃o Yᵒᵈ) (β : Y ≃o Z) : antiCompIso μ β = μ.trans β.dual := (rfl)

@[simp, grind =] theorem antiCompIso_apply (μ : X ≃o Yᵒᵈ) (β : Y ≃o Z) (x : X) :
    antiCompIso μ β x = OrderDual.toDual (β (OrderDual.ofDual (μ x))) := (rfl)

@[simp, grind =] theorem antiCompIso_symm_apply (μ : X ≃o Yᵒᵈ) (β : Y ≃o Z) (z : Zᵒᵈ) :
    (antiCompIso μ β).symm z = μ.symm (OrderDual.toDual (β.symm (OrderDual.ofDual z))) := (rfl)

/-- Invert `μ : X ≃o Yᵒᵈ` to `Y ≃o Xᵒᵈ` via `y ↦ OrderDual.toDual (μ.symm (OrderDual.toDual y))`. -/
def antiSymm (μ : X ≃o Yᵒᵈ) : Y ≃o Xᵒᵈ := (OrderIso.dualDual Y).trans μ.symm.dual

theorem antiSymm_def (μ : X ≃o Yᵒᵈ) : antiSymm μ = (OrderIso.dualDual Y).trans μ.symm.dual := (rfl)

@[simp, grind =] theorem antiSymm_apply (μ : X ≃o Yᵒᵈ) (y : Y) :
    antiSymm μ y = OrderDual.toDual (μ.symm (OrderDual.toDual y)) := (rfl)

@[simp, grind =] theorem antiSymm_symm_apply (μ : X ≃o Yᵒᵈ) (x : Xᵒᵈ) :
    (antiSymm μ).symm x = OrderDual.ofDual (μ (OrderDual.ofDual x)) := (rfl)

@[simp] theorem antiSymm_antiSymm (μ : X ≃o Yᵒᵈ) : antiSymm (antiSymm μ) = μ := by ext y; simp

@[simp] theorem antiCompAnti_antiSymm (μ : X ≃o Yᵒᵈ) :
    antiCompAnti μ (antiSymm μ) = OrderIso.refl X := by ext x; simp

@[simp] theorem antiSymm_antiCompAnti (μ : X ≃o Yᵒᵈ) :
    antiCompAnti (antiSymm μ) μ = OrderIso.refl Y := by ext y; simp
end AntiIso
end OrderIso

namespace Order
section Connected

open PaperLib.Order

/-- A type `X` with `≤` is *order-connected* if `X` is nonempty and every pair is joined by a
finite comparability zigzag (`PaperLib.Order.CompConnected X x y`). -/
class IsConnected (X : Type*) [LE X] : Prop where
  /-- A connected order is nonempty. -/
  nonempty : Nonempty X
  /-- Every pair of elements lies in the same comparability component. -/
  compConnected : ∀ x y : X, CompConnected X x y

attribute [instance] IsConnected.nonempty

theorem isConnected_iff {X : Type*} [LE X] :
    IsConnected X ↔ Nonempty X ∧ ∀ x y : X, CompConnected X x y :=
  ⟨fun h ↦ ⟨h.nonempty, h.compConnected⟩, fun ⟨hne, hcc⟩ ↦ ⟨hne, hcc⟩⟩

/-- On a connected order `X`, any function constant along `≤` is globally constant. -/
theorem IsConnected.eq_of_le_imp_eq {X : Type*} [LE X] [IsConnected X] {T : Type*} {c : X → T}
    (hc : ∀ ⦃x y : X⦄, x ≤ y → c x = c y) (x y : X) : c x = c y := by
  induction IsConnected.compConnected x y with
  | rel _ _ hab => exact hab.elim (fun h ↦ hc h) fun h ↦ (hc h).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem compConnected_toDual {Y : Type*} [LE Y] {a b : Y} (h : CompConnected Y a b) :
    CompConnected Yᵒᵈ (OrderDual.toDual a) (OrderDual.toDual b) := by
  induction h with
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ hab.symm
  | refl _ => exact compConnected_refl _
  | symm _ _ _ ih => exact compConnected_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact compConnected_trans ih₁ ih₂

/-- Order connectedness is invariant under passing to the dual order `Xᵒᵈ`. -/
theorem isConnected_orderDual_iff {X : Type*} [LE X] : IsConnected Xᵒᵈ ↔ IsConnected X := by
  rw [isConnected_iff, isConnected_iff]
  exact ⟨fun ⟨⟨x₀⟩, h⟩ ↦ ⟨⟨OrderDual.ofDual x₀⟩, fun x y ↦
      compConnected_toDual (Y := Xᵒᵈ) (h (OrderDual.toDual x) (OrderDual.toDual y))⟩,
    fun ⟨⟨x₀⟩, h⟩ ↦ ⟨⟨OrderDual.toDual x₀⟩, fun x y ↦
      compConnected_toDual (h (OrderDual.ofDual x) (OrderDual.ofDual y))⟩⟩

/-- Any order admitting an element comparable to every element of `X` is connected. -/
theorem IsConnected.of_exists_comparable {X : Type*} [LE X]
    (h : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) : IsConnected X := by
  obtain ⟨x₀, hx₀⟩ := h
  exact ⟨⟨x₀⟩, fun x y ↦ compConnected_trans
    (Relation.EqvGen.rel x x₀ (hx₀ x)) (compConnected_symm (Relation.EqvGen.rel y x₀ (hx₀ y)))⟩
end Connected
end Order

namespace OrderIso
/-- Order connectedness is preserved and reflected by any order isomorphism `e : X ≃o Y`. -/
theorem isConnected_iff {X Y : Type*} [LE X] [LE Y] (e : X ≃o Y) :
    Order.IsConnected X ↔ Order.IsConnected Y := by
  rw [Order.isConnected_iff, Order.isConnected_iff]
  refine ⟨fun ⟨⟨x₀⟩, h⟩ ↦ ⟨⟨e x₀⟩, fun y₁ y₂ ↦ ?_⟩, fun ⟨⟨y₀⟩, h⟩ ↦ ⟨⟨e.symm y₀⟩, fun x₁ x₂ ↦
    (Order.OrderIso.compConnected_iff e).mpr (h (e x₁) (e x₂))⟩⟩
  simpa [e.apply_symm_apply] using
    (Order.OrderIso.compConnected_iff e).mp (h (e.symm y₁) (e.symm y₂))

/-- Order connectedness is preserved and reflected by any order anti-isomorphism `e : X ≃o Yᵒᵈ`. -/
theorem isConnected_dual_iff {X Y : Type*} [LE X] [LE Y] (e : X ≃o Yᵒᵈ) :
    Order.IsConnected X ↔ Order.IsConnected Y :=
  (isConnected_iff e).trans Order.isConnected_orderDual_iff
end OrderIso

namespace Order

section PosetInvolution

/-- An order anti-automorphism `μ : X ≃o Xᵒᵈ` is a *poset involution* if `μ (μ x) = x`. -/
def IsPosetInvolution {X : Type*} [LE X] (μ : X ≃o Xᵒᵈ) : Prop :=
  ∀ x : X, OrderDual.ofDual (μ (OrderDual.ofDual (μ x))) = x

theorem isPosetInvolution_def {X : Type*} [LE X] (μ : X ≃o Xᵒᵈ) :
    IsPosetInvolution μ = ∀ x : X, OrderDual.ofDual (μ (OrderDual.ofDual (μ x))) = x := (rfl)

@[grind =] theorem isPosetInvolution_iff {X : Type*} [LE X] {μ : X ≃o Xᵒᵈ} :
    IsPosetInvolution μ ↔ ∀ x : X, OrderDual.ofDual (μ (OrderDual.ofDual (μ x))) = x := Iff.rfl

theorem isPosetInvolution_iff_antiCompAnti_eq_refl {X : Type*} [LE X] {μ : X ≃o Xᵒᵈ} :
    IsPosetInvolution μ ↔ OrderIso.antiCompAnti μ μ = OrderIso.refl X :=
  ⟨fun h ↦ OrderIso.ext (funext fun x ↦ by simp [h x]),
   fun h x ↦ by simpa using DFunLike.congr_fun h x⟩

theorem IsPosetInvolution.apply_apply {X : Type*} [LE X] {μ : X ≃o Xᵒᵈ}
    (hμ : IsPosetInvolution μ) (x : X) : OrderDual.ofDual (μ (OrderDual.ofDual (μ x))) = x := hμ x

theorem IsPosetInvolution.symm_toDual {X : Type*} [LE X] {μ : X ≃o Xᵒᵈ}
    (hμ : IsPosetInvolution μ) (x : X) : μ.symm (OrderDual.toDual x) = OrderDual.ofDual (μ x) :=
  μ.injective <| by rw [μ.apply_symm_apply]; exact congrArg OrderDual.toDual (hμ x).symm

/-- Fixed points of a poset involution on a partial order form an antichain. -/
theorem IsPosetInvolution.eq_of_le_of_fixed {X : Type*} [PartialOrder X] {μ : X ≃o Xᵒᵈ}
    (hμ : IsPosetInvolution μ) {x y : X}
    (hx : OrderDual.ofDual (μ x) = x) (hy : OrderDual.ofDual (μ y) = y) (hxy : x ≤ y) : x = y := by
  have hsymm : μ.symm (OrderDual.toDual y) ≤ μ.symm (OrderDual.toDual x) :=
    μ.symm.le_iff_le.mpr hxy
  rw [hμ.symm_toDual y, hy, hμ.symm_toDual x, hx] at hsymm; exact le_antisymm hxy hsymm

/-- A Brusamarello--Fornaroli--Santulo trisection of a partial order `X` with respect to
`μ : X ≃o Xᵒᵈ`, decomposing `X` into pairwise disjoint sets `lower`, `upper`, and `fixed`. -/
@[ext] structure PosetInvolutionTrisection {X : Type*} [PartialOrder X] (μ : X ≃o Xᵒᵈ) where
  /-- Downward-closed part `X₁` of the trisection. -/
  lower : Set X
  /-- Upward-closed part `X₂` of the trisection. -/
  upper : Set X
  /-- Fixed-point locus `X₃` of `μ`. -/
  fixed : Set X
  /-- `lower` is a lower set in `X`. -/
  isLowerSet_lower : IsLowerSet lower
  /-- `upper` is an upper set in `X`. -/
  isUpperSet_upper : IsUpperSet upper
  /-- `lower` and `upper` are disjoint. -/
  disjoint_lower_upper : Disjoint lower upper
  /-- `lower` and `fixed` are disjoint. -/
  disjoint_lower_fixed : Disjoint lower fixed
  /-- `upper` and `fixed` are disjoint. -/
  disjoint_upper_fixed : Disjoint upper fixed
  /-- `lower ∪ upper ∪ fixed` covers `X`. -/
  union_eq_univ : lower ∪ upper ∪ fixed = Set.univ
  /-- `μ` sends elements of `lower` into `upper`. -/
  mapsTo_lower : ∀ ⦃x : X⦄, x ∈ lower → OrderDual.ofDual (μ x) ∈ upper
  /-- `μ` sends elements of `upper` into `lower`. -/
  mapsTo_upper : ∀ ⦃x : X⦄, x ∈ upper → OrderDual.ofDual (μ x) ∈ lower
  /-- Membership in `fixed` is equivalent to being fixed by `μ`. -/
  mem_fixed_iff : ∀ x : X, x ∈ fixed ↔ OrderDual.ofDual (μ x) = x

/-- **Brusamarello--Fornaroli--Santulo poset involution trisection**: every partial order `X`
equipped with a poset involution `μ : X ≃o Xᵒᵈ` admits a `PosetInvolutionTrisection μ`. -/
theorem exists_posetInvolutionTrisection {X : Type*} [PartialOrder X] {μ : X ≃o Xᵒᵈ}
    (hμ : IsPosetInvolution μ) : Nonempty (PosetInvolutionTrisection μ) := by
  let f : X → X := fun x ↦ OrderDual.ofDual (μ x)
  have hf_inv : ∀ x : X, f (f x) = x := hμ
  have hf_anti : ∀ {x y : X}, x ≤ y → f y ≤ f x := fun hxy ↦ μ.le_iff_le.mpr hxy
  let ℱ : Set (Set X) := {A : Set X | IsLowerSet A ∧ Disjoint A (f ⁻¹' A)}
  obtain ⟨X₁, ⟨hX₁_low, hX₁_disj⟩, hX₁_max⟩ := zorn_subset ℱ fun c hcℱ hc ↦ by
    refine ⟨⋃₀ c, ⟨fun a b hba ⟨A, hAc, haA⟩ ↦ ⟨A, hAc, (hcℱ hAc).1 hba haA⟩, ?_⟩,
      fun A hAc ↦ Set.subset_sUnion_of_mem hAc⟩
    rw [Set.disjoint_left]; rintro x ⟨A₁, hA₁c, hx₁⟩ ⟨A₂, hA₂c, hx₂⟩
    exact (hc.total hA₁c hA₂c).elim (fun h ↦ Set.disjoint_left.mp (hcℱ hA₂c).2 (h hx₁) hx₂)
      fun h ↦ Set.disjoint_left.mp (hcℱ hA₁c).2 hx₁ (h hx₂)
  let X₂ : Set X := f ⁻¹' X₁
  have hle_of_not_mem : ∀ x : X, x ∉ X₁ → x ∉ X₂ → f x ≤ x := fun x hx₁ hx₂ ↦ by
    have hA_low : IsLowerSet (X₁ ∪ Set.Iic x) := hX₁_low.union (IsLowerSet.Iic x)
    have hnot_disj : ¬ Disjoint (X₁ ∪ Set.Iic x) (f ⁻¹' (X₁ ∪ Set.Iic x)) := fun hdisj ↦
      hx₁ (hX₁_max ⟨hA_low, hdisj⟩ Set.subset_union_left (Or.inr le_rfl))
    obtain ⟨z, hzA, hfzA⟩ := Set.not_disjoint_iff.mp hnot_disj
    rcases hzA with hz₁ | hzx <;> rcases hfzA with hfz₁ | hfzx
    · exact (Set.disjoint_left.mp hX₁_disj hz₁ hfz₁).elim
    · exact (hx₂ (hX₁_low ((hf_anti hfzx).trans_eq (hf_inv z)) hz₁)).elim
    · exact (hx₂ (hX₁_low (hf_anti hzx) hfz₁)).elim
    · exact (hf_anti hzx).trans hfzx
  refine ⟨{
    lower := X₁, upper := X₂, fixed := {x : X | f x = x}
    isLowerSet_lower := hX₁_low, isUpperSet_upper := fun a b hab ha ↦ hX₁_low (hf_anti hab) ha
    disjoint_lower_upper := hX₁_disj
    disjoint_lower_fixed := Set.disjoint_left.mpr fun x hx₁ hx₃ ↦
      Set.disjoint_left.mp hX₁_disj hx₁ (by change f x ∈ X₁; rwa [hx₃])
    disjoint_upper_fixed := Set.disjoint_left.mpr fun x hx₂ hx₃ ↦
      Set.disjoint_left.mp hX₁_disj (by rwa [← hx₃]) hx₂
    union_eq_univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_cases hx₁ : x ∈ X₁; · exact Or.inl (Or.inl hx₁)
      by_cases hx₂ : x ∈ X₂; · exact Or.inl (Or.inr hx₂)
      have hfx₂ : f x ∉ X₂ := fun h ↦ hx₁ (by simpa [X₂, hf_inv x] using h)
      exact Or.inr (le_antisymm (hle_of_not_mem x hx₁ hx₂)
        (by simpa [hf_inv x] using hle_of_not_mem (f x) hx₂ hfx₂))
    mapsTo_lower := fun x hx ↦ by change f (f x) ∈ X₁; rwa [hf_inv x]
    mapsTo_upper := fun _ hx ↦ hx, mem_fixed_iff := fun _ ↦ Iff.rfl }⟩

/-- Canonical choice of a `PosetInvolutionTrisection μ` associated to `hμ : IsPosetInvolution μ`. -/
noncomputable def IsPosetInvolution.trisection {X : Type*} [PartialOrder X] {μ : X ≃o Xᵒᵈ}
    (hμ : IsPosetInvolution μ) : PosetInvolutionTrisection μ :=
  Classical.choice (exists_posetInvolutionTrisection hμ)

namespace PosetInvolutionTrisection
variable {X : Type*} [PartialOrder X] {μ : X ≃o Xᵒᵈ} (T : PosetInvolutionTrisection μ)

/-- Every element of `X` belongs to `lower`, `upper`, or `fixed`. -/
theorem mem_lower_or_mem_upper_or_mem_fixed (x : X) :
    x ∈ T.lower ∨ x ∈ T.upper ∨ x ∈ T.fixed := by
  rcases (T.union_eq_univ ▸ Set.mem_univ x : x ∈ T.lower ∪ T.upper ∪ T.fixed) with (h₁ | h₂) | h₃
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr h₃)

/-- No element of `upper` lies below an element of `lower`. -/
theorem not_le_of_mem_upper_of_mem_lower {x y : X} (hx : x ∈ T.upper) (hy : y ∈ T.lower) :
    ¬ x ≤ y := fun hxy ↦ Set.disjoint_left.mp T.disjoint_lower_upper (T.isLowerSet_lower hxy hy) hx

/-- No element of `upper` lies below an element of `fixed`. -/
theorem not_le_of_mem_upper_of_mem_fixed {x y : X} (hx : x ∈ T.upper) (hy : y ∈ T.fixed) :
    ¬ x ≤ y := fun hxy ↦ Set.disjoint_left.mp T.disjoint_upper_fixed (T.isUpperSet_upper hxy hx) hy

/-- No element of `fixed` lies below an element of `lower`. -/
theorem not_le_of_mem_fixed_of_mem_lower {x y : X} (hx : x ∈ T.fixed) (hy : y ∈ T.lower) :
    ¬ x ≤ y := fun hxy ↦ Set.disjoint_left.mp T.disjoint_lower_fixed (T.isLowerSet_lower hxy hy) hx

/-- Comparable elements of `fixed` are equal. -/
theorem eq_of_le_of_mem_fixed {x y : X} (hx : x ∈ T.fixed) (hy : y ∈ T.fixed) (hxy : x ≤ y) :
    x = y := by
  have hdu : OrderDual.ofDual (μ y) ≤ OrderDual.ofDual (μ x) := μ.le_iff_le.mpr hxy
  rw [(T.mem_fixed_iff y).mp hy, (T.mem_fixed_iff x).mp hx] at hdu; exact le_antisymm hxy hdu

/-- Six-case classification of any comparable pair `x ≤ y` relative to `T`. -/
theorem six_cases_of_le {x y : X} (hxy : x ≤ y) :
    (x ∈ T.lower ∧ y ∈ T.lower) ∨ (x ∈ T.lower ∧ y ∈ T.upper) ∨ (x ∈ T.lower ∧ y ∈ T.fixed) ∨
      (x ∈ T.upper ∧ y ∈ T.upper) ∨ (x ∈ T.fixed ∧ y ∈ T.upper) ∨
      (x ∈ T.fixed ∧ y ∈ T.fixed ∧ x = y) := by
  rcases T.mem_lower_or_mem_upper_or_mem_fixed x with hx₁ | hx₂ | hx₃ <;>
    rcases T.mem_lower_or_mem_upper_or_mem_fixed y with hy₁ | hy₂ | hy₃
  · exact Or.inl ⟨hx₁, hy₁⟩
  · exact Or.inr (Or.inl ⟨hx₁, hy₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx₁, hy₃⟩))
  · exact (T.not_le_of_mem_upper_of_mem_lower hx₂ hy₁ hxy).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx₂, hy₂⟩)))
  · exact (T.not_le_of_mem_upper_of_mem_fixed hx₂ hy₃ hxy).elim
  · exact (T.not_le_of_mem_fixed_of_mem_lower hx₃ hy₁ hxy).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx₃, hy₂⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx₃, hy₃, T.eq_of_le_of_mem_fixed hx₃ hy₃ hxy⟩))))
end PosetInvolutionTrisection
end PosetInvolution
end Order

/-! ### 2. Inner algebra automorphisms, anti-isomorphisms, and involutions -/

namespace AlgEquiv
open _root_.AlgEquiv
section InnerAut
variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- Inner `K`-algebra automorphism `x ↦ u * x * u⁻¹` induced by `u : Aˣ`. -/
def conj (u : Aˣ) : A ≃ₐ[K] A where
  toFun x := (u : A) * x * (↑u⁻¹ : A)
  invFun x := (↑u⁻¹ : A) * x * (u : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by
    calc (u : A) * (x * y) * (↑u⁻¹ : A)
        = (u : A) * x * ((↑u⁻¹ : A) * (u : A)) * y * (↑u⁻¹ : A) := by
          rw [u.inv_mul, mul_one]; simp only [mul_assoc]
      _ = ((u : A) * x * (↑u⁻¹ : A)) * ((u : A) * y * (↑u⁻¹ : A)) := by simp only [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes r (u : A), mul_assoc, u.mul_inv, mul_one]

theorem conj_def (u : Aˣ) (x : A) : conj (K := K) u x = (u : A) * x * (↑u⁻¹ : A) := (rfl)

@[simp, grind =] theorem conj_apply (u : Aˣ) (x : A) :
    conj (K := K) u x = (u : A) * x * (↑u⁻¹ : A) := (rfl)

@[simp, grind =] theorem conj_symm_apply (u : Aˣ) (x : A) :
    (conj (K := K) u).symm x = (↑u⁻¹ : A) * x * (u : A) := (rfl)

@[simp] theorem conj_one : conj (K := K) (1 : Aˣ) = 1 := by ext x; simp

theorem conj_mul (u v : Aˣ) : conj (K := K) (u * v) = conj u * conj v := by ext x; simp [mul_assoc]

theorem conj_inv (u : Aˣ) : conj (K := K) u⁻¹ = (conj u)⁻¹ := by ext x; simp

/-- Group homomorphism `Aˣ →* (A ≃ₐ[K] A)` sending `u` to `AlgEquiv.conj u`. -/
def conjHom : Aˣ →* (A ≃ₐ[K] A) := ⟨⟨conj (K := K), conj_one⟩, conj_mul⟩

theorem conjHom_def : (conjHom (K := K) (A := A) : Aˣ → A ≃ₐ[K] A) = conj (K := K) := (rfl)

@[simp, grind =] theorem conjHom_apply (u : Aˣ) : conjHom (K := K) u = conj u := (rfl)

theorem conj_unitsMap (φ : A ≃ₐ[K] A) (u : Aˣ) :
    conj (K := K) (Units.map φ.toAlgHom.toMonoidHom u) = φ * conj u * φ⁻¹ := by ext x; simp

variable (K A) in
/-- Subgroup of inner `K`-algebra automorphisms inside `A ≃ₐ[K] A`. -/
def innerSubgroup : Subgroup (A ≃ₐ[K] A) := (conjHom (K := K) (A := A)).range

variable (K A) in
theorem innerSubgroup_def : innerSubgroup K A = (conjHom (K := K) (A := A)).range := (rfl)

@[grind =] theorem mem_innerSubgroup_iff {φ : A ≃ₐ[K] A} :
    φ ∈ innerSubgroup K A ↔ ∃ u : Aˣ, conj (K := K) u = φ := Iff.rfl

/-- Predicate asserting that a `K`-algebra automorphism `φ : A ≃ₐ[K] A` is inner. -/
def IsInner (φ : A ≃ₐ[K] A) : Prop := φ ∈ innerSubgroup K A

theorem isInner_def (φ : A ≃ₐ[K] A) : IsInner φ = (φ ∈ innerSubgroup K A) := (rfl)

@[grind =] theorem isInner_iff {φ : A ≃ₐ[K] A} :
    IsInner φ ↔ ∃ u : Aˣ, φ = conj (K := K) u := by
  simp [IsInner, mem_innerSubgroup_iff, eq_comm]

theorem isInner_conj (u : Aˣ) : IsInner (conj (K := K) u) := ⟨u, rfl⟩

/-- The inner automorphism subgroup is normal in `A ≃ₐ[K] A`. -/
instance instNormalInnerSubgroup : (innerSubgroup K A).Normal where
  conj_mem := by rintro _ ⟨u, rfl⟩ φ; exact ⟨Units.map φ.toAlgHom.toMonoidHom u, conj_unitsMap φ u⟩

/-- Conjugation by `u : Aˣ` is `1` iff `u` belongs to `Subalgebra.center K A`. -/
theorem conj_eq_one_iff {u : Aˣ} : conj (K := K) u = 1 ↔ (u : A) ∈ Subalgebra.center K A := by
  rw [Subalgebra.mem_center_iff, AlgEquiv.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx : (u : A) * x * (↑u⁻¹ : A) = x := by simpa using h x
    calc x * (u : A) = ((u : A) * x * (↑u⁻¹ : A)) * (u : A) := by rw [hx]
      _ = (u : A) * x := by simp [mul_assoc]
  · simp only [conj_apply, _root_.AlgEquiv.one_apply]; rw [← h x, mul_assoc, u.mul_inv, mul_one]

/-- Two units `a, b : Aˣ` induce the same inner automorphism iff `a * b⁻¹` is central. -/
theorem conj_eq_conj_iff_mem_center {a b : Aˣ} :
    conj (K := K) a = conj b ↔ (↑(a * b⁻¹) : A) ∈ Subalgebra.center K A := by
  rw [← mul_inv_eq_one, ← conj_inv, ← conj_mul, conj_eq_one_iff]
end InnerAut

section InnerAutRing
variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- Over a ring `A`, `conj a = conj b` iff `a * b⁻¹` lies in `Subring.center A`. -/
theorem conj_eq_conj_iff_mem_subring_center {a b : Aˣ} :
    conj (K := K) a = conj b ↔ (↑(a * b⁻¹) : A) ∈ Subring.center A := by
  rw [conj_eq_conj_iff_mem_center, Subalgebra.mem_center_iff, Subring.mem_center_iff]
end InnerAutRing

section AntiIsoHelpers
variable {K A B C : Type*} [CommSemiring K] [Semiring A] [Semiring B] [Semiring C]
  [Algebra K A] [Algebra K B] [Algebra K C]

/-- Compose `φ₁ : A ≃ₐ[K] Bᵐᵒᵖ` and `φ₂ : B ≃ₐ[K] Cᵐᵒᵖ` into `A ≃ₐ[K] C`. -/
def antiCompAnti (φ₁ : A ≃ₐ[K] Bᵐᵒᵖ) (φ₂ : B ≃ₐ[K] Cᵐᵒᵖ) : A ≃ₐ[K] C :=
  φ₁.trans ((AlgEquiv.op φ₂).trans (AlgEquiv.opOp K C).symm)

theorem antiCompAnti_def (φ₁ : A ≃ₐ[K] Bᵐᵒᵖ) (φ₂ : B ≃ₐ[K] Cᵐᵒᵖ) :
    antiCompAnti φ₁ φ₂ = φ₁.trans ((AlgEquiv.op φ₂).trans (AlgEquiv.opOp K C).symm) := (rfl)

@[simp, grind =] theorem antiCompAnti_apply (φ₁ : A ≃ₐ[K] Bᵐᵒᵖ) (φ₂ : B ≃ₐ[K] Cᵐᵒᵖ) (a : A) :
    antiCompAnti φ₁ φ₂ a = (φ₂ (φ₁ a).unop).unop := (rfl)

@[simp, grind =] theorem antiCompAnti_symm_apply (φ₁ : A ≃ₐ[K] Bᵐᵒᵖ) (φ₂ : B ≃ₐ[K] Cᵐᵒᵖ) (c : C) :
    (antiCompAnti φ₁ φ₂).symm c = φ₁.symm (MulOpposite.op (φ₂.symm (MulOpposite.op c))) := (rfl)

/-- Invert `φ : A ≃ₐ[K] Bᵐᵒᵖ` to `B ≃ₐ[K] Aᵐᵒᵖ` sending `b ↦ op (φ.symm (op b))`. -/
def antiSymm (φ : A ≃ₐ[K] Bᵐᵒᵖ) : B ≃ₐ[K] Aᵐᵒᵖ := (AlgEquiv.opOp K B).trans (AlgEquiv.op φ.symm)

theorem antiSymm_def (φ : A ≃ₐ[K] Bᵐᵒᵖ) :
    antiSymm φ = (AlgEquiv.opOp K B).trans (AlgEquiv.op φ.symm) := (rfl)

@[simp, grind =] theorem antiSymm_apply (φ : A ≃ₐ[K] Bᵐᵒᵖ) (b : B) :
    antiSymm φ b = MulOpposite.op (φ.symm (MulOpposite.op b)) := (rfl)

@[simp, grind =] theorem antiSymm_symm_apply (φ : A ≃ₐ[K] Bᵐᵒᵖ) (a : Aᵐᵒᵖ) :
    (antiSymm φ).symm a = (φ a.unop).unop := (rfl)
end AntiIsoHelpers

section Involution
variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- A `K`-algebra anti-automorphism `φ : A ≃ₐ[K] Aᵐᵒᵖ` is an *involution* if applying `φ` twice
returns `x` for all `x : A`. -/
def IsInvolution (φ : A ≃ₐ[K] Aᵐᵒᵖ) : Prop := ∀ x : A, (φ (φ x).unop).unop = x

theorem isInvolution_def (φ : A ≃ₐ[K] Aᵐᵒᵖ) :
    IsInvolution φ = ∀ x : A, (φ (φ x).unop).unop = x := (rfl)

@[grind =] theorem isInvolution_iff {φ : A ≃ₐ[K] Aᵐᵒᵖ} :
    IsInvolution φ ↔ ∀ x : A, (φ (φ x).unop).unop = x := Iff.rfl

theorem isInvolution_iff_antiAutSq_eq_refl {φ : A ≃ₐ[K] Aᵐᵒᵖ} :
    IsInvolution φ ↔ φ.antiAutSq = AlgEquiv.refl :=
  ⟨fun h ↦ AlgEquiv.ext fun x ↦ by simp [h x], fun h x ↦ by simpa using DFunLike.congr_fun h x⟩

theorem IsInvolution.apply_apply {φ : A ≃ₐ[K] Aᵐᵒᵖ} (hφ : IsInvolution φ) (x : A) :
    (φ (φ x).unop).unop = x := hφ x

theorem IsInvolution.symm_op_eq {φ : A ≃ₐ[K] Aᵐᵒᵖ} (hφ : IsInvolution φ) (x : A) :
    φ.symm (MulOpposite.op x) = (φ x).unop :=
  φ.injective <| by rw [φ.apply_symm_apply]; exact MulOpposite.unop_injective (hφ x).symm

/-- Transport a unit `u : Aˣ` along `φ : A ≃ₐ[K] Aᵐᵒᵖ` to `(φ u).unop`. -/
def antiAutUnit (φ : A ≃ₐ[K] Aᵐᵒᵖ) (u : Aˣ) : Aˣ where
  val := (φ (u : A)).unop
  inv := (φ (↑u⁻¹ : A)).unop
  val_inv := by rw [← MulOpposite.unop_mul, ← map_mul, u.inv_mul, map_one, MulOpposite.unop_one]
  inv_val := by rw [← MulOpposite.unop_mul, ← map_mul, u.mul_inv, map_one, MulOpposite.unop_one]

theorem antiAutUnit_def (φ : A ≃ₐ[K] Aᵐᵒᵖ) (u : Aˣ) :
    (antiAutUnit φ u : A) = (φ (u : A)).unop ∧
      (↑(antiAutUnit φ u)⁻¹ : A) = (φ (↑u⁻¹ : A)).unop := ⟨rfl, rfl⟩

@[simp, grind =] theorem val_antiAutUnit (φ : A ≃ₐ[K] Aᵐᵒᵖ) (u : Aˣ) :
    (antiAutUnit φ u : A) = (φ (u : A)).unop := (rfl)

@[simp, grind =] theorem val_inv_antiAutUnit (φ : A ≃ₐ[K] Aᵐᵒᵖ) (u : Aˣ) :
    (↑(antiAutUnit φ u)⁻¹ : A) = (φ (↑u⁻¹ : A)).unop := (rfl)

theorem antiAutUnit_mul (φ : A ≃ₐ[K] Aᵐᵒᵖ) (u v : Aˣ) :
    antiAutUnit φ (u * v) = antiAutUnit φ v * antiAutUnit φ u := by ext; simp

theorem antiAutUnit_inv (φ : A ≃ₐ[K] Aᵐᵒᵖ) (u : Aˣ) :
    antiAutUnit φ u⁻¹ = (antiAutUnit φ u)⁻¹ := by ext; simp

theorem IsInvolution.antiAutUnit_antiAutUnit {φ : A ≃ₐ[K] Aᵐᵒᵖ} (hφ : IsInvolution φ) (u : Aˣ) :
    antiAutUnit φ (antiAutUnit φ u) = u := Units.ext (hφ (u : A))

/-- Twisting an involution `φ` by `a : Aˣ` yields an involution iff
`conj a = conj (antiAutUnit φ a)`. -/
theorem isInvolution_conjAntiAut_iff {φ : A ≃ₐ[K] Aᵐᵒᵖ} (hφ : IsInvolution φ) (a : Aˣ) :
    IsInvolution (φ.conjAntiAut a) ↔ conj (K := K) a = conj (antiAutUnit φ a) := by
  have hsq : ∀ x : A, ((φ.conjAntiAut a) ((φ.conjAntiAut a) x).unop).unop =
      (conj (K := K) a * (conj (K := K) (antiAutUnit φ a))⁻¹) x := fun x ↦ by
    simp only [unop_conjAntiAut_apply, map_mul, MulOpposite.unop_mul, hφ x,
      _root_.AlgEquiv.mul_apply, coe_inv, conj_symm_apply, conj_apply, val_antiAutUnit,
      val_inv_antiAutUnit, mul_assoc]
  rw [isInvolution_iff, ← mul_inv_eq_one, AlgEquiv.ext_iff]
  exact forall_congr' fun x ↦ by rw [hsq x, _root_.AlgEquiv.one_apply]

/-- Inner-equivalence characterization of anti-automorphisms: `φ` and `ψ` are intertwined by
`conj u` iff `φ = ψ.conjAntiAut (v * antiAutUnit ψ v)` for some `v : Aˣ`. -/
theorem exists_conj_intertwine_iff_exists_conjAntiAut (φ ψ : A ≃ₐ[K] Aᵐᵒᵖ) :
    (∃ u : Aˣ, ∀ x : A, conj (K := K) u (φ x).unop = (ψ (conj (K := K) u x)).unop) ↔
      ∃ v : Aˣ, φ = ψ.conjAntiAut (v * antiAutUnit ψ v) := by
  constructor
  · rintro ⟨u, hu⟩; refine ⟨u⁻¹, AlgEquiv.ext fun x ↦ MulOpposite.unop_injective ?_⟩
    have hx := hu x; simp only [conj_apply, map_mul, MulOpposite.unop_mul] at hx
    rw [unop_conjAntiAut_apply, mul_inv_rev, Units.val_mul, Units.val_mul, val_antiAutUnit,
      inv_inv, val_inv_antiAutUnit, inv_inv]
    calc (φ x).unop = (↑u⁻¹ : A) * ((u : A) * (φ x).unop * (↑u⁻¹ : A)) * (u : A) := by
          simp [mul_assoc]
      _ = (↑u⁻¹ : A) * ((ψ (↑u⁻¹ : A)).unop * ((ψ x).unop * (ψ (u : A)).unop)) * (u : A) := by
          rw [hx]
      _ = (↑u⁻¹ : A) * (ψ (↑u⁻¹ : A)).unop * (ψ x).unop * ((ψ (u : A)).unop * (u : A)) := by
          simp only [mul_assoc]
  · rintro ⟨v, rfl⟩; refine ⟨v⁻¹, fun x ↦ ?_⟩
    simp only [conj_apply, unop_conjAntiAut_apply, mul_inv_rev, Units.val_mul, val_antiAutUnit,
      val_inv_antiAutUnit, inv_inv, map_mul, MulOpposite.unop_mul, mul_assoc, v.mul_inv_cancel_left]
    rw [v.inv_mul_cancel_left, v.inv_mul, mul_one]

/-- For any involution `ψ` and `v : Aˣ`, `ψ.conjAntiAut (v * antiAutUnit ψ v)` is an involution. -/
theorem IsInvolution.conjAntiAut_mul_antiAutUnit {ψ : A ≃ₐ[K] Aᵐᵒᵖ} (hψ : IsInvolution ψ)
    (v : Aˣ) : IsInvolution (ψ.conjAntiAut (v * antiAutUnit ψ v)) := by
  rw [isInvolution_conjAntiAut_iff hψ, antiAutUnit_mul, hψ.antiAutUnit_antiAutUnit]
end Involution

section InvolutionRing
variable {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]

/-- If `φ` is an involution and `(φ a).unop = ±a`, then `φ.conjAntiAut a` is an involution. -/
theorem isInvolution_conjAntiAut_of_eq_or_eq_neg {φ : A ≃ₐ[K] Aᵐᵒᵖ} (hφ : IsInvolution φ)
    {a : Aˣ} (ha : (φ (a : A)).unop = a ∨ (φ (a : A)).unop = -(a : A)) :
    IsInvolution (φ.conjAntiAut a) := by
  rw [isInvolution_conjAntiAut_iff hφ]; ext x
  rcases ha with ha | ha
  · rw [show antiAutUnit φ a = a from Units.ext ha]
  · rw [show antiAutUnit φ a = -a from Units.ext ha]; simp
end InvolutionRing

section InvolutionCentralField
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]

/-- Over a central `K`-algebra `A` over a field `K`, if `φ` and `φ.conjAntiAut a` are involutions,
then `(φ a).unop = a` or `(φ a).unop = -a`. -/
theorem eq_or_eq_neg_of_isInvolution_conjAntiAut {φ : A ≃ₐ[K] Aᵐᵒᵖ} {a : Aˣ}
    (hφ : IsInvolution φ) (ha : IsInvolution (φ.conjAntiAut a)) :
    (φ (a : A)).unop = a ∨ (φ (a : A)).unop = -(a : A) := by
  by_cases hnt : Nontrivial A
  · have hconj : conj (K := K) (antiAutUnit φ a) = conj a :=
      ((isInvolution_conjAntiAut_iff hφ a).mp ha).symm
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp
      (Algebra.IsCentral.out (conj_eq_conj_iff_mem_center.mp hconj))
    have hc' : algebraMap K A c = (φ (a : A)).unop * (↑a⁻¹ : A) := by simpa [Units.val_mul] using hc
    have hφa : (φ (a : A)).unop = c • (a : A) := by
      calc (φ (a : A)).unop = ((φ (a : A)).unop * (↑a⁻¹ : A)) * (a : A) := by simp [mul_assoc]
        _ = algebraMap K A c * (a : A) := by rw [← hc']
        _ = c • (a : A) := (Algebra.smul_def c (a : A)).symm
    have hsq_a : (c ^ 2) • (a : A) = (a : A) := by
      calc (c ^ 2) • (a : A) = c • (c • (a : A)) := by rw [sq, mul_smul]
        _ = c • (φ (a : A)).unop := by rw [← hφa]
        _ = (φ (c • (a : A))).unop := by rw [map_smul, MulOpposite.unop_smul]
        _ = (a : A) := by rw [← hφa, hφ (a : A)]
    have hmap_zero : algebraMap K A (c ^ 2 - 1) = algebraMap K A 0 := by
      rw [map_zero]
      have hmul : algebraMap K A (c ^ 2 - 1) * (a : A) = 0 := by
        rw [← Algebra.smul_def, sub_smul, hsq_a, one_smul, sub_self]
      calc algebraMap K A (c ^ 2 - 1)
          = (algebraMap K A (c ^ 2 - 1) * (a : A)) * (↑a⁻¹ : A) := by simp [mul_assoc]
        _ = 0 := by rw [hmul, zero_mul]
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp ((algebraMap K A).injective hmap_zero)) with rfl | rfl
    · exact Or.inl (by simpa using hφa)
    · exact Or.inr (by simpa using hφa)
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Or.inl (Subsingleton.elim _ _)
end InvolutionCentralField
end AlgEquiv

/-! ### 3. Semilinear and anti-semilinear bimodule maps -/

namespace Bimodule
section Defs
variable {R S T M N P : Type*} [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module Rᵐᵒᵖ M] [Module S N] [Module Sᵐᵒᵖ N] [Module T P] [Module Tᵐᵒᵖ P]

/-- An additive map `V : M →+ N` is *`β`-semilinear* along `β : R →+* S` if
`V (op r₂ • (r₁ • m)) = op (β r₂) • (β r₁ • V m)`. -/
def IsSemilinear (β : R →+* S) (V : M →+ N) : Prop :=
  ∀ (r₁ r₂ : R) (m : M), V (MulOpposite.op r₂ • (r₁ • m)) = MulOpposite.op (β r₂) • (β r₁ • V m)

theorem isSemilinear_def (β : R →+* S) (V : M →+ N) :
    IsSemilinear β V = ∀ (r₁ r₂ : R) (m : M),
      V (MulOpposite.op r₂ • (r₁ • m)) = MulOpposite.op (β r₂) • (β r₁ • V m) := (rfl)

@[grind =] theorem isSemilinear_iff {β : R →+* S} {V : M →+ N} :
    IsSemilinear β V ↔ ∀ (r₁ r₂ : R) (m : M),
      V (MulOpposite.op r₂ • (r₁ • m)) = MulOpposite.op (β r₂) • (β r₁ • V m) := Iff.rfl

theorem IsSemilinear.map_smul_left {β : R →+* S} {V : M →+ N} (hV : IsSemilinear β V)
    (r : R) (m : M) : V (r • m) = β r • V m := by simpa using hV r 1 m

theorem IsSemilinear.map_op_smul_right {β : R →+* S} {V : M →+ N} (hV : IsSemilinear β V)
    (r : R) (m : M) : V (MulOpposite.op r • m) = MulOpposite.op (β r) • V m := by
  simpa using hV 1 r m

theorem IsSemilinear.of_left_right {β : R →+* S} {V : M →+ N}
    (hleft : ∀ (r : R) (m : M), V (r • m) = β r • V m)
    (hright : ∀ (r : R) (m : M), V (MulOpposite.op r • m) = MulOpposite.op (β r) • V m) :
    IsSemilinear β V := fun r₁ r₂ m ↦ by rw [hright r₂ (r₁ • m), hleft r₁ m]

/-- An additive map `V : M →+ N` is *`β`-anti-semilinear* along `β : R →+* Sᵐᵒᵖ` if
`V (op r₂ • (r₁ • m)) = op (β r₁).unop • ((β r₂).unop • V m)`. -/
def IsAntiSemilinear (β : R →+* Sᵐᵒᵖ) (V : M →+ N) : Prop :=
  ∀ (r₁ r₂ : R) (m : M),
    V (MulOpposite.op r₂ • (r₁ • m)) = MulOpposite.op (β r₁).unop • ((β r₂).unop • V m)

theorem isAntiSemilinear_def (β : R →+* Sᵐᵒᵖ) (V : M →+ N) :
    IsAntiSemilinear β V = ∀ (r₁ r₂ : R) (m : M),
      V (MulOpposite.op r₂ • (r₁ • m)) = MulOpposite.op (β r₁).unop • ((β r₂).unop • V m) := (rfl)

@[grind =] theorem isAntiSemilinear_iff {β : R →+* Sᵐᵒᵖ} {V : M →+ N} :
    IsAntiSemilinear β V ↔ ∀ (r₁ r₂ : R) (m : M),
      V (MulOpposite.op r₂ • (r₁ • m)) = MulOpposite.op (β r₁).unop • ((β r₂).unop • V m) := Iff.rfl

theorem IsAntiSemilinear.map_smul_left {β : R →+* Sᵐᵒᵖ} {V : M →+ N} (hV : IsAntiSemilinear β V)
    (r : R) (m : M) : V (r • m) = MulOpposite.op (β r).unop • V m := by simpa using hV r 1 m

theorem IsAntiSemilinear.map_op_smul_right {β : R →+* Sᵐᵒᵖ} {V : M →+ N}
    (hV : IsAntiSemilinear β V) (r : R) (m : M) : V (MulOpposite.op r • m) = (β r).unop • V m := by
  simpa using hV 1 r m

theorem IsAntiSemilinear.of_left_right [SMulCommClass S Sᵐᵒᵖ N] {β : R →+* Sᵐᵒᵖ} {V : M →+ N}
    (hleft : ∀ (r : R) (m : M), V (r • m) = MulOpposite.op (β r).unop • V m)
    (hright : ∀ (r : R) (m : M), V (MulOpposite.op r • m) = (β r).unop • V m) :
    IsAntiSemilinear β V := fun r₁ r₂ m ↦ by rw [hright r₂ (r₁ • m), hleft r₁ m, smul_comm]

/-- Composition of two semilinear bimodule maps is semilinear (`SL ∘ SL → SL`). -/
theorem IsSemilinear.comp {β₁ : R →+* S} {β₂ : S →+* T} {V₁ : M →+ N} {V₂ : N →+ P}
    (h₂ : IsSemilinear β₂ V₂) (h₁ : IsSemilinear β₁ V₁) :
    IsSemilinear (β₂.comp β₁) (V₂.comp V₁) := fun r₁ r₂ m ↦ by
  simp only [AddMonoidHom.comp_apply, RingHom.comp_apply, h₁ r₁ r₂ m, h₂ (β₁ r₁) (β₁ r₂) (V₁ m)]

/-- Composition of two anti-semilinear bimodule maps is semilinear (`ASL ∘ ASL → SL`). -/
theorem IsAntiSemilinear.comp {φ₁ : R →+* Sᵐᵒᵖ} {φ₂ : S →+* Tᵐᵒᵖ} {V₁ : M →+ N} {V₂ : N →+ P}
    (h₂ : IsAntiSemilinear φ₂ V₂) (h₁ : IsAntiSemilinear φ₁ V₁) :
    IsSemilinear ((RingEquiv.opOp T).symm.toRingHom.comp ((RingHom.op φ₂).comp φ₁))
      (V₂.comp V₁) := fun r₁ r₂ m ↦ by
  simp only [AddMonoidHom.comp_apply, h₁ r₁ r₂ m, h₂ (φ₁ r₂).unop (φ₁ r₁).unop (V₁ m)]; rfl

/-- Postcomposing an anti-semilinear map with a semilinear map is anti-semilinear (`SL ∘ ASL`). -/
theorem IsSemilinear.comp_antiSemilinear {φ : R →+* Sᵐᵒᵖ} {β : S →+* T}
    {V₁ : M →+ N} {V₂ : N →+ P} (h₂ : IsSemilinear β V₂) (h₁ : IsAntiSemilinear φ V₁) :
    IsAntiSemilinear ((RingHom.op β).comp φ) (V₂.comp V₁) := fun r₁ r₂ m ↦ by
  simp only [AddMonoidHom.comp_apply, h₁ r₁ r₂ m, h₂ (φ r₂).unop (φ r₁).unop (V₁ m)]; rfl

/-- Precomposing an anti-semilinear map with a semilinear map is anti-semilinear (`ASL ∘ SL`). -/
theorem IsAntiSemilinear.comp_semilinear {β : R →+* S} {φ : S →+* Tᵐᵒᵖ}
    {V₁ : M →+ N} {V₂ : N →+ P} (h₂ : IsAntiSemilinear φ V₂) (h₁ : IsSemilinear β V₁) :
    IsAntiSemilinear (φ.comp β) (V₂.comp V₁) := fun r₁ r₂ m ↦ by
  simp only [AddMonoidHom.comp_apply, RingHom.comp_apply, h₁ r₁ r₂ m, h₂ (β r₁) (β r₂) (V₁ m)]

/-- The inverse of a semilinear additive equivalence along a ring isomorphism is semilinear. -/
theorem IsSemilinear.symm {η : R ≃+* S} {e : M ≃+ N}
    (he : IsSemilinear η.toRingHom e.toAddMonoidHom) :
    IsSemilinear η.symm.toRingHom e.symm.toAddMonoidHom := fun s₁ s₂ n ↦
  e.injective <| by simpa using (he (η.symm s₁) (η.symm s₂) (e.symm n)).symm

/-- The inverse of an anti-semilinear additive equivalence is anti-semilinear. -/
theorem IsAntiSemilinear.symm {φ : R ≃+* Sᵐᵒᵖ} {e : M ≃+ N}
    (he : IsAntiSemilinear φ.toRingHom e.toAddMonoidHom) :
    IsAntiSemilinear ((RingEquiv.opOp S).trans (RingEquiv.op φ.symm)).toRingHom
      e.symm.toAddMonoidHom := fun s₁ s₂ n ↦
  e.injective <| by
    simpa using (he (φ.symm (MulOpposite.op s₂)) (φ.symm (MulOpposite.op s₁)) (e.symm n)).symm
end Defs

section AlgEquivSymm
variable {K R S M N : Type*} [CommSemiring K] [Semiring R] [Semiring S]
  [AddCommMonoid M] [AddCommMonoid N] [Algebra K R] [Algebra K S] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [Module S N] [Module Sᵐᵒᵖ N]

/-- `AlgEquiv`/`LinearEquiv` specialization of `Bimodule.IsSemilinear.symm`. -/
theorem IsSemilinear.symm_alg {η : R ≃ₐ[K] S} {T : M ≃ₗ[K] N}
    (hT : IsSemilinear η.toRingHom T.toAddMonoidHom) :
    IsSemilinear η.symm.toRingHom T.symm.toAddMonoidHom :=
  IsSemilinear.symm (η := η.toRingEquiv) (e := T.toAddEquiv) hT

/-- `AlgEquiv`/`LinearEquiv` specialization of `Bimodule.IsAntiSemilinear.symm`. -/
theorem IsAntiSemilinear.symm_alg {φ : R ≃ₐ[K] Sᵐᵒᵖ} {L : M ≃ₗ[K] N}
    (hL : IsAntiSemilinear φ.toRingHom L.toAddMonoidHom) :
    IsAntiSemilinear (AlgEquiv.antiSymm φ).toRingHom L.symm.toAddMonoidHom :=
  IsAntiSemilinear.symm (φ := φ.toRingEquiv) (e := L.toAddEquiv) hL
end AlgEquivSymm
end Bimodule

/-! ### 4. Inner bimodule derivations -/

namespace BimoduleDerivation
section Inner
variable (K : Type*) {A M : Type*} [CommSemiring K] [Semiring A] [AddCommGroup M]
  [Algebra K A] [Module K M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]

/-- Inner `K`-bimodule derivation `a ↦ a • m - MulOpposite.op a • m` associated to `m : M`. -/
def inner (m : M) : TauCeti.BimoduleDerivation K A M where
  toLinearMap :=
    { toFun a := a • m - MulOpposite.op a • m
      map_add' a b := by rw [add_smul, MulOpposite.op_add, add_smul, add_sub_add_comm]
      map_smul' c a := by simp only [RingHom.id_apply, MulOpposite.op_smul, smul_assoc, smul_sub] }
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (a * b) • m - MulOpposite.op (a * b) • m =
      a • (b • m - MulOpposite.op b • m) + MulOpposite.op b • (a • m - MulOpposite.op a • m)
    rw [mul_smul, MulOpposite.op_mul, mul_smul, smul_sub, smul_sub, smul_comm a (MulOpposite.op b)]
    abel

theorem inner_def (m : M) (a : A) : inner K (A := A) m a = a • m - MulOpposite.op a • m := (rfl)

@[simp, grind =] theorem inner_apply (m : M) (a : A) :
    inner K (A := A) m a = a • m - MulOpposite.op a • m := (rfl)

/-- `K`-linear map `M →ₗ[K] BimoduleDerivation K A M` sending `m` to `inner K m`. -/
def innerLinearMap : M →ₗ[K] TauCeti.BimoduleDerivation K A M where
  toFun := inner K
  map_add' m₁ m₂ := by
    ext a; change a • (m₁ + m₂) - MulOpposite.op a • (m₁ + m₂) = _
    rw [smul_add, smul_add, add_sub_add_comm]; rfl
  map_smul' c m := by
    ext a; change a • (c • m) - MulOpposite.op a • (c • m) = c • (a • m - MulOpposite.op a • m)
    rw [smul_sub, smul_comm a c m, smul_comm (MulOpposite.op a) c m]

theorem innerLinearMap_def (m : M) : innerLinearMap K (A := A) m = inner K m := (rfl)

@[simp, grind =] theorem innerLinearMap_apply (m : M) :
    innerLinearMap K (A := A) m = inner K m := (rfl)

variable (A M) in
/-- Submodule of inner `K`-bimodule derivations inside `BimoduleDerivation K A M`. -/
def innerSubmodule : Submodule K (TauCeti.BimoduleDerivation K A M) :=
  LinearMap.range (innerLinearMap K (A := A) (M := M))

variable (A M) in
theorem innerSubmodule_def :
    innerSubmodule K A M = LinearMap.range (innerLinearMap K (A := A) (M := M)) := (rfl)

@[grind =] theorem mem_innerSubmodule_iff {D : TauCeti.BimoduleDerivation K A M} :
    D ∈ innerSubmodule K A M ↔ ∃ m : M, inner K m = D := Iff.rfl
end Inner
end BimoduleDerivation

/-! ### 5. Noncommutative `TrivSqZeroExt`: center, Peirce conjugation, lifts, and decompositions -/

namespace TrivSqZeroExt
open _root_.TrivSqZeroExt
section Center

/-- Membership criterion for `Subalgebra.center K (TrivSqZeroExt R M)`. -/
theorem mem_subalgebra_center_iff {K R M : Type*} [CommSemiring K] [Semiring R] [AddCommMonoid M]
    [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M] {x : TrivSqZeroExt R M} :
    x ∈ Subalgebra.center K (TrivSqZeroExt R M) ↔
      x.fst ∈ Subalgebra.center K R ∧ (∀ n : M, x.fst • n = MulOpposite.op x.fst • n) ∧
        (∀ s : R, s • x.snd = MulOpposite.op s • x.snd) := by
  rw [Subalgebra.mem_center_iff, Subalgebra.mem_center_iff]
  refine ⟨fun hx ↦ ⟨fun s ↦ congrArg fst (hx (inl s)),
      fun n ↦ by simpa using (congrArg snd (hx (inr n))).symm,
      fun s ↦ by simpa using congrArg snd (hx (inl s))⟩, ?_⟩
  rintro ⟨hfst, hM, hR⟩ y; ext; · exact hfst y.fst
  · dsimp only [snd_mul]; rw [hR y.fst, ← hM y.snd, add_comm]

/-- Membership criterion for `Subring.center (TrivSqZeroExt R M)`. -/
theorem mem_center_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] {x : TrivSqZeroExt R M} :
    x ∈ Subring.center (TrivSqZeroExt R M) ↔
      x.fst ∈ Subring.center R ∧ (∀ n : M, x.fst • n = MulOpposite.op x.fst • n) ∧
        (∀ s : R, s • x.snd = MulOpposite.op s • x.snd) := by
  simpa only [Subalgebra.mem_center_iff, Subring.mem_center_iff] using
    (mem_subalgebra_center_iff (K := ℕ) (R := R) (M := M) (x := x))
end Center

section PeirceIdempotentBasic
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]

/-- If `E : TrivSqZeroExt R M` is idempotent, then `E.fst : R` is idempotent. -/
theorem isIdempotentElem_fst {E : TrivSqZeroExt R M} (hE : IsIdempotentElem E) :
    IsIdempotentElem E.fst := by change E.fst * E.fst = E.fst; rw [← fst_mul, hE.eq]

/-- If `E : TrivSqZeroExt R M` is idempotent, then `E.fst • E.snd + op E.fst • E.snd = E.snd`. -/
theorem fst_smul_snd_add_op_fst_smul_snd {E : TrivSqZeroExt R M} (hE : IsIdempotentElem E) :
    E.fst • E.snd + MulOpposite.op E.fst • E.snd = E.snd := congrArg snd hE.eq
end PeirceIdempotentBasic

section PeirceIdempotent
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- If `E : TrivSqZeroExt R M` is idempotent, then `E.fst • (op E.fst • E.snd) = 0`. -/
theorem fst_smul_op_fst_smul_snd_eq_zero {E : TrivSqZeroExt R M} (hE : IsIdempotentElem E) :
    E.fst • (MulOpposite.op E.fst • E.snd) = 0 := by
  have he : E.fst * E.fst = E.fst := isIdempotentElem_fst hE
  have hsum : E.fst • (MulOpposite.op E.fst • (E.fst • E.snd + MulOpposite.op E.fst • E.snd)) =
      E.fst • (MulOpposite.op E.fst • E.snd) :=
    congrArg (fun m ↦ E.fst • (MulOpposite.op E.fst • m)) (fst_smul_snd_add_op_fst_smul_snd hE)
  rw [smul_add, smul_add, ← smul_comm E.fst (MulOpposite.op E.fst) E.snd, ← mul_smul, he,
    ← mul_smul, ← MulOpposite.op_mul, he] at hsum
  exact add_left_cancel (hsum.trans (add_zero _).symm)

variable (E : TrivSqZeroExt R M) (hE : IsIdempotentElem E)

/-- Characteristic-free Peirce conjugating unit `1 + inr (2 • (op E.fst • E.snd) - E.snd)`. -/
def peirceConjUnit : (TrivSqZeroExt R M)ˣ where
  val := 1 + inr (2 • (MulOpposite.op E.fst • E.snd) - E.snd)
  inv := 1 + inr (E.snd - 2 • (MulOpposite.op E.fst • E.snd))
  val_inv := by
    have hsum := fst_smul_snd_add_op_fst_smul_snd hE
    ext; · simp
    · simp only [snd_mul, fst_add, fst_one, fst_inr, add_zero, snd_add, snd_one, snd_inr, zero_add,
        one_smul, MulOpposite.op_one]; conv_lhs => rw [← hsum]
      abel
  inv_val := by
    ext; · simp
    · simp only [snd_mul, fst_add, fst_one, fst_inr, add_zero, snd_add, snd_one, snd_inr, zero_add,
        one_smul, MulOpposite.op_one]; abel

theorem peirceConjUnit_def :
    (peirceConjUnit E hE : TrivSqZeroExt R M) =
      1 + inr (2 • (MulOpposite.op E.fst • E.snd) - E.snd) ∧
    (((peirceConjUnit E hE)⁻¹ : (TrivSqZeroExt R M)ˣ) : TrivSqZeroExt R M) =
      1 + inr (E.snd - 2 • (MulOpposite.op E.fst • E.snd)) := ⟨rfl, rfl⟩

@[simp, grind =] theorem val_peirceConjUnit :
    (peirceConjUnit E hE : TrivSqZeroExt R M) =
      1 + inr (2 • (MulOpposite.op E.fst • E.snd) - E.snd) := (rfl)

@[simp, grind =] theorem val_inv_peirceConjUnit :
    (((peirceConjUnit E hE)⁻¹ : (TrivSqZeroExt R M)ˣ) : TrivSqZeroExt R M) =
      1 + inr (E.snd - 2 • (MulOpposite.op E.fst • E.snd)) := (rfl)

/-- **Peirce idempotent conjugation in `TrivSqZeroExt R M`**: every idempotent `E` satisfies
`peirceConjUnit E hE * inl E.fst * (peirceConjUnit E hE)⁻¹ = E`. -/
theorem peirceConjUnit_mul_inl_fst_mul_inv :
    (peirceConjUnit E hE : TrivSqZeroExt R M) * inl E.fst *
      (((peirceConjUnit E hE)⁻¹ : (TrivSqZeroExt R M)ˣ) : TrivSqZeroExt R M) = E := by
  have he : E.fst * E.fst = E.fst := isIdempotentElem_fst hE
  have hsum := fst_smul_snd_add_op_fst_smul_snd hE
  have hzero := fst_smul_op_fst_smul_snd_eq_zero hE
  ext; · simp
  · simp only [val_peirceConjUnit, val_inv_peirceConjUnit, snd_mul, fst_mul, fst_add, fst_one,
      fst_inr, add_zero, fst_inl, one_mul, snd_add, snd_one, snd_inr, zero_add, snd_inl, smul_zero,
      MulOpposite.op_one, one_smul, two_smul, smul_sub, smul_add, hzero]
    rw [← mul_smul, ← MulOpposite.op_mul, he]
    calc E.fst • E.snd - 0 + (MulOpposite.op E.fst • E.snd + MulOpposite.op E.fst • E.snd -
          MulOpposite.op E.fst • E.snd)
        = E.fst • E.snd + MulOpposite.op E.fst • E.snd := by abel
      _ = E.snd := hsum
end PeirceIdempotent

section SemilinearLifts
variable {K R S M N : Type*} [CommSemiring K] [Semiring R] [Semiring S]
  [AddCommMonoid M] [AddCommMonoid N] [Algebra K R] [Algebra K S] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]
  [Module S N] [Module Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ N]

section Semilinear
variable (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N) (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)

/-- Lift `η : R ≃ₐ[K] S` and an `η`-semilinear `T : M ≃ₗ[K] N` to
`TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt S N`. -/
def algEquivOfSemilinear : TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt S N where
  toFun x := inl (η x.fst) + inr (T x.snd)
  invFun y := inl (η.symm y.fst) + inr (T.symm y.snd)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext; · simp
    · simp only [fst_mul, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, map_add, map_mul]
      rw [show T (x.fst • y.snd) = η x.fst • T y.snd from hT.map_smul_left x.fst y.snd,
        show T (MulOpposite.op y.fst • x.snd) = MulOpposite.op (η y.fst) • T x.snd from
          hT.map_op_smul_right y.fst x.snd]
  map_add' x y := by ext <;> simp
  commutes' k := by ext <;> simp [algebraMap_eq_inl']

theorem algEquivOfSemilinear_def (x : TrivSqZeroExt R M) :
    algEquivOfSemilinear η T hT x = inl (η x.fst) + inr (T x.snd) := (rfl)

@[simp, grind =] theorem fst_algEquivOfSemilinear (x : TrivSqZeroExt R M) :
    (algEquivOfSemilinear η T hT x).fst = η x.fst := by simp [algEquivOfSemilinear_def]

@[simp, grind =] theorem snd_algEquivOfSemilinear (x : TrivSqZeroExt R M) :
    (algEquivOfSemilinear η T hT x).snd = T x.snd := by simp [algEquivOfSemilinear_def]

@[simp, grind =] theorem algEquivOfSemilinear_inl (r : R) :
    algEquivOfSemilinear η T hT (inl r) = inl (η r) := by ext <;> simp

@[simp, grind =] theorem algEquivOfSemilinear_inr (m : M) :
    algEquivOfSemilinear η T hT (inr m) = inr (T m) := by ext <;> simp

@[simp] theorem algEquivOfSemilinear_symm :
    (algEquivOfSemilinear η T hT).symm = algEquivOfSemilinear η.symm T.symm hT.symm_alg :=
  AlgEquiv.ext fun y ↦ (algEquivOfSemilinear η T hT).injective <| by ext <;> simp
end Semilinear

section AntiSemilinear
variable (φ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
  (hL : Bimodule.IsAntiSemilinear φ.toRingHom L.toAddMonoidHom)

/-- Lift `φ : R ≃ₐ[K] Sᵐᵒᵖ` and a `φ`-anti-semilinear `L : M ≃ₗ[K] N` to
`TrivSqZeroExt R M ≃ₐ[K] (TrivSqZeroExt S N)ᵐᵒᵖ`. -/
def antiAlgEquivOfAntiSemilinear : TrivSqZeroExt R M ≃ₐ[K] (TrivSqZeroExt S N)ᵐᵒᵖ where
  toFun x := MulOpposite.op (inl (φ x.fst).unop + inr (L x.snd))
  invFun y := inl (φ.symm (MulOpposite.op y.unop.fst)) + inr (L.symm y.unop.snd)
  left_inv x := by ext <;> simp
  right_inv y := MulOpposite.unop_injective <| by ext <;> simp
  map_mul' x y := MulOpposite.unop_injective <| by
    ext; · simp
    · simp only [MulOpposite.unop_op, MulOpposite.unop_mul, fst_mul, snd_mul, fst_add, fst_inl,
        fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, map_add]
      rw [show L (x.fst • y.snd) = MulOpposite.op (φ x.fst).unop • L y.snd from
          hL.map_smul_left x.fst y.snd,
        show L (MulOpposite.op y.fst • x.snd) = (φ y.fst).unop • L x.snd from
          hL.map_op_smul_right y.fst x.snd, add_comm]
  map_add' x y := MulOpposite.unop_injective <| by ext <;> simp
  commutes' k := MulOpposite.unop_injective <| by ext <;> simp [algebraMap_eq_inl']

theorem antiAlgEquivOfAntiSemilinear_def (x : TrivSqZeroExt R M) :
    antiAlgEquivOfAntiSemilinear φ L hL x =
      MulOpposite.op (inl (φ x.fst).unop + inr (L x.snd)) := (rfl)

@[simp, grind =] theorem fst_unop_antiAlgEquivOfAntiSemilinear (x : TrivSqZeroExt R M) :
    (antiAlgEquivOfAntiSemilinear φ L hL x).unop.fst = (φ x.fst).unop := by
  simp [antiAlgEquivOfAntiSemilinear_def]

@[simp, grind =] theorem snd_unop_antiAlgEquivOfAntiSemilinear (x : TrivSqZeroExt R M) :
    (antiAlgEquivOfAntiSemilinear φ L hL x).unop.snd = L x.snd := by
  simp [antiAlgEquivOfAntiSemilinear_def]

@[simp, grind =] theorem antiAlgEquivOfAntiSemilinear_inl (r : R) :
    antiAlgEquivOfAntiSemilinear φ L hL (inl r) = MulOpposite.op (inl (φ r).unop) :=
  MulOpposite.unop_injective <| by ext <;> simp

@[simp, grind =] theorem antiAlgEquivOfAntiSemilinear_inr (m : M) :
    antiAlgEquivOfAntiSemilinear φ L hL (inr m) = MulOpposite.op (inr (L m)) :=
  MulOpposite.unop_injective <| by ext <;> simp

@[simp, grind =] theorem antiAlgEquivOfAntiSemilinear_symm_op (y : TrivSqZeroExt S N) :
    (antiAlgEquivOfAntiSemilinear φ L hL).symm (MulOpposite.op y) =
      inl (φ.symm (MulOpposite.op y.fst)) + inr (L.symm y.snd) := (rfl)
end AntiSemilinear
end SemilinearLifts

section ConjBimodule
variable (K : Type*) {R M : Type*} [CommSemiring K] [Semiring R] [AddCommMonoid M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]

/-- Bimodule conjugation `K`-linear equivalence `m ↦ u • (op u⁻¹ • m)` induced by `u : Rˣ`. -/
def conjBimodule (u : Rˣ) : M ≃ₗ[K] M where
  toFun m := (u : R) • (MulOpposite.op (↑u⁻¹ : R) • m)
  invFun m := (↑u⁻¹ : R) • (MulOpposite.op (u : R) • m)
  left_inv m := by
    dsimp only; rw [← smul_comm (u : R) (MulOpposite.op (u : R)), ← mul_smul, u.inv_mul, one_smul,
      ← mul_smul, ← MulOpposite.op_mul, u.inv_mul, MulOpposite.op_one, one_smul]
  right_inv m := by
    dsimp only; rw [← smul_comm (↑u⁻¹ : R) (MulOpposite.op (↑u⁻¹ : R)), ← mul_smul, u.mul_inv,
      one_smul, ← mul_smul, ← MulOpposite.op_mul, u.mul_inv, MulOpposite.op_one, one_smul]
  map_add' m₁ m₂ := by rw [smul_add, smul_add]
  map_smul' c m := by
    simp only [RingHom.id_apply, smul_comm (MulOpposite.op (↑u⁻¹ : R)) c m, smul_comm (u : R) c]

theorem conjBimodule_def (u : Rˣ) (m : M) :
    conjBimodule K (M := M) u m = (u : R) • (MulOpposite.op (↑u⁻¹ : R) • m) := (rfl)

variable {K} in
@[simp, grind =] theorem conjBimodule_apply (u : Rˣ) (m : M) :
    conjBimodule K (M := M) u m = (u : R) • (MulOpposite.op (↑u⁻¹ : R) • m) := (rfl)

variable {K} in
@[simp, grind =] theorem conjBimodule_symm_apply (u : Rˣ) (m : M) :
    (conjBimodule K (M := M) u).symm m = (↑u⁻¹ : R) • (MulOpposite.op (u : R) • m) := (rfl)

/-- `conjBimodule K u` is `(AlgEquiv.conj u)`-semilinear on `M`. -/
theorem isSemilinear_conjBimodule (u : Rˣ) :
    Bimodule.IsSemilinear (AlgEquiv.conj (K := K) u).toRingHom
      (conjBimodule K (M := M) u).toAddMonoidHom := by
  refine Bimodule.IsSemilinear.of_left_right (fun r m ↦ ?_) (fun r m ↦ ?_)
  · change conjBimodule K u (r • m) = AlgEquiv.conj (K := K) u r • conjBimodule K u m
    simp only [conjBimodule_apply, AlgEquiv.conj_apply]
    rw [← smul_comm r (MulOpposite.op (↑u⁻¹ : R)) m, ← mul_smul, ← mul_smul, mul_assoc,
      u.inv_mul, mul_one]
  · change conjBimodule K u (MulOpposite.op r • m) =
      MulOpposite.op (AlgEquiv.conj (K := K) u r) • conjBimodule K u m
    simp only [conjBimodule_apply, AlgEquiv.conj_apply]
    rw [← mul_smul, ← MulOpposite.op_mul,
      ← smul_comm (u : R) (MulOpposite.op ((u : R) * r * (↑u⁻¹ : R))),
      ← mul_smul, ← MulOpposite.op_mul, mul_assoc, u.inv_mul_cancel_left]
end ConjBimodule

section DerivationAut
variable {K R M : Type*} [CommSemiring K] [Semiring R] [AddCommGroup M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]

/-- Lift a `K`-bimodule derivation `D : R → M` to `TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt R M`
sending `(r, m) ↦ (r, m + D r)`. -/
def derivationAut (D : TauCeti.BimoduleDerivation K R M) :
    TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt R M where
  toFun x := inl x.fst + inr (x.snd + D x.fst)
  invFun x := inl x.fst + inr (x.snd - D x.fst)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext; · simp
    · simp only [fst_mul, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, D.leibniz, smul_add]; abel
  map_add' x y := by
    ext; · simp
    · simp only [fst_add, snd_add, snd_inl, snd_inr, zero_add, map_add]; abel
  commutes' k := by ext <;> simp [algebraMap_eq_inl']

theorem derivationAut_def (D : TauCeti.BimoduleDerivation K R M) (x : TrivSqZeroExt R M) :
    derivationAut D x = inl x.fst + inr (x.snd + D x.fst) := (rfl)

@[simp, grind =] theorem fst_derivationAut (D : TauCeti.BimoduleDerivation K R M)
    (x : TrivSqZeroExt R M) : (derivationAut D x).fst = x.fst := by simp [derivationAut_def]

@[simp, grind =] theorem snd_derivationAut (D : TauCeti.BimoduleDerivation K R M)
    (x : TrivSqZeroExt R M) : (derivationAut D x).snd = x.snd + D x.fst := by
  simp [derivationAut_def]

@[simp, grind =] theorem derivationAut_inl (D : TauCeti.BimoduleDerivation K R M) (r : R) :
    derivationAut D (inl r) = inl r + inr (D r) := by ext <;> simp

@[simp, grind =] theorem derivationAut_inr (D : TauCeti.BimoduleDerivation K R M) (m : M) :
    derivationAut D (inr m) = inr m := by ext <;> simp

@[simp] theorem derivationAut_zero :
    derivationAut (0 : TauCeti.BimoduleDerivation K R M) = AlgEquiv.refl := by ext x <;> simp

theorem derivationAut_add (D₁ D₂ : TauCeti.BimoduleDerivation K R M) :
    derivationAut (D₁ + D₂) = (derivationAut D₁).trans (derivationAut D₂) := by
  ext x <;> simp [add_assoc]

@[simp] theorem derivationAut_symm (D : TauCeti.BimoduleDerivation K R M) :
    (derivationAut D).symm = derivationAut (-D) :=
  AlgEquiv.ext fun x ↦ (derivationAut D).injective <| by ext <;> simp
end DerivationAut

section InnerFactorization
variable {K R M : Type*} [CommSemiring K] [Ring R] [AddCommGroup M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]

/-- **Inner automorphism factorization in `TrivSqZeroExt R M`**: for any unit
`θ : (TrivSqZeroExt R M)ˣ` with `u = Units.map (fstHom K R M) θ`, `AlgEquiv.conj θ` factors as
`derivationAut (inner K (-(↑u⁻¹ : R) • θ.val.snd))` followed by `algEquivOfSemilinear`. -/
theorem conj_eq_derivationAut_trans_algEquivOfSemilinear (θ : (TrivSqZeroExt R M)ˣ) :
    let u : Rˣ := Units.map (fstHom K R M).toMonoidHom θ
    AlgEquiv.conj (K := K) θ =
      (derivationAut
        (BimoduleDerivation.inner K (-(↑u⁻¹ : R) • (θ : TrivSqZeroExt R M).snd))).trans
        (algEquivOfSemilinear (AlgEquiv.conj u) (conjBimodule K u)
          (isSemilinear_conjBimodule K u)) := by
  intro u
  have hu_val : (u : R) = (θ : TrivSqZeroExt R M).fst := rfl
  have hu_inv : (↑u⁻¹ : R) = (↑θ⁻¹ : TrivSqZeroExt R M).fst := rfl
  have hθ_inv_snd : (↑θ⁻¹ : TrivSqZeroExt R M).snd =
      -((↑u⁻¹ : R) • (MulOpposite.op (↑u⁻¹ : R) • (θ : TrivSqZeroExt R M).snd)) := by
    have hmul : ((θ : TrivSqZeroExt R M) * ↑θ⁻¹).snd = 0 := by rw [θ.mul_inv]; rfl
    have hsmul : (↑u⁻¹ : R) • (((θ : TrivSqZeroExt R M) * ↑θ⁻¹).snd) = 0 := by
      rw [hmul, smul_zero]
    dsimp only [snd_mul] at hsmul
    rw [← hu_val, ← hu_inv, smul_add, ← mul_smul, u.inv_mul, one_smul] at hsmul
    exact add_eq_zero_iff_eq_neg.mp hsmul
  ext x; · simp [hu_val, hu_inv]
  · simp only [AlgEquiv.conj_apply, AlgEquiv.trans_apply, snd_algEquivOfSemilinear,
      conjBimodule_apply, snd_derivationAut, BimoduleDerivation.inner_apply, snd_mul,
      fst_mul, hθ_inv_snd, ← hu_val, ← hu_inv]
    have hj : (θ : TrivSqZeroExt R M).snd =
        (u : R) • ((↑u⁻¹ : R) • (θ : TrivSqZeroExt R M).snd) := by
      rw [← mul_smul, u.mul_inv, one_smul]
    conv_lhs =>
      rhs; rw [smul_add, ← smul_comm (u : R) (MulOpposite.op (↑u⁻¹ : R)) x.snd]
      rhs; rw [hj, ← smul_comm (u : R) (MulOpposite.op x.fst),
        ← smul_comm (u : R) (MulOpposite.op (↑u⁻¹ : R))]
    rw [mul_smul, smul_neg, smul_neg,
      smul_comm (↑u⁻¹ : R) (MulOpposite.op (↑u⁻¹ : R)) (θ : TrivSqZeroExt R M).snd,
      smul_comm x.fst (MulOpposite.op (↑u⁻¹ : R)) ((↑u⁻¹ : R) • (θ : TrivSqZeroExt R M).snd)]
    simp only [neg_smul, smul_add, smul_neg, sub_neg_eq_add]; abel
end InnerFactorization

section BlockDecomposition
variable {K R S M N : Type*} [CommSemiring K] [Semiring R] [Semiring S]
  [AddCommGroup M] [AddCommGroup N] [Algebra K R] [Algebra K S] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]
  [Module S N] [Module Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ N]

section IsoBlock
variable (Ψ : TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt S N)
  (hΨ : ∀ m : M, (Ψ (inr m)).fst = 0) (hΨ_symm : ∀ n : N, (Ψ.symm (inr n)).fst = 0)

/-- Base `K`-algebra isomorphism `R ≃ₐ[K] S` induced by an augmentation-preserving `Ψ`. -/
def fstAlgEquiv : R ≃ₐ[K] S where
  toFun r := (Ψ (inl r)).fst
  invFun s := (Ψ.symm (inl s)).fst
  left_inv r := by
    simpa [hΨ_symm] using congrArg (fun z ↦ (Ψ.symm z).fst) (inl_fst_add_inr_snd_eq (Ψ (inl r)))
  right_inv s := by
    simpa [hΨ] using congrArg (fun z ↦ (Ψ z).fst) (inl_fst_add_inr_snd_eq (Ψ.symm (inl s)))
  map_mul' r₁ r₂ := by rw [inl_mul, map_mul, fst_mul]
  map_add' r₁ r₂ := by rw [inl_add, map_add, fst_add]
  commutes' k := by
    change (Ψ (algebraMap K (TrivSqZeroExt R M) k)).fst = algebraMap K S k
    rw [Ψ.commutes, algebraMap_eq_inl', fst_inl]

@[simp, grind =] theorem fstAlgEquiv_apply (r : R) :
    fstAlgEquiv Ψ hΨ hΨ_symm r = (Ψ (inl r)).fst := (rfl)

@[simp, grind =] theorem fstAlgEquiv_symm_apply (s : S) :
    (fstAlgEquiv Ψ hΨ hΨ_symm).symm s = (Ψ.symm (inl s)).fst := (rfl)

/-- Fiber `K`-linear equivalence `M ≃ₗ[K] N` induced by an augmentation-preserving `Ψ`. -/
def sndLinearEquiv : M ≃ₗ[K] N where
  toFun m := (Ψ (inr m)).snd
  invFun n := (Ψ.symm (inr n)).snd
  left_inv m := by
    simpa using (congrArg (fun z ↦ (Ψ.symm z).snd)
      (ext ((hΨ m).trans (fst_inr S _).symm) rfl : Ψ (inr m) = inr (Ψ (inr m)).snd)).symm
  right_inv n := by
    simpa using (congrArg (fun z ↦ (Ψ z).snd)
      (ext ((hΨ_symm n).trans (fst_inr R _).symm) rfl :
        Ψ.symm (inr n) = inr (Ψ.symm (inr n)).snd)).symm
  map_add' m₁ m₂ := by rw [inr_add, map_add, snd_add]
  map_smul' c m := by rw [inr_smul, map_smul, snd_smul]; rfl

@[simp, grind =] theorem sndLinearEquiv_apply (m : M) :
    sndLinearEquiv Ψ hΨ hΨ_symm m = (Ψ (inr m)).snd := (rfl)

@[simp, grind =] theorem sndLinearEquiv_symm_apply (n : N) :
    (sndLinearEquiv Ψ hΨ hΨ_symm).symm n = (Ψ.symm (inr n)).snd := (rfl)

/-- `sndLinearEquiv Ψ hΨ hΨ_symm` is semilinear over `fstAlgEquiv Ψ hΨ hΨ_symm`. -/
theorem isSemilinear_sndLinearEquiv :
    Bimodule.IsSemilinear (fstAlgEquiv Ψ hΨ hΨ_symm).toRingHom
      (sndLinearEquiv Ψ hΨ hΨ_symm).toAddMonoidHom := by
  refine Bimodule.IsSemilinear.of_left_right (fun r m ↦ ?_) (fun r m ↦ ?_)
  · change (Ψ (inr (r • m))).snd = (Ψ (inl r)).fst • (Ψ (inr m)).snd
    rw [← inl_mul_inr, map_mul, snd_mul, hΨ m, MulOpposite.op_zero, zero_smul, add_zero]
  · change (Ψ (inr (MulOpposite.op r • m))).snd = MulOpposite.op (Ψ (inl r)).fst • (Ψ (inr m)).snd
    rw [← inr_mul_inl, map_mul, snd_mul, hΨ m, zero_smul, zero_add]

/-- Off-diagonal `K`-bimodule derivation `R → M` extracted from an augmentation-preserving `Ψ`. -/
def sndDerivation : TauCeti.BimoduleDerivation K R M where
  toLinearMap := (sndLinearEquiv Ψ hΨ hΨ_symm).symm.toLinearMap.comp
    ((sndHom S N).restrictScalars K ∘ₗ Ψ.toLinearMap ∘ₗ (inlAlgHom K R M).toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' r₁ r₂ := (sndLinearEquiv Ψ hΨ hΨ_symm).injective <| by
    have hsemi := isSemilinear_sndLinearEquiv Ψ hΨ hΨ_symm
    let T := sndLinearEquiv Ψ hΨ hΨ_symm
    change T (T.symm (Ψ (inl (r₁ * r₂))).snd) =
      T (r₁ • T.symm (Ψ (inl r₂)).snd + MulOpposite.op r₂ • T.symm (Ψ (inl r₁)).snd)
    rw [T.apply_symm_apply, map_add,
      show T (r₁ • T.symm (Ψ (inl r₂)).snd) =
          fstAlgEquiv Ψ hΨ hΨ_symm r₁ • T (T.symm (Ψ (inl r₂)).snd) from hsemi.map_smul_left r₁ _,
      show T (MulOpposite.op r₂ • T.symm (Ψ (inl r₁)).snd) =
          MulOpposite.op (fstAlgEquiv Ψ hΨ hΨ_symm r₂) • T (T.symm (Ψ (inl r₁)).snd) from
        hsemi.map_op_smul_right r₂ _,
      T.apply_symm_apply, T.apply_symm_apply, fstAlgEquiv_apply, fstAlgEquiv_apply,
      inl_mul, map_mul, snd_mul]

@[simp, grind =] theorem sndDerivation_apply (r : R) :
    sndDerivation Ψ hΨ hΨ_symm r = (sndLinearEquiv Ψ hΨ hΨ_symm).symm (Ψ (inl r)).snd := (rfl)

/-- **Block decomposition of augmentation-preserving `TrivSqZeroExt` isomorphisms**. -/
theorem eq_derivationAut_trans_algEquivOfSemilinear :
    Ψ = (derivationAut (sndDerivation Ψ hΨ hΨ_symm)).trans
      (algEquivOfSemilinear (fstAlgEquiv Ψ hΨ hΨ_symm) (sndLinearEquiv Ψ hΨ hΨ_symm)
        (isSemilinear_sndLinearEquiv Ψ hΨ hΨ_symm)) := by
  ext x
  · conv_lhs => rw [← inl_fst_add_inr_snd_eq x, map_add, fst_add, hΨ x.snd, add_zero]
    simp
  · conv_lhs => rw [← inl_fst_add_inr_snd_eq x, map_add, snd_add]
    simp only [AlgEquiv.trans_apply, snd_algEquivOfSemilinear, snd_derivationAut, map_add,
      sndDerivation_apply, LinearEquiv.apply_symm_apply, sndLinearEquiv_apply, add_comm]
end IsoBlock

section AntiBlock
variable (Φ : TrivSqZeroExt R M ≃ₐ[K] (TrivSqZeroExt S N)ᵐᵒᵖ)
  (hΦ : ∀ m : M, (Φ (inr m)).unop.fst = 0)
  (hΦ_symm : ∀ n : N, (Φ.symm (MulOpposite.op (inr n))).fst = 0)

/-- Base `K`-algebra anti-isomorphism `R ≃ₐ[K] Sᵐᵒᵖ` induced by an augmentation-preserving `Φ`. -/
def fstAntiAlgEquiv : R ≃ₐ[K] Sᵐᵒᵖ where
  toFun r := MulOpposite.op (Φ (inl r)).unop.fst
  invFun s := (Φ.symm (MulOpposite.op (inl s.unop))).fst
  left_inv r := by
    have hsplit : Φ (inl r) = MulOpposite.op (inl (Φ (inl r)).unop.fst) +
        MulOpposite.op (inr (Φ (inl r)).unop.snd) := by
      rw [← MulOpposite.op_add, inl_fst_add_inr_snd_eq, MulOpposite.op_unop]
    simpa [hΦ_symm] using (congrArg (fun z ↦ (Φ.symm z).fst) hsplit).symm
  right_inv s := MulOpposite.unop_injective <| by
    simpa [hΦ] using congrArg (fun z ↦ (Φ z).unop.fst)
      (inl_fst_add_inr_snd_eq (Φ.symm (MulOpposite.op (inl s.unop))))
  map_mul' r₁ r₂ := MulOpposite.unop_injective <| by simp [inl_mul]
  map_add' r₁ r₂ := MulOpposite.unop_injective <| by simp
  commutes' k := MulOpposite.unop_injective <| by
    change (Φ (algebraMap K (TrivSqZeroExt R M) k)).unop.fst = algebraMap K S k
    rw [Φ.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, algebraMap_eq_inl', fst_inl]

@[simp, grind =] theorem unop_fstAntiAlgEquiv_apply (r : R) :
    (fstAntiAlgEquiv Φ hΦ hΦ_symm r).unop = (Φ (inl r)).unop.fst := (rfl)

@[simp, grind =] theorem fstAntiAlgEquiv_symm_op_apply (s : S) :
    (fstAntiAlgEquiv Φ hΦ hΦ_symm).symm (MulOpposite.op s) =
      (Φ.symm (MulOpposite.op (inl s))).fst := (rfl)

/-- Fiber `K`-linear equivalence `M ≃ₗ[K] N` induced by an augmentation-preserving `Φ`. -/
def sndAntiLinearEquiv : M ≃ₗ[K] N where
  toFun m := (Φ (inr m)).unop.snd
  invFun n := (Φ.symm (MulOpposite.op (inr n))).snd
  left_inv m := by
    have heq : Φ (inr m) = MulOpposite.op (inr (Φ (inr m)).unop.snd) :=
      MulOpposite.unop_injective (ext ((hΦ m).trans (fst_inr S _).symm) rfl)
    simpa using (congrArg (fun z ↦ (Φ.symm z).snd) heq).symm
  right_inv n := by
    have heq : Φ.symm (MulOpposite.op (inr n)) = inr (Φ.symm (MulOpposite.op (inr n))).snd :=
      ext ((hΦ_symm n).trans (fst_inr R _).symm) rfl
    simpa using (congrArg (fun z ↦ (Φ z).unop.snd) heq).symm
  map_add' m₁ m₂ := by rw [inr_add, map_add, MulOpposite.unop_add, snd_add]
  map_smul' c m := by rw [inr_smul, map_smul, MulOpposite.unop_smul, snd_smul]; rfl

@[simp, grind =] theorem sndAntiLinearEquiv_apply (m : M) :
    sndAntiLinearEquiv Φ hΦ hΦ_symm m = (Φ (inr m)).unop.snd := (rfl)

@[simp, grind =] theorem sndAntiLinearEquiv_symm_apply (n : N) :
    (sndAntiLinearEquiv Φ hΦ hΦ_symm).symm n = (Φ.symm (MulOpposite.op (inr n))).snd := (rfl)

/-- `sndAntiLinearEquiv Φ hΦ hΦ_symm` is anti-semilinear over `fstAntiAlgEquiv Φ hΦ hΦ_symm`. -/
theorem isAntiSemilinear_sndAntiLinearEquiv :
    Bimodule.IsAntiSemilinear (fstAntiAlgEquiv Φ hΦ hΦ_symm).toRingHom
      (sndAntiLinearEquiv Φ hΦ hΦ_symm).toAddMonoidHom := by
  refine Bimodule.IsAntiSemilinear.of_left_right (fun r m ↦ ?_) (fun r m ↦ ?_)
  · change (Φ (inr (r • m))).unop.snd = MulOpposite.op (Φ (inl r)).unop.fst • (Φ (inr m)).unop.snd
    rw [← inl_mul_inr, map_mul, MulOpposite.unop_mul, snd_mul, hΦ m, zero_smul, zero_add]
  · change (Φ (inr (MulOpposite.op r • m))).unop.snd = (Φ (inl r)).unop.fst • (Φ (inr m)).unop.snd
    rw [← inr_mul_inl, map_mul, MulOpposite.unop_mul, snd_mul, hΦ m, MulOpposite.op_zero,
      zero_smul, add_zero]

/-- Off-diagonal `K`-bimodule derivation `R → M` extracted from an augmentation-preserving `Φ`. -/
def sndAntiDerivation : TauCeti.BimoduleDerivation K R M where
  toLinearMap := (sndAntiLinearEquiv Φ hΦ hΦ_symm).symm.toLinearMap.comp
    ((sndHom S N).restrictScalars K ∘ₗ (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ
      Φ.toLinearMap ∘ₗ (inlAlgHom K R M).toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' r₁ r₂ := (sndAntiLinearEquiv Φ hΦ hΦ_symm).injective <| by
    have hsemi := isAntiSemilinear_sndAntiLinearEquiv Φ hΦ hΦ_symm
    let L := sndAntiLinearEquiv Φ hΦ hΦ_symm
    change L (L.symm (Φ (inl (r₁ * r₂))).unop.snd) =
      L (r₁ • L.symm (Φ (inl r₂)).unop.snd + MulOpposite.op r₂ • L.symm (Φ (inl r₁)).unop.snd)
    rw [L.apply_symm_apply, map_add,
      show L (r₁ • L.symm (Φ (inl r₂)).unop.snd) =
          MulOpposite.op (fstAntiAlgEquiv Φ hΦ hΦ_symm r₁).unop •
            L (L.symm (Φ (inl r₂)).unop.snd) from hsemi.map_smul_left r₁ _,
      show L (MulOpposite.op r₂ • L.symm (Φ (inl r₁)).unop.snd) =
          (fstAntiAlgEquiv Φ hΦ hΦ_symm r₂).unop • L (L.symm (Φ (inl r₁)).unop.snd) from
        hsemi.map_op_smul_right r₂ _,
      L.apply_symm_apply, L.apply_symm_apply, unop_fstAntiAlgEquiv_apply,
      unop_fstAntiAlgEquiv_apply, inl_mul, map_mul, MulOpposite.unop_mul, snd_mul, add_comm]

@[simp, grind =] theorem sndAntiDerivation_apply (r : R) :
    sndAntiDerivation Φ hΦ hΦ_symm r =
      (sndAntiLinearEquiv Φ hΦ hΦ_symm).symm (Φ (inl r)).unop.snd := (rfl)

/-- **Block decomposition of augmentation-preserving `TrivSqZeroExt` anti-isomorphisms**. -/
theorem eq_derivationAut_trans_antiAlgEquivOfAntiSemilinear :
    Φ = (derivationAut (sndAntiDerivation Φ hΦ hΦ_symm)).trans
      (antiAlgEquivOfAntiSemilinear (fstAntiAlgEquiv Φ hΦ hΦ_symm)
        (sndAntiLinearEquiv Φ hΦ hΦ_symm) (isAntiSemilinear_sndAntiLinearEquiv Φ hΦ hΦ_symm)) := by
  ext x; apply MulOpposite.unop_injective; ext
  · conv_lhs =>
      rw [← inl_fst_add_inr_snd_eq x, map_add, MulOpposite.unop_add, fst_add, hΦ x.snd, add_zero]
    simp
  · conv_lhs => rw [← inl_fst_add_inr_snd_eq x, map_add, MulOpposite.unop_add, snd_add]
    simp only [AlgEquiv.trans_apply, snd_unop_antiAlgEquivOfAntiSemilinear, snd_derivationAut,
      map_add, sndAntiDerivation_apply, LinearEquiv.apply_symm_apply, sndAntiLinearEquiv_apply,
      add_comm]
end AntiBlock
end BlockDecomposition

/-! ### 6. Intended-domain non-vacuity witnesses -/

end TrivSqZeroExt

namespace Order
/-- Non-chain diamond poset witness on `Bool × Bool`: `(Bool × Bool)` is connected, carries the
order-reversing involution `(a, b) ↦ (!b, !a)` with fixed-point antichain `{(true, false),
(false, true)}`, and admits a BFS trisection. -/
theorem exists_diamond_posetInvolutionTrisection :
    Order.IsConnected (Bool × Bool) ∧
      ∃ μ : (Bool × Bool) ≃o (Bool × Bool)ᵒᵈ,
        Order.IsPosetInvolution μ ∧ Nonempty (Order.PosetInvolutionTrisection μ) ∧
        OrderDual.ofDual (μ (true, false)) = (true, false) ∧
        OrderDual.ofDual (μ (false, true)) = (false, true) ∧
        ¬ ((true, false) ≤ (false, true)) := by
  have hconn : Order.IsConnected (Bool × Bool) :=
    Order.IsConnected.of_exists_comparable ⟨(false, false), fun ⟨a, b⟩ ↦
      Or.inr ⟨Bool.false_le a, Bool.false_le b⟩⟩
  let μ : (Bool × Bool) ≃o (Bool × Bool)ᵒᵈ :=
    { toFun p := OrderDual.toDual (!p.2, !p.1)
      invFun p := (!(OrderDual.ofDual p).2, !(OrderDual.ofDual p).1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun p ↦ by
        change OrderDual.toDual (!(!(OrderDual.ofDual p).1), !(!(OrderDual.ofDual p).2)) = p; simp
      map_rel_iff' := @fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide }
  have hμ : Order.IsPosetInvolution μ := fun ⟨a, b⟩ ↦ by simp [μ]
  exact ⟨hconn, μ, hμ, Order.exists_posetInvolutionTrisection hμ, by decide, by decide, by decide⟩

end Order

namespace TrivSqZeroExt
open _root_.TrivSqZeroExt
/-- Noncommutative idealization witness on `TrivSqZeroExt (Matrix (Fin 2) (Fin 2) ℤ)
(Matrix (Fin 2) (Fin 2) ℤ)`: `inl E₀₀ + inr E₀₁` is a strictly off-diagonal idempotent conjugate
to `inl E₀₀` via `peirceConjUnit`. -/
private theorem exists_noncomm_peirceConjUnit_witness :
    ∃ (E : TrivSqZeroExt (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))
      (hE : IsIdempotentElem E), E ≠ inl E.fst ∧
      (peirceConjUnit E hE :
          TrivSqZeroExt (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)) * inl E.fst *
        (((peirceConjUnit E hE)⁻¹ :
            (TrivSqZeroExt (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))ˣ) :
          TrivSqZeroExt (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)) = E := by
  let e00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let E : TrivSqZeroExt (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) := inl e00 + inr e01
  have hE : IsIdempotentElem E := by
    change E * E = E
    refine TrivSqZeroExt.ext (by simp [E, e00]) ?_
    simp only [E, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
    change e00 * e01 + e01 * e00 = e01; simp [e00, e01]
  have hne : E ≠ inl E.fst := fun h ↦ by
    have h01 : e01 0 1 = 0 := by simpa [E] using congrArg (fun z ↦ z.snd 0 1) h
    simp [e01] at h01
  exact ⟨E, hE, hne, peirceConjUnit_mul_inl_fst_mul_inv E hE⟩
end TrivSqZeroExt

end PaperLib
