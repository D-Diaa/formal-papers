module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Order.Setoid.Partition

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Duality of Partitions on Finite Abelian Groups

Partition duality on finite abelian groups with respect to complex additive character pairings,
following Gluesing-Luerssen and Morandi.
-/

public section
noncomputable section
namespace PartitionDuality
open Finset

/-! ### 1. Character pairings, nondegeneracy, and annihilators -/
section Pairing
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
/-- Transpose (flip) a character pairing `f : AddChar G (AddChar H ℂ)`. -/
def Pairing.flip (f : AddChar G (AddChar H ℂ)) : AddChar H (AddChar G ℂ) where
  toFun b := ⟨fun a ↦ f a b, by simp, fun _ _ ↦ by simp [AddChar.map_add_eq_mul]⟩
  map_zero_eq_one' := by ext a; simp
  map_add_eq_mul' _ _ := by ext a; simp [AddChar.map_add_eq_mul]

/-- Definitional evaluation formula for `Pairing.flip`. -/
theorem Pairing.flip_def (f : AddChar G (AddChar H ℂ)) (b : H) (a : G) :
    Pairing.flip f b a = f a b := by rfl

/-- Evaluation of `Pairing.flip f`. -/
@[simp, grind =] theorem Pairing.flip_apply (f : AddChar G (AddChar H ℂ)) (b : H) (a : G) :
    Pairing.flip f b a = f a b := by rfl

/-- Double transpose of a character pairing returns the original pairing. -/
@[simp, grind =] theorem Pairing.flip_flip (f : AddChar G (AddChar H ℂ)) :
    Pairing.flip (Pairing.flip f) = f := by ext a b; rfl

/-- A pairing `f : AddChar G (AddChar H ℂ)` is nondegenerate if both kernels are trivial. -/
def Pairing.Nondegenerate (f : AddChar G (AddChar H ℂ)) : Prop :=
  (∀ a : G, (∀ b : H, f a b = 1) → a = 0) ∧ (∀ b : H, (∀ a : G, f a b = 1) → b = 0)

/-- Definitional formula for `Pairing.Nondegenerate`. -/
theorem Pairing.nondegenerate_def (f : AddChar G (AddChar H ℂ)) :
    Pairing.Nondegenerate f = ((∀ a : G, (∀ b : H, f a b = 1) → a = 0) ∧
      (∀ b : H, (∀ a : G, f a b = 1) → b = 0)) := by rfl

/-- Characterization of `Pairing.Nondegenerate`. -/
@[simp, grind =] theorem Pairing.nondegenerate_iff (f : AddChar G (AddChar H ℂ)) :
    Pairing.Nondegenerate f ↔ (∀ a : G, (∀ b : H, f a b = 1) → a = 0) ∧
      (∀ b : H, (∀ a : G, f a b = 1) → b = 0) := Iff.rfl

/-- Nondegeneracy is preserved by `Pairing.flip`. -/
@[grind =] theorem Pairing.nondegenerate_flip_iff (f : AddChar G (AddChar H ℂ)) :
    Pairing.Nondegenerate (Pairing.flip f) ↔ Pairing.Nondegenerate f := by
  simp only [Pairing.nondegenerate_iff, Pairing.flip_apply]; exact and_comm

/-- Flipping a nondegenerate pairing preserves nondegeneracy. -/
theorem Pairing.Nondegenerate.flip {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) :
    Pairing.Nondegenerate (Pairing.flip f) := (Pairing.nondegenerate_flip_iff f).mpr hf

/-- Left separation for a nondegenerate pairing. -/
theorem Pairing.Nondegenerate.left_eq_zero {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) {a : G} (ha : ∀ b : H, f a b = 1) : a = 0 := hf.1 a ha

/-- Right separation for a nondegenerate pairing. -/
theorem Pairing.Nondegenerate.right_eq_zero {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) {b : H} (hb : ∀ a : G, f a b = 1) : b = 0 := hf.2 b hb

/-- Left injectivity of a nondegenerate pairing. -/
theorem Pairing.Nondegenerate.left_inj {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) {a₁ a₂ : G} (h : ∀ b : H, f a₁ b = f a₂ b) : a₁ = a₂ := by
  refine sub_eq_zero.mp (hf.left_eq_zero fun b ↦ ?_)
  rw [AddChar.map_sub_eq_div, AddChar.div_apply', h b, div_self]
  exact (AddChar.val_isUnit (f a₂) b).ne_zero

/-- Right injectivity of a nondegenerate pairing. -/
theorem Pairing.Nondegenerate.right_inj {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) {b₁ b₂ : H} (h : ∀ a : G, f a b₁ = f a b₂) : b₁ = b₂ :=
  hf.flip.left_inj h

private def pairingHom (f : AddChar G (AddChar H ℂ)) : G →+ AddChar H ℂ :=
  ⟨⟨f, f.map_zero_eq_one⟩, f.map_add_eq_mul⟩

private theorem pairingHom_injective {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) : Function.Injective (pairingHom f) := fun _ _ h ↦
  hf.left_inj fun b ↦ congrArg (fun ψ : AddChar H ℂ ↦ ψ b) h

/-- Finite abelian groups connected by a nondegenerate pairing have equal cardinalities. -/
theorem card_eq_of_nondegenerate [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) : Fintype.card G = Fintype.card H := by
  classical
  exact le_antisymm
    (by simpa [AddChar.card_eq] using Fintype.card_le_of_injective _ (pairingHom_injective hf))
    (by simpa [AddChar.card_eq] using Fintype.card_le_of_injective _ (pairingHom_injective hf.flip))

/-- A nondegenerate pairing on finite abelian groups induces `G ≃+ AddChar H ℂ`. -/
def equivAddCharOfNondegenerate [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) : G ≃+ AddChar H ℂ := by
  classical
  exact AddEquiv.ofBijective (pairingHom f) (by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨pairingHom_injective hf, card_eq_of_nondegenerate hf⟩)

/-- Definitional formula for `equivAddCharOfNondegenerate`. -/
theorem equivAddCharOfNondegenerate_def [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (a : G) : equivAddCharOfNondegenerate hf a = f a := by rfl

/-- Evaluation formula for `equivAddCharOfNondegenerate`. -/
@[simp, grind =] theorem equivAddCharOfNondegenerate_apply [Fintype G] [Fintype H]
    {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) (a : G) (b : H) :
    equivAddCharOfNondegenerate hf a b = f a b := by rfl

/-- Inverse evaluation identity for `equivAddCharOfNondegenerate`. -/
@[simp, grind =] theorem apply_equivAddCharOfNondegenerate_symm [Fintype G] [Fintype H]
    {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) (ψ : AddChar H ℂ) (b : H) :
    f ((equivAddCharOfNondegenerate hf).symm ψ) b = ψ b :=
  congrArg (fun χ : AddChar H ℂ ↦ χ b) ((equivAddCharOfNondegenerate hf).apply_symm_apply ψ)

/-- A nondegenerate pairing between finite abelian groups witnesses `G ≃+ H`. -/
theorem equiv_of_nondegenerate [Finite G] [Finite H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) : Nonempty (G ≃+ H) := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  obtain ⟨e₀⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative H) ℂ
  let e₁ : AddChar H ℂ ≃* Multiplicative H :=
    AddChar.toMonoidHomMulEquiv.trans (MonoidHom.toHomUnitsMulEquiv.trans e₀)
  exact ⟨(equivAddCharOfNondegenerate hf).trans
    { toFun := fun ψ ↦ (e₁ ψ).toAdd, invFun := fun b ↦ e₁.symm (.ofAdd b),
      left_inv := fun ψ ↦ by simp, right_inv := fun b ↦ by simp,
      map_add' := fun ψ₁ ψ₂ ↦ by rw [← AddChar.mul_eq_add, map_mul, toAdd_mul] }⟩

/-- Right annihilator subgroup of `C : AddSubgroup G` with respect to `f`. -/
def rightAnn (f : AddChar G (AddChar H ℂ)) (C : AddSubgroup G) : AddSubgroup H where
  carrier := {b : H | ∀ a ∈ C, f a b = 1}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ a ha := by simp [(f a).map_add_eq_mul, h₁ a ha, h₂ a ha]
  neg_mem' hb a ha := by simp [AddChar.map_neg_eq_inv, hb a ha]

/-- Definitional carrier formula for `rightAnn`. -/
theorem rightAnn_def (f : AddChar G (AddChar H ℂ)) (C : AddSubgroup G) :
    (rightAnn f C : Set H) = {b : H | ∀ a ∈ C, f a b = 1} := by rfl

/-- Membership characterization for `rightAnn`. -/
@[simp, grind =] theorem mem_rightAnn_iff (f : AddChar G (AddChar H ℂ)) (C : AddSubgroup G)
    (b : H) : b ∈ rightAnn f C ↔ ∀ a ∈ C, f a b = 1 := Iff.rfl

/-- Right annihilators reverse subgroup inclusion. -/
theorem rightAnn_anti (f : AddChar G (AddChar H ℂ)) {C₁ C₂ : AddSubgroup G} (h : C₁ ≤ C₂) :
    rightAnn f C₂ ≤ rightAnn f C₁ := fun _ hb a ha ↦ hb a (h ha)

/-- The right annihilator of `⊥` is `⊤`. -/
@[simp, grind =] theorem rightAnn_bot_eq_top (f : AddChar G (AddChar H ℂ)) :
    rightAnn f ⊥ = ⊤ := by ext b; simp

/-- For a nondegenerate pairing, the right annihilator of `⊤` is `⊥`. -/
theorem rightAnn_top_eq_bot {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) :
    rightAnn f ⊤ = ⊥ := by
  ext b; simp only [mem_rightAnn_iff, AddSubgroup.mem_top, forall_const, AddSubgroup.mem_bot]
  exact ⟨hf.right_eq_zero, fun hb a ↦ by simp [hb]⟩

/-- Left annihilator subgroup of `D : AddSubgroup H` with respect to `f`. -/
def leftAnn (f : AddChar G (AddChar H ℂ)) (D : AddSubgroup H) : AddSubgroup G :=
  rightAnn (Pairing.flip f) D

/-- Definitional formula for `leftAnn`. -/
theorem leftAnn_def (f : AddChar G (AddChar H ℂ)) (D : AddSubgroup H) :
    leftAnn f D = rightAnn (Pairing.flip f) D := by rfl

/-- Membership characterization for `leftAnn`. -/
@[simp, grind =] theorem mem_leftAnn_iff (f : AddChar G (AddChar H ℂ)) (D : AddSubgroup H)
    (a : G) : a ∈ leftAnn f D ↔ ∀ b ∈ D, f a b = 1 := Iff.rfl

/-- Left annihilators reverse subgroup inclusion. -/
theorem leftAnn_anti (f : AddChar G (AddChar H ℂ)) {D₁ D₂ : AddSubgroup H} (h : D₁ ≤ D₂) :
    leftAnn f D₂ ≤ leftAnn f D₁ := rightAnn_anti (Pairing.flip f) h

/-- The left annihilator of `⊥` is `⊤`. -/
@[simp, grind =] theorem leftAnn_bot_eq_top (f : AddChar G (AddChar H ℂ)) :
    leftAnn f ⊥ = ⊤ := rightAnn_bot_eq_top (Pairing.flip f)

/-- For a nondegenerate pairing, the left annihilator of `⊤` is `⊥`. -/
theorem leftAnn_top_eq_bot {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) :
    leftAnn f ⊤ = ⊥ := rightAnn_top_eq_bot hf.flip
end Pairing

/-! ### 2. Dual partitions, Krawtchouk transforms, mutual duality, and reflexivity -/
section DualPartitions
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
/-- Left dual partition `leftDual f Γ` on `G` associated with a partition `Γ` of `H`. -/
def leftDual [Fintype H] (f : AddChar G (AddChar H ℂ)) (Γ : Setoid H) : Setoid G :=
  let _ := Classical.decEq (Quotient Γ)
  Setoid.ker fun a (B : Quotient Γ) ↦ ∑ b : H with Quotient.mk Γ b = B, f a b

/-- Definitional kernel characterization of `leftDual`. -/
theorem leftDual_def [Fintype H] (f : AddChar G (AddChar H ℂ)) (Γ : Setoid H)
    [DecidableEq (Quotient Γ)] : leftDual f Γ =
      Setoid.ker fun a (B : Quotient Γ) ↦ ∑ b : H with Quotient.mk Γ b = B, f a b := by
  classical
  rw [leftDual]; ext a c; simp only [Setoid.ker_def, funext_iff]
  refine forall_congr' fun B ↦ iff_of_eq (congrArg₂ (· = ·) ?_ ?_) <;>
    exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

/-- Quotient-block characterization of `leftDual`. -/
@[simp] theorem leftDual_rel_iff [Fintype H] (f : AddChar G (AddChar H ℂ)) (Γ : Setoid H)
    [DecidableEq (Quotient Γ)] (a c : G) : leftDual f Γ a c ↔ ∀ B : Quotient Γ,
      (∑ b : H with Quotient.mk Γ b = B, f a b) = ∑ b : H with Quotient.mk Γ b = B, f c b := by
  rw [leftDual_def]; exact funext_iff

/-- Class-set characterization of `leftDual` in terms of `Γ.classes`. -/
theorem leftDual_rel_iff_classes [Fintype H] (f : AddChar G (AddChar H ℂ)) (Γ : Setoid H)
    [∀ B : Set H, DecidablePred (· ∈ B)] (a c : G) : leftDual f Γ a c ↔
      (∀ B ∈ Γ.classes, (∑ b : H with b ∈ B, f a b) = ∑ b : H with b ∈ B, f c b) := by
  classical
  have hq (y : H) : Finset.univ.filter (· ∈ {x : H | Γ x y}) =
      Finset.univ.filter (Quotient.mk Γ · = Quotient.mk Γ y) := by ext b; simp [Quotient.eq]
  rw [leftDual_rel_iff]; refine ⟨fun h B ⟨y, hy⟩ ↦ ?_, fun h B ↦ ?_⟩
  · subst hy; simpa only [hq y] using h (Quotient.mk Γ y)
  · obtain ⟨y, rfl⟩ := Quotient.exists_rep B; simpa only [← hq y] using h _ (Γ.mem_classes y)

/-- `leftDual` is order-preserving on setoids (`≤` means finer-than). -/
theorem leftDual_mono [Fintype H] (f : AddChar G (AddChar H ℂ)) {Γ₁ Γ₂ : Setoid H}
    (h : Γ₁ ≤ Γ₂) : leftDual f Γ₁ ≤ leftDual f Γ₂ := by
  classical
  intro a c hac; rw [leftDual_rel_iff] at hac ⊢; intro B₂
  let q : Quotient Γ₁ → Quotient Γ₂ := Quotient.map' id fun _ _ hxy ↦ h hxy
  have hsum (x : G) : (∑ b : H with Quotient.mk Γ₂ b = B₂, f x b) =
      ∑ B₁ : Quotient Γ₁ with q B₁ = B₂, ∑ b : H with Quotient.mk Γ₁ b = B₁, f x b := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (q · = B₂))
      (g := Quotient.mk Γ₁) (fun b hb ↦ by simpa [q] using hb)]
    refine Finset.sum_congr rfl fun B₁ hB₁ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ ⊢
    exact ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨by change q (Quotient.mk Γ₁ b) = B₂; rwa [hb], hb⟩⟩
  rw [hsum a, hsum c]; exact Finset.sum_congr rfl fun B₁ _ ↦ hac B₁

/-- Left dual partitions are invariant under additive negation. -/
theorem leftDual_neg_rel [Fintype H] (f : AddChar G (AddChar H ℂ)) (Γ : Setoid H)
    {a c : G} (hac : leftDual f Γ a c) : leftDual f Γ (-a) (-c) := by
  classical
  rw [leftDual_rel_iff] at hac ⊢; intro B
  have hneg (x : G) : (∑ b : H with Quotient.mk Γ b = B, f (-x) b) =
      star (∑ b : H with Quotient.mk Γ b = B, f x b) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply', AddChar.inv_apply_eq_conj]; rfl
  rw [hneg a, hneg c, hac B]

/-- Right dual partition `rightDual f Λ` on `H` associated with `Λ` of `G`. -/
def rightDual [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) : Setoid H :=
  leftDual (Pairing.flip f) Λ

/-- Definitional formula for `rightDual`. -/
theorem rightDual_def [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) :
    rightDual f Λ = leftDual (Pairing.flip f) Λ := by rfl

/-- Quotient-block characterization of `rightDual`. -/
@[simp] theorem rightDual_rel_iff [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G)
    [DecidableEq (Quotient Λ)] (b d : H) : rightDual f Λ b d ↔ ∀ A : Quotient Λ,
      (∑ a : G with Quotient.mk Λ a = A, f a b) = ∑ a : G with Quotient.mk Λ a = A, f a d := by
  rw [rightDual_def, leftDual_rel_iff]; simp only [Pairing.flip_apply]

/-- Class-set characterization of `rightDual` in terms of `Λ.classes`. -/
theorem rightDual_rel_iff_classes [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G)
    [∀ A : Set G, DecidablePred (· ∈ A)] (b d : H) : rightDual f Λ b d ↔
      ∀ A ∈ Λ.classes, (∑ a : G with a ∈ A, f a b) = ∑ a : G with a ∈ A, f a d := by
  rw [rightDual_def, leftDual_rel_iff_classes]; simp only [Pairing.flip_apply]

/-- `rightDual` is order-preserving on setoids (`≤` means finer-than). -/
theorem rightDual_mono [Fintype G] (f : AddChar G (AddChar H ℂ)) {Λ₁ Λ₂ : Setoid G}
    (h : Λ₁ ≤ Λ₂) : rightDual f Λ₁ ≤ rightDual f Λ₂ := leftDual_mono (Pairing.flip f) h

/-- Right dual partitions are invariant under additive negation. -/
theorem rightDual_neg_rel [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) {b d : H}
    (hbd : rightDual f Λ b d) : rightDual f Λ (-b) (-d) := leftDual_neg_rel (Pairing.flip f) Λ hbd

/-- Left Krawtchouk coefficient `∑ b ∈ B, f a b` evaluated on a representative `a` of `A`. -/
def leftKrawtchouk [Fintype H] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) (Γ : Setoid H)
    (A : Quotient Λ) (B : Quotient Γ) : ℂ :=
  let _ := Classical.decEq (Quotient Γ)
  ∑ b : H with Quotient.mk Γ b = B, f (Quotient.out A) b

/-- Definitional sum formula for `leftKrawtchouk`. -/
theorem leftKrawtchouk_def [Fintype H] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) (Γ : Setoid H)
    [DecidableEq (Quotient Γ)] (A : Quotient Λ) (B : Quotient Γ) :
    leftKrawtchouk f Λ Γ A B = ∑ b : H with Quotient.mk Γ b = B, f (Quotient.out A) b := by
  classical
  rw [leftKrawtchouk]; exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

/-- When `Λ ≤ leftDual f Γ`, `leftKrawtchouk` is independent of representative in `A`. -/
theorem leftKrawtchouk_mk [Fintype H] {f : AddChar G (AddChar H ℂ)}
    {Λ : Setoid G} {Γ : Setoid H} (h : Λ ≤ leftDual f Γ)
    [DecidableEq (Quotient Γ)] (a : G) (B : Quotient Γ) :
    leftKrawtchouk f Λ Γ (Quotient.mk Λ a) B = ∑ b : H with Quotient.mk Γ b = B, f a b := by
  rw [leftKrawtchouk_def]
  exact (leftDual_rel_iff f Γ _ _).mp (h (Quotient.exact (Quotient.out_eq _))) B

/-- Right Krawtchouk coefficient `∑ a ∈ A, f a b` evaluated on a representative `b` of `B`. -/
def rightKrawtchouk [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) (Γ : Setoid H)
    (B : Quotient Γ) (A : Quotient Λ) : ℂ := leftKrawtchouk (Pairing.flip f) Γ Λ B A

/-- Definitional formula for `rightKrawtchouk`. -/
theorem rightKrawtchouk_def [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G) (Γ : Setoid H)
    (B : Quotient Γ) (A : Quotient Λ) :
    rightKrawtchouk f Λ Γ B A = leftKrawtchouk (Pairing.flip f) Γ Λ B A := by rfl

/-- Sum formula for `rightKrawtchouk`. -/
theorem rightKrawtchouk_eq_sum [Fintype G] (f : AddChar G (AddChar H ℂ)) (Λ : Setoid G)
    (Γ : Setoid H) [DecidableEq (Quotient Λ)] (B : Quotient Γ) (A : Quotient Λ) :
    rightKrawtchouk f Λ Γ B A = ∑ a : G with Quotient.mk Λ a = A, f a (Quotient.out B) := by
  rw [rightKrawtchouk_def, leftKrawtchouk_def]; simp only [Pairing.flip_apply]

/-- When `Γ ≤ rightDual f Λ`, `rightKrawtchouk` is independent of representative in `B`. -/
theorem rightKrawtchouk_mk [Fintype G] {f : AddChar G (AddChar H ℂ)}
    {Λ : Setoid G} {Γ : Setoid H} (h : Γ ≤ rightDual f Λ)
    [DecidableEq (Quotient Λ)] (b : H) (A : Quotient Λ) :
    rightKrawtchouk f Λ Γ (Quotient.mk Γ b) A = ∑ a : G with Quotient.mk Λ a = A, f a b := by
  rw [rightKrawtchouk_def, leftKrawtchouk_mk h]; simp only [Pairing.flip_apply]
section DualProps
variable [Fintype G] [Fintype H] (f : AddChar G (AddChar H ℂ))
/-- Two partitions `Λ` and `Γ` are mutually dual if `Λ ≤ leftDual f Γ` and `Γ ≤ rightDual f Λ`. -/
def IsMutuallyDual (Λ : Setoid G) (Γ : Setoid H) : Prop := Λ ≤ leftDual f Γ ∧ Γ ≤ rightDual f Λ

/-- Definitional formula for `IsMutuallyDual`. -/
theorem isMutuallyDual_def (Λ : Setoid G) (Γ : Setoid H) :
    IsMutuallyDual f Λ Γ = (Λ ≤ leftDual f Γ ∧ Γ ≤ rightDual f Λ) := by rfl

/-- Characterization of `IsMutuallyDual`. -/
@[simp, grind =] theorem isMutuallyDual_iff (Λ : Setoid G) (Γ : Setoid H) :
    IsMutuallyDual f Λ Γ ↔ Λ ≤ leftDual f Γ ∧ Γ ≤ rightDual f Λ := Iff.rfl

/-- Symmetry of mutual duality under `Pairing.flip`. -/
@[grind =] theorem isMutuallyDual_flip_iff (Λ : Setoid G) (Γ : Setoid H) :
    IsMutuallyDual (Pairing.flip f) Γ Λ ↔ IsMutuallyDual f Λ Γ := by simp [rightDual_def, and_comm]

/-- A partition `Γ` of `H` is reflexive if `Γ = rightDual f (leftDual f Γ)`. -/
def IsReflexive (Γ : Setoid H) : Prop := Γ = rightDual f (leftDual f Γ)

/-- Definitional formula for `IsReflexive`. -/
theorem isReflexive_def (Γ : Setoid H) :
    IsReflexive f Γ = (Γ = rightDual f (leftDual f Γ)) := by rfl

/-- Characterization of `IsReflexive`. -/
@[simp, grind =] theorem isReflexive_iff (Γ : Setoid H) :
    IsReflexive f Γ ↔ Γ = rightDual f (leftDual f Γ) := Iff.rfl

/-- A partition `Λ` of `G` is left-reflexive if `Λ = leftDual f (rightDual f Λ)`. -/
def IsReflexiveLeft (Λ : Setoid G) : Prop := Λ = leftDual f (rightDual f Λ)

/-- Definitional formula for `IsReflexiveLeft`. -/
theorem isReflexiveLeft_def (Λ : Setoid G) :
    IsReflexiveLeft f Λ = (Λ = leftDual f (rightDual f Λ)) := by rfl

/-- Characterization of `IsReflexiveLeft`. -/
@[simp, grind =] theorem isReflexiveLeft_iff (Λ : Setoid G) :
    IsReflexiveLeft f Λ ↔ Λ = leftDual f (rightDual f Λ) := Iff.rfl

/-- Left reflexivity under `f` coincides with reflexivity under `Pairing.flip f`. -/
@[grind =] theorem isReflexiveLeft_iff_isReflexive_flip (Λ : Setoid G) :
    IsReflexiveLeft f Λ ↔ IsReflexive (Pairing.flip f) Λ := by
  simp [isReflexiveLeft_iff, isReflexive_iff, rightDual_def]
end DualProps
end DualPartitions

/-! ### 3. Gluesing-Luerssen partition duality theorem -/
section GluesingLuerssen
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
private def constSubspace {X : Type*} (Γ : Setoid X) : Submodule ℂ (X → ℂ) where
  carrier := {φ : X → ℂ | ∀ x₁ x₂ : X, Γ x₁ x₂ → φ x₁ = φ x₂}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ x₁ x₂ hx := by simp [h₁ x₁ x₂ hx, h₂ x₁ x₂ hx]
  smul_mem' c _ h x₁ x₂ hx := by simp [h x₁ x₂ hx]

private def constSubspaceEquiv {X : Type*} (Γ : Setoid X) :
    constSubspace Γ ≃ₗ[ℂ] (Quotient Γ → ℂ) where
  toFun φ := Quotient.lift φ.1 φ.2
  invFun g := ⟨fun x ↦ g (Quotient.mk Γ x), fun _ _ h ↦ congrArg g (Quotient.sound h)⟩
  left_inv _ := rfl
  right_inv _ := by ext q; induction q using Quotient.ind; rfl
  map_add' _ _ := by ext q; induction q using Quotient.ind; rfl
  map_smul' _ _ := by ext q; induction q using Quotient.ind; rfl

private theorem finrank_constSubspace {X : Type*} (Γ : Setoid X) [Fintype (Quotient Γ)] :
    Module.finrank ℂ (constSubspace Γ) = Fintype.card (Quotient Γ) := by
  rw [(constSubspaceEquiv Γ).finrank_eq, Module.finrank_fintype_fun_eq_card]

private def fourierMap [Fintype H] (f : AddChar G (AddChar H ℂ)) : (H → ℂ) →ₗ[ℂ] (G → ℂ) :=
  { toFun := fun φ a ↦ ∑ b : H, f a b * φ b,
    map_add' := fun _ _ ↦ by ext a; simp [mul_add, Finset.sum_add_distrib],
    map_smul' := fun _ _ ↦ by
      ext a; simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }

private def negMap (X : Type*) [AddCommGroup X] : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  { toFun := fun ψ a ↦ ψ (-a), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def fourierAdjoint [Fintype G] (f : AddChar G (AddChar H ℂ)) : (G → ℂ) →ₗ[ℂ] (H → ℂ) :=
  (fourierMap (Pairing.flip f)).comp (negMap G)

private theorem fourierAdjoint_comp_fourierMap [Fintype G] [Fintype H]
    {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) (φ : H → ℂ) :
    fourierAdjoint f (fourierMap f φ) = (Fintype.card G : ℂ) • φ := by
  classical
  ext b₀; simp only [fourierAdjoint, LinearMap.comp_apply, fourierMap, negMap, LinearMap.coe_mk,
    AddHom.coe_mk, Pairing.flip_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum (b : H) : (∑ a : G, f a b₀ * f (-a) b) =
      if b = b₀ then (Fintype.card G : ℂ) else 0 := by
    have hterm : (∑ a : G, f a b₀ * f (-a) b) = ∑ a : G, Pairing.flip f (b₀ - b) a :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [AddChar.map_neg_eq_inv, AddChar.inv_apply', ← div_eq_mul_inv,
          ← (f a).map_sub_eq_div, Pairing.flip_apply]
    rw [hterm, AddChar.sum_eq_ite]; split_ifs with h₁ h₂ h₂ <;> first
      | rfl
      | exact False.elim (h₂ (sub_eq_zero.mp (hf.right_eq_zero fun a ↦
          by simpa using congrArg (fun χ : AddChar G ℂ ↦ χ a) h₁)).symm)
      | exact False.elim (h₁ (by rw [h₂, sub_self, AddChar.map_zero_eq_one, AddChar.one_eq_zero]))
  simp_rw [← mul_assoc, ← Finset.sum_mul, hsum, ite_mul, zero_mul, Finset.sum_ite_eq']; simp

private theorem fourierMap_injective [Finite G] [Fintype H]
    {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) :
    Function.Injective (fourierMap f) := by
  let _ := Fintype.ofFinite G; rw [injective_iff_map_eq_zero]; intro φ hφ
  have h := fourierAdjoint_comp_fourierMap hf φ; rw [hφ, map_zero, eq_comm, smul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem fourierAdjoint_injective [Fintype G] [Finite H]
    {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) :
    Function.Injective (fourierAdjoint f) := fun _ _ h ↦ by
  let _ := Fintype.ofFinite H
  ext a; simpa [negMap] using congrArg (fun g : G → ℂ ↦ g (-a)) (fourierMap_injective hf.flip h)

private theorem fourierMap_constSubspace_le [Fintype H]
    (f : AddChar G (AddChar H ℂ)) (Γ : Setoid H) :
    (constSubspace Γ).map (fourierMap f) ≤ constSubspace (leftDual f Γ) := by
  classical
  rintro _ ⟨φ, hφ, rfl⟩ a₁ a₂ ha; rw [leftDual_rel_iff] at ha
  have hval (a : G) : fourierMap f φ a =
      ∑ B : Quotient Γ, Quotient.lift φ hφ B * ∑ b : H with Quotient.mk Γ b = B, f a b := by
    rw [show fourierMap f φ a = ∑ b : H, f a b * φ b from rfl,
      ← Finset.sum_fiberwise (s := Finset.univ) (g := Quotient.mk Γ)]
    refine Finset.sum_congr rfl fun B _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [show φ b = Quotient.lift φ hφ B by rw [← (Finset.mem_filter.mp hb).2]; rfl, mul_comm]
  rw [hval a₁, hval a₂]; exact Finset.sum_congr rfl fun B _ ↦ congrArg (_ * ·) (ha B)

private theorem card_le_of_map_constSubspace {X Y : Type*} {Γ : Setoid X} {Λ : Setoid Y}
    [Fintype (Quotient Γ)] [Fintype (Quotient Λ)] {L : (X → ℂ) →ₗ[ℂ] (Y → ℂ)}
    (hL : Function.Injective L) (hle : (constSubspace Γ).map L ≤ constSubspace Λ) :
    Fintype.card (Quotient Γ) ≤ Fintype.card (Quotient Λ) := by
  have _ := (constSubspaceEquiv Λ).symm.finiteDimensional
  have hfin := (Submodule.equivMapOfInjective L hL (constSubspace Γ)).symm.finrank_eq
  rw [← finrank_constSubspace Γ, ← finrank_constSubspace Λ, ← hfin]
  exact Submodule.finrank_mono hle

private theorem map_constSubspace_eq_of_card {X Y : Type*} {Γ : Setoid X} {Λ : Setoid Y}
    [Fintype (Quotient Γ)] [Fintype (Quotient Λ)] {L : (X → ℂ) →ₗ[ℂ] (Y → ℂ)}
    (hL : Function.Injective L) (hle : (constSubspace Γ).map L ≤ constSubspace Λ)
    (hcard : Fintype.card (Quotient Γ) = Fintype.card (Quotient Λ)) :
    (constSubspace Γ).map L = constSubspace Λ := by
  have _ := (constSubspaceEquiv Λ).symm.finiteDimensional
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hfin := (Submodule.equivMapOfInjective L hL (constSubspace Γ)).symm.finrank_eq
  rw [hfin, finrank_constSubspace, finrank_constSubspace, hcard]

private theorem card_quotient_le_of_le {X : Type*} {r₁ r₂ : Setoid X}
    [Fintype (Quotient r₁)] [Fintype (Quotient r₂)] (h : r₁ ≤ r₂) :
    Fintype.card (Quotient r₂) ≤ Fintype.card (Quotient r₁) := by
  refine Fintype.card_le_of_surjective (Quotient.map' id fun _ _ hxy ↦ h hxy) fun q₂ ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₂; exact ⟨Quotient.mk r₁ x, rfl⟩

/-- Under a nondegenerate pairing, `0` forms a singleton block of `leftDual f Γ`. -/
theorem leftDual_zero_iff [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Γ : Setoid H) (a : G) : leftDual f Γ a 0 ↔ a = 0 := by
  classical
  refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ (leftDual f Γ).refl 0⟩; rw [leftDual_rel_iff] at ha
  have hsum : (∑ b : H, f a b) = (Fintype.card H : ℂ) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := Quotient.mk Γ) (f a),
      Finset.sum_congr rfl fun B _ ↦ ha B,
      Finset.sum_fiberwise (s := Finset.univ) (g := Quotient.mk Γ) (f 0)]; simp
  rw [AddChar.sum_eq_ite] at hsum; split_ifs at hsum with hz
  · exact hf.left_eq_zero fun b ↦ by simpa using congrArg (fun χ : AddChar H ℂ ↦ χ b) hz
  · exact absurd hsum.symm (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Under a nondegenerate pairing, `0` forms a singleton block of `rightDual f Λ`. -/
theorem rightDual_zero_iff [Fintype G] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Λ : Setoid G) (b : H) : rightDual f Λ b 0 ↔ b = 0 :=
  leftDual_zero_iff hf.flip Λ b

/-- Gluesing-Luerssen block-count inequality: `|Γ| ≤ |leftDual f Γ|` for nondegenerate `f`. -/
theorem card_quotient_le_leftDual [Finite G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Γ : Setoid H) [Fintype (Quotient Γ)]
    [Fintype (Quotient (leftDual f Γ))] :
    Fintype.card (Quotient Γ) ≤ Fintype.card (Quotient (leftDual f Γ)) :=
  card_le_of_map_constSubspace (fourierMap_injective hf) (fourierMap_constSubspace_le f Γ)

/-- Dual block-count inequality: `|Λ| ≤ |rightDual f Λ|` for nondegenerate `f`. -/
theorem card_quotient_le_rightDual [Fintype G] [Finite H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Λ : Setoid G) [Fintype (Quotient Λ)]
    [Fintype (Quotient (rightDual f Λ))] :
    Fintype.card (Quotient Λ) ≤ Fintype.card (Quotient (rightDual f Λ)) := by
  classical
  let _ := Fintype.ofFinite H; have hle := card_quotient_le_leftDual hf.flip Λ
  simp_rw [Fintype.card_eq_nat_card] at hle ⊢; rwa [rightDual_def]

/-- Bidual refinement: `rightDual f (leftDual f Γ) ≤ Γ`. -/
theorem rightDual_leftDual_le [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Γ : Setoid H) : rightDual f (leftDual f Γ) ≤ Γ := by
  classical
  intro b₁ b₂ hb
  let φ : H → ℂ := fun b ↦ if Quotient.mk Γ b = Quotient.mk Γ b₁ then 1 else 0
  have hφ : φ ∈ constSubspace Γ := fun _ _ hy ↦ by simp only [φ, Quotient.sound hy]
  have hneg : negMap G (fourierMap f φ) ∈ constSubspace (leftDual f Γ) := fun _ _ ha ↦
    (fourierMap_constSubspace_le f Γ (Submodule.mem_map_of_mem hφ)) _ _ (leftDual_neg_rel f Γ ha)
  have heq : fourierAdjoint f (fourierMap f φ) b₁ = fourierAdjoint f (fourierMap f φ) b₂ :=
    (fourierMap_constSubspace_le (Pairing.flip f) (leftDual f Γ)
      (Submodule.mem_map_of_mem hneg)) b₁ b₂ hb
  rw [fourierAdjoint_comp_fourierMap hf] at heq
  simp only [Pi.smul_apply, smul_eq_mul, φ, ↓reduceIte, mul_one] at heq
  split_ifs at heq with hq
  · exact Γ.symm (Quotient.exact hq)
  · rw [mul_zero] at heq; exact absurd heq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Left bidual refinement: `leftDual f (rightDual f Λ) ≤ Λ`. -/
theorem leftDual_rightDual_le [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Λ : Setoid G) : leftDual f (rightDual f Λ) ≤ Λ :=
  rightDual_leftDual_le hf.flip Λ

/-- A partition `Γ` is reflexive if and only if `|Γ| = |leftDual f Γ|`. -/
theorem isReflexive_iff_card_eq [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Γ : Setoid H) [Fintype (Quotient Γ)]
    [Fintype (Quotient (leftDual f Γ))] :
    IsReflexive f Γ ↔ Fintype.card (Quotient Γ) = Fintype.card (Quotient (leftDual f Γ)) := by
  classical
  refine ⟨fun hΓ ↦ ?_, fun hcard ↦ ?_⟩
  · have h₁ := card_quotient_le_leftDual hf Γ
    have h₂ := card_quotient_le_rightDual hf (leftDual f Γ)
    simp_rw [Fintype.card_eq_nat_card] at h₁ h₂ ⊢; rw [← hΓ] at h₂; exact le_antisymm h₁ h₂
  · have hmap_eq := map_constSubspace_eq_of_card (fourierMap_injective hf)
      (fourierMap_constSubspace_le f Γ) hcard
    have hflip_le :
        (constSubspace (leftDual f Γ)).map (fourierMap (Pairing.flip f)) ≤ constSubspace Γ := by
      rintro _ ⟨ψ, hψ, rfl⟩
      obtain ⟨φ, hφ, hφeq⟩ := hmap_eq ▸ show negMap G ψ ∈ constSubspace (leftDual f Γ) from
        fun _ _ ha ↦ hψ _ _ (leftDual_neg_rel f Γ ha)
      have hcomp : fourierMap (Pairing.flip f) ψ = (Fintype.card G : ℂ) • φ := by
        rw [← fourierAdjoint_comp_fourierMap hf φ, hφeq]; dsimp [fourierAdjoint]
        congr 1; ext a; simp [negMap]
      exact hcomp ▸ (constSubspace Γ).smul_mem _ hφ
    have hflip_eq := map_constSubspace_eq_of_card (fourierMap_injective hf.flip) hflip_le hcard.symm
    refine le_antisymm (fun b₁ b₂ hb ↦ ?_) (rightDual_leftDual_le hf Γ)
    rw [rightDual_rel_iff]; intro A
    let ψA : G → ℂ := fun a ↦ if Quotient.mk (leftDual f Γ) a = A then 1 else 0
    have hmem : fourierMap (Pairing.flip f) ψA ∈ constSubspace Γ :=
      hflip_eq ▸ Submodule.mem_map_of_mem (fun _ _ h ↦ by simp only [ψA, Quotient.sound h])
    simpa [fourierMap, ψA, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] using hmem b₁ b₂ hb

/-- A partition `Λ` of `G` is left-reflexive if and only if `|Λ| = |rightDual f Λ|`. -/
theorem isReflexiveLeft_iff_card_eq [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Λ : Setoid G) [Fintype (Quotient Λ)]
    [Fintype (Quotient (rightDual f Λ))] :
    IsReflexiveLeft f Λ ↔ Fintype.card (Quotient Λ) = Fintype.card (Quotient (rightDual f Λ)) := by
  classical
  rw [isReflexiveLeft_iff_isReflexive_flip]; have h := isReflexive_iff_card_eq hf.flip Λ
  simp_rw [Fintype.card_eq_nat_card] at h ⊢; rwa [rightDual_def]

/-- Four-way characterization of mutually dual partitions (Gluesing-Luerssen [18, Thm 2.4]). -/
theorem isMutuallyDual_tfae [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (Λ : Setoid G) (Γ : Setoid H)
    [Fintype (Quotient Λ)] [Fintype (Quotient Γ)] : List.TFAE
      [ IsMutuallyDual f Λ Γ, IsReflexive f Γ ∧ Λ = leftDual f Γ,
        IsReflexiveLeft f Λ ∧ Γ = rightDual f Λ,
        Fintype.card (Quotient Λ) ≤ Fintype.card (Quotient Γ) ∧ Λ ≤ leftDual f Γ ] := by
  classical
  tfae_have 1 → 2 := fun ⟨hΛ, hΓ⟩ ↦ by
    have hΛeq := le_antisymm hΛ ((leftDual_mono f hΓ).trans (leftDual_rightDual_le hf Λ))
    have hΓeq := le_antisymm hΓ ((rightDual_mono f hΛ).trans (rightDual_leftDual_le hf Γ))
    exact ⟨by rw [isReflexive_iff, ← hΛeq, hΓeq], hΛeq⟩
  tfae_have 2 → 3 := fun ⟨hΓ, hΛ⟩ ↦ ⟨by rw [isReflexiveLeft_iff, hΛ, ← hΓ], by rw [hΛ, ← hΓ]⟩
  tfae_have 3 → 1 := fun ⟨hΛ, hΓ⟩ ↦ ⟨by rw [isReflexiveLeft_iff] at hΛ; rw [hΓ, ← hΛ], le_of_eq hΓ⟩
  tfae_have 2 → 4 := fun ⟨hΓ, hΛ⟩ ↦ by
    have hcard := (isReflexive_iff_card_eq hf Γ).mp hΓ
    simp_rw [Fintype.card_eq_nat_card] at hcard ⊢; exact ⟨by rw [hΛ, ← hcard], le_of_eq hΛ⟩
  tfae_have 4 → 1 := fun ⟨hle_card, hΛ⟩ ↦ by
    have h₁ := card_quotient_le_leftDual hf Γ; have h₂ := card_quotient_le_of_le hΛ
    simp_rw [Fintype.card_eq_nat_card] at h₁ h₂ hle_card
    have hcard_Γ : Fintype.card (Quotient Γ) = Fintype.card (Quotient (leftDual f Γ)) := by
      simp_rw [Fintype.card_eq_nat_card]; exact le_antisymm h₁ (h₂.trans hle_card)
    have hcard_Λ : Fintype.card (Quotient Λ) = Fintype.card (Quotient (leftDual f Γ)) := by
      simp_rw [Fintype.card_eq_nat_card]; exact le_antisymm (hle_card.trans h₁) h₂
    have hbij := (Fintype.bijective_iff_surjective_and_card
      (Quotient.map' id fun _ _ hxy ↦ hΛ hxy)).mpr ⟨fun q₂ ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q₂; exact ⟨Quotient.mk Λ x, rfl⟩, hcard_Λ⟩
    have hΛeq : Λ = leftDual f Γ := Setoid.ext fun x y ↦
      ⟨fun hxy ↦ hΛ hxy, fun hxy ↦ Quotient.exact (hbij.1 (Quotient.sound hxy))⟩
    have hΓref := (isReflexive_iff_card_eq hf Γ).mpr hcard_Γ
    rw [isReflexive_iff, ← hΛeq] at hΓref; exact ⟨hΛ, le_of_eq hΓref⟩
  tfae_finish

/-- For any nontrivial finite abelian group `H`, `⊤` is never reflexive. -/
theorem not_isReflexive_top [Fintype G] [Fintype H] [Nontrivial H]
    {f : AddChar G (AddChar H ℂ)} (hf : Pairing.Nondegenerate f) :
    ¬ IsReflexive f (⊤ : Setoid H) := by
  intro h; obtain ⟨b, hb⟩ := exists_ne (0 : H); rw [isReflexive_iff] at h
  exact hb ((rightDual_zero_iff hf _ b).mp (by rw [← h]; trivial))
end GluesingLuerssen

/-! ### 4. Partition distributions and MacWilliams identity -/
section MacWilliams
/-- Number of elements of `S : Set H` lying in the block `B : Quotient Γ`. -/
def blockCount {H : Type*} [Fintype H] (Γ : Setoid H) (S : Set H) (B : Quotient Γ) : ℕ :=
  let _ := Classical.decPred (· ∈ S); let _ := Classical.decEq (Quotient Γ)
  (Finset.univ.filter fun b : H ↦ b ∈ S ∧ Quotient.mk Γ b = B).card

/-- Definitional cardinality formula for `blockCount`. -/
theorem blockCount_def {H : Type*} [Fintype H] (Γ : Setoid H) (S : Set H) (B : Quotient Γ)
    [DecidablePred (· ∈ S)] [DecidableEq (Quotient Γ)] :
    blockCount Γ S B = (Finset.univ.filter fun b : H ↦ b ∈ S ∧ Quotient.mk Γ b = B).card := by
  classical
  rw [blockCount]; congr 1; ext b; simp

/-- Summing `blockCount` over all blocks recovers the cardinality of `S`. -/
theorem sum_blockCount_eq_card {H : Type*} [Fintype H] (Γ : Setoid H) (S : Set H)
    [Fintype (Quotient Γ)] [DecidablePred (· ∈ S)] :
    ∑ B : Quotient Γ, blockCount Γ S B = (Finset.univ.filter (· ∈ S)).card := by
  classical
  simp_rw [blockCount_def, Finset.card_eq_sum_ones]
  rw [← Finset.sum_fiberwise (s := Finset.univ.filter (· ∈ S)) (g := Quotient.mk Γ) (fun _ ↦ 1)]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

/-- Two subsets `S₁, S₂ : Set H` have the same `Γ`-distribution if all block counts match. -/
def SameDist {H : Type*} [Fintype H] (Γ : Setoid H) (S₁ S₂ : Set H) : Prop :=
  ∀ B : Quotient Γ, blockCount Γ S₁ B = blockCount Γ S₂ B

/-- Definitional formula for `SameDist`. -/
theorem sameDist_def {H : Type*} [Fintype H] (Γ : Setoid H) (S₁ S₂ : Set H) :
    SameDist Γ S₁ S₂ = (∀ B : Quotient Γ, blockCount Γ S₁ B = blockCount Γ S₂ B) := by rfl

/-- Characterization of `SameDist`. -/
@[simp, grind =] theorem sameDist_iff {H : Type*} [Fintype H] (Γ : Setoid H) (S₁ S₂ : Set H) :
    SameDist Γ S₁ S₂ ↔ ∀ B : Quotient Γ, blockCount Γ S₁ B = blockCount Γ S₂ B := Iff.rfl

/-- Subgroups with the same partition distribution have equal cardinalities. -/
theorem SameDist.card_eq {H : Type*} [AddCommGroup H] [Fintype H] {Γ : Setoid H}
    {D₁ D₂ : AddSubgroup H} [Fintype D₁] [Fintype D₂]
    (h : SameDist Γ (D₁ : Set H) (D₂ : Set H)) : Fintype.card D₁ = Fintype.card D₂ := by
  classical
  have hsum : (∑ B : Quotient Γ, blockCount Γ (D₁ : Set H) B) =
      ∑ B : Quotient Γ, blockCount Γ (D₂ : Set H) B := Finset.sum_congr rfl fun B _ ↦ h B
  simpa [sum_blockCount_eq_card, Fintype.card_subtype] using hsum
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
private theorem sum_addSubgroup_char_eq_ite
    (f : AddChar G (AddChar H ℂ)) (C : AddSubgroup G) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ rightAnn f C)] (b : H) :
    (∑ a : G with a ∈ C, f a b) = if b ∈ rightAnn f C then (Nat.card C : ℂ) else 0 := by
  classical
  let χ : AddChar C ℂ := (Pairing.flip f b).compAddMonoidHom C.subtype
  have hsub : (∑ a : G with a ∈ C, f a b) = ∑ a : C, χ a := by
    simpa [χ] using Finset.sum_subtype (Finset.univ.filter (· ∈ C))
      (p := (· ∈ C)) (fun _ ↦ by simp) (fun a ↦ f a b)
  rw [hsub, AddChar.sum_eq_ite, Nat.card_eq_fintype_card]
  have htriv : χ = 0 ↔ b ∈ rightAnn f C := by
    rw [AddChar.eq_zero_iff, mem_rightAnn_iff]
    exact ⟨fun h a ha ↦ h ⟨a, ha⟩, fun h ⟨a, ha⟩ ↦ h a ha⟩
  split_ifs with h₁ h₂ h₂ <;> first
  | rfl | exact absurd (htriv.mp h₁) h₂ | exact absurd (htriv.mpr h₂) h₁
variable [Fintype H]
/-- General partition MacWilliams identity for subgroup annihilators (Eq. 2.5). -/
theorem card_mul_blockCount_rightAnn_eq (f : AddChar G (AddChar H ℂ)) {Λ : Setoid G} {Γ : Setoid H}
    (h : Λ ≤ leftDual f Γ) (C : AddSubgroup G) [Fintype C] [Fintype (Quotient Λ)]
    (B : Quotient Γ) : (Fintype.card C : ℂ) * (blockCount Γ (rightAnn f C : Set H) B : ℂ) =
      ∑ A : Quotient Λ, (blockCount Λ (C : Set G) A : ℂ) * leftKrawtchouk f Λ Γ A B := by
  classical
  have hfib : (∑ A : Quotient Λ, (blockCount Λ (C : Set G) A : ℂ) * leftKrawtchouk f Λ Γ A B) =
      ∑ a : G with a ∈ (C : Set G), ∑ b : H with Quotient.mk Γ b = B, f a b := by
    rw [← Finset.sum_fiberwise (s := Finset.univ.filter (· ∈ (C : Set G)))
      (g := Quotient.mk Λ) (f := fun a ↦ ∑ b : H with Quotient.mk Γ b = B, f a b)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [blockCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul,
      Finset.filter_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [one_mul, ← ha.2, leftKrawtchouk_mk h a B]
  rw [hfib, Finset.sum_comm]; simp_rw [SetLike.mem_coe, sum_addSubgroup_char_eq_ite f C]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm, blockCount_def, ← Nat.card_eq_fintype_card, Finset.filter_filter]
  congr 2; congr 1; ext b; simp [and_comm]

/-- MacWilliams distribution invariance (Eq. 2.6): equal `Λ`-distributions preserve `Γ`-dist. -/
theorem sameDist_rightAnn_of_sameDist (f : AddChar G (AddChar H ℂ)) {Λ : Setoid G} {Γ : Setoid H}
    (h : Λ ≤ leftDual f Γ) {C₁ C₂ : AddSubgroup G}
    (hdist : SameDist Λ (C₁ : Set G) (C₂ : Set G)) :
    SameDist Γ (rightAnn f C₁ : Set H) (rightAnn f C₂ : Set H) := by
  classical
  intro B
  have hmul : (Fintype.card C₁ : ℂ) * (blockCount Γ (rightAnn f C₁ : Set H) B : ℂ) =
      (Fintype.card C₁ : ℂ) * (blockCount Γ (rightAnn f C₂ : Set H) B : ℂ) := by
    rw [card_mul_blockCount_rightAnn_eq f h C₁ B,
      show (Fintype.card C₁ : ℂ) = Fintype.card C₂ from congrArg _ hdist.card_eq,
      card_mul_blockCount_rightAnn_eq f h C₂ B]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [hdist A]
  exact Nat.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hmul)

/-- Dual partition MacWilliams identity for `leftAnn`. -/
theorem card_mul_blockCount_leftAnn_eq (f : AddChar G (AddChar H ℂ)) {Λ : Setoid G} {Γ : Setoid H}
    (h : Γ ≤ rightDual f Λ) (D : AddSubgroup H) [Fintype D] [Fintype (Quotient Γ)]
    (A : Quotient Λ) : (Fintype.card D : ℂ) * (blockCount Λ (leftAnn f D : Set G) A : ℂ) =
      ∑ B : Quotient Γ, (blockCount Γ (D : Set H) B : ℂ) * rightKrawtchouk f Λ Γ B A :=
  card_mul_blockCount_rightAnn_eq (Pairing.flip f) h D A

/-- Dual MacWilliams distribution invariance for `leftAnn`. -/
theorem sameDist_leftAnn_of_sameDist (f : AddChar G (AddChar H ℂ)) {Λ : Setoid G} {Γ : Setoid H}
    (h : Γ ≤ rightDual f Λ) {D₁ D₂ : AddSubgroup H}
    (hdist : SameDist Γ (D₁ : Set H) (D₂ : Set H)) :
    SameDist Λ (leftAnn f D₁ : Set G) (leftAnn f D₂ : Set G) :=
  sameDist_rightAnn_of_sameDist (Pairing.flip f) h hdist
end MacWilliams

/-! ### 5. Orbit partition reflexivity and field scale invariance -/
section Orbit
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
/-- Orbit equivalence relation on `H` induced by a subgroup `K ≤ (AddMonoid.End H)ˣ`. -/
def orbitSetoid (K : Subgroup (AddMonoid.End H)ˣ) : Setoid H := MulAction.orbitRel K H

/-- Definitional formula for `orbitSetoid`. -/
theorem orbitSetoid_def (K : Subgroup (AddMonoid.End H)ˣ) :
    orbitSetoid K = MulAction.orbitRel K H := by rfl

/-- Equivalence characterization for `orbitSetoid`. -/
@[simp] theorem orbitSetoid_rel_iff (K : Subgroup (AddMonoid.End H)ˣ) (x y : H) :
    orbitSetoid K x y ↔ ∃ σ ∈ K, σ • x = y := by
  rw [orbitSetoid_def]
  exact ⟨fun ⟨⟨σ, hσ⟩, h⟩ ↦ ⟨σ⁻¹, K.inv_mem hσ, by simp [← h]⟩,
    fun ⟨σ, hσ, h⟩ ↦ ⟨⟨σ⁻¹, K.inv_mem hσ⟩, by simp [← h]⟩⟩

private def adjEnd [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (σ : AddMonoid.End H) : AddMonoid.End G :=
  let e := equivAddCharOfNondegenerate hf
  e.symm.toAddMonoidHom.comp <| AddMonoidHom.comp
    { toFun := fun ψ : AddChar H ℂ ↦ ψ.compAddMonoidHom σ
      map_zero' := by ext b; exact AddChar.zero_apply (σ b)
      map_add' := fun ψ₁ ψ₂ ↦ by ext b; exact AddChar.add_apply ψ₁ ψ₂ (σ b) }
    e.toAddMonoidHom

private theorem apply_adjEnd [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (σ : AddMonoid.End H) (a : G) (b : H) :
    f (adjEnd hf σ a) b = f a (σ b) := by
  change f ((equivAddCharOfNondegenerate hf).symm
    (((equivAddCharOfNondegenerate hf) a).compAddMonoidHom σ)) b = f a (σ b)
  rw [apply_equivAddCharOfNondegenerate_symm]; rfl

private def adjUnitHom [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) : (AddMonoid.End H)ˣ →* (AddMonoid.End G)ˣ :=
  have h1 : adjEnd hf 1 = 1 := by ext a; exact hf.left_inj fun b ↦ by rw [apply_adjEnd]; rfl
  have hmul (σ τ : AddMonoid.End H) : adjEnd hf (σ * τ) = adjEnd hf τ * adjEnd hf σ := by
    ext a; refine hf.left_inj fun b ↦ ?_
    change f (adjEnd hf (σ * τ) a) b = f (adjEnd hf τ (adjEnd hf σ a)) b
    rw [apply_adjEnd, apply_adjEnd, apply_adjEnd]; rfl
  { toFun := fun σ ↦
      { val := adjEnd hf (σ⁻¹ : (AddMonoid.End H)ˣ).1, inv := adjEnd hf (σ : (AddMonoid.End H)ˣ).1
        val_inv := by rw [← hmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, h1]
        inv_val := by rw [← hmul, ← Units.val_mul, inv_mul_cancel, Units.val_one, h1] },
    map_one' := Units.ext (by simp [h1]),
    map_mul' := fun _ _ ↦ Units.ext (by simp only [mul_inv_rev, Units.val_mul]; exact hmul _ _) }

/-- Every automorphism-orbit partition is reflexive under every nondegenerate pairing
(Gluesing-Luerssen [18, Thm 2.6]). -/
theorem isReflexive_orbitSetoid [Fintype G] [Fintype H] {f : AddChar G (AddChar H ℂ)}
    (hf : Pairing.Nondegenerate f) (K : Subgroup (AddMonoid.End H)ˣ) :
    IsReflexive f (orbitSetoid K) := by
  classical
  let K' : Subgroup (AddMonoid.End G)ˣ := K.map (adjUnitHom hf)
  let Γ := orbitSetoid K; let Λ := orbitSetoid K'
  have hadj (σ : (AddMonoid.End H)ˣ) (a : G) (b : H) : f (adjUnitHom hf σ • a) b = f a (σ⁻¹ • b) :=
    apply_adjEnd hf (σ⁻¹ : (AddMonoid.End H)ˣ).1 a b
  have hle : Λ ≤ leftDual f Γ := by
    rintro a₁ a₂ ha; rw [orbitSetoid_rel_iff] at ha; obtain ⟨τ, ⟨σ, hσ, rfl⟩, rfl⟩ := ha
    rw [leftDual_rel_iff]; intro B
    have hmk (b : H) : Quotient.mk Γ (σ • b) = Quotient.mk Γ b :=
      Quotient.sound ((orbitSetoid_rel_iff K _ _).mpr ⟨σ⁻¹, K.inv_mem hσ, by simp⟩)
    refine Finset.sum_equiv ⟨(σ • ·), (σ⁻¹ • ·), inv_smul_smul σ, smul_inv_smul σ⟩
      (fun b ↦ by simp [hmk]) fun b _ ↦ ?_
    simp only [Equiv.coe_fn_mk, hadj σ a₁ (σ • b), inv_smul_smul]
  have hmap : (constSubspace Λ).map (fourierAdjoint f) ≤ constSubspace Γ := by
    rintro _ ⟨ψ, hψ, rfl⟩ b₁ b₂ hb; rw [orbitSetoid_rel_iff] at hb; obtain ⟨σ, hσ, rfl⟩ := hb
    change (∑ a : G, f a b₁ * ψ (-a)) = ∑ a : G, f a (σ • b₁) * ψ (-a)
    let τ := adjUnitHom hf σ
    refine Fintype.sum_equiv ⟨(τ • ·), (τ⁻¹ • ·), inv_smul_smul τ, smul_inv_smul τ⟩ _ _ fun a ↦ ?_
    have hψ' := hψ (-a) (τ • (-a)) ((orbitSetoid_rel_iff K' _ _).mpr ⟨τ, ⟨σ, hσ, rfl⟩, rfl⟩)
    have hf' : f a b₁ = f (τ • a) (σ • b₁) := by rw [hadj σ a (σ • b₁), inv_smul_smul]
    have hneg : τ • (-a) = -(τ • a) := map_neg (τ : AddMonoid.End G) a
    rw [hneg] at hψ'; simp only [Equiv.coe_fn_mk, ← hψ', ← hf']
  exact (isReflexive_iff_card_eq hf Γ).mpr (le_antisymm (card_quotient_le_leftDual hf Γ)
    ((card_quotient_le_of_le hle).trans (card_le_of_map_constSubspace
      (fourierAdjoint_injective hf) hmap)))
end Orbit

section ScaleInvariant
/-- A partition `Γ` of an `F`-vector space `H` is `F`-scale-invariant if `Γ x (c • x)`. -/
def IsScaleInvariant (F : Type*) [Field F] {H : Type*} [AddCommGroup H] [Module F H]
    (Γ : Setoid H) : Prop := ∀ (c : Fˣ) (x : H), Γ x (c • x)

/-- Definitional formula for `IsScaleInvariant`. -/
theorem isScaleInvariant_def (F : Type*) [Field F] {H : Type*} [AddCommGroup H] [Module F H]
    (Γ : Setoid H) : IsScaleInvariant F Γ = (∀ (c : Fˣ) (x : H), Γ x (c • x)) := by rfl

/-- Characterization of `IsScaleInvariant`. -/
@[simp, grind =] theorem isScaleInvariant_iff (F : Type*) [Field F] {H : Type*}
    [AddCommGroup H] [Module F H] (Γ : Setoid H) :
    IsScaleInvariant F Γ ↔ ∀ (c : Fˣ) (x : H), Γ x (c • x) := Iff.rfl

/-- Quotient characterization of `IsScaleInvariant`. -/
theorem isScaleInvariant_iff_mk_smul (F : Type*) [Field F] {H : Type*} [AddCommGroup H]
    [Module F H] (Γ : Setoid H) :
    IsScaleInvariant F Γ ↔ ∀ (c : Fˣ) (x : H), Quotient.mk Γ (c • x) = Quotient.mk Γ x :=
  ⟨fun h c x ↦ Quotient.sound (Γ.symm' (h c x)), fun h c x ↦ Γ.symm' (Quotient.exact (h c x))⟩

open scoped Pointwise in
/-- Blockwise set-action characterization of `IsScaleInvariant`. -/
theorem isScaleInvariant_iff_smul_classes (F : Type*) [Field F] {H : Type*} [AddCommGroup H]
    [Module F H] (Γ : Setoid H) :
    IsScaleInvariant F Γ ↔ ∀ B ∈ Γ.classes, ∀ c : F, c ≠ 0 → c • B = B := by
  classical
  refine ⟨?_, fun h c x ↦ ?_⟩
  · rintro h B ⟨y, rfl⟩ c hc; let u : Fˣ := Units.mk0 c hc; ext z
    refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ Γ.trans' (Γ.symm' (h u x)) hx,
      fun hz ↦ ⟨u⁻¹ • z, Γ.trans' (Γ.symm' (h u⁻¹ z)) hz, by change u • (u⁻¹ • z) = z; simp⟩⟩
  · have hc := h {y : H | Γ y x} (Γ.mem_classes x) (c : F) c.ne_zero
    exact Γ.symm' (by rw [← hc]; exact ⟨x, Γ.refl' x, rfl⟩ : c • x ∈ {y : H | Γ y x})
variable {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
/-- Character pairing on an `F`-vector space induced by a bilinear form `B` and `χ`. -/
def bilinearPairing (B : H →ₗ[F] H →ₗ[F] F) (χ : AddChar F ℂ) : AddChar H (AddChar H ℂ) where
  toFun a := χ.compAddMonoidHom (B a).toAddMonoidHom
  map_zero_eq_one' := by ext b; simp
  map_add_eq_mul' _ _ := by ext b; simp [AddChar.map_add_eq_mul]

/-- Definitional formula for `bilinearPairing`. -/
theorem bilinearPairing_def (B : H →ₗ[F] H →ₗ[F] F) (χ : AddChar F ℂ) (a b : H) :
    bilinearPairing B χ a b = χ (B a b) := by rfl

/-- Evaluation formula for `bilinearPairing`. -/
@[simp, grind =] theorem bilinearPairing_apply (B : H →ₗ[F] H →ₗ[F] F) (χ : AddChar F ℂ)
    (a b : H) : bilinearPairing B χ a b = χ (B a b) := by rfl

/-- `bilinearPairing B χ` is nondegenerate when `B` is nondegenerate and `χ ≠ 0`. -/
theorem nondegenerate_bilinearPairing {B : H →ₗ[F] H →ₗ[F] F}
    (hB : LinearMap.BilinForm.Nondegenerate B) {χ : AddChar F ℂ} (hχ : χ ≠ 0) :
    Pairing.Nondegenerate (bilinearPairing B χ) := by
  refine ⟨fun a ha ↦ hB.1 a fun b ↦ ?_, fun b hb ↦ hB.2 b fun a ↦ ?_⟩
  · by_contra hne; apply hχ; ext t
    simpa [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne] using ha ((t * (B a b)⁻¹) • b)
  · by_contra hne; apply hχ; ext t
    simpa [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne] using hb ((t * (B a b)⁻¹) • a)

/-- Scale invariance of `Γ` is preserved under `leftDual (bilinearPairing B χ)`. -/
theorem isScaleInvariant_leftDual [Fintype H] (B : H →ₗ[F] H →ₗ[F] F) (χ : AddChar F ℂ)
    {Γ : Setoid H} (hΓ : IsScaleInvariant F Γ) :
    IsScaleInvariant F (leftDual (bilinearPairing B χ) Γ) := by
  classical
  intro c a; rw [leftDual_rel_iff]; intro B_cls
  have hmk (b : H) := (isScaleInvariant_iff_mk_smul F Γ).mp hΓ c⁻¹ b
  refine Finset.sum_equiv ⟨(c⁻¹ • ·), (c • ·), smul_inv_smul c, inv_smul_smul c⟩
    (fun b ↦ by simp [hmk]) fun b _ ↦ ?_
  simp [Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Scale invariance of `Γ` is preserved under `rightDual (bilinearPairing B χ)`. -/
theorem isScaleInvariant_rightDual [Fintype H] (B : H →ₗ[F] H →ₗ[F] F) (χ : AddChar F ℂ)
    {Γ : Setoid H} (hΓ : IsScaleInvariant F Γ) :
    IsScaleInvariant F (rightDual (bilinearPairing B χ) Γ) := by
  have h : Pairing.flip (bilinearPairing B χ) = bilinearPairing B.flip χ := by ext a b; rfl
  rw [rightDual_def, h]; exact isScaleInvariant_leftDual B.flip χ hΓ

/-- For finite `F` and scale-invariant `Γ`, block character sums do not depend on `χ ≠ 0`. -/
theorem sum_bilinearPairing_eq_of_isScaleInvariant [Finite F] [Fintype H]
    (B : H →ₗ[F] H →ₗ[F] F) {Γ : Setoid H} (hΓ : IsScaleInvariant F Γ)
    {χ₁ χ₂ : AddChar F ℂ} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0)
    [DecidableEq (Quotient Γ)] (a : H) (B_cls : Quotient Γ) :
    (∑ b : H with Quotient.mk Γ b = B_cls, χ₂ (B a b)) =
      ∑ b : H with Quotient.mk Γ b = B_cls, χ₁ (B a b) := by
  let _ := Fintype.ofFinite F
  have hinj : Function.Injective (fun c : F ↦ χ₁.mulShift c) := fun c₁ c₂ heq ↦ by
    by_contra hne
    have hsub : χ₁.mulShift (c₁ - c₂) = 1 := by
      ext x; have h := congrArg (fun ψ : AddChar F ℂ ↦ ψ x) heq
      simp only [AddChar.mulShift_apply] at h ⊢
      rw [sub_mul, AddChar.map_sub_eq_div, h, div_self (AddChar.val_isUnit χ₁ _).ne_zero]; rfl
    exact h₁ ((AddChar.mulShift_unit_eq_one_iff χ₁ (IsUnit.mk0 _ (sub_ne_zero.mpr hne))).mp hsub)
  obtain ⟨u, hu⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, AddChar.card_eq.symm⟩).2 χ₂
  have hu₀ : u ≠ 0 := fun h ↦ by
    subst h; apply h₂; dsimp only at hu
    rw [AddChar.mulShift_zero, AddChar.one_eq_zero] at hu; exact hu.symm
  let u₀ : Fˣ := Units.mk0 u hu₀
  let e : H ≃ H := ⟨(u₀ • ·), (u₀⁻¹ • ·), inv_smul_smul u₀, smul_inv_smul u₀⟩
  refine Finset.sum_equiv e (fun b ↦ by simp [e, (isScaleInvariant_iff_mk_smul F Γ).mp hΓ u₀ b])
    fun b _ ↦ by rw [← hu, AddChar.mulShift_apply]; simp [e, u₀, map_smul, smul_eq_mul]

/-- Over finite `F`, `leftDual (bilinearPairing B χ) Γ` for scale-invariant `Γ` is independent of
nontrivial `χ` ([21, Rem 1.4]). -/
theorem leftDual_bilinearPairing_eq [Finite F] [Fintype H] (B : H →ₗ[F] H →ₗ[F] F)
    {Γ : Setoid H} (hΓ : IsScaleInvariant F Γ) {χ₁ χ₂ : AddChar F ℂ}
    (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0) :
    leftDual (bilinearPairing B χ₁) Γ = leftDual (bilinearPairing B χ₂) Γ := by
  classical
  ext a c; simp only [leftDual_rel_iff, bilinearPairing_apply]
  have hsum := sum_bilinearPairing_eq_of_isScaleInvariant B hΓ h₁ h₂
  exact ⟨fun h B_cls ↦ by rw [hsum a B_cls, hsum c B_cls]; exact h B_cls,
    fun h B_cls ↦ by rw [← hsum a B_cls, ← hsum c B_cls]; exact h B_cls⟩

/-- Reflexivity of an `F`-scale-invariant partition is independent of nontrivial `χ`. -/
theorem isReflexive_bilinearPairing_iff [Finite F] [Fintype H] {B : H →ₗ[F] H →ₗ[F] F}
    (hB : LinearMap.BilinForm.Nondegenerate B) {Γ : Setoid H} (hΓ : IsScaleInvariant F Γ)
    {χ₁ χ₂ : AddChar F ℂ} (h₁ : χ₁ ≠ 0) (h₂ : χ₂ ≠ 0) :
    IsReflexive (bilinearPairing B χ₁) Γ ↔ IsReflexive (bilinearPairing B χ₂) Γ := by
  classical
  rw [isReflexive_iff_card_eq (nondegenerate_bilinearPairing hB h₁),
    isReflexive_iff_card_eq (nondegenerate_bilinearPairing hB h₂),
    leftDual_bilinearPairing_eq B hΓ h₁ h₂]
end ScaleInvariant

/-! ### 6. Canonical pairings and concrete witnesses -/
section Witnesses
/-- Standard additive character pairing on `ZMod N`: `(a, b) ↦ ZMod.stdAddChar (a * b)`. -/
def zmodPairing (N : ℕ) [NeZero N] : AddChar (ZMod N) (AddChar (ZMod N) ℂ) where
  toFun a := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft a)
  map_zero_eq_one' := by ext b; simp
  map_add_eq_mul' _ _ := by ext b; simp [add_mul, AddChar.map_add_eq_mul]

/-- Definitional formula for `zmodPairing`. -/
theorem zmodPairing_def (N : ℕ) [NeZero N] (a b : ZMod N) :
    zmodPairing N a b = ZMod.stdAddChar (a * b) := by rfl

/-- Evaluation formula for `zmodPairing`. -/
@[simp, grind =] theorem zmodPairing_apply (N : ℕ) [NeZero N] (a b : ZMod N) :
    zmodPairing N a b = ZMod.stdAddChar (a * b) := by rfl

/-- `zmodPairing N` is nondegenerate for every `N ≠ 0`. -/
theorem nondegenerate_zmodPairing (N : ℕ) [NeZero N] : Pairing.Nondegenerate (zmodPairing N) := by
  have h1 (a : ZMod N) (ha : ∀ b : ZMod N, zmodPairing N a b = 1) : a = 0 :=
    ZMod.injective_stdAddChar (by simpa [mul_one] using ha 1)
  exact ⟨h1, fun b hb ↦ h1 b fun a ↦ by simpa [mul_comm] using hb a⟩
section ProdPairing
variable {G₁ G₂ H₁ H₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
  [AddCommGroup H₁] [AddCommGroup H₂]
/-- Product of two character pairings `f₁` and `f₂`. -/
def prodPairing (f₁ : AddChar G₁ (AddChar H₁ ℂ)) (f₂ : AddChar G₂ (AddChar H₂ ℂ)) :
    AddChar (G₁ × G₂) (AddChar (H₁ × H₂) ℂ) where
  toFun a := ⟨fun b ↦ f₁ a.1 b.1 * f₂ a.2 b.2, by simp,
    fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]; ring⟩
  map_zero_eq_one' := by ext b; simp
  map_add_eq_mul' _ _ := by ext b; simp [AddChar.map_add_eq_mul]; ring

/-- Definitional formula for `prodPairing`. -/
theorem prodPairing_def (f₁ : AddChar G₁ (AddChar H₁ ℂ)) (f₂ : AddChar G₂ (AddChar H₂ ℂ))
    (a : G₁ × G₂) (b : H₁ × H₂) : prodPairing f₁ f₂ a b = f₁ a.1 b.1 * f₂ a.2 b.2 := by rfl

/-- Evaluation formula for `prodPairing`. -/
@[simp, grind =] theorem prodPairing_apply (f₁ : AddChar G₁ (AddChar H₁ ℂ))
    (f₂ : AddChar G₂ (AddChar H₂ ℂ)) (a : G₁ × G₂) (b : H₁ × H₂) :
    prodPairing f₁ f₂ a b = f₁ a.1 b.1 * f₂ a.2 b.2 := by rfl

/-- The product of two nondegenerate pairings is nondegenerate. -/
theorem nondegenerate_prodPairing {f₁ : AddChar G₁ (AddChar H₁ ℂ)} {f₂ : AddChar G₂ (AddChar H₂ ℂ)}
    (hf₁ : Pairing.Nondegenerate f₁) (hf₂ : Pairing.Nondegenerate f₂) :
    Pairing.Nondegenerate (prodPairing f₁ f₂) :=
  ⟨fun ⟨_, _⟩ h ↦ Prod.ext (hf₁.left_eq_zero fun b₁ ↦ by simpa using h (b₁, 0))
    (hf₂.left_eq_zero fun b₂ ↦ by simpa using h (0, b₂)),
   fun ⟨_, _⟩ h ↦ Prod.ext (hf₁.right_eq_zero fun a₁ ↦ by simpa using h (a₁, 0))
    (hf₂.right_eq_zero fun a₂ ↦ by simpa using h (0, a₂))⟩
end ProdPairing
private theorem stdAddChar_zmod2_one : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.stdAddChar_coe]; push_cast
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * 1 / 2 = ↑Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

/-- Hamming-weight partition on `ZMod 2 × ZMod 2`. -/
def zmod2HammingSetoid : Setoid (ZMod 2 × ZMod 2) :=
  Setoid.ker fun x : ZMod 2 × ZMod 2 ↦ (if x.1 = 0 then 0 else 1) + (if x.2 = 0 then 0 else 1)

/-- Definitional kernel formula for `zmod2HammingSetoid`. -/
theorem zmod2HammingSetoid_def : zmod2HammingSetoid = Setoid.ker fun x : ZMod 2 × ZMod 2 ↦
    (if x.1 = 0 then 0 else 1) + (if x.2 = 0 then 0 else 1) := by rfl

/-- Equivalence characterization for `zmod2HammingSetoid`. -/
@[simp] theorem zmod2HammingSetoid_rel_iff (x y : ZMod 2 × ZMod 2) :
    zmod2HammingSetoid x y ↔ (if x.1 = 0 then 0 else 1) + (if x.2 = 0 then 0 else 1) =
      (if y.1 = 0 then 0 else 1) + (if y.2 = 0 then 0 else 1) := Iff.rfl

/-- Constructive decidability for `zmod2HammingSetoid`. -/
instance instDecidableRelZMod2Hamming : DecidableRel zmod2HammingSetoid.r :=
  fun x y ↦ decidable_of_iff' _ (zmod2HammingSetoid_rel_iff x y)

private theorem zmod2Hamming_leftDual_block_eq [DecidableEq (Quotient zmod2HammingSetoid)]
    {a c : ZMod 2 × ZMod 2} (h : zmod2HammingSetoid a c) (B : Quotient zmod2HammingSetoid) :
    (∑ b : ZMod 2 × ZMod 2 with Quotient.mk zmod2HammingSetoid b = B,
        prodPairing (zmodPairing 2) (zmodPairing 2) a b) =
      ∑ b : ZMod 2 × ZMod 2 with Quotient.mk zmod2HammingSetoid b = B,
        prodPairing (zmodPairing 2) (zmodPairing 2) c b := by
  rcases (by revert a c h; decide : a = c ∨ (a.1 = c.2 ∧ a.2 = c.1)) with rfl | ⟨h1, h2⟩
  · rfl
  · have hsym (b₁ b₂ : ZMod 2) := Quotient.sound
      (by simp [add_comm] : zmod2HammingSetoid (b₂, b₁) (b₁, b₂))
    exact Finset.sum_equiv (Equiv.prodComm (ZMod 2) (ZMod 2))
      (fun ⟨b₁, b₂⟩ ↦ by simp [hsym b₁ b₂]) fun ⟨b₁, b₂⟩ _ ↦ by simp [h1, h2, mul_comm]

/-- The Hamming-weight partition `zmod2HammingSetoid` is reflexive under `prodPairing`. -/
theorem isReflexive_zmod2HammingSetoid :
    IsReflexive (prodPairing (zmodPairing 2) (zmodPairing 2)) zmod2HammingSetoid := by
  classical
  let f := prodPairing (zmodPairing 2) (zmodPairing 2)
  have hnd := nondegenerate_prodPairing (nondegenerate_zmodPairing 2) (nondegenerate_zmodPairing 2)
  have hle : zmod2HammingSetoid ≤ leftDual f zmod2HammingSetoid := fun a c hac ↦
    (leftDual_rel_iff f zmod2HammingSetoid a c).mpr (zmod2Hamming_leftDual_block_eq hac)
  have hright : zmod2HammingSetoid ≤ rightDual f zmod2HammingSetoid := fun b d hbd ↦ by
    rw [rightDual_rel_iff]; intro A
    have hcomm (x y : ZMod 2 × ZMod 2) : f x y = f y x := by simp [f, mul_comm]
    simp_rw [hcomm _ b, hcomm _ d]; exact zmod2Hamming_leftDual_block_eq hbd A
  exact le_antisymm (hright.trans (rightDual_mono f hle)) (rightDual_leftDual_le hnd _)

/-- Concrete MacWilliams witness for `C = {(0, 0), (1, 1)} ≤ ZMod 2 × ZMod 2`. -/
theorem zmod2RepCode_macWilliams_witness :
    let f := prodPairing (zmodPairing 2) (zmodPairing 2)
    let C : AddSubgroup (ZMod 2 × ZMod 2) :=
      { carrier := {(0, 0), (1, 1)}, zero_mem' := Or.inl rfl,
        add_mem' := fun {x y} hx hy ↦ by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide,
        neg_mem' := fun {x} hx ↦ by rcases hx with rfl | rfl <;> decide }
    rightAnn f C = C ∧
      ∀ B : Quotient zmod2HammingSetoid,
        (Nat.card C : ℂ) * (blockCount zmod2HammingSetoid (rightAnn f C : Set _) B : ℂ) =
          ∑ A : Quotient zmod2HammingSetoid,
            (blockCount zmod2HammingSetoid (C : Set _) A : ℂ) *
              leftKrawtchouk f zmod2HammingSetoid zmod2HammingSetoid A B := by
  classical
  intro f C; have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hann : rightAnn f C = C := by
    ext ⟨b₁, b₂⟩; simp only [mem_rightAnn_iff]
    rcases hcases b₁ with rfl | rfl <;> rcases hcases b₂ with rfl | rfl <;> first
      | exact ⟨fun _ ↦ Or.inl rfl, fun _ _ _ ↦ by simp [f]⟩
      | exact ⟨fun _ ↦ Or.inr rfl, fun _ a ha ↦ by
          rcases ha with rfl | rfl <;> simp [f, stdAddChar_zmod2_one]⟩
      | exact ⟨fun h ↦ absurd (by simpa [f, stdAddChar_zmod2_one] using h (1, 1) (Or.inr rfl))
          (by norm_num), fun h ↦ by rcases h with h | h <;> simp [h10] at h⟩
  refine ⟨hann, fun B ↦ ?_⟩; rw [Nat.card_eq_fintype_card]
  exact card_mul_blockCount_rightAnn_eq f (fun a c hac ↦
    (leftDual_rel_iff f zmod2HammingSetoid a c).mpr (zmod2Hamming_leftDual_block_eq hac)) C B

/-- Nontrivial two-block partition of `ZMod 4` with blocks `{0, 1}` and `{2, 3}`. -/
def zmod4HalfSetoid : Setoid (ZMod 4) := Setoid.ker fun x : ZMod 4 ↦ decide (x.val < 2)

/-- Definitional kernel formula for `zmod4HalfSetoid`. -/
theorem zmod4HalfSetoid_def :
    zmod4HalfSetoid = Setoid.ker fun x : ZMod 4 ↦ decide (x.val < 2) := by rfl

/-- Equivalence characterization for `zmod4HalfSetoid`. -/
@[simp] theorem zmod4HalfSetoid_rel_iff (x y : ZMod 4) :
    zmod4HalfSetoid x y ↔ decide (x.val < 2) = decide (y.val < 2) := Iff.rfl

/-- Constructive decidability for `zmod4HalfSetoid`. -/
instance instDecidableRelZMod4Half : DecidableRel zmod4HalfSetoid.r :=
  fun x y ↦ decidable_of_iff' _ (zmod4HalfSetoid_rel_iff x y)

/-- Sharpness witness: `{{0, 1}, {2, 3}}` of `ZMod 4` is not reflexive under `zmodPairing 4`. -/
theorem not_isReflexive_zmod4HalfSetoid : ¬ IsReflexive (zmodPairing 4) zmod4HalfSetoid := by
  classical
  have hq₁ : Fintype.card (Quotient zmod4HalfSetoid) = 2 := by
    let e : Quotient zmod4HalfSetoid ≃ Bool := Setoid.quotientKerEquivOfRightInverse
      (fun x : ZMod 4 ↦ decide (x.val < 2)) (fun b : Bool ↦ if b then 0 else 2) (by decide)
    rw [Fintype.card_congr e, Fintype.card_bool]
  have hset : (Finset.univ.filter fun b : ZMod 4 ↦
      Quotient.mk zmod4HalfSetoid b = Quotient.mk zmod4HalfSetoid 0) = {0, 1} := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    revert b; decide
  have hsum (u : ZMod 4) : (∑ b : ZMod 4 with Quotient.mk zmod4HalfSetoid b =
      Quotient.mk zmod4HalfSetoid 0, zmodPairing 4 u b) = 1 + ZMod.stdAddChar u := by
    rw [hset, Finset.sum_pair (by decide)]; simp [zmodPairing_apply]
  have hinj : Function.Injective (Quotient.mk (leftDual (zmodPairing 4) zmod4HalfSetoid)) := by
    intro a c hac; have hac' := (leftDual_rel_iff _ _ _ _).mp (Quotient.exact hac)
      (Quotient.mk zmod4HalfSetoid 0)
    rw [hsum a, hsum c] at hac'; exact ZMod.injective_stdAddChar (add_left_cancel hac')
  have hle := Fintype.card_le_of_injective _ hinj; rw [ZMod.card] at hle
  rw [isReflexive_iff_card_eq (nondegenerate_zmodPairing 4) zmod4HalfSetoid]
  simp_rw [Fintype.card_eq_nat_card] at hq₁ hle ⊢; omega
end Witnesses
end PartitionDuality
