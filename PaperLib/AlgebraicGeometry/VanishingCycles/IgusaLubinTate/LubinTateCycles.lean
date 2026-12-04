/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.VanishingCycles.IgusaLubinTate.NewtonIgusaStrata
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lubin–Tate Vanishing Cycles, Non-Abelian Lubin–Tate Correspondence, and Boyer's Trick

This module formalizes the Grothendieck-group machinery underlying the Boyer–Harris–Taylor
vanishing-cycle decomposition on Igusa varieties, stratum-parabolic Frobenius reciprocity on
$\mathrm{GL}_n$, exact half-integral twist cancellation, the non-abelian Lubin–Tate
correspondence, and the Boyer-trick reconstruction of semisimplified Weil representations from
supercuspidal support, together with concrete $n = 2$ and $n = 3$ instantiations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.IgusaLubinTate

universe u

open scoped BigOperators

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s
private lemma addMonoidHom_finset_sum_apply {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A →+ B) (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma finsupp_support_finset_sum {ι α M : Type*} [AddCommMonoid M] [DecidableEq α]
    (s : Finset ι) (f : ι → α →₀ M) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i ↦ (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finsupp.support_add.trans (Finset.union_subset_union_right ih)
private lemma finsupp_sum_finset_sum_index {ι α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (s : Finset ι) (f : ι → α →₀ M) (g : α → M → N)
    (h0 : ∀ a, g a 0 = 0) (hadd : ∀ a m₁ m₂, g a (m₁ + m₂) = g a m₁ + g a m₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' h0 hadd, ih]

/-! ### Section 1: Grothendieck Group of Smooth Representations and Bilinear Pairings -/

section GrothendieckGroup
variable {Irr A B D : Type*}

/-- Grothendieck group of finite-length smooth representations indexed by `Irr`. -/
abbrev RepGrothendieck (Irr : Type*) := Irr →₀ ℤ
/-- Canonical class `[π]` of an irreducible representation `π : Irr`. -/
noncomputable def ofIrr (π : Irr) : RepGrothendieck Irr := Finsupp.single π 1
theorem ofIrr_def (π : Irr) : ofIrr π = Finsupp.single π 1 := by unfold ofIrr; rfl
@[simp, grind =] theorem ofIrr_apply [DecidableEq Irr] (π₁ π₂ : Irr) :
    ofIrr π₁ π₂ = if π₁ = π₂ then 1 else 0 := by
  rw [ofIrr_def]; by_cases h : π₁ = π₂ <;> simp [h]
@[simp, grind =] theorem ofIrr_apply_self (π : Irr) : ofIrr π π = 1 := by simp [ofIrr_def]
theorem ofIrr_apply_ne {π₁ π₂ : Irr} (h : π₁ ≠ π₂) : ofIrr π₁ π₂ = 0 := by simp [ofIrr_def, h]
/-- Injectivity of `ofIrr : Irr → RepGrothendieck Irr`. -/
theorem ofIrr_injective : Function.Injective (ofIrr (Irr := Irr)) := fun π₁ π₂ h ↦ by
  have h1 := congrArg (fun f : RepGrothendieck Irr ↦ f π₁) h
  by_contra hne; rw [ofIrr_apply_self, ofIrr_apply_ne (Ne.symm hne)] at h1; exact one_ne_zero h1

/-- Linear extension of a weight function `φ : Irr → ℤ` to `RepGrothendieck Irr →+ ℤ`. -/
noncomputable def evalPairing (φ : Irr → ℤ) : RepGrothendieck Irr →+ ℤ :=
  Finsupp.liftAddHom fun x ↦
    { toFun := fun c ↦ c * φ x, map_zero' := zero_mul _, map_add' := fun a b ↦ add_mul a b _ }
theorem evalPairing_def (φ : Irr → ℤ) (X : RepGrothendieck Irr) :
    evalPairing φ X = X.sum (fun x c ↦ c * φ x) := by
  unfold evalPairing; rw [Finsupp.liftAddHom_apply]; rfl
@[simp, grind =] theorem evalPairing_single (φ : Irr → ℤ) (x : Irr) (c : ℤ) :
    evalPairing φ (Finsupp.single x c) = c * φ x := by
  unfold evalPairing; rw [Finsupp.liftAddHom_apply_single]; rfl
@[simp, grind =] theorem evalPairing_ofIrr (φ : Irr → ℤ) (x : Irr) :
    evalPairing φ (ofIrr x) = φ x := by rw [ofIrr_def, evalPairing_single, one_mul]

/-- Canonical symmetric bilinear inner pairing `⟨X, Y⟩ = ∑ x, X(x) · Y(x)`. -/
noncomputable def innerPairing : RepGrothendieck Irr →+ RepGrothendieck Irr →+ ℤ :=
  Finsupp.liftAddHom fun x ↦
    { toFun := fun c ↦
        { toFun := fun Y ↦ c * Y x, map_zero' := by simp, map_add' := fun _ _ ↦ by simp [mul_add] }
      map_zero' := by ext Y; simp
      map_add' := fun _ _ ↦ by ext Y; simp [add_mul] }
@[simp, grind =] theorem innerPairing_single_left (x : Irr) (c : ℤ) (Y : RepGrothendieck Irr) :
    innerPairing (Finsupp.single x c) Y = c * Y x := by
  unfold innerPairing; rw [Finsupp.liftAddHom_apply_single]; rfl
@[simp, grind =] theorem innerPairing_ofIrr_left (x : Irr) (Y : RepGrothendieck Irr) :
    innerPairing (ofIrr x) Y = Y x := by rw [ofIrr_def, innerPairing_single_left, one_mul]
theorem innerPairing_def (X Y : RepGrothendieck Irr) :
    innerPairing X Y = X.sum (fun x c ↦ c * Y x) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [map_add, AddMonoidHom.add_apply, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
  | single _ _ => rw [innerPairing_single_left, Finsupp.sum_single_index (by simp)]
/-- Symmetry of `innerPairing`. -/
theorem innerPairing_comm (X Y : RepGrothendieck Irr) : innerPairing X Y = innerPairing Y X := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single x c =>
    rw [innerPairing_single_left]; induction Y using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
    | single y d =>
      rw [innerPairing_single_left]
      by_cases hxy : x = y
      · subst hxy; simp [mul_comm]
      · simp [hxy, Ne.symm hxy]
@[simp, grind =] theorem innerPairing_single_right (X : RepGrothendieck Irr) (y : Irr) (c : ℤ) :
    innerPairing X (Finsupp.single y c) = X y * c := by
  rw [innerPairing_comm, innerPairing_single_left, mul_comm]
@[simp, grind =] theorem innerPairing_ofIrr_right (X : RepGrothendieck Irr) (y : Irr) :
    innerPairing X (ofIrr y) = X y := by rw [ofIrr_def, innerPairing_single_right, mul_one]
/-- Orthonormality of irreducible classes under `innerPairing`. -/
theorem innerPairing_ofIrr_ofIrr [DecidableEq Irr] (x y : Irr) :
    innerPairing (ofIrr x) (ofIrr y) = if x = y then 1 else 0 := by
  rw [innerPairing_ofIrr_left, ofIrr_apply]; by_cases h : x = y <;> simp [h, Ne.symm]

private noncomputable def biLiftAddHom {X Y Z : Type*} [AddCommMonoid Z]
    (f : X → Y → ℤ →+ ℤ →+ Z) : RepGrothendieck X →+ RepGrothendieck Y →+ Z :=
  Finsupp.liftAddHom fun x ↦ Finsupp.liftAddHom.toAddMonoidHom.comp
    { toFun := fun c y ↦ f x y c, map_zero' := by funext y; exact map_zero (f x y),
      map_add' := fun c₁ c₂ ↦ by funext y; exact map_add (f x y) c₁ c₂ }
private theorem biLiftAddHom_single_single {X Y Z : Type*} [AddCommMonoid Z]
    (f : X → Y → ℤ →+ ℤ →+ Z) (x : X) (c : ℤ) (y : Y) (d : ℤ) :
    biLiftAddHom f (Finsupp.single x c) (Finsupp.single y d) = f x y c d := by
  unfold biLiftAddHom; rw [Finsupp.liftAddHom_apply_single]
  exact Finsupp.liftAddHom_apply_single (fun y' ↦ f x y' c) y d
private noncomputable def singleMulBilin {Z : Type*} (z : Z) : ℤ →+ ℤ →+ RepGrothendieck Z where
  toFun c :=
    { toFun := fun d ↦ Finsupp.single z (c * d), map_zero' := by simp,
      map_add' := fun _ _ ↦ by rw [mul_add, Finsupp.single_add] }
  map_zero' := by apply AddMonoidHom.ext; intro d; simp
  map_add' _ _ := by apply AddMonoidHom.ext; intro d; simp [add_mul, Finsupp.single_add]

/-- External bilinear tensor product `RepGrothendieck A →+ RepGrothendieck B →+
RepGrothendieck (A × B)` via `Finsupp.liftAddHom`. -/
noncomputable def grothendieckTensor :
    RepGrothendieck A →+ RepGrothendieck B →+ RepGrothendieck (A × B) :=
  biLiftAddHom fun a b ↦ singleMulBilin (a, b)
@[simp, grind =] theorem grothendieckTensor_single_single (a : A) (c : ℤ) (b : B) (d : ℤ) :
    grothendieckTensor (Finsupp.single a c) (Finsupp.single b d) = Finsupp.single (a, b) (c * d) :=
  biLiftAddHom_single_single _ a c b d
@[simp, grind =] theorem grothendieckTensor_ofIrr_ofIrr (a : A) (b : B) :
    grothendieckTensor (ofIrr a) (ofIrr b) = ofIrr (a, b) := by
  rw [ofIrr_def, ofIrr_def, ofIrr_def, grothendieckTensor_single_single, one_mul]
@[simp, grind =] theorem grothendieckTensor_apply (X : RepGrothendieck A) (Y : RepGrothendieck B)
    (p : A × B) : grothendieckTensor X Y p = X p.1 * Y p.2 := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂, add_mul]
  | single a c =>
    induction Y using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂, mul_add]
    | single b d =>
      rcases p with ⟨a', b'⟩; rw [grothendieckTensor_single_single]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
/-- Multiplicativity of `innerPairing` with respect to `grothendieckTensor`. -/
theorem innerPairing_grothendieckTensor (X₁ X₂ : RepGrothendieck A) (Y₁ Y₂ : RepGrothendieck B) :
    innerPairing (grothendieckTensor X₁ Y₁) (grothendieckTensor X₂ Y₂) =
      innerPairing X₁ X₂ * innerPairing Y₁ Y₂ := by
  induction X₁ using Finsupp.induction_linear with
  | zero => simp | add _ _ hu hv => simp [hu, hv, add_mul]
  | single a c =>
    induction Y₁ using Finsupp.induction_linear with
    | zero => simp | add _ _ hu hv => simp [hu, hv, mul_add]
    | single b d =>
      rw [grothendieckTensor_single_single, innerPairing_single_left, grothendieckTensor_apply,
        innerPairing_single_left, innerPairing_single_left]; ring

/-- Left isotypic slice `RepGrothendieck (A × B) →+ RepGrothendieck B` at `a : A`. -/
noncomputable def isotypicLeft [DecidableEq A] (a : A) :
    RepGrothendieck (A × B) →+ RepGrothendieck B :=
  Finsupp.liftAddHom fun p ↦
    { toFun := fun c ↦ if a = p.1 then Finsupp.single p.2 c else 0, map_zero' := by simp,
      map_add' := fun _ _ ↦ by split_ifs <;> simp [Finsupp.single_add] }
@[simp, grind =] theorem isotypicLeft_single [DecidableEq A] (a a' : A) (b : B) (c : ℤ) :
    isotypicLeft a (Finsupp.single (a', b) c) = if a = a' then Finsupp.single b c else 0 := by
  unfold isotypicLeft; rw [Finsupp.liftAddHom_apply_single]; rfl
@[simp, grind =] theorem isotypicLeft_apply [DecidableEq A] (a : A) (X : RepGrothendieck (A × B))
    (b : B) : isotypicLeft a X b = X (a, b) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single p c =>
    rcases p with ⟨a', b'⟩; rw [isotypicLeft_single]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
@[simp, grind =] theorem isotypicLeft_grothendieckTensor [DecidableEq A] (a : A)
    (X : RepGrothendieck A) (Y : RepGrothendieck B) :
    isotypicLeft a (grothendieckTensor X Y) = X a • Y := by ext b; simp

/-- Right isotypic slice `RepGrothendieck (A × B) →+ RepGrothendieck A` at `b : B`. -/
noncomputable def isotypicRight [DecidableEq B] (b : B) :
    RepGrothendieck (A × B) →+ RepGrothendieck A :=
  Finsupp.liftAddHom fun p ↦
    { toFun := fun c ↦ if b = p.2 then Finsupp.single p.1 c else 0, map_zero' := by simp,
      map_add' := fun _ _ ↦ by split_ifs <;> simp [Finsupp.single_add] }
@[simp, grind =] theorem isotypicRight_single [DecidableEq B] (b : B) (a : A) (b' : B) (c : ℤ) :
    isotypicRight b (Finsupp.single (a, b') c) = if b = b' then Finsupp.single a c else 0 := by
  unfold isotypicRight; rw [Finsupp.liftAddHom_apply_single]; rfl
@[simp, grind =] theorem isotypicRight_ofIrr [DecidableEq B] (b : B) (a : A) (b' : B) :
    isotypicRight b (ofIrr (a, b')) = if b = b' then ofIrr a else 0 := by
  rw [ofIrr_def, ofIrr_def, isotypicRight_single]
@[simp, grind =] theorem isotypicRight_apply [DecidableEq B] (b : B) (X : RepGrothendieck (A × B))
    (a : A) : isotypicRight b X a = X (a, b) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single p c =>
    rcases p with ⟨a', b'⟩; rw [isotypicRight_single]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
@[simp, grind =] theorem isotypicRight_grothendieckTensor [DecidableEq B] (b : B)
    (X : RepGrothendieck A) (Y : RepGrothendieck B) :
    isotypicRight b (grothendieckTensor X Y) = Y b • X := by ext a; simp [mul_comm]

/-- The `π`-isotypic Weil component of a virtual `GL_n × W_F`-representation. -/
noncomputable abbrev isotypicWeilComponent {IrrG W : Type*} [DecidableEq IrrG] (π : IrrG) :
    RepGrothendieck (IrrG × W) →+ RepGrothendieck W := isotypicLeft π

/-- Isotypic Schur contraction pairing `RepGrothendieck (A × D) →+ RepGrothendieck (D × B) →+
RepGrothendieck (A × B)` via `∑ d, X(a, d) · Y(d, b)`. -/
noncomputable def contractionPairing [DecidableEq D] :
    RepGrothendieck (A × D) →+ RepGrothendieck (D × B) →+ RepGrothendieck (A × B) :=
  biLiftAddHom fun p q ↦ if p.2 = q.1 then singleMulBilin (p.1, q.2) else 0
@[simp, grind =] theorem contractionPairing_single_single [DecidableEq D]
    (a : A) (d₁ : D) (c₁ : ℤ) (d₂ : D) (b : B) (c₂ : ℤ) :
    contractionPairing (Finsupp.single (a, d₁) c₁) (Finsupp.single (d₂, b) c₂) =
      if d₁ = d₂ then Finsupp.single (a, b) (c₁ * c₂) else 0 := by
  unfold contractionPairing; rw [biLiftAddHom_single_single]; split_ifs <;> rfl
@[simp, grind =] theorem contractionPairing_ofIrr_ofIrr [DecidableEq D]
    (a : A) (d₁ d₂ : D) (b : B) :
    contractionPairing (ofIrr (a, d₁)) (ofIrr (d₂, b)) = if d₁ = d₂ then ofIrr (a, b) else 0 := by
  rw [ofIrr_def, ofIrr_def, ofIrr_def, contractionPairing_single_single, one_mul]
theorem contractionPairing_apply_eq_innerPairing [DecidableEq A] [DecidableEq D] [DecidableEq B]
    (X : RepGrothendieck (A × D)) (Y : RepGrothendieck (D × B)) (a : A) (b : B) :
    contractionPairing X Y (a, b) = innerPairing (isotypicLeft a X) (isotypicRight b Y) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single p c₁ =>
    rcases p with ⟨a', d₁⟩; induction Y using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
    | single q c₂ =>
      rcases q with ⟨d₂, b'⟩
      rw [contractionPairing_single_single, isotypicLeft_single, isotypicRight_single]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hd : d₁ = d₂ <;>
        simp [ha, hb, hd, Ne.symm]
/-- Pointwise evaluation of `contractionPairing X Y (a, b)` over the `D`-support of `X`. -/
theorem contractionPairing_apply [DecidableEq D] (X : RepGrothendieck (A × D))
    (Y : RepGrothendieck (D × B)) (a : A) (b : B) :
    contractionPairing X Y (a, b) = ∑ d ∈ X.support.image Prod.snd, X (a, d) * Y (d, b) := by
  classical
  rw [contractionPairing_apply_eq_innerPairing, innerPairing_def]
  change ∑ d ∈ (isotypicLeft a X).support, (isotypicLeft a X d) * (isotypicRight b Y d) = _
  simp only [isotypicLeft_apply, isotypicRight_apply]
  refine Finset.sum_subset (fun d hd ↦ Finset.mem_image.mpr
      ⟨(a, d), Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hd), rfl⟩)
    (fun d _ hd ↦ by rw [Finsupp.notMem_support_iff, isotypicLeft_apply] at hd; simp [hd])
/-- Associativity of `contractionPairing`. -/
theorem contractionPairing_assoc {D₁ D₂ : Type*} [DecidableEq D₁] [DecidableEq D₂]
    (X : RepGrothendieck (A × D₁)) (Y : RepGrothendieck (D₁ × D₂))
    (Z : RepGrothendieck (D₂ × B)) :
    contractionPairing (contractionPairing X Y) Z =
      contractionPairing X (contractionPairing Y Z) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single p c₁ =>
    rcases p with ⟨a, d₁⟩; induction Y using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
    | single q c₂ =>
      rcases q with ⟨d₁', d₂⟩; induction Z using Finsupp.induction_linear with
      | zero => simp | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | single r c₃ =>
        rcases r with ⟨d₂', b⟩
        rw [contractionPairing_single_single, contractionPairing_single_single]
        by_cases h1 : d₁ = d₁' <;> by_cases h2 : d₂ = d₂' <;> simp [h1, h2, mul_assoc]
/-- Schur contraction of pure tensors reduces to `innerPairing` on the middle factor. -/
theorem contractionPairing_grothendieckTensor [DecidableEq D]
    (X : RepGrothendieck A) (U V : RepGrothendieck D) (Y : RepGrothendieck B) :
    contractionPairing (grothendieckTensor X U) (grothendieckTensor V Y) =
      innerPairing U V • grothendieckTensor X Y := by
  classical
  ext ⟨a, b⟩
  rw [contractionPairing_apply_eq_innerPairing, isotypicLeft_grothendieckTensor,
    isotypicRight_grothendieckTensor, map_zsmul, map_zsmul, AddMonoidHom.smul_apply,
    Finsupp.coe_smul, Pi.smul_apply, grothendieckTensor_apply, zsmul_eq_mul, zsmul_eq_mul,
    zsmul_eq_mul, Int.cast_id, Int.cast_id, Int.cast_id]; ring

/-- Contragredient-twisted `D`-coinvariant tensor contraction `⊗_D` modeling
`[ρ₁] ⊗_D [ρ₂] = δ_{ρ₁^∨, ρ₂}` (Schur orthogonality for `D_{w, h}^\times`). -/
noncomputable def dualContractionPairing [DecidableEq D] (dual : D ≃ D) :
    RepGrothendieck (A × D) →+ RepGrothendieck (D × B) →+ RepGrothendieck (A × B) :=
  contractionPairing.comp (Finsupp.mapDomain.addMonoidHom (Prod.map id dual))
@[simp, grind =] theorem dualContractionPairing_single_single [DecidableEq D]
    (dual : D ≃ D) (a : A) (d₁ : D) (c₁ : ℤ) (d₂ : D) (b : B) (c₂ : ℤ) :
    dualContractionPairing dual (Finsupp.single (a, d₁) c₁) (Finsupp.single (d₂, b) c₂) =
      if dual d₁ = d₂ then Finsupp.single (a, b) (c₁ * c₂) else 0 := by
  unfold dualContractionPairing
  simp [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
@[simp, grind =] theorem dualContractionPairing_ofIrr_right [DecidableEq D]
    (dual : D ≃ D) (X : RepGrothendieck (A × D)) (d : D) (b : B) :
    dualContractionPairing dual X (ofIrr (dual d, b)) =
      grothendieckTensor (isotypicRight d X) (ofIrr b) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single p c =>
    rcases p with ⟨a, d'⟩
    rw [ofIrr_def, dualContractionPairing_single_single, mul_one, isotypicRight_single]
    by_cases h : d' = d
    · subst h; simp [ofIrr_def]
    · have hne : dual d' ≠ dual d := fun hc ↦ h (dual.injective hc)
      simp [hne, Ne.symm h]

/-- Grothendieck-group Frobenius reciprocity (adjointness) between parabolic induction and
Jacquet restriction with respect to `innerPairing`. -/
def IsAdjointIndJacquet {IrrM IrrG : Type*}
    (parabolicInd : RepGrothendieck IrrM →+ RepGrothendieck IrrG)
    (jacquetFun : RepGrothendieck IrrG →+ RepGrothendieck IrrM) : Prop :=
  ∀ (X : RepGrothendieck IrrM) (Y : RepGrothendieck IrrG),
    innerPairing (parabolicInd X) Y = innerPairing X (jacquetFun Y)
@[grind =] theorem isAdjointIndJacquet_iff {IrrM IrrG : Type*}
    {parabolicInd : RepGrothendieck IrrM →+ RepGrothendieck IrrG}
    {jacquetFun : RepGrothendieck IrrG →+ RepGrothendieck IrrM} :
    IsAdjointIndJacquet parabolicInd jacquetFun ↔
      ∀ (X : RepGrothendieck IrrM) (Y : RepGrothendieck IrrG),
        innerPairing (parabolicInd X) Y = innerPairing X (jacquetFun Y) := Iff.rfl
/-- Adjointness on Grothendieck groups is equivalent to
`parabolicInd (ofIrr x) y = jacquetFun (ofIrr y) x`. -/
theorem isAdjointIndJacquet_iff_ofIrr {IrrM IrrG : Type*}
    {parabolicInd : RepGrothendieck IrrM →+ RepGrothendieck IrrG}
    {jacquetFun : RepGrothendieck IrrG →+ RepGrothendieck IrrM} :
    IsAdjointIndJacquet parabolicInd jacquetFun ↔
      ∀ (x : IrrM) (y : IrrG), parabolicInd (ofIrr x) y = jacquetFun (ofIrr y) x := by
  rw [isAdjointIndJacquet_iff]
  refine ⟨fun h x y ↦ by simpa using h (ofIrr x) (ofIrr y), fun h X Y ↦ ?_⟩
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single x c =>
    induction Y using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂, mul_add]
    | single y d =>
      have hsc : Finsupp.single x c = c • ofIrr x := by
        rw [ofIrr_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsd : Finsupp.single y d = d • ofIrr y := by
        rw [ofIrr_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc, hsd, map_zsmul, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, map_zsmul,
        AddMonoidHom.smul_apply, map_zsmul, map_zsmul, innerPairing_ofIrr_right,
        innerPairing_ofIrr_left, h x y, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      ring
theorem IsAdjointIndJacquet.eval_ofIrr {IrrM IrrG : Type*}
    {parabolicInd : RepGrothendieck IrrM →+ RepGrothendieck IrrG}
    {jacquetFun : RepGrothendieck IrrG →+ RepGrothendieck IrrM}
    (hadj : IsAdjointIndJacquet parabolicInd jacquetFun) (X : RepGrothendieck IrrM) (π : IrrG) :
    parabolicInd X π = innerPairing X (jacquetFun (ofIrr π)) := by
  rw [← innerPairing_ofIrr_right, isAdjointIndJacquet_iff.mp hadj]

end GrothendieckGroup

/-! ### Section 1b: Stratum Parabolic Functors on $\mathrm{GL}_n$ and Weil–Deligne Compatibility -/

section StratumParabolicFunctors
variable (R : Type*) [CommRing R]

/-- Canonical isomorphism $\mathrm{GL}_{h + (n - h)}(R) \xrightarrow{\sim} \mathrm{GL}_n(R)$. -/
def stratumGLEquiv {n h : ℕ} (hh : h ≤ n) : GL (Fin (h + (n - h))) R ≃* GL (Fin n) R :=
  Units.mapEquiv
    (Matrix.reindexAlgEquiv R R (finCongr (Nat.add_sub_of_le hh))).toRingEquiv.toMulEquiv
/-- The height-$h$ maximal two-block parabolic subgroup $P_{h, n - h}(R) \le \mathrm{GL}_n(R)$. -/
def stratumParabolicGL {n h : ℕ} (hh : h ≤ n) : Subgroup (GL (Fin n) R) :=
  (stratumParabolic R n h).map (stratumGLEquiv R hh).toMonoidHom
@[simp, grind =] theorem mem_stratumParabolicGL_iff {n h : ℕ} (hh : h ≤ n) {g : GL (Fin n) R} :
    g ∈ stratumParabolicGL R hh ↔ (stratumGLEquiv R hh).symm g ∈ stratumParabolic R n h := by
  unfold stratumParabolicGL; rw [Subgroup.mem_map]
  exact ⟨fun ⟨p, hp, he⟩ ↦ by subst he; simpa using hp,
    fun hp ↦ ⟨(stratumGLEquiv R hh).symm g, hp, (stratumGLEquiv R hh).apply_symm_apply g⟩⟩
@[simp, grind =] theorem stratumParabolicGL_self (n : ℕ) :
    stratumParabolicGL R (le_refl n) = ⊤ := by
  ext g; simp [mem_stratumParabolicGL_iff, stratumParabolic_self]
/-- Stratum Levi projection $P_{h, n - h}(R) \to \mathrm{GL}_h(R) \times \mathrm{GL}_{n - h}(R)$. -/
def stratumLeviProjGL {n h : ℕ} (hh : h ≤ n) :
    stratumParabolicGL R hh →* GL (Fin h) R × GL (Fin (n - h)) R where
  toFun p := stratumLeviProj R n h
    ⟨(stratumGLEquiv R hh).symm p.1, (mem_stratumParabolicGL_iff R hh).mp p.2⟩
  map_one' := (congrArg (stratumLeviProj R n h) (Subtype.ext (map_one _))).trans (map_one _)
  map_mul' _ _ := (congrArg (stratumLeviProj R n h) (Subtype.ext (map_mul _ _ _))).trans
    (map_mul _ _ _)
theorem stratumLeviProjGL_surjective {n h : ℕ} (hh : h ≤ n) :
    Function.Surjective (stratumLeviProjGL R hh) := fun m ↦ by
  obtain ⟨p, hp⟩ := stratumLeviProj_surjective R n h m
  have hmem : stratumGLEquiv R hh p.1 ∈ stratumParabolicGL R hh := by
    rw [mem_stratumParabolicGL_iff]; simp [p.2]
  refine ⟨⟨stratumGLEquiv R hh p.1, hmem⟩, ?_⟩
  change stratumLeviProj R n h _ = m
  rwa [show (⟨(stratumGLEquiv R hh).symm (stratumGLEquiv R hh p.1),
      (mem_stratumParabolicGL_iff R hh).mp hmem⟩ : stratumParabolic R n h) = p from
    Subtype.ext ((stratumGLEquiv R hh).symm_apply_apply p.1)]

section StratumReps
variable {k V V₁ V₂ V₃ W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
  [AddCommGroup W] [Module k W]

section FixedStratum
variable {n h : ℕ} (hh : h ≤ n) (δ : GL (Fin h) R × GL (Fin (n - h)) R →* kˣ)

/-- Normalized Jacquet module `r_{P_{h, n - h}, δ}(ρ)` on $\mathrm{GL}_n(R)$. -/
noncomputable def stratumJacquet (ρ : Representation k (GL (Fin n) R) V) :
    Representation k (GL (Fin h) R × GL (Fin (n - h)) R)
      (Representation.Coinvariants
        (ρ.comp (Representation.unipotentRad (stratumParabolicGL R hh)
          (stratumLeviProjGL R hh)).subtype)) :=
  Representation.jacquet _ _ (stratumLeviProjGL_surjective R hh) δ ρ
/-- Functorial action of `stratumJacquet` on intertwining maps. -/
noncomputable def stratumJacquetMap {ρ₁ : Representation k (GL (Fin n) R) V₁}
    {ρ₂ : Representation k (GL (Fin n) R) V₂} (f : Representation.IntertwiningMap ρ₁ ρ₂) :
    Representation.IntertwiningMap (stratumJacquet R hh δ ρ₁) (stratumJacquet R hh δ ρ₂) :=
  f.jacquetMap _ _ (stratumLeviProjGL_surjective R hh) δ
@[simp] theorem stratumJacquetMap_id (ρ : Representation k (GL (Fin n) R) V) :
    stratumJacquetMap R hh δ (Representation.IntertwiningMap.id ρ) =
      Representation.IntertwiningMap.id (stratumJacquet R hh δ ρ) :=
  Representation.IntertwiningMap.jacquetMap_id _ _ (stratumLeviProjGL_surjective R hh) δ
@[simp] theorem stratumJacquetMap_comp {ρ₁ : Representation k (GL (Fin n) R) V₁}
    {ρ₂ : Representation k (GL (Fin n) R) V₂} {ρ₃ : Representation k (GL (Fin n) R) V₃}
    (g : Representation.IntertwiningMap ρ₂ ρ₃) (f : Representation.IntertwiningMap ρ₁ ρ₂) :
    stratumJacquetMap R hh δ (g.comp f) =
      (stratumJacquetMap R hh δ g).comp (stratumJacquetMap R hh δ f) :=
  Representation.IntertwiningMap.jacquetMap_comp _ _ (stratumLeviProjGL_surjective R hh) δ g f
theorem stratumJacquetMap_surjective {ρ₁ : Representation k (GL (Fin n) R) V₁}
    {ρ₂ : Representation k (GL (Fin n) R) V₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (hf : Function.Surjective f) :
    Function.Surjective (stratumJacquetMap R hh δ f) :=
  f.jacquetMap_surjective _ _ (stratumLeviProjGL_surjective R hh) δ hf
/-- Normalized smooth parabolic induction `Ind_{P_{h, n - h}, δ}^{sm}(σ)` to $\mathrm{GL}_n(R)$. -/
def stratumParabolicInd [TopologicalSpace (GL (Fin n) R)] [IsTopologicalGroup (GL (Fin n) R)]
    (σ : Representation k (GL (Fin h) R × GL (Fin (n - h)) R) W) :
    Representation k (GL (Fin n) R)
      (Representation.smoothParabolicIndSubmodule (stratumParabolicGL R hh)
        (stratumLeviProjGL R hh) δ σ) :=
  Representation.smoothParabolicInd _ _ δ σ
theorem isSmooth_stratumParabolicInd [TopologicalSpace (GL (Fin n) R)]
    [IsTopologicalGroup (GL (Fin n) R)]
    (σ : Representation k (GL (Fin h) R × GL (Fin (n - h)) R) W) :
    (stratumParabolicInd R hh δ σ).IsSmooth :=
  Representation.isSmooth_smoothParabolicInd _ _ δ σ
/-- Exact stratum-parabolic Frobenius reciprocity on $\mathrm{GL}_n(R)$. -/
noncomputable def stratumFrobeniusEquiv [TopologicalSpace (GL (Fin n) R)]
    [IsTopologicalGroup (GL (Fin n) R)] {ρ : Representation k (GL (Fin n) R) V} (hρ : ρ.IsSmooth)
    (σ : Representation k (GL (Fin h) R × GL (Fin (n - h)) R) W) :
    Representation.IntertwiningMap ρ (stratumParabolicInd R hh δ σ) ≃ₗ[k]
      Representation.IntertwiningMap (stratumJacquet R hh δ ρ) σ :=
  Representation.smoothParabolicFrobeniusEquiv _ _ (stratumLeviProjGL_surjective R hh) δ hρ σ
end FixedStratum

/-- Stratum-supercuspidality: vanishing of Jacquet modules along every proper $P_{h, n - h}$. -/
def IsStratumSupercuspidal (n : ℕ) (ρ : Representation k (GL (Fin n) R) V) : Prop :=
  ρ.IsSupercuspidalFamily (ι := {h : ℕ // 1 ≤ h ∧ h < n})
    (fun h ↦ stratumParabolicGL R (le_of_lt h.2.2))
    (fun h ↦ stratumLeviProjGL R (le_of_lt h.2.2))
theorem isStratumSupercuspidal_iff (n : ℕ) {ρ : Representation k (GL (Fin n) R) V} :
    IsStratumSupercuspidal R n ρ ↔
      ∀ (h : ℕ), 1 ≤ h → ∀ (hlt : h < n),
        ρ.IsSupercuspidalAlong (stratumParabolicGL R (le_of_lt hlt))
          (stratumLeviProjGL R (le_of_lt hlt)) := by
  unfold IsStratumSupercuspidal; rw [Representation.isSupercuspidalFamily_iff]
  exact ⟨fun H h h1 hlt ↦ H ⟨h, h1, hlt⟩, fun H ⟨h, h1, hlt⟩ ↦ H h h1 hlt⟩
/-- Stratum-supercuspidality iff all intertwining maps into proper parabolic inductions vanish. -/
theorem isStratumSupercuspidal_iff_intertwiningMap_eq_zero (n : ℕ)
    [TopologicalSpace (GL (Fin n) R)] [IsTopologicalGroup (GL (Fin n) R)]
    {V₀ : Type u} [AddCommGroup V₀] [Module k V₀]
    (δ : ∀ (h : {h : ℕ // 1 ≤ h ∧ h < n}), GL (Fin h.1) R × GL (Fin (n - h.1)) R →* kˣ)
    {ρ : Representation k (GL (Fin n) R) V₀} (hρ : ρ.IsSmooth) :
    IsStratumSupercuspidal R n ρ ↔
      ∀ (h : {h : ℕ // 1 ≤ h ∧ h < n}) (W₀ : Type u) [AddCommGroup W₀] [Module k W₀]
        (σ : Representation k (GL (Fin h.1) R × GL (Fin (n - h.1)) R) W₀)
        (Φ : Representation.IntertwiningMap ρ
          (stratumParabolicInd R (le_of_lt h.2.2) (δ h) σ)), Φ = 0 := by
  unfold IsStratumSupercuspidal
  exact Representation.isSupercuspidalFamily_iff_intertwiningMap_eq_zero _ _
    (fun h ↦ stratumLeviProjGL_surjective R (le_of_lt h.2.2)) δ hρ
end StratumReps

/-- Twisting a Weil–Deligne representation `(ρ, N)` by `ψ` preserves `IsWeilDeligne`, and its
semisimplified (zero-monodromy) reduction `(ρ ⊗ ψ, 0)` remains Weil–Deligne. -/
theorem isWeilDeligne_semisimplify_and_twist {k W V : Type*} [CommRing k] [Group W]
    [AddCommGroup V] [Module k V] {χ : W →* kˣ} {ρ : Representation k W V}
    {N : Module.End k V} (hWD : ρ.IsWeilDeligne χ N) (ψ : W →* kˣ) :
    (ρ.charTwist ψ).IsWeilDeligne χ N ∧ (ρ.charTwist ψ).IsWeilDeligne χ 0 :=
  ⟨(Representation.isWeilDeligne_charTwist_iff ψ χ ρ N).mpr hWD,
    Representation.isWeilDeligne_zero χ (ρ.charTwist ψ)⟩

end StratumParabolicFunctors

/-! ### Section 2: Half-Integral Twist Arithmetic and Parabolic Shift Cancellation -/

section HalfIntegralShifts

/-- Harris–Taylor half-integral normalization shift $(1 - n)/2 \in \mathbb{Q}$. -/
def htShift (n : ℕ) : ℚ := (1 - (n : ℚ)) / 2
theorem htShift_def (n : ℕ) : htShift n = (1 - (n : ℚ)) / 2 := by unfold htShift; rfl
/-- Igusa stratum modulus twist $-(n - h)/2 \in \mathbb{Q}$ reflecting `stratumDim n h`. -/
def igusaModulusShift (n h : ℕ) : ℚ := -(((n - h : ℕ) : ℚ)) / 2
theorem igusaModulusShift_def (n h : ℕ) :
    igusaModulusShift n h = -(((n - h : ℕ) : ℚ)) / 2 := by unfold igusaModulusShift; rfl
theorem igusaModulusShift_eq_neg_stratumDim_div_two (n h : ℕ) :
    igusaModulusShift n h = -((stratumDim n h : ℚ)) / 2 := by
  rw [igusaModulusShift_def, stratumDim_def]
@[simp, grind =] theorem htShift_one_eq_zero : htShift 1 = 0 := by rw [htShift_def]; norm_num
@[simp, grind =] theorem igusaModulusShift_self_eq_zero (n : ℕ) : igusaModulusShift n n = 0 := by
  rw [igusaModulusShift_def]; simp
theorem igusaModulusShift_one {n : ℕ} (h1 : 1 ≤ n) : igusaModulusShift n 1 = htShift n := by
  rw [igusaModulusShift_def, htShift_def, Nat.cast_sub h1, Nat.cast_one]; ring
/-- Boyer–Harris–Taylor exact shift cancellation: `(1 - h)/2 + (-(n - h))/2 = (1 - n)/2`. -/
@[simp, grind =] theorem htShift_add_igusaModulusShift {n h : ℕ} (hn : h ≤ n) :
    htShift h + igusaModulusShift n h = htShift n := by
  rw [htShift_def, igusaModulusShift_def, htShift_def, Nat.cast_sub hn]; ring
@[simp, grind =] theorem igusaModulusShift_add_htShift {n h : ℕ} (hn : h ≤ n) :
    igusaModulusShift n h + htShift h = htShift n := by
  rw [add_comm, htShift_add_igusaModulusShift hn]

/-- Induced rational twist endomorphism on `RepGrothendieck Irr`. -/
noncomputable def grothendieckTwist {Irr : Type*} (twist : ℚ → Irr → Irr) (t : ℚ) :
    RepGrothendieck Irr →+ RepGrothendieck Irr := Finsupp.mapDomain.addMonoidHom (twist t)
@[simp, grind =] theorem grothendieckTwist_single {Irr : Type*} (twist : ℚ → Irr → Irr)
    (t : ℚ) (x : Irr) (c : ℤ) :
    grothendieckTwist twist t (Finsupp.single x c) = Finsupp.single (twist t x) c := by
  unfold grothendieckTwist; rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
@[simp, grind =] theorem grothendieckTwist_ofIrr {Irr : Type*} (twist : ℚ → Irr → Irr)
    (t : ℚ) (x : Irr) : grothendieckTwist twist t (ofIrr x) = ofIrr (twist t x) := by
  rw [ofIrr_def, ofIrr_def, grothendieckTwist_single]
theorem grothendieckTwist_zero {Irr : Type*} {twist : ℚ → Irr → Irr}
    (h0 : ∀ x, twist 0 x = x) (X : RepGrothendieck Irr) : grothendieckTwist twist 0 X = X := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂] | single _ _ => rw [grothendieckTwist_single, h0]
theorem grothendieckTwist_add {Irr : Type*} {twist : ℚ → Irr → Irr}
    (hadd : ∀ s t x, twist (s + t) x = twist s (twist t x))
    (t₁ t₂ : ℚ) (X : RepGrothendieck Irr) :
    grothendieckTwist twist (t₁ + t₂) X =
      grothendieckTwist twist t₁ (grothendieckTwist twist t₂ X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂] | single _ _ => simp [hadd]
/-- Composition of `htShift h` followed by `igusaModulusShift n h` equals `htShift n`. -/
theorem grothendieckTwist_htShift_igusaModulusShift {Irr : Type*} {twist : ℚ → Irr → Irr}
    (hadd : ∀ s t x, twist (s + t) x = twist s (twist t x))
    {n h : ℕ} (hn : h ≤ n) (X : RepGrothendieck Irr) :
    grothendieckTwist twist (igusaModulusShift n h) (grothendieckTwist twist (htShift h) X) =
      grothendieckTwist twist (htShift n) X := by
  rw [← grothendieckTwist_add hadd, igusaModulusShift_add_htShift hn]

end HalfIntegralShifts

/-! ### Section 3: Non-Abelian Lubin–Tate Correspondence and Vanishing-Cycle Triple -/

section NonAbelianLubinTate

/-- Universe-polymorphic package of the non-abelian Lubin–Tate correspondence indexed by
height $h \in \mathbb{N}$. -/
structure LubinTateCorrespondence.{v} where
  /-- Irreducible supercuspidals of $\mathrm{GL}_h(F)$. -/
  Sc : ℕ → Type v
  /-- Irreducible smooth representations of $D_{w, h}^\times$. -/
  IrrD : ℕ → Type v
  /-- Irreducible smooth $h$-dimensional representations of $W_F$. -/
  IrrWeil : ℕ → Type v
  /-- Decidable equality on `Sc h`. -/
  decEqSc : ∀ h, DecidableEq (Sc h)
  /-- Decidable equality on `IrrD h`. -/
  decEqIrrD : ∀ h, DecidableEq (IrrD h)
  /-- Decidable equality on `IrrWeil h`. -/
  decEqIrrWeil : ∀ h, DecidableEq (IrrWeil h)
  /-- Rational determinant twist $\sigma \mapsto \sigma \otimes |\det|^t$. -/
  twistSc : ∀ {h}, ℚ → Sc h → Sc h
  /-- Rational unramified twist $\tau \mapsto \tau \otimes |\cdot|^t$. -/
  twistWeil : ∀ {h}, ℚ → IrrWeil h → IrrWeil h
  /-- Identity law for `twistSc`. -/
  twistSc_zero : ∀ {h} (σ : Sc h), twistSc 0 σ = σ
  /-- Additive composition law for `twistSc`. -/
  twistSc_add : ∀ {h} (s t : ℚ) (σ : Sc h), twistSc (s + t) σ = twistSc s (twistSc t σ)
  /-- Identity law for `twistWeil`. -/
  twistWeil_zero : ∀ {h} (τ : IrrWeil h), twistWeil 0 τ = τ
  /-- Additive composition law for `twistWeil`. -/
  twistWeil_add : ∀ {h} (s t : ℚ) (τ : IrrWeil h),
    twistWeil (s + t) τ = twistWeil s (twistWeil t τ)
  /-- Jacquet–Langlands bijection $\mathrm{JL}_h : \mathrm{Sc}_h \xrightarrow{\sim}
  \mathrm{Irr}(D_{w, h}^\times)$. -/
  jacquetLanglands : ∀ h, Sc h ≃ IrrD h
  /-- Contragredient involution $\rho \mapsto \rho^\vee$ on $\mathrm{Irr}(D_{w, h}^\times)$. -/
  dualD : ∀ h, IrrD h ≃ IrrD h
  /-- Involution law $(\rho^\vee)^\vee = \rho$. -/
  dualD_dualD : ∀ {h} (ρ : IrrD h), dualD h (dualD h ρ) = ρ
  /-- Local Langlands map on supercuspidals $\mathrm{rec}_h : \mathrm{Sc}_h \to
  \mathrm{Irr}_h(W_F)$. -/
  recSc : ∀ h, Sc h → IrrWeil h
  /-- Twist equivariance of `recSc`. -/
  recSc_twistSc : ∀ {h} (t : ℚ) (σ : Sc h), recSc h (twistSc t σ) = twistWeil t (recSc h σ)

/-- Scoped `DecidableEq` instance for `C.Sc h`. -/
scoped instance instDecidableEqLubinTateSc (C : LubinTateCorrespondence.{u}) (h : ℕ) :
    DecidableEq (C.Sc h) := C.decEqSc h
/-- Scoped `DecidableEq` instance for `C.IrrD h`. -/
scoped instance instDecidableEqLubinTateIrrD (C : LubinTateCorrespondence.{u}) (h : ℕ) :
    DecidableEq (C.IrrD h) := C.decEqIrrD h
/-- Scoped `DecidableEq` instance for `C.IrrWeil h`. -/
scoped instance instDecidableEqLubinTateIrrWeil (C : LubinTateCorrespondence.{u}) (h : ℕ) :
    DecidableEq (C.IrrWeil h) := C.decEqIrrWeil h

namespace LubinTateCorrespondence
/-- Rational twist as a bijection on `C.Sc h`. -/
def twistScEquiv (C : LubinTateCorrespondence.{u}) (h : ℕ) (t : ℚ) : C.Sc h ≃ C.Sc h where
  toFun := C.twistSc t; invFun := C.twistSc (-t)
  left_inv σ := by rw [← C.twistSc_add, neg_add_cancel, C.twistSc_zero]
  right_inv σ := by rw [← C.twistSc_add, add_neg_cancel, C.twistSc_zero]
/-- Rational twist as a bijection on `C.IrrWeil h`. -/
def twistWeilEquiv (C : LubinTateCorrespondence.{u}) (h : ℕ) (t : ℚ) :
    C.IrrWeil h ≃ C.IrrWeil h where
  toFun := C.twistWeil t; invFun := C.twistWeil (-t)
  left_inv τ := by rw [← C.twistWeil_add, neg_add_cancel, C.twistWeil_zero]
  right_inv τ := by rw [← C.twistWeil_add, add_neg_cancel, C.twistWeil_zero]
/-- Composite bijection $\sigma \mapsto \mathrm{JL}_h(\sigma)^\vee$. -/
def dualJL (C : LubinTateCorrespondence.{u}) (h : ℕ) : C.Sc h ≃ C.IrrD h :=
  (C.jacquetLanglands h).trans (C.dualD h)
@[simp, grind =] theorem recSc_htShift_add_igusaModulusShift (C : LubinTateCorrespondence.{u})
    {n h : ℕ} (hn : h ≤ n) (σ : C.Sc h) :
    C.twistWeil (igusaModulusShift n h) (C.recSc h (C.twistSc (htShift h) σ)) =
      C.recSc h (C.twistSc (htShift n) σ) := by
  rw [← C.recSc_twistSc, ← C.twistSc_add, igusaModulusShift_add_htShift hn]
end LubinTateCorrespondence

/-- Lubin–Tate vanishing-cycle triple element in height $h$:
`[Ψ_{LT, h}] = ∑_{σ ∈ S} [σ] ⊗ [JL(σ)^∨] ⊗ [rec_h(σ ⊗ |det|^{(1 - h)/2})]`. -/
noncomputable def lubinTateTriple (C : LubinTateCorrespondence.{u}) (h : ℕ)
    (S : Finset (C.Sc h)) : RepGrothendieck (C.Sc h × C.IrrD h × C.IrrWeil h) :=
  ∑ σ ∈ S, ofIrr (σ, C.dualD h (C.jacquetLanglands h σ), C.recSc h (C.twistSc (htShift h) σ))
theorem lubinTateTriple_eq_sum_tensor (C : LubinTateCorrespondence.{u}) (h : ℕ)
    (S : Finset (C.Sc h)) :
    lubinTateTriple C h S = ∑ σ ∈ S, grothendieckTensor (ofIrr σ)
      (grothendieckTensor (ofIrr (C.dualD h (C.jacquetLanglands h σ)))
        (ofIrr (C.recSc h (C.twistSc (htShift h) σ)))) := by
  unfold lubinTateTriple; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Exact evaluation of `lubinTateTriple`: only `σ ∈ S`, `ρD = JL(σ)^∨`, and
`τW = rec_h(twistSc (htShift h) σ)` survive, with multiplicity `1`. -/
@[simp, grind =] theorem lubinTateTriple_apply (C : LubinTateCorrespondence.{u}) (h : ℕ)
    (S : Finset (C.Sc h)) (σ : C.Sc h) (ρD : C.IrrD h) (τW : C.IrrWeil h) :
    lubinTateTriple C h S (σ, ρD, τW) =
      if σ ∈ S ∧ ρD = C.dualD h (C.jacquetLanglands h σ) ∧
          τW = C.recSc h (C.twistSc (htShift h) σ)
      then 1 else 0 := by
  unfold lubinTateTriple; rw [finsupp_finset_sum_apply]
  by_cases hmem : σ ∈ S
  · rw [Finset.sum_eq_single σ (fun _ _ hne ↦ by
        rw [ofIrr_apply]; exact ite_eq_right_iff.mpr fun hc ↦ (hne (Prod.mk.inj hc).1).elim)
      (fun habs ↦ (habs hmem).elim), ofIrr_apply]
    by_cases hρ : ρD = C.dualD h (C.jacquetLanglands h σ) <;>
      by_cases hτ : τW = C.recSc h (C.twistSc (htShift h) σ) <;> simp [hmem, hρ, hτ, Ne.symm]
  · rw [Finset.sum_eq_zero fun _ hσ' ↦ by
      rw [ofIrr_apply]; exact ite_eq_right_iff.mpr fun hc ↦ (hmem ((Prod.mk.inj hc).1 ▸ hσ')).elim]
    simp [hmem]
/-- Contraction-ready Lubin–Tate kernel placing the $D_{w, h}^\times$ factor first. -/
noncomputable def lubinTateKernel (C : LubinTateCorrespondence.{u}) (h : ℕ)
    (S : Finset (C.Sc h)) : RepGrothendieck (C.IrrD h × (C.Sc h × C.IrrWeil h)) :=
  ∑ σ ∈ S, ofIrr (C.dualD h (C.jacquetLanglands h σ), (σ, C.recSc h (C.twistSc (htShift h) σ)))
@[simp, grind =] theorem lubinTateKernel_apply (C : LubinTateCorrespondence.{u}) (h : ℕ)
    (S : Finset (C.Sc h)) (ρD : C.IrrD h) (σ : C.Sc h) (τW : C.IrrWeil h) :
    lubinTateKernel C h S (ρD, (σ, τW)) = lubinTateTriple C h S (σ, ρD, τW) := by
  unfold lubinTateKernel lubinTateTriple; rw [finsupp_finset_sum_apply, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun σ' _ ↦ by
    simp only [ofIrr_apply, Prod.mk.injEq]
    by_cases h1 : σ' = σ <;> by_cases h2 : C.dualD h (C.jacquetLanglands h σ') = ρD <;>
      by_cases h3 : C.recSc h (C.twistSc (htShift h) σ') = τW <;> simp [h1, h2, h3]
/-- Schur contraction of `X` with `lubinTateKernel C h S` over $D_{w, h}^\times$. -/
theorem dualContractionPairing_lubinTateKernel {A : Type*} (C : LubinTateCorrespondence.{u})
    (h : ℕ) (S : Finset (C.Sc h)) (X : RepGrothendieck (A × C.IrrD h)) :
    dualContractionPairing (C.dualD h) X (lubinTateKernel C h S) =
      ∑ σ ∈ S, grothendieckTensor (isotypicRight (C.jacquetLanglands h σ) X)
        (ofIrr (σ, C.recSc h (C.twistSc (htShift h) σ))) := by
  unfold lubinTateKernel; rw [map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ dualContractionPairing_ofIrr_right (C.dualD h) X
    (C.jacquetLanglands h σ) (σ, C.recSc h (C.twistSc (htShift h) σ))
end NonAbelianLubinTate

/-! ### Section 4: Nearby-Cycle Decomposition and Boyer-Trick Reconstruction Theorem -/

section BoyerTrick

/-- Supercuspidal support of an irreducible representation of $\mathrm{GL}_n(F)$. -/
@[ext] structure SupercuspidalSupport (C : LubinTateCorrespondence.{u}) (n : ℕ) where
  /-- Multiplicity of each height-$h$ supercuspidal block `⟨h, σ⟩`. -/
  mult : (Σ h : ℕ, C.Sc h) →₀ ℕ
  /-- Every supercuspidal block in the support has positive height $h \ge 1$. -/
  pos_height : ∀ p ∈ mult.support, 1 ≤ p.1
  /-- The sum of heights counted with multiplicity equals $n$. -/
  sum_height : mult.sum (fun p m ↦ m * p.1) = n
/-- Scoped `DecidableEq` instance for `SupercuspidalSupport C n`. -/
scoped instance instDecidableEqSupercuspidalSupport (C : LubinTateCorrespondence.{u}) (n : ℕ) :
    DecidableEq (SupercuspidalSupport C n) := fun a b ↦
  decidable_of_iff (a.mult = b.mult) ⟨SupercuspidalSupport.ext, congrArg SupercuspidalSupport.mult⟩
namespace SupercuspidalSupport
theorem height_le {C : LubinTateCorrespondence.{u}} {n : ℕ}
    (supp : SupercuspidalSupport C n) {p : Σ h : ℕ, C.Sc h} (hp : p ∈ supp.mult.support) :
    p.1 ≤ n := by
  have hle : supp.mult p * p.1 ≤ supp.mult.sum (fun q m ↦ m * q.1) :=
    Finset.single_le_sum (f := fun q ↦ supp.mult q * q.1) (fun _ _ ↦ Nat.zero_le _) hp
  rw [supp.sum_height] at hle
  have hm : 1 ≤ supp.mult p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp); nlinarith
theorem height_mem_stratumIndices {C : LubinTateCorrespondence.{u}} {n : ℕ}
    (supp : SupercuspidalSupport C n) {p : Σ h : ℕ, C.Sc h} (hp : p ∈ supp.mult.support) :
    p.1 ∈ stratumIndices n := mem_stratumIndices_iff.mpr ⟨supp.pos_height p hp, supp.height_le hp⟩
/-- Supercuspidal support of a single height-$n$ supercuspidal `σ₀` ($n \ge 1$). -/
noncomputable def singleSupercuspidal (C : LubinTateCorrespondence.{u}) (n : ℕ) (hn : 1 ≤ n)
    (σ₀ : C.Sc n) : SupercuspidalSupport C n where
  mult := Finsupp.single ⟨n, σ₀⟩ 1
  pos_height p hp := by
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp; subst hp; exact hn
  sum_height := by simp
/-- Principal-series support of $n$ height-$1$ characters `χ : Fin n → C.Sc 1`. -/
noncomputable def principalSeries (C : LubinTateCorrespondence.{u}) (n : ℕ) (χ : Fin n → C.Sc 1) :
    SupercuspidalSupport C n where
  mult := ∑ i : Fin n, Finsupp.single ⟨1, χ i⟩ 1
  pos_height p hp := by
    rcases Finset.mem_biUnion.mp (finsupp_support_finset_sum Finset.univ _ hp) with ⟨i, _, hi⟩
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hi; subst hi; exact le_rfl
  sum_height := by
    rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp
end SupercuspidalSupport

/-- Target semisimplified Weil representation attached to `supp`. -/
noncomputable def semisimplifiedWeilOfSupport (C : LubinTateCorrespondence.{u}) (n : ℕ)
    (supp : SupercuspidalSupport C n) : RepGrothendieck (Σ h : ℕ, C.IrrWeil h) :=
  supp.mult.sum fun p m ↦ (m : ℤ) • ofIrr ⟨p.1, C.recSc p.1 (C.twistSc (htShift n) p.2)⟩
theorem semisimplifiedWeilOfSupport_def (C : LubinTateCorrespondence.{u}) (n : ℕ)
    (supp : SupercuspidalSupport C n) :
    semisimplifiedWeilOfSupport C n supp =
      supp.mult.sum fun p m ↦ (m : ℤ) • ofIrr ⟨p.1, C.recSc p.1 (C.twistSc (htShift n) p.2)⟩ := by
  unfold semisimplifiedWeilOfSupport; rfl
@[simp, grind =] theorem semisimplifiedWeilOfSupport_singleSupercuspidal
    (C : LubinTateCorrespondence.{u}) (n : ℕ) (hn : 1 ≤ n) (σ₀ : C.Sc n) :
    semisimplifiedWeilOfSupport C n (SupercuspidalSupport.singleSupercuspidal C n hn σ₀) =
      ofIrr ⟨n, C.recSc n (C.twistSc (htShift n) σ₀)⟩ := by
  rw [semisimplifiedWeilOfSupport_def]
  change (Finsupp.single (⟨n, σ₀⟩ : Σ h : ℕ, C.Sc h) (1 : ℕ)).sum _ = _
  rw [Finsupp.sum_single_index] <;> simp
@[simp, grind =] theorem semisimplifiedWeilOfSupport_principalSeries
    (C : LubinTateCorrespondence.{u}) (n : ℕ) (χ : Fin n → C.Sc 1) :
    semisimplifiedWeilOfSupport C n (SupercuspidalSupport.principalSeries C n χ) =
      ∑ i : Fin n, ofIrr ⟨1, C.recSc 1 (C.twistSc (htShift n) (χ i))⟩ := by
  rw [semisimplifiedWeilOfSupport_def]
  change (∑ i : Fin n, Finsupp.single (⟨1, χ i⟩ : Σ h : ℕ, C.Sc h) (1 : ℕ)).sum _ = _
  rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ by simp)
    (fun _ _ _ ↦ by rw [Nat.cast_add, add_smul])]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.sum_single_index] <;> simp

/-- Parabolic induction `Ind_{P_{h, n - h}}^{GL_n}` on `(σ, η)` with Igusa shift on `τ_W`. -/
noncomputable def induceAndTwistStratum {IrrG IrrCompH : Type*} (C : LubinTateCorrespondence.{u})
    (n h : ℕ) (parabolicInd : RepGrothendieck (C.Sc h × IrrCompH) →+ RepGrothendieck IrrG) :
    RepGrothendieck (IrrCompH × (C.Sc h × C.IrrWeil h)) →+
      RepGrothendieck (IrrG × (Σ k : ℕ, C.IrrWeil k)) :=
  Finsupp.liftAddHom fun q ↦
    { toFun := fun c ↦ c • grothendieckTensor (parabolicInd (ofIrr (q.2.1, q.1)))
        (ofIrr ⟨h, C.twistWeil (igusaModulusShift n h) q.2.2⟩)
      map_zero' := by simp, map_add' := fun _ _ ↦ by rw [add_smul] }
@[simp, grind =] theorem induceAndTwistStratum_single {IrrG IrrCompH : Type*}
    (C : LubinTateCorrespondence.{u}) (n h : ℕ)
    (parabolicInd : RepGrothendieck (C.Sc h × IrrCompH) →+ RepGrothendieck IrrG)
    (η : IrrCompH) (σ : C.Sc h) (τW : C.IrrWeil h) (c : ℤ) :
    induceAndTwistStratum C n h parabolicInd (Finsupp.single (η, (σ, τW)) c) =
      c • grothendieckTensor (parabolicInd (ofIrr (σ, η)))
        (ofIrr ⟨h, C.twistWeil (igusaModulusShift n h) τW⟩) := by
  unfold induceAndTwistStratum; rw [Finsupp.liftAddHom_apply_single]; rfl
theorem induceAndTwistStratum_grothendieckTensor_ofIrr {IrrG IrrCompH : Type*}
    (C : LubinTateCorrespondence.{u}) (n h : ℕ)
    (parabolicInd : RepGrothendieck (C.Sc h × IrrCompH) →+ RepGrothendieck IrrG)
    (X : RepGrothendieck IrrCompH) (σ : C.Sc h) (τW : C.IrrWeil h) :
    induceAndTwistStratum C n h parabolicInd (grothendieckTensor X (ofIrr (σ, τW))) =
      grothendieckTensor (parabolicInd (grothendieckTensor (ofIrr σ) X))
        (ofIrr ⟨h, C.twistWeil (igusaModulusShift n h) τW⟩) := by
  induction X using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single η c =>
    rw [ofIrr_def (σ, τW), grothendieckTensor_single_single, mul_one, induceAndTwistStratum_single,
      ofIrr_def σ, grothendieckTensor_single_single, one_mul,
      show Finsupp.single (σ, η) c = c • ofIrr (σ, η) from by
        rw [ofIrr_def, Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, AddMonoidHom.smul_apply]

/-- Height-`h` Igusa stratum contribution to the nearby-cycle virtual representation. -/
noncomputable def stratumNearbyCycle {IrrG IrrCompH : Type*} (C : LubinTateCorrespondence.{u})
    (n h : ℕ) (parabolicInd : RepGrothendieck (C.Sc h × IrrCompH) →+ RepGrothendieck IrrG)
    (igusaCoh : RepGrothendieck (IrrCompH × C.IrrD h)) (S : Finset (C.Sc h)) :
    RepGrothendieck (IrrG × (Σ k : ℕ, C.IrrWeil k)) :=
  induceAndTwistStratum C n h parabolicInd
    (dualContractionPairing (C.dualD h) igusaCoh (lubinTateKernel C h S))
/-- Boyer–Harris–Taylor nearby-cycle decomposition summing over `stratumIndices n`. -/
noncomputable def nearbyCycleDecomposition {IrrG : Type*} {IrrComp : ℕ → Type*}
    (C : LubinTateCorrespondence.{u}) (n : ℕ)
    (parabolicInd : ∀ h, RepGrothendieck (C.Sc h × IrrComp h) →+ RepGrothendieck IrrG)
    (igusaCoh : ∀ h, RepGrothendieck (IrrComp h × C.IrrD h)) (S : ∀ h, Finset (C.Sc h)) :
    RepGrothendieck (IrrG × (Σ k : ℕ, C.IrrWeil k)) :=
  ∑ h ∈ stratumIndices n, stratumNearbyCycle C n h (parabolicInd h) (igusaCoh h) (S h)

/-- Exact `π`-isotypic Weil component of a single Igusa stratum `h ≤ n`. -/
theorem isotypicWeilComponent_stratumNearbyCycle {IrrG IrrCompH : Type*} [DecidableEq IrrG]
    (C : LubinTateCorrespondence.{u}) {n h : ℕ} (hn : h ≤ n)
    {parabolicInd : RepGrothendieck (C.Sc h × IrrCompH) →+ RepGrothendieck IrrG}
    {jacquetFun : RepGrothendieck IrrG →+ RepGrothendieck (C.Sc h × IrrCompH)}
    (hadj : IsAdjointIndJacquet parabolicInd jacquetFun)
    (igusaCoh : RepGrothendieck (IrrCompH × C.IrrD h)) (S : Finset (C.Sc h)) (π : IrrG) :
    isotypicWeilComponent π (stratumNearbyCycle C n h parabolicInd igusaCoh S) =
      ∑ σ ∈ S, innerPairing (isotypicRight (C.jacquetLanglands h σ) igusaCoh)
          (isotypicLeft σ (jacquetFun (ofIrr π))) •
        ofIrr ⟨h, C.recSc h (C.twistSc (htShift n) σ)⟩ := by
  unfold stratumNearbyCycle; rw [dualContractionPairing_lubinTateKernel, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [induceAndTwistStratum_grothendieckTensor_ofIrr, isotypicLeft_grothendieckTensor,
    hadj.eval_ofIrr, C.recSc_htShift_add_igusaModulusShift hn]; congr 1
  generalize isotypicRight (C.jacquetLanglands h σ) igusaCoh = U
  induction U using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single _ _ =>
    rw [ofIrr_def, grothendieckTensor_single_single, one_mul, innerPairing_single_left,
      innerPairing_single_left, isotypicLeft_apply]

section BoyerMain
variable {IrrG : Type*} [DecidableEq IrrG] {IrrComp : ℕ → Type*} (C : LubinTateCorrespondence.{u})
  (n : ℕ) (parabolicInd : ∀ h, RepGrothendieck (C.Sc h × IrrComp h) →+ RepGrothendieck IrrG)
  (jacquetFun : ∀ h, RepGrothendieck IrrG →+ RepGrothendieck (C.Sc h × IrrComp h))
  (hadj : ∀ h ∈ stratumIndices n, IsAdjointIndJacquet (parabolicInd h) (jacquetFun h))
  (igusaCoh : ∀ h, RepGrothendieck (IrrComp h × C.IrrD h)) (S : ∀ h, Finset (C.Sc h)) (π : IrrG)
include hadj

/-- **Boyer-Trick Main Theorem**: the `π`-isotypic Weil component of `nearbyCycleDecomposition`
equals `semisimplifiedWeilOfSupport C n supp` identically. -/
theorem boyerTrick_reconstructs_semisimplified_weil (supp : SupercuspidalSupport C n)
    (hcov : ∀ h ∈ stratumIndices n, ∀ σ : C.Sc h, supp.mult ⟨h, σ⟩ ≠ 0 → σ ∈ S h)
    (hextract : ∀ h ∈ stratumIndices n, ∀ σ ∈ S h,
      innerPairing (isotypicRight (C.jacquetLanglands h σ) (igusaCoh h))
        (isotypicLeft σ (jacquetFun h (ofIrr π))) = (supp.mult ⟨h, σ⟩ : ℤ)) :
    isotypicWeilComponent π (nearbyCycleDecomposition C n parabolicInd igusaCoh S) =
      semisimplifiedWeilOfSupport C n supp := by
  unfold nearbyCycleDecomposition; rw [map_sum]
  have hstep : ∑ h ∈ stratumIndices n,
      isotypicWeilComponent π (stratumNearbyCycle C n h (parabolicInd h) (igusaCoh h) (S h)) =
      ∑ h ∈ stratumIndices n, ∑ σ ∈ S h,
        (supp.mult ⟨h, σ⟩ : ℤ) • ofIrr ⟨h, C.recSc h (C.twistSc (htShift n) σ)⟩ :=
    Finset.sum_congr rfl fun h hh ↦ by
      rw [isotypicWeilComponent_stratumNearbyCycle C (mem_stratumIndices_iff.mp hh).2 (hadj h hh)]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hextract h hh σ hσ]
  have hsig := (Finset.sum_sigma (stratumIndices n) S (fun p : Σ h : ℕ, C.Sc h ↦
    (supp.mult p : ℤ) •
      ofIrr (⟨p.1, C.recSc p.1 (C.twistSc (htShift n) p.2)⟩ : Σ k : ℕ, C.IrrWeil k))).symm
  rw [hstep, hsig, semisimplifiedWeilOfSupport_def, Finsupp.sum]; symm
  refine Finset.sum_subset (fun p hp ↦ Finset.mem_sigma.mpr
      ⟨supp.height_mem_stratumIndices hp,
        hcov p.1 (supp.height_mem_stratumIndices hp) p.2 (Finsupp.mem_support_iff.mp hp)⟩)
    (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff] at hp; simp [hp])

/-- **Supercuspidal special case**: all strata $h < n$ vanish and $h = n$ alone reconstructs
`[rec_n(σ₀ ⊗ |det|^{(1 - n)/2})]`. -/
theorem boyerTrick_supercuspidal (hn : 1 ≤ n) (σ₀ : C.Sc n) (hσ₀ : σ₀ ∈ S n)
    (hvanish : ∀ h ∈ stratumIndices n, h < n → jacquetFun h (ofIrr π) = 0)
    (hss : ∀ σ ∈ S n, innerPairing (isotypicRight (C.jacquetLanglands n σ) (igusaCoh n))
      (isotypicLeft σ (jacquetFun n (ofIrr π))) = if σ = σ₀ then 1 else 0) :
    (∀ h ∈ stratumIndices n, h < n →
      isotypicWeilComponent π
        (stratumNearbyCycle C n h (parabolicInd h) (igusaCoh h) (S h)) = 0) ∧
    isotypicWeilComponent π (nearbyCycleDecomposition C n parabolicInd igusaCoh S) =
      ofIrr ⟨n, C.recSc n (C.twistSc (htShift n) σ₀)⟩ := by
  refine ⟨fun h hh hlt ↦ by
      rw [isotypicWeilComponent_stratumNearbyCycle C (le_of_lt hlt) (hadj h hh),
        hvanish h hh hlt]; simp, ?_⟩
  rw [← semisimplifiedWeilOfSupport_singleSupercuspidal C n hn σ₀]
  refine boyerTrick_reconstructs_semisimplified_weil C n parabolicInd jacquetFun hadj igusaCoh S π
    _ (fun h _ σ hne ↦ by
      have hm := Finsupp.mem_support_iff.mpr hne
      rw [show (SupercuspidalSupport.singleSupercuspidal C n hn σ₀).mult =
        Finsupp.single ⟨n, σ₀⟩ 1 from rfl, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at hm
      cases hm; exact hσ₀)
    (fun h hh σ hσ ↦ by
      by_cases hhn : h = n
      · subst hhn; rw [hss σ hσ]
        change _ = ((Finsupp.single (⟨h, σ₀⟩ : Σ k : ℕ, C.Sc k) (1 : ℕ) ⟨h, σ⟩ : ℕ) : ℤ)
        by_cases he : σ = σ₀ <;> simp [he]
      · rw [hvanish h hh (lt_of_le_of_ne (mem_stratumIndices_iff.mp hh).2 hhn), map_zero, map_zero]
        change (0 : ℤ) = ((Finsupp.single (⟨n, σ₀⟩ : Σ k : ℕ, C.Sc k) (1 : ℕ) ⟨h, σ⟩ : ℕ) : ℤ)
        simp [show (⟨n, σ₀⟩ : Σ k : ℕ, C.Sc k) ≠ ⟨h, σ⟩ from
          fun hc ↦ hhn (congrArg Sigma.fst hc).symm])

/-- **Principal-series special case**: all strata $h \ge 2$ vanish and $h = 1$ alone
reconstructs `∑ i, [rec_1(χ_i ⊗ |·|^{(1 - n)/2})]`. -/
theorem boyerTrick_principalSeries (χ : Fin n → C.Sc 1) (hχ : ∀ i : Fin n, χ i ∈ S 1)
    (hvanish : ∀ h ∈ stratumIndices n, 2 ≤ h → jacquetFun h (ofIrr π) = 0)
    (hord : ∀ σ ∈ S 1, innerPairing (isotypicRight (C.jacquetLanglands 1 σ) (igusaCoh 1))
      (isotypicLeft σ (jacquetFun 1 (ofIrr π))) =
        ((SupercuspidalSupport.principalSeries C n χ).mult ⟨1, σ⟩ : ℤ)) :
    (∀ h ∈ stratumIndices n, 2 ≤ h →
      isotypicWeilComponent π
        (stratumNearbyCycle C n h (parabolicInd h) (igusaCoh h) (S h)) = 0) ∧
    isotypicWeilComponent π (nearbyCycleDecomposition C n parabolicInd igusaCoh S) =
      ∑ i : Fin n, ofIrr ⟨1, C.recSc 1 (C.twistSc (htShift n) (χ i))⟩ := by
  refine ⟨fun h hh hge ↦ by
      rw [isotypicWeilComponent_stratumNearbyCycle C (mem_stratumIndices_iff.mp hh).2 (hadj h hh),
        hvanish h hh hge]; simp, ?_⟩
  rw [← semisimplifiedWeilOfSupport_principalSeries C n χ]
  refine boyerTrick_reconstructs_semisimplified_weil C n parabolicInd jacquetFun hadj igusaCoh S π
    _ (fun h _ σ hne ↦ by
      have hm := finsupp_support_finset_sum Finset.univ _ (Finsupp.mem_support_iff.mpr hne)
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hi; cases hi; exact hχ i)
    (fun h hh σ hσ ↦ by
      by_cases hh1 : h = 1
      · subst hh1; exact hord σ hσ
      · rw [hvanish h hh (by have := (mem_stratumIndices_iff.mp hh).1; omega), map_zero, map_zero]
        change (0 : ℤ) =
          (((∑ i : Fin n, Finsupp.single (⟨1, χ i⟩ : Σ k : ℕ, C.Sc k) (1 : ℕ)) ⟨h, σ⟩ : ℕ) : ℤ)
        rw [finsupp_finset_sum_apply, Finset.sum_eq_zero]
        · simp
        · intro i _; simp [show (⟨1, χ i⟩ : Σ k : ℕ, C.Sc k) ≠ ⟨h, σ⟩ from
            fun hc ↦ hh1 (congrArg Sigma.fst hc).symm])

end BoyerMain
end BoyerTrick

/-! ### Section 5: Concrete Instantiated Models ($n = 2$ and $n = 3$) -/

section ConcreteModels

/-- Explicit nontrivial `LubinTateCorrespondence` model with supercuspidals, division-algebra
irreducibles, and Weil irreducibles indexed by `ℤ × ℚ`, height-dependent Jacquet–Langlands and
local Langlands maps, and sign contragredient `(k, q) ↦ (-k, -q)`. -/
abbrev modelLubinTate : LubinTateCorrespondence.{0} where
  Sc _ := ℤ × ℚ; IrrD _ := ℤ × ℚ; IrrWeil _ := ℤ × ℚ
  decEqSc _ := inferInstance; decEqIrrD _ := inferInstance; decEqIrrWeil _ := inferInstance
  twistSc t p := (p.1, p.2 + t); twistWeil t p := (p.1, p.2 + t)
  twistSc_zero p := by ext <;> simp
  twistSc_add _ _ _ := by ext <;> [rfl; ring]
  twistWeil_zero p := by ext <;> simp
  twistWeil_add _ _ _ := by ext <;> [rfl; ring]
  jacquetLanglands h := Equiv.prodCongr (Equiv.addRight (h : ℤ)) (Equiv.refl ℚ)
  dualD _ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℚ)
  dualD_dualD p := by ext <;> simp
  recSc h p := (p.1 + (h : ℤ), p.2); recSc_twistSc _ _ := rfl
/-- Nontriviality of the contragredient involution in `modelLubinTate`. -/
theorem modelLubinTate_dualD_nontrivial (h : ℕ) : modelLubinTate.dualD h (1, 0) ≠ (1, 0) :=
  fun hc ↦ by have h1 : (-1 : ℤ) = 1 := congrArg Prod.fst hc; omega
/-- Complementary Levi multiset type for `modelLubinTate`. -/
abbrev ModelComp := (Σ k : ℕ, modelLubinTate.Sc k) →₀ ℕ
/-- Concrete Jacquet restriction map on support-indexed representations of $\mathrm{GL}_n$. -/
noncomputable def modelJacquetFun (n h : ℕ) :
    RepGrothendieck (SupercuspidalSupport modelLubinTate n) →+
      RepGrothendieck (modelLubinTate.Sc h × ModelComp) :=
  Finsupp.liftAddHom fun π ↦
    { toFun := fun c ↦ π.mult.sum fun p m ↦
        if hp : p.1 = h then Finsupp.single (hp ▸ p.2, π.mult - Finsupp.single p 1) (c * (m : ℤ))
        else 0
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_mul, Finsupp.single_add] }
private lemma single_le_of_pos {α : Type*} {f : α →₀ ℕ} {a : α} (h : f a ≠ 0) :
    Finsupp.single a 1 ≤ f := fun q ↦ by
  classical
  rw [Finsupp.single_apply]; split_ifs with hq
  · subst hq; exact Nat.pos_of_ne_zero h
  · exact Nat.zero_le _
private theorem modelJacquetFun_ofIrr_apply (n h : ℕ)
    (π : SupercuspidalSupport modelLubinTate n) (σ : modelLubinTate.Sc h) (η : ModelComp) :
    modelJacquetFun n h (ofIrr π) (σ, η) =
      if η + Finsupp.single (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1 = π.mult
      then (π.mult ⟨h, σ⟩ : ℤ) else 0 := by
  classical
  unfold modelJacquetFun; rw [ofIrr_def, Finsupp.liftAddHom_apply_single]
  change (π.mult.sum fun p m ↦ if hp : p.1 = h then
    Finsupp.single (hp ▸ p.2, π.mult - Finsupp.single p 1) (1 * (m : ℤ)) else 0) (σ, η) = _
  rw [Finsupp.sum, finsupp_finset_sum_apply]
  have hzero : ∀ p ∈ π.mult.support, p ≠ (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) →
      (if hp : p.1 = h then
        Finsupp.single (hp ▸ p.2, π.mult - Finsupp.single p 1) (1 * (π.mult p : ℤ))
      else 0) (σ, η) = 0 := fun p _ hne ↦ by
    split_ifs with hp
    · rw [Finsupp.single_apply]; refine ite_eq_right_iff.mpr fun hc ↦ (hne ?_).elim
      rcases p with ⟨k, τ⟩; dsimp at hp hc; subst hp; exact congrArg (Sigma.mk k) (Prod.mk.inj hc).1
    · simp
  by_cases hmem : (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) ∈ π.mult.support
  · rw [Finset.sum_eq_single _ hzero (fun habs ↦ (habs hmem).elim)]
    simp only [↓reduceDIte, one_mul, Finsupp.single_apply, Prod.mk.injEq, true_and]
    have hle := single_le_of_pos (Finsupp.mem_support_iff.mp hmem)
    have hsub : π.mult - Finsupp.single ⟨h, σ⟩ 1 = η ↔
        η + Finsupp.single (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1 = π.mult :=
      ⟨fun e ↦ by rw [← e, tsub_add_cancel_of_le hle], fun e ↦ by rw [← e, add_tsub_cancel_right]⟩
    by_cases he : η + Finsupp.single (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1 = π.mult
    · simp [hsub.mpr he, he]
    · simp [mt hsub.mp he, he]
  · rw [Finset.sum_eq_zero fun p hp ↦ hzero p hp (fun he ↦ hmem (he ▸ hp)),
      Finsupp.notMem_support_iff.mp hmem]; simp
/-- Concrete parabolic induction map adjoint to `modelJacquetFun n h`. -/
noncomputable def modelParabolicInd (n h : ℕ) :
    RepGrothendieck (modelLubinTate.Sc h × ModelComp) →+
      RepGrothendieck (SupercuspidalSupport modelLubinTate n) :=
  Finsupp.liftAddHom fun q ↦
    let M : ModelComp := q.2 + Finsupp.single (⟨h, q.1⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1
    { toFun := fun c ↦ by
        classical
        exact if hvalid : (∀ p ∈ M.support, 1 ≤ p.1) ∧ M.sum (fun p m ↦ m * p.1) = n then
          Finsupp.single ⟨M, hvalid.1, hvalid.2⟩ (c * (M ⟨h, q.1⟩ : ℤ))
        else 0
      map_zero' := by simp
      map_add' := fun _ _ ↦ by split_ifs <;> simp [add_mul, Finsupp.single_add] }
/-- Unconditional Grothendieck-group Frobenius reciprocity for `(modelParabolicInd,
modelJacquetFun)` at every height `n` and stratum `h`. -/
theorem modelIsAdjointIndJacquet (n h : ℕ) :
    IsAdjointIndJacquet (modelParabolicInd n h) (modelJacquetFun n h) := by
  classical
  rw [isAdjointIndJacquet_iff_ofIrr]; intro ⟨σ, η⟩ π
  rw [modelJacquetFun_ofIrr_apply]; unfold modelParabolicInd
  rw [ofIrr_def, Finsupp.liftAddHom_apply_single]
  set M : ModelComp := η + Finsupp.single (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1
  change (if hvalid : (∀ p ∈ M.support, 1 ≤ p.1) ∧ M.sum (fun p m ↦ m * p.1) = n then
    Finsupp.single (⟨M, hvalid.1, hvalid.2⟩ : SupercuspidalSupport modelLubinTate n)
      (1 * (M ⟨h, σ⟩ : ℤ)) else 0) π = _
  split_ifs with hvalid heq heq
  · have hM : M = π.mult := heq
    rw [one_mul, SupercuspidalSupport.ext (x := ⟨M, hvalid.1, hvalid.2⟩) (y := π) hM,
      Finsupp.single_eq_same, hM]
  · rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ (heq (congrArg SupercuspidalSupport.mult hc)).elim
  · exact (hvalid (by rw [show M = π.mult from heq]; exact ⟨π.pos_height, π.sum_height⟩)).elim
  · rfl
/-- Concrete Igusa cohomology class over finite sets `S` and `T`. -/
noncomputable def modelIgusaCoh (h : ℕ) (S : Finset (modelLubinTate.Sc h)) (T : Finset ModelComp) :
    RepGrothendieck (ModelComp × modelLubinTate.IrrD h) :=
  ∑ σ ∈ S, ∑ η ∈ T, ofIrr (η, modelLubinTate.jacquetLanglands h σ)
private theorem modelIgusaCoh_extract {n h : ℕ}
    (S : Finset (modelLubinTate.Sc h)) (T : Finset ModelComp)
    (π : SupercuspidalSupport modelLubinTate n) {σ : modelLubinTate.Sc h} (hσ : σ ∈ S)
    (hT : π.mult - Finsupp.single (⟨h, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1 ∈ T) :
    innerPairing (isotypicRight (modelLubinTate.jacquetLanglands h σ) (modelIgusaCoh h S T))
      (isotypicLeft σ (modelJacquetFun n h (ofIrr π))) = (π.mult ⟨h, σ⟩ : ℤ) := by
  classical
  have hfiber : isotypicRight (modelLubinTate.jacquetLanglands h σ) (modelIgusaCoh h S T) =
      ∑ η ∈ T, ofIrr η := by
    unfold modelIgusaCoh; rw [map_sum, Finset.sum_eq_single σ]
    · rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · intro σ' _ hne; rw [map_sum, Finset.sum_eq_zero]; intro η _; rw [isotypicRight_ofIrr]
      exact ite_eq_right_iff.mpr fun hc ↦
        (hne ((modelLubinTate.jacquetLanglands h).injective hc).symm).elim
    · exact fun habs ↦ (habs hσ).elim
  rw [hfiber, map_sum, addMonoidHom_finset_sum_apply]
  rw [Finset.sum_congr rfl (fun η _ ↦ by
    rw [innerPairing_ofIrr_left, isotypicLeft_apply, modelJacquetFun_ofIrr_apply])]
  by_cases hm : π.mult ⟨h, σ⟩ = 0
  · rw [hm, Nat.cast_zero]; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp
  · rw [Finset.sum_eq_single (π.mult - Finsupp.single ⟨h, σ⟩ 1)
      (fun _ _ hne ↦ ite_eq_right_iff.mpr fun hc ↦ (hne (by rw [← hc, add_tsub_cancel_right])).elim)
      (fun habs ↦ (habs hT).elim), tsub_add_cancel_of_le (single_le_of_pos hm)]; simp
/-- Shorthand for the height-`h` stratum nearby-cycle class in `modelLubinTate`. -/
noncomputable abbrev modelStratumNearbyCycle (n h : ℕ)
    (igusa : ∀ k, RepGrothendieck (ModelComp × modelLubinTate.IrrD k))
    (S : ∀ k, Finset (modelLubinTate.Sc k)) :=
  stratumNearbyCycle modelLubinTate n h (modelParabolicInd n h) (igusa h) (S h)
/-- Shorthand for the total nearby-cycle decomposition in `modelLubinTate`. -/
noncomputable abbrev modelNearbyCycle (n : ℕ)
    (igusa : ∀ k, RepGrothendieck (ModelComp × modelLubinTate.IrrD k))
    (S : ∀ k, Finset (modelLubinTate.Sc k)) :=
  nearbyCycleDecomposition modelLubinTate n (modelParabolicInd n) igusa S
private theorem model_weil_ofIrr_eq {h : ℕ} {a b : modelLubinTate.IrrWeil h}
    (h1 : a.1 = b.1) (h2 : a.2 = b.2) :
    ofIrr (⟨h, a⟩ : Σ k, modelLubinTate.IrrWeil k) = ofIrr ⟨h, b⟩ := by
  congr 1; exact Sigma.ext rfl (heq_of_eq (Prod.ext h1 h2))
private theorem modelBoyer_single_inst {n : ℕ} (hn : 1 ≤ n) (σ₀ : modelLubinTate.Sc n) :
    let π := SupercuspidalSupport.singleSupercuspidal modelLubinTate n hn σ₀
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun _ ↦ {σ₀}
    let igusa := fun h ↦ modelIgusaCoh h (S h) {0, π.mult}
    (∀ h ∈ stratumIndices n, h < n →
        isotypicWeilComponent π (modelStratumNearbyCycle n h igusa S) = 0) ∧
      isotypicWeilComponent π (modelNearbyCycle n igusa S) =
        ofIrr ⟨n, modelLubinTate.recSc n (modelLubinTate.twistSc (htShift n) σ₀)⟩ :=
  boyerTrick_supercuspidal modelLubinTate n (modelParabolicInd n) (modelJacquetFun n)
    (fun h _ ↦ modelIsAdjointIndJacquet n h) _ _ _ hn σ₀ (by simp)
    (fun h _ hlt ↦ by
      ext ⟨σ, η⟩; rw [modelJacquetFun_ofIrr_apply, Finsupp.coe_zero, Pi.zero_apply]
      have hne : (⟨n, σ₀⟩ : Σ k : ℕ, modelLubinTate.Sc k) ≠ ⟨h, σ⟩ :=
        fun hc ↦ by have hf : n = h := congrArg Sigma.fst hc; omega
      split_ifs <;> simp [SupercuspidalSupport.singleSupercuspidal, hne])
    (fun σ hσ ↦ by
      have hσeq : σ = σ₀ := Finset.mem_singleton.mp hσ; subst hσeq
      have h0 : (SupercuspidalSupport.singleSupercuspidal modelLubinTate n hn σ).mult -
          Finsupp.single (⟨n, σ⟩ : Σ k : ℕ, modelLubinTate.Sc k) 1 = 0 := tsub_self _
      rw [modelIgusaCoh_extract _ _ _ hσ (by rw [h0]; simp)]
      simp [SupercuspidalSupport.singleSupercuspidal])

private theorem modelBoyer_ps_inst {n : ℕ} (χ : Fin n → modelLubinTate.Sc 1) :
    let π := SupercuspidalSupport.principalSeries modelLubinTate n χ
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun _ ↦ Finset.univ.image χ
    let igusa :=
      fun h ↦ modelIgusaCoh h (S h) (Finset.univ.image fun i ↦ π.mult - Finsupp.single ⟨1, χ i⟩ 1)
    (∀ h ∈ stratumIndices n, 2 ≤ h →
        isotypicWeilComponent π (modelStratumNearbyCycle n h igusa S) = 0) ∧
      isotypicWeilComponent π (modelNearbyCycle n igusa S) =
        ∑ i : Fin n, ofIrr ⟨1, modelLubinTate.recSc 1 (modelLubinTate.twistSc (htShift n) (χ i))⟩ :=
  boyerTrick_principalSeries modelLubinTate n (modelParabolicInd n) (modelJacquetFun n)
    (fun h _ ↦ modelIsAdjointIndJacquet n h) _ _ _ χ (fun i ↦ Finset.mem_image_of_mem χ (by simp))
    (fun h _ hge ↦ by
      ext ⟨σ, η⟩; rw [modelJacquetFun_ofIrr_apply, Finsupp.coe_zero, Pi.zero_apply]
      have hz : (SupercuspidalSupport.principalSeries modelLubinTate n χ).mult ⟨h, σ⟩ = 0 := by
        change (∑ i : Fin n, Finsupp.single (⟨1, χ i⟩ : Σ k : ℕ, modelLubinTate.Sc k) (1 : ℕ))
          ⟨h, σ⟩ = 0
        rw [finsupp_finset_sum_apply, Finset.sum_eq_zero]; intro i _
        simp [show (⟨1, χ i⟩ : Σ k : ℕ, modelLubinTate.Sc k) ≠ ⟨h, σ⟩ from
          fun hc ↦ by have hf : (1 : ℕ) = h := congrArg Sigma.fst hc; omega]
      split_ifs <;> simp [hz])
    (fun σ hσ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hσ
      exact modelIgusaCoh_extract _ _ _ hσ (Finset.mem_image_of_mem _ (by simp)))

/-- Concrete height-$2$ supercuspidal instantiation ($h = 2$, `htShift 2 = -1/2`). -/
theorem modelBoyerTrick_height_two_supercuspidal :
    let π := SupercuspidalSupport.singleSupercuspidal modelLubinTate 2 (by omega) (1, 0)
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun _ ↦ {(1, 0)}
    let igusa := fun h ↦ modelIgusaCoh h (S h) {0, π.mult}
    isotypicWeilComponent π (modelStratumNearbyCycle 2 1 igusa S) = 0 ∧
      isotypicWeilComponent π (modelNearbyCycle 2 igusa S) = ofIrr ⟨2, (3, -1 / 2)⟩ := by
  have hmain := modelBoyer_single_inst (n := 2) (by omega) (1, 0)
  exact ⟨hmain.1 1 (by simp) (by omega),
    hmain.2.trans (model_weil_ofIrr_eq (by norm_num) (by norm_num [htShift_def]))⟩
/-- Concrete height-$2$ principal-series instantiation ($h = 1$, `htShift 2 = -1/2`). -/
theorem modelBoyerTrick_height_two_principalSeries :
    let χ : Fin 2 → modelLubinTate.Sc 1 := ![(1, 0), (2, 1 / 2)]
    let π := SupercuspidalSupport.principalSeries modelLubinTate 2 χ
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun _ ↦ Finset.univ.image χ
    let igusa :=
      fun h ↦ modelIgusaCoh h (S h) (Finset.univ.image fun i ↦ π.mult - Finsupp.single ⟨1, χ i⟩ 1)
    isotypicWeilComponent π (modelStratumNearbyCycle 2 2 igusa S) = 0 ∧
      isotypicWeilComponent π (modelNearbyCycle 2 igusa S) =
        ofIrr ⟨1, (2, -1 / 2)⟩ + ofIrr ⟨1, (3, 0)⟩ := by
  intro χ; have hmain := modelBoyer_ps_inst χ; refine ⟨hmain.1 2 (by simp) (by omega), ?_⟩
  rw [hmain.2, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (model_weil_ofIrr_eq (by norm_num [χ]) (by norm_num [χ, htShift_def]))
    (model_weil_ofIrr_eq (by norm_num [χ]) (by norm_num [χ, htShift_def]))
/-- Concrete height-$3$ principal-series instantiation ($h = 1$, `htShift 3 = -1`). -/
theorem modelBoyerTrick_height_three_principalSeries :
    let χ : Fin 3 → modelLubinTate.Sc 1 := ![(1, 0), (2, 1), (3, 2)]
    let π := SupercuspidalSupport.principalSeries modelLubinTate 3 χ
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun _ ↦ Finset.univ.image χ
    let igusa :=
      fun h ↦ modelIgusaCoh h (S h) (Finset.univ.image fun i ↦ π.mult - Finsupp.single ⟨1, χ i⟩ 1)
    (isotypicWeilComponent π (modelStratumNearbyCycle 3 2 igusa S) = 0 ∧
        isotypicWeilComponent π (modelStratumNearbyCycle 3 3 igusa S) = 0) ∧
      isotypicWeilComponent π (modelNearbyCycle 3 igusa S) =
        ofIrr ⟨1, (2, -1)⟩ + ofIrr ⟨1, (3, 0)⟩ + ofIrr ⟨1, (4, 1)⟩ := by
  intro χ; have hmain := modelBoyer_ps_inst χ
  refine ⟨⟨hmain.1 2 (by simp) (by omega), hmain.1 3 (by simp) (by omega)⟩, ?_⟩
  rw [hmain.2, Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (model_weil_ofIrr_eq (by norm_num [χ]) (by norm_num [χ, htShift_def]))
      (model_weil_ofIrr_eq (by norm_num [χ]) (by norm_num [χ, htShift_def])))
    (model_weil_ofIrr_eq (by norm_num [χ]) (by norm_num [χ, htShift_def]))
/-- Concrete intermediate height-$3$ support `⟨1, (10, 0)⟩ + ⟨2, (20, 1/2)⟩` ($\mathrm{GL}_2 \times
\mathrm{GL}_1$). -/
noncomputable def modelHeightThreeIntermediateSupport : SupercuspidalSupport modelLubinTate 3 where
  mult := Finsupp.single ⟨1, (10, 0)⟩ 1 + Finsupp.single ⟨2, (20, 1 / 2)⟩ 1
  pos_height p hp := by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h <;>
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h; subst h; dsimp; omega
  sum_height := by rw [Finsupp.sum_add_index'] <;> simp [add_mul]
/-- Concrete height-$3$ intermediate $\mathrm{GL}_2 \times \mathrm{GL}_1$ instantiation: both
$h = 1$ and $h = 2$ contribute nontrivially while $h = 3$ vanishes. -/
theorem modelBoyerTrick_height_three_intermediate :
    let π := modelHeightThreeIntermediateSupport
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun h ↦
      match h with | 1 => {(10, 0)} | 2 => {(20, 1 / 2)} | _ => ∅
    let igusa := fun h ↦
      modelIgusaCoh h (S h) {Finsupp.single ⟨1, (10, 0)⟩ 1, Finsupp.single ⟨2, (20, 1 / 2)⟩ 1}
    isotypicWeilComponent π (modelStratumNearbyCycle 3 3 igusa S) = 0 ∧
      isotypicWeilComponent π (modelNearbyCycle 3 igusa S) =
        ofIrr ⟨1, (11, -1)⟩ + ofIrr ⟨2, (22, -1 / 2)⟩ := by
  intro π S igusa
  have hmain := boyerTrick_reconstructs_semisimplified_weil modelLubinTate 3
    (modelParabolicInd 3) (modelJacquetFun 3) (fun h _ ↦ modelIsAdjointIndJacquet 3 h)
    igusa S π π
    (fun h _ σ hne ↦ by
      have hm := Finset.mem_union.mp (Finsupp.support_add (Finsupp.mem_support_iff.mpr hne))
      rcases hm with h | h <;>
      · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h; cases h; simp [S])
    (fun h hh σ hσ ↦ modelIgusaCoh_extract (S h) _ π hσ (by
      have h123 : h = 1 ∨ h = 2 ∨ h = 3 := by rw [mem_stratumIndices_iff] at hh; omega
      rcases h123 with rfl | rfl | rfl
      · rw [Finset.mem_singleton.mp hσ]; simp [π, modelHeightThreeIntermediateSupport]
      · rw [Finset.mem_singleton.mp hσ]; simp [π, modelHeightThreeIntermediateSupport]
      · simp [S] at hσ))
  refine ⟨by rw [isotypicWeilComponent_stratumNearbyCycle modelLubinTate le_rfl
      (modelIsAdjointIndJacquet 3 3)]; simp [S], ?_⟩
  rw [hmain, semisimplifiedWeilOfSupport_def]
  change (Finsupp.single (⟨1, (10, 0)⟩ : Σ k : ℕ, modelLubinTate.Sc k) (1 : ℕ) +
    Finsupp.single (⟨2, (20, 1 / 2)⟩ : Σ k : ℕ, modelLubinTate.Sc k) (1 : ℕ)).sum _ = _
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ a b ↦ by rw [Nat.cast_add, add_smul]),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Nat.cast_one, one_smul]
  exact congrArg₂ (· + ·) (model_weil_ofIrr_eq (by norm_num) (by norm_num [htShift_def]))
    (model_weil_ofIrr_eq (by norm_num) (by norm_num [htShift_def]))
/-- Concrete height-$3$ supersingular supercuspidal instantiation ($h = 3$, `htShift 3 = -1`). -/
theorem modelBoyerTrick_height_three_supercuspidal :
    let π := SupercuspidalSupport.singleSupercuspidal modelLubinTate 3 (by omega) (7, 0)
    let S : ∀ h, Finset (modelLubinTate.Sc h) := fun _ ↦ {(7, 0)}
    let igusa := fun h ↦ modelIgusaCoh h (S h) {0, π.mult}
    (isotypicWeilComponent π (modelStratumNearbyCycle 3 1 igusa S) = 0 ∧
        isotypicWeilComponent π (modelStratumNearbyCycle 3 2 igusa S) = 0) ∧
      isotypicWeilComponent π (modelNearbyCycle 3 igusa S) = ofIrr ⟨3, (10, -1)⟩ := by
  have hmain := modelBoyer_single_inst (n := 3) (by omega) (7, 0)
  exact ⟨⟨hmain.1 1 (by simp) (by omega), hmain.1 2 (by simp) (by omega)⟩,
    hmain.2.trans (model_weil_ofIrr_eq (by norm_num) (by norm_num [htShift_def]))⟩
/-- Concrete instantiation of `isWeilDeligne_semisimplify_and_twist` on `steinbergRep`. -/
theorem modelWeilDeligne_steinberg_twist (ψ : Multiplicative ℤ →* ℚˣ) :
    (Representation.steinbergRep.charTwist ψ).IsWeilDeligne
        Representation.steinbergScaleChar Representation.steinbergMonodromy ∧
      (Representation.steinbergRep.charTwist ψ).IsWeilDeligne
        Representation.steinbergScaleChar 0 :=
  isWeilDeligne_semisimplify_and_twist Representation.isWeilDeligne_steinbergRep ψ

/-- Concrete positive and negative non-vacuity witnesses for `IsStratumSupercuspidal`:
1. the trivial representation of $\mathrm{GL}_1(\mathbb{Q})$ is stratum-supercuspidal;
2. there exists a genuine $1$-dimensional representation of $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$
   over $\mathbb{Q}$ (the sign character on the $3$ nonzero vectors of $(\mathbb{Z}/2\mathbb{Z})^2$)
   that is stratum-supercuspidal at $n = 2$ (its coinvariants under $N_{1, 1}$ vanish);
3. the trivial representation of $\mathrm{GL}_2(\mathbb{Q})$ is not stratum-supercuspidal. -/
theorem exists_isStratumSupercuspidal_and_not :
    IsStratumSupercuspidal ℚ 1 (Representation.trivial ℚ (GL (Fin 1) ℚ) ℚ) ∧
      (∃ ρ : Representation ℚ (GL (Fin 2) (ZMod 2)) ℚ,
        IsStratumSupercuspidal (ZMod 2) 2 ρ) ∧
      ¬ IsStratumSupercuspidal ℚ 2 (Representation.trivial ℚ (GL (Fin 2) ℚ) ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isStratumSupercuspidal_iff]; intro h h1 hlt; omega
  · let V2 := {v : Fin 2 → ZMod 2 // v ≠ 0}
    let toPerm : GL (Fin 2) (ZMod 2) →* Equiv.Perm V2 :=
      { toFun := fun g ↦
          { toFun := fun v ↦ ⟨g.val.mulVec v.1, fun h0 ↦ v.2 (by
              have := congrArg (g.inv.mulVec) h0
              simpa [Matrix.mulVec_mulVec, g.inv_val] using this)⟩
            invFun := fun v ↦ ⟨g.inv.mulVec v.1, fun h0 ↦ v.2 (by
              have := congrArg (g.val.mulVec) h0
              simpa [Matrix.mulVec_mulVec, g.val_inv] using this)⟩
            left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
            right_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]) }
        map_one' := by ext v i; simp
        map_mul' := fun g₁ g₂ ↦ by ext v i; simp [Matrix.mulVec_mulVec] }
    let sgn : GL (Fin 2) (ZMod 2) →* ℚˣ :=
      (Units.map (Int.castRingHom ℚ).toMonoidHom).comp (Equiv.Perm.sign.comp toPerm)
    let ρ : Representation ℚ (GL (Fin 2) (ZMod 2)) ℚ :=
      { toFun := fun g ↦ (sgn g : ℚ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun g₁ g₂ ↦ by ext; simp [mul_comm] }
    refine ⟨ρ, ?_⟩
    rw [isStratumSupercuspidal_iff]; intro h h1 hlt
    have hh : h = 1 := by omega
    subst hh
    rw [Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top, eq_top_iff]
    let uMat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
    have hu_sq : uMat * uMat = 1 := by decide
    let u : GL (Fin 2) (ZMod 2) := ⟨uMat, uMat, hu_sq, hu_sq⟩
    have hu_val : ((stratumGLEquiv (ZMod 2) (by omega : 1 ≤ 2)).symm u).val = uMat := rfl
    have hu_inv : ((stratumGLEquiv (ZMod 2) (by omega : 1 ≤ 2)).symm u).inv = uMat := rfl
    have huP : u ∈ stratumParabolicGL (ZMod 2) (by omega : 1 ≤ 2) := by
      rw [mem_stratumParabolicGL_iff, mem_stratumParabolic_iff]
      refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
      · rw [hu_val]; fin_cases i <;> fin_cases j <;> simp_all [uMat]
      · rw [hu_inv]; fin_cases i <;> fin_cases j <;> simp_all [uMat]
    have huL : stratumLeviProjGL (ZMod 2) (by omega : 1 ≤ 2) ⟨u, huP⟩ = 1 := by
      apply Prod.ext <;> apply Units.ext <;> ext i j <;> fin_cases i <;> fin_cases j
      · change (stratumLeviProj (ZMod 2) 2 1 _).1.val 0 0 = 1
        rw [stratumLeviProj_fst_apply, hu_val]; decide
      · change (stratumLeviProj (ZMod 2) 2 1 _).2.val 0 0 = 1
        rw [stratumLeviProj_snd_apply, hu_val]; decide
    have huN : u ∈ Representation.unipotentRad (stratumParabolicGL (ZMod 2) (by omega : 1 ≤ 2))
        (stratumLeviProjGL (ZMod 2) (by omega : 1 ≤ 2)) :=
      Representation.mem_unipotentRad_iff.mpr ⟨huP, huL⟩
    let v₁ : V2 := ⟨![0, 1], by decide⟩
    let v₂ : V2 := ⟨![1, 1], by decide⟩
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hswap : toPerm u = Equiv.swap v₁ v₂ := by
      ext ⟨v, hv⟩ i
      rcases hz2 (v 0) with h0 | h0 <;> rcases hz2 (v 1) with h1' | h1'
      · exact False.elim (hv (by ext k; fin_cases k <;> assumption))
      · have hveq : (⟨v, hv⟩ : V2) = v₁ := Subtype.ext (by ext k; fin_cases k <;> assumption)
        rw [hveq, Equiv.swap_apply_left]
        change (uMat.mulVec ![0, 1]) i = ![1, 1] i; fin_cases i <;> decide
      · have hne1 : (⟨v, hv⟩ : V2) ≠ v₁ := fun hc ↦ by
          have := congrFun (congrArg Subtype.val hc) 1; simp [v₁, h1'] at this
        have hne2 : (⟨v, hv⟩ : V2) ≠ v₂ := fun hc ↦ by
          have := congrFun (congrArg Subtype.val hc) 1; simp [v₂, h1'] at this
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hveq : v = ![1, 0] := by ext k; fin_cases k <;> assumption
        subst hveq; change (uMat.mulVec ![1, 0]) i = ![1, 0] i; fin_cases i <;> decide
      · have hveq : (⟨v, hv⟩ : V2) = v₂ := Subtype.ext (by ext k; fin_cases k <;> assumption)
        rw [hveq, Equiv.swap_apply_right]
        change (uMat.mulVec ![1, 1]) i = ![0, 1] i; fin_cases i <;> decide
    have hsgn : (sgn u : ℚ) = -1 := by
      have hne : v₁ ≠ v₂ := by decide
      simp [sgn, hswap, Equiv.Perm.sign_swap hne]
    have hmem : ρ u (1 : ℚ) - (1 : ℚ) ∈ Representation.jacquetSubmodule
        (stratumParabolicGL (ZMod 2) (by omega : 1 ≤ 2))
        (stratumLeviProjGL (ZMod 2) (by omega : 1 ≤ 2)) ρ :=
      Representation.sub_mem_jacquetSubmodule ρ huN 1
    have hval : ρ u (1 : ℚ) - (1 : ℚ) = (-2 : ℚ) := by simp [ρ, hsgn]; norm_num
    rw [hval] at hmem
    intro q _
    have hq : q = (-(q / 2)) • (-2 : ℚ) := by ring
    rw [hq]; exact Submodule.smul_mem _ _ hmem
  · intro hsc
    have halong := (isStratumSupercuspidal_iff ℚ 2).mp hsc 1 (by omega) (by omega)
    rw [Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top,
      Representation.jacquetSubmodule_def] at halong
    have hle : Representation.Coinvariants.ker
        ((Representation.trivial ℚ (GL (Fin 2) ℚ) ℚ).comp
          (Representation.unipotentRad (stratumParabolicGL ℚ (by omega : 1 ≤ 2))
            (stratumLeviProjGL ℚ (by omega : 1 ≤ 2))).subtype) ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨⟨n, v⟩, rfl⟩
      simp
    have htop_bot : (⊤ : Submodule ℚ ℚ) ≤ ⊥ := halong ▸ hle
    have h10 : (1 : ℚ) = 0 := htop_bot Submodule.mem_top
    norm_num at h10

end ConcreteModels

end PaperLib.AlgebraicGeometry.IgusaLubinTate
