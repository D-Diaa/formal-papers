module

public import PaperLib.Algebra.Universal.PartialOperatorSemigroup.Defs
public import PaperLib.Order.GaloisConnection.ActionGalois
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Galois Correspondences and Subspace Lattice for Partial-Operator Generalized Semigroups

This module develops the Galois theory and complete lattice of quasi-`T`-subspaces for a
partial-operator generalized semigroup `T : UniversalAlgebra.PartialOperatorGenSemigroup D` on
`D : Type*` and a `T`-space `S : Set D` (`hS : T.IsTSpace S`):

1. **Fixed-point sets**: `fixedBy`, `fixedIn`, `fixedByAut`, with quasi-`T`-space invariance
   (`T`-space when `PartialOp.ofUnary id ∈ T`), monotonicity, and union/intersection duality.
2. **Galois stabilizers and closure invariants**: `galoisSubmonoid`, `galoisSubgroup`,
   `le_galoisSubmonoid_iff`, `le_galoisSubgroup_iff`, `galoisSubmonoid_qSpan`,
   `galoisSubgroup_qSpan`, `fixedBy_closure`, and `fixedByAut_closure`.
3. **Complete lattice of quasi-`T`-subspaces**: `SubTSpace T hS` equipped with `SetLike`,
   `PartialOrder`, and `CompleteLattice` (when `hS : T.IsQuasiTSpace S`), where joins use
   `T.qSpan S`.
4. **Base-filtered Galois correspondences**: `intEnd`, `intAut`, `gSMn`, and `gSGr` above a base
   `B : Set D`, complete meet-sublattice closure, pointwise characterizations, and order
   isomorphisms `galoisEndOrderIso` and `galoisAutOrderIso` (with compatibility with
   `Order.extentsAboveOrderIsoIntentsOfAbove`).

Closed-subbasis topologies `topoIntEnd`..`topoGSGr` and the `Fin 3` witness live in
`PaperLib.Algebra.Universal.PartialOperatorSemigroup.Topologies`. All declarations rely only on
standard Lean axioms.
-/

public section

namespace UniversalAlgebra.PartialOperatorGenSemigroup

open scoped Topology

/-! ### 1. Fixed-Point Sets and Quasi-`T`-Space Invariance -/

section FixedSets

variable {D : Type*}

/-- Elements of `S : Set D` fixed pointwise by every endomorphism in `H : Set (Function.End S)`.
-/
def fixedBy (S : Set D) (H : Set (Function.End S)) : Set D :=
  {a : D | ∃ ha : a ∈ S, ∀ σ ∈ H, (σ ⟨a, ha⟩ : D) = a}

theorem fixedBy_def (S : Set D) (H : Set (Function.End S)) :
    fixedBy S H = {a : D | ∃ ha : a ∈ S, ∀ σ ∈ H, (σ ⟨a, ha⟩ : D) = a} := by rfl

@[simp, grind =] theorem mem_fixedBy_iff {S : Set D} {H : Set (Function.End S)} {a : D} :
    a ∈ fixedBy S H ↔ ∃ ha : a ∈ S, ∀ σ ∈ H, (σ ⟨a, ha⟩ : D) = a := by rfl

/-- Elements of `K : Set D` fixed inside `S` by every endomorphism in `H`. -/
def fixedIn (S K : Set D) (H : Set (Function.End S)) : Set D := K ∩ fixedBy S H

theorem fixedIn_def (S K : Set D) (H : Set (Function.End S)) :
    fixedIn S K H = K ∩ fixedBy S H := by rfl

@[simp, grind =] theorem mem_fixedIn_iff {S K : Set D} {H : Set (Function.End S)} {a : D} :
    a ∈ fixedIn S K H ↔ a ∈ K ∧ a ∈ fixedBy S H := by rfl

/-- Elements of `S : Set D` fixed pointwise by every permutation in `H : Set (Equiv.Perm S)`. -/
def fixedByAut (S : Set D) (H : Set (Equiv.Perm S)) : Set D :=
  {a : D | ∃ ha : a ∈ S, ∀ σ ∈ H, (σ ⟨a, ha⟩ : D) = a}

theorem fixedByAut_def (S : Set D) (H : Set (Equiv.Perm S)) :
    fixedByAut S H = {a : D | ∃ ha : a ∈ S, ∀ σ ∈ H, (σ ⟨a, ha⟩ : D) = a} := by rfl

@[simp, grind =] theorem mem_fixedByAut_iff {S : Set D} {H : Set (Equiv.Perm S)} {a : D} :
    a ∈ fixedByAut S H ↔ ∃ ha : a ∈ S, ∀ σ ∈ H, (σ ⟨a, ha⟩ : D) = a := by rfl

theorem fixedByAut_eq_fixedBy_image (S : Set D) (H : Set (Equiv.Perm S)) :
    fixedByAut S H = fixedBy S ((fun σ : Equiv.Perm S ↦ (⇑σ : Function.End S)) '' H) := by
  ext a; simp only [mem_fixedByAut_iff, mem_fixedBy_iff]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, by rintro _ ⟨σ, hσ, rfl⟩; exact h σ hσ⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, fun σ hσ ↦ h _ ⟨σ, hσ, rfl⟩⟩⟩

theorem fixedBy_subset (S : Set D) (H : Set (Function.End S)) : fixedBy S H ⊆ S :=
  fun _ ⟨ha, _⟩ ↦ ha

theorem fixedIn_subset_left (S K : Set D) (H : Set (Function.End S)) : fixedIn S K H ⊆ K :=
  Set.inter_subset_left

theorem fixedIn_subset_right (S K : Set D) (H : Set (Function.End S)) : fixedIn S K H ⊆ S :=
  Set.inter_subset_right.trans (fixedBy_subset S H)

@[simp] theorem fixedIn_self (S : Set D) (H : Set (Function.End S)) :
    fixedIn S S H = fixedBy S H := Set.inter_eq_right.mpr (fixedBy_subset S H)

theorem fixedByAut_subset (S : Set D) (H : Set (Equiv.Perm S)) : fixedByAut S H ⊆ S :=
  fun _ ⟨ha, _⟩ ↦ ha

@[simp] theorem fixedBy_empty (S : Set D) : fixedBy S ∅ = S := by
  ext a; simp only [mem_fixedBy_iff, Set.mem_empty_iff_false, false_implies, implies_true]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩

@[simp] theorem fixedByAut_empty (S : Set D) : fixedByAut S ∅ = S := by
  ext a; simp only [mem_fixedByAut_iff, Set.mem_empty_iff_false, false_implies, implies_true]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩

theorem fixedBy_anti (S : Set D) {H₁ H₂ : Set (Function.End S)} (h : H₁ ⊆ H₂) :
    fixedBy S H₂ ⊆ fixedBy S H₁ := fun _ ⟨ha, hx⟩ ↦ ⟨ha, fun σ hσ ↦ hx σ (h hσ)⟩

theorem fixedByAut_anti (S : Set D) {H₁ H₂ : Set (Equiv.Perm S)} (h : H₁ ⊆ H₂) :
    fixedByAut S H₂ ⊆ fixedByAut S H₁ := fun _ ⟨ha, hx⟩ ↦ ⟨ha, fun σ hσ ↦ hx σ (h hσ)⟩

theorem fixedBy_union (S : Set D) (H₁ H₂ : Set (Function.End S)) :
    fixedBy S (H₁ ∪ H₂) = fixedBy S H₁ ∩ fixedBy S H₂ := by
  ext a; simp only [mem_fixedBy_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨⟨ha, fun σ hσ ↦ h σ (.inl hσ)⟩, ⟨ha, fun σ hσ ↦ h σ (.inr hσ)⟩⟩,
    fun ⟨⟨ha, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨ha, fun σ hσ ↦ hσ.elim (h₁ σ) (h₂ σ)⟩⟩

theorem fixedBy_iUnion (S : Set D) {ι : Sort*} (H : ι → Set (Function.End S)) :
    fixedBy S (⋃ i, H i) = S ∩ ⋂ i, fixedBy S (H i) := by
  ext a; simp only [mem_fixedBy_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun i ↦ ⟨ha, fun σ hσ ↦ h σ ⟨i, hσ⟩⟩⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, fun σ ⟨i, hσ⟩ ↦ (h i).2 σ hσ⟩⟩

theorem fixedByAut_union (S : Set D) (H₁ H₂ : Set (Equiv.Perm S)) :
    fixedByAut S (H₁ ∪ H₂) = fixedByAut S H₁ ∩ fixedByAut S H₂ := by
  ext a; simp only [mem_fixedByAut_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨⟨ha, fun σ hσ ↦ h σ (.inl hσ)⟩, ⟨ha, fun σ hσ ↦ h σ (.inr hσ)⟩⟩,
    fun ⟨⟨ha, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨ha, fun σ hσ ↦ hσ.elim (h₁ σ) (h₂ σ)⟩⟩

theorem fixedByAut_iUnion (S : Set D) {ι : Sort*} (H : ι → Set (Equiv.Perm S)) :
    fixedByAut S (⋃ i, H i) = S ∩ ⋂ i, fixedByAut S (H i) := by
  ext a; simp only [mem_fixedByAut_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun i ↦ ⟨ha, fun σ hσ ↦ h σ ⟨i, hσ⟩⟩⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, fun σ ⟨i, hσ⟩ ↦ (h i).2 σ hσ⟩⟩

theorem isQuasiTSpace_inter {T : PartialOperatorGenSemigroup D} {K₁ K₂ : Set D}
    (h₁ : T.IsQuasiTSpace K₁) (h₂ : T.IsQuasiTSpace K₂) : T.IsQuasiTSpace (K₁ ∩ K₂) :=
  (isQuasiTSpace_iff T _).mpr fun f hf u hu y hy ↦
    ⟨(isQuasiTSpace_iff T K₁).mp h₁ f hf u (fun i ↦ (hu i).1) y hy,
      (isQuasiTSpace_iff T K₂).mp h₂ f hf u (fun i ↦ (hu i).2) y hy⟩

/-- The fixed set of any family of `T`-endomorphisms on a `T`-space `S` is a quasi-`T`-space. -/
theorem isQuasiTSpace_fixedBy {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {H : Set (Function.End S)} (hH : H ⊆ T.endSubmonoid hS) :
    T.IsQuasiTSpace (fixedBy S H) := by
  rw [isQuasiTSpace_iff]; intro f hf u hu y hy
  have hyS : y ∈ S := hS.apply_mem hf (fun i ↦ (hu i).1) hy
  refine ⟨hyS, fun σ hσ ↦ ?_⟩
  let a : Fin f.arity → S := fun i ↦ ⟨u i, (hu i).1⟩
  have ha_eq : (fun i ↦ (σ (a i) : D)) = u := funext fun i ↦ (hu i).2 σ hσ
  have him := ((mem_endSubmonoid_iff T hS σ).mp (hH hσ) f hf a).2 y hy hyS
  rw [ha_eq] at him; exact Part.mem_unique him hy

theorem isTSpace_fixedBy_of_subset_tSpan {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Function.End S)} (hH : H ⊆ T.endSubmonoid hS)
    (hsub : fixedBy S H ⊆ T.tSpan (fixedBy S H)) : T.IsTSpace (fixedBy S H) :=
  (isQuasiTSpace_fixedBy hS hH).isTSpace_of_subset_tSpan hsub

theorem isTSpace_fixedBy_of_id_mem {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Function.End S)} (hH : H ⊆ T.endSubmonoid hS)
    (hid : PartialOp.ofUnary id ∈ T) : T.IsTSpace (fixedBy S H) :=
  (isQuasiTSpace_fixedBy hS hH).isTSpace_of_id_mem hid

theorem isQuasiTSpace_fixedIn {T : PartialOperatorGenSemigroup D} {S K : Set D}
    (hS : T.IsTSpace S) (hK : T.IsQuasiTSpace K) {H : Set (Function.End S)}
    (hH : H ⊆ T.endSubmonoid hS) : T.IsQuasiTSpace (fixedIn S K H) :=
  isQuasiTSpace_inter hK (isQuasiTSpace_fixedBy hS hH)

/-- The fixed set of any family of `T`-automorphisms on a `T`-space `S` is a quasi-`T`-space. -/
theorem isQuasiTSpace_fixedByAut {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)} (hH : H ⊆ T.autSubgroup hS) :
    T.IsQuasiTSpace (fixedByAut S H) :=
  (fixedByAut_eq_fixedBy_image S H) ▸ isQuasiTSpace_fixedBy hS
    fun _ ⟨_, hσ, hEq⟩ ↦ hEq ▸ T.mem_endSubmonoid_of_mem_autSubgroup hS (hH hσ)

theorem isTSpace_fixedByAut_of_id_mem {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)} (hH : H ⊆ T.autSubgroup hS)
    (hid : PartialOp.ofUnary id ∈ T) : T.IsTSpace (fixedByAut S H) :=
  (isQuasiTSpace_fixedByAut hS hH).isTSpace_of_id_mem hid

end FixedSets

/-! ### 2. Galois Stabilizers and Closure Invariants -/

section Stabilizers

variable {D : Type*}

/-- The Galois submonoid of `T`-endomorphisms of `S` fixing `K ∩ S` pointwise. -/
def galoisSubmonoid (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K : Set D) : Submonoid (Function.End S) where
  carrier := {σ : Function.End S |
    σ ∈ T.endSubmonoid hS ∧ ∀ a ∈ K, ∀ ha : a ∈ S, (σ ⟨a, ha⟩ : D) = a}
  one_mem' := ⟨(T.endSubmonoid hS).one_mem, fun _ _ _ ↦ rfl⟩
  mul_mem' {σ τ} hσ hτ := ⟨(T.endSubmonoid hS).mul_mem hσ.1 hτ.1, fun a haK haS ↦ by
    have hτa : τ ⟨a, haS⟩ = ⟨a, haS⟩ := Subtype.ext (hτ.2 a haK haS)
    change (σ (τ ⟨a, haS⟩) : D) = a; rw [hτa]; exact hσ.2 a haK haS⟩

theorem galoisSubmonoid_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K : Set D) : (T.galoisSubmonoid hS K : Set (Function.End S)) = {σ : Function.End S |
      σ ∈ T.endSubmonoid hS ∧ ∀ a ∈ K, ∀ ha : a ∈ S, (σ ⟨a, ha⟩ : D) = a} := by rfl

@[simp, grind =] theorem mem_galoisSubmonoid_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) (σ : Function.End S) : σ ∈ T.galoisSubmonoid hS K ↔
      σ ∈ T.endSubmonoid hS ∧ ∀ a ∈ K, ∀ ha : a ∈ S, (σ ⟨a, ha⟩ : D) = a := by rfl

/-- The Galois subgroup of `T`-automorphisms of `S` fixing `K ∩ S` pointwise. -/
def galoisSubgroup (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K : Set D) : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S |
    σ ∈ T.autSubgroup hS ∧ ∀ a ∈ K, ∀ ha : a ∈ S, (σ ⟨a, ha⟩ : D) = a}
  one_mem' := ⟨(T.autSubgroup hS).one_mem, fun _ _ _ ↦ rfl⟩
  mul_mem' {σ τ} hσ hτ := ⟨(T.autSubgroup hS).mul_mem hσ.1 hτ.1, fun a haK haS ↦ by
    have hτa : τ ⟨a, haS⟩ = ⟨a, haS⟩ := Subtype.ext (hτ.2 a haK haS)
    change (σ (τ ⟨a, haS⟩) : D) = a; rw [hτa]; exact hσ.2 a haK haS⟩
  inv_mem' {σ} hσ := ⟨(T.autSubgroup hS).inv_mem hσ.1, fun a haK haS ↦ by
    have h1 : σ ⟨a, haS⟩ = ⟨a, haS⟩ := Subtype.ext (hσ.2 a haK haS)
    exact congrArg Subtype.val ((Equiv.symm_apply_eq σ).mpr h1.symm)⟩

theorem galoisSubgroup_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K : Set D) : (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = {σ : Equiv.Perm S |
      σ ∈ T.autSubgroup hS ∧ ∀ a ∈ K, ∀ ha : a ∈ S, (σ ⟨a, ha⟩ : D) = a} := by rfl

@[simp, grind =] theorem mem_galoisSubgroup_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) (σ : Equiv.Perm S) : σ ∈ T.galoisSubgroup hS K ↔
      σ ∈ T.autSubgroup hS ∧ ∀ a ∈ K, ∀ ha : a ∈ S, (σ ⟨a, ha⟩ : D) = a := by rfl

theorem mem_galoisSubgroup_iff_mem_galoisSubmonoid (T : PartialOperatorGenSemigroup D)
    {S : Set D} (hS : T.IsTSpace S) (K : Set D) {σ : Equiv.Perm S} :
    σ ∈ T.galoisSubgroup hS K ↔ (⇑σ : Function.End S) ∈ T.galoisSubmonoid hS K :=
  (mem_galoisSubgroup_iff T hS K σ).trans
    ((and_congr ((T.mem_autSubgroup_iff_isTMorphism hS σ).trans
      (T.mem_endSubmonoid_iff_isTMorphism hS (⇑σ : Function.End S)).symm) Iff.rfl).trans
      (mem_galoisSubmonoid_iff T hS K (⇑σ : Function.End S)).symm)

theorem galoisSubmonoid_le_endSubmonoid (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) : T.galoisSubmonoid hS K ≤ T.endSubmonoid hS :=
  fun _ hσ ↦ hσ.1

theorem galoisSubgroup_le_autSubgroup (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) : T.galoisSubgroup hS K ≤ T.autSubgroup hS :=
  fun _ hσ ↦ hσ.1

@[simp] theorem galoisSubmonoid_empty (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) : T.galoisSubmonoid hS ∅ = T.endSubmonoid hS := by ext σ; simp

@[simp] theorem galoisSubgroup_empty (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) : T.galoisSubgroup hS ∅ = T.autSubgroup hS := by ext σ; simp

theorem galoisSubmonoid_inter_self (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) :
    T.galoisSubmonoid hS (K ∩ S) = T.galoisSubmonoid hS K := by
  ext σ; simp only [mem_galoisSubmonoid_iff, Set.mem_inter_iff, and_imp]
  exact ⟨fun h ↦ ⟨h.1, fun a haK haS ↦ h.2 a haK haS haS⟩,
    fun h ↦ ⟨h.1, fun a haK _ haS ↦ h.2 a haK haS⟩⟩

theorem galoisSubgroup_inter_self (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) :
    T.galoisSubgroup hS (K ∩ S) = T.galoisSubgroup hS K := by
  ext σ; simp only [mem_galoisSubgroup_iff, Set.mem_inter_iff, and_imp]
  exact ⟨fun h ↦ ⟨h.1, fun a haK haS ↦ h.2 a haK haS haS⟩,
    fun h ↦ ⟨h.1, fun a haK _ haS ↦ h.2 a haK haS⟩⟩

theorem galoisSubmonoid_anti (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    {K₁ K₂ : Set D} (h : K₁ ⊆ K₂) : T.galoisSubmonoid hS K₂ ≤ T.galoisSubmonoid hS K₁ :=
  fun _ hσ ↦ ⟨hσ.1, fun a ha₁ haS ↦ hσ.2 a (h ha₁) haS⟩

theorem galoisSubgroup_anti (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    {K₁ K₂ : Set D} (h : K₁ ⊆ K₂) : T.galoisSubgroup hS K₂ ≤ T.galoisSubgroup hS K₁ :=
  fun _ hσ ↦ ⟨hσ.1, fun a ha₁ haS ↦ hσ.2 a (h ha₁) haS⟩

theorem galoisSubmonoid_union (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K₁ K₂ : Set D) :
    T.galoisSubmonoid hS (K₁ ∪ K₂) = T.galoisSubmonoid hS K₁ ⊓ T.galoisSubmonoid hS K₂ := by
  ext σ; simp only [mem_galoisSubmonoid_iff, Set.mem_union, Submonoid.mem_inf]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨⟨hσ, fun a h1 ↦ h a (.inl h1)⟩, ⟨hσ, fun a h2 ↦ h a (.inr h2)⟩⟩,
    fun ⟨⟨hσ, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hσ, fun a ha ↦ ha.elim (h1 a) (h2 a)⟩⟩

theorem galoisSubmonoid_iUnion (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {ι : Sort*} (K : ι → Set D) :
    T.galoisSubmonoid hS (⋃ i, K i) = T.endSubmonoid hS ⊓ ⨅ i, T.galoisSubmonoid hS (K i) := by
  ext σ; simp only [mem_galoisSubmonoid_iff, Set.mem_iUnion, Submonoid.mem_inf, Submonoid.mem_iInf]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, fun i ↦ ⟨hσ, fun a haK ↦ h a ⟨i, haK⟩⟩⟩,
    fun ⟨hσ, h⟩ ↦ ⟨hσ, fun a ⟨i, haK⟩ ↦ (h i).2 a haK⟩⟩

theorem galoisSubgroup_union (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K₁ K₂ : Set D) :
    T.galoisSubgroup hS (K₁ ∪ K₂) = T.galoisSubgroup hS K₁ ⊓ T.galoisSubgroup hS K₂ := by
  ext σ; simp only [mem_galoisSubgroup_iff, Set.mem_union, Subgroup.mem_inf]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨⟨hσ, fun a h1 ↦ h a (.inl h1)⟩, ⟨hσ, fun a h2 ↦ h a (.inr h2)⟩⟩,
    fun ⟨⟨hσ, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hσ, fun a ha ↦ ha.elim (h1 a) (h2 a)⟩⟩

theorem galoisSubgroup_iUnion (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {ι : Sort*} (K : ι → Set D) :
    T.galoisSubgroup hS (⋃ i, K i) = T.autSubgroup hS ⊓ ⨅ i, T.galoisSubgroup hS (K i) := by
  ext σ; simp only [mem_galoisSubgroup_iff, Set.mem_iUnion, Subgroup.mem_inf, Subgroup.mem_iInf]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, fun i ↦ ⟨hσ, fun a haK ↦ h a ⟨i, haK⟩⟩⟩,
    fun ⟨hσ, h⟩ ↦ ⟨hσ, fun a ⟨i, haK⟩ ↦ (h i).2 a haK⟩⟩

theorem subset_fixedBy_galoisSubmonoid {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) :
    K ⊆ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) :=
  fun a ha ↦ ⟨hKS ha, fun _ hσ ↦ hσ.2 a ha (hKS ha)⟩

theorem subset_fixedByAut_galoisSubgroup {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) :
    K ⊆ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) :=
  fun a ha ↦ ⟨hKS ha, fun _ hσ ↦ hσ.2 a ha (hKS ha)⟩

theorem subset_galoisSubmonoid_fixedBy {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Function.End S)} (hH : H ⊆ T.endSubmonoid hS) :
    H ⊆ (T.galoisSubmonoid hS (fixedBy S H) : Set (Function.End S)) :=
  fun σ hσ ↦ ⟨hH hσ, fun _ ⟨_, hfix⟩ _ ↦ hfix σ hσ⟩

theorem subset_galoisSubgroup_fixedByAut {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)} (hH : H ⊆ T.autSubgroup hS) :
    H ⊆ (T.galoisSubgroup hS (fixedByAut S H) : Set (Equiv.Perm S)) :=
  fun σ hσ ↦ ⟨hH hσ, fun _ ⟨_, hfix⟩ _ ↦ hfix σ hσ⟩

/-- Fundamental Galois equivalence for `T`-endomorphisms and subsets of `S`. -/
theorem le_galoisSubmonoid_iff {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) {M : Submonoid (Function.End S)}
    (hM : M ≤ T.endSubmonoid hS) :
    M ≤ T.galoisSubmonoid hS K ↔ K ⊆ fixedBy S (M : Set (Function.End S)) :=
  ⟨fun hMK a ha ↦ ⟨hKS ha, fun _ hσ ↦ (hMK hσ).2 a ha (hKS ha)⟩,
    fun hKM σ hσ ↦ ⟨hM hσ, fun _ ha _ ↦ (hKM ha).2 σ hσ⟩⟩

/-- Fundamental Galois equivalence for `T`-automorphisms and subsets of `S`. -/
theorem le_galoisSubgroup_iff {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) {G : Subgroup (Equiv.Perm S)}
    (hG : G ≤ T.autSubgroup hS) :
    G ≤ T.galoisSubgroup hS K ↔ K ⊆ fixedByAut S (G : Set (Equiv.Perm S)) :=
  ⟨fun hGK a ha ↦ ⟨hKS ha, fun _ hσ ↦ (hGK hσ).2 a ha (hKS ha)⟩,
    fun hKG σ hσ ↦ ⟨hG hσ, fun _ ha _ ↦ (hKG ha).2 σ hσ⟩⟩

/-- Taking `qSpan S` preserves the Galois submonoid of any `X ⊆ S`. -/
theorem galoisSubmonoid_qSpan (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {X : Set D} (hXS : X ⊆ S) :
    T.galoisSubmonoid hS (T.qSpan S X) = T.galoisSubmonoid hS X := by
  refine le_antisymm (T.galoisSubmonoid_anti hS (T.subset_qSpan S X)) fun σ hσ ↦ ?_
  have hFixQ := isQuasiTSpace_fixedBy hS (Set.singleton_subset_iff.mpr hσ.1)
  have hXFix : X ⊆ fixedBy S ({σ} : Set (Function.End S)) :=
    fun a ha ↦ ⟨hXS ha, fun _ hτ ↦ (Set.mem_singleton_iff.mp hτ) ▸ hσ.2 a ha (hXS ha)⟩
  exact ⟨hσ.1, fun a ha _ ↦ (T.qSpan_minimal hXFix hFixQ (fixedBy_subset S _) ha).2 σ rfl⟩

/-- Taking `qSpan S` preserves the Galois subgroup of any `X ⊆ S`. -/
theorem galoisSubgroup_qSpan (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {X : Set D} (hXS : X ⊆ S) :
    T.galoisSubgroup hS (T.qSpan S X) = T.galoisSubgroup hS X := by
  refine le_antisymm (T.galoisSubgroup_anti hS (T.subset_qSpan S X)) fun σ hσ ↦ ?_
  have hFixQ := isQuasiTSpace_fixedByAut hS (Set.singleton_subset_iff.mpr hσ.1)
  have hXFix : X ⊆ fixedByAut S ({σ} : Set (Equiv.Perm S)) :=
    fun a ha ↦ ⟨hXS ha, fun _ hτ ↦ (Set.mem_singleton_iff.mp hτ) ▸ hσ.2 a ha (hXS ha)⟩
  exact ⟨hσ.1, fun a ha _ ↦ (T.qSpan_minimal hXFix hFixQ (fixedByAut_subset S _) ha).2 σ rfl⟩

/-- The fixed set of `Submonoid.closure X` equals the fixed set of `X`. -/
theorem fixedBy_closure (S : Set D) (X : Set (Function.End S)) :
    fixedBy S (Submonoid.closure X : Set (Function.End S)) = fixedBy S X := by
  refine Set.Subset.antisymm (fixedBy_anti S Submonoid.subset_closure) ?_
  rintro a ⟨ha, hfix⟩; refine ⟨ha, fun σ hσ ↦ ?_⟩
  induction hσ using Submonoid.closure_induction with
  | mem x hx => exact hfix x hx
  | one => rfl
  | mul x y _ _ ihx ihy =>
    have hy' : y ⟨a, ha⟩ = ⟨a, ha⟩ := Subtype.ext ihy
    change (x (y ⟨a, ha⟩) : D) = a; rw [hy']; exact ihx

theorem fixedBy_sup (S : Set D) (M₁ M₂ : Submonoid (Function.End S)) :
    fixedBy S ((M₁ ⊔ M₂ : Submonoid (Function.End S)) : Set (Function.End S)) =
      fixedBy S (M₁ : Set (Function.End S)) ∩ fixedBy S (M₂ : Set (Function.End S)) := by
  rw [Submonoid.sup_eq_closure, fixedBy_closure, fixedBy_union]

/-- The fixed set of `Subgroup.closure X` equals the fixed set of `X`. -/
theorem fixedByAut_closure (S : Set D) (X : Set (Equiv.Perm S)) :
    fixedByAut S (Subgroup.closure X : Set (Equiv.Perm S)) = fixedByAut S X := by
  refine Set.Subset.antisymm (fixedByAut_anti S Subgroup.subset_closure) ?_
  rintro a ⟨ha, hfix⟩; refine ⟨ha, fun σ hσ ↦ ?_⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx => exact hfix x hx
  | one => rfl
  | mul x y _ _ ihx ihy =>
    have hy' : y ⟨a, ha⟩ = ⟨a, ha⟩ := Subtype.ext ihy
    change (x (y ⟨a, ha⟩) : D) = a; rw [hy']; exact ihx
  | inv x _ ih =>
    have h1 : x ⟨a, ha⟩ = ⟨a, ha⟩ := Subtype.ext ih
    exact congrArg Subtype.val ((Equiv.symm_apply_eq x).mpr h1.symm)

theorem fixedByAut_sup (S : Set D) (G₁ G₂ : Subgroup (Equiv.Perm S)) :
    fixedByAut S ((G₁ ⊔ G₂ : Subgroup (Equiv.Perm S)) : Set (Equiv.Perm S)) =
      fixedByAut S (G₁ : Set (Equiv.Perm S)) ∩ fixedByAut S (G₂ : Set (Equiv.Perm S)) := by
  rw [Subgroup.sup_eq_closure, fixedByAut_closure, fixedByAut_union]

theorem galoisSubmonoid_fixedBy_galoisSubmonoid (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) :
    T.galoisSubmonoid hS (fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S))) =
      T.galoisSubmonoid hS K :=
  le_antisymm (T.galoisSubmonoid_anti hS (subset_fixedBy_galoisSubmonoid hS hKS))
    (subset_galoisSubmonoid_fixedBy hS (T.galoisSubmonoid_le_endSubmonoid hS K))

theorem fixedBy_galoisSubmonoid_fixedBy {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Function.End S)} (hH : H ⊆ T.endSubmonoid hS) :
    fixedBy S (T.galoisSubmonoid hS (fixedBy S H) : Set (Function.End S)) = fixedBy S H :=
  Set.Subset.antisymm (fixedBy_anti S (subset_galoisSubmonoid_fixedBy hS hH))
    (subset_fixedBy_galoisSubmonoid hS (fixedBy_subset S H))

theorem galoisSubgroup_fixedByAut_galoisSubgroup (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) :
    T.galoisSubgroup hS (fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S))) =
      T.galoisSubgroup hS K :=
  le_antisymm (T.galoisSubgroup_anti hS (subset_fixedByAut_galoisSubgroup hS hKS))
    (subset_galoisSubgroup_fixedByAut hS (T.galoisSubgroup_le_autSubgroup hS K))

theorem fixedByAut_galoisSubgroup_fixedByAut {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)} (hH : H ⊆ T.autSubgroup hS) :
    fixedByAut S (T.galoisSubgroup hS (fixedByAut S H) : Set (Equiv.Perm S)) =
      fixedByAut S H :=
  Set.Subset.antisymm (fixedByAut_anti S (subset_galoisSubgroup_fixedByAut hS hH))
    (subset_fixedByAut_galoisSubgroup hS (fixedByAut_subset S H))

end Stabilizers

/-! ### 3. Complete Lattice of Quasi-`T`-Subspaces via `qSpan` -/

section SubTSpaceLattice

variable {D : Type*}

/-- Quasi-`T`-subspaces of `S : Set D` relative to `T`, forming a complete lattice with joins
computed by `T.qSpan S`. -/
@[ext]
structure SubTSpace (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsQuasiTSpace S) where
  /-- The underlying subset of `D`. -/
  carrier : Set D
  /-- Closure under all partial operations in `T`. -/
  isQuasiTSpace' : T.IsQuasiTSpace carrier
  /-- Inclusion in the ambient subset `S`. -/
  subset' : carrier ⊆ S

namespace SubTSpace

variable {T : PartialOperatorGenSemigroup D} {S : Set D} {hS : T.IsQuasiTSpace S}

instance instSetLike : SetLike (SubTSpace T hS) D where
  coe := SubTSpace.carrier
  coe_injective p q h := by cases p; cases q; congr

instance instPartialOrder : PartialOrder (SubTSpace T hS) := .ofSetLike (SubTSpace T hS)

@[simp] theorem mem_carrier {A : SubTSpace T hS} {a : D} : a ∈ A.carrier ↔ a ∈ A := Iff.rfl

theorem coe_carrier (A : SubTSpace T hS) : (A : Set D) = A.carrier := rfl

@[simp, grind =] theorem mem_mk {T : PartialOperatorGenSemigroup D} {S : Set D}
    {hS : T.IsQuasiTSpace S} {K : Set D} {hK} {hKS} {a : D} :
    a ∈ (mk K hK hKS : SubTSpace T hS) ↔ a ∈ K := Iff.rfl

@[simp, grind =] theorem coe_mk {T : PartialOperatorGenSemigroup D} {S : Set D}
    {hS : T.IsQuasiTSpace S} (K : Set D) (hK) (hKS) :
    ((mk K hK hKS : SubTSpace T hS) : Set D) = K := rfl

theorem ext' {A B : SubTSpace T hS} (h : (A : Set D) = B) : A = B := SetLike.ext' h

theorem le_def {A B : SubTSpace T hS} : A ≤ B ↔ (A : Set D) ⊆ B := SetLike.coe_subset_coe.symm

theorem isQuasiTSpace (A : SubTSpace T hS) : T.IsQuasiTSpace (A : Set D) := A.isQuasiTSpace'

theorem subset (A : SubTSpace T hS) : (A : Set D) ⊆ S := A.subset'

/-- Canonical `CompleteLattice (SubTSpace T hS)` instance. -/
noncomputable instance instCompleteLattice : CompleteLattice (SubTSpace T hS) where
  __ := instPartialOrder (T := T) (S := S) (hS := hS)
  sup A B := ⟨T.qSpan S ((A : Set D) ∪ B), T.isQuasiTSpace_qSpan S _,
    T.qSpan_subset_of_isQuasiTSpace hS (Set.union_subset A.subset B.subset)⟩
  le_sup_left _ _ := SetLike.coe_subset_coe.mp (Set.subset_union_left.trans (T.subset_qSpan S _))
  le_sup_right _ _ := SetLike.coe_subset_coe.mp (Set.subset_union_right.trans (T.subset_qSpan S _))
  sup_le _ _ C hAC hBC := SetLike.coe_subset_coe.mp
    (T.qSpan_minimal (Set.union_subset hAC hBC) C.isQuasiTSpace C.subset)
  inf A B := ⟨(A : Set D) ∩ B, isQuasiTSpace_inter A.isQuasiTSpace B.isQuasiTSpace,
    Set.inter_subset_left.trans A.subset⟩
  inf_le_left _ _ := SetLike.coe_subset_coe.mp Set.inter_subset_left
  inf_le_right _ _ := SetLike.coe_subset_coe.mp Set.inter_subset_right
  le_inf _ _ _ hCA hCB := SetLike.coe_subset_coe.mp (Set.subset_inter hCA hCB)
  top := ⟨S, hS, Set.Subset.rfl⟩
  le_top A := SetLike.coe_subset_coe.mp A.subset
  bot := ⟨∅, T.isQuasiTSpace_empty, Set.empty_subset S⟩
  bot_le _ := SetLike.coe_subset_coe.mp (Set.empty_subset _)
  sSup 𝒞 := ⟨T.qSpan S (⋃ K ∈ 𝒞, (K : Set D)), T.isQuasiTSpace_qSpan S _,
    T.qSpan_subset_of_isQuasiTSpace hS (Set.iUnion₂_subset fun K _ ↦ K.subset)⟩
  sInf 𝒞 := ⟨S ∩ ⋂ K ∈ 𝒞, (K : Set D),
    isQuasiTSpace_inter hS
      (T.isQuasiTSpace_iInter _ fun K ↦ T.isQuasiTSpace_iInter _ fun _ ↦ K.isQuasiTSpace),
    Set.inter_subset_left⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ SetLike.coe_subset_coe.mp
        ((Set.subset_biUnion_of_mem hK).trans (T.subset_qSpan S _)),
      fun B hB ↦ SetLike.coe_subset_coe.mp
        (T.qSpan_minimal (Set.iUnion₂_subset fun _ hK ↦ SetLike.coe_subset_coe.mpr (hB hK))
          B.isQuasiTSpace B.subset)⟩
  isGLB_sInf _ :=
    ⟨fun _ hK ↦ SetLike.coe_subset_coe.mp
        (Set.inter_subset_right.trans (Set.biInter_subset_of_mem hK)),
      fun B hB ↦ SetLike.coe_subset_coe.mp
        (Set.subset_inter B.subset (Set.subset_iInter fun _ ↦ Set.subset_iInter fun hK ↦
          SetLike.coe_subset_coe.mpr (hB hK)))⟩

@[simp, grind =] theorem coe_bot (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsQuasiTSpace S) : ((⊥ : SubTSpace T hS) : Set D) = ∅ :=
  Set.Subset.antisymm (fun _ h ↦ h) (Set.empty_subset _)

@[simp, grind =] theorem coe_top (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsQuasiTSpace S) : ((⊤ : SubTSpace T hS) : Set D) = S :=
  Set.Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =] theorem coe_inf (A B : SubTSpace T hS) :
    ((A ⊓ B : SubTSpace T hS) : Set D) = (A : Set D) ∩ B :=
  Set.Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =] theorem coe_sup (A B : SubTSpace T hS) :
    ((A ⊔ B : SubTSpace T hS) : Set D) = T.qSpan S ((A : Set D) ∪ B) :=
  Set.Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =] theorem coe_sInf (𝒞 : Set (SubTSpace T hS)) :
    ((sInf 𝒞 : SubTSpace T hS) : Set D) = S ∩ ⋂ K ∈ 𝒞, (K : Set D) :=
  Set.Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =] theorem coe_sSup (𝒞 : Set (SubTSpace T hS)) :
    ((sSup 𝒞 : SubTSpace T hS) : Set D) = T.qSpan S (⋃ K ∈ 𝒞, (K : Set D)) :=
  Set.Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

theorem coe_iInf {ι : Sort*} (K : ι → SubTSpace T hS) :
    ((⨅ i, K i : SubTSpace T hS) : Set D) = S ∩ ⋂ i, (K i : Set D) := by
  rw [iInf, coe_sInf]; ext a; simp

theorem coe_iSup {ι : Sort*} (K : ι → SubTSpace T hS) :
    ((⨆ i, K i : SubTSpace T hS) : Set D) = T.qSpan S (⋃ i, (K i : Set D)) := by
  rw [iSup, coe_sSup]; congr 1; ext a; simp

end SubTSpace

end SubTSpaceLattice

/-! ### 4. Base-Filtered Galois Correspondences (`intEnd`, `intAut`, `gSMn`, `gSGr`) -/

section GaloisCorrespondences

variable {D : Type*}

/-- Galois-closed intermediate subsets between `B` and `S` under `T`-endomorphisms. -/
def intEnd (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set D) :=
  {K : Set D | B ⊆ K ∧ K ⊆ S ∧ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) = K}

theorem intEnd_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.intEnd hS B = {K : Set D |
      B ⊆ K ∧ K ⊆ S ∧ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) = K} := by rfl

@[simp, grind =] theorem mem_intEnd_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B K : Set D) : K ∈ T.intEnd hS B ↔
      B ⊆ K ∧ K ⊆ S ∧ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) = K := by rfl

/-- Galois-closed intermediate subsets between `B` and `S` under `T`-automorphisms. -/
def intAut (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set D) :=
  {K : Set D | B ⊆ K ∧ K ⊆ S ∧ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = K}

theorem intAut_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.intAut hS B = {K : Set D |
      B ⊆ K ∧ K ⊆ S ∧ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = K} := by rfl

@[simp, grind =] theorem mem_intAut_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B K : Set D) : K ∈ T.intAut hS B ↔ B ⊆ K ∧ K ⊆ S ∧
      fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = K := by rfl

/-- Galois-closed submonoids of `T.endSubmonoid hS` fixing `B ∩ S`. -/
def gSMn (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Submonoid (Function.End S)) :=
  {M : Submonoid (Function.End S) |
    M ≤ T.galoisSubmonoid hS B ∧ T.galoisSubmonoid hS (fixedBy S (M : Set (Function.End S))) = M}

theorem gSMn_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.gSMn hS B = {M : Submonoid (Function.End S) | M ≤ T.galoisSubmonoid hS B ∧
      T.galoisSubmonoid hS (fixedBy S (M : Set (Function.End S))) = M} := by rfl

@[simp, grind =] theorem mem_gSMn_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (M : Submonoid (Function.End S)) : M ∈ T.gSMn hS B ↔
      M ≤ T.galoisSubmonoid hS B ∧
        T.galoisSubmonoid hS (fixedBy S (M : Set (Function.End S))) = M := by rfl

/-- Galois-closed subgroups of `T.autSubgroup hS` fixing `B ∩ S`. -/
def gSGr (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Subgroup (Equiv.Perm S)) :=
  {G : Subgroup (Equiv.Perm S) |
    G ≤ T.galoisSubgroup hS B ∧ T.galoisSubgroup hS (fixedByAut S (G : Set (Equiv.Perm S))) = G}

theorem gSGr_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.gSGr hS B = {G : Subgroup (Equiv.Perm S) | G ≤ T.galoisSubgroup hS B ∧
      T.galoisSubgroup hS (fixedByAut S (G : Set (Equiv.Perm S))) = G} := by rfl

@[simp, grind =] theorem mem_gSGr_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (G : Subgroup (Equiv.Perm S)) : G ∈ T.gSGr hS B ↔
      G ≤ T.galoisSubgroup hS B ∧
        T.galoisSubgroup hS (fixedByAut S (G : Set (Equiv.Perm S))) = G := by rfl

theorem mem_intEnd_iff_exists_set (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} :
    K ∈ T.intEnd hS B ↔
      B ⊆ K ∧ ∃ H : Set (Function.End S), H ⊆ T.endSubmonoid hS ∧ fixedBy S H = K :=
  ⟨fun ⟨hBK, _, hfix⟩ ↦ ⟨hBK, _, T.galoisSubmonoid_le_endSubmonoid hS K, hfix⟩,
    fun ⟨hBK, _, hH, hfix⟩ ↦ by
      subst hfix; exact ⟨hBK, fixedBy_subset S _, fixedBy_galoisSubmonoid_fixedBy hS hH⟩⟩

theorem mem_intEnd_iff_forall_notMem (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} : K ∈ T.intEnd hS B ↔ B ⊆ K ∧ K ⊆ S ∧
      ∀ a (ha : a ∈ S), a ∉ K → ∃ σ ∈ T.galoisSubmonoid hS K, (σ ⟨a, ha⟩ : D) ≠ a := by
  refine ⟨fun ⟨hBK, hKS, hfix⟩ ↦ ⟨hBK, hKS, fun a ha hnot ↦ ?_⟩,
    fun ⟨hBK, hKS, hsep⟩ ↦ ⟨hBK, hKS, Set.Subset.antisymm (fun a ⟨ha, hfix⟩ ↦ ?_)
      (subset_fixedBy_galoisSubmonoid hS hKS)⟩⟩
  · by_contra! hall; exact hnot (hfix ▸ ⟨ha, hall⟩)
  · by_contra hnot; obtain ⟨σ, hσ, hne⟩ := hsep a ha hnot; exact hne (hfix σ hσ)

theorem isQuasiTSpace_of_mem_intEnd {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} (hK : K ∈ T.intEnd hS B) : T.IsQuasiTSpace K :=
  hK.2.2 ▸ isQuasiTSpace_fixedBy hS (T.galoisSubmonoid_le_endSubmonoid hS K)

theorem mem_intAut_iff_exists_set (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} :
    K ∈ T.intAut hS B ↔
      B ⊆ K ∧ ∃ H : Set (Equiv.Perm S), H ⊆ T.autSubgroup hS ∧ fixedByAut S H = K :=
  ⟨fun ⟨hBK, _, hfix⟩ ↦ ⟨hBK, _, T.galoisSubgroup_le_autSubgroup hS K, hfix⟩,
    fun ⟨hBK, _, hH, hfix⟩ ↦ by
      subst hfix; exact ⟨hBK, fixedByAut_subset S _, fixedByAut_galoisSubgroup_fixedByAut hS hH⟩⟩

theorem mem_intAut_iff_forall_notMem (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} : K ∈ T.intAut hS B ↔ B ⊆ K ∧ K ⊆ S ∧
      ∀ a (ha : a ∈ S), a ∉ K → ∃ σ ∈ T.galoisSubgroup hS K, (σ ⟨a, ha⟩ : D) ≠ a := by
  refine ⟨fun ⟨hBK, hKS, hfix⟩ ↦ ⟨hBK, hKS, fun a ha hnot ↦ ?_⟩,
    fun ⟨hBK, hKS, hsep⟩ ↦ ⟨hBK, hKS, Set.Subset.antisymm (fun a ⟨ha, hfix⟩ ↦ ?_)
      (subset_fixedByAut_galoisSubgroup hS hKS)⟩⟩
  · by_contra! hall; exact hnot (hfix ▸ ⟨ha, hall⟩)
  · by_contra hnot; obtain ⟨σ, hσ, hne⟩ := hsep a ha hnot; exact hne (hfix σ hσ)

theorem isQuasiTSpace_of_mem_intAut {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} (hK : K ∈ T.intAut hS B) : T.IsQuasiTSpace K :=
  hK.2.2 ▸ isQuasiTSpace_fixedByAut hS (T.galoisSubgroup_le_autSubgroup hS K)

theorem intAut_subset_intEnd (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) : T.intAut hS B ⊆ T.intEnd hS B := by
  intro K hK; rcases (mem_intAut_iff_exists_set T hS).mp hK with ⟨hBK, H, hH, rfl⟩
  exact (mem_intEnd_iff_exists_set T hS).mpr
    ⟨hBK, (fun σ : Equiv.Perm S ↦ (⇑σ : Function.End S)) '' H,
      fun _ ⟨_, hσ, hEq⟩ ↦ hEq ▸ T.mem_endSubmonoid_of_mem_autSubgroup hS (hH hσ),
      (fixedByAut_eq_fixedBy_image S H).symm⟩

theorem mem_gSMn_iff_exists (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} (hBS : B ⊆ S) {M : Submonoid (Function.End S)} :
    M ∈ T.gSMn hS B ↔ ∃ K : Set D, B ⊆ K ∧ K ⊆ S ∧ T.galoisSubmonoid hS K = M :=
  ⟨fun ⟨hMB, hfix⟩ ↦ ⟨fixedBy S (M : Set (Function.End S)),
      (le_galoisSubmonoid_iff hS hBS (hMB.trans (T.galoisSubmonoid_le_endSubmonoid hS B))).mp hMB,
      fixedBy_subset S _, hfix⟩,
    fun ⟨_, hBK, hKS, hEq⟩ ↦ hEq ▸
      ⟨T.galoisSubmonoid_anti hS hBK, T.galoisSubmonoid_fixedBy_galoisSubmonoid hS hKS⟩⟩

theorem mem_gSGr_iff_exists (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} (hBS : B ⊆ S) {G : Subgroup (Equiv.Perm S)} :
    G ∈ T.gSGr hS B ↔ ∃ K : Set D, B ⊆ K ∧ K ⊆ S ∧ T.galoisSubgroup hS K = G :=
  ⟨fun ⟨hGB, hfix⟩ ↦ ⟨fixedByAut S (G : Set (Equiv.Perm S)),
      (le_galoisSubgroup_iff hS hBS (hGB.trans (T.galoisSubgroup_le_autSubgroup hS B))).mp hGB,
      fixedByAut_subset S _, hfix⟩,
    fun ⟨_, hBK, hKS, hEq⟩ ↦ hEq ▸
      ⟨T.galoisSubgroup_anti hS hBK, T.galoisSubgroup_fixedByAut_galoisSubgroup hS hKS⟩⟩

private lemma sInter_polar_mem {F M : Type*} [PartialOrder M] [SetLike M F] [IsConcreteLE M F]
    {S B : Set D} (gal : Set D → M) (fix : Set F → Set D)
    (h_gal_anti : ∀ {K₁ K₂}, K₁ ⊆ K₂ → gal K₂ ≤ gal K₁)
    (h_fix_anti : ∀ {H₁ H₂ : Set F}, H₁ ⊆ H₂ → fix H₂ ⊆ fix H₁)
    (h_sub_fix : ∀ {K}, K ⊆ S → K ⊆ fix (gal K : Set F))
    {𝒞 : Set (Set D)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ K ∈ 𝒞, B ⊆ K ∧ K ⊆ S ∧ fix (gal K : Set F) = K) :
    B ⊆ ⋂₀ 𝒞 ∧ ⋂₀ 𝒞 ⊆ S ∧ fix (gal (⋂₀ 𝒞) : Set F) = ⋂₀ 𝒞 := by
  rcases hne with ⟨K₀, hK₀⟩
  have hIS : ⋂₀ 𝒞 ⊆ S := (Set.sInter_subset_of_mem hK₀).trans (h𝒞 K₀ hK₀).2.1
  refine ⟨Set.subset_sInter fun K hK ↦ (h𝒞 K hK).1, hIS, Set.Subset.antisymm (fun a ha ↦ ?_)
    (h_sub_fix hIS)⟩
  exact Set.mem_sInter.mpr fun K hK ↦ (h𝒞 K hK).2.2 ▸
    h_fix_anti (SetLike.coe_subset_coe.mpr (h_gal_anti (Set.sInter_subset_of_mem hK))) ha

theorem self_mem_intEnd (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} (hBS : B ⊆ S) : S ∈ T.intEnd hS B :=
  ⟨hBS, Set.Subset.rfl, Set.Subset.antisymm (fixedBy_subset S _)
    (subset_fixedBy_galoisSubmonoid hS Set.Subset.rfl)⟩

theorem sInter_mem_intEnd {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {𝒞 : Set (Set D)} (hne : 𝒞.Nonempty) (h𝒞 : 𝒞 ⊆ T.intEnd hS B) :
    ⋂₀ 𝒞 ∈ T.intEnd hS B :=
  sInter_polar_mem (T.galoisSubmonoid hS) (fixedBy S) (fun h ↦ T.galoisSubmonoid_anti hS h)
    (fun h ↦ fixedBy_anti S h) (fun h ↦ subset_fixedBy_galoisSubmonoid hS h) hne h𝒞

theorem iInter_mem_intEnd {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {ι : Sort*} [Nonempty ι] (K : ι → Set D) (hK : ∀ i, K i ∈ T.intEnd hS B) :
    (⋂ i, K i) ∈ T.intEnd hS B :=
  Set.sInter_range K ▸ sInter_mem_intEnd hS (Set.range_nonempty K) (Set.range_subset_iff.mpr hK)

theorem sInf_mem_intEnd {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} (hBS : B ⊆ S) (𝒞 : Set (SubTSpace T hS.isQuasiTSpace))
    (h𝒞 : ∀ A ∈ 𝒞, (A : Set D) ∈ T.intEnd hS B) :
    ((sInf 𝒞 : SubTSpace T hS.isQuasiTSpace) : Set D) ∈ T.intEnd hS B := by
  rw [SubTSpace.coe_sInf]
  by_cases hne : 𝒞.Nonempty
  · rcases hne with ⟨K₀, hK₀⟩
    rw [Set.inter_eq_right.mpr ((Set.biInter_subset_of_mem hK₀).trans K₀.subset),
      Set.biInter_eq_iInter]
    have : Nonempty 𝒞 := ⟨⟨K₀, hK₀⟩⟩
    exact iInter_mem_intEnd hS _ fun K ↦ h𝒞 K.1 K.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simpa using self_mem_intEnd T hS hBS

theorem self_mem_intAut (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} (hBS : B ⊆ S) : S ∈ T.intAut hS B :=
  ⟨hBS, Set.Subset.rfl, Set.Subset.antisymm (fixedByAut_subset S _)
    (subset_fixedByAut_galoisSubgroup hS Set.Subset.rfl)⟩

theorem sInter_mem_intAut {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {𝒞 : Set (Set D)} (hne : 𝒞.Nonempty) (h𝒞 : 𝒞 ⊆ T.intAut hS B) :
    ⋂₀ 𝒞 ∈ T.intAut hS B :=
  sInter_polar_mem (T.galoisSubgroup hS) (fixedByAut S) (fun h ↦ T.galoisSubgroup_anti hS h)
    (fun h ↦ fixedByAut_anti S h) (fun h ↦ subset_fixedByAut_galoisSubgroup hS h) hne h𝒞

theorem iInter_mem_intAut {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {ι : Sort*} [Nonempty ι] (K : ι → Set D) (hK : ∀ i, K i ∈ T.intAut hS B) :
    (⋂ i, K i) ∈ T.intAut hS B :=
  Set.sInter_range K ▸ sInter_mem_intAut hS (Set.range_nonempty K) (Set.range_subset_iff.mpr hK)

theorem sInf_mem_intAut {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} (hBS : B ⊆ S) (𝒞 : Set (SubTSpace T hS.isQuasiTSpace))
    (h𝒞 : ∀ A ∈ 𝒞, (A : Set D) ∈ T.intAut hS B) :
    ((sInf 𝒞 : SubTSpace T hS.isQuasiTSpace) : Set D) ∈ T.intAut hS B := by
  rw [SubTSpace.coe_sInf]
  by_cases hne : 𝒞.Nonempty
  · rcases hne with ⟨K₀, hK₀⟩
    rw [Set.inter_eq_right.mpr ((Set.biInter_subset_of_mem hK₀).trans K₀.subset),
      Set.biInter_eq_iInter]
    have : Nonempty 𝒞 := ⟨⟨K₀, hK₀⟩⟩
    exact iInter_mem_intAut hS _ fun K ↦ h𝒞 K.1 K.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simpa using self_mem_intAut T hS hBS

private lemma sInf_gal_mem {F : Type*} {M : Type*} [CompleteLattice M] [SetLike M F]
    [IsConcreteLE M F] (gal : Set D → M) (fix : Set F → Set D) (B : Set D)
    (h_gal_anti : ∀ {K₁ K₂}, K₁ ⊆ K₂ → gal K₂ ≤ gal K₁)
    (h_fix_anti : ∀ {H₁ H₂ : Set F}, H₁ ⊆ H₂ → fix H₂ ⊆ fix H₁)
    (h_sub_gal : ∀ m : M, m ≤ gal B → (m : Set F) ⊆ (gal (fix (m : Set F)) : Set F))
    {𝒞 : Set M} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ m ∈ 𝒞, m ≤ gal B ∧ gal (fix (m : Set F)) = m) :
    sInf 𝒞 ≤ gal B ∧ gal (fix ((sInf 𝒞 : M) : Set F)) = sInf 𝒞 := by
  rcases hne with ⟨m₀, hm₀⟩
  have hmB : sInf 𝒞 ≤ gal B := (sInf_le hm₀).trans (h𝒞 m₀ hm₀).1
  refine ⟨hmB, le_antisymm (le_sInf fun m hm ↦ ?_)
    (SetLike.coe_subset_coe.mp (h_sub_gal (sInf 𝒞) hmB))⟩
  exact (h_gal_anti (h_fix_anti (SetLike.coe_subset_coe.mpr (sInf_le hm)))).trans
    (le_of_eq (h𝒞 m hm).2)

theorem galoisSubmonoid_mem_gSMn (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) : T.galoisSubmonoid hS B ∈ T.gSMn hS B := by
  refine ⟨le_rfl, ?_⟩; rw [← T.galoisSubmonoid_inter_self hS B]
  exact T.galoisSubmonoid_fixedBy_galoisSubmonoid hS Set.inter_subset_right

theorem bot_mem_gSMn (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : ⊥ ∈ T.gSMn hS B := by
  refine ⟨bot_le, le_antisymm (fun σ hσ ↦ ?_) bot_le⟩
  have hSfix : fixedBy S ((⊥ : Submonoid (Function.End S)) : Set (Function.End S)) = S :=
    Set.Subset.antisymm (fixedBy_subset S _)
      fun a ha ↦ ⟨ha, fun τ hτ ↦ by rw [Submonoid.mem_bot.mp hτ]; rfl⟩
  rw [hSfix] at hσ; exact funext fun x ↦ Subtype.ext (hσ.2 x.1 x.2 x.2)

theorem sInf_mem_gSMn {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {𝒞 : Set (Submonoid (Function.End S))} (hne : 𝒞.Nonempty)
    (h𝒞 : 𝒞 ⊆ T.gSMn hS B) : sInf 𝒞 ∈ T.gSMn hS B :=
  sInf_gal_mem (T.galoisSubmonoid hS) (fixedBy S) B (fun h ↦ T.galoisSubmonoid_anti hS h)
    (fun h ↦ fixedBy_anti S h) (fun _ hmB ↦ subset_galoisSubmonoid_fixedBy hS
      (hmB.trans (T.galoisSubmonoid_le_endSubmonoid hS B))) hne h𝒞

theorem iInf_mem_gSMn {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {ι : Sort*} [Nonempty ι] (M : ι → Submonoid (Function.End S))
    (hM : ∀ i, M i ∈ T.gSMn hS B) : (⨅ i, M i) ∈ T.gSMn hS B :=
  sInf_mem_gSMn hS (Set.range_nonempty M) (Set.range_subset_iff.mpr hM)

theorem inf_mem_gSMn {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {M₁ M₂ : Submonoid (Function.End S)} (h₁ : M₁ ∈ T.gSMn hS B)
    (h₂ : M₂ ∈ T.gSMn hS B) : M₁ ⊓ M₂ ∈ T.gSMn hS B := by
  rw [← csInf_pair]
  exact sInf_mem_gSMn hS (Set.insert_nonempty _ _) fun _ h ↦ h.elim (· ▸ h₁) (· ▸ h₂)

theorem galoisSubgroup_mem_gSGr (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) : T.galoisSubgroup hS B ∈ T.gSGr hS B := by
  refine ⟨le_rfl, ?_⟩; rw [← T.galoisSubgroup_inter_self hS B]
  exact T.galoisSubgroup_fixedByAut_galoisSubgroup hS Set.inter_subset_right

theorem bot_mem_gSGr (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : ⊥ ∈ T.gSGr hS B := by
  refine ⟨bot_le, le_antisymm (fun σ hσ ↦ ?_) bot_le⟩
  have hSfix : fixedByAut S ((⊥ : Subgroup (Equiv.Perm S)) : Set (Equiv.Perm S)) = S :=
    Set.Subset.antisymm (fixedByAut_subset S _)
      fun a ha ↦ ⟨ha, fun τ hτ ↦ by rw [Subgroup.mem_bot.mp hτ]; rfl⟩
  rw [hSfix] at hσ; ext x; exact hσ.2 x.1 x.2 x.2

theorem sInf_mem_gSGr {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {𝒞 : Set (Subgroup (Equiv.Perm S))} (hne : 𝒞.Nonempty)
    (h𝒞 : 𝒞 ⊆ T.gSGr hS B) : sInf 𝒞 ∈ T.gSGr hS B :=
  sInf_gal_mem (T.galoisSubgroup hS) (fixedByAut S) B (fun h ↦ T.galoisSubgroup_anti hS h)
    (fun h ↦ fixedByAut_anti S h) (fun _ hGB ↦ subset_galoisSubgroup_fixedByAut hS
      (hGB.trans (T.galoisSubgroup_le_autSubgroup hS B))) hne h𝒞

theorem iInf_mem_gSGr {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {ι : Sort*} [Nonempty ι] (G : ι → Subgroup (Equiv.Perm S))
    (hG : ∀ i, G i ∈ T.gSGr hS B) : (⨅ i, G i) ∈ T.gSGr hS B :=
  sInf_mem_gSGr hS (Set.range_nonempty G) (Set.range_subset_iff.mpr hG)

theorem inf_mem_gSGr {T : PartialOperatorGenSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} {G₁ G₂ : Subgroup (Equiv.Perm S)} (h₁ : G₁ ∈ T.gSGr hS B)
    (h₂ : G₂ ∈ T.gSGr hS B) : G₁ ⊓ G₂ ∈ T.gSGr hS B := by
  rw [← csInf_pair]
  exact sInf_mem_gSGr hS (Set.insert_nonempty _ _) fun _ h ↦ h.elim (· ▸ h₁) (· ▸ h₂)

/-- Fixed-point polarity relation between `↥S` and `↥(T.endSubmonoid hS)`. -/
def endRel (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    ↥S → ↥(T.endSubmonoid hS) → Prop := fun a (σ : ↥(T.endSubmonoid hS)) ↦ σ.1 a = a

theorem endRel_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    T.endRel hS = fun (a : ↥S) (σ : ↥(T.endSubmonoid hS)) ↦ σ.1 a = a := by rfl

@[simp, grind =] theorem endRel_apply (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (a : ↥S) (σ : ↥(T.endSubmonoid hS)) :
    T.endRel hS a σ ↔ σ.1 a = a := by rfl

/-- Fixed-point polarity relation between `↥S` and `↥(T.autSubgroup hS)`. -/
def autRel (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    ↥S → ↥(T.autSubgroup hS) → Prop := fun a (σ : ↥(T.autSubgroup hS)) ↦ σ.1 a = a

theorem autRel_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) :
    T.autRel hS = fun (a : ↥S) (σ : ↥(T.autSubgroup hS)) ↦ σ.1 a = a := by rfl

@[simp, grind =] theorem autRel_apply (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (a : ↥S) (σ : ↥(T.autSubgroup hS)) :
    T.autRel hS a σ ↔ σ.1 a = a := by rfl

private lemma image_preimage_sub {α : Type*} {S K : Set α} (hKS : K ⊆ S) :
    (Subtype.val : ↥S → α) '' (Subtype.val ⁻¹' K) = K :=
  Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hKS)

private lemma lowerPolar_endRel_eq (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (H : Set ↥(T.endSubmonoid hS)) :
    Subtype.val '' lowerPolar (T.endRel hS) H = fixedBy S (Subtype.val '' H) := by
  ext a; simp only [Set.mem_image, mem_lowerPolar_iff, endRel_apply, mem_fixedBy_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxS⟩, hxH, rfl⟩
    exact ⟨hxS, fun _ ⟨_, hσH, hEq⟩ ↦ hEq ▸ congrArg Subtype.val (hxH hσH)⟩
  · rintro ⟨haS, hfix⟩
    exact ⟨⟨a, haS⟩, fun {_} hσH ↦ Subtype.ext (hfix _ ⟨_, hσH, rfl⟩), rfl⟩

private lemma upperPolar_endRel_eq (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set ↥S) : Subtype.val '' upperPolar (T.endRel hS) K =
      (T.galoisSubmonoid hS (Subtype.val '' K) : Set (Function.End S)) := by
  ext σ; simp only [Set.mem_image, mem_upperPolar_iff, endRel_apply, SetLike.mem_coe,
    mem_galoisSubmonoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨τ, hτE⟩, hτK, rfl⟩
    exact ⟨hτE, by rintro _ ⟨⟨x, hxS⟩, hxK, rfl⟩ _; exact congrArg Subtype.val (hτK hxK)⟩
  · rintro ⟨hσE, hfix⟩
    exact ⟨⟨σ, hσE⟩, fun {x} hxK ↦ Subtype.ext (hfix x.1 ⟨x, hxK, rfl⟩ x.2), rfl⟩

private lemma lowerPolar_autRel_eq (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (H : Set ↥(T.autSubgroup hS)) :
    Subtype.val '' lowerPolar (T.autRel hS) H = fixedByAut S (Subtype.val '' H) := by
  ext a; simp only [Set.mem_image, mem_lowerPolar_iff, autRel_apply, mem_fixedByAut_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxS⟩, hxH, rfl⟩
    exact ⟨hxS, fun _ ⟨_, hσH, hEq⟩ ↦ hEq ▸ congrArg Subtype.val (hxH hσH)⟩
  · rintro ⟨haS, hfix⟩
    exact ⟨⟨a, haS⟩, fun {_} hσH ↦ Subtype.ext (hfix _ ⟨_, hσH, rfl⟩), rfl⟩

private lemma upperPolar_autRel_eq (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set ↥S) : Subtype.val '' upperPolar (T.autRel hS) K =
      (T.galoisSubgroup hS (Subtype.val '' K) : Set (Equiv.Perm S)) := by
  ext σ; simp only [Set.mem_image, mem_upperPolar_iff, autRel_apply, SetLike.mem_coe,
    mem_galoisSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨τ, hτA⟩, hτK, rfl⟩
    exact ⟨hτA, by rintro _ ⟨⟨x, hxS⟩, hxK, rfl⟩ _; exact congrArg Subtype.val (hτK hxK)⟩
  · rintro ⟨hσA, hfix⟩
    exact ⟨⟨σ, hσA⟩, fun {x} hxK ↦ Subtype.ext (hfix x.1 ⟨x, hxK, rfl⟩ x.2), rfl⟩

private def polarOrderIso {F M : Type*} [PartialOrder M] [SetLike M F] [IsConcreteLE M F]
    {S B : Set D} (hBS : B ⊆ S) {U : Set F} (r : ↥S → ↥U → Prop)
    (ℱ : Set (Set D)) (𝒢 : Set M) (gal : Set D → M) (fix : Set F → Set D)
    (h_mem_ℱ : ∀ K : Set D, K ∈ ℱ ↔ B ⊆ K ∧ K ⊆ S ∧ fix (gal K : Set F) = K)
    (h_mem_𝒢 : ∀ m : M, m ∈ 𝒢 ↔ m ≤ gal B ∧ gal (fix (m : Set F)) = m)
    (h_gal_le_U : ∀ K, (gal K : Set F) ⊆ U)
    (h_gal_anti : ∀ {K₁ K₂}, K₁ ⊆ K₂ → gal K₂ ≤ gal K₁)
    (h_gal_inter : gal (B ∩ S) = gal B)
    (h_gal_fix_gal : ∀ {K}, K ⊆ S → gal (fix (gal K : Set F)) = gal K)
    (h_fix_sub : ∀ H, fix H ⊆ S)
    (h_le_gal_iff : ∀ {m : M}, (m : Set F) ⊆ U → (m ≤ gal B ↔ B ⊆ fix (m : Set F)))
    (h_lower : ∀ H : Set ↥U, Subtype.val '' lowerPolar r H = fix (Subtype.val '' H))
    (h_upper : ∀ K : Set ↥S, Subtype.val '' upperPolar r K = (gal (Subtype.val '' K) : Set F)) :
    ℱᵒᵈ ≃o 𝒢 :=
  have hPreExt : ∀ {K : Set D}, K ∈ ℱ →
      (Subtype.val ⁻¹' K : Set ↥S) ∈ Order.extentsAbove r (Subtype.val ⁻¹' B) := fun hK ↦ by
    rcases (h_mem_ℱ _).mp hK with ⟨hBK, hKS, hfix⟩
    refine Order.mem_extentsAbove_iff_eq.2 ⟨Set.preimage_mono hBK,
      Set.image_injective.mpr Subtype.val_injective ?_⟩
    rw [h_lower, h_upper, image_preimage_sub hKS]; exact hfix
  have hImgInt : ∀ {K' : Set ↥S},
      K' ∈ Order.extentsAbove r (Subtype.val ⁻¹' B) → Subtype.val '' K' ∈ ℱ := fun {K'} hK' ↦ by
    rw [Order.mem_extentsAbove_iff_eq] at hK'
    exact (h_mem_ℱ _).mpr ⟨(image_preimage_sub hBS) ▸ Set.image_mono hK'.1,
      Subtype.coe_image_subset S K', by rw [← h_upper, ← h_lower, hK'.2]⟩
  have hPreInt : ∀ {m : M}, m ∈ 𝒢 →
      (Subtype.val ⁻¹' (m : Set F) : Set ↥U) ∈ Order.intentsOfAbove r (Subtype.val ⁻¹' B) :=
    fun {m} hm ↦ by
      rcases (h_mem_𝒢 m).mp hm with ⟨hmB, hgal⟩
      have hmU : (m : Set F) ⊆ U := (SetLike.coe_subset_coe.mpr hmB).trans (h_gal_le_U B)
      refine Order.mem_intentsOfAbove_iff.2 ⟨Subtype.val ⁻¹' fix (m : Set F),
        Set.preimage_mono ((h_le_gal_iff hmU).mp hmB),
        Set.image_injective.mpr Subtype.val_injective ?_⟩
      rw [h_upper, image_preimage_sub (h_fix_sub _), image_preimage_sub hmU]
      exact congrArg SetLike.coe hgal
  have hGalInt : ∀ {H' : Set ↥U}, H' ∈ Order.intentsOfAbove r (Subtype.val ⁻¹' B) →
      gal (fix (Subtype.val '' H')) ∈ 𝒢 ∧
        (gal (fix (Subtype.val '' H')) : Set F) = Subtype.val '' H' := fun {H'} hH' ↦ by
    rcases Order.mem_intentsOfAbove_iff.1 hH' with ⟨K', hBK', hup⟩
    have hEq : Subtype.val '' H' = (gal (Subtype.val '' K') : Set F) := by rw [← hup, h_upper]
    have hSub : gal (Subtype.val '' K') ∈ 𝒢 := (h_mem_𝒢 _).mpr
      ⟨(h_gal_anti (K₁ := B ∩ S) (K₂ := Subtype.val '' K') fun x hx ↦
          ⟨⟨x, hx.2⟩, hBK' (show (⟨x, hx.2⟩ : ↥S) ∈ Subtype.val ⁻¹' B from hx.1), rfl⟩).trans
        (le_of_eq h_gal_inter), h_gal_fix_gal (Subtype.coe_image_subset S K')⟩
    have hEq2 : gal (fix (Subtype.val '' H')) = gal (Subtype.val '' K') := by
      rw [hEq]; exact h_gal_fix_gal (Subtype.coe_image_subset S K')
    exact ⟨hEq2 ▸ hSub, (congrArg SetLike.coe hEq2).trans hEq.symm⟩
  let eExt : ℱ ≃o Order.extentsAbove r (Subtype.val ⁻¹' B) :=
    { toFun := fun K ↦ ⟨Subtype.val ⁻¹' K.1, hPreExt K.2⟩
      invFun := fun K' ↦ ⟨Subtype.val '' K'.1, hImgInt K'.2⟩
      left_inv := fun K ↦ Subtype.ext (image_preimage_sub ((h_mem_ℱ K.1).mp K.2).2.1)
      right_inv := fun K' ↦ Subtype.ext (Set.preimage_image_eq _ Subtype.val_injective)
      map_rel_iff' := fun {K₁ K₂} ↦ by
        change Subtype.val ⁻¹' K₁.1 ⊆ Subtype.val ⁻¹' K₂.1 ↔ K₁.1 ⊆ K₂.1
        have hK₁S := ((h_mem_ℱ K₁.1).mp K₁.2).2.1
        exact ⟨fun h x hx ↦ h (show (⟨x, hK₁S hx⟩ : ↥S) ∈ Subtype.val ⁻¹' K₁.1 from hx),
          fun h ↦ Set.preimage_mono h⟩ }
  let eInt : Order.intentsOfAbove r (Subtype.val ⁻¹' B) ≃o 𝒢 :=
    { toFun := fun H' ↦ ⟨_, (hGalInt H'.2).1⟩
      invFun := fun m ↦ ⟨Subtype.val ⁻¹' (m.1 : Set F), hPreInt m.2⟩
      left_inv := fun H' ↦ Subtype.ext (by
        dsimp only; rw [(hGalInt H'.2).2]; exact Set.preimage_image_eq _ Subtype.val_injective)
      right_inv := fun m ↦ Subtype.ext (SetLike.coe_injective (by
        dsimp only; rw [(hGalInt (hPreInt m.2)).2]
        exact image_preimage_sub ((SetLike.coe_subset_coe.mpr ((h_mem_𝒢 m.1).mp m.2).1).trans
          (h_gal_le_U B))))
      map_rel_iff' := fun {H₁ H₂} ↦ by
        change gal (fix (Subtype.val '' H₁.1)) ≤ gal (fix (Subtype.val '' H₂.1)) ↔ H₁.1 ⊆ H₂.1
        rw [← SetLike.coe_subset_coe, (hGalInt H₁.2).2, (hGalInt H₂.2).2,
          Set.image_subset_image_iff Subtype.val_injective] }
  (eExt.dual.trans (Order.extentsAboveOrderIsoIntentsOfAbove r (Subtype.val ⁻¹' B))).trans eInt

private lemma polarOrderIso_apply {F M : Type*} [PartialOrder M] [SetLike M F] [IsConcreteLE M F]
    {S B : Set D} (hBS : B ⊆ S) {U : Set F} (r : ↥S → ↥U → Prop)
    (ℱ : Set (Set D)) (𝒢 : Set M) (gal : Set D → M) (fix : Set F → Set D)
    (h_mem_ℱ : ∀ K : Set D, K ∈ ℱ ↔ B ⊆ K ∧ K ⊆ S ∧ fix (gal K : Set F) = K)
    (h_mem_𝒢 : ∀ m : M, m ∈ 𝒢 ↔ m ≤ gal B ∧ gal (fix (m : Set F)) = m)
    (h_gal_le_U : ∀ K, (gal K : Set F) ⊆ U)
    (h_gal_anti : ∀ {K₁ K₂}, K₁ ⊆ K₂ → gal K₂ ≤ gal K₁)
    (h_gal_inter : gal (B ∩ S) = gal B)
    (h_gal_fix_gal : ∀ {K}, K ⊆ S → gal (fix (gal K : Set F)) = gal K)
    (h_fix_sub : ∀ H, fix H ⊆ S)
    (h_le_gal_iff : ∀ {m : M}, (m : Set F) ⊆ U → (m ≤ gal B ↔ B ⊆ fix (m : Set F)))
    (h_lower : ∀ H : Set ↥U, Subtype.val '' lowerPolar r H = fix (Subtype.val '' H))
    (h_upper : ∀ K : Set ↥S, Subtype.val '' upperPolar r K = (gal (Subtype.val '' K) : Set F))
    (K : ℱᵒᵈ) :
    (polarOrderIso hBS r ℱ 𝒢 gal fix h_mem_ℱ h_mem_𝒢 h_gal_le_U h_gal_anti h_gal_inter
      h_gal_fix_gal h_fix_sub h_le_gal_iff h_lower h_upper K : M) = gal (OrderDual.ofDual K).1 := by
  apply SetLike.coe_injective
  have hKS := ((h_mem_ℱ _).mp (OrderDual.ofDual K).2).2.1
  have hK' : (Subtype.val ⁻¹' (OrderDual.ofDual K).1 : Set ↥S) ∈
      Order.extentsAbove r (Subtype.val ⁻¹' B) := by
    rcases (h_mem_ℱ _).mp (OrderDual.ofDual K).2 with ⟨hBK, _, hfix⟩
    refine Order.mem_extentsAbove_iff_eq.2 ⟨Set.preimage_mono hBK,
      Set.image_injective.mpr Subtype.val_injective ?_⟩
    rw [h_lower, h_upper, image_preimage_sub hKS]; exact hfix
  unfold polarOrderIso; dsimp only [RelIso.coe_fn_toEquiv]
  change (gal (fix (Subtype.val '' ((Order.extentsAboveOrderIsoIntentsOfAbove r (Subtype.val ⁻¹' B)
    (OrderDual.toDual ⟨Subtype.val ⁻¹' (OrderDual.ofDual K).1, hK'⟩) :
      Order.intentsOfAbove r (Subtype.val ⁻¹' B)) : Set ↥U))) : Set F) = _
  rw [Order.extentsAboveOrderIsoIntentsOfAbove_apply_coe, OrderDual.ofDual_toDual]
  dsimp only
  rw [h_upper, image_preimage_sub hKS]
  exact congrArg SetLike.coe (h_gal_fix_gal hKS)

private lemma polarOrderIso_symm_apply {F M : Type*} [PartialOrder M] [SetLike M F]
    [IsConcreteLE M F] {S B : Set D} (hBS : B ⊆ S) {U : Set F} (r : ↥S → ↥U → Prop)
    (ℱ : Set (Set D)) (𝒢 : Set M) (gal : Set D → M) (fix : Set F → Set D)
    (h_mem_ℱ : ∀ K : Set D, K ∈ ℱ ↔ B ⊆ K ∧ K ⊆ S ∧ fix (gal K : Set F) = K)
    (h_mem_𝒢 : ∀ m : M, m ∈ 𝒢 ↔ m ≤ gal B ∧ gal (fix (m : Set F)) = m)
    (h_gal_le_U : ∀ K, (gal K : Set F) ⊆ U)
    (h_gal_anti : ∀ {K₁ K₂}, K₁ ⊆ K₂ → gal K₂ ≤ gal K₁)
    (h_gal_inter : gal (B ∩ S) = gal B)
    (h_gal_fix_gal : ∀ {K}, K ⊆ S → gal (fix (gal K : Set F)) = gal K)
    (h_fix_sub : ∀ H, fix H ⊆ S)
    (h_le_gal_iff : ∀ {m : M}, (m : Set F) ⊆ U → (m ≤ gal B ↔ B ⊆ fix (m : Set F)))
    (h_lower : ∀ H : Set ↥U, Subtype.val '' lowerPolar r H = fix (Subtype.val '' H))
    (h_upper : ∀ K : Set ↥S, Subtype.val '' upperPolar r K = (gal (Subtype.val '' K) : Set F))
    (m : 𝒢) :
    ((OrderDual.ofDual ((polarOrderIso hBS r ℱ 𝒢 gal fix h_mem_ℱ h_mem_𝒢 h_gal_le_U h_gal_anti
      h_gal_inter h_gal_fix_gal h_fix_sub h_le_gal_iff h_lower h_upper).symm m) : ℱ) : Set D) =
      fix (m.1 : Set F) := by
  have hmU : (m.1 : Set F) ⊆ U :=
    (SetLike.coe_subset_coe.mpr ((h_mem_𝒢 m.1).mp m.2).1).trans (h_gal_le_U B)
  have hm' : (Subtype.val ⁻¹' (m.1 : Set F) : Set ↥U) ∈
      Order.intentsOfAbove r (Subtype.val ⁻¹' B) := by
    rcases (h_mem_𝒢 m.1).mp m.2 with ⟨hmB, hgal⟩
    refine Order.mem_intentsOfAbove_iff.2 ⟨Subtype.val ⁻¹' fix (m.1 : Set F),
      Set.preimage_mono ((h_le_gal_iff hmU).mp hmB),
      Set.image_injective.mpr Subtype.val_injective ?_⟩
    rw [h_upper, image_preimage_sub (h_fix_sub _), image_preimage_sub hmU]
    exact congrArg SetLike.coe hgal
  unfold polarOrderIso; dsimp only
  change Subtype.val '' ((OrderDual.ofDual ((Order.extentsAboveOrderIsoIntentsOfAbove r
    (Subtype.val ⁻¹' B)).symm ⟨Subtype.val ⁻¹' (m.1 : Set F), hm'⟩) :
      Order.extentsAbove r (Subtype.val ⁻¹' B)) : Set ↥S) = _
  rw [Order.extentsAboveOrderIsoIntentsOfAbove_symm_apply_coe, h_lower, image_preimage_sub hmU]

theorem preimage_mem_extentsAbove_endRel (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} (hK : K ∈ T.intEnd hS B) :
    (Subtype.val ⁻¹' K : Set ↥S) ∈ Order.extentsAbove (T.endRel hS) (Subtype.val ⁻¹' B) := by
  refine Order.mem_extentsAbove_iff_eq.2 ⟨Set.preimage_mono hK.1,
    Set.image_injective.mpr Subtype.val_injective ?_⟩
  rw [lowerPolar_endRel_eq, upperPolar_endRel_eq, image_preimage_sub hK.2.1]; exact hK.2.2

/-- Order isomorphism `(T.intEnd hS B)ᵒᵈ ≃o T.gSMn hS B` built from
`Order.extentsAboveOrderIsoIntentsOfAbove`. -/
def galoisEndOrderIso (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) (hBS : B ⊆ S) : (T.intEnd hS B)ᵒᵈ ≃o T.gSMn hS B :=
  polarOrderIso hBS (T.endRel hS) (T.intEnd hS B) (T.gSMn hS B)
    (T.galoisSubmonoid hS) (fixedBy S) (mem_intEnd_iff T hS B) (mem_gSMn_iff T hS B)
    (fun K ↦ T.galoisSubmonoid_le_endSubmonoid hS K) (fun h ↦ T.galoisSubmonoid_anti hS h)
    (T.galoisSubmonoid_inter_self hS B) (fun h ↦ T.galoisSubmonoid_fixedBy_galoisSubmonoid hS h)
    (fixedBy_subset S) (fun {_} hM ↦ le_galoisSubmonoid_iff hS hBS hM)
    (lowerPolar_endRel_eq T hS) (upperPolar_endRel_eq T hS)

@[simp, grind =] theorem galoisEndOrderIso_apply_coe (T : PartialOperatorGenSemigroup D)
    {S : Set D} (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (K : (T.intEnd hS B)ᵒᵈ) :
    ((T.galoisEndOrderIso hS B hBS K : T.gSMn hS B) : Submonoid (Function.End S)) =
      T.galoisSubmonoid hS (OrderDual.ofDual K).1 := polarOrderIso_apply ..

theorem galoisEndOrderIso_apply (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (K : (T.intEnd hS B)ᵒᵈ) :
    T.galoisEndOrderIso hS B hBS K = ⟨T.galoisSubmonoid hS (OrderDual.ofDual K).1,
      (mem_gSMn_iff_exists T hS hBS).mpr ⟨(OrderDual.ofDual K).1,
        ((mem_intEnd_iff T hS B _).mp (OrderDual.ofDual K).2).1,
        ((mem_intEnd_iff T hS B _).mp (OrderDual.ofDual K).2).2.1, rfl⟩⟩ :=
  Subtype.ext (galoisEndOrderIso_apply_coe T hS hBS K)

@[simp, grind =] theorem galoisEndOrderIso_symm_apply_coe (T : PartialOperatorGenSemigroup D)
    {S : Set D} (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (M : T.gSMn hS B) :
    ((OrderDual.ofDual ((T.galoisEndOrderIso hS B hBS).symm M) : T.intEnd hS B) : Set D) =
      fixedBy S (M.1 : Set (Function.End S)) := polarOrderIso_symm_apply ..

theorem galoisEndOrderIso_coe_eq_extentsAbove (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (K : T.intEnd hS B) :
    (((T.galoisEndOrderIso hS B hBS (OrderDual.toDual K) : T.gSMn hS B) :
      Submonoid (Function.End S)) : Set (Function.End S)) =
      Subtype.val '' ((Order.extentsAboveOrderIsoIntentsOfAbove (T.endRel hS)
        (Subtype.val ⁻¹' B) (OrderDual.toDual (α := Order.extentsAbove (T.endRel hS)
          (Subtype.val ⁻¹' B)) ⟨Subtype.val ⁻¹' K.1,
            preimage_mem_extentsAbove_endRel T hS K.2⟩) :
          Order.intentsOfAbove (T.endRel hS) (Subtype.val ⁻¹' B)) :
            Set ↥(T.endSubmonoid hS)) := by
  rw [galoisEndOrderIso_apply_coe, Order.extentsAboveOrderIsoIntentsOfAbove_apply_coe,
    upperPolar_endRel_eq, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
    image_preimage_sub K.2.2.1]

theorem preimage_mem_extentsAbove_autRel (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B K : Set D} (hK : K ∈ T.intAut hS B) :
    (Subtype.val ⁻¹' K : Set ↥S) ∈ Order.extentsAbove (T.autRel hS) (Subtype.val ⁻¹' B) := by
  refine Order.mem_extentsAbove_iff_eq.2 ⟨Set.preimage_mono hK.1,
    Set.image_injective.mpr Subtype.val_injective ?_⟩
  rw [lowerPolar_autRel_eq, upperPolar_autRel_eq, image_preimage_sub hK.2.1]; exact hK.2.2

/-- Order isomorphism `(T.intAut hS B)ᵒᵈ ≃o T.gSGr hS B` built from
`Order.extentsAboveOrderIsoIntentsOfAbove`. -/
def galoisAutOrderIso (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) (hBS : B ⊆ S) : (T.intAut hS B)ᵒᵈ ≃o T.gSGr hS B :=
  polarOrderIso hBS (T.autRel hS) (T.intAut hS B) (T.gSGr hS B)
    (T.galoisSubgroup hS) (fixedByAut S) (mem_intAut_iff T hS B) (mem_gSGr_iff T hS B)
    (fun K ↦ T.galoisSubgroup_le_autSubgroup hS K) (fun h ↦ T.galoisSubgroup_anti hS h)
    (T.galoisSubgroup_inter_self hS B) (fun h ↦ T.galoisSubgroup_fixedByAut_galoisSubgroup hS h)
    (fixedByAut_subset S) (fun {_} hG ↦ le_galoisSubgroup_iff hS hBS hG)
    (lowerPolar_autRel_eq T hS) (upperPolar_autRel_eq T hS)

@[simp, grind =] theorem galoisAutOrderIso_apply_coe (T : PartialOperatorGenSemigroup D)
    {S : Set D} (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (K : (T.intAut hS B)ᵒᵈ) :
    ((T.galoisAutOrderIso hS B hBS K : T.gSGr hS B) : Subgroup (Equiv.Perm S)) =
      T.galoisSubgroup hS (OrderDual.ofDual K).1 := polarOrderIso_apply ..

theorem galoisAutOrderIso_apply (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (K : (T.intAut hS B)ᵒᵈ) :
    T.galoisAutOrderIso hS B hBS K = ⟨T.galoisSubgroup hS (OrderDual.ofDual K).1,
      (mem_gSGr_iff_exists T hS hBS).mpr ⟨(OrderDual.ofDual K).1,
        ((mem_intAut_iff T hS B _).mp (OrderDual.ofDual K).2).1,
        ((mem_intAut_iff T hS B _).mp (OrderDual.ofDual K).2).2.1, rfl⟩⟩ :=
  Subtype.ext (galoisAutOrderIso_apply_coe T hS hBS K)

@[simp, grind =] theorem galoisAutOrderIso_symm_apply_coe (T : PartialOperatorGenSemigroup D)
    {S : Set D} (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (G : T.gSGr hS B) :
    ((OrderDual.ofDual ((T.galoisAutOrderIso hS B hBS).symm G) : T.intAut hS B) : Set D) =
      fixedByAut S (G.1 : Set (Equiv.Perm S)) := polarOrderIso_symm_apply ..

theorem galoisAutOrderIso_coe_eq_extentsAbove (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (K : T.intAut hS B) :
    (((T.galoisAutOrderIso hS B hBS (OrderDual.toDual K) : T.gSGr hS B) :
      Subgroup (Equiv.Perm S)) : Set (Equiv.Perm S)) =
      Subtype.val '' ((Order.extentsAboveOrderIsoIntentsOfAbove (T.autRel hS)
        (Subtype.val ⁻¹' B) (OrderDual.toDual (α := Order.extentsAbove (T.autRel hS)
          (Subtype.val ⁻¹' B)) ⟨Subtype.val ⁻¹' K.1,
            preimage_mem_extentsAbove_autRel T hS K.2⟩) :
          Order.intentsOfAbove (T.autRel hS) (Subtype.val ⁻¹' B)) :
            Set ↥(T.autSubgroup hS)) := by
  rw [galoisAutOrderIso_apply_coe, Order.extentsAboveOrderIsoIntentsOfAbove_apply_coe,
    upperPolar_autRel_eq, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
    image_preimage_sub K.2.2.1]

end GaloisCorrespondences

end UniversalAlgebra.PartialOperatorGenSemigroup
