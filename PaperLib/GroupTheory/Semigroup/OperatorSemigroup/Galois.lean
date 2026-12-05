module

public import PaperLib.GroupTheory.Semigroup.OperatorSemigroup.Defs
public import PaperLib.Order.GaloisConnection.ActionGalois
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Galois Correspondences and Topologies for Unary Operator Semigroups

Galois theory and closed-subbasis topologies for `T : Semigroup.OperatorSemigroup D` and a
`T`-space `S : Set D`: fixed sets (`fixedBy`, `fixedIn`, `fixedByAut`), Galois stabilizers
(`galoisSubmonoid`, `galoisSubgroup`), `CompleteLattice` `T.SubTSpace hS`, order isomorphisms
`galoisEndOrderIso` and `galoisAutOrderIso` (compatible with
`Order.extentsAboveOrderIsoIntentsOfAbove`), closed-subbasis topologies `topoIntEnd`, `topoIntAut`,
`topoGSMn`, `topoGSGr` with realizability criteria, and a `Fin 2` witness (standard Lean axioms).
-/

public section

namespace Semigroup.OperatorSemigroup

open scoped Topology

/-! ### 1. Fixed-Point Sets and Galois Stabilizers -/

section FixedAndGalois
variable {D : Type*}

/-- Elements of `S : Set D` fixed pointwise by every endomorphism in `H`. -/
def fixedBy (S : Set D) (H : Set (Function.End S)) : Set D :=
  {a : D | ∃ ha : a ∈ S, ∀ σ ∈ H, σ ⟨a, ha⟩ = ⟨a, ha⟩}

theorem fixedBy_def (S : Set D) (H : Set (Function.End S)) :
    fixedBy S H = {a : D | ∃ ha : a ∈ S, ∀ σ ∈ H, σ ⟨a, ha⟩ = ⟨a, ha⟩} := by rfl

@[simp, grind =] theorem mem_fixedBy_iff {S : Set D} {H : Set (Function.End S)} {a : D} :
    a ∈ fixedBy S H ↔ ∃ ha : a ∈ S, ∀ σ ∈ H, σ ⟨a, ha⟩ = ⟨a, ha⟩ := by rfl

/-- Elements of `K` fixed pointwise by `H : Set (Function.End S)`. -/
def fixedIn (S K : Set D) (H : Set (Function.End S)) : Set D := K ∩ fixedBy S H

theorem fixedIn_def (S K : Set D) (H : Set (Function.End S)) :
    fixedIn S K H = K ∩ fixedBy S H := by rfl

@[simp, grind =] theorem mem_fixedIn_iff {S K : Set D} {H : Set (Function.End S)} {a : D} :
    a ∈ fixedIn S K H ↔ a ∈ K ∧ a ∈ fixedBy S H := by rfl

/-- Elements of `S` fixed pointwise by every permutation in `H : Set (Equiv.Perm S)`. -/
def fixedByAut (S : Set D) (H : Set (Equiv.Perm S)) : Set D := fixedBy S (permToEndHom S '' H)

theorem fixedByAut_def (S : Set D) (H : Set (Equiv.Perm S)) :
    fixedByAut S H = fixedBy S (permToEndHom S '' H) := by rfl

@[simp, grind =] theorem mem_fixedByAut_iff {S : Set D} {H : Set (Equiv.Perm S)} {a : D} :
    a ∈ fixedByAut S H ↔ ∃ ha : a ∈ S, ∀ e ∈ H, e ⟨a, ha⟩ = ⟨a, ha⟩ := by simp [fixedByAut_def]

theorem fixedBy_subset (S : Set D) (H : Set (Function.End S)) : fixedBy S H ⊆ S := fun _ h ↦ h.1

theorem fixedIn_subset_left (S K : Set D) (H : Set (Function.End S)) : fixedIn S K H ⊆ K :=
  Set.inter_subset_left

theorem fixedIn_subset_right (S K : Set D) (H : Set (Function.End S)) : fixedIn S K H ⊆ S :=
  Set.inter_subset_right.trans (fixedBy_subset S H)

theorem fixedByAut_subset (S : Set D) (H : Set (Equiv.Perm S)) : fixedByAut S H ⊆ S :=
  fixedBy_subset S _

@[simp] theorem fixedBy_empty (S : Set D) : fixedBy S ∅ = S := by ext a; simp

@[simp] theorem fixedByAut_empty (S : Set D) : fixedByAut S ∅ = S := by ext a; simp

theorem fixedBy_anti (S : Set D) {H₁ H₂ : Set (Function.End S)} (h : H₁ ⊆ H₂) :
    fixedBy S H₂ ⊆ fixedBy S H₁ := fun _ ⟨ha, hx⟩ ↦ ⟨ha, fun σ hσ ↦ hx σ (h hσ)⟩

theorem fixedByAut_anti (S : Set D) {H₁ H₂ : Set (Equiv.Perm S)} (h : H₁ ⊆ H₂) :
    fixedByAut S H₂ ⊆ fixedByAut S H₁ := fixedBy_anti S (Set.image_mono h)

theorem fixedBy_iUnion (S : Set D) {ι : Sort*} (H : ι → Set (Function.End S)) :
    fixedBy S (⋃ i, H i) = S ∩ ⋂ i, fixedBy S (H i) := by
  ext a; simp only [mem_fixedBy_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun i ↦ ⟨ha, fun σ hσ ↦ h σ ⟨i, hσ⟩⟩⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, fun σ ⟨i, hσ⟩ ↦ (h i).2 σ hσ⟩⟩

theorem fixedBy_iUnion_nonempty (S : Set D) {ι : Sort*} [Nonempty ι]
    (H : ι → Set (Function.End S)) : fixedBy S (⋃ i, H i) = ⋂ i, fixedBy S (H i) := by
  rw [fixedBy_iUnion]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Set.inter_eq_right.2 ((Set.iInter_subset _ i₀).trans (fixedBy_subset S (H i₀)))

theorem fixedByAut_iUnion (S : Set D) {ι : Sort*} (H : ι → Set (Equiv.Perm S)) :
    fixedByAut S (⋃ i, H i) = S ∩ ⋂ i, fixedByAut S (H i) := by
  rw [fixedByAut_def, Set.image_iUnion, fixedBy_iUnion]; rfl

theorem fixedByAut_iUnion_nonempty (S : Set D) {ι : Sort*} [Nonempty ι]
    (H : ι → Set (Equiv.Perm S)) : fixedByAut S (⋃ i, H i) = ⋂ i, fixedByAut S (H i) := by
  rw [fixedByAut_iUnion]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Set.inter_eq_right.2 ((Set.iInter_subset _ i₀).trans (fixedByAut_subset S (H i₀)))

section FixedTSpace
variable {T : OperatorSemigroup D} {S : Set D}
theorem fixedBy_isQuasiTSpace (hS : T.IsTSpace S) {H : Set (Function.End S)}
    (hH : H ⊆ T.endSubmonoid hS) : T.IsQuasiTSpace (fixedBy S H) := by
  rw [isQuasiTSpace_iff]; rintro f hf a ⟨ha, hfix⟩
  refine ⟨hS.apply_mem ha hf, fun σ hσ ↦ Subtype.ext ?_⟩
  have hc := (mem_endSubmonoid_iff hS).1 (hH hσ) f hf ⟨a, ha⟩; rwa [hfix σ hσ] at hc

theorem fixedBy_isTSpace_of_id_mem (hS : T.IsTSpace S) {H : Set (Function.End S)}
    (hH : H ⊆ T.endSubmonoid hS) (hid : id ∈ T) : T.IsTSpace (fixedBy S H) :=
  (fixedBy_isQuasiTSpace hS hH).isTSpace_of_id_mem hid

theorem fixedBy_isTSpace_of_subset_tSpan (hS : T.IsTSpace S) {H : Set (Function.End S)}
    (hH : H ⊆ T.endSubmonoid hS) (hsub : fixedBy S H ⊆ T.tSpan (fixedBy S H)) :
    T.IsTSpace (fixedBy S H) := (fixedBy_isQuasiTSpace hS hH).isTSpace_of_subset_tSpan hsub

theorem fixedByAut_isQuasiTSpace (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)}
    (hH : H ⊆ T.autSubgroup hS) : T.IsQuasiTSpace (fixedByAut S H) :=
  fixedBy_isQuasiTSpace hS fun _ ⟨_, he, hEq⟩ ↦ hEq ▸ mem_endSubmonoid_of_mem_autSubgroup (hH he)

theorem fixedByAut_isTSpace_of_id_mem (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)}
    (hH : H ⊆ T.autSubgroup hS) (hid : id ∈ T) : T.IsTSpace (fixedByAut S H) :=
  (fixedByAut_isQuasiTSpace hS hH).isTSpace_of_id_mem hid
end FixedTSpace

/-- The Galois submonoid of `T`-endomorphisms of `S` fixing `K` pointwise. -/
def galoisSubmonoid (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (K : Set D) :
    Submonoid (Function.End S) where
  carrier := {σ | σ ∈ T.endSubmonoid hS ∧ ∀ a (ha : a ∈ S), a ∈ K → σ ⟨a, ha⟩ = ⟨a, ha⟩}
  one_mem' := ⟨(T.endSubmonoid hS).one_mem, fun _ _ _ ↦ rfl⟩
  mul_mem' {σ τ} hσ hτ := ⟨(T.endSubmonoid hS).mul_mem hσ.1 hτ.1, fun a ha haK ↦ by
    change σ (τ ⟨a, ha⟩) = ⟨a, ha⟩; rw [hτ.2 a ha haK, hσ.2 a ha haK]⟩

theorem galoisSubmonoid_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K : Set D) : (T.galoisSubmonoid hS K : Set (Function.End S)) =
      {σ | σ ∈ T.endSubmonoid hS ∧ ∀ a (ha : a ∈ S), a ∈ K → σ ⟨a, ha⟩ = ⟨a, ha⟩} := by rfl

@[simp, grind =] theorem mem_galoisSubmonoid_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} {σ : Function.End S} : σ ∈ T.galoisSubmonoid hS K ↔
      σ ∈ T.endSubmonoid hS ∧ ∀ a (ha : a ∈ S), a ∈ K → σ ⟨a, ha⟩ = ⟨a, ha⟩ := by rfl

/-- The Galois subgroup of `T`-automorphisms of `S` fixing `K` pointwise. -/
def galoisSubgroup (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (K : Set D) :
    Subgroup (Equiv.Perm S) where
  toSubmonoid := (T.galoisSubmonoid hS K).comap (permToEndHom S)
  inv_mem' {e} he := by
    rw [Submonoid.mem_carrier, Submonoid.mem_comap, mem_galoisSubmonoid_iff] at he ⊢
    have heAut : e ∈ T.autSubgroup hS := (mem_autSubgroup_iff hS).2 fun f hf a ↦ by
      simpa only [permToEndHom_apply] using (mem_endSubmonoid_iff hS).1 he.1 f hf a
    refine ⟨mem_endSubmonoid_of_mem_autSubgroup ((T.autSubgroup hS).inv_mem heAut), fun a ha hk ↦
      by rw [permToEndHom_apply]
         exact e.symm_apply_eq.mpr ((permToEndHom_apply S e ⟨a, ha⟩ ▸ he.2 a ha hk).symm)⟩

theorem galoisSubgroup_toSubmonoid (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (K : Set D) :
    (T.galoisSubgroup hS K).toSubmonoid = (T.galoisSubmonoid hS K).comap (permToEndHom S) := by rfl

@[simp, grind =] theorem mem_galoisSubgroup_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {K : Set D} {e : Equiv.Perm S} : e ∈ T.galoisSubgroup hS K ↔
      e ∈ T.autSubgroup hS ∧ ∀ a (ha : a ∈ S), a ∈ K → e ⟨a, ha⟩ = ⟨a, ha⟩ := by
  change permToEndHom S e ∈ T.galoisSubmonoid hS K ↔ _
  simp only [mem_galoisSubmonoid_iff, mem_endSubmonoid_iff, mem_autSubgroup_iff,
    permToEndHom_apply]

theorem galoisSubmonoid_le_endSubmonoid (T : OperatorSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) : T.galoisSubmonoid hS K ≤ T.endSubmonoid hS := fun _ h ↦ h.1

theorem galoisSubgroup_le_autSubgroup (T : OperatorSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (K : Set D) : T.galoisSubgroup hS K ≤ T.autSubgroup hS :=
  fun _ he ↦ ((mem_galoisSubgroup_iff hS).1 he).1

@[simp] theorem galoisSubmonoid_empty (T : OperatorSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) : T.galoisSubmonoid hS ∅ = T.endSubmonoid hS := by ext σ; simp

@[simp] theorem galoisSubgroup_empty (T : OperatorSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) : T.galoisSubgroup hS ∅ = T.autSubgroup hS := by ext e; simp

section GaloisProps
variable {T : OperatorSemigroup D} {S : Set D}
theorem subset_fixedBy_galoisSubmonoid (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) :
    K ⊆ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) :=
  fun a ha ↦ ⟨hKS ha, fun _ hσ ↦ hσ.2 a (hKS ha) ha⟩

theorem subset_fixedByAut_galoisSubgroup (hS : T.IsTSpace S) {K : Set D} (hKS : K ⊆ S) :
    K ⊆ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) :=
  fun _ ha ↦ mem_fixedByAut_iff.2 ⟨hKS ha, fun _ he ↦ ((mem_galoisSubgroup_iff hS).1 he).2 _ _ ha⟩

theorem subset_galoisSubmonoid_fixedBy (hS : T.IsTSpace S) {H : Set (Function.End S)}
    (hH : H ⊆ T.endSubmonoid hS) :
    H ⊆ (T.galoisSubmonoid hS (fixedBy S H) : Set (Function.End S)) :=
  fun σ hσ ↦ ⟨hH hσ, fun _ _ ⟨_, hfix⟩ ↦ hfix σ hσ⟩

theorem subset_galoisSubgroup_fixedByAut (hS : T.IsTSpace S) {H : Set (Equiv.Perm S)}
    (hH : H ⊆ T.autSubgroup hS) :
    H ⊆ (T.galoisSubgroup hS (fixedByAut S H) : Set (Equiv.Perm S)) := fun e he ↦
  (mem_galoisSubgroup_iff hS).2 ⟨hH he, fun _ _ hfix ↦ (mem_fixedByAut_iff.1 hfix).2 e he⟩

theorem galoisSubmonoid_anti (hS : T.IsTSpace S) {K₁ K₂ : Set D} (h : K₁ ⊆ K₂) :
    T.galoisSubmonoid hS K₂ ≤ T.galoisSubmonoid hS K₁ :=
  fun _ hσ ↦ ⟨hσ.1, fun a ha ha₁ ↦ hσ.2 a ha (h ha₁)⟩

theorem galoisSubgroup_anti (hS : T.IsTSpace S) {K₁ K₂ : Set D} (h : K₁ ⊆ K₂) :
    T.galoisSubgroup hS K₂ ≤ T.galoisSubgroup hS K₁ := by
  intro e he; rw [mem_galoisSubgroup_iff] at he ⊢; exact ⟨he.1, fun a ha ha₁ ↦ he.2 a ha (h ha₁)⟩

theorem galoisSubmonoid_iUnion (hS : T.IsTSpace S) {ι : Sort*} (K : ι → Set D) :
    T.galoisSubmonoid hS (⋃ i, K i) = T.endSubmonoid hS ⊓ ⨅ i, T.galoisSubmonoid hS (K i) := by
  ext σ; simp only [mem_galoisSubmonoid_iff, Set.mem_iUnion, Submonoid.mem_inf, Submonoid.mem_iInf]
  exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, fun i ↦ ⟨hσ, fun a ha hk ↦ h a ha ⟨i, hk⟩⟩⟩,
    fun ⟨hσ, h⟩ ↦ ⟨hσ, fun a ha ⟨i, hk⟩ ↦ (h i).2 a ha hk⟩⟩

theorem galoisSubmonoid_iUnion_nonempty (hS : T.IsTSpace S) {ι : Sort*} [Nonempty ι]
    (K : ι → Set D) : T.galoisSubmonoid hS (⋃ i, K i) = ⨅ i, T.galoisSubmonoid hS (K i) := by
  rw [galoisSubmonoid_iUnion]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact inf_eq_right.2 ((iInf_le _ i₀).trans (T.galoisSubmonoid_le_endSubmonoid hS (K i₀)))

theorem iInter_coe_galoisSubmonoid (hS : T.IsTSpace S) {ι : Sort*} [Nonempty ι] (K : ι → Set D) :
    (⋂ i, (T.galoisSubmonoid hS (K i) : Set (Function.End S))) =
      T.galoisSubmonoid hS (⋃ i, K i) := by rw [galoisSubmonoid_iUnion_nonempty, Submonoid.coe_iInf]

theorem iInf_galoisSubmonoid (hS : T.IsTSpace S) {ι : Sort*} (K : ι → Set D) :
    (T.galoisSubmonoid hS (⋃ i, K i)).comap (T.endSubmonoid hS).subtype =
      ⨅ i, (T.galoisSubmonoid hS (K i)).comap (T.endSubmonoid hS).subtype := by
  ext σ; simp only [Submonoid.mem_comap, Submonoid.coe_subtype, mem_galoisSubmonoid_iff,
    Set.mem_iUnion, Submonoid.mem_iInf]
  exact ⟨fun ⟨_, h⟩ i ↦ ⟨σ.2, fun a ha hk ↦ h a ha ⟨i, hk⟩⟩,
    fun h ↦ ⟨σ.2, fun a ha ⟨i, hk⟩ ↦ (h i).2 a ha hk⟩⟩

theorem galoisSubgroup_iUnion (hS : T.IsTSpace S) {ι : Sort*} (K : ι → Set D) :
    T.galoisSubgroup hS (⋃ i, K i) = T.autSubgroup hS ⊓ ⨅ i, T.galoisSubgroup hS (K i) := by
  ext e; simp only [mem_galoisSubgroup_iff, Set.mem_iUnion, Subgroup.mem_inf, Subgroup.mem_iInf]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun i ↦ ⟨he, fun a ha hk ↦ h a ha ⟨i, hk⟩⟩⟩,
    fun ⟨he, h⟩ ↦ ⟨he, fun a ha ⟨i, hk⟩ ↦ (h i).2 a ha hk⟩⟩

theorem galoisSubgroup_iUnion_nonempty (hS : T.IsTSpace S) {ι : Sort*} [Nonempty ι]
    (K : ι → Set D) : T.galoisSubgroup hS (⋃ i, K i) = ⨅ i, T.galoisSubgroup hS (K i) := by
  rw [galoisSubgroup_iUnion]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact inf_eq_right.2 ((iInf_le _ i₀).trans (T.galoisSubgroup_le_autSubgroup hS (K i₀)))

theorem iInter_coe_galoisSubgroup (hS : T.IsTSpace S) {ι : Sort*} [Nonempty ι] (K : ι → Set D) :
    (⋂ i, (T.galoisSubgroup hS (K i) : Set (Equiv.Perm S))) =
      T.galoisSubgroup hS (⋃ i, K i) := by rw [galoisSubgroup_iUnion_nonempty, Subgroup.coe_iInf]

theorem iInf_galoisSubgroup (hS : T.IsTSpace S) {ι : Sort*} (K : ι → Set D) :
    (T.galoisSubgroup hS (⋃ i, K i)).comap (T.autSubgroup hS).subtype =
      ⨅ i, (T.galoisSubgroup hS (K i)).comap (T.autSubgroup hS).subtype := by
  ext e; simp only [Subgroup.mem_comap, Subgroup.coe_subtype, mem_galoisSubgroup_iff,
    Set.mem_iUnion, Subgroup.mem_iInf]
  exact ⟨fun ⟨_, h⟩ i ↦ ⟨e.2, fun a ha hk ↦ h a ha ⟨i, hk⟩⟩,
    fun h ↦ ⟨e.2, fun a ha ⟨i, hk⟩ ↦ (h i).2 a ha hk⟩⟩

theorem closure_le_endSubmonoid (hS : T.IsTSpace S) {X : Set (Function.End S)}
    (hX : X ⊆ T.endSubmonoid hS) : Submonoid.closure X ≤ T.endSubmonoid hS :=
  Submonoid.closure_le.2 hX

theorem closure_le_autSubgroup (hS : T.IsTSpace S) {X : Set (Equiv.Perm S)}
    (hX : X ⊆ T.autSubgroup hS) : Subgroup.closure X ≤ T.autSubgroup hS :=
  (Subgroup.closure_le (T.autSubgroup hS)).2 hX
end GaloisProps

theorem fixedBy_closure (S : Set D) (X : Set (Function.End S)) :
    fixedBy S (Submonoid.closure X : Set (Function.End S)) = fixedBy S X := by
  refine Set.Subset.antisymm (fixedBy_anti S Submonoid.subset_closure) ?_
  rintro a ⟨ha, hfix⟩; refine ⟨ha, fun σ hσ ↦ ?_⟩
  induction hσ using Submonoid.closure_induction with
  | mem x hx => exact hfix x hx
  | one => rfl
  | mul x y _ _ ihx ihy => change x (y ⟨a, ha⟩) = ⟨a, ha⟩; rw [ihy, ihx]

private lemma subgroup_closure_toSubmonoid_of_inv {G : Type*} [Group G] {X : Set G}
    (hinv : ∀ g ∈ X, g⁻¹ ∈ X) : (Subgroup.closure X).toSubmonoid = Submonoid.closure X := by
  let H : Subgroup G :=
    { toSubmonoid := Submonoid.closure X
      inv_mem' := fun {x} hx ↦ by
        change x ∈ Submonoid.closure X at hx
        induction hx using Submonoid.closure_induction with
        | mem y hy => exact Submonoid.subset_closure (hinv y hy)
        | one => simp
        | mul y z _ _ ihy ihz => rw [mul_inv_rev]; exact (Submonoid.closure X).mul_mem ihz ihy }
  exact le_antisymm ((Subgroup.closure_le H).2 fun _ hx ↦ Submonoid.subset_closure hx)
    (Submonoid.closure_le.2 fun _ hx ↦ Subgroup.subset_closure hx)

theorem image_permToEndHom_subgroup_closure (S : Type*) {X : Set (Equiv.Perm S)}
    (hinv : ∀ e ∈ X, e⁻¹ ∈ X) : permToEndHom S '' (Subgroup.closure X : Set (Equiv.Perm S)) =
      (Submonoid.closure (permToEndHom S '' X) : Set (Function.End S)) := by
  have hEq : (Subgroup.closure X : Set (Equiv.Perm S)) = Submonoid.closure X :=
    congrArg SetLike.coe (subgroup_closure_toSubmonoid_of_inv hinv)
  rw [hEq, ← SetLike.coe_set_eq.2 (MonoidHom.map_mclosure (permToEndHom S) X)]; rfl

theorem fixedByAut_closure (S : Set D) (X : Set (Equiv.Perm S)) :
    fixedByAut S (Subgroup.closure X : Set (Equiv.Perm S)) = fixedByAut S X := by
  refine Set.Subset.antisymm (fixedByAut_anti S Subgroup.subset_closure) ?_
  rintro a ha; obtain ⟨ha, hfix⟩ := mem_fixedByAut_iff.1 ha
  refine mem_fixedByAut_iff.2 ⟨ha, fun e he ↦ ?_⟩
  induction he using Subgroup.closure_induction with
  | mem x hx => exact hfix x hx
  | one => rfl
  | mul x y _ _ ihx ihy => change x (y ⟨a, ha⟩) = ⟨a, ha⟩; rw [ihy, ihx]
  | inv x _ ih => exact x.symm_apply_eq.mpr ih.symm

end FixedAndGalois

/-! ### 2. Lattices of Quasi-T-Subspaces and Stabilizers -/

section Lattices
variable {D : Type*}

/-- Quasi-`T`-subspaces contained in a quasi-`T`-space `S`. -/
structure SubTSpace (T : OperatorSemigroup D) {S : Set D} (hS : T.IsQuasiTSpace S) where
  /-- The underlying subset of `D`. -/
  carrier : Set D
  /-- Quasi-`T`-space invariance of the carrier. -/
  isQuasiTSpace' : T.IsQuasiTSpace carrier
  /-- Containment in `S`. -/
  subset' : carrier ⊆ S

namespace SubTSpace
variable {T : OperatorSemigroup D} {S : Set D} {hS : T.IsQuasiTSpace S}

instance instSetLike : SetLike (T.SubTSpace hS) D where
  coe := SubTSpace.carrier; coe_injective := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by congr!

instance instPartialOrder : PartialOrder (T.SubTSpace hS) := .ofSetLike (T.SubTSpace hS)

@[simp] theorem mem_carrier {K : T.SubTSpace hS} {a : D} : a ∈ K.carrier ↔ a ∈ K := by rfl

theorem coe_carrier (K : T.SubTSpace hS) : (K : Set D) = K.carrier := by rfl

@[simp] theorem mem_mk {s : Set D} {hq hs} {a : D} :
    a ∈ (mk s hq hs : T.SubTSpace hS) ↔ a ∈ s := by rfl

@[simp, norm_cast] theorem coe_mk {s : Set D} {hq hs} :
    ((mk s hq hs : T.SubTSpace hS) : Set D) = s := by rfl

@[ext] theorem ext {K₁ K₂ : T.SubTSpace hS} (h : ∀ a, a ∈ K₁ ↔ a ∈ K₂) : K₁ = K₂ := SetLike.ext h

theorem ext' {K₁ K₂ : T.SubTSpace hS} (h : (K₁ : Set D) = K₂) : K₁ = K₂ := SetLike.ext' h

theorem le_def {K₁ K₂ : T.SubTSpace hS} : K₁ ≤ K₂ ↔ (K₁ : Set D) ⊆ K₂ :=
  SetLike.coe_subset_coe.symm

theorem isQuasiTSpace (K : T.SubTSpace hS) : T.IsQuasiTSpace (K : Set D) := K.isQuasiTSpace'

theorem subset (K : T.SubTSpace hS) : (K : Set D) ⊆ S := K.subset'

theorem isQuasiTSpace_inter {A B : Set D} (hA : T.IsQuasiTSpace A) (hB : T.IsQuasiTSpace B) :
    T.IsQuasiTSpace (A ∩ B) :=
  isQuasiTSpace_iff.2 fun _ hf _ ha ↦ ⟨hA.apply_mem ha.1 hf, hB.apply_mem ha.2 hf⟩

instance instCompleteLattice : CompleteLattice (T.SubTSpace hS) where
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ext' (Set.Subset.antisymm h₁ h₂)
  inf K₁ K₂ := ⟨K₁ ∩ K₂, isQuasiTSpace_inter K₁.isQuasiTSpace K₂.isQuasiTSpace,
    Set.inter_subset_left.trans K₁.subset⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sup K₁ K₂ := ⟨K₁ ∪ K₂, T.isQuasiTSpace_union K₁.isQuasiTSpace K₂.isQuasiTSpace,
    Set.union_subset K₁.subset K₂.subset⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  bot := ⟨∅, T.isQuasiTSpace_empty, Set.empty_subset S⟩
  bot_le _ := Set.empty_subset _
  top := ⟨S, hS, Set.Subset.rfl⟩
  le_top K := K.subset
  sSup 𝒞 := ⟨⋃ K ∈ 𝒞, (K : Set D),
    T.isQuasiTSpace_iUnion fun K ↦ T.isQuasiTSpace_iUnion fun _ ↦ K.isQuasiTSpace,
    Set.iUnion₂_subset fun K _ ↦ K.subset⟩
  isLUB_sSup _ := ⟨fun _ hK ↦ Set.subset_biUnion_of_mem hK, fun _ h ↦ Set.iUnion₂_subset h⟩
  sInf 𝒞 := ⟨S ∩ ⋂ K ∈ 𝒞, (K : Set D), isQuasiTSpace_inter hS
    (T.isQuasiTSpace_iInter fun K ↦ T.isQuasiTSpace_iInter fun _ ↦ K.isQuasiTSpace),
    Set.inter_subset_left⟩
  isGLB_sInf _ := ⟨fun _ hK ↦ Set.inter_subset_right.trans (Set.biInter_subset_of_mem hK),
    fun K h ↦ Set.subset_inter K.subset (Set.subset_iInter₂ h)⟩

@[simp, grind =] theorem coe_inf (K₁ K₂ : T.SubTSpace hS) :
    ((K₁ ⊓ K₂ : T.SubTSpace hS) : Set D) = (K₁ : Set D) ∩ K₂ := by rfl

@[simp, grind =] theorem coe_sup (K₁ K₂ : T.SubTSpace hS) :
    ((K₁ ⊔ K₂ : T.SubTSpace hS) : Set D) = (K₁ : Set D) ∪ K₂ := by rfl

@[simp, grind =] theorem coe_bot (T : OperatorSemigroup D) {S : Set D}
    (hS : T.IsQuasiTSpace S) : ((⊥ : T.SubTSpace hS) : Set D) = ∅ := by rfl

@[simp, grind =] theorem coe_top (T : OperatorSemigroup D) {S : Set D}
    (hS : T.IsQuasiTSpace S) : ((⊤ : T.SubTSpace hS) : Set D) = S := by rfl

@[simp, grind =] theorem coe_sSup (𝒞 : Set (T.SubTSpace hS)) :
    ((sSup 𝒞 : T.SubTSpace hS) : Set D) = ⋃ K ∈ 𝒞, (K : Set D) := by rfl

@[simp, grind =] theorem coe_sInf (𝒞 : Set (T.SubTSpace hS)) :
    ((sInf 𝒞 : T.SubTSpace hS) : Set D) = S ∩ ⋂ K ∈ 𝒞, (K : Set D) := by rfl

theorem coe_iSup {ι : Sort*} (K : ι → T.SubTSpace hS) :
    ((⨆ i, K i : T.SubTSpace hS) : Set D) = ⋃ i, (K i : Set D) := by
  rw [iSup, coe_sSup, Set.biUnion_range]

theorem coe_iInf {ι : Sort*} (K : ι → T.SubTSpace hS) :
    ((⨅ i, K i : T.SubTSpace hS) : Set D) = S ∩ ⋂ i, (K i : Set D) := by
  rw [iInf, coe_sInf, Set.biInter_range]

theorem coe_iInf_nonempty {ι : Sort*} [Nonempty ι] (K : ι → T.SubTSpace hS) :
    ((⨅ i, K i : T.SubTSpace hS) : Set D) = ⋂ i, (K i : Set D) := by
  rw [coe_iInf]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Set.inter_eq_right.2 ((Set.iInter_subset _ i₀).trans (K i₀).subset)
end SubTSpace

section SubLatticeAPI
variable {T : OperatorSemigroup D} {S : Set D}
theorem endSubmonoid_iInf_map (hS : T.IsTSpace S) {ι : Sort*} [Nonempty ι]
    (M : ι → Submonoid ↥(T.endSubmonoid hS)) :
    (⨅ i, M i).map (T.endSubmonoid hS).subtype = ⨅ i, (M i).map (T.endSubmonoid hS).subtype := by
  ext σ; simp only [Submonoid.mem_map, Submonoid.mem_iInf, Submonoid.coe_subtype]
  refine ⟨fun ⟨τ, hτ, hEq⟩ i ↦ ⟨τ, hτ i, hEq⟩, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rcases h i₀ with ⟨τ, _, rfl⟩
  exact ⟨τ, fun i ↦ by rcases h i with ⟨_, hτ', hEq⟩; exact Subtype.ext hEq ▸ hτ', rfl⟩

theorem autSubgroup_iInf_map (hS : T.IsTSpace S) {ι : Sort*} [Nonempty ι]
    (H : ι → Subgroup ↥(T.autSubgroup hS)) :
    (⨅ i, H i).map (T.autSubgroup hS).subtype = ⨅ i, (H i).map (T.autSubgroup hS).subtype := by
  ext e; simp only [Subgroup.mem_map, Subgroup.mem_iInf, Subgroup.coe_subtype]
  refine ⟨fun ⟨g, hg, hEq⟩ i ↦ ⟨g, hg i, hEq⟩, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rcases h i₀ with ⟨g, _, rfl⟩
  exact ⟨g, fun i ↦ by rcases h i with ⟨_, hg', hEq⟩; exact Subtype.ext hEq ▸ hg', rfl⟩

theorem autSubgroup_iSup_toSubmonoid (hS : T.IsTSpace S) {ι : Sort*}
    (H : ι → Subgroup ↥(T.autSubgroup hS)) : (⨆ i, H i).toSubmonoid = ⨆ i, (H i).toSubmonoid := by
  rw [Subgroup.iSup_eq_closure, Submonoid.iSup_eq_closure]
  refine subgroup_closure_toSubmonoid_of_inv fun g hg ↦ ?_
  rw [Set.mem_iUnion] at hg ⊢; rcases hg with ⟨i, hi⟩; exact ⟨i, (H i).inv_mem hi⟩

theorem autSubgroup_sup_toSubmonoid (hS : T.IsTSpace S) (H₁ H₂ : Subgroup ↥(T.autSubgroup hS)) :
    (H₁ ⊔ H₂).toSubmonoid = H₁.toSubmonoid ⊔ H₂.toSubmonoid := by
  simpa [iSup_bool_eq] using autSubgroup_iSup_toSubmonoid hS (Bool.rec H₂ H₁)
end SubLatticeAPI

end Lattices

/-! ### 3. Galois Correspondences and Order Isomorphisms -/

section Correspondences
variable {D : Type*}

/-- Intermediate subsets of `S` containing `B` fixed by their Galois submonoid. -/
def intEnd (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) : Set (Set D) :=
  {K | B ⊆ K ∧ K ⊆ S ∧ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) = K}

/-- Intermediate subsets of `S` containing `B` fixed by their Galois subgroup. -/
def intAut (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) : Set (Set D) :=
  {K | B ⊆ K ∧ K ⊆ S ∧ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = K}

/-- Galois-closed submonoids of `T.endSubmonoid hS` fixing `B` pointwise. -/
def gSMn (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Submonoid (Function.End S)) :=
  {M | M ≤ T.endSubmonoid hS ∧ B ⊆ fixedBy S M ∧ T.galoisSubmonoid hS (fixedBy S M) = M}

/-- Galois-closed subgroups of `T.autSubgroup hS` fixing `B` pointwise. -/
def gSGr (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Subgroup (Equiv.Perm S)) :=
  {G | G ≤ T.autSubgroup hS ∧ B ⊆ fixedByAut S G ∧ T.galoisSubgroup hS (fixedByAut S G) = G}

theorem intEnd_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.intEnd hS B =
      {K | B ⊆ K ∧ K ⊆ S ∧ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) = K} :=
  by rfl

theorem intAut_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.intAut hS B =
      {K | B ⊆ K ∧ K ⊆ S ∧ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = K} :=
  by rfl

theorem gSMn_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.gSMn hS B =
      {M | M ≤ T.endSubmonoid hS ∧ B ⊆ fixedBy S M ∧ T.galoisSubmonoid hS (fixedBy S M) = M} :=
  by rfl

theorem gSGr_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.gSGr hS B =
      {G | G ≤ T.autSubgroup hS ∧ B ⊆ fixedByAut S G ∧ T.galoisSubgroup hS (fixedByAut S G) = G} :=
  by rfl

section CorrProps
variable {T : OperatorSemigroup D} {S : Set D}
@[simp, grind =] theorem mem_intEnd_iff (hS : T.IsTSpace S) {B K : Set D} : K ∈ T.intEnd hS B ↔
    B ⊆ K ∧ K ⊆ S ∧ fixedBy S (T.galoisSubmonoid hS K : Set (Function.End S)) = K := by rfl

@[simp, grind =] theorem mem_intAut_iff (hS : T.IsTSpace S) {B K : Set D} : K ∈ T.intAut hS B ↔
    B ⊆ K ∧ K ⊆ S ∧ fixedByAut S (T.galoisSubgroup hS K : Set (Equiv.Perm S)) = K := by rfl

@[simp, grind =] theorem mem_gSMn_iff (hS : T.IsTSpace S) {B : Set D}
    {M : Submonoid (Function.End S)} : M ∈ T.gSMn hS B ↔
      M ≤ T.endSubmonoid hS ∧ B ⊆ fixedBy S M ∧ T.galoisSubmonoid hS (fixedBy S M) = M := by rfl

@[simp, grind =] theorem mem_gSGr_iff (hS : T.IsTSpace S) {B : Set D}
    {G : Subgroup (Equiv.Perm S)} : G ∈ T.gSGr hS B ↔
      G ≤ T.autSubgroup hS ∧ B ⊆ fixedByAut S G ∧ T.galoisSubgroup hS (fixedByAut S G) = G := by rfl

theorem mem_intEnd_iff_exists (hS : T.IsTSpace S) {B K : Set D} : K ∈ T.intEnd hS B ↔
    ∃ M : Submonoid (Function.End S), M ≤ T.endSubmonoid hS ∧ B ⊆ K ∧ fixedBy S M = K :=
  ⟨fun ⟨hBK, _, h⟩ ↦ ⟨T.galoisSubmonoid hS K, T.galoisSubmonoid_le_endSubmonoid hS K, hBK, h⟩,
   by rintro ⟨_, hM, hBK, rfl⟩
      exact ⟨hBK, fixedBy_subset S _, Set.Subset.antisymm
        (fixedBy_anti S (subset_galoisSubmonoid_fixedBy hS hM))
        (subset_fixedBy_galoisSubmonoid hS (fixedBy_subset S _))⟩⟩

theorem mem_intAut_iff_exists (hS : T.IsTSpace S) {B K : Set D} : K ∈ T.intAut hS B ↔
    ∃ G : Subgroup (Equiv.Perm S), G ≤ T.autSubgroup hS ∧ B ⊆ K ∧ fixedByAut S G = K :=
  ⟨fun ⟨hBK, _, h⟩ ↦ ⟨T.galoisSubgroup hS K, T.galoisSubgroup_le_autSubgroup hS K, hBK, h⟩,
   by rintro ⟨_, hG, hBK, rfl⟩
      exact ⟨hBK, fixedByAut_subset S _, Set.Subset.antisymm
        (fixedByAut_anti S (subset_galoisSubgroup_fixedByAut hS hG))
        (subset_fixedByAut_galoisSubgroup hS (fixedByAut_subset S _))⟩⟩

theorem mem_gSMn_iff_exists (hS : T.IsTSpace S) {B : Set D} {M : Submonoid (Function.End S)} :
    M ∈ T.gSMn hS B ↔ ∃ K : Set D, B ⊆ K ∧ K ⊆ S ∧ T.galoisSubmonoid hS K = M :=
  ⟨fun ⟨_, hBM, hEq⟩ ↦ ⟨fixedBy S M, hBM, fixedBy_subset S _, hEq⟩,
   by rintro ⟨K, hBK, hKS, rfl⟩
      exact ⟨T.galoisSubmonoid_le_endSubmonoid hS K,
        hBK.trans (subset_fixedBy_galoisSubmonoid hS hKS),
        le_antisymm (T.galoisSubmonoid_anti hS (subset_fixedBy_galoisSubmonoid hS hKS))
          (subset_galoisSubmonoid_fixedBy hS (T.galoisSubmonoid_le_endSubmonoid hS K))⟩⟩

theorem mem_gSGr_iff_exists (hS : T.IsTSpace S) {B : Set D} {G : Subgroup (Equiv.Perm S)} :
    G ∈ T.gSGr hS B ↔ ∃ K : Set D, B ⊆ K ∧ K ⊆ S ∧ T.galoisSubgroup hS K = G :=
  ⟨fun ⟨_, hBG, hEq⟩ ↦ ⟨fixedByAut S G, hBG, fixedByAut_subset S _, hEq⟩,
   by rintro ⟨K, hBK, hKS, rfl⟩
      exact ⟨T.galoisSubgroup_le_autSubgroup hS K,
        hBK.trans (subset_fixedByAut_galoisSubgroup hS hKS),
        le_antisymm (T.galoisSubgroup_anti hS (subset_fixedByAut_galoisSubgroup hS hKS))
          (subset_galoisSubgroup_fixedByAut hS (T.galoisSubgroup_le_autSubgroup hS K))⟩⟩

theorem self_mem_intEnd (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) : S ∈ T.intEnd hS B :=
  ⟨hB, Set.Subset.rfl, Set.Subset.antisymm (fixedBy_subset S _)
    (subset_fixedBy_galoisSubmonoid hS Set.Subset.rfl)⟩

theorem self_mem_intAut (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) : S ∈ T.intAut hS B :=
  ⟨hB, Set.Subset.rfl, Set.Subset.antisymm (fixedByAut_subset S _)
    (subset_fixedByAut_galoisSubgroup hS Set.Subset.rfl)⟩

theorem sInter_mem_intEnd (hS : T.IsTSpace S) {B : Set D} {𝒞 : Set (Set D)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ K ∈ 𝒞, K ∈ T.intEnd hS B) : ⋂₀ 𝒞 ∈ T.intEnd hS B := by
  rcases hne with ⟨K₀, hK₀⟩
  have hsub : ⋂₀ 𝒞 ⊆ S := (Set.sInter_subset_of_mem hK₀).trans (h𝒞 K₀ hK₀).2.1
  refine ⟨Set.subset_sInter fun K hK ↦ (h𝒞 K hK).1, hsub, Set.Subset.antisymm (fun a ha K hK ↦ ?_)
    (subset_fixedBy_galoisSubmonoid hS hsub)⟩
  have h := fixedBy_anti S (T.galoisSubmonoid_anti hS (Set.sInter_subset_of_mem hK)) ha
  rwa [(h𝒞 K hK).2.2] at h

theorem iInter_mem_intEnd (hS : T.IsTSpace S) {B : Set D} {ι : Sort*} [Nonempty ι]
    {K : ι → Set D} (hK : ∀ i, K i ∈ T.intEnd hS B) : (⋂ i, K i) ∈ T.intEnd hS B := by
  rw [← Set.sInter_range]; exact sInter_mem_intEnd hS (Set.range_nonempty K)
    (Set.forall_mem_range.2 hK)

theorem sInter_mem_intAut (hS : T.IsTSpace S) {B : Set D} {𝒞 : Set (Set D)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ K ∈ 𝒞, K ∈ T.intAut hS B) : ⋂₀ 𝒞 ∈ T.intAut hS B := by
  rcases hne with ⟨K₀, hK₀⟩
  have hsub : ⋂₀ 𝒞 ⊆ S := (Set.sInter_subset_of_mem hK₀).trans (h𝒞 K₀ hK₀).2.1
  refine ⟨Set.subset_sInter fun K hK ↦ (h𝒞 K hK).1, hsub, Set.Subset.antisymm (fun a ha K hK ↦ ?_)
    (subset_fixedByAut_galoisSubgroup hS hsub)⟩
  have h := fixedByAut_anti S (T.galoisSubgroup_anti hS (Set.sInter_subset_of_mem hK)) ha
  rwa [(h𝒞 K hK).2.2] at h

theorem iInter_mem_intAut (hS : T.IsTSpace S) {B : Set D} {ι : Sort*} [Nonempty ι]
    {K : ι → Set D} (hK : ∀ i, K i ∈ T.intAut hS B) : (⋂ i, K i) ∈ T.intAut hS B := by
  rw [← Set.sInter_range]; exact sInter_mem_intAut hS (Set.range_nonempty K)
    (Set.forall_mem_range.2 hK)

theorem galoisSubmonoid_mem_gSMn (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    T.galoisSubmonoid hS B ∈ T.gSMn hS B :=
  (mem_gSMn_iff_exists hS).2 ⟨B, Set.Subset.rfl, hB, rfl⟩

theorem le_galoisSubmonoid_of_mem_gSMn (hS : T.IsTSpace S) {B : Set D}
    {M : Submonoid (Function.End S)} (hM : M ∈ T.gSMn hS B) : M ≤ T.galoisSubmonoid hS B := by
  rw [← hM.2.2]; exact T.galoisSubmonoid_anti hS hM.2.1

theorem sInf_mem_gSMn (hS : T.IsTSpace S) {B : Set D} {𝒞 : Set (Submonoid (Function.End S))}
    (hne : 𝒞.Nonempty) (h𝒞 : ∀ M ∈ 𝒞, M ∈ T.gSMn hS B) : sInf 𝒞 ∈ T.gSMn hS B := by
  rcases hne with ⟨M₀, hM₀⟩
  have hle : sInf 𝒞 ≤ T.endSubmonoid hS := (_root_.sInf_le hM₀).trans (h𝒞 M₀ hM₀).1
  refine ⟨hle,
    (h𝒞 M₀ hM₀).2.1.trans (fixedBy_anti S (SetLike.coe_subset_coe.2 (_root_.sInf_le hM₀))),
    le_antisymm (le_sInf fun M hM ↦ ?_) (subset_galoisSubmonoid_fixedBy hS hle)⟩
  have h := T.galoisSubmonoid_anti hS
    (fixedBy_anti S (SetLike.coe_subset_coe.2 (_root_.sInf_le hM)))
  rwa [(h𝒞 M hM).2.2] at h

theorem iInf_mem_gSMn (hS : T.IsTSpace S) {B : Set D} {ι : Sort*} [Nonempty ι]
    {M : ι → Submonoid (Function.End S)} (hM : ∀ i, M i ∈ T.gSMn hS B) :
    (⨅ i, M i) ∈ T.gSMn hS B := by
  rw [iInf]; exact sInf_mem_gSMn hS (Set.range_nonempty M) (Set.forall_mem_range.2 hM)

theorem galoisSubgroup_mem_gSGr (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    T.galoisSubgroup hS B ∈ T.gSGr hS B :=
  (mem_gSGr_iff_exists hS).2 ⟨B, Set.Subset.rfl, hB, rfl⟩

theorem le_galoisSubgroup_of_mem_gSGr (hS : T.IsTSpace S) {B : Set D}
    {G : Subgroup (Equiv.Perm S)} (hG : G ∈ T.gSGr hS B) : G ≤ T.galoisSubgroup hS B := by
  rw [← hG.2.2]; exact T.galoisSubgroup_anti hS hG.2.1

theorem sInf_mem_gSGr (hS : T.IsTSpace S) {B : Set D} {𝒞 : Set (Subgroup (Equiv.Perm S))}
    (hne : 𝒞.Nonempty) (h𝒞 : ∀ G ∈ 𝒞, G ∈ T.gSGr hS B) : sInf 𝒞 ∈ T.gSGr hS B := by
  rcases hne with ⟨G₀, hG₀⟩
  have hle : sInf 𝒞 ≤ T.autSubgroup hS := (_root_.sInf_le hG₀).trans (h𝒞 G₀ hG₀).1
  refine ⟨hle,
    (h𝒞 G₀ hG₀).2.1.trans (fixedByAut_anti S (SetLike.coe_subset_coe.2 (_root_.sInf_le hG₀))),
    le_antisymm (le_sInf fun G hG ↦ ?_) (subset_galoisSubgroup_fixedByAut hS hle)⟩
  have h := T.galoisSubgroup_anti hS
    (fixedByAut_anti S (SetLike.coe_subset_coe.2 (_root_.sInf_le hG)))
  rwa [(h𝒞 G hG).2.2] at h

theorem iInf_mem_gSGr (hS : T.IsTSpace S) {B : Set D} {ι : Sort*} [Nonempty ι]
    {G : ι → Subgroup (Equiv.Perm S)} (hG : ∀ i, G i ∈ T.gSGr hS B) :
    (⨅ i, G i) ∈ T.gSGr hS B := by
  rw [iInf]; exact sInf_mem_gSGr hS (Set.range_nonempty G) (Set.forall_mem_range.2 hG)
end CorrProps

/-- Order isomorphism between `(T.intEnd hS B)ᵒᵈ` and `T.gSMn hS B`. -/
def galoisEndOrderIso (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    (T.intEnd hS B)ᵒᵈ ≃o T.gSMn hS B where
  toFun K := ⟨T.galoisSubmonoid hS (OrderDual.ofDual K).1, (mem_gSMn_iff_exists hS (B := B)).2
    ⟨(OrderDual.ofDual K).1, (OrderDual.ofDual K).2.1, (OrderDual.ofDual K).2.2.1, rfl⟩⟩
  invFun M := OrderDual.toDual ⟨fixedBy S (M.1 : Set (Function.End S)),
    (mem_intEnd_iff_exists hS).2 ⟨M.1, M.2.1, M.2.2.1, rfl⟩⟩
  left_inv K := OrderDual.ofDual.injective (Subtype.ext (OrderDual.ofDual K).2.2.2)
  right_inv M := Subtype.ext M.2.2.2
  map_rel_iff' {K₁ K₂} := by
    change T.galoisSubmonoid hS (OrderDual.ofDual K₁).1 ≤
      T.galoisSubmonoid hS (OrderDual.ofDual K₂).1 ↔
      (OrderDual.ofDual K₂).1 ⊆ (OrderDual.ofDual K₁).1
    refine ⟨fun h ↦ ?_, fun h ↦ T.galoisSubmonoid_anti hS h⟩
    have hfix := fixedBy_anti S (SetLike.coe_subset_coe.2 h)
    rwa [(OrderDual.ofDual K₁).2.2.2, (OrderDual.ofDual K₂).2.2.2] at hfix

/-- Order isomorphism between `(T.intAut hS B)ᵒᵈ` and `T.gSGr hS B`. -/
def galoisAutOrderIso (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    (T.intAut hS B)ᵒᵈ ≃o T.gSGr hS B where
  toFun K := ⟨T.galoisSubgroup hS (OrderDual.ofDual K).1, (mem_gSGr_iff_exists hS (B := B)).2
    ⟨(OrderDual.ofDual K).1, (OrderDual.ofDual K).2.1, (OrderDual.ofDual K).2.2.1, rfl⟩⟩
  invFun G := OrderDual.toDual ⟨fixedByAut S (G.1 : Set (Equiv.Perm S)),
    (mem_intAut_iff_exists hS).2 ⟨G.1, G.2.1, G.2.2.1, rfl⟩⟩
  left_inv K := OrderDual.ofDual.injective (Subtype.ext (OrderDual.ofDual K).2.2.2)
  right_inv G := Subtype.ext G.2.2.2
  map_rel_iff' {K₁ K₂} := by
    change T.galoisSubgroup hS (OrderDual.ofDual K₁).1 ≤
      T.galoisSubgroup hS (OrderDual.ofDual K₂).1 ↔
      (OrderDual.ofDual K₂).1 ⊆ (OrderDual.ofDual K₁).1
    refine ⟨fun h ↦ ?_, fun h ↦ T.galoisSubgroup_anti hS h⟩
    have hfix := fixedByAut_anti S (SetLike.coe_subset_coe.2 h)
    rwa [(OrderDual.ofDual K₁).2.2.2, (OrderDual.ofDual K₂).2.2.2] at hfix

section OrderIsoAPI
variable {T : OperatorSemigroup D} {S : Set D}
theorem galoisEndOrderIso_apply (hS : T.IsTSpace S) {B : Set D} (K : (T.intEnd hS B)ᵒᵈ) :
    ((T.galoisEndOrderIso hS B K : T.gSMn hS B) : Submonoid (Function.End S)) =
      T.galoisSubmonoid hS (OrderDual.ofDual K).1 := by rfl

@[simp, grind =] theorem galoisEndOrderIso_apply_coe (hS : T.IsTSpace S) {B : Set D}
    (K : (T.intEnd hS B)ᵒᵈ) : (((T.galoisEndOrderIso hS B K : T.gSMn hS B) :
      Submonoid (Function.End S)) : Set (Function.End S)) =
      T.galoisSubmonoid hS (OrderDual.ofDual K).1 := by rfl

@[simp, grind =] theorem galoisEndOrderIso_symm_apply_coe (hS : T.IsTSpace S) {B : Set D}
    (M : T.gSMn hS B) : ((OrderDual.ofDual ((T.galoisEndOrderIso hS B).symm M) :
      T.intEnd hS B) : Set D) = fixedBy S (M.1 : Set (Function.End S)) := by rfl

theorem galoisAutOrderIso_apply (hS : T.IsTSpace S) {B : Set D} (K : (T.intAut hS B)ᵒᵈ) :
    ((T.galoisAutOrderIso hS B K : T.gSGr hS B) : Subgroup (Equiv.Perm S)) =
      T.galoisSubgroup hS (OrderDual.ofDual K).1 := by rfl

@[simp, grind =] theorem galoisAutOrderIso_apply_coe (hS : T.IsTSpace S) {B : Set D}
    (K : (T.intAut hS B)ᵒᵈ) : (((T.galoisAutOrderIso hS B K : T.gSGr hS B) :
      Subgroup (Equiv.Perm S)) : Set (Equiv.Perm S)) =
      T.galoisSubgroup hS (OrderDual.ofDual K).1 := by rfl

@[simp, grind =] theorem galoisAutOrderIso_symm_apply_coe (hS : T.IsTSpace S) {B : Set D}
    (G : T.gSGr hS B) : ((OrderDual.ofDual ((T.galoisAutOrderIso hS B).symm G) :
      T.intAut hS B) : Set D) = fixedByAut S (G.1 : Set (Equiv.Perm S)) := by rfl

theorem mem_extentsAbove_of_mem_intEnd (hS : T.IsTSpace S) {B : Set D} (K : T.intEnd hS B) :
    {a : S | (a : D) ∈ K.1} ∈ Order.extentsAbove
      (fun (a : S) (σ : T.endSubmonoid hS) ↦ σ.1 a = a) {a : S | (a : D) ∈ B} := by
  refine Order.mem_extentsAbove_iff_eq.2 ⟨fun _ ha ↦ K.2.1 ha, Set.ext fun a ↦ ⟨fun h ↦ ?_,
    fun ha σ hσ ↦ (mem_fixedBy_iff.1 (K.2.2.2.symm ▸ ha)).2 (σ := σ.1)
      ((mem_galoisSubmonoid_iff hS).2 ⟨σ.2, fun x hx hK ↦ hσ (a := ⟨x, hx⟩) hK⟩)⟩⟩
  refine K.2.2.2 ▸ mem_fixedBy_iff.2 ⟨a.2, fun σ hσ ↦ ?_⟩
  exact h (b := ⟨σ, hσ.1⟩) fun _ hx ↦ hσ.2 _ _ hx

theorem galoisEndOrderIso_coe_eq_extentsAbove (hS : T.IsTSpace S) {B : Set D} (K : T.intEnd hS B) :
    ((T.endSubmonoid hS).subtype '' ((Order.extentsAboveOrderIsoIntentsOfAbove
      (fun (a : S) (σ : T.endSubmonoid hS) ↦ σ.1 a = a) {a : S | (a : D) ∈ B}
      (OrderDual.toDual ⟨_, mem_extentsAbove_of_mem_intEnd hS K⟩) :
        Order.intentsOfAbove _ _) : Set ↥(T.endSubmonoid hS))) =
      ((T.galoisEndOrderIso hS B (OrderDual.toDual K) : T.gSMn hS B) :
        Submonoid (Function.End S)) := by
  ext σ; simp only [Set.mem_image, Order.extentsAboveOrderIsoIntentsOfAbove_apply_coe,
    _root_.upperPolar, Subtype.exists, Submonoid.coe_subtype, galoisEndOrderIso_apply_coe,
    SetLike.mem_coe, mem_galoisSubmonoid_iff]
  exact ⟨fun ⟨τ, hτ, hfix, hEq⟩ ↦ hEq ▸ ⟨hτ, fun a ha haK ↦ hfix (a := ⟨a, ha⟩) haK⟩,
    fun ⟨hσ, hfix⟩ ↦ ⟨σ, hσ, fun _ haK ↦ hfix _ _ haK, rfl⟩⟩

theorem mem_extentsAbove_of_mem_intAut (hS : T.IsTSpace S) {B : Set D} (K : T.intAut hS B) :
    {a : S | (a : D) ∈ K.1} ∈ Order.extentsAbove
      (fun (a : S) (e : T.autSubgroup hS) ↦ e.1 a = a) {a : S | (a : D) ∈ B} := by
  refine Order.mem_extentsAbove_iff_eq.2 ⟨fun _ ha ↦ K.2.1 ha, Set.ext fun a ↦ ⟨fun h ↦ ?_,
    fun ha e he ↦ (mem_fixedByAut_iff.1 (K.2.2.2.symm ▸ ha)).2 (e := e.1)
      ((mem_galoisSubgroup_iff hS).2 ⟨e.2, fun x hx hK ↦ he (a := ⟨x, hx⟩) hK⟩)⟩⟩
  refine K.2.2.2 ▸ mem_fixedByAut_iff.2 ⟨a.2, fun e he ↦ ?_⟩
  have he' := (mem_galoisSubgroup_iff hS).1 he
  exact h (b := ⟨e, he'.1⟩) fun _ hx ↦ he'.2 _ _ hx

theorem galoisAutOrderIso_coe_eq_extentsAbove (hS : T.IsTSpace S) {B : Set D} (K : T.intAut hS B) :
    ((T.autSubgroup hS).subtype '' ((Order.extentsAboveOrderIsoIntentsOfAbove
      (fun (a : S) (e : T.autSubgroup hS) ↦ e.1 a = a) {a : S | (a : D) ∈ B}
      (OrderDual.toDual ⟨_, mem_extentsAbove_of_mem_intAut hS K⟩) :
        Order.intentsOfAbove _ _) : Set ↥(T.autSubgroup hS))) =
      ((T.galoisAutOrderIso hS B (OrderDual.toDual K) : T.gSGr hS B) :
        Subgroup (Equiv.Perm S)) := by
  ext e; simp only [Set.mem_image, Order.extentsAboveOrderIsoIntentsOfAbove_apply_coe,
    _root_.upperPolar, Subtype.exists, Subgroup.coe_subtype, galoisAutOrderIso_apply_coe,
    SetLike.mem_coe, mem_galoisSubgroup_iff]
  exact ⟨fun ⟨g, hg, hfix, hEq⟩ ↦ hEq ▸ ⟨hg, fun a ha haK ↦ hfix (a := ⟨a, ha⟩) haK⟩,
    fun ⟨he, hfix⟩ ↦ ⟨e, he, fun _ haK ↦ hfix _ _ haK, rfl⟩⟩
end OrderIsoAPI

end Correspondences

/-! ### 4. Topologies Induced by Closed Subbases -/

section Topologies
variable {D : Type*}

/-- Subsets of `↥S` corresponding to `T.intEnd hS B`. -/
def intEndOn (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) : Set (Set S) :=
  {K' | Subtype.val '' K' ∈ T.intEnd hS B}

/-- Subsets of `↥S` corresponding to `T.intAut hS B`. -/
def intAutOn (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) : Set (Set S) :=
  {K' | Subtype.val '' K' ∈ T.intAut hS B}

/-- Quasi-`T`-subspaces of `S` containing `B ∩ S`, viewed as subsets of `↥S`. -/
def quasiTSpacesOn (T : OperatorSemigroup D) (S B : Set D) : Set (Set S) :=
  {K' | T.IsQuasiTSpace (Subtype.val '' K') ∧ {a : S | (a : D) ∈ B} ⊆ K'}

/-- Subsets of `↥(T.endSubmonoid hS)` corresponding to `T.gSMn hS B`. -/
def gSMnSet (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥(T.endSubmonoid hS)) :=
  {H | ∃ M ∈ T.gSMn hS B, (T.endSubmonoid hS).subtype ⁻¹' (M : Set (Function.End S)) = H}

/-- Submonoids of `↥(T.endSubmonoid hS)` fixing `B` pointwise. -/
def submonoidsFixing (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥(T.endSubmonoid hS)) :=
  {H | ∃ M ≤ (T.galoisSubmonoid hS B).comap (T.endSubmonoid hS).subtype, (M : Set _) = H}

/-- Subsets of `↥(T.autSubgroup hS)` corresponding to `T.gSGr hS B`. -/
def gSGrSet (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥(T.autSubgroup hS)) :=
  {H | ∃ G ∈ T.gSGr hS B, (T.autSubgroup hS).subtype ⁻¹' (G : Set (Equiv.Perm S)) = H}

/-- Subgroups of `↥(T.autSubgroup hS)` fixing `B` pointwise. -/
def subgroupsFixing (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥(T.autSubgroup hS)) :=
  {H | ∃ G ≤ (T.galoisSubgroup hS B).comap (T.autSubgroup hS).subtype, (G : Set _) = H}

theorem intEndOn_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.intEndOn hS B = {K' | Subtype.val '' K' ∈ T.intEnd hS B} := by rfl

theorem intAutOn_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.intAutOn hS B = {K' | Subtype.val '' K' ∈ T.intAut hS B} := by rfl

theorem quasiTSpacesOn_def (T : OperatorSemigroup D) (S B : Set D) : T.quasiTSpacesOn S B =
    {K' | T.IsQuasiTSpace (Subtype.val '' K') ∧ {a : S | (a : D) ∈ B} ⊆ K'} := by rfl

theorem gSMnSet_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.gSMnSet hS B =
      {H | ∃ M ∈ T.gSMn hS B, (T.endSubmonoid hS).subtype ⁻¹' (M : Set (Function.End S)) = H} :=
  by rfl

theorem submonoidsFixing_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.submonoidsFixing hS B =
      {H | ∃ M ≤ (T.galoisSubmonoid hS B).comap (T.endSubmonoid hS).subtype, (M : Set _) = H} :=
  by rfl

theorem gSGrSet_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.gSGrSet hS B =
      {H | ∃ G ∈ T.gSGr hS B, (T.autSubgroup hS).subtype ⁻¹' (G : Set (Equiv.Perm S)) = H} := by
  rfl

theorem subgroupsFixing_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.subgroupsFixing hS B =
      {H | ∃ G ≤ (T.galoisSubgroup hS B).comap (T.autSubgroup hS).subtype, (G : Set _) = H} := by
  rfl

/-- Coarsest topology on `↥S` making every member of `T.intEndOn hS B` closed. -/
@[instance_reducible] def topoIntEnd (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : TopologicalSpace S := TopologicalSpace.ofClosedSubbasis (T.intEndOn hS B)

/-- Coarsest topology on `↥S` making every member of `T.intAutOn hS B` closed. -/
@[instance_reducible] def topoIntAut (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : TopologicalSpace S := TopologicalSpace.ofClosedSubbasis (T.intAutOn hS B)

/-- Coarsest topology on `↥(T.endSubmonoid hS)` making every member of `gSMnSet` closed. -/
@[instance_reducible] def topoGSMn (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : TopologicalSpace ↥(T.endSubmonoid hS) :=
  TopologicalSpace.ofClosedSubbasis (T.gSMnSet hS B)

/-- Coarsest topology on `↥(T.autSubgroup hS)` making every member of `gSGrSet` closed. -/
@[instance_reducible] def topoGSGr (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : TopologicalSpace ↥(T.autSubgroup hS) :=
  TopologicalSpace.ofClosedSubbasis (T.gSGrSet hS B)

theorem topoIntEnd_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.topoIntEnd hS B = TopologicalSpace.ofClosedSubbasis (T.intEndOn hS B) := by rfl

theorem topoIntAut_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.topoIntAut hS B = TopologicalSpace.ofClosedSubbasis (T.intAutOn hS B) := by rfl

theorem topoGSMn_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.topoGSMn hS B = TopologicalSpace.ofClosedSubbasis (T.gSMnSet hS B) := by rfl

theorem topoGSGr_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    T.topoGSGr hS B = TopologicalSpace.ofClosedSubbasis (T.gSGrSet hS B) := by rfl

section TopoAPI
variable {T : OperatorSemigroup D} {S : Set D}
@[simp, grind =] theorem mem_intEndOn_iff (hS : T.IsTSpace S) {B : Set D} {K' : Set S} :
    K' ∈ T.intEndOn hS B ↔ Subtype.val '' K' ∈ T.intEnd hS B := by rfl

@[simp, grind =] theorem mem_intAutOn_iff (hS : T.IsTSpace S) {B : Set D} {K' : Set S} :
    K' ∈ T.intAutOn hS B ↔ Subtype.val '' K' ∈ T.intAut hS B := by rfl

@[simp, grind =] theorem mem_quasiTSpacesOn_iff {B : Set D} {K' : Set S} :
    K' ∈ T.quasiTSpacesOn S B ↔
      T.IsQuasiTSpace (Subtype.val '' K') ∧ {a : S | (a : D) ∈ B} ⊆ K' := by rfl

@[simp, grind =] theorem mem_gSMnSet_iff (hS : T.IsTSpace S) {B : Set D}
    {H : Set ↥(T.endSubmonoid hS)} : H ∈ T.gSMnSet hS B ↔
      ∃ M ∈ T.gSMn hS B, (T.endSubmonoid hS).subtype ⁻¹' (M : Set (Function.End S)) = H := by rfl

@[simp, grind =] theorem mem_submonoidsFixing_iff (hS : T.IsTSpace S) {B : Set D}
    {H : Set ↥(T.endSubmonoid hS)} : H ∈ T.submonoidsFixing hS B ↔
      ∃ M ≤ (T.galoisSubmonoid hS B).comap (T.endSubmonoid hS).subtype, (M : Set _) = H := by rfl

@[simp, grind =] theorem mem_gSGrSet_iff (hS : T.IsTSpace S) {B : Set D}
    {H : Set ↥(T.autSubgroup hS)} : H ∈ T.gSGrSet hS B ↔
      ∃ G ∈ T.gSGr hS B, (T.autSubgroup hS).subtype ⁻¹' (G : Set (Equiv.Perm S)) = H := by rfl

@[simp, grind =] theorem mem_subgroupsFixing_iff (hS : T.IsTSpace S) {B : Set D}
    {H : Set ↥(T.autSubgroup hS)} : H ∈ T.subgroupsFixing hS B ↔
      ∃ G ≤ (T.galoisSubgroup hS B).comap (T.autSubgroup hS).subtype, (G : Set _) = H := by rfl

theorem le_topoIntEnd_iff (hS : T.IsTSpace S) {B : Set D} {t : TopologicalSpace S} :
    t ≤ T.topoIntEnd hS B ↔ ∀ K' ∈ T.intEndOn hS B, IsClosed[t] K' :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem le_topoIntAut_iff (hS : T.IsTSpace S) {B : Set D} {t : TopologicalSpace S} :
    t ≤ T.topoIntAut hS B ↔ ∀ K' ∈ T.intAutOn hS B, IsClosed[t] K' :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem le_topoGSMn_iff (hS : T.IsTSpace S) {B : Set D}
    {t : TopologicalSpace ↥(T.endSubmonoid hS)} :
    t ≤ T.topoGSMn hS B ↔ ∀ H ∈ T.gSMnSet hS B, IsClosed[t] H :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem le_topoGSGr_iff (hS : T.IsTSpace S) {B : Set D}
    {t : TopologicalSpace ↥(T.autSubgroup hS)} :
    t ≤ T.topoGSGr hS B ↔ ∀ H ∈ T.gSGrSet hS B, IsClosed[t] H :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem topoIntEnd_subset_le (hS : T.IsTSpace S) (B : Set D) (𝒜 : Set (Set S)) :
    {t | {K' ∈ 𝒜 | IsClosed[t] K'} = T.intEndOn hS B} ⊆ {t | t ≤ T.topoIntEnd hS B} :=
  TopologicalSpace.subset_le_ofClosedSubbasis _ _

theorem topoIntAut_subset_le (hS : T.IsTSpace S) (B : Set D) (𝒜 : Set (Set S)) :
    {t | {K' ∈ 𝒜 | IsClosed[t] K'} = T.intAutOn hS B} ⊆ {t | t ≤ T.topoIntAut hS B} :=
  TopologicalSpace.subset_le_ofClosedSubbasis _ _

theorem topoGSMn_subset_le (hS : T.IsTSpace S) (B : Set D) (𝒜 : Set (Set ↥(T.endSubmonoid hS))) :
    {t | {H ∈ 𝒜 | IsClosed[t] H} = T.gSMnSet hS B} ⊆ {t | t ≤ T.topoGSMn hS B} :=
  TopologicalSpace.subset_le_ofClosedSubbasis _ _

theorem topoGSGr_subset_le (hS : T.IsTSpace S) (B : Set D) (𝒜 : Set (Set ↥(T.autSubgroup hS))) :
    {t | {H ∈ 𝒜 | IsClosed[t] H} = T.gSGrSet hS B} ⊆ {t | t ≤ T.topoGSGr hS B} :=
  TopologicalSpace.subset_le_ofClosedSubbasis _ _
end TopoAPI

private lemma val_image_preimage_eq {S K : Set D} (hK : K ⊆ S) :
    (Subtype.val : S → D) '' (Subtype.val ⁻¹' K) = K := by
  ext x; exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨⟨x, hK hx⟩, hx, rfl⟩⟩

private lemma image_sInter_subtype {X : Type*} {P : X → Prop} {𝒞 : Set (Set {x // P x})}
    (hne : 𝒞.Nonempty) : (Subtype.val '' ⋂₀ 𝒞) = ⋂ K ∈ 𝒞, Subtype.val '' K := by
  ext x; simp only [Set.mem_image, Set.mem_sInter, Set.mem_iInter, Subtype.exists]
  refine ⟨fun ⟨y, hy, hmem, hEq⟩ K hK ↦ ⟨y, hy, hmem K hK, hEq⟩, fun h ↦ ?_⟩
  rcases hne with ⟨K₀, hK₀⟩; rcases h K₀ hK₀ with ⟨y, hy, _, rfl⟩
  exact ⟨y, hy, fun K hK ↦ by rcases h K hK with ⟨z, _, hz, heq⟩; subst heq; exact hz, rfl⟩

private lemma intEndOn_subset_quasi {T : OperatorSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} : T.intEndOn hS B ⊆ T.quasiTSpacesOn S B := by
  rintro K' hK'; rcases (mem_intEnd_iff_exists hS).1 hK' with ⟨_, hM, hBK, hfix⟩
  exact ⟨hfix ▸ fixedBy_isQuasiTSpace hS hM, fun _ ha ↦ by
    obtain ⟨b, hb, hba⟩ := hBK ha; exact Subtype.ext hba ▸ hb⟩

private lemma intAutOn_subset_quasi {T : OperatorSemigroup D} {S : Set D} (hS : T.IsTSpace S)
    {B : Set D} : T.intAutOn hS B ⊆ T.quasiTSpacesOn S B := by
  rintro K' hK'; rcases (mem_intAut_iff_exists hS).1 hK' with ⟨_, hG, hBK, hfix⟩
  exact ⟨hfix ▸ fixedByAut_isQuasiTSpace hS hG, fun _ ha ↦ by
    obtain ⟨b, hb, hba⟩ := hBK ha; exact Subtype.ext hba ▸ hb⟩

private lemma empty_notMem_quasi (T : OperatorSemigroup D) {S B : Set D} (hB : B ⊆ S)
    (hBne : B.Nonempty) : (∅ : Set S) ∉ T.quasiTSpacesOn S B := by
  rintro ⟨_, hsub⟩; rcases hBne with ⟨b, hb⟩; exact hsub (a := ⟨b, hB hb⟩) hb

private lemma realizable_on_sub_iff_union {T : OperatorSemigroup D} {S B : Set D}
    {ℱ : Set (Set S)} {𝒢 : Set (Set D)} (hℱ𝒢 : ∀ K', K' ∈ ℱ ↔ Subtype.val '' K' ∈ 𝒢)
    (h𝒢sub : ∀ K ∈ 𝒢, K ⊆ S) (hℱsub : ℱ ⊆ T.quasiTSpacesOn S B) (hB : B ⊆ S)
    (hBne : B.Nonempty) (huniv : Set.univ ∈ ℱ)
    (hinter : ∀ 𝒞 : Set (Set S), 𝒞.Nonempty → 𝒞 ⊆ ℱ → ⋂₀ 𝒞 ∈ ℱ) :
    {t : TopologicalSpace S | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = ℱ}.Nonempty ↔
      ∀ K₁ ∈ 𝒢, ∀ K₂ ∈ 𝒢, K₁ ∪ K₂ ∈ 𝒢 := by
  have hiff := TopologicalSpace.closedSubbasis_realizable_iff_union_closed hℱsub
    (empty_notMem_quasi T hB hBne) ⟨Set.univ, huniv, fun _ _ ↦ Set.subset_univ _⟩
    (fun s₁ hs₁ s₂ hs₂ ↦ ⟨Set.image_union Subtype.val s₁ s₂ ▸ T.isQuasiTSpace_union hs₁.1 hs₂.1,
      hs₁.2.trans Set.subset_union_left⟩)
    (fun 𝒞 hne h𝒞 ↦ by rw [← Set.sInter_eq_biInter]; exact hinter 𝒞 hne h𝒞)
  refine hiff.trans ⟨fun h K₁ hK₁ K₂ hK₂ ↦ ?_, fun h s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · have hu := h (Subtype.val ⁻¹' K₁)
      ((hℱ𝒢 _).2 (by rw [val_image_preimage_eq (h𝒢sub K₁ hK₁)]; exact hK₁)) (Subtype.val ⁻¹' K₂)
      ((hℱ𝒢 _).2 (by rw [val_image_preimage_eq (h𝒢sub K₂ hK₂)]; exact hK₂))
    rwa [hℱ𝒢, Set.image_union, val_image_preimage_eq (h𝒢sub K₁ hK₁),
      val_image_preimage_eq (h𝒢sub K₂ hK₂)] at hu
  · exact (hℱ𝒢 _).2 (Set.image_union Subtype.val s₁ s₂ ▸ h _ ((hℱ𝒢 _).1 hs₁) _ ((hℱ𝒢 _).1 hs₂))

section Realizability
variable {T : OperatorSemigroup D} {S : Set D}

theorem topoIntEnd_realizable_tfae (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hBne : B.Nonempty) :
    List.TFAE [
      {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intEndOn hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set S)), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.intEndOn hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.quasiTSpacesOn S B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.intEndOn hS B,
      T.topoIntEnd hS B ∈ {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intEndOn hS B}
    ] :=
  TopologicalSpace.closedSubbasis_realizable_tfae (intEndOn_subset_quasi hS)
    (empty_notMem_quasi T hB hBne) ⟨Set.univ, by
      rw [mem_intEndOn_iff, Subtype.coe_image_univ]; exact self_mem_intEnd hS hB,
      fun _ _ ↦ Set.subset_univ _⟩

theorem topoIntEnd_realizable_iff_union_closed (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hBne : B.Nonempty) :
    {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intEndOn hS B}.Nonempty ↔
      ∀ K₁ ∈ T.intEnd hS B, ∀ K₂ ∈ T.intEnd hS B, K₁ ∪ K₂ ∈ T.intEnd hS B :=
  realizable_on_sub_iff_union (fun _ ↦ mem_intEndOn_iff hS) (fun _ h ↦ h.2.1)
    (intEndOn_subset_quasi hS) hB hBne
    (by rw [mem_intEndOn_iff, Subtype.coe_image_univ]; exact self_mem_intEnd hS hB)
    fun 𝒞 hne h𝒞 ↦ by
      rw [mem_intEndOn_iff, image_sInter_subtype hne, ← Set.sInter_image]
      exact sInter_mem_intEnd hS (hne.image _) (Set.forall_mem_image.2 h𝒞)

theorem topoIntAut_realizable_tfae (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hBne : B.Nonempty) :
    List.TFAE [
      {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intAutOn hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set S)), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.intAutOn hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.quasiTSpacesOn S B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.intAutOn hS B,
      T.topoIntAut hS B ∈ {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intAutOn hS B}
    ] :=
  TopologicalSpace.closedSubbasis_realizable_tfae (intAutOn_subset_quasi hS)
    (empty_notMem_quasi T hB hBne) ⟨Set.univ, by
      rw [mem_intAutOn_iff, Subtype.coe_image_univ]; exact self_mem_intAut hS hB,
      fun _ _ ↦ Set.subset_univ _⟩

theorem topoIntAut_realizable_iff_union_closed (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hBne : B.Nonempty) :
    {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intAutOn hS B}.Nonempty ↔
      ∀ K₁ ∈ T.intAut hS B, ∀ K₂ ∈ T.intAut hS B, K₁ ∪ K₂ ∈ T.intAut hS B :=
  realizable_on_sub_iff_union (fun _ ↦ mem_intAutOn_iff hS) (fun _ h ↦ h.2.1)
    (intAutOn_subset_quasi hS) hB hBne
    (by rw [mem_intAutOn_iff, Subtype.coe_image_univ]; exact self_mem_intAut hS hB)
    fun 𝒞 hne h𝒞 ↦ by
      rw [mem_intAutOn_iff, image_sInter_subtype hne, ← Set.sInter_image]
      exact sInter_mem_intAut hS (hne.image _) (Set.forall_mem_image.2 h𝒞)

private lemma sInter_mem_gSMnSet (hS : T.IsTSpace S) {B : Set D}
    {𝒞 : Set (Set ↥(T.endSubmonoid hS))} (hne : 𝒞.Nonempty) (h𝒞 : ∀ H ∈ 𝒞, H ∈ T.gSMnSet hS B) :
    (⋂ H ∈ 𝒞, H) ∈ T.gSMnSet hS B := by
  let 𝒞' : Set (Submonoid (Function.End S)) :=
    {M ∈ T.gSMn hS B | (T.endSubmonoid hS).subtype ⁻¹' (M : Set (Function.End S)) ∈ 𝒞}
  rcases hne with ⟨H₀, hH₀⟩; rcases h𝒞 H₀ hH₀ with ⟨M₀, hM₀, rfl⟩
  refine ⟨sInf 𝒞', sInf_mem_gSMn hS ⟨M₀, hM₀, hH₀⟩ fun _ hM ↦ hM.1, ?_⟩
  ext σ; simp only [Set.mem_preimage, SetLike.mem_coe, Submonoid.mem_sInf, Set.mem_iInter,
    Submonoid.coe_subtype]
  exact ⟨fun h H hH ↦ by rcases h𝒞 H hH with ⟨M, hM, rfl⟩; exact h M ⟨hM, hH⟩,
    fun h M hM ↦ h _ hM.2⟩

private lemma sInter_mem_gSGrSet (hS : T.IsTSpace S) {B : Set D}
    {𝒞 : Set (Set ↥(T.autSubgroup hS))} (hne : 𝒞.Nonempty) (h𝒞 : ∀ H ∈ 𝒞, H ∈ T.gSGrSet hS B) :
    (⋂ H ∈ 𝒞, H) ∈ T.gSGrSet hS B := by
  let 𝒞' : Set (Subgroup (Equiv.Perm S)) :=
    {G ∈ T.gSGr hS B | (T.autSubgroup hS).subtype ⁻¹' (G : Set (Equiv.Perm S)) ∈ 𝒞}
  rcases hne with ⟨H₀, hH₀⟩; rcases h𝒞 H₀ hH₀ with ⟨G₀, hG₀, rfl⟩
  refine ⟨sInf 𝒞', sInf_mem_gSGr hS ⟨G₀, hG₀, hH₀⟩ fun _ hG ↦ hG.1, ?_⟩
  ext e; simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_sInf, Set.mem_iInter,
    Subgroup.coe_subtype]
  exact ⟨fun h H hH ↦ by rcases h𝒞 H hH with ⟨G, hG, rfl⟩; exact h G ⟨hG, hH⟩,
    fun h G hG ↦ h _ hG.2⟩

theorem topoGSMn_realizable_tfae (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    List.TFAE [
      {t | {H ∈ T.submonoidsFixing hS B | IsClosed[t] H} = T.gSMnSet hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set ↥(T.endSubmonoid hS))), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.gSMnSet hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.submonoidsFixing hS B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.gSMnSet hS B,
      T.topoGSMn hS B ∈ {t | {H ∈ T.submonoidsFixing hS B | IsClosed[t] H} = T.gSMnSet hS B}
    ] := by
  refine TopologicalSpace.closedSubbasis_realizable_tfae ?_ ?_ ?_
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨M.comap _, fun _ h ↦ le_galoisSubmonoid_of_mem_gSMn hS hM h, rfl⟩
  · rintro ⟨M, _, hE⟩; have h1 : (1 : ↥(T.endSubmonoid hS)) ∈ (M : Set _) := M.one_mem
    rwa [hE] at h1
  · refine ⟨(((T.galoisSubmonoid hS B).comap (T.endSubmonoid hS).subtype : Submonoid _) : Set _),
      ⟨T.galoisSubmonoid hS B, galoisSubmonoid_mem_gSMn hS hB, rfl⟩,
      fun _ ⟨_, hle, hEq⟩ ↦ hEq ▸ hle⟩

theorem topoGSMn_realizable_of_union_closed (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hun : ∀ H₁ ∈ T.gSMnSet hS B, ∀ H₂ ∈ T.gSMnSet hS B, H₁ ∪ H₂ ∈ T.gSMnSet hS B) :
    T.topoGSMn hS B ∈ {t | {H ∈ T.submonoidsFixing hS B | IsClosed[t] H} = T.gSMnSet hS B} :=
  ((topoGSMn_realizable_tfae hS hB).out 2 3).1
    (TopologicalSpace.closedSubbasis_realizable_of_union_closed hun
      fun 𝒞 hne h𝒞 _ ↦ sInter_mem_gSMnSet hS hne h𝒞)

theorem topoGSGr_realizable_tfae (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    List.TFAE [
      {t | {H ∈ T.subgroupsFixing hS B | IsClosed[t] H} = T.gSGrSet hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set ↥(T.autSubgroup hS))), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.gSGrSet hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.subgroupsFixing hS B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.gSGrSet hS B,
      T.topoGSGr hS B ∈ {t | {H ∈ T.subgroupsFixing hS B | IsClosed[t] H} = T.gSGrSet hS B}
    ] := by
  refine TopologicalSpace.closedSubbasis_realizable_tfae ?_ ?_ ?_
  · rintro _ ⟨G, hG, rfl⟩
    exact ⟨G.comap _, fun _ h ↦ le_galoisSubgroup_of_mem_gSGr hS hG h, rfl⟩
  · rintro ⟨G, _, hE⟩; have h1 : (1 : ↥(T.autSubgroup hS)) ∈ (G : Set _) := G.one_mem
    rwa [hE] at h1
  · refine ⟨(((T.galoisSubgroup hS B).comap (T.autSubgroup hS).subtype : Subgroup _) : Set _),
      ⟨T.galoisSubgroup hS B, galoisSubgroup_mem_gSGr hS hB, rfl⟩,
      fun _ ⟨_, hle, hEq⟩ ↦ hEq ▸ hle⟩

theorem topoGSGr_realizable_of_union_closed (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hun : ∀ H₁ ∈ T.gSGrSet hS B, ∀ H₂ ∈ T.gSGrSet hS B, H₁ ∪ H₂ ∈ T.gSGrSet hS B) :
    T.topoGSGr hS B ∈ {t | {H ∈ T.subgroupsFixing hS B | IsClosed[t] H} = T.gSGrSet hS B} :=
  ((topoGSGr_realizable_tfae hS hB).out 2 3).1
    (TopologicalSpace.closedSubbasis_realizable_of_union_closed hun
      fun 𝒞 hne h𝒞 _ ↦ sInter_mem_gSGrSet hS hne h𝒞)
end Realizability

end Topologies

/-! ### 5. Non-Vacuity Witness on Fin 2 -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2`. -/
theorem fin2_galois_witness :
    ∃ (T : OperatorSemigroup (Fin 2)) (S : Set (Fin 2)) (hS : T.IsTSpace S) (B : Set (Fin 2)),
      ({0} : Set (Fin 2)) ∈ T.intEnd hS B ∧ Set.univ ∈ T.intEnd hS B ∧
      T.galoisSubmonoid hS {0} ∈ T.gSMn hS B ∧ T.galoisSubmonoid hS Set.univ ∈ T.gSMn hS B ∧
      T.galoisSubmonoid hS {0} ≠ T.galoisSubmonoid hS Set.univ ∧
      (∃ h0 : ({0} : Set (Fin 2)) ∈ T.intEnd hS B,
        ((T.galoisEndOrderIso hS B (OrderDual.toDual ⟨{0}, h0⟩) : T.gSMn hS B) :
          Submonoid (Function.End S)) = T.galoisSubmonoid hS {0}) ∧
      T.topoIntEnd hS B ∈ {t : TopologicalSpace S |
        {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K'} = T.intEndOn hS B} := by
  let T : OperatorSemigroup (Fin 2) := ⟨{_root_.id}, by rintro _ _ rfl rfl; rfl⟩
  let S : Set (Fin 2) := Set.univ
  have hS : T.IsTSpace S := isTSpace_iff.2 ⟨Set.univ, by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦
    mem_tSpan_iff.2 ⟨_root_.id, rfl, x, trivial, rfl⟩⟩⟩
  let B : Set (Fin 2) := {0}
  let c0 : Function.End S := fun _ ↦ ⟨0, trivial⟩
  have hc0 : c0 ∈ T.endSubmonoid hS := by rw [mem_endSubmonoid_iff hS]; rintro _ rfl _; rfl
  have hc0gal : c0 ∈ T.galoisSubmonoid hS {0} :=
    ⟨hc0, fun a _ ha ↦ Subtype.ext (Set.mem_singleton_iff.1 ha).symm⟩
  have h0 : ({0} : Set (Fin 2)) ∈ T.intEnd hS B := by
    refine ⟨Set.Subset.rfl, Set.subset_univ _, Set.Subset.antisymm ?_
      (subset_fixedBy_galoisSubmonoid hS (Set.subset_univ _))⟩
    rintro x ⟨_, hfix⟩; exact (congrArg Subtype.val (hfix c0 hc0gal)).symm
  have hU : Set.univ ∈ T.intEnd hS B := self_mem_intEnd hS (Set.subset_univ _)
  have hne : T.galoisSubmonoid hS {0} ≠ T.galoisSubmonoid hS Set.univ := by
    intro hEq; have hmem : c0 ∈ T.galoisSubmonoid hS Set.univ := hEq ▸ hc0gal
    exact absurd (congrArg Subtype.val (hmem.2 1 trivial trivial)) (by decide)
  refine ⟨T, S, hS, B, h0, hU, galoisSubmonoid_mem_gSMn hS (Set.subset_univ _),
    (mem_gSMn_iff_exists hS).2 ⟨Set.univ, Set.subset_univ _, Set.subset_univ _, rfl⟩,
    hne, ⟨h0, rfl⟩, ?_⟩
  refine ((topoIntEnd_realizable_tfae hS (B := B) (Set.subset_univ _) ⟨0, rfl⟩).out 1 3).1 ?_
  refine (topoIntEnd_realizable_iff_union_closed hS (Set.subset_univ _) ⟨0, rfl⟩).2 ?_
  intro K₁ hK₁ K₂ hK₂
  have hsub : ∀ K ∈ T.intEnd hS B, K = {0} ∨ K = Set.univ := by
    intro K hK; by_cases h1 : (1 : Fin 2) ∈ K
    · right; refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      fin_cases x
      · exact hK.1 rfl
      · exact h1
    · left; ext x; fin_cases x
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hK.1 rfl⟩
      · exact ⟨fun h ↦ (h1 h).elim, fun h ↦ absurd h (by decide)⟩
  rcases hsub K₁ hK₁ with rfl | rfl <;> rcases hsub K₂ hK₂ with rfl | rfl
  · simpa using h0
  · simpa using hU
  · simpa using hU
  · simpa using hU

end Witness

end Semigroup.OperatorSemigroup
