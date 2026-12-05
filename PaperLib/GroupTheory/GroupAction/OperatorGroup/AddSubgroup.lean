module

public import PaperLib.GroupTheory.GroupAction.OperatorGroup.Action
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.Hom

/-!
# Operator additive groups, stable additive subgroups, and submodule bridge

This file develops the theory of additive groups with operators from an arbitrary operator set
`A`, introducing `A`-stable additive subgroups (`StableAddSubgroup`), their complete lattice,
stable closures with finite `ℤ`-linear-combination characterizations, finite generation, normality,
functorial `map`/`comap`/`addSubgroupOf`, quotient operator actions (`QuotientAddGroup`), the
order isomorphism with `Submodule R M` over a ring `R`, and `[Nontrivial]` separation witnesses.

## Main declarations

* `OperatorGroup.StableAddSubgroup`: `A`-stable additive subgroups of an additive group `B`, with
  `SetLike`, `AddSubgroupClass`, `SMulMemClass`, `zeroSMulClass`, `rightDistribSMul`,
  `distribMulAction`, `module`, and `CompleteLattice`.
* `OperatorGroup.StableAddSubgroup.closure`, `OperatorGroup.StableAddSubgroup.gi`,
  `mem_closure_iff_exists_list_sum`, `mem_closure_iff_exists_ne_nil_list_sum`,
  `mem_closure_iff_exists_finset_sum_zsmul_iterSmul`: stable additive subgroup closures.
* `OperatorGroup.StableAddSubgroup.FG`, `Normal`, `comap`, `comap'`, `map`, `addSubgroupOf`:
  finite generation, normality, preimages, images, and relative stable additive subgroups.
* `QuotientAddGroup.smul`, `QuotientAddGroup.distribSMul`, `QuotientAddGroup.zeroSMulClass`,
  `OperatorGroup.StableAddSubgroup.quotientZeroSMulClass`, `comapMk'OrderIso`: quotient operator
  actions and lattice correspondence theorem.
* `OperatorGroup.StableAddSubgroup.toSubmodule`, `Submodule.toStableAddSubgroup`,
  `OperatorGroup.StableAddSubgroup.orderIsoSubmodule`: identification with `R`-submodules.
* `OperatorGroup.witness_stableAddSubgroup_end_and_quotient`,
  `OperatorGroup.witness_submodule_nat_not_addSubgroup`: `[Nontrivial]` separation witnesses.
-/

@[expose] public section

open Function
open scoped OperatorGroup

/-! ### `StableAddSubgroup`: definition, instances, lattice, closure, and quotients -/

namespace OperatorGroup

/-- An additive subgroup `H` of `B` that is closed under the action of operators `A`. -/
structure StableAddSubgroup (A : Type*) (B : Type*) [AddGroup B] [SMul A B] extends
    AddSubgroup B, SubMulAction A B

/-- Reinterpret a `StableAddSubgroup` as an `AddSubgroup`. -/
add_decl_doc StableAddSubgroup.toAddSubgroup

/-- Reinterpret a `StableAddSubgroup` as a `SubMulAction`. -/
add_decl_doc StableAddSubgroup.toSubMulAction

namespace StableAddSubgroup

section Basic

variable {A B : Type*} [AddGroup B]

instance [SMul A B] : SetLike (StableAddSubgroup A B) B where
  coe H := H.carrier
  coe_injective H K h := by cases H; cases K; congr; exact SetLike.coe_injective h

instance [SMul A B] : PartialOrder (StableAddSubgroup A B) := .ofSetLike (StableAddSubgroup A B)

initialize_simps_projections StableAddSubgroup (carrier → coe, as_prefix coe)

instance [SMul A B] : AddSubgroupClass (StableAddSubgroup A B) B where
  add_mem {H} := H.add_mem'
  zero_mem H := H.zero_mem'
  neg_mem {H} := H.neg_mem'

instance [SMul A B] : SMulMemClass (StableAddSubgroup A B) A B where
  smul_mem {H} a _ h := H.smul_mem' a h

/-- Construct a `StableAddSubgroup` from an element of an `AddSubgroupClass` and
`SMulMemClass`. -/
@[simps]
def ofClass {S : Type*} [SMul A B] [SetLike S B] [AddSubgroupClass S B] [SMulMemClass S A B]
    (s : S) : StableAddSubgroup A B where
  carrier := s
  zero_mem' := zero_mem s
  add_mem' := add_mem
  neg_mem' := neg_mem
  smul_mem' := SMulMemClass.smul_mem

section SMul

variable [SMul A B]

@[simp] lemma carrier_eq_coe (H : StableAddSubgroup A B) : H.carrier = H := rfl

@[simp] lemma mem_toAddSubgroup {H : StableAddSubgroup A B} {x : B} :
    x ∈ H.toAddSubgroup ↔ x ∈ H := Iff.rfl

@[simp] lemma coe_toAddSubgroup (H : StableAddSubgroup A B) : (H.toAddSubgroup : Set B) = H := rfl

lemma toAddSubgroup_injective :
    Function.Injective (toAddSubgroup : StableAddSubgroup A B → AddSubgroup B) :=
  fun _ _ h ↦ SetLike.coe_injective congr(($h : Set B))

@[simp] lemma toAddSubgroup_inj {H K : StableAddSubgroup A B} :
    H.toAddSubgroup = K.toAddSubgroup ↔ H = K := toAddSubgroup_injective.eq_iff

@[simp] lemma toAddSubgroup_le {H K : StableAddSubgroup A B} :
    H.toAddSubgroup ≤ K.toAddSubgroup ↔ H ≤ K := Iff.rfl

@[simp] lemma mem_toSubMulAction {H : StableAddSubgroup A B} {x : B} :
    x ∈ H.toSubMulAction ↔ x ∈ H := Iff.rfl

@[simp] lemma coe_toSubMulAction (H : StableAddSubgroup A B) :
    (H.toSubMulAction : Set B) = H := rfl

@[simp] lemma mem_mk {S : AddSubgroup B} {x : B} (h) :
    x ∈ (⟨S, h⟩ : StableAddSubgroup A B) ↔ x ∈ S := Iff.rfl

@[simp] lemma coe_set_mk (S : AddSubgroup B) (h) :
    ((⟨S, h⟩ : StableAddSubgroup A B) : Set B) = S := rfl

@[simp] lemma eta {H : StableAddSubgroup A B} (h) :
    ({ H with smul_mem' := h } : StableAddSubgroup A B) = H := rfl

@[ext] lemma ext {H K : StableAddSubgroup A B} (h : ∀ x, x ∈ H ↔ x ∈ K) : H = K := SetLike.ext h

/-- Copy of a `StableAddSubgroup` with a new `carrier` equal to the old one. -/
@[simps coe toAddSubgroup]
protected def copy (H : StableAddSubgroup A B) (s : Set B) (hs : s = ↑H) :
    StableAddSubgroup A B :=
  { H.toAddSubgroup.copy s hs with carrier := s, smul_mem' := by simpa [hs] using H.smul_mem' }

lemma copy_eq (H : StableAddSubgroup A B) (s : Set B) (hs : s = ↑H) : H.copy s hs = H :=
  SetLike.coe_injective hs

lemma isStable (H : StableAddSubgroup A B) : Set.IsStable A (H : Set B) :=
  fun a _ hx ↦ SMulMemClass.smul_mem a hx

/-- The inclusion `H →+ B` of a `StableAddSubgroup A B`. -/
def subtype (H : StableAddSubgroup A B) : H →+ B := AddSubgroupClass.subtype H

@[simp] lemma coe_subtype (H : StableAddSubgroup A B) : (H.subtype : H → B) = Subtype.val := rfl

end SMul

instance smulZeroClass [SMulZeroClass A B] (H : StableAddSubgroup A B) : SMulZeroClass A H :=
  Subtype.coe_injective.smulZeroClass H.subtype.toZeroHom (SetLike.val_smul H)

instance zeroSMulClass [Zero A] [SMul A B] [ZeroSMulClass A B] (H : StableAddSubgroup A B) :
    ZeroSMulClass A H where zero_smul x := Subtype.ext (ZeroSMulClass.zero_smul (x : B))

instance distribSMul [DistribSMul A B] (H : StableAddSubgroup A B) : DistribSMul A H :=
  Subtype.coe_injective.distribSMul H.subtype (SetLike.val_smul H)

instance rightDistribSMul [Add A] [SMul A B] [RightDistribSMul A B] (H : StableAddSubgroup A B) :
    RightDistribSMul A H where
  add_smul a₁ a₂ x := Subtype.ext (RightDistribSMul.add_smul' a₁ a₂ (x : B))

instance distribMulAction {M : Type*} [Monoid M] [DistribMulAction M B]
    (H : StableAddSubgroup M B) : DistribMulAction M H :=
  Subtype.coe_injective.distribMulAction H.subtype (SetLike.val_smul H)

instance module {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (H : StableAddSubgroup R M) : Module R H where
  add_smul r s x := Subtype.ext (add_smul r s (x : M))
  zero_smul x := Subtype.ext (zero_smul R (x : M))

end Basic

/-! #### Complete lattice on `StableAddSubgroup` -/

section Lattice

variable {A B : Type*} [AddGroup B]

section SMul

variable [SMul A B]

instance : Top (StableAddSubgroup A B) := ⟨⟨⊤, fun _ _ _ ↦ AddSubgroup.mem_top _⟩⟩

instance : Min (StableAddSubgroup A B) :=
  ⟨fun H K ↦ ⟨H.toAddSubgroup ⊓ K.toAddSubgroup, fun a _ ⟨hxH, hxK⟩ ↦
    ⟨H.smul_mem' a hxH, K.smul_mem' a hxK⟩⟩⟩

instance : InfSet (StableAddSubgroup A B) :=
  ⟨fun S ↦ ⟨sInf (toAddSubgroup '' S), fun a _ hx ↦ AddSubgroup.mem_sInf.2 fun _ ⟨H, hH, hHK⟩ ↦
    hHK ▸ H.smul_mem' a (AddSubgroup.mem_sInf.1 hx H.toAddSubgroup ⟨H, hH, rfl⟩)⟩⟩

@[simp] lemma toAddSubgroup_top : (⊤ : StableAddSubgroup A B).toAddSubgroup = ⊤ := rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : StableAddSubgroup A B) : Set B) = Set.univ := rfl

@[simp] lemma mem_top (x : B) : x ∈ (⊤ : StableAddSubgroup A B) := Set.mem_univ x

@[simp] lemma toAddSubgroup_inf (H K : StableAddSubgroup A B) :
    (H ⊓ K).toAddSubgroup = H.toAddSubgroup ⊓ K.toAddSubgroup := rfl

@[simp, norm_cast] lemma coe_inf (H K : StableAddSubgroup A B) :
    ((H ⊓ K : StableAddSubgroup A B) : Set B) = ↑H ∩ ↑K := rfl

@[simp] lemma mem_inf {H K : StableAddSubgroup A B} {x : B} :
    x ∈ H ⊓ K ↔ x ∈ H ∧ x ∈ K := Iff.rfl

@[simp] lemma toAddSubgroup_sInf (S : Set (StableAddSubgroup A B)) :
    (sInf S).toAddSubgroup = sInf (toAddSubgroup '' S) := rfl

@[simp] lemma mem_sInf {S : Set (StableAddSubgroup A B)} {x : B} :
    x ∈ sInf S ↔ ∀ H ∈ S, x ∈ H := by simp [← mem_toAddSubgroup, AddSubgroup.mem_sInf]

@[simp, norm_cast] lemma coe_sInf (S : Set (StableAddSubgroup A B)) :
    ((sInf S : StableAddSubgroup A B) : Set B) = ⋂ H ∈ S, ↑H := by ext x; simp

instance : CompleteLattice (StableAddSubgroup A B) :=
  { completeLatticeOfInf (StableAddSubgroup A B) fun _ ↦
      ⟨fun _ hH _ hx ↦ mem_sInf.1 hx _ hH, fun _ hK _ hx ↦ mem_sInf.2 fun _ hH ↦ hK hH hx⟩ with
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·),
    inf_le_left := fun _ _ _ h ↦ h.1, inf_le_right := fun _ _ _ h ↦ h.2,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩ }

@[simp] lemma toAddSubgroup_iInf {ι : Sort*} (H : ι → StableAddSubgroup A B) :
    (⨅ i, H i).toAddSubgroup = ⨅ i, (H i).toAddSubgroup := by ext x; simp [iInf]

@[simp, norm_cast] lemma coe_iInf {ι : Sort*} (H : ι → StableAddSubgroup A B) :
    ((⨅ i, H i : StableAddSubgroup A B) : Set B) = ⋂ i, ↑(H i) := by ext x; simp [iInf]

@[simp] lemma mem_iInf {ι : Sort*} {H : ι → StableAddSubgroup A B} {x : B} :
    x ∈ ⨅ i, H i ↔ ∀ i, x ∈ H i := by simp [iInf]

lemma mem_iSup_of_directed {ι : Sort*} [Nonempty ι] {H : ι → StableAddSubgroup A B}
    (hdir : Directed (· ≤ ·) H) {x : B} : x ∈ ⨆ i, H i ↔ ∃ i, x ∈ H i := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ le_iSup H i hi⟩
  let L : AddSubgroup B :=
    { carrier := ⋃ i, (H i : Set B)
      zero_mem' := let ⟨i⟩ := ‹Nonempty ι›; Set.mem_iUnion.2 ⟨i, zero_mem (H i)⟩
      neg_mem' := fun hy ↦ by
        rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩; exact Set.mem_iUnion.2 ⟨i, neg_mem hi⟩
      add_mem' := fun hy hz ↦ by
        rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩; rcases Set.mem_iUnion.1 hz with ⟨j, hj⟩
        rcases hdir i j with ⟨k, hik, hjk⟩; exact Set.mem_iUnion.2 ⟨k, add_mem (hik hi) (hjk hj)⟩ }
  have hL : ∀ (a : A) {y : B}, y ∈ L.carrier → a • y ∈ L.carrier := fun a y hy ↦ by
    rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, SMulMemClass.smul_mem a hi⟩
  have hsup : ⨆ i, H i ≤ ⟨L, hL⟩ := iSup_le fun i y hy ↦ Set.mem_iUnion.2 ⟨i, hy⟩
  exact Set.mem_iUnion.1 (hsup hx)

lemma coe_iSup_of_directed {ι : Sort*} [Nonempty ι] {H : ι → StableAddSubgroup A B}
    (hdir : Directed (· ≤ ·) H) : ((⨆ i, H i : StableAddSubgroup A B) : Set B) = ⋃ i, ↑(H i) := by
  ext x; simp [mem_iSup_of_directed hdir]

end SMul

@[simp] lemma toAddSubgroup_bot [SMulZeroClass A B] :
    (⊥ : StableAddSubgroup A B).toAddSubgroup = ⊥ :=
  le_antisymm (bot_le (a := (⟨⊥, fun a _ hx ↦ by simp [AddSubgroup.mem_bot.1 hx]⟩ :
    StableAddSubgroup A B))) bot_le

@[simp, norm_cast] lemma coe_bot [SMulZeroClass A B] :
    ((⊥ : StableAddSubgroup A B) : Set B) = {0} := by
  rw [← coe_toAddSubgroup, toAddSubgroup_bot, AddSubgroup.coe_bot]

@[simp] lemma mem_bot [SMulZeroClass A B] {x : B} : x ∈ (⊥ : StableAddSubgroup A B) ↔ x = 0 := by
  rw [← mem_toAddSubgroup, toAddSubgroup_bot, AddSubgroup.mem_bot]

@[simp] lemma toAddSubgroup_sup [DistribSMul A B] (H K : StableAddSubgroup A B) :
    (H ⊔ K).toAddSubgroup = H.toAddSubgroup ⊔ K.toAddSubgroup := by
  let L : AddSubgroup B := H.toAddSubgroup ⊔ K.toAddSubgroup
  have hL : ∀ (a : A) {x : B}, x ∈ L → a • x ∈ L := fun a x hx ↦
    (sup_le (fun _ hy ↦ AddSubgroup.mem_sup_left (H.smul_mem' a hy))
      (fun _ hy ↦ AddSubgroup.mem_sup_right (K.smul_mem' a hy)) :
      L ≤ L.comap (DistribSMul.toAddMonoidHom B a)) hx
  have hsup : H ⊔ K ≤ (⟨L, hL⟩ : StableAddSubgroup A B) :=
    sup_le (fun _ hx ↦ AddSubgroup.mem_sup_left hx) (fun _ hx ↦ AddSubgroup.mem_sup_right hx)
  exact le_antisymm (fun _ hx ↦ hsup hx)
    (sup_le (toAddSubgroup_le.2 le_sup_left) (toAddSubgroup_le.2 le_sup_right))

@[simp] lemma toAddSubgroup_sSup [DistribSMul A B] (S : Set (StableAddSubgroup A B)) :
    (sSup S).toAddSubgroup = sSup (toAddSubgroup '' S) := by
  let L : AddSubgroup B := sSup (toAddSubgroup '' S)
  have hL : ∀ (a : A) {x : B}, x ∈ L → a • x ∈ L := fun a x hx ↦
    (sSup_le fun _ ⟨H, hH, hHK⟩ _ hy ↦
      (le_sSup (s := toAddSubgroup '' S) ⟨H, hH, rfl⟩ : H.toAddSubgroup ≤ L)
        (H.smul_mem' a (hHK ▸ hy)) :
      L ≤ L.comap (DistribSMul.toAddMonoidHom B a)) hx
  have hsSup : sSup S ≤ (⟨L, hL⟩ : StableAddSubgroup A B) := sSup_le fun H hH _ hx ↦
    (le_sSup (s := toAddSubgroup '' S) ⟨H, hH, rfl⟩ : H.toAddSubgroup ≤ L) hx
  exact le_antisymm (fun _ hx ↦ hsSup hx)
    (sSup_le fun _ ⟨H, hH, hHK⟩ ↦ hHK ▸ toAddSubgroup_le.2 (le_sSup hH))

@[simp] lemma toAddSubgroup_iSup [DistribSMul A B] {ι : Sort*} (H : ι → StableAddSubgroup A B) :
    (⨆ i, H i).toAddSubgroup = ⨆ i, (H i).toAddSubgroup := by
  rw [iSup, toAddSubgroup_sSup, ← Set.range_comp, iSup, Function.comp_def]

end Lattice

/-! #### Closure operator and elementwise descriptions -/

section Closure

variable {A B : Type*} [AddGroup B]

section SMul

variable [SMul A B]

variable (A) in
/-- The smallest `A`-stable additive subgroup of `B` containing a subset `s : Set B`. -/
def closure (s : Set B) : StableAddSubgroup A B := sInf { K : StableAddSubgroup A B | s ⊆ K }

lemma closure_def (s : Set B) : closure A s = sInf { K : StableAddSubgroup A B | s ⊆ K } := rfl

lemma mem_closure {s : Set B} {x : B} :
    x ∈ closure A s ↔ ∀ K : StableAddSubgroup A B, s ⊆ K → x ∈ K := mem_sInf

@[simp] lemma subset_closure {s : Set B} : s ⊆ closure A s :=
  fun _ hx ↦ mem_closure.2 fun _ hK ↦ hK hx

lemma mem_closure_of_mem {s : Set B} {x : B} (hx : x ∈ s) : x ∈ closure A s := subset_closure hx

@[simp] lemma closure_le {s : Set B} {K : StableAddSubgroup A B} : closure A s ≤ K ↔ s ⊆ K :=
  ⟨subset_closure.trans, fun h _ hx ↦ mem_closure.1 hx K h⟩

lemma closure_eq_of_le {s : Set B} {K : StableAddSubgroup A B} (h₁ : s ⊆ K)
    (h₂ : K ≤ closure A s) : closure A s = K := le_antisymm (closure_le.2 h₁) h₂

@[gcongr] lemma closure_mono {s t : Set B} (h : s ⊆ t) : closure A s ≤ closure A t :=
  closure_le.2 (h.trans subset_closure)

variable (A B) in
/-- Galois insertion between `StableAddSubgroup.closure A` and
`(↑) : StableAddSubgroup A B → Set B`. -/
noncomputable def gi : GaloisInsertion (closure A : Set B → StableAddSubgroup A B) (↑) where
  choice s _ := closure A s
  gc _ _ := closure_le
  le_l_u _ := subset_closure
  choice_eq _ _ := rfl

@[simp] lemma closure_eq (K : StableAddSubgroup A B) : closure A (K : Set B) = K :=
  (gi A B).l_u_eq K

@[simp] lemma closure_empty : closure A (∅ : Set B) = ⊥ := (gi A B).gc.l_bot

@[simp] lemma closure_univ : closure A (Set.univ : Set B) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ subset_closure trivial

lemma closure_union (s t : Set B) : closure A (s ∪ t) = closure A s ⊔ closure A t :=
  (gi A B).gc.l_sup

lemma sup_eq_closure (H K : StableAddSubgroup A B) : H ⊔ K = closure A ((H : Set B) ∪ K) := by
  rw [closure_union, closure_eq, closure_eq]

lemma closure_iUnion {ι : Sort*} (s : ι → Set B) :
    closure A (⋃ i, s i) = ⨆ i, closure A (s i) := (gi A B).gc.l_iSup

lemma iSup_eq_closure {ι : Sort*} (H : ι → StableAddSubgroup A B) :
    ⨆ i, H i = closure A (⋃ i, (H i : Set B)) := by simp_rw [closure_iUnion, closure_eq]

@[elab_as_elim]
lemma closure_induction {s : Set B} {p : (x : B) → x ∈ closure A s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_closure_of_mem hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (neg : ∀ x hx, p x hx → p (-x) (neg_mem hx))
    (smul : ∀ (a : A) x hx, p x hx → p (a • x) (SMulMemClass.smul_mem a hx))
    {x : B} (hx : x ∈ closure A s) : p x hx := by
  let K : StableAddSubgroup A B :=
    { carrier := { y | ∃ hy : y ∈ closure A s, p y hy }
      zero_mem' := ⟨zero_mem _, zero⟩
      add_mem' := fun ⟨hx', hpx⟩ ⟨hy', hpy⟩ ↦ ⟨add_mem hx' hy', add _ _ hx' hy' hpx hpy⟩
      neg_mem' := fun ⟨hx', hpx⟩ ↦ ⟨neg_mem hx', neg _ hx' hpx⟩
      smul_mem' := fun a _ ⟨hx', hpx⟩ ↦ ⟨SMulMemClass.smul_mem a hx', smul a _ hx' hpx⟩ }
  exact ((closure_le (K := K)).2 fun y hy ↦ ⟨mem_closure_of_mem hy, mem y hy⟩) hx |>.2

lemma stableClosure_subset_closure (s : Set B) : Set.stableClosure A s ⊆ closure A s :=
  Set.stableClosure_minimal subset_closure (closure A s).isStable

lemma closure_eq_closure_stableClosure (s : Set B) :
    closure A s = closure A (Set.stableClosure A s) :=
  le_antisymm (closure_mono (Set.subset_stableClosure s))
    (closure_le.2 (stableClosure_subset_closure s))

end SMul

lemma toAddSubgroup_closure [DistribSMul A B] (s : Set B) :
    (closure A s).toAddSubgroup = AddSubgroup.closure (Set.stableClosure A s) := by
  let P : AddSubgroup B := AddSubgroup.closure (Set.stableClosure A s)
  have hP : ∀ (a : A) {x : B}, x ∈ P → a • x ∈ P := fun a x hx ↦
    ((AddSubgroup.closure_le (P.comap (DistribSMul.toAddMonoidHom B a))).2 fun y hy ↦
      AddSubgroup.subset_closure (Set.smul_mem_stableClosure a hy)) hx
  exact le_antisymm
    ((closure_le (K := ⟨P, hP⟩)).2 ((Set.subset_stableClosure s).trans AddSubgroup.subset_closure))
    ((AddSubgroup.closure_le _).2 (stableClosure_subset_closure s))

/-- Elementwise sum characterization of `StableAddSubgroup.closure A s`: $x \in \langle s \rangle$
iff $x$ is a finite sum of elements of $\overline{s} \cup (-\overline{s})$. -/
lemma mem_closure_iff_exists_list_sum [DistribSMul A B] {s : Set B} {x : B} :
    x ∈ closure A s ↔
      ∃ l : List B, (∀ b ∈ l, b ∈ Set.stableClosure A s ∨ -b ∈ Set.stableClosure A s) ∧
        l.sum = x := by
  rw [← mem_toAddSubgroup, toAddSubgroup_closure]
  constructor
  · intro hx
    rw [← AddSubgroup.mem_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid] at hx
    rcases AddSubmonoid.exists_list_of_mem_closure hx with ⟨l, hl, rfl⟩
    exact ⟨l, fun b hb ↦ by simpa [Set.mem_neg] using hl b hb, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    refine list_sum_mem fun b hb ↦ (hl b hb).elim (fun hb' ↦ AddSubgroup.subset_closure hb')
      fun hb' ↦ by simpa using AddSubgroup.neg_mem _ (AddSubgroup.subset_closure hb')

/-- Nonempty-sum characterization of `StableAddSubgroup.closure A s` when `s.Nonempty`. -/
lemma mem_closure_iff_exists_ne_nil_list_sum [DistribSMul A B] {s : Set B}
    (hs : s.Nonempty) {x : B} :
    x ∈ closure A s ↔
      ∃ l : List B, l ≠ [] ∧
        (∀ b ∈ l, b ∈ Set.stableClosure A s ∨ -b ∈ Set.stableClosure A s) ∧ l.sum = x := by
  rw [mem_closure_iff_exists_list_sum]
  refine ⟨fun ⟨l, hl, hsum⟩ ↦ ?_, fun ⟨l, _, hl, hsum⟩ ↦ ⟨l, hl, hsum⟩⟩
  cases l with
  | nil =>
    rcases hs with ⟨y, hy⟩
    refine ⟨[y, -y], by simp, fun b hb ↦ ?_, by simpa using hsum⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Or.inl (Set.mem_stableClosure_of_mem hy)
    · exact Or.inr (by simpa using Set.mem_stableClosure_of_mem hy)
  | cons a l => exact ⟨a :: l, by simp, hl, hsum⟩

end Closure

/-- Finite `ℤ`-linear-combination description of `StableAddSubgroup.closure A s` in an abelian
additive operator group: $x \in \langle s \rangle$ iff $x = \sum_{i < m} k_i \cdot y_i$ with
$k_i \in \mathbb{Z}$ and $y_i \in A^{n_i} s$. -/
lemma mem_closure_iff_exists_finset_sum_zsmul_iterSmul {A B : Type*} [AddCommGroup B]
    [DistribSMul A B] {s : Set B} {x : B} :
    x ∈ closure A s ↔
      ∃ (m : ℕ) (k : Fin m → ℤ) (n : Fin m → ℕ) (y : Fin m → B),
        (∀ i, y i ∈ Set.iterSmul A (n i) s) ∧ (∑ i, k i • y i) = x := by
  constructor
  · intro hx
    rcases mem_closure_iff_exists_list_sum.1 hx with ⟨l, hl, rfl⟩; clear hx
    induction l with
    | nil => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
    | cons a l ih =>
      rcases ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) with ⟨m, k, n, y, hy, hsum⟩
      have ha : ∃ (k₀ : ℤ) (n₀ : ℕ) (y₀ : B), y₀ ∈ Set.iterSmul A n₀ s ∧ k₀ • y₀ = a := by
        rcases hl a List.mem_cons_self with ha | ha <;>
          rcases Set.mem_stableClosure_iff_exists_iterSmul.1 ha with ⟨n₀, hn₀⟩
        · exact ⟨1, n₀, a, hn₀, one_zsmul a⟩
        · exact ⟨-1, n₀, -a, hn₀, by simp⟩
      rcases ha with ⟨k₀, n₀, y₀, hy₀, hky⟩
      refine ⟨m + 1, Fin.cons k₀ k, Fin.cons n₀ n, Fin.cons y₀ y, Fin.cases hy₀ hy, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hky, hsum, List.sum_cons]
  · rintro ⟨m, k, n, y, hy, rfl⟩
    refine sum_mem fun i _ ↦ zsmul_mem ?_ (k i)
    exact stableClosure_subset_closure s (Set.mem_stableClosure_iff_exists_iterSmul.2 ⟨n i, hy i⟩)

/-! #### Finite generation (`FG`) -/

section FG

variable {A B : Type*} [AddGroup B] [SMul A B]

/-- A `StableAddSubgroup` is finitely generated if it is the stable closure of a finite subset. -/
def FG (H : StableAddSubgroup A B) : Prop := ∃ s : Finset B, closure A (s : Set B) = H

lemma fg_def {H : StableAddSubgroup A B} : H.FG ↔ ∃ s : Set B, s.Finite ∧ closure A s = H :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, s.finite_toSet, hs⟩, fun ⟨s, hs, h⟩ ↦ ⟨hs.toFinset, by simpa using h⟩⟩

lemma fg_iff {H : StableAddSubgroup A B} : H.FG ↔ ∃ s : Finset B, closure A (s : Set B) = H :=
  Iff.rfl

@[simp] lemma fg_bot : (⊥ : StableAddSubgroup A B).FG := ⟨∅, by simp⟩

@[simp] lemma fg_closure (s : Finset B) : (closure A (s : Set B)).FG := ⟨s, rfl⟩

lemma fg_closure_finite {s : Set B} (hs : s.Finite) : (closure A s).FG := fg_def.2 ⟨s, hs, rfl⟩

lemma FG.sup {H K : StableAddSubgroup A B} (hH : H.FG) (hK : K.FG) : (H ⊔ K).FG := by
  classical
  rcases hH with ⟨s, rfl⟩; rcases hK with ⟨t, rfl⟩
  exact ⟨s ∪ t, by simp [closure_union]⟩

lemma FG.finset_sup {ι : Type*} (s : Finset ι) (H : ι → StableAddSubgroup A B)
    (hH : ∀ i ∈ s, (H i).FG) : (s.sup H).FG :=
  Finset.sup_induction fg_bot (fun _ ha _ hb ↦ ha.sup hb) hH

lemma FG.biSup_finset {ι : Type*} (s : Finset ι) (H : ι → StableAddSubgroup A B)
    (hH : ∀ i ∈ s, (H i).FG) : (⨆ i ∈ s, H i).FG := by
  simpa only [Finset.sup_eq_iSup] using finset_sup s H hH

lemma FG.biSup {ι : Type*} {s : Set ι} (hs : s.Finite) (H : ι → StableAddSubgroup A B)
    (hH : ∀ i ∈ s, (H i).FG) : (⨆ i ∈ s, H i).FG := by
  simpa using biSup_finset hs.toFinset H (by simpa)

lemma FG.iSup {ι : Sort*} [Finite ι] (H : ι → StableAddSubgroup A B)
    (hH : ∀ i, (H i).FG) : (⨆ i, H i).FG := by
  simpa [iSup_plift_down] using biSup Set.finite_univ (H ∘ PLift.down) fun i _ ↦ hH i.down

end FG

/-! #### Normality, `comap`, `map`, and `addSubgroupOf` -/

section NormalAndMap

variable {A B C D : Type*} [AddGroup B] [AddGroup C] [AddGroup D]

/-- A `StableAddSubgroup` is normal if its underlying `AddSubgroup` is normal in `B`. -/
abbrev Normal [SMul A B] (N : StableAddSubgroup A B) : Prop := N.toAddSubgroup.Normal

section SMul

variable [SMul A B] [SMul A C] [SMul A D]

lemma normal_iff {N : StableAddSubgroup A B} : N.Normal ↔ N.toAddSubgroup.Normal := Iff.rfl

lemma Normal.conj_mem {N : StableAddSubgroup A B} (hN : N.Normal) (x : B) (hx : x ∈ N) (g : B) :
    g + x + -g ∈ N := @AddSubgroup.Normal.conj_mem B _ N.toAddSubgroup hN x hx g

instance normal_of_isAddCommutative [IsAddCommutative B] (N : StableAddSubgroup A B) : N.Normal :=
  AddSubgroup.normal_of_isAddCommutative N.toAddSubgroup

instance normal_top : (⊤ : StableAddSubgroup A B).Normal := by
  rw [normal_iff, toAddSubgroup_top]; infer_instance

instance normal_inf (H K : StableAddSubgroup A B) [H.Normal] [K.Normal] : (H ⊓ K).Normal := by
  rw [normal_iff, toAddSubgroup_inf]; infer_instance

lemma normal_iInf {ι : Sort*} {H : ι → StableAddSubgroup A B} (hH : ∀ i, (H i).Normal) :
    (⨅ i, H i).Normal := by
  rw [normal_iff, toAddSubgroup_iInf]; exact AddSubgroup.normal_iInf_normal hH

/-- Preimage of a `StableAddSubgroup` under an `A`-equivariant additive homomorphism. -/
def comap (f : B →+ C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableAddSubgroup A C) : StableAddSubgroup A B where
  toAddSubgroup := H.toAddSubgroup.comap f
  smul_mem' a b hb := by change f (a • b) ∈ H; rw [hf]; exact SMulMemClass.smul_mem a hb

/-- Preimage of a `StableAddSubgroup` under a general `A`-stable additive homomorphism. -/
def comap' (f : B →+ C) (hf : ∀ (a : A) (b : B), ∃ a' : A, f (a • b) = a' • f b)
    (H : StableAddSubgroup A C) : StableAddSubgroup A B where
  toAddSubgroup := H.toAddSubgroup.comap f
  smul_mem' a b hb := by
    rcases hf a b with ⟨a', ha'⟩; change f (a • b) ∈ H; rw [ha']
    exact SMulMemClass.smul_mem a' hb

/-- Image of a `StableAddSubgroup` under an `A`-equivariant additive homomorphism. -/
def map (f : B →+ C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableAddSubgroup A B) : StableAddSubgroup A C where
  toAddSubgroup := H.toAddSubgroup.map f
  smul_mem' a _ := by rintro ⟨b, hb, rfl⟩; exact ⟨a • b, H.smul_mem' a hb, hf a b⟩

section EquivHom

variable (f : B →+ C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)

@[simp] lemma toAddSubgroup_comap (H : StableAddSubgroup A C) :
    (H.comap f hf).toAddSubgroup = H.toAddSubgroup.comap f := rfl

@[simp, norm_cast] lemma coe_comap (H : StableAddSubgroup A C) :
    ((H.comap f hf : StableAddSubgroup A B) : Set B) = f ⁻¹' H := rfl

@[simp] lemma comap_top : (⊤ : StableAddSubgroup A C).comap f hf = ⊤ :=
  toAddSubgroup_injective (AddSubgroup.comap_top f)

lemma comap_inf (H K : StableAddSubgroup A C) :
    (H ⊓ K).comap f hf = H.comap f hf ⊓ K.comap f hf := rfl

@[simp] lemma toAddSubgroup_map (H : StableAddSubgroup A B) :
    (H.map f hf).toAddSubgroup = H.toAddSubgroup.map f := rfl

@[simp, norm_cast] lemma coe_map (H : StableAddSubgroup A B) :
    ((H.map f hf : StableAddSubgroup A C) : Set C) = f '' H := rfl

lemma gc_map_comap : GaloisConnection (map f hf) (comap f hf) := fun _ _ ↦ Set.image_subset_iff

lemma map_top_of_surjective (hsurj : Function.Surjective f) :
    (⊤ : StableAddSubgroup A B).map f hf = ⊤ :=
  toAddSubgroup_injective (AddSubgroup.map_top_of_surjective f hsurj)

lemma map_comap_le (H : StableAddSubgroup A C) : (H.comap f hf).map f hf ≤ H :=
  (gc_map_comap f hf).l_u_le _

lemma le_comap_map (H : StableAddSubgroup A B) : H ≤ (H.map f hf).comap f hf :=
  (gc_map_comap f hf).le_u_l _

lemma map_comap_eq_self {H : StableAddSubgroup A C} (h : H.toAddSubgroup ≤ f.range) :
    (H.comap f hf).map f hf = H := toAddSubgroup_injective (AddSubgroup.map_comap_eq_self h)

end EquivHom

section EquivHomImplicit

variable {f : B →+ C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}

@[simp] lemma mem_comap {H : StableAddSubgroup A C} {x : B} : x ∈ H.comap f hf ↔ f x ∈ H := Iff.rfl

@[gcongr] lemma comap_mono {H K : StableAddSubgroup A C} (h : H ≤ K) :
    H.comap f hf ≤ K.comap f hf := Set.preimage_mono h

@[simp] lemma mem_map {H : StableAddSubgroup A B} {y : C} :
    y ∈ H.map f hf ↔ ∃ x ∈ H, f x = y := Iff.rfl

@[gcongr] lemma map_mono {H K : StableAddSubgroup A B} (h : H ≤ K) :
    H.map f hf ≤ K.map f hf := Set.image_mono h

lemma map_le_iff_le_comap {H : StableAddSubgroup A B} {K : StableAddSubgroup A C} :
    H.map f hf ≤ K ↔ H ≤ K.comap f hf := Set.image_subset_iff

lemma map_comap_eq_self_of_surjective (hsurj : Function.Surjective f) (H : StableAddSubgroup A C) :
    (H.comap f hf).map f hf = H :=
  map_comap_eq_self f hf (le_top.trans_eq (f.range_eq_top_of_surjective hsurj).symm)

lemma comap_le_comap_of_surjective (hsurj : Function.Surjective f) {H K : StableAddSubgroup A C} :
    H.comap f hf ≤ K.comap f hf ↔ H ≤ K := AddSubgroup.comap_le_comap_of_surjective hsurj

lemma FG.map {H : StableAddSubgroup A B} (hH : H.FG) : (H.map f hf).FG := by
  classical
  rcases hH with ⟨s, rfl⟩
  refine ⟨s.image f, le_antisymm (closure_le.2 ?_) (map_le_iff_le_comap.2 (closure_le.2 fun x hx ↦
    mem_comap.2 (subset_closure (Finset.mem_image_of_mem f hx))))⟩
  simp only [Finset.coe_image]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, subset_closure hx, rfl⟩

end EquivHomImplicit

@[simp] lemma toAddSubgroup_comap' (f : B →+ C)
    (hf : ∀ (a : A) (b : B), ∃ a' : A, f (a • b) = a' • f b) (H : StableAddSubgroup A C) :
    (H.comap' f hf).toAddSubgroup = H.toAddSubgroup.comap f := rfl

@[simp] lemma mem_comap' {f : B →+ C} {hf : ∀ (a : A) (b : B), ∃ a' : A, f (a • b) = a' • f b}
    {H : StableAddSubgroup A C} {x : B} : x ∈ H.comap' f hf ↔ f x ∈ H := Iff.rfl

@[simp] lemma comap_id (H : StableAddSubgroup A B) :
    H.comap (AddMonoidHom.id B) (fun _ _ ↦ rfl) = H := by ext; rfl

lemma comap_comap (H : StableAddSubgroup A D) (g : C →+ D)
    (hg : ∀ (a : A) (c : C), g (a • c) = a • g c) (f : B →+ C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) :
    (H.comap g hg).comap f hf = H.comap (g.comp f) (fun a b ↦ by simp [hf, hg]) := rfl

lemma comap_iInf {ι : Sort*} (f : B →+ C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : ι → StableAddSubgroup A C) : (⨅ i, H i).comap f hf = ⨅ i, (H i).comap f hf := by
  ext; simp

lemma Normal.comap {N : StableAddSubgroup A C} (hN : N.Normal) (f : B →+ C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) : (N.comap f hf).Normal :=
  AddSubgroup.Normal.comap hN f

@[simp] lemma map_id (H : StableAddSubgroup A B) :
    H.map (AddMonoidHom.id B) (fun _ _ ↦ rfl) = H := SetLike.coe_injective (Set.image_id _)

lemma map_map (g : C →+ D) (hg : ∀ (a : A) (c : C), g (a • c) = a • g c) (f : B →+ C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) (H : StableAddSubgroup A B) :
    (H.map f hf).map g hg = H.map (g.comp f) (fun a b ↦ by simp [hf, hg]) :=
  SetLike.coe_injective (Set.image_image _ _ _)

/-- View `H ⊓ K` as a `StableAddSubgroup` of `K`. -/
def addSubgroupOf (H K : StableAddSubgroup A B) : StableAddSubgroup A K :=
  H.comap K.subtype fun _ _ ↦ rfl

@[simp] lemma toAddSubgroup_addSubgroupOf (H K : StableAddSubgroup A B) :
    (H.addSubgroupOf K).toAddSubgroup = H.toAddSubgroup.addSubgroupOf K.toAddSubgroup := rfl

@[simp] lemma mem_addSubgroupOf {H K : StableAddSubgroup A B} {x : K} :
    x ∈ H.addSubgroupOf K ↔ (x : B) ∈ H := Iff.rfl

@[simp] lemma addSubgroupOf_map_subtype (H K : StableAddSubgroup A B) :
    (H.addSubgroupOf K).map K.subtype (fun _ _ ↦ rfl) = H ⊓ K :=
  toAddSubgroup_injective (AddSubgroup.addSubgroupOf_map_subtype H.toAddSubgroup K.toAddSubgroup)

lemma map_addSubgroupOf_eq_of_le {H K : StableAddSubgroup A B} (h : H ≤ K) :
    (H.addSubgroupOf K).map K.subtype (fun _ _ ↦ rfl) = H := by
  rw [addSubgroupOf_map_subtype, inf_eq_left.2 h]

@[simp] lemma addSubgroupOf_self (H : StableAddSubgroup A B) : H.addSubgroupOf H = ⊤ :=
  toAddSubgroup_injective (AddSubgroup.addSubgroupOf_self H.toAddSubgroup)

end SMul

instance normal_bot [SMulZeroClass A B] : (⊥ : StableAddSubgroup A B).Normal := by
  rw [normal_iff, toAddSubgroup_bot]; infer_instance

lemma map_sup [DistribSMul A B] [DistribSMul A C] (f : B →+ C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) (H K : StableAddSubgroup A B) :
    (H ⊔ K).map f hf = H.map f hf ⊔ K.map f hf := (gc_map_comap f hf).l_sup

lemma map_iSup [DistribSMul A B] [DistribSMul A C] {ι : Sort*} (f : B →+ C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) (H : ι → StableAddSubgroup A B) :
    (⨆ i, H i).map f hf = ⨆ i, (H i).map f hf := (gc_map_comap f hf).l_iSup

@[simp] lemma map_bot [SMulZeroClass A B] [SMulZeroClass A C] (f : B →+ C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) :
    (⊥ : StableAddSubgroup A B).map f hf = ⊥ := (gc_map_comap f hf).l_bot

end NormalAndMap

end StableAddSubgroup

end OperatorGroup

/-! #### Quotient actions and lattice correspondence (`QuotientAddGroup`) -/

section QuotientAddGroup

open OperatorGroup
open scoped OperatorGroup

variable {A B : Type*} [AddGroup B] [DistribSMul A B]

/-- Scalar action of `A` on `B ⧸ N` induced by an `A`-stable additive subgroup `N ≤ B`. -/
@[instance_reducible]
def QuotientAddGroup.smul (N : AddSubgroup B) (hN : Set.IsStable A (N : Set B)) :
    SMul A (B ⧸ N) where
  smul a := Quotient.map' (a • ·) fun b₁ b₂ h ↦ by
    rw [QuotientAddGroup.leftRel_apply] at h ⊢
    simpa [smul_add, smul_neg] using hN.smul_mem a h

/-- Induced `DistribSMul A (B ⧸ N)` when `N` is a normal `A`-stable additive subgroup of `B`. -/
@[instance_reducible]
def QuotientAddGroup.distribSMul (N : AddSubgroup B) [N.Normal]
    (hN : Set.IsStable A (N : Set B)) : DistribSMul A (B ⧸ N) :=
  let _ : SMul A (B ⧸ N) := QuotientAddGroup.smul N hN
  { smul_zero := fun a ↦ congr_arg QuotientAddGroup.mk (smul_zero a)
    smul_add := fun a ↦ Quotient.ind₂' fun b₁ b₂ ↦
      congr_arg QuotientAddGroup.mk (smul_add a b₁ b₂) }

lemma QuotientAddGroup.rightDistribSMul [Add A] [RightDistribSMul A B] (N : AddSubgroup B)
    [N.Normal] (hN : Set.IsStable A (N : Set B)) :
    @RightDistribSMul A (B ⧸ N) _ _ (QuotientAddGroup.smul N hN) :=
  let _ : SMul A (B ⧸ N) := QuotientAddGroup.smul N hN
  ⟨fun a₁ a₂ ↦ Quotient.ind' fun b ↦
    congr_arg QuotientAddGroup.mk (RightDistribSMul.add_smul' a₁ a₂ b)⟩

lemma QuotientAddGroup.zeroSMulClass [Zero A] [ZeroSMulClass A B] (N : AddSubgroup B)
    [N.Normal] (hN : Set.IsStable A (N : Set B)) :
    @ZeroSMulClass A (B ⧸ N) _ _ (QuotientAddGroup.smul N hN) :=
  let _ : SMul A (B ⧸ N) := QuotientAddGroup.smul N hN
  ⟨Quotient.ind' fun b ↦ congr_arg QuotientAddGroup.mk (ZeroSMulClass.zero_smul b)⟩

namespace OperatorGroup

namespace StableAddSubgroup

/-- Scoped operator action of `A` on the quotient `B ⧸ N.toAddSubgroup`. -/
@[instance_reducible]
def quotientSMul (N : StableAddSubgroup A B) : SMul A (B ⧸ N.toAddSubgroup) :=
  QuotientAddGroup.smul N.toAddSubgroup N.isStable

scoped[OperatorGroup] attribute [instance] StableAddSubgroup.quotientSMul

open scoped OperatorGroup

lemma quotient_smul_mk (N : StableAddSubgroup A B) (a : A) (b : B) :
    (a • QuotientAddGroup.mk b : B ⧸ N.toAddSubgroup) = QuotientAddGroup.mk (a • b) := rfl

lemma quotient_smul_coe (N : StableAddSubgroup A B) (a : A) (b : B) :
    a • (b : B ⧸ N.toAddSubgroup) = (↑(a • b) : B ⧸ N.toAddSubgroup) := rfl

scoped[OperatorGroup] attribute [simp]
  StableAddSubgroup.quotient_smul_mk StableAddSubgroup.quotient_smul_coe

/-- Scoped distributive action of `A` on `B ⧸ N.toAddSubgroup`. -/
@[instance_reducible]
def quotientDistribSMul (N : StableAddSubgroup A B) [N.Normal] :
    DistribSMul A (B ⧸ N.toAddSubgroup) where
  smul_zero a := congr_arg QuotientAddGroup.mk (smul_zero a)
  smul_add a := Quotient.ind₂' fun b₁ b₂ ↦ congr_arg QuotientAddGroup.mk (smul_add a b₁ b₂)

scoped[OperatorGroup] attribute [instance] StableAddSubgroup.quotientDistribSMul

/-- Scoped right-distributive scalar action on `B ⧸ N.toAddSubgroup`. -/
theorem quotientRightDistribSMul [Add A] [RightDistribSMul A B]
    (N : StableAddSubgroup A B) [N.Normal] : RightDistribSMul A (B ⧸ N.toAddSubgroup) :=
  QuotientAddGroup.rightDistribSMul N.toAddSubgroup N.isStable

scoped[OperatorGroup] attribute [instance] StableAddSubgroup.quotientRightDistribSMul

/-- Scoped zero-preserving scalar action on `B ⧸ N.toAddSubgroup`. -/
theorem quotientZeroSMulClass [Zero A] [ZeroSMulClass A B]
    (N : StableAddSubgroup A B) [N.Normal] : ZeroSMulClass A (B ⧸ N.toAddSubgroup) :=
  QuotientAddGroup.zeroSMulClass N.toAddSubgroup N.isStable

scoped[OperatorGroup] attribute [instance] StableAddSubgroup.quotientZeroSMulClass

open scoped OperatorGroup

lemma quotient_smul_mk' (N : StableAddSubgroup A B) [N.Normal] (a : A) (b : B) :
    a • QuotientAddGroup.mk' N.toAddSubgroup b = QuotientAddGroup.mk' N.toAddSubgroup (a • b) :=
  rfl

lemma le_comap_mk' (N : StableAddSubgroup A B) [N.Normal]
    (H : StableAddSubgroup A (B ⧸ N.toAddSubgroup)) :
    N ≤ H.comap (QuotientAddGroup.mk' N.toAddSubgroup)
      (fun a b ↦ (quotient_smul_mk' N a b).symm) :=
  QuotientAddGroup.le_comap_mk' N.toAddSubgroup H.toAddSubgroup

@[simp] lemma comap_map_mk' (N H : StableAddSubgroup A B) [N.Normal] :
    (H.map (QuotientAddGroup.mk' N.toAddSubgroup)
        (fun a b ↦ (quotient_smul_mk' N a b).symm)).comap
      (QuotientAddGroup.mk' N.toAddSubgroup) (fun a b ↦ (quotient_smul_mk' N a b).symm) =
        N ⊔ H :=
  toAddSubgroup_injective <|
    (QuotientAddGroup.comap_map_mk' N.toAddSubgroup H.toAddSubgroup).trans
      (toAddSubgroup_sup N H).symm

/-- The **correspondence theorem** for `StableAddSubgroup`: an order isomorphism between
`A`-stable additive subgroups of `B ⧸ N` and `A`-stable additive subgroups of `B` containing `N`. -/
def comapMk'OrderIso (N : StableAddSubgroup A B) [N.Normal] :
    StableAddSubgroup A (B ⧸ N.toAddSubgroup) ≃o Set.Ici N where
  toFun H' := ⟨H'.comap (QuotientAddGroup.mk' N.toAddSubgroup)
    (fun a b ↦ (quotient_smul_mk' N a b).symm), le_comap_mk' N H'⟩
  invFun H := H.1.map (QuotientAddGroup.mk' N.toAddSubgroup)
    (fun a b ↦ (quotient_smul_mk' N a b).symm)
  left_inv H' :=
    map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective N.toAddSubgroup) H'
  right_inv := fun ⟨H, hH⟩ ↦ Subtype.ext <| by
    dsimp only; rw [comap_map_mk', sup_eq_right.2 (show N ≤ H from hH)]
  map_rel_iff' := comap_le_comap_of_surjective (hf := fun a b ↦ (quotient_smul_mk' N a b).symm)
    (QuotientAddGroup.mk'_surjective N.toAddSubgroup)

end StableAddSubgroup

end OperatorGroup

end QuotientAddGroup

/-! #### Bridge between `StableAddSubgroup R M` and `Submodule R M` over a ring -/

section SubmoduleBridge

open OperatorGroup

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Interpret an `R`-stable additive subgroup of an `R`-module `M` as an `R`-submodule. -/
def OperatorGroup.StableAddSubgroup.toSubmodule (H : StableAddSubgroup R M) : Submodule R M where
  toAddSubmonoid := H.toAddSubgroup.toAddSubmonoid
  smul_mem' r _ hx := H.smul_mem' r hx

@[simp] lemma OperatorGroup.StableAddSubgroup.toSubmodule_coe (H : StableAddSubgroup R M) :
    (H.toSubmodule : Set M) = H := rfl

@[simp] lemma OperatorGroup.StableAddSubgroup.mem_toSubmodule {H : StableAddSubgroup R M} {x : M} :
    x ∈ H.toSubmodule ↔ x ∈ H := Iff.rfl

@[simp] lemma OperatorGroup.StableAddSubgroup.toSubmodule_toAddSubgroup
    (H : StableAddSubgroup R M) : H.toSubmodule.toAddSubgroup = H.toAddSubgroup := rfl

/-- Interpret an `R`-submodule of `M` over a ring `R` as an `R`-stable additive subgroup. -/
def Submodule.toStableAddSubgroup (P : Submodule R M) : StableAddSubgroup R M where
  carrier := P
  zero_mem' := P.zero_mem
  add_mem' := P.add_mem
  neg_mem' {x} hx := by simpa using P.smul_mem (-1 : R) hx
  smul_mem' r _ hx := P.smul_mem r hx

@[simp] lemma Submodule.toStableAddSubgroup_coe (P : Submodule R M) :
    (P.toStableAddSubgroup : Set M) = P := rfl

@[simp] lemma Submodule.mem_toStableAddSubgroup {P : Submodule R M} {x : M} :
    x ∈ P.toStableAddSubgroup ↔ x ∈ P := Iff.rfl

@[simp] lemma Submodule.toStableAddSubgroup_toAddSubgroup (P : Submodule R M) :
    P.toStableAddSubgroup.toAddSubgroup = P.toAddSubgroup := rfl

end SubmoduleBridge

namespace OperatorGroup

/-- Order isomorphism `StableAddSubgroup R M ≃o Submodule R M` over a ring `R`. -/
def StableAddSubgroup.orderIsoSubmodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    StableAddSubgroup R M ≃o Submodule R M where
  toFun := StableAddSubgroup.toSubmodule; invFun := Submodule.toStableAddSubgroup
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

open scoped OperatorGroup

private def swapEndIntProd : AddMonoid.End (ℤ × ℤ) :=
  AddMonoidHom.mk' (fun p : ℤ × ℤ ↦ (p.2, p.1)) fun _ _ ↦ rfl

private lemma mem_closure_fst_unit_iff {p : ℤ × ℤ} :
    p ∈ AddSubgroup.closure {((1, 0) : ℤ × ℤ)} ↔ p.2 = 0 := by
  rw [AddSubgroup.mem_closure_singleton]
  exact ⟨by rintro ⟨n, rfl⟩; simp, fun hp ↦ ⟨p.1, Prod.ext (by simp) (by simp [hp])⟩⟩

private def evenIntStable : StableAddSubgroup (AddMonoid.End ℤ) ℤ where
  carrier := { x : ℤ | 2 ∣ x }
  zero_mem' := ⟨0, rfl⟩
  add_mem' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨a + b, by omega⟩
  neg_mem' := fun ⟨a, _⟩ ↦ ⟨-a, by omega⟩
  smul_mem' := by
    rintro f _ ⟨k, rfl⟩
    exact ⟨f k, by rw [AddMonoid.End.smul_def, two_mul, map_add, two_mul]⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Set.IsStable`, `StableAddSubgroup`,
`ZeroSMulClass` on quotients, and `QuotientAddGroup`:
1. Under `AddMonoid.End (ℤ × ℤ)` acting on `ℤ × ℤ`, `(⊤ : AddSubgroup (ℤ × ℤ))` is stable whereas
   `AddSubgroup.closure {(1, 0)}` is not stable (broken by the coordinate swap endomorphism).
2. Under `AddMonoid.End ℤ` acting on `ℤ`, `2ℤ` is a proper nontrivial `StableAddSubgroup`,
   `ℤ ⧸ N.toAddSubgroup` is nontrivial, and `(0 : AddMonoid.End ℤ) • mk 1 = 0` while
   `(1 : AddMonoid.End ℤ) • mk 1 ≠ 0`. -/
lemma witness_stableAddSubgroup_end_and_quotient :
    Set.IsStable (AddMonoid.End (ℤ × ℤ)) ((⊤ : AddSubgroup (ℤ × ℤ)) : Set (ℤ × ℤ)) ∧
      ¬ Set.IsStable (AddMonoid.End (ℤ × ℤ))
          ((AddSubgroup.closure {((1, 0) : ℤ × ℤ)} : AddSubgroup (ℤ × ℤ)) : Set (ℤ × ℤ)) ∧
      ∃ N : StableAddSubgroup (AddMonoid.End ℤ) ℤ,
        N ≠ ⊥ ∧ N ≠ ⊤ ∧ Nontrivial (ℤ ⧸ N.toAddSubgroup) ∧
          (0 : AddMonoid.End ℤ) • (QuotientAddGroup.mk 1 : ℤ ⧸ N.toAddSubgroup) = 0 ∧
          (1 : AddMonoid.End ℤ) • (QuotientAddGroup.mk 1 : ℤ ⧸ N.toAddSubgroup) ≠ 0 := by
  refine ⟨Set.isStable_univ, ?_, ?_⟩
  · intro hstab
    have hmem : swapEndIntProd • ((1, 0) : ℤ × ℤ) ∈ AddSubgroup.closure {((1, 0) : ℤ × ℤ)} :=
      hstab.smul_mem swapEndIntProd (AddSubgroup.subset_closure (Set.mem_singleton _))
    rw [AddMonoid.End.smul_def, mem_closure_fst_unit_iff] at hmem; exact one_ne_zero hmem
  · have hbot : evenIntStable ≠ ⊥ := fun h ↦ by
      have hmem : (2 : ℤ) ∈ (⊥ : StableAddSubgroup (AddMonoid.End ℤ) ℤ) := h ▸ ⟨1, rfl⟩
      rw [StableAddSubgroup.mem_bot] at hmem; exact (by decide : (2 : ℤ) ≠ 0) hmem
    have htop : evenIntStable ≠ ⊤ := fun h ↦ by
      rcases (h.symm ▸ StableAddSubgroup.mem_top (1 : ℤ) : (1 : ℤ) ∈ evenIntStable) with ⟨k, hk⟩
      omega
    have hnt : Nontrivial (ℤ ⧸ evenIntStable.toAddSubgroup) :=
      QuotientAddGroup.nontrivial_iff.2 fun h ↦ htop (StableAddSubgroup.toAddSubgroup_injective h)
    have h0 : (0 : AddMonoid.End ℤ) • (QuotientAddGroup.mk 1 : ℤ ⧸ evenIntStable.toAddSubgroup) =
        0 := ZeroSMulClass.zero_smul _
    have hid : (1 : AddMonoid.End ℤ) •
        (QuotientAddGroup.mk 1 : ℤ ⧸ evenIntStable.toAddSubgroup) ≠ 0 := fun h ↦ by
      rw [StableAddSubgroup.quotient_smul_mk] at h
      change (((1 : AddMonoid.End ℤ) • (1 : ℤ) : ℤ) : ℤ ⧸ evenIntStable.toAddSubgroup) = 0 at h
      rw [QuotientAddGroup.eq_zero_iff] at h; rcases h with ⟨k, hk⟩
      change 1 = 2 * k at hk; omega
    exact ⟨evenIntStable, hbot, htop, hnt, h0, hid⟩

/-- Sharpness witness for `[Ring R]` in `StableAddSubgroup.orderIsoSubmodule`:
over the semiring `ℕ`, `{ x : ℤ | 0 ≤ x }` is an `ℕ`-submodule of `ℤ` that contains no negative
integers and therefore does not arise from any `StableAddSubgroup ℕ ℤ`. -/
lemma witness_submodule_nat_not_addSubgroup :
    ∃ P : Submodule ℕ ℤ, ¬ ∃ H : StableAddSubgroup ℕ ℤ, (H : Set ℤ) = (P : Set ℤ) := by
  let P : Submodule ℕ ℤ :=
    { carrier := { x : ℤ | 0 ≤ x }
      zero_mem' := Int.le_refl 0
      add_mem' := fun ha hb ↦ Int.add_nonneg ha hb
      smul_mem' := fun n _ hx ↦ Int.mul_nonneg (Int.natCast_nonneg n) hx }
  refine ⟨P, fun ⟨H, hHP⟩ ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ H := by
    rw [← SetLike.mem_coe, hHP, SetLike.mem_coe]; exact (by decide : (0 : ℤ) ≤ 1)
  have hneg : (-1 : ℤ) ∈ P := by rw [← SetLike.mem_coe, ← hHP, SetLike.mem_coe]; exact neg_mem h1
  exact (by decide : ¬ (0 : ℤ) ≤ -1) hneg

end Witnesses

end OperatorGroup
