module

public import PaperLib.GroupTheory.GroupAction.OperatorGroup.Action
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Operator groups, stable subgroups, and quotient lattices

This file develops the theory of multiplicative groups with operators from an arbitrary operator
set `A`, introducing `A`-stable subgroups (`StableSubgroup`), their complete lattice, stable
subgroup closures, finite generation, normality, functorial `map`/`comap`/`subgroupOf`, quotient
operator actions (`QuotientGroup`), and the lattice correspondence theorem.

## Main declarations

* `OperatorGroup.StableSubgroup`: `A`-stable subgroups of a group `B`, with `SetLike`,
  `SubgroupClass`, `SMulMemClass`, and `CompleteLattice`.
* `OperatorGroup.StableSubgroup.closure`, `OperatorGroup.StableSubgroup.gi`: closure operator for
  stable subgroups, with elementwise product descriptions
  `OperatorGroup.StableSubgroup.mem_closure_iff_exists_list_prod` and
  `OperatorGroup.StableSubgroup.mem_closure_iff_exists_ne_nil_list_prod`.
* `OperatorGroup.StableSubgroup.FG`, `OperatorGroup.StableSubgroup.Normal`: finite generation and
  normality.
* `OperatorGroup.StableSubgroup.comap`, `OperatorGroup.StableSubgroup.comap'`,
  `OperatorGroup.StableSubgroup.map`, `OperatorGroup.StableSubgroup.subgroupOf`: preimages, images,
  and relative stable subgroups.
* `QuotientGroup.smul`, `QuotientGroup.mulDistribSMul`,
  `OperatorGroup.StableSubgroup.comapMk'OrderIso`: quotient operator actions and the correspondence
  theorem.
* `OperatorGroup.witness_stableSubgroup_conjAct_and_nonnormal`: positive and negative
  `[Nontrivial]` witnesses for `Set.IsStable`, `OperatorGroup.StableSubgroup`, and
  `OperatorGroup.StableSubgroup.Normal`.
-/

@[expose] public section

open Function
open scoped OperatorGroup

/-! ### `StableSubgroup`: definition, lattice, closure, finiteness, and quotients -/

namespace OperatorGroup

/-- A subgroup `H` of `B` that is closed under the action of operators `A`. -/
structure StableSubgroup (A : Type*) (B : Type*) [Group B] [SMul A B] extends
    Subgroup B, SubMulAction A B

/-- Reinterpret a `StableSubgroup` as a `Subgroup`. -/
add_decl_doc StableSubgroup.toSubgroup

/-- Reinterpret a `StableSubgroup` as a `SubMulAction`. -/
add_decl_doc StableSubgroup.toSubMulAction

namespace StableSubgroup

section Basic

variable {A B : Type*} [Group B]

instance [SMul A B] : SetLike (StableSubgroup A B) B where
  coe H := H.carrier
  coe_injective H K h := by cases H; cases K; congr; exact SetLike.coe_injective h

instance [SMul A B] : PartialOrder (StableSubgroup A B) := .ofSetLike (StableSubgroup A B)

initialize_simps_projections StableSubgroup (carrier → coe, as_prefix coe)

instance [SMul A B] : SubgroupClass (StableSubgroup A B) B where
  mul_mem {H} := H.mul_mem'
  one_mem H := H.one_mem'
  inv_mem {H} := H.inv_mem'

instance [SMul A B] : SMulMemClass (StableSubgroup A B) A B where
  smul_mem {H} a _ h := H.smul_mem' a h

/-- Construct a `StableSubgroup` from an element of a `SubgroupClass` and `SMulMemClass`. -/
@[simps]
def ofClass {S : Type*} [SMul A B] [SetLike S B] [SubgroupClass S B] [SMulMemClass S A B]
    (s : S) : StableSubgroup A B where
  carrier := s
  one_mem' := one_mem s
  mul_mem' := mul_mem
  inv_mem' := inv_mem
  smul_mem' := SMulMemClass.smul_mem

section SMul

variable [SMul A B]

@[simp] lemma carrier_eq_coe (H : StableSubgroup A B) : H.carrier = H := rfl

@[simp] lemma mem_toSubgroup {H : StableSubgroup A B} {x : B} : x ∈ H.toSubgroup ↔ x ∈ H := Iff.rfl

@[simp] lemma coe_toSubgroup (H : StableSubgroup A B) : (H.toSubgroup : Set B) = H := rfl

lemma toSubgroup_injective : Function.Injective (toSubgroup : StableSubgroup A B → Subgroup B) :=
  fun _ _ h ↦ SetLike.coe_injective congr(($h : Set B))

@[simp] lemma toSubgroup_inj {H K : StableSubgroup A B} : H.toSubgroup = K.toSubgroup ↔ H = K :=
  toSubgroup_injective.eq_iff

@[simp] lemma toSubgroup_le {H K : StableSubgroup A B} : H.toSubgroup ≤ K.toSubgroup ↔ H ≤ K :=
  Iff.rfl

@[simp] lemma mem_toSubMulAction {H : StableSubgroup A B} {x : B} :
    x ∈ H.toSubMulAction ↔ x ∈ H := Iff.rfl

@[simp] lemma coe_toSubMulAction (H : StableSubgroup A B) : (H.toSubMulAction : Set B) = H := rfl

@[simp] lemma mem_mk {S : Subgroup B} {x : B} (h) :
    x ∈ (⟨S, h⟩ : StableSubgroup A B) ↔ x ∈ S := Iff.rfl

@[simp] lemma coe_set_mk (S : Subgroup B) (h) :
    ((⟨S, h⟩ : StableSubgroup A B) : Set B) = S := rfl

@[simp] lemma eta {H : StableSubgroup A B} (h) :
    ({ H with smul_mem' := h } : StableSubgroup A B) = H := rfl

@[ext] lemma ext {H K : StableSubgroup A B} (h : ∀ x, x ∈ H ↔ x ∈ K) : H = K := SetLike.ext h

/-- Copy of a `StableSubgroup` with a new `carrier` equal to the old one. -/
@[simps coe toSubgroup]
protected def copy (H : StableSubgroup A B) (s : Set B) (hs : s = ↑H) : StableSubgroup A B :=
  { H.toSubgroup.copy s hs with carrier := s, smul_mem' := by simpa [hs] using H.smul_mem' }

lemma copy_eq (H : StableSubgroup A B) (s : Set B) (hs : s = ↑H) : H.copy s hs = H :=
  SetLike.coe_injective hs

lemma isStable (H : StableSubgroup A B) : Set.IsStable A (H : Set B) :=
  fun a _ hx ↦ SMulMemClass.smul_mem a hx

/-- The inclusion `H →* B` of a `StableSubgroup A B`. -/
def subtype (H : StableSubgroup A B) : H →* B := SubgroupClass.subtype H

@[simp] lemma coe_subtype (H : StableSubgroup A B) : (H.subtype : H → B) = Subtype.val := rfl

end SMul

instance smulOneClass [SMulOneClass A B] (H : StableSubgroup A B) : SMulOneClass A H :=
  Subtype.coe_injective.smulOneClass H.subtype.toOneHom (SetLike.val_smul H)

instance mulDistribSMul [MulDistribSMul A B] (H : StableSubgroup A B) : MulDistribSMul A H :=
  Subtype.coe_injective.mulDistribSMul H.subtype (SetLike.val_smul H)

instance mulDistribMulAction {M : Type*} [Monoid M] [MulDistribMulAction M B]
    (H : StableSubgroup M B) : MulDistribMulAction M H :=
  Subtype.coe_injective.mulDistribMulAction H.subtype (SetLike.val_smul H)

end Basic

/-! #### Complete lattice on `StableSubgroup` -/

section Lattice

variable {A B : Type*} [Group B]

section SMul

variable [SMul A B]

instance : Top (StableSubgroup A B) := ⟨⟨⊤, fun _ _ _ ↦ Subgroup.mem_top _⟩⟩

instance : Min (StableSubgroup A B) :=
  ⟨fun H K ↦ ⟨H.toSubgroup ⊓ K.toSubgroup, fun a _ ⟨hxH, hxK⟩ ↦
    ⟨H.smul_mem' a hxH, K.smul_mem' a hxK⟩⟩⟩

instance : InfSet (StableSubgroup A B) :=
  ⟨fun S ↦ ⟨sInf (toSubgroup '' S), fun a _ hx ↦ Subgroup.mem_sInf.2 fun _ ⟨H, hH, hHK⟩ ↦
    hHK ▸ H.smul_mem' a (Subgroup.mem_sInf.1 hx H.toSubgroup ⟨H, hH, rfl⟩)⟩⟩

@[simp] lemma toSubgroup_top : (⊤ : StableSubgroup A B).toSubgroup = ⊤ := rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : StableSubgroup A B) : Set B) = Set.univ := rfl

@[simp] lemma mem_top (x : B) : x ∈ (⊤ : StableSubgroup A B) := Set.mem_univ x

@[simp] lemma toSubgroup_inf (H K : StableSubgroup A B) :
    (H ⊓ K).toSubgroup = H.toSubgroup ⊓ K.toSubgroup := rfl

@[simp, norm_cast] lemma coe_inf (H K : StableSubgroup A B) :
    ((H ⊓ K : StableSubgroup A B) : Set B) = ↑H ∩ ↑K := rfl

@[simp] lemma mem_inf {H K : StableSubgroup A B} {x : B} : x ∈ H ⊓ K ↔ x ∈ H ∧ x ∈ K := Iff.rfl

@[simp] lemma toSubgroup_sInf (S : Set (StableSubgroup A B)) :
    (sInf S).toSubgroup = sInf (toSubgroup '' S) := rfl

@[simp] lemma mem_sInf {S : Set (StableSubgroup A B)} {x : B} : x ∈ sInf S ↔ ∀ H ∈ S, x ∈ H := by
  simp [← mem_toSubgroup, Subgroup.mem_sInf]

@[simp, norm_cast] lemma coe_sInf (S : Set (StableSubgroup A B)) :
    ((sInf S : StableSubgroup A B) : Set B) = ⋂ H ∈ S, ↑H := by ext x; simp

instance : CompleteLattice (StableSubgroup A B) :=
  { completeLatticeOfInf (StableSubgroup A B) fun _ ↦
      ⟨fun _ hH _ hx ↦ mem_sInf.1 hx _ hH, fun _ hK _ hx ↦ mem_sInf.2 fun _ hH ↦ hK hH hx⟩ with
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·),
    inf_le_left := fun _ _ _ h ↦ h.1, inf_le_right := fun _ _ _ h ↦ h.2,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩ }

@[simp] lemma toSubgroup_iInf {ι : Sort*} (H : ι → StableSubgroup A B) :
    (⨅ i, H i).toSubgroup = ⨅ i, (H i).toSubgroup := by ext x; simp [iInf]

@[simp, norm_cast] lemma coe_iInf {ι : Sort*} (H : ι → StableSubgroup A B) :
    ((⨅ i, H i : StableSubgroup A B) : Set B) = ⋂ i, ↑(H i) := by ext x; simp [iInf]

@[simp] lemma mem_iInf {ι : Sort*} {H : ι → StableSubgroup A B} {x : B} :
    x ∈ ⨅ i, H i ↔ ∀ i, x ∈ H i := by simp [iInf]

lemma mem_iSup_of_directed {ι : Sort*} [Nonempty ι] {H : ι → StableSubgroup A B}
    (hdir : Directed (· ≤ ·) H) {x : B} : x ∈ ⨆ i, H i ↔ ∃ i, x ∈ H i := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ le_iSup H i hi⟩
  let L : Subgroup B :=
    { carrier := ⋃ i, (H i : Set B)
      one_mem' := let ⟨i⟩ := ‹Nonempty ι›; Set.mem_iUnion.2 ⟨i, one_mem (H i)⟩
      inv_mem' := fun hy ↦ by
        rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩; exact Set.mem_iUnion.2 ⟨i, inv_mem hi⟩
      mul_mem' := fun hy hz ↦ by
        rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩; rcases Set.mem_iUnion.1 hz with ⟨j, hj⟩
        rcases hdir i j with ⟨k, hik, hjk⟩; exact Set.mem_iUnion.2 ⟨k, mul_mem (hik hi) (hjk hj)⟩ }
  have hL : ∀ (a : A) {y : B}, y ∈ L.carrier → a • y ∈ L.carrier := fun a y hy ↦ by
    rcases Set.mem_iUnion.1 hy with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, SMulMemClass.smul_mem a hi⟩
  have hsup : ⨆ i, H i ≤ ⟨L, hL⟩ := iSup_le fun i y hy ↦ Set.mem_iUnion.2 ⟨i, hy⟩
  exact Set.mem_iUnion.1 (hsup hx)

lemma coe_iSup_of_directed {ι : Sort*} [Nonempty ι] {H : ι → StableSubgroup A B}
    (hdir : Directed (· ≤ ·) H) : ((⨆ i, H i : StableSubgroup A B) : Set B) = ⋃ i, ↑(H i) := by
  ext x; simp [mem_iSup_of_directed hdir]

end SMul

@[simp] lemma toSubgroup_bot [SMulOneClass A B] : (⊥ : StableSubgroup A B).toSubgroup = ⊥ :=
  le_antisymm (bot_le (a := (⟨⊥, fun a _ hx ↦ by simp [Subgroup.mem_bot.1 hx]⟩ :
    StableSubgroup A B))) bot_le

@[simp, norm_cast] lemma coe_bot [SMulOneClass A B] : ((⊥ : StableSubgroup A B) : Set B) = {1} := by
  rw [← coe_toSubgroup, toSubgroup_bot, Subgroup.coe_bot]

@[simp] lemma mem_bot [SMulOneClass A B] {x : B} : x ∈ (⊥ : StableSubgroup A B) ↔ x = 1 := by
  rw [← mem_toSubgroup, toSubgroup_bot, Subgroup.mem_bot]

@[simp] lemma toSubgroup_sup [MulDistribSMul A B] (H K : StableSubgroup A B) :
    (H ⊔ K).toSubgroup = H.toSubgroup ⊔ K.toSubgroup := by
  let L : Subgroup B := H.toSubgroup ⊔ K.toSubgroup
  have hL : ∀ (a : A) {x : B}, x ∈ L → a • x ∈ L := fun a x hx ↦
    have hle : L ≤ L.comap (MulDistribSMul.toMonoidHom B a) :=
      sup_le (fun _ hy ↦ Subgroup.mem_sup_left (H.smul_mem' a hy))
        (fun _ hy ↦ Subgroup.mem_sup_right (K.smul_mem' a hy))
    hle hx
  have hsup : H ⊔ K ≤ (⟨L, hL⟩ : StableSubgroup A B) :=
    sup_le (fun _ hx ↦ Subgroup.mem_sup_left hx) (fun _ hx ↦ Subgroup.mem_sup_right hx)
  exact le_antisymm (fun _ hx ↦ hsup hx)
    (sup_le (toSubgroup_le.2 le_sup_left) (toSubgroup_le.2 le_sup_right))

@[simp] lemma toSubgroup_sSup [MulDistribSMul A B] (S : Set (StableSubgroup A B)) :
    (sSup S).toSubgroup = sSup (toSubgroup '' S) := by
  let L : Subgroup B := sSup (toSubgroup '' S)
  have hL : ∀ (a : A) {x : B}, x ∈ L → a • x ∈ L := fun a x hx ↦
    have hle : L ≤ L.comap (MulDistribSMul.toMonoidHom B a) :=
      sSup_le fun _ ⟨H, hH, hHK⟩ _ hy ↦ by
        subst hHK
        exact (le_sSup (s := toSubgroup '' S) ⟨H, hH, rfl⟩ : H.toSubgroup ≤ L) (H.smul_mem' a hy)
    hle hx
  have hsSup : sSup S ≤ (⟨L, hL⟩ : StableSubgroup A B) :=
    sSup_le fun H hH _ hx ↦ (le_sSup (s := toSubgroup '' S) ⟨H, hH, rfl⟩ : H.toSubgroup ≤ L) hx
  exact le_antisymm (fun _ hx ↦ hsSup hx)
    (sSup_le fun _ ⟨H, hH, hHK⟩ ↦ hHK ▸ toSubgroup_le.2 (le_sSup hH))

@[simp] lemma toSubgroup_iSup [MulDistribSMul A B] {ι : Sort*} (H : ι → StableSubgroup A B) :
    (⨆ i, H i).toSubgroup = ⨆ i, (H i).toSubgroup := by
  rw [iSup, toSubgroup_sSup, ← Set.range_comp, iSup, Function.comp_def]

end Lattice

/-! #### Closure operator and elementwise descriptions -/

section Closure

variable {A B : Type*} [Group B]

section SMul

variable [SMul A B]

variable (A) in
/-- The smallest `A`-stable subgroup of `B` containing a subset `s : Set B`. -/
def closure (s : Set B) : StableSubgroup A B := sInf { K : StableSubgroup A B | s ⊆ K }

lemma closure_def (s : Set B) : closure A s = sInf { K : StableSubgroup A B | s ⊆ K } := rfl

lemma mem_closure {s : Set B} {x : B} :
    x ∈ closure A s ↔ ∀ K : StableSubgroup A B, s ⊆ K → x ∈ K := mem_sInf

@[simp] lemma subset_closure {s : Set B} : s ⊆ closure A s :=
  fun _ hx ↦ mem_closure.2 fun _ hK ↦ hK hx

lemma mem_closure_of_mem {s : Set B} {x : B} (hx : x ∈ s) : x ∈ closure A s := subset_closure hx

@[simp] lemma closure_le {s : Set B} {K : StableSubgroup A B} : closure A s ≤ K ↔ s ⊆ K :=
  ⟨subset_closure.trans, fun h _ hx ↦ mem_closure.1 hx K h⟩

lemma closure_eq_of_le {s : Set B} {K : StableSubgroup A B} (h₁ : s ⊆ K) (h₂ : K ≤ closure A s) :
    closure A s = K := le_antisymm (closure_le.2 h₁) h₂

@[gcongr] lemma closure_mono {s t : Set B} (h : s ⊆ t) : closure A s ≤ closure A t :=
  closure_le.2 (h.trans subset_closure)

variable (A B) in
/-- Galois insertion between `StableSubgroup.closure A` and `(↑) : StableSubgroup A B → Set B`. -/
noncomputable def gi : GaloisInsertion (closure A : Set B → StableSubgroup A B) (↑) where
  choice s _ := closure A s
  gc _ _ := closure_le
  le_l_u _ := subset_closure
  choice_eq _ _ := rfl

@[simp] lemma closure_eq (K : StableSubgroup A B) : closure A (K : Set B) = K := (gi A B).l_u_eq K

@[simp] lemma closure_empty : closure A (∅ : Set B) = ⊥ := (gi A B).gc.l_bot

@[simp] lemma closure_univ : closure A (Set.univ : Set B) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ subset_closure trivial

lemma closure_union (s t : Set B) : closure A (s ∪ t) = closure A s ⊔ closure A t :=
  (gi A B).gc.l_sup

lemma sup_eq_closure (H K : StableSubgroup A B) : H ⊔ K = closure A ((H : Set B) ∪ K) := by
  rw [closure_union, closure_eq, closure_eq]

lemma closure_iUnion {ι : Sort*} (s : ι → Set B) :
    closure A (⋃ i, s i) = ⨆ i, closure A (s i) := (gi A B).gc.l_iSup

lemma iSup_eq_closure {ι : Sort*} (H : ι → StableSubgroup A B) :
    ⨆ i, H i = closure A (⋃ i, (H i : Set B)) := by simp_rw [closure_iUnion, closure_eq]

@[elab_as_elim]
lemma closure_induction {s : Set B} {p : (x : B) → x ∈ closure A s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_closure_of_mem hx))
    (one : p 1 (one_mem _))
    (mul : ∀ x y hx hy, p x hx → p y hy → p (x * y) (mul_mem hx hy))
    (inv : ∀ x hx, p x hx → p x⁻¹ (inv_mem hx))
    (smul : ∀ (a : A) x hx, p x hx → p (a • x) (SMulMemClass.smul_mem a hx))
    {x : B} (hx : x ∈ closure A s) : p x hx := by
  let K : StableSubgroup A B :=
    { carrier := { y | ∃ hy : y ∈ closure A s, p y hy }
      one_mem' := ⟨one_mem _, one⟩
      mul_mem' := fun ⟨hx', hpx⟩ ⟨hy', hpy⟩ ↦ ⟨mul_mem hx' hy', mul _ _ hx' hy' hpx hpy⟩
      inv_mem' := fun ⟨hx', hpx⟩ ↦ ⟨inv_mem hx', inv _ hx' hpx⟩
      smul_mem' := fun a _ ⟨hx', hpx⟩ ↦ ⟨SMulMemClass.smul_mem a hx', smul a _ hx' hpx⟩ }
  exact ((closure_le (K := K)).2 fun y hy ↦ ⟨mem_closure_of_mem hy, mem y hy⟩) hx |>.2

lemma stableClosure_subset_closure (s : Set B) : Set.stableClosure A s ⊆ closure A s :=
  Set.stableClosure_minimal subset_closure (closure A s).isStable

lemma closure_eq_closure_stableClosure (s : Set B) :
    closure A s = closure A (Set.stableClosure A s) :=
  le_antisymm (closure_mono (Set.subset_stableClosure s))
    (closure_le.2 (stableClosure_subset_closure s))

end SMul

lemma toSubgroup_closure [MulDistribSMul A B] (s : Set B) :
    (closure A s).toSubgroup = Subgroup.closure (Set.stableClosure A s) := by
  let P : Subgroup B := Subgroup.closure (Set.stableClosure A s)
  have hP : ∀ (a : A) {x : B}, x ∈ P → a • x ∈ P := fun a x hx ↦
    ((Subgroup.closure_le (P.comap (MulDistribSMul.toMonoidHom B a))).2 fun y hy ↦
      Subgroup.subset_closure (Set.smul_mem_stableClosure a hy)) hx
  exact le_antisymm
    ((closure_le (K := ⟨P, hP⟩)).2 ((Set.subset_stableClosure s).trans Subgroup.subset_closure))
    ((Subgroup.closure_le _).2 (stableClosure_subset_closure s))

/-- Elementwise product characterization of `StableSubgroup.closure A s` when operators distribute
over `*`: $x \in \langle s \rangle$ iff $x$ is a finite product of elements of
$\overline{s} \cup \overline{s}^{-1}$. -/
lemma mem_closure_iff_exists_list_prod [MulDistribSMul A B] {s : Set B} {x : B} :
    x ∈ closure A s ↔
      ∃ l : List B, (∀ b ∈ l, b ∈ Set.stableClosure A s ∨ b⁻¹ ∈ Set.stableClosure A s) ∧
        l.prod = x := by
  rw [← mem_toSubgroup, toSubgroup_closure]
  constructor
  · intro hx
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hx
    rcases Submonoid.exists_list_of_mem_closure hx with ⟨l, hl, rfl⟩
    exact ⟨l, fun b hb ↦ by simpa [Set.mem_inv] using hl b hb, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    refine list_prod_mem fun b hb ↦ ?_
    rcases hl b hb with hb' | hb'
    · exact Subgroup.subset_closure hb'
    · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure hb')

/-- Nonempty-product characterization of `StableSubgroup.closure A s` when `s.Nonempty`. -/
lemma mem_closure_iff_exists_ne_nil_list_prod [MulDistribSMul A B] {s : Set B}
    (hs : s.Nonempty) {x : B} :
    x ∈ closure A s ↔
      ∃ l : List B, l ≠ [] ∧
        (∀ b ∈ l, b ∈ Set.stableClosure A s ∨ b⁻¹ ∈ Set.stableClosure A s) ∧ l.prod = x := by
  rw [mem_closure_iff_exists_list_prod]
  refine ⟨fun ⟨l, hl, hprod⟩ ↦ ?_, fun ⟨l, _, hl, hprod⟩ ↦ ⟨l, hl, hprod⟩⟩
  cases l with
  | nil =>
    rcases hs with ⟨y, hy⟩
    refine ⟨[y, y⁻¹], by simp, fun b hb ↦ ?_, by simpa using hprod⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Or.inl (Set.mem_stableClosure_of_mem hy)
    · exact Or.inr (by simpa using Set.mem_stableClosure_of_mem hy)
  | cons a l => exact ⟨a :: l, by simp, hl, hprod⟩

end Closure

/-! #### Finite generation (`FG`) -/

section FG

variable {A B : Type*} [Group B] [SMul A B]

/-- A `StableSubgroup` is finitely generated if it is the stable closure of a finite subset. -/
def FG (H : StableSubgroup A B) : Prop := ∃ s : Finset B, closure A (s : Set B) = H

lemma fg_def {H : StableSubgroup A B} : H.FG ↔ ∃ s : Set B, s.Finite ∧ closure A s = H :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, s.finite_toSet, hs⟩, fun ⟨s, hs, h⟩ ↦ ⟨hs.toFinset, by simpa using h⟩⟩

lemma fg_iff {H : StableSubgroup A B} : H.FG ↔ ∃ s : Finset B, closure A (s : Set B) = H := Iff.rfl

@[simp] lemma fg_bot : (⊥ : StableSubgroup A B).FG := ⟨∅, by simp⟩

@[simp] lemma fg_closure (s : Finset B) : (closure A (s : Set B)).FG := ⟨s, rfl⟩

lemma fg_closure_finite {s : Set B} (hs : s.Finite) : (closure A s).FG :=
  fg_def.2 ⟨s, hs, rfl⟩

lemma FG.sup {H K : StableSubgroup A B} (hH : H.FG) (hK : K.FG) : (H ⊔ K).FG := by
  classical
  rcases hH with ⟨s, rfl⟩; rcases hK with ⟨t, rfl⟩
  exact ⟨s ∪ t, by simp [closure_union]⟩

lemma FG.finset_sup {ι : Type*} (s : Finset ι) (H : ι → StableSubgroup A B)
    (hH : ∀ i ∈ s, (H i).FG) : (s.sup H).FG :=
  Finset.sup_induction fg_bot (fun _ ha _ hb ↦ ha.sup hb) hH

lemma FG.biSup_finset {ι : Type*} (s : Finset ι) (H : ι → StableSubgroup A B)
    (hH : ∀ i ∈ s, (H i).FG) : (⨆ i ∈ s, H i).FG := by
  simpa only [Finset.sup_eq_iSup] using finset_sup s H hH

lemma FG.biSup {ι : Type*} {s : Set ι} (hs : s.Finite) (H : ι → StableSubgroup A B)
    (hH : ∀ i ∈ s, (H i).FG) : (⨆ i ∈ s, H i).FG := by
  simpa using biSup_finset hs.toFinset H (by simpa)

lemma FG.iSup {ι : Sort*} [Finite ι] (H : ι → StableSubgroup A B)
    (hH : ∀ i, (H i).FG) : (⨆ i, H i).FG := by
  simpa [iSup_plift_down] using biSup Set.finite_univ (H ∘ PLift.down) fun i _ ↦ hH i.down

end FG

/-! #### Normality, `comap`, `map`, and `subgroupOf` -/

section NormalAndMap

variable {A B C D : Type*} [Group B] [Group C] [Group D]

/-- A `StableSubgroup` is normal if its underlying `Subgroup` is normal in the ambient group. -/
abbrev Normal [SMul A B] (N : StableSubgroup A B) : Prop := N.toSubgroup.Normal

section SMul

variable [SMul A B] [SMul A C] [SMul A D]

lemma normal_iff {N : StableSubgroup A B} : N.Normal ↔ N.toSubgroup.Normal := Iff.rfl

lemma Normal.conj_mem {N : StableSubgroup A B} (hN : N.Normal) (x : B) (hx : x ∈ N) (g : B) :
    g * x * g⁻¹ ∈ N :=
  @Subgroup.Normal.conj_mem B _ N.toSubgroup hN x hx g

instance normal_of_isMulCommutative [IsMulCommutative B] (N : StableSubgroup A B) : N.Normal :=
  Subgroup.normal_of_isMulCommutative N.toSubgroup

instance normal_top : (⊤ : StableSubgroup A B).Normal := by
  rw [normal_iff, toSubgroup_top]; infer_instance

instance normal_inf (H K : StableSubgroup A B) [H.Normal] [K.Normal] : (H ⊓ K).Normal := by
  rw [normal_iff, toSubgroup_inf]; infer_instance

lemma normal_iInf {ι : Sort*} {H : ι → StableSubgroup A B} (hH : ∀ i, (H i).Normal) :
    (⨅ i, H i).Normal := by
  rw [normal_iff, toSubgroup_iInf]; exact Subgroup.normal_iInf_normal hH

/-- Preimage of a `StableSubgroup` under an `A`-equivariant group homomorphism. -/
def comap (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A C) : StableSubgroup A B where
  toSubgroup := H.toSubgroup.comap f
  smul_mem' a b hb := by change f (a • b) ∈ H; rw [hf]; exact SMulMemClass.smul_mem a hb

/-- Preimage of a `StableSubgroup` under a general `A`-stable group homomorphism
(where `f (a • b) = a' • f b` for some `a'`). -/
def comap' (f : B →* C) (hf : ∀ (a : A) (b : B), ∃ a' : A, f (a • b) = a' • f b)
    (H : StableSubgroup A C) : StableSubgroup A B where
  toSubgroup := H.toSubgroup.comap f
  smul_mem' a b hb := by
    rcases hf a b with ⟨a', ha'⟩; change f (a • b) ∈ H; rw [ha']
    exact SMulMemClass.smul_mem a' hb

@[simp] lemma toSubgroup_comap (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A C) : (H.comap f hf).toSubgroup = H.toSubgroup.comap f := rfl

@[simp, norm_cast] lemma coe_comap (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A C) : ((H.comap f hf : StableSubgroup A B) : Set B) = f ⁻¹' H := rfl

@[simp] lemma mem_comap {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H : StableSubgroup A C} {x : B} : x ∈ H.comap f hf ↔ f x ∈ H := Iff.rfl

@[simp] lemma toSubgroup_comap' (f : B →* C)
    (hf : ∀ (a : A) (b : B), ∃ a' : A, f (a • b) = a' • f b) (H : StableSubgroup A C) :
    (H.comap' f hf).toSubgroup = H.toSubgroup.comap f := rfl

@[simp] lemma mem_comap' {f : B →* C} {hf : ∀ (a : A) (b : B), ∃ a' : A, f (a • b) = a' • f b}
    {H : StableSubgroup A C} {x : B} : x ∈ H.comap' f hf ↔ f x ∈ H := Iff.rfl

@[gcongr] lemma comap_mono {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H K : StableSubgroup A C} (h : H ≤ K) : H.comap f hf ≤ K.comap f hf := Set.preimage_mono h

@[simp] lemma comap_id (H : StableSubgroup A B) :
    H.comap (MonoidHom.id B) (fun _ _ ↦ rfl) = H := by ext; rfl

lemma comap_comap (H : StableSubgroup A D) (g : C →* D)
    (hg : ∀ (a : A) (c : C), g (a • c) = a • g c) (f : B →* C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) :
    (H.comap g hg).comap f hf = H.comap (g.comp f) (fun a b ↦ by simp [hf, hg]) := rfl

@[simp] lemma comap_top (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) :
    (⊤ : StableSubgroup A C).comap f hf = ⊤ := toSubgroup_injective (Subgroup.comap_top f)

lemma comap_inf (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H K : StableSubgroup A C) : (H ⊓ K).comap f hf = H.comap f hf ⊓ K.comap f hf := rfl

lemma comap_iInf {ι : Sort*} (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : ι → StableSubgroup A C) : (⨅ i, H i).comap f hf = ⨅ i, (H i).comap f hf := by
  ext; simp

lemma Normal.comap {N : StableSubgroup A C} (hN : N.Normal) (f : B →* C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) : (N.comap f hf).Normal :=
  Subgroup.Normal.comap hN f

/-- Image of a `StableSubgroup` under an `A`-equivariant group homomorphism. -/
def map (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A B) : StableSubgroup A C where
  toSubgroup := H.toSubgroup.map f
  smul_mem' a _ := by rintro ⟨b, hb, rfl⟩; exact ⟨a • b, H.smul_mem' a hb, hf a b⟩

@[simp] lemma toSubgroup_map (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A B) : (H.map f hf).toSubgroup = H.toSubgroup.map f := rfl

@[simp, norm_cast] lemma coe_map (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A B) : ((H.map f hf : StableSubgroup A C) : Set C) = f '' H := rfl

@[simp] lemma mem_map {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H : StableSubgroup A B} {y : C} : y ∈ H.map f hf ↔ ∃ x ∈ H, f x = y := Iff.rfl

@[gcongr] lemma map_mono {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H K : StableSubgroup A B} (h : H ≤ K) : H.map f hf ≤ K.map f hf := Set.image_mono h

@[simp] lemma map_id (H : StableSubgroup A B) :
    H.map (MonoidHom.id B) (fun _ _ ↦ rfl) = H := SetLike.coe_injective (Set.image_id _)

lemma map_map (g : C →* D) (hg : ∀ (a : A) (c : C), g (a • c) = a • g c) (f : B →* C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) (H : StableSubgroup A B) :
    (H.map f hf).map g hg = H.map (g.comp f) (fun a b ↦ by simp [hf, hg]) :=
  SetLike.coe_injective (Set.image_image _ _ _)

lemma map_le_iff_le_comap {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H : StableSubgroup A B} {K : StableSubgroup A C} : H.map f hf ≤ K ↔ H ≤ K.comap f hf :=
  Set.image_subset_iff

lemma gc_map_comap (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) :
    GaloisConnection (map f hf) (comap f hf) := fun _ _ ↦ map_le_iff_le_comap

lemma map_top_of_surjective (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (hsurj : Function.Surjective f) : (⊤ : StableSubgroup A B).map f hf = ⊤ :=
  toSubgroup_injective (Subgroup.map_top_of_surjective f hsurj)

lemma map_comap_le (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A C) : (H.comap f hf).map f hf ≤ H := (gc_map_comap f hf).l_u_le _

lemma le_comap_map (f : B →* C) (hf : ∀ (a : A) (b : B), f (a • b) = a • f b)
    (H : StableSubgroup A B) : H ≤ (H.map f hf).comap f hf := (gc_map_comap f hf).le_u_l _

lemma map_comap_eq_self {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H : StableSubgroup A C} (h : H.toSubgroup ≤ f.range) : (H.comap f hf).map f hf = H :=
  toSubgroup_injective (Subgroup.map_comap_eq_self h)

lemma map_comap_eq_self_of_surjective {f : B →* C}
    {hf : ∀ (a : A) (b : B), f (a • b) = a • f b} (hsurj : Function.Surjective f)
    (H : StableSubgroup A C) : (H.comap f hf).map f hf = H :=
  map_comap_eq_self (le_top.trans_eq (f.range_eq_top_of_surjective hsurj).symm)

lemma comap_le_comap_of_surjective {f : B →* C}
    {hf : ∀ (a : A) (b : B), f (a • b) = a • f b} (hsurj : Function.Surjective f)
    {H K : StableSubgroup A C} : H.comap f hf ≤ K.comap f hf ↔ H ≤ K :=
  Subgroup.comap_le_comap_of_surjective hsurj

lemma FG.map {f : B →* C} {hf : ∀ (a : A) (b : B), f (a • b) = a • f b}
    {H : StableSubgroup A B} (hH : H.FG) : (H.map f hf).FG := by
  classical
  rcases hH with ⟨s, rfl⟩
  refine ⟨s.image f, le_antisymm ?_ ?_⟩
  · refine closure_le.2 ?_
    simp only [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_closure hx, rfl⟩
  · exact map_le_iff_le_comap.2 (closure_le.2 fun x hx ↦
      mem_comap.2 (subset_closure (Finset.mem_image_of_mem f hx)))

/-- View `H ⊓ K` as a `StableSubgroup` of `K`. -/
def subgroupOf (H K : StableSubgroup A B) : StableSubgroup A K :=
  H.comap K.subtype fun _ _ ↦ rfl

@[simp] lemma toSubgroup_subgroupOf (H K : StableSubgroup A B) :
    (H.subgroupOf K).toSubgroup = H.toSubgroup.subgroupOf K.toSubgroup := rfl

@[simp] lemma mem_subgroupOf {H K : StableSubgroup A B} {x : K} :
    x ∈ H.subgroupOf K ↔ (x : B) ∈ H := Iff.rfl

@[simp] lemma subgroupOf_map_subtype (H K : StableSubgroup A B) :
    (H.subgroupOf K).map K.subtype (fun _ _ ↦ rfl) = H ⊓ K :=
  toSubgroup_injective (Subgroup.subgroupOf_map_subtype H.toSubgroup K.toSubgroup)

lemma map_subgroupOf_eq_of_le {H K : StableSubgroup A B} (h : H ≤ K) :
    (H.subgroupOf K).map K.subtype (fun _ _ ↦ rfl) = H := by
  rw [subgroupOf_map_subtype, inf_eq_left.2 h]

@[simp] lemma subgroupOf_self (H : StableSubgroup A B) : H.subgroupOf H = ⊤ :=
  toSubgroup_injective (Subgroup.subgroupOf_self H.toSubgroup)

end SMul

instance normal_bot [SMulOneClass A B] : (⊥ : StableSubgroup A B).Normal := by
  rw [normal_iff, toSubgroup_bot]; infer_instance

lemma map_sup [MulDistribSMul A B] [MulDistribSMul A C] (f : B →* C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) (H K : StableSubgroup A B) :
    (H ⊔ K).map f hf = H.map f hf ⊔ K.map f hf := (gc_map_comap f hf).l_sup

lemma map_iSup [MulDistribSMul A B] [MulDistribSMul A C] {ι : Sort*} (f : B →* C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) (H : ι → StableSubgroup A B) :
    (⨆ i, H i).map f hf = ⨆ i, (H i).map f hf := (gc_map_comap f hf).l_iSup

@[simp] lemma map_bot [SMulOneClass A B] [SMulOneClass A C] (f : B →* C)
    (hf : ∀ (a : A) (b : B), f (a • b) = a • f b) :
    (⊥ : StableSubgroup A B).map f hf = ⊥ := (gc_map_comap f hf).l_bot

end NormalAndMap

end StableSubgroup

end OperatorGroup

/-! #### Quotient actions and lattice correspondence (`QuotientGroup`) -/

section QuotientGroup

open OperatorGroup
open scoped OperatorGroup

variable {A B : Type*} [Group B] [MulDistribSMul A B]

/-- Scalar action of `A` on `B ⧸ N` induced by an `A`-stable subgroup `N ≤ B`. -/
@[instance_reducible]
def QuotientGroup.smul (N : Subgroup B) (hN : Set.IsStable A (N : Set B)) : SMul A (B ⧸ N) where
  smul a := Quotient.map' (a • ·) fun b₁ b₂ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [MulDistribSMul.smul_mul', MulDistribSMul.smul_inv'] using hN.smul_mem a h

/-- Induced `MulDistribSMul A (B ⧸ N)` when `N` is a normal `A`-stable subgroup of `B`. -/
@[instance_reducible]
def QuotientGroup.mulDistribSMul (N : Subgroup B) [N.Normal] (hN : Set.IsStable A (N : Set B)) :
    MulDistribSMul A (B ⧸ N) :=
  let _ : SMul A (B ⧸ N) := QuotientGroup.smul N hN
  { smul_one := fun a ↦ congr_arg QuotientGroup.mk (SMulOneClass.smul_one a)
    smul_mul := fun a ↦ Quotient.ind₂' fun b₁ b₂ ↦
      congr_arg QuotientGroup.mk (MulDistribSMul.smul_mul' a b₁ b₂) }

namespace OperatorGroup

namespace StableSubgroup

/-- Scoped operator action of `A` on the quotient `B ⧸ N.toSubgroup`. -/
@[instance_reducible]
def quotientSMul (N : StableSubgroup A B) : SMul A (B ⧸ N.toSubgroup) :=
  QuotientGroup.smul N.toSubgroup N.isStable

scoped[OperatorGroup] attribute [instance] StableSubgroup.quotientSMul

open scoped OperatorGroup

lemma quotient_smul_mk (N : StableSubgroup A B) (a : A) (b : B) :
    (a • QuotientGroup.mk b : B ⧸ N.toSubgroup) = QuotientGroup.mk (a • b) := rfl

lemma quotient_smul_coe (N : StableSubgroup A B) (a : A) (b : B) :
    a • (b : B ⧸ N.toSubgroup) = (↑(a • b) : B ⧸ N.toSubgroup) := rfl

scoped[OperatorGroup] attribute [simp]
  StableSubgroup.quotient_smul_mk StableSubgroup.quotient_smul_coe

/-- Scoped multiplicatively distributive action of `A` on `B ⧸ N.toSubgroup`. -/
@[instance_reducible]
def quotientMulDistribSMul (N : StableSubgroup A B) [N.Normal] :
    MulDistribSMul A (B ⧸ N.toSubgroup) where
  smul_one a := congr_arg QuotientGroup.mk (SMulOneClass.smul_one a)
  smul_mul a := Quotient.ind₂' fun b₁ b₂ ↦
    congr_arg QuotientGroup.mk (MulDistribSMul.smul_mul' a b₁ b₂)

scoped[OperatorGroup] attribute [instance] StableSubgroup.quotientMulDistribSMul

open scoped OperatorGroup

lemma quotient_smul_mk' (N : StableSubgroup A B) [N.Normal] (a : A) (b : B) :
    a • QuotientGroup.mk' N.toSubgroup b = QuotientGroup.mk' N.toSubgroup (a • b) := rfl

lemma le_comap_mk' (N : StableSubgroup A B) [N.Normal]
    (H : StableSubgroup A (B ⧸ N.toSubgroup)) :
    N ≤ H.comap (QuotientGroup.mk' N.toSubgroup) (fun a b ↦ (quotient_smul_mk' N a b).symm) :=
  QuotientGroup.le_comap_mk' N.toSubgroup H.toSubgroup

@[simp] lemma comap_map_mk' (N H : StableSubgroup A B) [N.Normal] :
    (H.map (QuotientGroup.mk' N.toSubgroup)
        (fun a b ↦ (quotient_smul_mk' N a b).symm)).comap
      (QuotientGroup.mk' N.toSubgroup) (fun a b ↦ (quotient_smul_mk' N a b).symm) = N ⊔ H :=
  toSubgroup_injective <|
    (QuotientGroup.comap_map_mk' N.toSubgroup H.toSubgroup).trans (toSubgroup_sup N H).symm

/-- The **correspondence theorem** for `StableSubgroup`: an order isomorphism between
`A`-stable subgroups of `B ⧸ N` and `A`-stable subgroups of `B` containing `N`. -/
def comapMk'OrderIso (N : StableSubgroup A B) [N.Normal] :
    StableSubgroup A (B ⧸ N.toSubgroup) ≃o Set.Ici N where
  toFun H' := ⟨H'.comap (QuotientGroup.mk' N.toSubgroup)
    (fun a b ↦ (quotient_smul_mk' N a b).symm), le_comap_mk' N H'⟩
  invFun H := H.1.map (QuotientGroup.mk' N.toSubgroup) (fun a b ↦ (quotient_smul_mk' N a b).symm)
  left_inv H' := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N.toSubgroup) H'
  right_inv := fun ⟨H, hH⟩ ↦ Subtype.ext <| by
    dsimp only
    rw [comap_map_mk', sup_eq_right.2 (show N ≤ H from hH)]
  map_rel_iff' := comap_le_comap_of_surjective (hf := fun a b ↦ (quotient_smul_mk' N a b).symm)
    (QuotientGroup.mk'_surjective N.toSubgroup)

end StableSubgroup

end OperatorGroup

end QuotientGroup

/-! ### Positive and negative `[Nontrivial]` witnesses -/

namespace OperatorGroup

section Witnesses

private lemma mem_closure_swap01_iff {x : Equiv.Perm (Fin 3)} :
    x ∈ Subgroup.closure {Equiv.swap (0 : Fin 3) 1} ↔
      x = 1 ∨ x = Equiv.swap (0 : Fin 3) 1 := by
  rw [Subgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    have hsq : Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 := by decide
    have hmod : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
    rw [hmod, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hrem with hr | hr
    · left; rw [hr, zpow_zero]
    · right; rw [hr, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private lemma swap02_not_mem_closure_swap01 :
    Equiv.swap (0 : Fin 3) 2 ∉ Subgroup.closure {Equiv.swap (0 : Fin 3) 1} := by
  rw [mem_closure_swap01_iff]; decide

private lemma conj_swap12_swap01 :
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = Equiv.swap 0 2 := by
  decide

/-- Positive and negative `[Nontrivial]` witnesses for `Set.IsStable` and `StableSubgroup`:
under the conjugation action of `ConjAct (Equiv.Perm (Fin 3))` on `Equiv.Perm (Fin 3)`,
the full subgroup `⊤` is stable, whereas the cyclic subgroup generated by `Equiv.swap 0 1`
is not stable; and under the trivial `Unit` action on `Equiv.Perm (Fin 3)`, `Subgroup.closure
{Equiv.swap 0 1}` is a `StableSubgroup` that fails `StableSubgroup.Normal`. -/
lemma witness_stableSubgroup_conjAct_and_nonnormal :
    Set.IsStable (ConjAct (Equiv.Perm (Fin 3)))
        ((⊤ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ∧
      ¬ Set.IsStable (ConjAct (Equiv.Perm (Fin 3)))
          ((Subgroup.closure {Equiv.swap (0 : Fin 3) 1} : Subgroup (Equiv.Perm (Fin 3))) :
            Set (Equiv.Perm (Fin 3))) ∧
      ∃ inst : SMul Unit (Equiv.Perm (Fin 3)), (∀ a x, inst.smul a x = x) ∧
        ∃ H : @StableSubgroup Unit (Equiv.Perm (Fin 3)) _ inst,
          ¬ @StableSubgroup.Normal Unit (Equiv.Perm (Fin 3)) _ inst H := by
  refine ⟨Set.isStable_univ, ?_, ?_⟩
  · intro hstab
    have hconj := hstab.smul_mem (ConjAct.toConjAct (Equiv.swap (1 : Fin 3) 2))
      (Subgroup.subset_closure (Set.mem_singleton _))
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, conj_swap12_swap01] at hconj
    exact swap02_not_mem_closure_swap01 hconj
  · let inst : SMul Unit (Equiv.Perm (Fin 3)) := ⟨fun _ x ↦ x⟩
    let H : @StableSubgroup Unit (Equiv.Perm (Fin 3)) _ inst :=
      { toSubgroup := Subgroup.closure {Equiv.swap (0 : Fin 3) 1}
        smul_mem' := fun _ _ hx ↦ hx }
    refine ⟨inst, fun _ _ ↦ rfl, H, fun hN ↦ ?_⟩
    have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ ∈ H.toSubgroup :=
      hN.conj_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _
    rw [conj_swap12_swap01] at hconj
    exact swap02_not_mem_closure_swap01 hconj

end Witnesses

end OperatorGroup
