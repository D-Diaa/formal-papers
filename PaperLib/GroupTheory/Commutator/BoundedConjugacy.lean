module

public import PaperLib.GroupTheory.BoundedConjugacy.Basic
public import PaperLib.GroupTheory.BoundedConjugacy.Neumann
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import PaperLib.GroupTheory.Growth.LocallySubexponential
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# FC-Centers, BFC Extensions, and Compact Topological FC-Groups

This module develops the commutator and topological rigidity theory of finite-conjugacy-class (FC)
groups and connects `Group.fcCenter` (`PaperLib.GroupTheory.Geometric.WreathProduct.ICC`) and
`Group.IsFCGroup` (`PaperLib.GroupTheory.Growth.LocallySubexponential`) with the canonical
`Group.IsBFC` API (`PaperLib.GroupTheory.BoundedConjugacy.Basic`) and B. H. Neumann's 1954
BFC theorem (`PaperLib.GroupTheory.BoundedConjugacy.Neumann`).

It establishes characteristicity and hereditary FC structure of `Group.fcCenter G`; permanence
and singleton/finite-subset centralizer finiteness for `Group.IsFCGroup`; complementary
`Group.IsBFC` bridge and permanence results (`Group.IsBFC.toIsFCGroup`,
`Group.isBFC_iff_exists_encard_conjugatesOf_le`, `Group.IsBFC.of_finiteIndex_center`,
`Group.IsBFC.of_surjective`, `MulEquiv.isBFC_iff`, `Group.instIsBFCPi`); finite-index centers
for abelian-by-finite FC-groups; closed bounded-conjugacy strata, Borel $F_\sigma$ measurability
of $\Delta(G)$, and Baire-category boundedness of compact Hausdorff FC-groups; and the
restricted-product sharpness witness `↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3)))`.

## Main declarations

* `Group.map_fcCenter_le`, `MulEquiv.map_fcCenter`, `Group.fcCenter_characteristic`,
  `Group.fcCenter_eq_top_of_isMulCommutative`, `Group.instIsFCGroupFcCenter`: FC-center
  characteristicity and hereditary FC structure.
* `Group.isFCGroup_iff_forall_finite_conjugatesOf`, `Group.isFCGroup_iff_fcCenter_eq_top`,
  `Group.IsFCGroup.finite_conjugatesOf`, `Group.IsFCGroup.fcCenter_eq_top`,
  `Group.IsFCGroup.finiteIndex_centralizer_singleton`,
  `Group.IsFCGroup.finiteIndex_centralizer_of_finite`,
  `Group.instIsFCGroupOfIsMulCommutative`, `Group.instIsFCGroupProd`, `Group.instIsFCGroupPi`,
  `RestrictedBase.instIsFCGroup`: FC-group characterizations and permanence instances.
* `Group.IsBFC.toIsFCGroup`, `Group.isBFC_iff_exists_encard_conjugatesOf_le`,
  `Group.IsBFC.of_finiteIndex_center`, `Group.IsBFC.of_surjective`, `MulEquiv.isBFC_iff`,
  `Group.instIsBFCPi`: complementary `Group.IsBFC` bridge and permanence extensions.
* `Group.IsFCGroup.finiteIndex_center_of_normal_abelian_finiteIndex`,
  `Group.IsFCGroup.finiteIndex_center_of_abelian_finiteIndex`,
  `Group.IsFCGroup.toIsBFC_of_normal_abelian_finiteIndex`,
  `Group.IsFCGroup.toIsBFC_of_abelian_finiteIndex`: abelian-by-finite FC center theorem.
* `Group.isClosed_setOf_encard_conjugatesOf_le`,
  `Group.fcCenter_eq_iUnion_encard_conjugatesOf_le`, `Group.measurableSet_fcCenter`,
  `Group.IsFCGroup.toIsBFC_of_compactSpace`,
  `Group.IsFCGroup.finite_commutator_of_compactSpace`: topological and compact Hausdorff FC theory.
* `RestrictedBase.infinite_commutator_permFinThree_nat`,
  `RestrictedBase.not_isBFC_permFinThree_nat`,
  `RestrictedBase.permFinThree_isFCGroup_not_isBFC`: restricted-product FC sharpness witness.
-/

public section

open scoped commutatorElement

/-! ### 1. FC-Center Characteristicity and FC-Group Permanence -/

private lemma conjClasses_carrier_mk_eq_conjugatesOf {G : Type*} [Group G] (x : G) :
    (ConjClasses.mk x).carrier = conjugatesOf x := by
  ext y; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]; rfl

private lemma conjugatesOf_image_surjective_subset {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) (x : G) :
    conjugatesOf (f x) ⊆ f '' conjugatesOf x := fun _ hy ↦ by
  rcases isConj_iff.mp hy with ⟨h, rfl⟩; rcases hf h with ⟨g, rfl⟩
  exact ⟨g * x * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩, by simp⟩

namespace Group

section FCCenter

variable {G H : Type*} [Group G] [Group H]

/-- Surjective group homomorphisms map the FC-center into the target FC-center. -/
theorem map_fcCenter_le {f : G →* H} (hf : Function.Surjective f) :
    (fcCenter G).map f ≤ fcCenter H := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  exact mem_fcCenter_iff.mpr
    ((mem_fcCenter_iff.mp hx |>.image f).subset (conjugatesOf_image_surjective_subset hf x))

/-- Every group with commutative multiplication has `Group.fcCenter G = ⊤`. -/
@[simp]
theorem fcCenter_eq_top_of_isMulCommutative [IsMulCommutative G] : fcCenter G = ⊤ := by
  ext x; simp only [mem_fcCenter_iff, Subgroup.mem_top, iff_true]
  refine (Set.finite_singleton x).subset fun _ hy ↦ ?_
  rcases isConj_iff.mp hy with ⟨c, rfl⟩; rw [mul_comm' c x, mul_inv_cancel_right]; rfl

end FCCenter

end Group

namespace MulEquiv

/-- Group isomorphisms preserve the FC-center. -/
@[simp]
theorem map_fcCenter {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Group.fcCenter G).map (e : G →* H) = Group.fcCenter H := by
  refine le_antisymm (Group.map_fcCenter_le e.surjective) fun y hy ↦ ?_
  refine Subgroup.mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  exact Group.map_fcCenter_le e.symm.surjective
    ((Subgroup.mem_map (f := e.symm.toMonoidHom)).mpr ⟨y, hy, rfl⟩)

end MulEquiv

namespace Group

section FCGroupExtensions

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- The FC-center `Group.fcCenter G` is a characteristic subgroup of `G`. -/
instance fcCenter_characteristic : (fcCenter G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun e ↦ e.map_fcCenter

/-- `Group.IsFCGroup G` holds iff every element `x : G` has a finite conjugacy class
`conjugatesOf x`. -/
theorem isFCGroup_iff_forall_finite_conjugatesOf :
    IsFCGroup G ↔ ∀ x : G, (conjugatesOf x).Finite := by
  rw [isFCGroup_iff]
  simp_rw [conjClasses_carrier_mk_eq_conjugatesOf]

/-- In an FC-group, every element `x : G` has a finite conjugacy class `conjugatesOf x`. -/
theorem IsFCGroup.finite_conjugatesOf [IsFCGroup G] (x : G) : (conjugatesOf x).Finite :=
  isFCGroup_iff_forall_finite_conjugatesOf.mp ‹_› x

/-- `Group.IsFCGroup G` holds iff `Group.fcCenter G = ⊤`. -/
theorem isFCGroup_iff_fcCenter_eq_top : IsFCGroup G ↔ fcCenter G = ⊤ := by
  rw [isFCGroup_iff_forall_finite_conjugatesOf, Subgroup.eq_top_iff']
  simp only [mem_fcCenter_iff]

variable (G) in
/-- Every FC-group coincides with its FC-center. -/
theorem IsFCGroup.fcCenter_eq_top [IsFCGroup G] : fcCenter G = ⊤ :=
  isFCGroup_iff_fcCenter_eq_top.mp ‹_›

/-- In an FC-group, the centralizer of every singleton `{x}` has finite index. -/
theorem IsFCGroup.finiteIndex_centralizer_singleton [IsFCGroup G] (x : G) :
    (Subgroup.centralizer ({x} : Set G)).FiniteIndex :=
  centralizer_singleton_finiteIndex_iff.mpr (IsFCGroup.finite_conjugatesOf x)

/-- In an FC-group, the centralizer of every finite subset `S ⊆ G` has finite index. -/
theorem IsFCGroup.finiteIndex_centralizer_of_finite [IsFCGroup G] {S : Set G} (hS : S.Finite) :
    (Subgroup.centralizer S).FiniteIndex := by
  have : Finite ↥S := hS.to_subtype
  rw [Subgroup.centralizer_eq_iInf, ← iInf_subtype'']
  exact Subgroup.finiteIndex_iInf fun s ↦ IsFCGroup.finiteIndex_centralizer_singleton s.1

/-- Every group with commutative multiplication is an FC-group. -/
instance (priority := 50) instIsFCGroupOfIsMulCommutative [IsMulCommutative G] : IsFCGroup G :=
  isFCGroup_iff_fcCenter_eq_top.mpr fcCenter_eq_top_of_isMulCommutative

variable (G) in
/-- The FC-center `↥(Group.fcCenter G)` of any group `G` is itself an FC-group. -/
instance instIsFCGroupFcCenter : IsFCGroup ↥(fcCenter G) := by
  rw [isFCGroup_iff_forall_finite_conjugatesOf]; intro x
  refine ((mem_fcCenter_iff.mp x.2).subset ?_).of_finite_image (fcCenter G).subtype_injective.injOn
  rintro _ ⟨z, hz, rfl⟩; exact (fcCenter G).subtype.map_isConj hz

/-- The direct product of two FC-groups is an FC-group. -/
instance instIsFCGroupProd [IsFCGroup G] [IsFCGroup H] : IsFCGroup (G × H) := by
  rw [isFCGroup_iff_forall_finite_conjugatesOf]; intro p
  refine ((IsFCGroup.finite_conjugatesOf p.1).prod (IsFCGroup.finite_conjugatesOf p.2)).subset
    fun _ hq ↦ ?_
  rcases isConj_iff.mp hq with ⟨c, rfl⟩
  exact ⟨isConj_iff.mpr ⟨c.1, rfl⟩, isConj_iff.mpr ⟨c.2, rfl⟩⟩

/-- An indexed product of FC-groups over a finite index type is an FC-group. -/
instance instIsFCGroupPi {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, Group (F i)]
    [∀ i, IsFCGroup (F i)] : IsFCGroup (∀ i, F i) := by
  rw [isFCGroup_iff_forall_finite_conjugatesOf]; intro f
  refine (Set.Finite.pi' fun i ↦ IsFCGroup.finite_conjugatesOf (f i)).subset fun _ hg i ↦ ?_
  rcases isConj_iff.mp hg with ⟨c, rfl⟩; exact isConj_iff.mpr ⟨c i, rfl⟩

end FCGroupExtensions

end Group

namespace RestrictedBase

/-- The restricted direct product `↥(Subgroup.restrictedPi I A)` over an arbitrary index type `I`
is an FC-group whenever `A` is an FC-group. -/
instance instIsFCGroup {A I : Type*} [Group A] [Group.IsFCGroup A] :
    Group.IsFCGroup ↥(Subgroup.restrictedPi I A) := by
  rw [Group.isFCGroup_iff_forall_finite_conjugatesOf]; intro f
  let S : Finset I := RestrictedBase.support f
  let res : ↥(Subgroup.restrictedPi I A) → (∀ i : ↥S, A) := fun h i ↦ (h : I → A) i.1
  have htarget : {g : ∀ i : ↥S, A | ∀ i : ↥S, g i ∈ conjugatesOf ((f : I → A) i.1)}.Finite :=
    Set.Finite.pi' fun i ↦ Group.IsFCGroup.finite_conjugatesOf ((f : I → A) i.1)
  have hmaps : res '' conjugatesOf f ⊆
      {g : ∀ i : ↥S, A | ∀ i : ↥S, g i ∈ conjugatesOf ((f : I → A) i.1)} := by
    rintro _ ⟨h, hh, rfl⟩ i; rcases isConj_iff.mp hh with ⟨c, rfl⟩
    exact isConj_iff.mpr ⟨(c : I → A) i.1, rfl⟩
  refine (htarget.subset hmaps).of_finite_image fun h₁ hh₁ h₂ hh₂ heq ↦ ext fun i ↦ ?_
  by_cases hi : i ∈ S
  · exact congrFun heq ⟨i, hi⟩
  · have hf0 : (f : I → A) i = 1 := by simpa [S] using hi
    rcases isConj_iff.mp hh₁ with ⟨c₁, rfl⟩; rcases isConj_iff.mp hh₂ with ⟨c₂, rfl⟩
    simp [hf0]

end RestrictedBase

/-! ### 2. Complementary `Group.IsBFC` Extensions and Bridge to `Group.IsFCGroup` -/

namespace Group

section BFCExtensions

variable {G H : Type*} [Group G] [Group H]

/-- Every BFC-group is an FC-group. -/
theorem IsBFC.toIsFCGroup [h : IsBFC G] : IsFCGroup G :=
  isFCGroup_iff_finite_index_centralizer.mpr h.finiteIndex_centralizer

/-- `Group.IsBFC G` holds iff there is a uniform natural-number bound `n` on
`(conjugatesOf x).encard` across all `x : G`. -/
theorem isBFC_iff_exists_encard_conjugatesOf_le :
    IsBFC G ↔ ∃ n : ℕ, ∀ x : G, (conjugatesOf x).encard ≤ n := by
  simp only [isBFC_iff, isNBFC_iff, conjClasses_carrier_mk_eq_conjugatesOf,
    Set.encard_le_coe_iff_finite_ncard_le]

/-- Every center-by-finite group (`(Subgroup.center G).FiniteIndex`) is a BFC-group. -/
theorem IsBFC.of_finiteIndex_center [(Subgroup.center G).FiniteIndex] : IsBFC G := by
  have : IsNBFC G (Subgroup.center G).index :=
    isNBFC_iff_centralizer_index.mpr fun g ↦
      ⟨Subgroup.finiteIndex_of_le (Subgroup.center_le_centralizer _),
        Subgroup.index_antitone (Subgroup.center_le_centralizer _)⟩
  exact IsBFC.of_isNBFC (n := (Subgroup.center G).index)

/-- Surjective homomorphic images of BFC-groups are BFC-groups. -/
theorem IsBFC.of_surjective [h : IsBFC G] (f : G →* H) (hf : Function.Surjective f) :
    IsBFC H := by
  obtain ⟨n, hn⟩ := isBFC_iff.mp h
  refine isBFC_iff.mpr ⟨n, isNBFC_iff.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  have hsub : (ConjClasses.mk (f x)).carrier ⊆ f '' (ConjClasses.mk x).carrier := by
    intro z hz
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff] at hz
    obtain ⟨k, rfl⟩ := hz
    obtain ⟨g, rfl⟩ := hf k
    refine ⟨g * x * g⁻¹, ?_, by simp⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff]
    exact ⟨g, rfl⟩
  have hfin : (ConjClasses.mk x).carrier.Finite := hn.finite_conjClass x
  have hfinImg : (f '' (ConjClasses.mk x).carrier).Finite := hfin.image f
  exact ⟨hfinImg.subset hsub, (Set.ncard_le_ncard hsub hfinImg).trans
    ((Set.ncard_image_le hfin).trans (hn.ncard_conjClass_le x))⟩

/-- An indexed product of BFC-groups over a finite index type is a BFC-group. -/
instance instIsBFCPi {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, Group (F i)]
    [hF : ∀ i, IsBFC (F i)] : IsBFC (∀ i, F i) := by
  classical
  cases nonempty_fintype ι
  refine isBFC_iff.mpr ⟨∏ i : ι, bfcNumber (F i), isNBFC_iff.mpr fun f ↦ ?_⟩
  have hfin : ∀ i : ι, (conjugatesOf (f i)).Finite := fun i ↦ by
    rw [← conjClasses_carrier_mk_eq_conjugatesOf]
    exact IsNBFC.finite_conjClass (n := bfcNumber (F i)) (f i)
  let P : Set (∀ i : ι, F i) := {g | ∀ i : ι, g i ∈ conjugatesOf (f i)}
  have hpi : P.Finite := Set.Finite.pi' hfin
  have hsub : (ConjClasses.mk f).carrier ⊆ P := by
    rw [conjClasses_carrier_mk_eq_conjugatesOf]
    intro _ hg i
    rcases isConj_iff.mp hg with ⟨c, rfl⟩
    exact isConj_iff.mpr ⟨c i, rfl⟩
  refine ⟨hpi.subset hsub, (Set.ncard_le_ncard hsub hpi).trans ?_⟩
  have hcard : P.ncard = ∏ i : ι, (conjugatesOf (f i)).ncard := by
    rw [← Nat.card_coe_set_eq]
    have e : ↥P ≃ ∀ i : ι, ↥(conjugatesOf (f i)) :=
      ⟨fun x i ↦ ⟨x.1 i, x.2 i⟩, fun x ↦ ⟨fun i ↦ (x i).1, fun i ↦ (x i).2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Nat.card_coe_set_eq (conjugatesOf (f i))
  rw [hcard]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  rw [← conjClasses_carrier_mk_eq_conjugatesOf]
  exact ncard_conjClass_le_bfcNumber (f i)

end BFCExtensions

end Group

namespace MulEquiv

/-- Multiplicative equivalences preserve and reflect the BFC property. -/
theorem isBFC_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsBFC G ↔ Group.IsBFC H :=
  ⟨fun _ ↦ Group.IsBFC.of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ Group.IsBFC.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end MulEquiv

/-! ### 3. Abelian-by-Finite FC-Groups and Compact Topological FC-Groups -/

namespace Group

section AbelianByFiniteFC

variable {G : Type*} [Group G] [IsFCGroup G]

/-- Every FC-group `G` possessing a finite-index normal abelian subgroup `A` has finite-index
center `Subgroup.center G`. -/
theorem IsFCGroup.finiteIndex_center_of_normal_abelian_finiteIndex (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] [A.FiniteIndex] : (Subgroup.center G).FiniteIndex := by
  let q : G →* G ⧸ A := QuotientGroup.mk' A
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective A
  choose rep hrep using hq
  have : Finite (G ⧸ A) := Subgroup.finite_quotient_of_finiteIndex
  let C_rep : Subgroup G := Subgroup.centralizer (Set.range rep)
  have hC_fi : C_rep.FiniteIndex :=
    IsFCGroup.finiteIndex_centralizer_of_finite (Set.finite_range rep)
  refine Subgroup.finiteIndex_of_le (H := A ⊓ C_rep) fun z ⟨hzA, hzC⟩ ↦ ?_
  rw [Subgroup.mem_center_iff]
  intro g
  let r : G := rep (q g)
  have ha : r⁻¹ * g ∈ A := by
    rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker, map_mul, map_inv, hrep (q g), inv_mul_cancel]
  have hrz : r * z = z * r := Subgroup.mem_centralizer_iff.mp hzC r ⟨q g, rfl⟩
  have haz : (r⁻¹ * g) * z = z * (r⁻¹ * g) :=
    congrArg Subtype.val (mul_comm' (⟨r⁻¹ * g, ha⟩ : A) ⟨z, hzA⟩)
  calc
    g * z = r * ((r⁻¹ * g) * z) := by group
    _ = r * (z * (r⁻¹ * g)) := by rw [haz]
    _ = (r * z) * (r⁻¹ * g) := (mul_assoc r z (r⁻¹ * g)).symm
    _ = (z * r) * (r⁻¹ * g) := by rw [hrz]
    _ = z * g := by group

/-- Every FC-group `G` possessing a finite-index abelian subgroup `H` (not assumed normal) has
finite-index center `Subgroup.center G`. -/
theorem IsFCGroup.finiteIndex_center_of_abelian_finiteIndex (H : Subgroup G)
    [IsMulCommutative H] [H.FiniteIndex] : (Subgroup.center G).FiniteIndex := by
  have : IsMulCommutative H.normalCore :=
    .of_setLike_mul_comm fun _ h₁ _ h₂ ↦
      congrArg Subtype.val (mul_comm' (⟨_, H.normalCore_le h₁⟩ : H) ⟨_, H.normalCore_le h₂⟩)
  exact IsFCGroup.finiteIndex_center_of_normal_abelian_finiteIndex H.normalCore

/-- Every FC-group possessing a finite-index normal abelian subgroup is a BFC-group. -/
theorem IsFCGroup.toIsBFC_of_normal_abelian_finiteIndex (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] [A.FiniteIndex] : IsBFC G := by
  have : (Subgroup.center G).FiniteIndex :=
    IsFCGroup.finiteIndex_center_of_normal_abelian_finiteIndex A
  exact IsBFC.of_finiteIndex_center

/-- Every FC-group possessing a finite-index abelian subgroup is a BFC-group. -/
theorem IsFCGroup.toIsBFC_of_abelian_finiteIndex (H : Subgroup G)
    [IsMulCommutative H] [H.FiniteIndex] : IsBFC G := by
  have : (Subgroup.center G).FiniteIndex :=
    IsFCGroup.finiteIndex_center_of_abelian_finiteIndex H
  exact IsBFC.of_finiteIndex_center

end AbelianByFiniteFC

section TopologicalFC

/-- The FC-center `Group.fcCenter G` is the countable increasing union of the bounded-conjugacy
loci `{x : G | (conjugatesOf x).encard ≤ n}` over `n : ℕ`. -/
theorem fcCenter_eq_iUnion_encard_conjugatesOf_le (G : Type*) [Group G] :
    (fcCenter G : Set G) = ⋃ n : ℕ, {x : G | (conjugatesOf x).encard ≤ n} := by
  ext x
  simp only [SetLike.mem_coe, mem_fcCenter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.encard_le_coe_iff_finite_ncard_le]
  exact ⟨fun hx ↦ ⟨(conjugatesOf x).ncard, hx, le_rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩

/-- In any Hausdorff topological group `G`, the locus `{x : G | (conjugatesOf x).encard ≤ n}` of
elements with at most `n` conjugates is closed for every `n : ℕ`. -/
theorem isClosed_setOf_encard_conjugatesOf_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (n : ℕ) :
    IsClosed {x : G | (conjugatesOf x).encard ≤ n} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x₀ hx₀
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (conjugatesOf x₀).encard := by
    cases he : (conjugatesOf x₀).encard with
    | top => exact le_top
    | coe m =>
      have hnot : ¬ (m : ℕ∞) ≤ (n : ℕ∞) := he ▸ hx₀
      exact Nat.cast_le.mpr (by rw [Nat.cast_le] at hnot; omega)
  obtain ⟨f, hf_mem, hf_inj⟩ := (Set.le_encard_iff_exists_fin_injective _ (n + 1)).mp hle
  choose g hg using fun i : Fin (n + 1) ↦ isConj_iff.mp (hf_mem i)
  let U : Set G := ⋂ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i ≠ j),
    {x : G | g i * x * (g i)⁻¹ ≠ g j * x * (g j)⁻¹}
  refine ⟨U, fun x hxU hle_x ↦ ?_, ?_, ?_⟩
  · have hle_succ : ((n + 1 : ℕ) : ℕ∞) ≤ (conjugatesOf x).encard := by
      refine (Set.le_encard_iff_exists_fin_injective _ (n + 1)).mpr
        ⟨fun i ↦ g i * x * (g i)⁻¹, fun i ↦ isConj_iff.mpr ⟨g i, rfl⟩, fun i j hij ↦ ?_⟩
      by_contra hne
      exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxU i) j) hne hij
    have hcontra : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hle_succ.trans hle_x
    norm_cast at hcontra; omega
  · refine isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun
        ((continuous_const.mul continuous_id).mul continuous_const)
        ((continuous_const.mul continuous_id).mul continuous_const)
  · simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i j hij heq; rw [hg i, hg j] at heq; exact hij (hf_inj heq)

/-- In any Hausdorff topological group equipped with its Borel $\sigma$-algebra, the FC-center
`(Group.fcCenter G : Set G)` is Borel measurable (an $F_\sigma$ subset). -/
theorem measurableSet_fcCenter {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    MeasurableSet (fcCenter G : Set G) := by
  rw [fcCenter_eq_iUnion_encard_conjugatesOf_le]
  exact MeasurableSet.iUnion fun n ↦ (isClosed_setOf_encard_conjugatesOf_le n).measurableSet

/-- **Baire-Category Boundedness of Compact FC-Groups**: every compact Hausdorff topological
FC-group `G` is a BFC-group. -/
theorem IsFCGroup.toIsBFC_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IsFCGroup G] : IsBFC G := by
  let E : ℕ → Set G := fun n ↦ {x : G | (conjugatesOf x).encard ≤ n}
  have hcov : (Set.univ : Set G) ⊆ ⋃ n : ℕ, E n := by
    rw [← fcCenter_eq_iUnion_encard_conjugatesOf_le, IsFCGroup.fcCenter_eq_top G, Subgroup.coe_top]
  obtain ⟨u, hu_mem⟩ := (IsGδ.univ.dense_iUnion_interior_of_closed dense_univ
    (fun n ↦ isClosed_setOf_encard_conjugatesOf_le n) hcov).nonempty
  obtain ⟨n, hu⟩ := Set.mem_iUnion.mp hu_mem
  have hu_encard : (conjugatesOf u).encard ≤ n := interior_subset hu
  let V : Set G := (fun v : G ↦ u * v) ⁻¹' interior (E n)
  have hV_open : IsOpen V := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have h1V : (1 : G) ∈ V := by simpa [V] using hu
  have hV_bound : ∀ v ∈ V, (conjugatesOf v).encard ≤ ((n * n : ℕ) : ℕ∞) := fun v hv ↦ by
    have hsub : conjugatesOf v ⊆
        (fun p : G × G ↦ p.1⁻¹ * p.2) '' (conjugatesOf u ×ˢ conjugatesOf (u * v)) := by
      intro _ hy; rcases isConj_iff.mp hy with ⟨g, rfl⟩
      exact ⟨(g * u * g⁻¹, g * (u * v) * g⁻¹),
        ⟨isConj_iff.mpr ⟨g, rfl⟩, isConj_iff.mpr ⟨g, rfl⟩⟩, by dsimp only; group⟩
    calc
      (conjugatesOf v).encard ≤
          ((fun p : G × G ↦ p.1⁻¹ * p.2) '' (conjugatesOf u ×ˢ conjugatesOf (u * v))).encard :=
        Set.encard_le_encard hsub
      _ ≤ (conjugatesOf u).encard * (conjugatesOf (u * v)).encard :=
        (Set.encard_image_le _ _).trans_eq Set.encard_prod
      _ ≤ (n : ℕ∞) * (n : ℕ∞) := mul_le_mul' hu_encard (interior_subset hv)
      _ = ((n * n : ℕ) : ℕ∞) := by norm_cast
  let W : G → Set G := fun a ↦ (fun x : G ↦ a⁻¹ * x) ⁻¹' V
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover W
    (fun _ ↦ hV_open.preimage (continuous_const.mul continuous_id))
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by simpa [W] using h1V⟩
  let M : ℕ := F.sup fun a ↦ (conjugatesOf a).ncard
  refine isBFC_iff_exists_encard_conjugatesOf_le.mpr ⟨M * (n * n), fun x ↦ ?_⟩
  obtain ⟨a, haF, hvV⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x))
  have ha_encard : (conjugatesOf a).encard ≤ M := Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨IsFCGroup.finite_conjugatesOf a, Finset.le_sup (f := fun b ↦ (conjugatesOf b).ncard) haF⟩
  have hsub_x : conjugatesOf x ⊆
      (fun p : G × G ↦ p.1 * p.2) '' (conjugatesOf a ×ˢ conjugatesOf (a⁻¹ * x)) := by
    intro _ hy; rcases isConj_iff.mp hy with ⟨g, rfl⟩
    exact ⟨(g * a * g⁻¹, g * (a⁻¹ * x) * g⁻¹),
      ⟨isConj_iff.mpr ⟨g, rfl⟩, isConj_iff.mpr ⟨g, rfl⟩⟩, by dsimp only; group⟩
  calc
    (conjugatesOf x).encard ≤
        ((fun p : G × G ↦ p.1 * p.2) '' (conjugatesOf a ×ˢ conjugatesOf (a⁻¹ * x))).encard :=
      Set.encard_le_encard hsub_x
    _ ≤ (conjugatesOf a).encard * (conjugatesOf (a⁻¹ * x)).encard :=
      (Set.encard_image_le _ _).trans_eq Set.encard_prod
    _ ≤ (M : ℕ∞) * ((n * n : ℕ) : ℕ∞) := mul_le_mul' ha_encard (hV_bound (a⁻¹ * x) hvV)
    _ = ((M * (n * n) : ℕ) : ℕ∞) := by norm_cast

/-- Every compact Hausdorff topological FC-group has finite derived subgroup
`_root_.commutator G`. -/
theorem IsFCGroup.finite_commutator_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IsFCGroup G] :
    Finite ↥(_root_.commutator G) := by
  have : IsBFC G := IsFCGroup.toIsBFC_of_compactSpace
  exact IsBFC.finite_commutator

end TopologicalFC

end Group

/-! ### 4. Restricted-Product Hypothesis-Sharpness Witnesses -/

namespace RestrictedBase

/-- The derived subgroup of the countable restricted direct product
`↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3)))` is infinite. -/
theorem infinite_commutator_permFinThree_nat :
    Infinite ↥(_root_.commutator ↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3)))) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hc_ne : ⁅σ, τ⁆ ≠ 1 := fun h ↦
    absurd (DFunLike.congr_fun h (0 : Fin 3)) (by decide)
  let ι : ℕ → ↥(_root_.commutator ↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3)))) := fun n ↦
    ⟨single n ⁅σ, τ⁆, map_commutatorElement (single n) σ τ ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  refine Infinite.of_injective ι fun m n hmn ↦ ?_
  have hsupp := congrArg support (congrArg Subtype.val hmn)
  rwa [support_single_of_ne hc_ne, support_single_of_ne hc_ne, Finset.singleton_inj] at hsupp

/-- The countable restricted direct product `↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3)))` is
not a BFC-group. -/
theorem not_isBFC_permFinThree_nat :
    ¬ Group.IsBFC ↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3))) := by
  rw [Group.isBFC_iff_finite_commutator]
  exact fun hfin ↦ @Infinite.not_finite _ infinite_commutator_permFinThree_nat hfin

/-- **Sharpness witness for Neumann's BFC theorem and compact FC boundedness**: the restricted
direct product `{f : ℕ → Equiv.Perm (Fin 3) | (Function.mulSupport f).Finite}` is an FC-group
whose derived subgroup is infinite and which therefore fails to be a BFC-group. -/
theorem permFinThree_isFCGroup_not_isBFC :
    Group.IsFCGroup ↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3))) ∧
      ¬ Group.IsBFC ↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3))) ∧
      Infinite ↥(_root_.commutator ↥(Subgroup.restrictedPi ℕ (Equiv.Perm (Fin 3)))) :=
  ⟨inferInstance, not_isBFC_permFinThree_nat, infinite_commutator_permFinThree_nat⟩

end RestrictedBase
