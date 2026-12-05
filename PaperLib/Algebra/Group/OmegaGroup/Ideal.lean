module

public import PaperLib.Algebra.Group.OmegaGroup.Basic
public import PaperLib.Algebra.Group.OmegaGroup.Malcev
public import PaperLib.ModelTheory.UniversalAlgebra.Congruence

/-!
# $\Omega$-Ideals, Normal $\Omega$-Ideals, Congruences, Quotients, and Permutability

This module formalizes $\Omega$-ideals (`PaperLib.IsOmegaIdeal`, `PaperLib.OmegaIdeal`), normal
$\Omega$-ideals (`PaperLib.NormalOmegaIdeal`), $\Omega$-group congruences
(`PaperLib.IsOmegaGroupCon`, `PaperLib.OmegaGroupCon`) over `AddCon` with their complete lattice
structures and forgetful bridges to `AddCon` and `FirstOrder.Language.Congruence`, Higgins's order
isomorphism between normal $\Omega$-ideals and $\Omega$-group congruences on arbitrary
$\Omega$-groups together with its Abelian specialization, quotient $\Omega$-groups
(`PaperLib.OmegaGroupCon.Quotient`) with universal factorization and the First Isomorphism Theorem
over purely algebraic languages, Mal'cev congruence permutability and composition closure
(`PaperLib.OmegaGroupCon.comp`), and separation witnesses on $\mathbb{Z}$ and
$\mathbb{Z} \times \mathbb{Z}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.IsOmegaIdeal`, `PaperLib.OmegaIdeal`, `PaperLib.NormalOmegaIdeal`: coordinatewise
  $\mathcal{L}$-absorbing (and normal) additive subgroups with complete lattice structures.
- `PaperLib.IsOmegaGroupCon`, `PaperLib.OmegaGroupCon`: $\mathcal{L}$-compatible additive
  congruences, forgetful maps `PaperLib.OmegaGroupCon.toAddCon` and
  `PaperLib.OmegaGroupCon.toLanguageCongruence`, and complete lattice structure.
- `PaperLib.OmegaGroupCon.toOmegaIdeal`, `PaperLib.OmegaGroupCon.toNormalOmegaIdeal`,
  `PaperLib.OmegaIdeal.toOmegaGroupConOfNormal`, `PaperLib.NormalOmegaIdeal.toOmegaGroupCon`,
  `PaperLib.OmegaIdeal.toOmegaGroupCon`: ideal–congruence correspondence maps.
- `PaperLib.OmegaGroupHom.kerCon`, `PaperLib.OmegaGroupCon.Quotient`,
  `PaperLib.OmegaGroupCon.instStructureQuotient`, `PaperLib.OmegaGroupCon.quotMk`,
  `PaperLib.OmegaGroupCon.lift`, `PaperLib.OmegaGroupHom.rangeRestrict`,
  `PaperLib.OmegaGroupHom.quotientKerEquivRange`: kernel congruences, quotient $\Omega$-groups,
  and universal factorization.
- `PaperLib.OmegaGroupCon.comp`: bundled relational composition of $\Omega$-group congruences.

## Main results

- `PaperLib.OmegaIdeal.instCompleteLattice`, `PaperLib.NormalOmegaIdeal.instCompleteLattice`,
  `PaperLib.OmegaGroupCon.instCompleteLattice`, `PaperLib.OmegaIdeal.bot_eq_of_isOmegaGroup`,
  `PaperLib.NormalOmegaIdeal.bot_eq_of_isOmegaGroup`: complete lattices and bottom
  characterizations.
- `PaperLib.normalOmegaIdealConOrderIso`, `PaperLib.omegaIdealConOrderIso`,
  `PaperLib.omegaIdealConEquiv`: Higgins's ideal–congruence order isomorphisms in the general and
  Abelian cases.
- `PaperLib.OmegaGroupCon.instStructureQuotient_unique`,
  `PaperLib.OmegaGroupCon.isOmegaGroup_quotient`, `PaperLib.OmegaGroupCon.lift_unique`,
  `PaperLib.OmegaGroupCon.injective_lift_iff`: quotient uniqueness, $\Omega$-group inheritance, and
  First Isomorphism Theorem (`PaperLib.OmegaGroupHom.quotientKerEquivRange`).
- `PaperLib.OmegaGroupCon.isTernaryCongruence_addGroupMalcevOp`,
  `PaperLib.OmegaGroupCon.exists_congruence_comm`, `PaperLib.OmegaGroupCon.comp_eq_comp`,
  `PaperLib.OmegaGroupCon.comp_comm`, `PaperLib.OmegaGroupCon.comp_eq_sup`: Mal'cev congruence
  permutability and join formula.
- `PaperLib.exists_isOmegaIdeal_nontrivial`, `PaperLib.exists_normalOmegaIdeal_nontrivial`,
  `PaperLib.exists_isOmegaGroupCon_nontrivial`, `PaperLib.exists_not_isOmegaIdeal`,
  `PaperLib.exists_not_isOmegaGroupCon`: separation witnesses on $\mathbb{Z}$ and
  $\mathbb{Z} \times \mathbb{Z}$.

## References

- P. J. Higgins, *Groups with multiple operators*, Proceedings of the London Mathematical
  Society (3) **6** (1956), 366--416, `doi:10.1112/plms/s3-6.3.366`.
- A. I. Mal'cev, *On the general theory of algebraic systems* (*K obshchei teorii algebraicheskikh
  sistem*), *Mat. Sb. (N.S.)* **35**(77) (1954), 3--20.
- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.
- A. Carboni, J. Lambek, and M. C. Pedicchio, *Diagram chasing in Mal'cev categories*, *J. Pure
  Appl. Algebra* (1991), `doi:10.1016/0022-4049(91)90022-t`.

## Tags

omega-group, omega-ideal, normal omega-ideal, congruence, quotient, Mal'cev permutability
-/

public section

namespace PaperLib

section OmegaIdeals
open _root_.FirstOrder
universe u v w
variable {L : Language.{u, v}} {G : Type w} [AddGroup G] [L.Structure G]

variable (L) in
/-- Predicate (`IsOmegaIdeal L I`) stating that an additive subgroup $I \le G$ absorbs every
function symbol $\omega$ of $\mathcal{L}$ in each coordinate. -/
@[expose] def IsOmegaIdeal (I : AddSubgroup G) : Prop :=
  ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → G) ⦃u : G⦄,
    u ∈ I → Language.Structure.funMap ω (Function.update a i u) ∈ I

variable (L) in
/-- Definitional equality for `IsOmegaIdeal`. -/
lemma isOmegaIdeal_def (I : AddSubgroup G) :
    IsOmegaIdeal L I = ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → G) ⦃u : G⦄,
      u ∈ I → Language.Structure.funMap ω (Function.update a i u) ∈ I := rfl

/-- Logical characterization of `IsOmegaIdeal`. -/
@[grind =] lemma isOmegaIdeal_iff {I : AddSubgroup G} :
    IsOmegaIdeal L I ↔ ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → G) ⦃u : G⦄,
      u ∈ I → Language.Structure.funMap ω (Function.update a i u) ∈ I := Iff.rfl

variable (L G) in
/-- Bundled *$\Omega$-ideals* (`OmegaIdeal L G`), defined as the subtype of additive subgroups
$I \le G$ satisfying `IsOmegaIdeal`. -/
@[expose] def OmegaIdeal : Type w := {I : AddSubgroup G // IsOmegaIdeal L I}

namespace OmegaIdeal
/-- `SetLike` instance for $\Omega$-ideals. -/
instance instSetLike : SetLike (OmegaIdeal L G) G where
  coe I := I.1; coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Pointwise extensionality for $\Omega$-ideals. -/
@[ext] lemma ext {I₁ I₂ : OmegaIdeal L G} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ := SetLike.ext h

/-- Partial order on $\Omega$-ideals by set inclusion. -/
instance instPartialOrder : PartialOrder (OmegaIdeal L G) := .ofSetLike (OmegaIdeal L G)

/-- `AddSubgroupClass` instance for $\Omega$-ideals. -/
instance instAddSubgroupClass : AddSubgroupClass (OmegaIdeal L G) G where
  add_mem {I} := I.1.add_mem'; zero_mem {I} := I.1.zero_mem'; neg_mem {I} := I.1.neg_mem'

/-- Construct a bundled $\Omega$-ideal from `I : AddSubgroup G` and `IsOmegaIdeal L I`. -/
@[expose] def mk (I : AddSubgroup G) (hI : IsOmegaIdeal L I) : OmegaIdeal L G := ⟨I, hI⟩

/-- Definitional equality for `OmegaIdeal.mk`. -/
lemma mk_def (I : AddSubgroup G) (hI : IsOmegaIdeal L I) : mk I hI = ⟨I, hI⟩ := rfl

/-- Membership in `OmegaIdeal.mk I hI` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_mk (I : AddSubgroup G) (hI : IsOmegaIdeal L I) (x : G) :
    x ∈ mk I hI ↔ x ∈ I := Iff.rfl

/-- View an $\Omega$-ideal as its underlying additive subgroup. -/
@[expose] def toAddSubgroup (I : OmegaIdeal L G) : AddSubgroup G := I.1

/-- Definitional equality for `OmegaIdeal.toAddSubgroup`. -/
lemma toAddSubgroup_def (I : OmegaIdeal L G) : I.toAddSubgroup = I.1 := rfl

/-- Membership in `I.toAddSubgroup` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_toAddSubgroup (I : OmegaIdeal L G) (x : G) :
    x ∈ I.toAddSubgroup ↔ x ∈ I := Iff.rfl

/-- The underlying set of `I.toAddSubgroup` coincides with that of `I`. -/
@[simp] lemma coe_toAddSubgroup (I : OmegaIdeal L G) : (I.toAddSubgroup : Set G) = I := rfl

/-- Monotonicity of `OmegaIdeal.toAddSubgroup`. -/
lemma toAddSubgroup_mono : Monotone (toAddSubgroup (L := L) (G := G)) := fun _ _ h ↦ h

/-- Coordinatewise absorption of a function symbol $\omega$ by an $\Omega$-ideal $I$. -/
lemma funMap_update_mem (I : OmegaIdeal L G) {n : ℕ} (ω : L.Functions n) (i : Fin n)
    (a : Fin n → G) {u : G} (hu : u ∈ I) :
    Language.Structure.funMap ω (Function.update a i u) ∈ I := I.2 ω i a hu

/-- The top $\Omega$-ideal $\top = G$ of $G$. -/
instance instTop : Top (OmegaIdeal L G) := ⟨⟨⊤, fun {_} _ _ _ {_} _ ↦ trivial⟩⟩

/-- Every element of $G$ belongs to the top $\Omega$-ideal $\top$. -/
@[simp] lemma mem_top (x : G) : x ∈ (⊤ : OmegaIdeal L G) := trivial

/-- The underlying set of the top $\Omega$-ideal $\top$ is `Set.univ`. -/
@[simp] lemma coe_top : ((⊤ : OmegaIdeal L G) : Set G) = Set.univ := rfl

/-- `OmegaIdeal L G` is inhabited by $\top$. -/
instance instInhabited : Inhabited (OmegaIdeal L G) := ⟨⊤⟩

/-- Binary intersection $I_1 \sqcap I_2$ of two $\Omega$-ideals. -/
instance instMin : Min (OmegaIdeal L G) where
  min I₁ I₂ := ⟨I₁.1 ⊓ I₂.1, fun {_} ω i a {_} hu ↦
    ⟨I₁.funMap_update_mem ω i a hu.1, I₂.funMap_update_mem ω i a hu.2⟩⟩

/-- Membership in $I_1 \sqcap I_2$ is conjunction of memberships. -/
@[simp, grind =] lemma mem_inf {I₁ I₂ : OmegaIdeal L G} {x : G} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

/-- The underlying set of $I_1 \sqcap I_2$ is the intersection of the underlying sets. -/
@[simp] lemma coe_inf (I₁ I₂ : OmegaIdeal L G) :
    ((I₁ ⊓ I₂ : OmegaIdeal L G) : Set G) = (I₁ : Set G) ∩ I₂ := rfl

/-- Arbitrary intersection $\bigsqcap \mathcal{B}$ of a set of $\Omega$-ideals. -/
instance instInfSet : InfSet (OmegaIdeal L G) where
  sInf ℬ :=
    ⟨{ carrier := ⋂ I ∈ ℬ, (I : Set G), zero_mem' := Set.mem_iInter₂.2 fun I _ ↦ zero_mem I
       add_mem' := fun ha hb ↦ Set.mem_iInter₂.2 fun I hI ↦
         add_mem (Set.mem_iInter₂.1 ha I hI) (Set.mem_iInter₂.1 hb I hI)
       neg_mem' := fun ha ↦ Set.mem_iInter₂.2 fun I hI ↦ neg_mem (Set.mem_iInter₂.1 ha I hI) },
     fun {_} ω i a {_} hu ↦ Set.mem_iInter₂.2 fun I hI ↦
       I.funMap_update_mem ω i a (Set.mem_iInter₂.1 hu I hI)⟩

/-- Membership in $\mathrm{sInf}\;\mathcal{B}$ holds iff membership holds in all $I \in
\mathcal{B}$. -/
@[simp, grind =] lemma mem_sInf {ℬ : Set (OmegaIdeal L G)} {x : G} :
    x ∈ sInf ℬ ↔ ∀ I ∈ ℬ, x ∈ I := Set.mem_iInter₂

/-- The underlying set of $\mathrm{sInf}\;\mathcal{B}$ is the intersection over $I \in
\mathcal{B}$. -/
@[simp] lemma coe_sInf (ℬ : Set (OmegaIdeal L G)) :
    ((sInf ℬ : OmegaIdeal L G) : Set G) = ⋂ I ∈ ℬ, (I : Set G) := rfl

/-- Membership in an indexed infimum $\bigsqcap_i I_i$ of $\Omega$-ideals. -/
@[simp, grind =] lemma mem_iInf {ι : Sort*} {I : ι → OmegaIdeal L G} {x : G} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- The underlying set of an indexed infimum $\bigsqcap_i I_i$ is the indexed intersection. -/
@[simp] lemma coe_iInf {ι : Sort*} (I : ι → OmegaIdeal L G) :
    ((⨅ i, I i : OmegaIdeal L G) : Set G) = ⋂ i, (I i : Set G) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Ordered by inclusion, the $\Omega$-ideals of $G$ form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (OmegaIdeal L G) :=
  { completeLatticeOfInf (OmegaIdeal L G) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), top := ⊤, le_top := fun _ x _ ↦ mem_top x
    inf := (· ⊓ ·), sInf := InfSet.sInf, le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- On any $\Omega$-group $G$, the trivial subgroup $\bot = \{0\}$ is an $\Omega$-ideal. -/
lemma isOmegaIdeal_bot (hG : IsOmegaGroup L G) : IsOmegaIdeal L (⊥ : AddSubgroup G) :=
  fun {_} ω i a {_} hu ↦
    AddSubgroup.mem_bot.mpr ((AddSubgroup.mem_bot.mp hu).symm ▸ hG.funMap_update_zero ω i a)

/-- On any $\Omega$-group $G$, the bottom $\Omega$-ideal $\bot$ is $\{0\}$. -/
lemma bot_eq_of_isOmegaGroup (hG : IsOmegaGroup L G) :
    (⊥ : OmegaIdeal L G) = ⟨⊥, isOmegaIdeal_bot hG⟩ :=
  le_antisymm (sInf_le (Set.mem_univ _))
    (fun _ hx ↦ (AddSubgroup.mem_bot.mp hx).symm ▸ zero_mem _)

/-- On any $\Omega$-group $G$, the underlying set of $\bot : \mathrm{OmegaIdeal}\;L\;G$ is
$\{0\}$. -/
lemma coe_bot_of_isOmegaGroup (hG : IsOmegaGroup L G) :
    ((⊥ : OmegaIdeal L G) : Set G) = {0} := by
  rw [bot_eq_of_isOmegaGroup hG]; exact AddSubgroup.coe_bot

/-- On any $\Omega$-group $G$, an element belongs to $\bot : \mathrm{OmegaIdeal}\;L\;G$ iff it is
$0$. -/
lemma mem_bot_iff_eq_zero (hG : IsOmegaGroup L G) {x : G} :
    x ∈ (⊥ : OmegaIdeal L G) ↔ x = 0 := by
  rw [bot_eq_of_isOmegaGroup hG]; exact AddSubgroup.mem_bot

end OmegaIdeal
end OmegaIdeals

section NormalOmegaIdeals
open _root_.FirstOrder
universe u v w
variable {L : Language.{u, v}} {G : Type w} [AddGroup G] [L.Structure G]

variable (L G) in
/-- Bundled *normal $\Omega$-ideals* (`NormalOmegaIdeal L G`), defined as the subtype of
$\Omega$-ideals $I$ of $G$ whose underlying additive subgroup is normal in $(G, +)$. -/
@[expose] def NormalOmegaIdeal : Type w := {I : OmegaIdeal L G // I.1.Normal}

namespace NormalOmegaIdeal
/-- `SetLike` instance for normal $\Omega$-ideals. -/
instance instSetLike : SetLike (NormalOmegaIdeal L G) G where
  coe I := I.1; coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Pointwise extensionality for normal $\Omega$-ideals. -/
@[ext] lemma ext {I₁ I₂ : NormalOmegaIdeal L G} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Partial order on normal $\Omega$-ideals by set inclusion. -/
instance instPartialOrder : PartialOrder (NormalOmegaIdeal L G) :=
  .ofSetLike (NormalOmegaIdeal L G)

/-- `AddSubgroupClass` instance for normal $\Omega$-ideals. -/
instance instAddSubgroupClass : AddSubgroupClass (NormalOmegaIdeal L G) G where
  add_mem {I} := I.1.1.add_mem'; zero_mem {I} := I.1.1.zero_mem'; neg_mem {I} := I.1.1.neg_mem'

/-- The underlying additive subgroup `I.1.1` of a normal $\Omega$-ideal `I` is normal in
$(G, +)$. -/
instance normal (I : NormalOmegaIdeal L G) : I.1.1.Normal := I.2

/-- Construct a bundled normal $\Omega$-ideal from an `OmegaIdeal` and a normality proof. -/
@[expose] def mk (I : OmegaIdeal L G) (hI : I.1.Normal := by infer_instance) :
    NormalOmegaIdeal L G :=
  ⟨I, hI⟩

/-- Definitional equality for `NormalOmegaIdeal.mk`. -/
lemma mk_def (I : OmegaIdeal L G) (hI : I.1.Normal) : mk I hI = ⟨I, hI⟩ := rfl

/-- Membership in `NormalOmegaIdeal.mk I hI` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_mk (I : OmegaIdeal L G) (hI : I.1.Normal) (x : G) :
    x ∈ mk I hI ↔ x ∈ I := Iff.rfl

/-- Forgetful projection from a normal $\Omega$-ideal to its underlying $\Omega$-ideal. -/
@[expose] def toOmegaIdeal (I : NormalOmegaIdeal L G) : OmegaIdeal L G := I.1

/-- Definitional equality for `NormalOmegaIdeal.toOmegaIdeal`. -/
lemma toOmegaIdeal_def (I : NormalOmegaIdeal L G) : I.toOmegaIdeal = I.1 := rfl

/-- Membership in `I.toOmegaIdeal` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_toOmegaIdeal (I : NormalOmegaIdeal L G) (x : G) :
    x ∈ I.toOmegaIdeal ↔ x ∈ I := Iff.rfl

/-- The underlying set of `I.toOmegaIdeal` coincides with that of `I`. -/
@[simp] lemma coe_toOmegaIdeal (I : NormalOmegaIdeal L G) : (I.toOmegaIdeal : Set G) = I := rfl

/-- Monotonicity of `NormalOmegaIdeal.toOmegaIdeal`. -/
lemma toOmegaIdeal_mono : Monotone (toOmegaIdeal (L := L) (G := G)) := fun _ _ h ↦ h

/-- Forgetful projection from a normal $\Omega$-ideal to its underlying additive subgroup. -/
@[expose] def toAddSubgroup (I : NormalOmegaIdeal L G) : AddSubgroup G := I.1.1

/-- Definitional equality for `NormalOmegaIdeal.toAddSubgroup`. -/
lemma toAddSubgroup_def (I : NormalOmegaIdeal L G) : I.toAddSubgroup = I.1.1 := rfl

/-- Membership in `I.toAddSubgroup` coincides with membership in `I`. -/
@[simp, grind =] lemma mem_toAddSubgroup (I : NormalOmegaIdeal L G) (x : G) :
    x ∈ I.toAddSubgroup ↔ x ∈ I := Iff.rfl

/-- The underlying set of `I.toAddSubgroup` coincides with that of `I`. -/
@[simp] lemma coe_toAddSubgroup (I : NormalOmegaIdeal L G) : (I.toAddSubgroup : Set G) = I := rfl

/-- Additive conjugation closure $g + u - g \in I$ for a normal $\Omega$-ideal $I$. -/
lemma conj_mem (I : NormalOmegaIdeal L G) {u : G} (hu : u ∈ I) (g : G) : g + u - g ∈ I := by
  rw [sub_eq_add_neg]; exact I.2.conj_mem u hu g

/-- Coordinatewise absorption of a function symbol $\omega$ by a normal $\Omega$-ideal $I$. -/
lemma funMap_update_mem (I : NormalOmegaIdeal L G) {n : ℕ} (ω : L.Functions n) (i : Fin n)
    (a : Fin n → G) {u : G} (hu : u ∈ I) :
    Language.Structure.funMap ω (Function.update a i u) ∈ I := I.1.funMap_update_mem ω i a hu

/-- The top normal $\Omega$-ideal $\top = G$ of $G$. -/
instance instTop : Top (NormalOmegaIdeal L G) := ⟨⟨⊤, ⟨fun _ _ _ ↦ trivial⟩⟩⟩

/-- Every element of $G$ belongs to the top normal $\Omega$-ideal $\top$. -/
@[simp] lemma mem_top (x : G) : x ∈ (⊤ : NormalOmegaIdeal L G) := trivial

/-- The underlying set of the top normal $\Omega$-ideal $\top$ is `Set.univ`. -/
@[simp] lemma coe_top : ((⊤ : NormalOmegaIdeal L G) : Set G) = Set.univ := rfl

/-- `NormalOmegaIdeal L G` is inhabited by $\top$. -/
instance instInhabited : Inhabited (NormalOmegaIdeal L G) := ⟨⊤⟩

/-- Binary intersection $I_1 \sqcap I_2$ of two normal $\Omega$-ideals. -/
instance instMin : Min (NormalOmegaIdeal L G) where
  min I₁ I₂ := ⟨I₁.1 ⊓ I₂.1, ⟨fun n hn g ↦ ⟨I₁.2.conj_mem n hn.1 g, I₂.2.conj_mem n hn.2 g⟩⟩⟩

/-- Membership in $I_1 \sqcap I_2$ is conjunction of memberships. -/
@[simp, grind =] lemma mem_inf {I₁ I₂ : NormalOmegaIdeal L G} {x : G} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

/-- The underlying set of $I_1 \sqcap I_2$ is the intersection of the underlying sets. -/
@[simp] lemma coe_inf (I₁ I₂ : NormalOmegaIdeal L G) :
    ((I₁ ⊓ I₂ : NormalOmegaIdeal L G) : Set G) = (I₁ : Set G) ∩ I₂ := rfl

/-- Arbitrary intersection $\bigsqcap \mathcal{B}$ of a set of normal $\Omega$-ideals. -/
instance instInfSet : InfSet (NormalOmegaIdeal L G) where
  sInf ℬ :=
    ⟨⟨{ carrier := ⋂ I ∈ ℬ, (I : Set G), zero_mem' := Set.mem_iInter₂.2 fun I _ ↦ zero_mem I
        add_mem' := fun ha hb ↦ Set.mem_iInter₂.2 fun I hI ↦
          add_mem (Set.mem_iInter₂.1 ha I hI) (Set.mem_iInter₂.1 hb I hI)
        neg_mem' := fun ha ↦ Set.mem_iInter₂.2 fun I hI ↦ neg_mem (Set.mem_iInter₂.1 ha I hI) },
      fun {_} ω i a {_} hu ↦ Set.mem_iInter₂.2 fun I hI ↦
        I.funMap_update_mem ω i a (Set.mem_iInter₂.1 hu I hI)⟩,
     ⟨fun n hn g ↦ Set.mem_iInter₂.2 fun I hI ↦
        I.2.conj_mem n (Set.mem_iInter₂.1 hn I hI) g⟩⟩

/-- Membership in $\mathrm{sInf}\;\mathcal{B}$ holds iff membership holds in all $I \in
\mathcal{B}$. -/
@[simp, grind =] lemma mem_sInf {ℬ : Set (NormalOmegaIdeal L G)} {x : G} :
    x ∈ sInf ℬ ↔ ∀ I ∈ ℬ, x ∈ I := Set.mem_iInter₂

/-- The underlying set of $\mathrm{sInf}\;\mathcal{B}$ is the intersection over $I \in
\mathcal{B}$. -/
@[simp] lemma coe_sInf (ℬ : Set (NormalOmegaIdeal L G)) :
    ((sInf ℬ : NormalOmegaIdeal L G) : Set G) = ⋂ I ∈ ℬ, (I : Set G) := rfl

/-- Membership in an indexed infimum $\bigsqcap_i I_i$ of normal $\Omega$-ideals. -/
@[simp, grind =] lemma mem_iInf {ι : Sort*} {I : ι → NormalOmegaIdeal L G} {x : G} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- The underlying set of an indexed infimum $\bigsqcap_i I_i$ is the indexed intersection. -/
@[simp] lemma coe_iInf {ι : Sort*} (I : ι → NormalOmegaIdeal L G) :
    ((⨅ i, I i : NormalOmegaIdeal L G) : Set G) = ⋂ i, (I i : Set G) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Ordered by inclusion, the normal $\Omega$-ideals of $G$ form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (NormalOmegaIdeal L G) :=
  { completeLatticeOfInf (NormalOmegaIdeal L G) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), top := ⊤, le_top := fun _ x _ ↦ mem_top x
    inf := (· ⊓ ·), sInf := InfSet.sInf, le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- On any $\Omega$-group $G$, the bottom normal $\Omega$-ideal $\bot$ is $\{0\}$. -/
lemma bot_eq_of_isOmegaGroup (hG : IsOmegaGroup L G) :
    (⊥ : NormalOmegaIdeal L G) =
      ⟨⟨⊥, OmegaIdeal.isOmegaIdeal_bot hG⟩,
        ⟨fun n hn g ↦ by
          rw [AddSubgroup.mem_bot] at hn ⊢; simp only [hn, add_zero, add_neg_cancel]⟩⟩ :=
  le_antisymm (sInf_le (Set.mem_univ _))
    (fun _ hx ↦ (AddSubgroup.mem_bot.mp hx).symm ▸ zero_mem _)

/-- On any $\Omega$-group $G$, the underlying set of $\bot : \mathrm{NormalOmegaIdeal}\;L\;G$ is
$\{0\}$. -/
lemma coe_bot_of_isOmegaGroup (hG : IsOmegaGroup L G) :
    ((⊥ : NormalOmegaIdeal L G) : Set G) = {0} := by
  rw [bot_eq_of_isOmegaGroup hG]; exact AddSubgroup.coe_bot

/-- On any $\Omega$-group $G$, an element belongs to $\bot : \mathrm{NormalOmegaIdeal}\;L\;G$ iff
it is $0$. -/
lemma mem_bot_iff_eq_zero (hG : IsOmegaGroup L G) {x : G} :
    x ∈ (⊥ : NormalOmegaIdeal L G) ↔ x = 0 := by
  rw [bot_eq_of_isOmegaGroup hG]; exact AddSubgroup.mem_bot

end NormalOmegaIdeal
end NormalOmegaIdeals

section OmegaGroupCongruences
open _root_.FirstOrder
universe u v w
variable {L : Language.{u, v}} {G : Type w} [Add G] [L.Structure G]

variable (L) in
/-- Predicate (`IsOmegaGroupCon L c`) stating that an additive congruence $c$ on $G$ is compatible
with every function symbol $\omega$ of $\mathcal{L}$. -/
@[expose] def IsOmegaGroupCon (c : AddCon G) : Prop :=
  ∀ ⦃n : ℕ⦄ (ω : L.Functions n) ⦃a b : Fin n → G⦄,
    (∀ i, c (a i) (b i)) → c (Language.Structure.funMap ω a) (Language.Structure.funMap ω b)

variable (L) in
/-- Definitional equality for `IsOmegaGroupCon`. -/
lemma isOmegaGroupCon_def (c : AddCon G) :
    IsOmegaGroupCon L c = ∀ ⦃n : ℕ⦄ (ω : L.Functions n) ⦃a b : Fin n → G⦄,
      (∀ i, c (a i) (b i)) →
        c (Language.Structure.funMap ω a) (Language.Structure.funMap ω b) := rfl

/-- Logical characterization of `IsOmegaGroupCon`. -/
@[grind =] lemma isOmegaGroupCon_iff {c : AddCon G} :
    IsOmegaGroupCon L c ↔ ∀ ⦃n : ℕ⦄ (ω : L.Functions n) ⦃a b : Fin n → G⦄,
      (∀ i, c (a i) (b i)) →
        c (Language.Structure.funMap ω a) (Language.Structure.funMap ω b) := Iff.rfl

variable (L G) in
/-- Bundled *$\Omega$-group congruences* (`OmegaGroupCon L G`), defined as the subtype of additive
congruences `c : AddCon G` satisfying `IsOmegaGroupCon`. -/
@[expose] def OmegaGroupCon : Type w := {c : AddCon G // IsOmegaGroupCon L c}

namespace OmegaGroupCon
/-- `FunLike` instance coercing an $\Omega$-group congruence to a binary relation on $G$. -/
instance instFunLike : FunLike (OmegaGroupCon L G) G (G → Prop) where
  coe c := c.1; coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Pointwise extensionality for $\Omega$-group congruences. -/
@[ext] lemma ext {c₁ c₂ : OmegaGroupCon L G} (h : ∀ x y : G, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- Construct a bundled $\Omega$-group congruence from `c : AddCon G` and `IsOmegaGroupCon L c`. -/
@[expose] def mk (c : AddCon G) (hc : IsOmegaGroupCon L c) : OmegaGroupCon L G := ⟨c, hc⟩

/-- Definitional equality for `OmegaGroupCon.mk`. -/
lemma mk_def (c : AddCon G) (hc : IsOmegaGroupCon L c) : mk c hc = ⟨c, hc⟩ := rfl

/-- The relation `OmegaGroupCon.mk c hc` coincides with `c`. -/
@[simp, grind =] lemma mk_rel (c : AddCon G) (hc : IsOmegaGroupCon L c) (x y : G) :
    mk c hc x y ↔ c x y := Iff.rfl

/-- Reflexivity of an $\Omega$-group congruence: $c(x, x)$ for every $x$. -/
protected lemma refl (c : OmegaGroupCon L G) (x : G) : c x x := c.1.refl x

/-- Symmetry of an $\Omega$-group congruence: $c(x, y) \implies c(y, x)$. -/
protected lemma symm {c : OmegaGroupCon L G} {x y : G} (h : c x y) : c y x := c.1.symm h

/-- Transitivity of an $\Omega$-group congruence: $c(x, y) \wedge c(y, z) \implies c(x, z)$. -/
protected lemma trans {c : OmegaGroupCon L G} {x y z : G} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.1.trans h₁ h₂

/-- An $\Omega$-group congruence preserves addition. -/
protected lemma add {c : OmegaGroupCon L G} {x₁ y₁ x₂ y₂ : G} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (x₁ + x₂) (y₁ + y₂) := c.1.add h₁ h₂

/-- Compatibility of an $\Omega$-group congruence with every function symbol $\omega$. -/
lemma funMap_compat (c : OmegaGroupCon L G) {n : ℕ} (ω : L.Functions n) {a b : Fin n → G}
    (h : ∀ i, c (a i) (b i)) :
    c (Language.Structure.funMap ω a) (Language.Structure.funMap ω b) := c.2 ω h

/-- Forgetful map viewing an $\Omega$-group congruence as an additive congruence `AddCon G`. -/
@[expose] def toAddCon (c : OmegaGroupCon L G) : AddCon G := c.1

/-- Definitional equality for `OmegaGroupCon.toAddCon`. -/
lemma toAddCon_def (c : OmegaGroupCon L G) : c.toAddCon = c.1 := rfl

/-- The relation `c.toAddCon` coincides with `c`. -/
@[simp, grind =] lemma toAddCon_rel (c : OmegaGroupCon L G) (x y : G) :
    c.toAddCon x y ↔ c x y := Iff.rfl

/-- The underlying relation function of `c.toAddCon` coincides with that of `c`. -/
@[simp] lemma coe_toAddCon (c : OmegaGroupCon L G) : ⇑c.toAddCon = ⇑c := rfl

/-- Forgetful map viewing an $\Omega$-group congruence as `L.Congruence G`. -/
@[expose] def toLanguageCongruence (c : OmegaGroupCon L G) : L.Congruence G :=
  ⟨c.1.toSetoid, fun {_} ω {_ _} h ↦ c.funMap_compat ω h⟩

/-- Definitional equality for `OmegaGroupCon.toLanguageCongruence`. -/
lemma toLanguageCongruence_def (c : OmegaGroupCon L G) :
    c.toLanguageCongruence = ⟨c.1.toSetoid, fun {_} ω {_ _} h ↦ c.funMap_compat ω h⟩ := rfl

/-- The relation `c.toLanguageCongruence` coincides with `c`. -/
@[simp, grind =] lemma toLanguageCongruence_rel (c : OmegaGroupCon L G) (x y : G) :
    c.toLanguageCongruence x y ↔ c x y := Iff.rfl

/-- The underlying relation function of `c.toLanguageCongruence` coincides with that of `c`. -/
@[simp] lemma coe_toLanguageCongruence (c : OmegaGroupCon L G) :
    ⇑c.toLanguageCongruence = ⇑c := rfl

/-- Inclusion order on `OmegaGroupCon L G`. -/
instance instLE : LE (OmegaGroupCon L G) := ⟨fun c₁ c₂ ↦ ∀ ⦃x y : G⦄, c₁ x y → c₂ x y⟩

/-- Characterization of `c₁ ≤ c₂` as relational implication. -/
lemma le_def {c₁ c₂ : OmegaGroupCon L G} : c₁ ≤ c₂ ↔ ∀ ⦃x y : G⦄, c₁ x y → c₂ x y := Iff.rfl

/-- Partial order on `OmegaGroupCon L G` by relational inclusion. -/
instance instPartialOrder : PartialOrder (OmegaGroupCon L G) where
  le_refl _ _ _ h := h; le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Least $\Omega$-group congruence $\bot$, given by equality on $G$. -/
instance instBot : Bot (OmegaGroupCon L G) :=
  ⟨⟨⊥, fun {_} ω {_ _} h ↦ congrArg (Language.Structure.funMap ω) (funext h)⟩⟩

/-- The bottom $\Omega$-group congruence relates `x` and `y` iff `x = y`. -/
@[simp] lemma bot_rel {x y : G} : (⊥ : OmegaGroupCon L G) x y ↔ x = y := Iff.rfl

/-- Greatest $\Omega$-group congruence $\top$, relating all pairs in $G$. -/
instance instTop : Top (OmegaGroupCon L G) := ⟨⟨⊤, fun {_} _ {_ _} _ ↦ trivial⟩⟩

/-- The top $\Omega$-group congruence relates every pair of elements. -/
@[simp] lemma top_rel (x y : G) : (⊤ : OmegaGroupCon L G) x y := trivial

/-- `OmegaGroupCon L G` is inhabited by $\bot$. -/
instance instInhabited : Inhabited (OmegaGroupCon L G) := ⟨⊥⟩

/-- Binary infimum $c_1 \sqcap c_2$ of $\Omega$-group congruences. -/
instance instMin : Min (OmegaGroupCon L G) :=
  ⟨fun c₁ c₂ ↦ ⟨c₁.1 ⊓ c₂.1, fun {_} ω {_ _} h ↦
    ⟨c₁.funMap_compat ω fun i ↦ (h i).1, c₂.funMap_compat ω fun i ↦ (h i).2⟩⟩⟩

/-- Two elements are related by $c_1 \sqcap c_2$ iff they are related by both $c_1$ and $c_2$. -/
@[simp, grind =] lemma inf_rel {c₁ c₂ : OmegaGroupCon L G} {x y : G} :
    (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

/-- Arbitrary infimum $\bigsqcap S$ of a set of $\Omega$-group congruences. -/
instance instInfSet : InfSet (OmegaGroupCon L G) where
  sInf S :=
    ⟨{ r := fun x y ↦ ∀ c ∈ S, c x y
       iseqv := ⟨fun x c _ ↦ c.refl x, fun h c hc ↦ c.symm (h c hc),
         fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩
       add' := fun h₁ h₂ c hc ↦ c.add (h₁ c hc) (h₂ c hc) },
     fun {_} ω {_ _} h c hc ↦ c.funMap_compat ω fun i ↦ h i c hc⟩

/-- Two elements are related by `sInf S` iff they are related by every $c \in S$. -/
@[simp, grind =] lemma sInf_rel {S : Set (OmegaGroupCon L G)} {x y : G} :
    sInf S x y ↔ ∀ c ∈ S, c x y := Iff.rfl

/-- Two elements are related by $\bigsqcap_i c_i$ iff they are related by every $c_i$. -/
@[simp, grind =] lemma iInf_rel {ι : Sort*} {c : ι → OmegaGroupCon L G} {x y : G} :
    (⨅ i, c i) x y ↔ ∀ i, c i x y := by simp only [iInf, sInf_rel, Set.forall_mem_range]

/-- Complete lattice structure on `OmegaGroupCon L G`. -/
instance instCompleteLattice : CompleteLattice (OmegaGroupCon L G) where
  __ := completeLatticeOfInf (OmegaGroupCon L G) fun _ ↦
    ⟨fun c hc _ _ h ↦ h c hc, fun _ hc _ _ h _ hd ↦ hc hd h⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ _ h := h.1; inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤; le_top _ _ _ _ := trivial; bot := ⊥; bot_le c x _ h := (bot_rel.mp h) ▸ c.refl x

/-- The forgetful map `OmegaGroupCon.toAddCon` is monotone. -/
theorem toAddCon_mono : Monotone (toAddCon (L := L) (G := G)) := fun _ _ h _ _ hxy ↦ h hxy

/-- The forgetful map `OmegaGroupCon.toLanguageCongruence` is monotone. -/
theorem toLanguageCongruence_mono : Monotone (toLanguageCongruence (L := L) (G := G)) :=
  fun _ _ h _ _ hxy ↦ h hxy

end OmegaGroupCon
end OmegaGroupCongruences

section HigginsIdealCongruenceCorrespondence
open _root_.FirstOrder
universe u v w
variable {L : Language.{u, v}} {G : Type w} [AddGroup G] [L.Structure G]

namespace OmegaGroupCon
/-- An $\Omega$-group congruence preserves negation: $c(x, y) \implies c(-x, -y)$. -/
protected lemma neg {c : OmegaGroupCon L G} {x y : G} (h : c x y) : c (-x) (-y) := c.1.neg h

/-- An $\Omega$-group congruence preserves subtraction. -/
protected lemma sub {c : OmegaGroupCon L G} {x₁ y₁ x₂ y₂ : G} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (x₁ - x₂) (y₁ - y₂) := c.1.sub h₁ h₂

/-- An $\Omega$-group congruence preserves additive conjugation $g + x - g$. -/
protected lemma conj {c : OmegaGroupCon L G} {x y : G} (h : c x y) (g : G) :
    c (g + x - g) (g + y - g) := c.sub (c.add (c.refl g) h) (c.refl g)

/-- Two elements $x, y \in G$ are congruent under $c$ iff $x - y$ is congruent to $0$. -/
theorem rel_iff_sub_rel_zero (c : OmegaGroupCon L G) (x y : G) : c x y ↔ c (x - y) 0 :=
  ⟨fun h ↦ by simpa only [sub_self] using c.sub h (c.refl y),
    fun h ↦ by simpa only [sub_add_cancel, zero_add] using c.add h (c.refl y)⟩

/-- The zero congruence class $I_c = \{x \in G \mid c(x, 0)\}$ of $c$ as an $\Omega$-ideal. -/
@[expose] def toOmegaIdeal (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) : OmegaIdeal L G :=
  ⟨{ carrier := {x : G | c x 0}, zero_mem' := c.refl 0
     add_mem' := fun hx hy ↦ by have h := c.add hx hy; rwa [add_zero] at h
     neg_mem' := fun hx ↦ by have h := c.neg hx; rwa [neg_zero] at h },
   fun {_} ω i a {_} hu ↦ by
     have h_upd : ∀ j, c (Function.update a i _ j) (Function.update a i 0 j) := fun j ↦ by
       rcases eq_or_ne j i with rfl | hne
       · simpa using hu
       · simp only [Function.update_of_ne hne, c.refl (a j)]
     have hop := c.funMap_compat ω h_upd; rwa [hG.funMap_update_zero] at hop⟩

/-- The underlying set of `c.toOmegaIdeal hG` is $\{x \in G \mid c(x, 0)\}$. -/
lemma toOmegaIdeal_def (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) :
    (c.toOmegaIdeal hG : Set G) = {x : G | c x 0} := rfl

/-- Membership in `c.toOmegaIdeal hG` holds iff `c x 0`. -/
@[simp, grind =] lemma mem_toOmegaIdeal (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) (x : G) :
    x ∈ c.toOmegaIdeal hG ↔ c x 0 := Iff.rfl

/-- The zero congruence class $I_c$ of any $\Omega$-group congruence $c$ is normal in $(G, +)$. -/
theorem normal_toOmegaIdeal (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) :
    (c.toOmegaIdeal hG).1.Normal :=
  ⟨fun n hn g ↦ by
    change c (g + n + -g) 0
    simpa only [sub_eq_add_neg, add_zero, add_neg_cancel] using c.conj hn g⟩

/-- The zero congruence class $I_c = \{x \in G \mid c(x, 0)\}$ as a normal $\Omega$-ideal. -/
@[expose] def toNormalOmegaIdeal (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) :
    NormalOmegaIdeal L G :=
  ⟨c.toOmegaIdeal hG, c.normal_toOmegaIdeal hG⟩

/-- Definitional equality for `OmegaGroupCon.toNormalOmegaIdeal`. -/
lemma toNormalOmegaIdeal_def (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) :
    c.toNormalOmegaIdeal hG = ⟨c.toOmegaIdeal hG, c.normal_toOmegaIdeal hG⟩ := rfl

/-- Membership in `c.toNormalOmegaIdeal hG` holds iff `c x 0`. -/
@[simp, grind =] lemma mem_toNormalOmegaIdeal (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G)
    (x : G) : x ∈ c.toNormalOmegaIdeal hG ↔ c x 0 := Iff.rfl

/-- The underlying $\Omega$-ideal of `c.toNormalOmegaIdeal hG` is `c.toOmegaIdeal hG`. -/
@[simp] lemma toOmegaIdeal_toNormalOmegaIdeal (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) :
    (c.toNormalOmegaIdeal hG).toOmegaIdeal = c.toOmegaIdeal hG := rfl
end OmegaGroupCon

namespace OmegaIdeal
/-- On any (not necessarily Abelian) $\Omega$-group $G$, every $\Omega$-ideal $I$ whose underlying
additive subgroup is normal in $(G, +)$ induces an $\Omega$-group congruence
$\theta_I(x, y) \iff x - y \in I$. -/
@[expose] def toOmegaGroupConOfNormal (hG : IsOmegaGroup L G) (I : OmegaIdeal L G)
    [hN : I.1.Normal] : OmegaGroupCon L G :=
  ⟨{ r := fun x y ↦ x - y ∈ I
     iseqv := ⟨fun x ↦ by simpa only [sub_self] using zero_mem I,
       fun h ↦ by simpa only [neg_sub] using neg_mem h,
       fun h₁ h₂ ↦ by simpa only [sub_add_sub_cancel] using add_mem h₁ h₂⟩
     add' := fun {x₁ y₁ x₂ y₂} h₁ h₂ ↦ by
       have hsum : (x₁ + (x₂ - y₂) + -x₁) + (x₁ - y₁) ∈ I :=
         add_mem (hN.conj_mem (x₂ - y₂) h₂ x₁) h₁
       have heq : (x₁ + (x₂ - y₂) + -x₁) + (x₁ - y₁) = (x₁ + x₂) - (y₁ + y₂) := by
         simp only [sub_eq_add_neg, neg_add_rev, add_assoc, neg_add_cancel_left]
       rwa [heq] at hsum },
   fun {_} ω {a d} hab ↦ by
     refine hG.funMap_sub_mem_of_hybridTuple_mem ω I fun i ↦ ?_
     rw [← update_hybridTuple_self d a i]
     exact I.funMap_update_mem ω i (hybridTuple d a i) (hab i)⟩

/-- The underlying relation of `I.toOmegaGroupConOfNormal hG` is `(fun x y ↦ x - y ∈ I)`. -/
lemma toOmegaGroupConOfNormal_def (hG : IsOmegaGroup L G) (I : OmegaIdeal L G) [I.1.Normal] :
    (I.toOmegaGroupConOfNormal hG).1.r = fun x y ↦ x - y ∈ I := rfl

/-- Two elements are related by `I.toOmegaGroupConOfNormal hG` iff `x - y ∈ I`. -/
@[simp, grind =] lemma toOmegaGroupConOfNormal_rel (hG : IsOmegaGroup L G) (I : OmegaIdeal L G)
    [I.1.Normal] (x y : G) : I.toOmegaGroupConOfNormal hG x y ↔ x - y ∈ I := Iff.rfl
end OmegaIdeal

namespace NormalOmegaIdeal
/-- The difference $\Omega$-group congruence $\theta_I(x, y) \iff x - y \in I$ associated with a
normal $\Omega$-ideal $I \trianglelefteq_\Omega G$. -/
@[expose] def toOmegaGroupCon (hG : IsOmegaGroup L G) (I : NormalOmegaIdeal L G) :
    OmegaGroupCon L G :=
  I.1.toOmegaGroupConOfNormal hG

/-- Definitional equality for `NormalOmegaIdeal.toOmegaGroupCon`. -/
lemma toOmegaGroupCon_def (hG : IsOmegaGroup L G) (I : NormalOmegaIdeal L G) :
    I.toOmegaGroupCon hG = I.1.toOmegaGroupConOfNormal hG := rfl

/-- Two elements are related by `I.toOmegaGroupCon hG` iff `x - y ∈ I`. -/
@[simp, grind =] lemma toOmegaGroupCon_rel (hG : IsOmegaGroup L G) (I : NormalOmegaIdeal L G)
    (x y : G) : I.toOmegaGroupCon hG x y ↔ x - y ∈ I := Iff.rfl
end NormalOmegaIdeal
/-- **Higgins Ideal–Congruence Order Isomorphism (General Case)**: on any $\Omega$-group $G$,
$I \mapsto \theta_I$ and $c \mapsto I_c$ form an order isomorphism between normal $\Omega$-ideals
and $\Omega$-group congruences. -/
@[expose] def normalOmegaIdealConOrderIso (hG : IsOmegaGroup L G) :
    NormalOmegaIdeal L G ≃o OmegaGroupCon L G where
  toFun := NormalOmegaIdeal.toOmegaGroupCon hG
  invFun := OmegaGroupCon.toNormalOmegaIdeal hG
  left_inv I := by ext x; simp
  right_inv c := by ext x y; simp [← c.rel_iff_sub_rel_zero]
  map_rel_iff' {I₁ I₂} := by
    simp only [Equiv.coe_fn_mk]
    exact ⟨fun h x hx ↦ by
      simpa only [NormalOmegaIdeal.toOmegaGroupCon_rel, sub_zero] using
        @h x 0 (by simpa only [NormalOmegaIdeal.toOmegaGroupCon_rel, sub_zero] using hx),
      fun h _ _ hxy ↦ h hxy⟩

/-- Definitional equality for the underlying equivalence of `normalOmegaIdealConOrderIso`. -/
lemma normalOmegaIdealConOrderIso_def (hG : IsOmegaGroup L G) :
    (normalOmegaIdealConOrderIso hG).toEquiv =
      { toFun := NormalOmegaIdeal.toOmegaGroupCon hG, invFun := OmegaGroupCon.toNormalOmegaIdeal hG
        left_inv := (normalOmegaIdealConOrderIso hG).left_inv
        right_inv := (normalOmegaIdealConOrderIso hG).right_inv } := rfl

/-- The forward map of `normalOmegaIdealConOrderIso hG` sends `I` to `x - y ∈ I`. -/
@[simp, grind =] lemma normalOmegaIdealConOrderIso_apply (hG : IsOmegaGroup L G)
    (I : NormalOmegaIdeal L G) (x y : G) :
    normalOmegaIdealConOrderIso hG I x y ↔ x - y ∈ I := Iff.rfl

/-- The inverse of `normalOmegaIdealConOrderIso hG` sends `c` to `c.toNormalOmegaIdeal hG`. -/
@[simp, grind =] lemma normalOmegaIdealConOrderIso_symm_apply (hG : IsOmegaGroup L G)
    (c : OmegaGroupCon L G) :
    (normalOmegaIdealConOrderIso hG).symm c = c.toNormalOmegaIdeal hG := rfl

end HigginsIdealCongruenceCorrespondence

section AbelianOmegaIdealEquiv
open _root_.FirstOrder
universe u v w
variable {L : Language.{u, v}} {G : Type w} [AddCommGroup G] [L.Structure G]

namespace OmegaIdeal
/-- In an Abelian $\Omega$-group $G$, every $\Omega$-ideal $I$ induces an $\Omega$-group congruence
$\theta_I(x, y) \iff x - y \in I$. -/
@[expose] def toOmegaGroupCon (hG : IsOmegaGroup L G) (I : OmegaIdeal L G) :
    OmegaGroupCon L G :=
  I.toOmegaGroupConOfNormal hG

/-- The underlying relation of `I.toOmegaGroupCon hG` is `(fun x y ↦ x - y ∈ I)`. -/
lemma toOmegaGroupCon_def (hG : IsOmegaGroup L G) (I : OmegaIdeal L G) :
    (I.toOmegaGroupCon hG).1.r = fun x y ↦ x - y ∈ I := rfl

/-- Two elements are related by `I.toOmegaGroupCon hG` iff `x - y ∈ I`. -/
@[simp, grind =] lemma toOmegaGroupCon_rel (hG : IsOmegaGroup L G) (I : OmegaIdeal L G)
    (x y : G) : I.toOmegaGroupCon hG x y ↔ x - y ∈ I := Iff.rfl
end OmegaIdeal
/-- **Higgins Ideal–Congruence Order Isomorphism (Abelian Case)**: $I \mapsto \theta_I$ and
$c \mapsto I_c$ form an order isomorphism between $\Omega$-ideals and $\Omega$-group congruences
on an Abelian $\Omega$-group. -/
@[expose] def omegaIdealConOrderIso (hG : IsOmegaGroup L G) :
    OmegaIdeal L G ≃o OmegaGroupCon L G where
  toFun := OmegaIdeal.toOmegaGroupCon hG; invFun := OmegaGroupCon.toOmegaIdeal hG
  left_inv I := by ext x; simp
  right_inv c := by ext x y; simp [← c.rel_iff_sub_rel_zero]
  map_rel_iff' {I₁ I₂} := by
    simp only [Equiv.coe_fn_mk]
    exact ⟨fun h x hx ↦ by
      simpa only [OmegaIdeal.toOmegaGroupCon_rel, sub_zero] using
        @h x 0 (by simpa only [OmegaIdeal.toOmegaGroupCon_rel, sub_zero] using hx),
      fun h _ _ hxy ↦ h hxy⟩

/-- Definitional equality for the underlying equivalence of `omegaIdealConOrderIso`. -/
lemma omegaIdealConOrderIso_def (hG : IsOmegaGroup L G) :
    (omegaIdealConOrderIso hG).toEquiv =
      { toFun := OmegaIdeal.toOmegaGroupCon hG, invFun := OmegaGroupCon.toOmegaIdeal hG
        left_inv := (omegaIdealConOrderIso hG).left_inv
        right_inv := (omegaIdealConOrderIso hG).right_inv } := rfl

/-- The forward map of `omegaIdealConOrderIso hG` sends `I` to `x - y ∈ I`. -/
@[simp, grind =] lemma omegaIdealConOrderIso_apply (hG : IsOmegaGroup L G)
    (I : OmegaIdeal L G) (x y : G) : (omegaIdealConOrderIso hG I) x y ↔ x - y ∈ I := Iff.rfl

/-- The inverse of `omegaIdealConOrderIso hG` sends `c` to `c.toOmegaIdeal hG`. -/
@[simp, grind =] lemma omegaIdealConOrderIso_symm_apply (hG : IsOmegaGroup L G)
    (c : OmegaGroupCon L G) : (omegaIdealConOrderIso hG).symm c = c.toOmegaIdeal hG := rfl

/-- **Higgins Ideal–Congruence Equivalence**: $I \mapsto \theta_I$ and $c \mapsto I_c$ form a
bijection between $\Omega$-ideals and $\Omega$-group congruences on an Abelian $\Omega$-group. -/
@[expose] def omegaIdealConEquiv (hG : IsOmegaGroup L G) :
    OmegaIdeal L G ≃ OmegaGroupCon L G :=
  (omegaIdealConOrderIso hG).toEquiv

/-- Definitional equality for `omegaIdealConEquiv`. -/
lemma omegaIdealConEquiv_def (hG : IsOmegaGroup L G) :
    omegaIdealConEquiv hG = (omegaIdealConOrderIso hG).toEquiv := rfl

/-- The forward map of `omegaIdealConEquiv hG` sends `I` to `x - y ∈ I`. -/
@[simp, grind =] lemma omegaIdealConEquiv_apply (hG : IsOmegaGroup L G)
    (I : OmegaIdeal L G) (x y : G) : (omegaIdealConEquiv hG I) x y ↔ x - y ∈ I := Iff.rfl

/-- The inverse of `omegaIdealConEquiv hG` sends `c` to `c.toOmegaIdeal hG`. -/
@[simp, grind =] lemma omegaIdealConEquiv_symm_apply (hG : IsOmegaGroup L G)
    (c : OmegaGroupCon L G) : (omegaIdealConEquiv hG).symm c = c.toOmegaIdeal hG := rfl

end AbelianOmegaIdealEquiv

section QuotientOmegaGroups
open _root_.FirstOrder
universe u v w₁ w₂
variable {L : Language.{u, v}} {G : Type w₁} {H : Type w₂}
  [AddGroup G] [AddGroup H] [L.Structure G] [L.Structure H]

namespace OmegaGroupHom
/-- The kernel congruence $\ker(f) = \{(x, y) \mid f(x) = f(y)\}$ of an $\Omega$-group
homomorphism $f \colon G \to H$. -/
@[expose] def kerCon (f : OmegaGroupHom L G H) : OmegaGroupCon L G :=
  ⟨_root_.AddCon.ker f.toAddMonoidHom, fun {_} ω {a b} hab ↦ by
    change f (Language.Structure.funMap ω a) = f (Language.Structure.funMap ω b)
    rw [f.map_funMap ω a, f.map_funMap ω b]
    exact congrArg (Language.Structure.funMap ω) (funext hab)⟩

/-- The underlying additive congruence of `f.kerCon` is `AddCon.ker f.toAddMonoidHom`. -/
lemma kerCon_def (f : OmegaGroupHom L G H) :
    f.kerCon.toAddCon = _root_.AddCon.ker f.toAddMonoidHom := rfl

/-- Two elements are related by `f.kerCon` iff they have the same image under `f`. -/
@[simp, grind =] lemma kerCon_rel (f : OmegaGroupHom L G H) (x y : G) :
    f.kerCon x y ↔ f x = f y := Iff.rfl

/-- The kernel congruence `f.kerCon` equals $\bot$ if and only if $f$ is injective. -/
theorem kerCon_eq_bot_iff (f : OmegaGroupHom L G H) :
    f.kerCon = ⊥ ↔ Function.Injective f := by
  rw [eq_bot_iff]
  exact ⟨fun h _ _ hxy ↦ OmegaGroupCon.bot_rel.mp (h ((f.kerCon_rel _ _).mpr hxy)),
    fun h _ _ hxy ↦ OmegaGroupCon.bot_rel.mpr (h ((f.kerCon_rel _ _).mp hxy))⟩
end OmegaGroupHom

namespace OmegaGroupCon
/-- The additive quotient group $G/c$ modulo an $\Omega$-group congruence $c$, inheriting
`AddGroup` (and `AddCommGroup` when $G$ is Abelian) from `AddCon.Quotient`. -/
protected abbrev Quotient (c : OmegaGroupCon L G) : Type w₁ := c.toAddCon.Quotient

/-- Tuple induction principle on `Fin n → c.Quotient` lifting to coset tuples of `G`. -/
@[elab_as_elim] protected lemma induction_on_fin {c : OmegaGroupCon L G} :
    ∀ {n : ℕ} {P : (Fin n → c.Quotient) → Prop} (q : Fin n → c.Quotient),
      (∀ a : Fin n → G, P (fun i ↦ (a i : c.Quotient))) → P q
  | 0, _, q, h => by
    have hq : q = fun i ↦ ((Fin.elim0 i : G) : c.Quotient) := funext fun i ↦ i.elim0
    exact hq ▸ h Fin.elim0
  | _ + 1, P, q, h => by
    rw [← Fin.cons_self_tail q]
    refine _root_.AddCon.induction_on (q 0) fun x₀ ↦
      OmegaGroupCon.induction_on_fin
        (P := fun t ↦ P (Fin.cons (x₀ : c.Quotient) t)) (Fin.tail q) fun a ↦ ?_
    have hcons : @Fin.cons _ (fun _ ↦ c.Quotient) (x₀ : c.Quotient) (fun i ↦ (a i : c.Quotient)) =
        fun i ↦ (@Fin.cons _ (fun _ ↦ G) x₀ a i : c.Quotient) :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons]; exact h (@Fin.cons _ (fun _ ↦ G) x₀ a)

/-- Canonical $\mathcal{L}$-structure on $G/c$ over a purely algebraic language $\mathcal{L}$,
interpreting $\omega^{G/c}([a_0]_c, \dots, [a_{n-1}]_c) = [\omega^G(a_0, \dots, a_{n-1})]_c$. -/
instance instStructureQuotient [L.IsAlgebraic] (c : OmegaGroupCon L G) :
    L.Structure c.Quotient where
  funMap {n} ω q :=
    _root_.Quotient.finLiftOn (S := fun _ : Fin n ↦ c.toAddCon.toSetoid) q
      (fun a ↦ c.toAddCon.mk' (Language.Structure.funMap ω a))
      fun _ _ h ↦ (c.toAddCon.eq).mpr (c.funMap_compat ω h)
  RelMap {_} r _ := IsEmpty.elim' inferInstance r

/-- Function symbols on $G/c$ evaluate on coset tuples by lifting $\omega^G$. -/
@[simp] lemma coe_funMap [L.IsAlgebraic] (c : OmegaGroupCon L G) {n : ℕ} (ω : L.Functions n)
    (a : Fin n → G) :
    Language.Structure.funMap ω (fun i ↦ (a i : c.Quotient)) =
      ((Language.Structure.funMap ω a : G) : c.Quotient) :=
  congrFun₂ (_root_.Quotient.finLiftOn_mk (S := fun _ : Fin n ↦ c.toAddCon.toSetoid)
    (β := c.Quotient) a) (fun b ↦ c.toAddCon.mk' (Language.Structure.funMap ω b)) _

/-- The canonical quotient $\Omega$-group homomorphism $\pi_c \colon G \to G/c$. -/
@[expose] def quotMk [L.IsAlgebraic] (c : OmegaGroupCon L G) : OmegaGroupHom L G c.Quotient :=
  ⟨c.toAddCon.mk', fun {_} ω a ↦ (c.coe_funMap ω a).symm,
    fun {_} r ↦ IsEmpty.elim' inferInstance r⟩

/-- The underlying additive monoid homomorphism of `c.quotMk` is `c.toAddCon.mk'`. -/
lemma quotMk_def [L.IsAlgebraic] (c : OmegaGroupCon L G) :
    c.quotMk.toAddMonoidHom = c.toAddCon.mk' := rfl

/-- Evaluating `c.quotMk` at `x` yields its coset `(x : c.Quotient)`. -/
@[simp, grind =] lemma quotMk_apply [L.IsAlgebraic] (c : OmegaGroupCon L G) (x : G) :
    c.quotMk x = (x : c.Quotient) := rfl

/-- Two elements have the same image under `c.quotMk` iff they are related by `c`. -/
lemma quotMk_eq_iff [L.IsAlgebraic] {c : OmegaGroupCon L G} {x y : G} :
    c.quotMk x = c.quotMk y ↔ c x y := c.toAddCon.eq

/-- The quotient homomorphism $\pi_c \colon G \to G/c$ is surjective. -/
theorem quotMk_surjective [L.IsAlgebraic] (c : OmegaGroupCon L G) :
    Function.Surjective c.quotMk := _root_.AddCon.mk'_surjective

/-- The kernel congruence of the quotient projection $\pi_c \colon G \to G/c$ equals $c$. -/
@[simp, grind =] theorem kerCon_quotMk [L.IsAlgebraic] (c : OmegaGroupCon L G) :
    c.quotMk.kerCon = c := ext fun _ _ ↦ c.toAddCon.eq

/-- Uniqueness of the quotient $\mathcal{L}$-structure: `instStructureQuotient` is the unique
$\mathcal{L}$-structure on $G/c$ making the additive quotient projection `c.toAddCon.mk'` an
$\Omega$-group homomorphism. -/
theorem instStructureQuotient_unique [L.IsAlgebraic] (c : OmegaGroupCon L G)
    (S : L.Structure c.Quotient) (hS : @IsOmegaGroupHom L G c.Quotient _ _ _ S c.toAddCon.mk') :
    S = c.instStructureQuotient := by
  ext n f q
  · refine OmegaGroupCon.induction_on_fin q fun a ↦ ?_
    exact (@IsOmegaGroupHom.map_funMap L G c.Quotient _ _ _ S c.toAddCon.mk' hS n f a).symm.trans
      (c.coe_funMap f a).symm
  · exact IsEmpty.elim' inferInstance f

/-- Over a purely algebraic language $\mathcal{L}$, the quotient $G/c$ of an $\Omega$-group $G$
modulo an $\Omega$-group congruence $c$ is an $\Omega$-group. -/
theorem isOmegaGroup_quotient [L.IsAlgebraic] (hG : IsOmegaGroup L G) (c : OmegaGroupCon L G) :
    IsOmegaGroup L c.Quotient := by
  rw [isOmegaGroup_iff]; intro n ω i q x y
  refine OmegaGroupCon.induction_on_fin q fun a ↦ _root_.AddCon.induction_on₂ x y fun u v ↦ ?_
  have hup : ∀ w : G,
      Function.update (fun j ↦ (a j : c.Quotient)) i (w : c.Quotient) =
        fun j ↦ (Function.update a i w j : c.Quotient) :=
    fun w ↦ (Function.comp_update (fun g : G ↦ (g : c.Quotient)) a i w).symm
  rw [← _root_.AddCon.coe_add, hup (u + v), hup u, hup v, c.coe_funMap, c.coe_funMap,
    c.coe_funMap, ← _root_.AddCon.coe_add, hG.funMap_update_add ω i a u v]

/-- Universal quotient factorization: any $\Omega$-group homomorphism $f \colon G \to H$ with
$c \le \ker(f)$ descends to an $\Omega$-group homomorphism $\overline{f} \colon G/c \to H$. -/
@[expose] def lift [L.IsAlgebraic] (c : OmegaGroupCon L G) (f : OmegaGroupHom L G H)
    (hf : c ≤ f.kerCon) : OmegaGroupHom L c.Quotient H :=
  ⟨c.toAddCon.lift f.toAddMonoidHom fun _ _ h ↦
      (f.kerCon_rel _ _).mp (hf ((c.toAddCon_rel _ _).mp h)),
    fun {_} ω q ↦ OmegaGroupCon.induction_on_fin q fun a ↦ by
      rw [c.coe_funMap]; exact f.map_funMap ω a,
    fun {_} r ↦ IsEmpty.elim' inferInstance r⟩

/-- The underlying additive monoid homomorphism of `c.lift f hf` is `c.toAddCon.lift`. -/
lemma lift_def [L.IsAlgebraic] (c : OmegaGroupCon L G) (f : OmegaGroupHom L G H)
    (hf : c ≤ f.kerCon) :
    (c.lift f hf).toAddMonoidHom =
      c.toAddCon.lift f.toAddMonoidHom fun _ _ h ↦
        (f.kerCon_rel _ _).mp (hf ((c.toAddCon_rel _ _).mp h)) := rfl

/-- Evaluating `c.lift f hf` on a coset `(x : c.Quotient)` yields `f x`. -/
@[simp, grind =] lemma lift_coe [L.IsAlgebraic] (c : OmegaGroupCon L G) (f : OmegaGroupHom L G H)
    (hf : c ≤ f.kerCon) (x : G) : c.lift f hf (x : c.Quotient) = f x := rfl

/-- Evaluating `c.lift f hf` at `c.quotMk x` yields `f x`. -/
lemma lift_quotMk [L.IsAlgebraic] (c : OmegaGroupCon L G) (f : OmegaGroupHom L G H)
    (hf : c ≤ f.kerCon) (x : G) : c.lift f hf (c.quotMk x) = f x := rfl

/-- Precomposing `c.lift f hf` with `c.quotMk` recovers `f`. -/
@[simp, grind =] lemma lift_comp_quotMk [L.IsAlgebraic] (c : OmegaGroupCon L G)
    (f : OmegaGroupHom L G H) (hf : c ≤ f.kerCon) :
    (c.lift f hf).comp c.quotMk = f := by ext; rfl

/-- $\Omega$-group homomorphisms out of $G/c$ are uniquely determined by precomposition with
`c.quotMk`. -/
theorem hom_ext [L.IsAlgebraic] {c : OmegaGroupCon L G} {g₁ g₂ : OmegaGroupHom L c.Quotient H}
    (h : g₁.comp c.quotMk = g₂.comp c.quotMk) : g₁ = g₂ := by
  ext q; exact _root_.AddCon.induction_on q fun x ↦ DFunLike.congr_fun h x

/-- Uniqueness in the universal property of the quotient $\Omega$-group $G/c$. -/
theorem lift_unique [L.IsAlgebraic] {c : OmegaGroupCon L G} {f : OmegaGroupHom L G H}
    (hf : c ≤ f.kerCon) {g : OmegaGroupHom L c.Quotient H} (hg : g.comp c.quotMk = f) :
    g = c.lift f hf :=
  hom_ext (hg.trans (c.lift_comp_quotMk f hf).symm)

/-- The descended homomorphism `c.lift f hf` is injective if and only if $c = \ker(f)$. -/
theorem injective_lift_iff [L.IsAlgebraic] {c : OmegaGroupCon L G} {f : OmegaGroupHom L G H}
    (hf : c ≤ f.kerCon) : Function.Injective (c.lift f hf) ↔ c = f.kerCon := by
  refine ⟨fun hinj ↦ le_antisymm hf fun _ _ hxy ↦ (c.toAddCon.eq).mp (hinj hxy),
    fun hEq q₁ q₂ ↦ _root_.AddCon.induction_on₂ q₁ q₂ fun x y hxy ↦
      (c.toAddCon.eq).mpr (hEq.symm ▸ (f.kerCon_rel x y).mpr hxy)⟩

/-- The range of `c.lift f hf` coincides with `f.range`. -/
@[simp] theorem range_lift [L.IsAlgebraic] (c : OmegaGroupCon L G) (f : OmegaGroupHom L G H)
    (hf : c ≤ f.kerCon) : (c.lift f hf).range = f.range := by
  ext y; refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨c.quotMk x, hx⟩⟩
  rintro ⟨q, rfl⟩; exact _root_.AddCon.induction_on q fun x ↦ ⟨x, rfl⟩
end OmegaGroupCon

namespace OmegaGroupHom
/-- Corestriction of $f \colon G \to H$ onto its homomorphic image `f.range` as an $\Omega$-group
homomorphism over a purely algebraic language. -/
@[expose] def rangeRestrict [L.IsAlgebraic] (f : OmegaGroupHom L G H) :
    OmegaGroupHom L G f.range :=
  ⟨{ toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, map_zero' := Subtype.ext (map_zero f)
     map_add' := fun x y ↦ Subtype.ext (map_add f x y) },
    fun {_} ω a ↦ Subtype.ext (f.map_funMap ω a), fun {_} r ↦ IsEmpty.elim' inferInstance r⟩

/-- Definitional equality for `OmegaGroupHom.rangeRestrict`. -/
lemma rangeRestrict_def [L.IsAlgebraic] (f : OmegaGroupHom L G H) (x : G) :
    f.rangeRestrict x = ⟨f x, ⟨x, rfl⟩⟩ := rfl

/-- Coercing `f.rangeRestrict x` to `H` yields `f x`. -/
@[simp, grind =] lemma coe_rangeRestrict [L.IsAlgebraic] (f : OmegaGroupHom L G H) (x : G) :
    (f.rangeRestrict x : H) = f x := rfl

/-- **First Isomorphism Theorem for $\Omega$-Groups**: over a purely algebraic language
$\mathcal{L}$, any $\Omega$-group homomorphism $f \colon G \to H$ induces a canonical
$\Omega$-group isomorphism $G/\ker(f) \xrightarrow{\sim} f(G)$. -/
@[expose] noncomputable def quotientKerEquivRange [L.IsAlgebraic] (f : OmegaGroupHom L G H) :
    OmegaGroupEquiv L f.kerCon.Quotient f.range :=
  let g : OmegaGroupHom L f.kerCon.Quotient f.range :=
    f.kerCon.lift f.rangeRestrict fun _ _ h ↦ Subtype.ext h
  have hbij : Function.Bijective g :=
    ⟨fun q₁ q₂ ↦ _root_.AddCon.induction_on₂ q₁ q₂ fun _ _ hxy ↦
        (f.kerCon.toAddCon.eq).mpr (congrArg Subtype.val hxy),
      fun ⟨_, x, rfl⟩ ↦ ⟨(x : f.kerCon.Quotient), rfl⟩⟩
  ⟨{ toEquiv := Equiv.ofBijective g hbij, map_add' := fun q₁ q₂ ↦ map_add g q₁ q₂ },
    fun {_} ω q ↦ g.map_funMap ω q, fun {_} r ↦ IsEmpty.elim' inferInstance r⟩

/-- Evaluating `f.quotientKerEquivRange` agrees with lifting `f.rangeRestrict` along `f.kerCon`. -/
lemma quotientKerEquivRange_def [L.IsAlgebraic] (f : OmegaGroupHom L G H) (q : f.kerCon.Quotient) :
    f.quotientKerEquivRange q =
      f.kerCon.lift f.rangeRestrict (fun _ _ h ↦ Subtype.ext h) q := rfl

/-- Evaluating `f.quotientKerEquivRange` on a coset `(x : f.kerCon.Quotient)` yields `f x` in
`f.range`. -/
@[simp, grind =] lemma quotientKerEquivRange_coe [L.IsAlgebraic] (f : OmegaGroupHom L G H)
    (x : G) : f.quotientKerEquivRange (x : f.kerCon.Quotient) = ⟨f x, ⟨x, rfl⟩⟩ := rfl

/-- Evaluating `f.quotientKerEquivRange` on `f.kerCon.quotMk x` yields `f x` in `f.range`. -/
lemma quotientKerEquivRange_quotMk [L.IsAlgebraic] (f : OmegaGroupHom L G H) (x : G) :
    f.quotientKerEquivRange (f.kerCon.quotMk x) = ⟨f x, ⟨x, rfl⟩⟩ := rfl

/-- The inverse of `f.quotientKerEquivRange` sends `⟨f x, hx⟩` back to `(x : f.kerCon.Quotient)`. -/
@[simp, grind =] lemma quotientKerEquivRange_symm_apply [L.IsAlgebraic] (f : OmegaGroupHom L G H)
    (x : G) (hx : f x ∈ f.range := ⟨x, rfl⟩) :
    f.quotientKerEquivRange.symm ⟨f x, hx⟩ = (x : f.kerCon.Quotient) :=
  f.quotientKerEquivRange.symm_apply_apply (x : f.kerCon.Quotient)
end OmegaGroupHom
end QuotientOmegaGroups

section OmegaGroupCongruencePermutability
open _root_.FirstOrder
universe u v w
variable {L : Language.{u, v}} {G : Type w} [AddGroup G] [L.Structure G]

namespace OmegaGroupCon
/-- Every $\Omega$-group congruence $c$ is a ternary congruence for `addGroupMalcevOp`. -/
theorem isTernaryCongruence_addGroupMalcevOp (c : OmegaGroupCon L G) :
    IsTernaryCongruence (addGroupMalcevOp (G := G)) c :=
  AddCon.isTernaryCongruence_addGroupMalcevOp c.toAddCon

/-- Given $c(y, z)$, any $x \in G$ is congruent under $c$ to $x - y + z$. -/
lemma rel_sub_add_self (c : OmegaGroupCon L G) (x : G) {y z : G} (h : c y z) :
    c x (x - y + z) := AddCon.rel_sub_add_of_right c.toAddCon h

/-- Given $c(x, y)$, the Mal'cev witness $x - y + z$ is congruent under $c$ to $z$. -/
lemma sub_add_rel_self (c : OmegaGroupCon L G) {x y : G} (h : c x y) (z : G) :
    c (x - y + z) z := AddCon.sub_add_rel_of_left c.toAddCon h

/-- **Mal'cev Congruence Permutability (Witness Form)**: for any $\Omega$-group congruences
$c_1, c_2$ on $G$, if $c_1(x, y)$ and $c_2(y, z)$ hold, then $\exists w \in G,\; c_2(x, w) \wedge
c_1(w, z)$. -/
theorem exists_congruence_comm (c₁ c₂ : OmegaGroupCon L G) {x y z : G}
    (h₁ : c₁ x y) (h₂ : c₂ y z) : ∃ w : G, c₂ x w ∧ c₁ w z :=
  ⟨x - y + z, c₂.rel_sub_add_self x h₂, c₁.sub_add_rel_self h₁ z⟩

/-- **Mal'cev Congruence Permutability for $\Omega$-Groups**: $c_1 \circ c_2 = c_2 \circ c_1$. -/
theorem comp_eq_comp (c₁ c₂ : OmegaGroupCon L G) : Relation.Comp c₁ c₂ = Relation.Comp c₂ c₁ :=
  AddCon.comp_eq_comp c₁.toAddCon c₂.toAddCon

/-- The relational composition $c_1 \circ c_2$ of $\Omega$-group congruences is an equivalence
relation. -/
theorem equivalence_comp (c₁ c₂ : OmegaGroupCon L G) : Equivalence (Relation.Comp c₁ c₂) :=
  AddCon.equivalence_comp c₁.toAddCon c₂.toAddCon

/-- The relational composition $c_1 \circ c_2$ is a ternary congruence for `addGroupMalcevOp`. -/
theorem isTernaryCongruence_comp (c₁ c₂ : OmegaGroupCon L G) :
    IsTernaryCongruence (addGroupMalcevOp (G := G)) (Relation.Comp c₁ c₂) :=
  AddCon.isTernaryCongruence_comp c₁.toAddCon c₂.toAddCon

/-- The relational composition $c_1 \circ c_2$ of two $\Omega$-group congruences on $G$, packaged
as a bundled $\Omega$-group congruence `OmegaGroupCon L G`. -/
@[expose] def comp (c₁ c₂ : OmegaGroupCon L G) : OmegaGroupCon L G :=
  ⟨AddCon.comp c₁.toAddCon c₂.toAddCon, fun {_} ω {a b} hab ↦ by
    choose u hu using fun i ↦ (AddCon.comp_rel c₁.toAddCon c₂.toAddCon).mp (hab i)
    exact (AddCon.comp_rel c₁.toAddCon c₂.toAddCon).mpr
      ⟨Language.Structure.funMap ω u,
        c₁.funMap_compat ω fun i ↦ (hu i).1, c₂.funMap_compat ω fun i ↦ (hu i).2⟩⟩

/-- The underlying additive congruence of `c₁.comp c₂` is `c₁.toAddCon.comp c₂.toAddCon`. -/
lemma comp_def (c₁ c₂ : OmegaGroupCon L G) :
    (c₁.comp c₂).toAddCon = AddCon.comp c₁.toAddCon c₂.toAddCon := rfl

/-- Two elements are related by `c₁.comp c₂` iff they are related by `Relation.Comp c₁ c₂`. -/
@[simp, grind =] lemma comp_rel (c₁ c₂ : OmegaGroupCon L G) {x z : G} :
    c₁.comp c₂ x z ↔ Relation.Comp c₁ c₂ x z := Iff.rfl

/-- The underlying relation function of `c₁.comp c₂` is `Relation.Comp c₁ c₂`. -/
lemma coe_comp (c₁ c₂ : OmegaGroupCon L G) : ⇑(c₁.comp c₂) = Relation.Comp c₁ c₂ := rfl

/-- Bundled relational composition of $\Omega$-group congruences is commutative:
`c₁.comp c₂ = c₂.comp c₁`. -/
theorem comp_comm (c₁ c₂ : OmegaGroupCon L G) : c₁.comp c₂ = c₂.comp c₁ :=
  Subtype.ext (AddCon.comp_comm c₁.toAddCon c₂.toAddCon)

/-- In the complete lattice `OmegaGroupCon L G`, bundled relational composition coincides with the
supremum: `c₁.comp c₂ = c₁ ⊔ c₂`. -/
theorem comp_eq_sup (c₁ c₂ : OmegaGroupCon L G) : c₁.comp c₂ = c₁ ⊔ c₂ :=
  le_antisymm
    (fun _ _ ⟨_, h₁, h₂⟩ ↦
      (c₁ ⊔ c₂).trans ((le_sup_left : c₁ ≤ c₁ ⊔ c₂) h₁) ((le_sup_right : c₂ ≤ c₁ ⊔ c₂) h₂))
    (sup_le (fun _ y h₁ ↦ ⟨y, h₁, c₂.refl y⟩) (fun x _ h₂ ↦ ⟨x, c₁.refl x, h₂⟩))
end OmegaGroupCon
end OmegaGroupCongruencePermutability

section OmegaIdealWitnesses
open _root_.FirstOrder

/-- The additive subgroup $2\mathbb{Z} \le \mathbb{Z}$ is an $\Omega$-ideal over `mulLanguage`. -/
lemma isOmegaIdeal_evenIntAddSubgroup :
    IsOmegaIdeal mulLanguage OmegaSubgroup.evenIntAddSubgroup :=
  fun {n} ω i a {u} hu ↦ match n, ω with
    | _, .mul => by
      change 2 ∣ Function.update a i u 0 * Function.update a i u 1
      rcases i with ⟨_ | _ | _, hi⟩
      · simpa using dvd_mul_of_dvd_left hu (a 1)
      · simpa using dvd_mul_of_dvd_right hu (a 0)
      · omega

/-- The nontrivial proper $\Omega$-ideal $2\mathbb{Z} \triangleleft \mathbb{Z}$ over
`mulLanguage`. -/
@[expose] def evenIntOmegaIdeal : OmegaIdeal mulLanguage ℤ :=
  ⟨OmegaSubgroup.evenIntAddSubgroup, isOmegaIdeal_evenIntAddSubgroup⟩

/-- Definitional equality for `evenIntOmegaIdeal`. -/
lemma evenIntOmegaIdeal_def :
    evenIntOmegaIdeal = ⟨OmegaSubgroup.evenIntAddSubgroup, isOmegaIdeal_evenIntAddSubgroup⟩ := rfl

/-- Membership in `evenIntOmegaIdeal` holds iff `2 ∣ x`. -/
@[simp, grind =] lemma mem_evenIntOmegaIdeal (x : ℤ) : x ∈ evenIntOmegaIdeal ↔ 2 ∣ x := Iff.rfl

/-- The nontrivial proper normal $\Omega$-ideal $2\mathbb{Z} \trianglelefteq_\Omega \mathbb{Z}$
over `mulLanguage`. -/
@[expose] def evenIntNormalOmegaIdeal : NormalOmegaIdeal mulLanguage ℤ :=
  ⟨evenIntOmegaIdeal, inferInstance⟩

/-- Definitional equality for `evenIntNormalOmegaIdeal`. -/
lemma evenIntNormalOmegaIdeal_def :
    evenIntNormalOmegaIdeal = ⟨evenIntOmegaIdeal, inferInstance⟩ := rfl

/-- Membership in `evenIntNormalOmegaIdeal` holds iff `2 ∣ x`. -/
@[simp, grind =] lemma mem_evenIntNormalOmegaIdeal (x : ℤ) :
    x ∈ evenIntNormalOmegaIdeal ↔ 2 ∣ x := Iff.rfl

/-- Non-triviality witness for `evenIntOmegaIdeal`: $2 \in 2\mathbb{Z}$. -/
lemma two_mem_evenIntOmegaIdeal : (2 : ℤ) ∈ evenIntOmegaIdeal := dvd_refl 2

/-- Properness witness for `evenIntOmegaIdeal`: $1 \notin 2\mathbb{Z}$. -/
lemma one_notMem_evenIntOmegaIdeal : (1 : ℤ) ∉ evenIntOmegaIdeal := by
  rw [mem_evenIntOmegaIdeal]; omega

/-- Concrete satisfiability witness for `IsOmegaIdeal` on $\mathbb{Z}$ via $2\mathbb{Z}$. -/
lemma exists_isOmegaIdeal_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (I : {I : AddSubgroup G // I ≠ ⊥ ∧ I ≠ ⊤}), IsOmegaIdeal mulLanguage I.1 :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance,
    ⟨OmegaSubgroup.evenIntAddSubgroup,
      OmegaSubgroup.evenIntAddSubgroup_ne_bot, OmegaSubgroup.evenIntAddSubgroup_ne_top⟩,
    isOmegaIdeal_evenIntAddSubgroup⟩

/-- Concrete satisfiability witness for `NormalOmegaIdeal` on $\mathbb{Z}$ via $2\mathbb{Z}$. -/
lemma exists_normalOmegaIdeal_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddGroup G) (_ : mulLanguage.Structure G)
      (I : NormalOmegaIdeal mulLanguage G), I ≠ ⊥ ∧ I ≠ ⊤ :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, evenIntNormalOmegaIdeal,
    fun h ↦ by
      have h2 : (2 : ℤ) ∈ (⊥ : NormalOmegaIdeal mulLanguage ℤ) := h ▸ two_mem_evenIntOmegaIdeal
      rw [NormalOmegaIdeal.mem_bot_iff_eq_zero (isOmegaGroup_mulLanguage ℤ)] at h2; omega,
    fun h ↦ one_notMem_evenIntOmegaIdeal (by
      change (1 : ℤ) ∈ evenIntNormalOmegaIdeal; rw [h]; trivial)⟩

/-- The parity $\Omega$-group congruence on $\mathbb{Z}$ over `mulLanguage` associated with
`evenIntOmegaIdeal` via `omegaIdealConEquiv`. -/
@[expose] def evenIntOmegaGroupCon : OmegaGroupCon mulLanguage ℤ :=
  omegaIdealConEquiv (isOmegaGroup_mulLanguage ℤ) evenIntOmegaIdeal

/-- Definitional equality for `evenIntOmegaGroupCon`. -/
lemma evenIntOmegaGroupCon_def :
    evenIntOmegaGroupCon = omegaIdealConEquiv (isOmegaGroup_mulLanguage ℤ) evenIntOmegaIdeal := rfl

/-- Two integers are related by `evenIntOmegaGroupCon` iff `2 ∣ x - y`. -/
@[simp, grind =] lemma evenIntOmegaGroupCon_rel (x y : ℤ) :
    evenIntOmegaGroupCon x y ↔ 2 ∣ x - y := Iff.rfl

/-- Under `evenIntOmegaGroupCon`, $3$ and $1$ are congruent modulo $2\mathbb{Z}$. -/
lemma evenIntOmegaGroupCon_three_one : evenIntOmegaGroupCon 3 1 := by
  rw [evenIntOmegaGroupCon_rel]; omega

/-- Under `evenIntOmegaGroupCon`, $1$ and $0$ are not congruent modulo $2\mathbb{Z}$. -/
lemma not_evenIntOmegaGroupCon_one_zero : ¬ evenIntOmegaGroupCon 1 0 := by
  rw [evenIntOmegaGroupCon_rel]; omega

/-- Concrete satisfiability witness for `IsOmegaGroupCon` on $\mathbb{Z}$ via parity modulo $2$. -/
lemma exists_isOmegaGroupCon_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (c : {c : AddCon G // (∃ x y : G, x ≠ y ∧ c x y) ∧ (∃ x y : G, ¬ c x y)}),
      IsOmegaGroupCon mulLanguage c.1 :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance,
    ⟨evenIntOmegaGroupCon.1,
      ⟨⟨3, 1, by omega, evenIntOmegaGroupCon_three_one⟩,
        ⟨1, 0, not_evenIntOmegaGroupCon_one_zero⟩⟩⟩,
    evenIntOmegaGroupCon.2⟩

/-- `OmegaSubgroup.diagDoubleAddSubgroup` is not an $\Omega$-ideal of
$\mathbb{Z} \times \mathbb{Z}$. -/
lemma not_isOmegaIdeal_diagDoubleAddSubgroup :
    ¬ IsOmegaIdeal mulLanguage OmegaSubgroup.diagDoubleAddSubgroup := by
  intro h
  have hsq := @h 2 mulLanguageOp 0 (fun _ ↦ (1, 2)) (1, 2) (by simp)
  rw [Function.update_eq_self, OmegaSubgroup.mem_diagDoubleAddSubgroup, Language.fst_funMap,
    Language.snd_funMap, mulLanguage_funMap_two, mulLanguage_funMap_two] at hsq
  simp only [Function.comp_apply] at hsq; omega

/-- Concrete non-tautology witness for `IsOmegaIdeal` on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma exists_not_isOmegaIdeal :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (I : AddSubgroup G), ¬ IsOmegaIdeal mulLanguage I :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, inferInstance, OmegaSubgroup.diagDoubleAddSubgroup,
    not_isOmegaIdeal_diagDoubleAddSubgroup⟩

/-- Additive congruence on $\mathbb{Z} \times \mathbb{Z}$ given by $p - q \in D$. -/
@[expose] def OmegaGroupCon.diagDoubleAddCon : AddCon (ℤ × ℤ) where
  r p q := p - q ∈ OmegaSubgroup.diagDoubleAddSubgroup
  iseqv := ⟨fun p ↦ by simp, fun h ↦ by simpa using OmegaSubgroup.diagDoubleAddSubgroup.neg_mem h,
    fun h₁ h₂ ↦ by
      simpa only [sub_add_sub_cancel] using OmegaSubgroup.diagDoubleAddSubgroup.add_mem h₁ h₂⟩
  add' {p₁ q₁ p₂ q₂} h₁ h₂ :=
    (add_sub_add_comm p₁ p₂ q₁ q₂) ▸ OmegaSubgroup.diagDoubleAddSubgroup.add_mem h₁ h₂

/-- The underlying relation of `OmegaGroupCon.diagDoubleAddCon` tests membership of $p - q$ in
`OmegaSubgroup.diagDoubleAddSubgroup`. -/
lemma OmegaGroupCon.diagDoubleAddCon_def :
    OmegaGroupCon.diagDoubleAddCon.r = fun p q ↦ p - q ∈ OmegaSubgroup.diagDoubleAddSubgroup := rfl

/-- Two pairs in $\mathbb{Z} \times \mathbb{Z}$ are related by `OmegaGroupCon.diagDoubleAddCon`
iff `p.2 - q.2 = 2 * (p.1 - q.1)`. -/
@[simp, grind =] lemma OmegaGroupCon.diagDoubleAddCon_rel (p q : ℤ × ℤ) :
    OmegaGroupCon.diagDoubleAddCon p q ↔ p.2 - q.2 = 2 * (p.1 - q.1) := Iff.rfl

/-- `OmegaGroupCon.diagDoubleAddCon` does not satisfy `IsOmegaGroupCon` over `mulLanguage`. -/
lemma not_isOmegaGroupCon_diagDoubleAddCon :
    ¬ IsOmegaGroupCon mulLanguage OmegaGroupCon.diagDoubleAddCon := by
  intro h
  have hsq := @h 2 mulLanguageOp (fun _ ↦ (1, 2)) (fun _ ↦ (0, 0)) (fun _ ↦ by simp)
  simp only [OmegaGroupCon.diagDoubleAddCon_rel, Language.fst_funMap, Language.snd_funMap,
    mulLanguage_funMap_two, Function.comp_apply] at hsq; omega

/-- Concrete non-tautology witness for `IsOmegaGroupCon` on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma exists_not_isOmegaGroupCon :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (c : AddCon G), ¬ IsOmegaGroupCon mulLanguage c :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, inferInstance, OmegaGroupCon.diagDoubleAddCon,
    not_isOmegaGroupCon_diagDoubleAddCon⟩

end OmegaIdealWitnesses

end PaperLib
