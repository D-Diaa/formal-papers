module

public import PaperLib.GroupTheory.Subgroup.Radical.Defs

import PaperLib.GroupTheory.Subgroup.Radical.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Closed Group Classes, Closure Operators, and Socular/Radical Class Characterizations

This module develops the theory of closed classes of groups in `GrpCat` in universe $u$, general
closure operators on group classes, the inclusion hierarchy of the four singly-generated closed
classes (`GrpCat.cellularClass`, `GrpCat.socularClass`, `GrpCat.radicalClass`,
`GrpCat.acyclicClass`), and the algebraic characterizations of the socular and radical classes as
the fixed-point classes of the idempotent group-socle and group-radical functors
(`Subgroup.groupSocle` and `Subgroup.groupRadical`):
1. Structural projections and complete-lattice infimum stability for
   `CategoryTheory.ObjectProperty.IsColimitClosed`,
   `CategoryTheory.ObjectProperty.IsQuotientClosed`,
   `CategoryTheory.ObjectProperty.IsExtensionClosed`, and
   `CategoryTheory.ObjectProperty.IsSubgroupClosed`, together with retract closure
   (`CategoryTheory.ObjectProperty.IsColimitClosed.retract`) and the associated closure operators
   `CategoryTheory.ObjectProperty.smallColimitClosure`,
   `CategoryTheory.ObjectProperty.quotientClosure`, and
   `CategoryTheory.ObjectProperty.extensionClosure`.
2. Minimality (induction principles), closure properties, generator-monotonicity, and the
   four-fold inclusion square
   $\mathcal{C}(A) \subseteq \overline{\mathcal{C}(A)} \subseteq \mathcal{C}_t(A)$ and
   $\mathcal{C}(A) \subseteq \mathcal{C}_q(A) \subseteq \mathcal{C}_t(A)$ for the singly-generated
   closed group classes.
3. The canonical evaluation coproduct `GrpCat.cellularFreeProd` ($\bigstar_{f : A \to^* H} A$)
   with image `Subgroup.groupSocle`, and the fixed-point characterizations
   `GrpCat.socularClass_iff_groupSocle_eq_top` and
   `GrpCat.radicalClass_iff_groupRadical_eq_top`.

## Main declarations

- `CategoryTheory.ObjectProperty.IsColimitClosed.coprodI`,
  `CategoryTheory.ObjectProperty.IsColimitClosed.coequalizer`,
  `CategoryTheory.ObjectProperty.IsColimitClosed.quotient_iSup`,
  `CategoryTheory.ObjectProperty.IsColimitClosed.retract`
- `CategoryTheory.ObjectProperty.IsQuotientClosed.quotient`,
  `CategoryTheory.ObjectProperty.IsQuotientClosed.isClosedUnderIsomorphisms`,
  `CategoryTheory.ObjectProperty.isColimitClosed_of_coprodI_of_isQuotientClosed`
- `CategoryTheory.ObjectProperty.IsSubgroupClosed`,
  `CategoryTheory.ObjectProperty.isSubgroupClosed_iff`,
  `CategoryTheory.ObjectProperty.smallColimitClosure`,
  `CategoryTheory.ObjectProperty.quotientClosure`,
  `CategoryTheory.ObjectProperty.extensionClosure`
- `GrpCat.self_mem_cellularClass`, `GrpCat.cellularClass_le`,
  `GrpCat.self_mem_socularClass`, `GrpCat.socularClass_le`,
  `GrpCat.self_mem_radicalClass`, `GrpCat.radicalClass_le`,
  `GrpCat.self_mem_acyclicClass`, `GrpCat.acyclicClass_le`
- `GrpCat.cellularClass_le_acyclicClass`, `GrpCat.cellularClass_le_socularClass`,
  `GrpCat.acyclicClass_le_radicalClass`, `GrpCat.socularClass_le_radicalClass`
- `GrpCat.cellularFreeProd`, `GrpCat.cellularFreeProdOf`, `GrpCat.cellularFreeProdEval`,
  `GrpCat.range_cellularFreeProdEval`, `GrpCat.cellularFreeProd_mem_cellularClass`
- `GrpCat.socularClass_iff_groupSocle_eq_top`, `GrpCat.radicalClass_iff_groupRadical_eq_top`
-/

@[expose] public section

section GroupClassClosuresAndOperators

/- Group classes are defined as object properties on the category `GrpCat.{u}` of groups in a single
fixed universe `u`, so all group objects and indexing families in the closure predicates share
universe `u`. -/
universe u

open CategoryTheory

namespace CategoryTheory.ObjectProperty

/-- Projection of free-product closure from `CategoryTheory.ObjectProperty.IsColimitClosed`. -/
lemma IsColimitClosed.coprodI {P : ObjectProperty GrpCat.{u}} (hP : P.IsColimitClosed)
    {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)] (hG : ∀ i, P (GrpCat.of (G i))) :
    P (GrpCat.of (Monoid.CoprodI G)) :=
  hP.1 G hG

/-- Projection of coequalizer closure from `CategoryTheory.ObjectProperty.IsColimitClosed`. -/
lemma IsColimitClosed.coequalizer {P : ObjectProperty GrpCat.{u}} (hP : P.IsColimitClosed)
    {X Y : Type u} [Group X] [Group Y] (u₁ u₂ : X →* Y)
    (hX : P (GrpCat.of X)) (hY : P (GrpCat.of Y)) :
    P (GrpCat.of (Y ⧸ Subgroup.normalClosure {y : Y | ∃ x : X, y = u₁ x * (u₂ x)⁻¹})) :=
  hP.2.1 u₁ u₂ hX hY

/-- Projection of normal-subgroup-supremum quotient closure from
`CategoryTheory.ObjectProperty.IsColimitClosed`. -/
lemma IsColimitClosed.quotient_iSup {P : ObjectProperty GrpCat.{u}} (hP : P.IsColimitClosed)
    {X : Type u} [Group X] {ι : Type u} (N : ι → Subgroup X) [∀ i, (N i).Normal]
    (hX : P (GrpCat.of X)) (hN : ∀ i, P (GrpCat.of (X ⧸ N i))) :
    P (GrpCat.of (X ⧸ ⨆ i, N i)) :=
  hP.2.2 N hX hN

/-- Any isomorphism- and colimit-closed property of groups is closed under group retracts
($r \circ s = \mathrm{id}_X$), since a retract is the coequalizer of $s \circ r$ and
$\mathrm{id}_Y$. -/
lemma IsColimitClosed.retract {P : ObjectProperty GrpCat.{u}} [P.IsClosedUnderIsomorphisms]
    (hP : P.IsColimitClosed) {X Y : Type u} [Group X] [Group Y] (s : X →* Y) (r : Y →* X)
    (hrs : r.comp s = MonoidHom.id X) (hY : P (GrpCat.of Y)) :
    P (GrpCat.of X) := by
  let S : Set Y := {y : Y | ∃ y₀ : Y, y = (s.comp r) y₀ * (MonoidHom.id Y y₀)⁻¹}
  have hcoeq : P (GrpCat.of (Y ⧸ Subgroup.normalClosure S)) :=
    hP.coequalizer (s.comp r) (MonoidHom.id Y) hY hY
  have hker : Subgroup.normalClosure S = r.ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro y ⟨y₀, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.comp_apply,
        MonoidHom.id_apply]
      have hsr : r (s (r y₀)) = r y₀ := DFunLike.congr_fun hrs (r y₀)
      rw [hsr, mul_inv_cancel]
    · intro y hy
      rw [MonoidHom.mem_ker] at hy
      have hmem : (s.comp r) y⁻¹ * (MonoidHom.id Y y⁻¹)⁻¹ ∈ Subgroup.normalClosure S :=
        Subgroup.subset_normalClosure ⟨y⁻¹, rfl⟩
      simpa [MonoidHom.comp_apply, hy] using hmem
  have hsurj : Function.Surjective r := fun x ↦ ⟨s x, DFunLike.congr_fun hrs x⟩
  let e : (Y ⧸ Subgroup.normalClosure S) ≃* X :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective r hsurj)
  exact P.prop_of_iso e.toGrpIso hcoeq

/-- A quotient-closed property of groups is closed under taking the quotient by any normal
subgroup. -/
lemma IsQuotientClosed.quotient {P : ObjectProperty GrpCat.{u}} (hP : P.IsQuotientClosed)
    {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (hG : P (GrpCat.of G)) :
    P (GrpCat.of (G ⧸ N)) :=
  hP (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hG

/-- Any quotient-closed property of groups is closed under group isomorphisms. -/
lemma IsQuotientClosed.isClosedUnderIsomorphisms {P : ObjectProperty GrpCat.{u}}
    (hP : P.IsQuotientClosed) : P.IsClosedUnderIsomorphisms where
  of_iso e hX := hP e.hom.hom
    (fun y ↦ ⟨e.inv.hom y, DFunLike.congr_fun (congrArg GrpCat.Hom.hom e.inv_hom_id) y⟩) hX

/-- Any property of groups closed under free products (`Monoid.CoprodI`) and quotients
(`CategoryTheory.ObjectProperty.IsQuotientClosed`) is automatically closed under colimits
(`CategoryTheory.ObjectProperty.IsColimitClosed`). -/
lemma isColimitClosed_of_coprodI_of_isQuotientClosed {P : ObjectProperty GrpCat.{u}}
    (hcoprod : ∀ {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)],
      (∀ i, P (GrpCat.of (G i))) → P (GrpCat.of (Monoid.CoprodI G)))
    (hquot : P.IsQuotientClosed) : P.IsColimitClosed :=
  ⟨hcoprod,
    fun _ _ _ hY ↦ hquot.quotient _ hY,
    fun N _ hX _ ↦ hquot.quotient (⨆ i, N i) hX⟩

/-- Membership in the infimum $\inf S$ of a set $S$ of object properties. -/
private lemma mem_sInf_iff {C : Type*} [Category* C] {S : Set (ObjectProperty C)} {X : C} :
    sInf S X ↔ ∀ P ∈ S, P X := by
  simp

/-- The infimum of a set of isomorphism-closed object properties is isomorphism-closed. -/
lemma isClosedUnderIsomorphisms_sInf {C : Type*} [Category* C]
    {S : Set (ObjectProperty C)} (hS : ∀ P ∈ S, P.IsClosedUnderIsomorphisms) :
    (sInf S).IsClosedUnderIsomorphisms where
  of_iso e hX := mem_sInf_iff.2 fun P hP ↦
    @ObjectProperty.prop_of_iso _ _ P (hS P hP) _ _ e (mem_sInf_iff.1 hX P hP)

/-- The infimum of a set of colimit-closed object properties on `GrpCat` is colimit-closed. -/
lemma IsColimitClosed.sInf {S : Set (ObjectProperty GrpCat.{u})}
    (hS : ∀ P ∈ S, P.IsColimitClosed) : (sInf S).IsColimitClosed := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι G _ hG
    exact mem_sInf_iff.2 fun P hP ↦ (hS P hP).coprodI G fun i ↦ mem_sInf_iff.1 (hG i) P hP
  · intro X Y _ _ u₁ u₂ hX hY
    exact mem_sInf_iff.2 fun P hP ↦
      (hS P hP).coequalizer u₁ u₂ (mem_sInf_iff.1 hX P hP) (mem_sInf_iff.1 hY P hP)
  · intro X _ ι N _ hX hN
    exact mem_sInf_iff.2 fun P hP ↦
      (hS P hP).quotient_iSup N (mem_sInf_iff.1 hX P hP) fun i ↦ mem_sInf_iff.1 (hN i) P hP

/-- The infimum of a set of quotient-closed object properties on `GrpCat` is
quotient-closed. -/
lemma IsQuotientClosed.sInf {S : Set (ObjectProperty GrpCat.{u})}
    (hS : ∀ P ∈ S, P.IsQuotientClosed) : (sInf S).IsQuotientClosed := by
  intro G H _ _ f hf hG
  exact mem_sInf_iff.2 fun P hP ↦ hS P hP f hf (mem_sInf_iff.1 hG P hP)

/-- The infimum of a set of extension-closed object properties on `GrpCat` is
extension-closed. -/
lemma IsExtensionClosed.sInf {S : Set (ObjectProperty GrpCat.{u})}
    (hS : ∀ P ∈ S, P.IsExtensionClosed) : (sInf S).IsExtensionClosed := by
  intro G _ N _ hN hQ
  exact mem_sInf_iff.2 fun P hP ↦
    hS P hP N (mem_sInf_iff.1 hN P hP) (mem_sInf_iff.1 hQ P hP)

/-- An object property $P$ on `GrpCat` in universe $u$ is closed under subgroups if it is
reflected along every injective group homomorphism. -/
def IsSubgroupClosed (P : ObjectProperty GrpCat.{u}) : Prop :=
  ∀ {H G : Type u} [Group H] [Group G] (f : H →* G),
    Function.Injective f → P (GrpCat.of G) → P (GrpCat.of H)

/-- Unfolding characterization of `CategoryTheory.ObjectProperty.IsSubgroupClosed`. -/
@[simp, grind =]
lemma isSubgroupClosed_iff (P : ObjectProperty GrpCat.{u}) :
    P.IsSubgroupClosed ↔
      ∀ {H G : Type u} [Group H] [Group G] (f : H →* G),
        Function.Injective f → P (GrpCat.of G) → P (GrpCat.of H) :=
  Iff.rfl

/-- A subgroup-closed property of groups is preserved under passing to any subgroup $K \le G$. -/
lemma IsSubgroupClosed.subgroup {P : ObjectProperty GrpCat.{u}} (hP : P.IsSubgroupClosed)
    {G : Type u} [Group G] (K : Subgroup G) (hG : P (GrpCat.of G)) :
    P (GrpCat.of K) :=
  hP K.subtype K.subtype_injective hG

/-- Any subgroup-closed property of groups is closed under group isomorphisms. -/
lemma IsSubgroupClosed.isClosedUnderIsomorphisms {P : ObjectProperty GrpCat.{u}}
    (hP : P.IsSubgroupClosed) : P.IsClosedUnderIsomorphisms where
  of_iso e hX := hP e.inv.hom
    (fun y₁ y₂ h ↦ by
      have h₁ : e.hom.hom (e.inv.hom y₁) = y₁ :=
        DFunLike.congr_fun (congrArg GrpCat.Hom.hom e.inv_hom_id) y₁
      have h₂ : e.hom.hom (e.inv.hom y₂) = y₂ :=
        DFunLike.congr_fun (congrArg GrpCat.Hom.hom e.inv_hom_id) y₂
      rw [← h₁, ← h₂, h]) hX

/-- The infimum of a set of subgroup-closed object properties on `GrpCat` is
subgroup-closed. -/
lemma IsSubgroupClosed.sInf {S : Set (ObjectProperty GrpCat.{u})}
    (hS : ∀ P ∈ S, P.IsSubgroupClosed) : (sInf S).IsSubgroupClosed := by
  intro H G _ _ f hf hG
  exact mem_sInf_iff.2 fun P hP ↦ hS P hP f hf (mem_sInf_iff.1 hG P hP)

/-- Non-vacuity witness: there exists a subgroup-closed object property on small groups
(`GrpCat`) containing a nontrivial group. -/
theorem exists_nontrivial_isSubgroupClosed :
    ∃ (P : ObjectProperty GrpCat.{0}) (G : Type) (_ : Group G) (_ : Nontrivial G)
      (_ : P (GrpCat.of G)), P.IsSubgroupClosed :=
  ⟨fun X ↦ ∀ a b : X, a * b = b * a, Multiplicative (ZMod 2), inferInstance, inferInstance,
    fun a b ↦ mul_comm a b,
    fun f hf hG a b ↦ hf (by rw [map_mul, map_mul, hG (f a) (f b)])⟩

/-- Non-tautology witness: there exists an object property on small groups (`GrpCat`) that is not
subgroup-closed. -/
theorem exists_nontrivial_not_isSubgroupClosed :
    ∃ (P : ObjectProperty GrpCat.{0}), ¬ P.IsSubgroupClosed := by
  refine ⟨fun X ↦ Nontrivial X, fun h ↦ ?_⟩
  let G := Multiplicative (ZMod 2)
  have hG : Nontrivial (GrpCat.of G) := inferInstanceAs (Nontrivial G)
  have hbot : Nontrivial (GrpCat.of (⊥ : Subgroup G)) := h.subgroup ⊥ hG
  exact (not_nontrivial (⊥ : Subgroup G)) hbot

/-- The **colimit closure** of an object property $P$ on `GrpCat`, defined as the smallest
isomorphism- and colimit-closed object property containing $P$. -/
def smallColimitClosure (P : ObjectProperty GrpCat.{u}) : ObjectProperty GrpCat.{u} :=
  sInf {Q : ObjectProperty GrpCat.{u} |
    P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsColimitClosed}

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.smallColimitClosure` as an infimum of
object properties. -/
theorem smallColimitClosure_def (P : ObjectProperty GrpCat.{u}) :
    P.smallColimitClosure =
      sInf {Q : ObjectProperty GrpCat.{u} |
        P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsColimitClosed} :=
  rfl

/-- Any object property $P$ is contained in its
`CategoryTheory.ObjectProperty.smallColimitClosure`. -/
lemma le_smallColimitClosure (P : ObjectProperty GrpCat.{u}) : P ≤ P.smallColimitClosure :=
  fun _ hX ↦ mem_sInf_iff.2 fun _ hQ ↦ hQ.1 _ hX

/- Global `IsClosedUnderIsomorphisms` instance on `smallColimitClosure P`: safe because the target
head is `CategoryTheory.ObjectProperty.smallColimitClosure`. -/
/-- The colimit closure (`CategoryTheory.ObjectProperty.smallColimitClosure`) of $P$ is closed
under group isomorphisms. -/
instance instIsClosedUnderIsomorphismsSmallColimitClosure (P : ObjectProperty GrpCat.{u}) :
    P.smallColimitClosure.IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_sInf fun _ hQ ↦ hQ.2.1

/-- The colimit closure (`CategoryTheory.ObjectProperty.smallColimitClosure`) of $P$ is closed
under small colimits. -/
lemma isColimitClosed_smallColimitClosure (P : ObjectProperty GrpCat.{u}) :
    P.smallColimitClosure.IsColimitClosed :=
  IsColimitClosed.sInf fun _ hQ ↦ hQ.2.2

/-- Minimality of `CategoryTheory.ObjectProperty.smallColimitClosure`. -/
lemma smallColimitClosure_le {P Q : ObjectProperty GrpCat.{u}}
    [hiso : Q.IsClosedUnderIsomorphisms] (hPQ : P ≤ Q) (hcolim : Q.IsColimitClosed) :
    P.smallColimitClosure ≤ Q :=
  sInf_le ⟨hPQ, hiso, hcolim⟩

/-- Monotonicity of `CategoryTheory.ObjectProperty.smallColimitClosure`. -/
lemma smallColimitClosure_mono {P₁ P₂ : ObjectProperty GrpCat.{u}} (h : P₁ ≤ P₂) :
    P₁.smallColimitClosure ≤ P₂.smallColimitClosure :=
  smallColimitClosure_le (h.trans (le_smallColimitClosure P₂))
    (isColimitClosed_smallColimitClosure P₂)

/-- Idempotence of `CategoryTheory.ObjectProperty.smallColimitClosure`. -/
@[simp, grind =]
lemma smallColimitClosure_idem (P : ObjectProperty GrpCat.{u}) :
    P.smallColimitClosure.smallColimitClosure = P.smallColimitClosure :=
  le_antisymm (smallColimitClosure_le le_rfl (isColimitClosed_smallColimitClosure P))
    (le_smallColimitClosure P.smallColimitClosure)

/-- The **quotient closure** of an object property $P$ on `GrpCat`, defined as the smallest
isomorphism- and quotient-closed object property containing $P$. -/
def quotientClosure (P : ObjectProperty GrpCat.{u}) : ObjectProperty GrpCat.{u} :=
  sInf {Q : ObjectProperty GrpCat.{u} |
    P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsQuotientClosed}

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.quotientClosure` as an infimum of
object properties. -/
theorem quotientClosure_def (P : ObjectProperty GrpCat.{u}) :
    P.quotientClosure =
      sInf {Q : ObjectProperty GrpCat.{u} |
        P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsQuotientClosed} :=
  rfl

/-- Any object property $P$ is contained in its `CategoryTheory.ObjectProperty.quotientClosure`. -/
lemma le_quotientClosure (P : ObjectProperty GrpCat.{u}) : P ≤ P.quotientClosure :=
  fun _ hX ↦ mem_sInf_iff.2 fun _ hQ ↦ hQ.1 _ hX

/- Global `IsClosedUnderIsomorphisms` instance on `quotientClosure P`: safe because the target head
is `CategoryTheory.ObjectProperty.quotientClosure`. -/
/-- The quotient closure (`CategoryTheory.ObjectProperty.quotientClosure`) of $P$ is closed under
group isomorphisms. -/
instance instIsClosedUnderIsomorphismsQuotientClosure (P : ObjectProperty GrpCat.{u}) :
    P.quotientClosure.IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_sInf fun _ hQ ↦ hQ.2.1

/-- The quotient closure (`CategoryTheory.ObjectProperty.quotientClosure`) of $P$ is closed under
quotients. -/
lemma isQuotientClosed_quotientClosure (P : ObjectProperty GrpCat.{u}) :
    P.quotientClosure.IsQuotientClosed :=
  quotientClosure_def P ▸ IsQuotientClosed.sInf (S := {Q : ObjectProperty GrpCat.{u} |
    P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsQuotientClosed}) (fun _ hQ ↦ hQ.2.2)

/-- Minimality of `CategoryTheory.ObjectProperty.quotientClosure`. -/
lemma quotientClosure_le {P Q : ObjectProperty GrpCat.{u}} [hiso : Q.IsClosedUnderIsomorphisms]
    (hPQ : P ≤ Q) (hquot : Q.IsQuotientClosed) : P.quotientClosure ≤ Q :=
  sInf_le ⟨hPQ, hiso, hquot⟩

/-- Monotonicity of `CategoryTheory.ObjectProperty.quotientClosure`. -/
lemma quotientClosure_mono {P₁ P₂ : ObjectProperty GrpCat.{u}} (h : P₁ ≤ P₂) :
    P₁.quotientClosure ≤ P₂.quotientClosure :=
  quotientClosure_le (h.trans (le_quotientClosure P₂)) (isQuotientClosed_quotientClosure P₂)

/-- Idempotence of `CategoryTheory.ObjectProperty.quotientClosure`. -/
@[simp, grind =]
lemma quotientClosure_idem (P : ObjectProperty GrpCat.{u}) :
    P.quotientClosure.quotientClosure = P.quotientClosure :=
  le_antisymm (quotientClosure_le le_rfl (isQuotientClosed_quotientClosure P))
    (le_quotientClosure P.quotientClosure)

/-- The **extension closure** of an object property $P$ on `GrpCat`, defined as the smallest
isomorphism- and extension-closed object property containing $P$. -/
def extensionClosure (P : ObjectProperty GrpCat.{u}) : ObjectProperty GrpCat.{u} :=
  sInf {Q : ObjectProperty GrpCat.{u} |
    P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsExtensionClosed}

/-- Definitional unfolding of `CategoryTheory.ObjectProperty.extensionClosure` as an infimum of
object properties. -/
theorem extensionClosure_def (P : ObjectProperty GrpCat.{u}) :
    P.extensionClosure =
      sInf {Q : ObjectProperty GrpCat.{u} |
        P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsExtensionClosed} :=
  rfl

/-- Any object property $P$ is contained in its
`CategoryTheory.ObjectProperty.extensionClosure`. -/
lemma le_extensionClosure (P : ObjectProperty GrpCat.{u}) : P ≤ P.extensionClosure :=
  fun _ hX ↦ mem_sInf_iff.2 fun _ hQ ↦ hQ.1 _ hX

/- Global `IsClosedUnderIsomorphisms` instance on `extensionClosure P`: safe because the target
head is `CategoryTheory.ObjectProperty.extensionClosure`. -/
/-- The extension closure (`CategoryTheory.ObjectProperty.extensionClosure`) of $P$ is closed
under group isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtensionClosure (P : ObjectProperty GrpCat.{u}) :
    P.extensionClosure.IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_sInf fun _ hQ ↦ hQ.2.1

/-- The extension closure (`CategoryTheory.ObjectProperty.extensionClosure`) of $P$ is closed
under group extensions. -/
lemma isExtensionClosed_extensionClosure (P : ObjectProperty GrpCat.{u}) :
    P.extensionClosure.IsExtensionClosed :=
  extensionClosure_def P ▸ IsExtensionClosed.sInf (S := {Q : ObjectProperty GrpCat.{u} |
    P ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsExtensionClosed}) (fun _ hQ ↦ hQ.2.2)

/-- Minimality of `CategoryTheory.ObjectProperty.extensionClosure`. -/
lemma extensionClosure_le {P Q : ObjectProperty GrpCat.{u}} [hiso : Q.IsClosedUnderIsomorphisms]
    (hPQ : P ≤ Q) (hext : Q.IsExtensionClosed) : P.extensionClosure ≤ Q :=
  sInf_le ⟨hPQ, hiso, hext⟩

/-- Monotonicity of `CategoryTheory.ObjectProperty.extensionClosure`. -/
lemma extensionClosure_mono {P₁ P₂ : ObjectProperty GrpCat.{u}} (h : P₁ ≤ P₂) :
    P₁.extensionClosure ≤ P₂.extensionClosure :=
  extensionClosure_le (h.trans (le_extensionClosure P₂)) (isExtensionClosed_extensionClosure P₂)

/-- Idempotence of `CategoryTheory.ObjectProperty.extensionClosure`. -/
@[simp, grind =]
lemma extensionClosure_idem (P : ObjectProperty GrpCat.{u}) :
    P.extensionClosure.extensionClosure = P.extensionClosure :=
  le_antisymm (extensionClosure_le le_rfl (isExtensionClosed_extensionClosure P))
    (le_extensionClosure P.extensionClosure)

end CategoryTheory.ObjectProperty

end GroupClassClosuresAndOperators

section ClosedGroupClassesAndHierarchy

/- Group classes on `GrpCat.{u}` and their generators are indexed in a single fixed universe `u`. -/
universe u

open CategoryTheory

namespace GrpCat

variable (A : Type u) [Group A]

/-- The generator $A$ belongs to $\mathcal{C}(A)$ (`GrpCat.cellularClass`). -/
lemma self_mem_cellularClass : cellularClass A (GrpCat.of A) := by
  rw [cellularClass_def]
  exact ObjectProperty.mem_sInf_iff.2 fun _ hP ↦ hP.1

/- Global `IsClosedUnderIsomorphisms` instance on `cellularClass A`: safe because the target head
is `GrpCat.cellularClass`. -/
/-- The cellular class $\mathcal{C}(A)$ (`GrpCat.cellularClass`) is closed under group
isomorphisms. -/
instance instIsClosedUnderIsomorphismsCellularClass :
    (cellularClass A).IsClosedUnderIsomorphisms := by
  rw [cellularClass_def]
  exact ObjectProperty.isClosedUnderIsomorphisms_sInf fun _ hP ↦ hP.2.1

/-- The cellular class $\mathcal{C}(A)$ (`GrpCat.cellularClass`) is closed under small
colimits. -/
lemma isColimitClosed_cellularClass : (cellularClass A).IsColimitClosed := by
  rw [cellularClass_def]
  exact ObjectProperty.IsColimitClosed.sInf fun _ hP ↦ hP.2.2

/-- Minimality (induction principle) for `GrpCat.cellularClass`. -/
lemma cellularClass_le {P : ObjectProperty GrpCat.{u}} [hiso : P.IsClosedUnderIsomorphisms]
    (hA : P (GrpCat.of A)) (hcolim : P.IsColimitClosed) :
    cellularClass A ≤ P := by
  rw [cellularClass_def]
  exact sInf_le ⟨hA, hiso, hcolim⟩

/-- The generator $A$ belongs to $\mathcal{C}_q(A)$ (`GrpCat.socularClass`). -/
lemma self_mem_socularClass : socularClass A (GrpCat.of A) := by
  rw [socularClass_def]
  exact ObjectProperty.mem_sInf_iff.2 fun _ hP ↦ hP.1

/- Global `IsClosedUnderIsomorphisms` instance on `socularClass A`: safe because the target head
is `GrpCat.socularClass`. -/
/-- The socular class $\mathcal{C}_q(A)$ (`GrpCat.socularClass`) is closed under group
isomorphisms. -/
instance instIsClosedUnderIsomorphismsSocularClass :
    (socularClass A).IsClosedUnderIsomorphisms := by
  rw [socularClass_def]
  exact ObjectProperty.isClosedUnderIsomorphisms_sInf fun _ hP ↦ hP.2.1

/-- The socular class $\mathcal{C}_q(A)$ (`GrpCat.socularClass`) is closed under small
colimits. -/
lemma isColimitClosed_socularClass : (socularClass A).IsColimitClosed := by
  rw [socularClass_def]
  exact ObjectProperty.IsColimitClosed.sInf fun _ hP ↦ hP.2.2.1

/-- The socular class $\mathcal{C}_q(A)$ (`GrpCat.socularClass`) is closed under quotients. -/
lemma isQuotientClosed_socularClass : (socularClass A).IsQuotientClosed :=
  socularClass_def A ▸ ObjectProperty.IsQuotientClosed.sInf (S := {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧ P.IsQuotientClosed})
    (fun _ hP ↦ hP.2.2.2)

/-- Minimality (induction principle) for `GrpCat.socularClass`. -/
lemma socularClass_le {P : ObjectProperty GrpCat.{u}} [hiso : P.IsClosedUnderIsomorphisms]
    (hA : P (GrpCat.of A)) (hcolim : P.IsColimitClosed) (hquot : P.IsQuotientClosed) :
    socularClass A ≤ P := by
  rw [socularClass_def]
  exact sInf_le ⟨hA, hiso, hcolim, hquot⟩

/-- The generator $A$ belongs to $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`). -/
lemma self_mem_radicalClass : radicalClass A (GrpCat.of A) := by
  rw [radicalClass_def]
  exact ObjectProperty.mem_sInf_iff.2 fun _ hP ↦ hP.1

/- Global `IsClosedUnderIsomorphisms` instance on `radicalClass A`: safe because the target head
is `GrpCat.radicalClass`. -/
/-- The radical class $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`) is closed under group
isomorphisms. -/
instance instIsClosedUnderIsomorphismsRadicalClass :
    (radicalClass A).IsClosedUnderIsomorphisms := by
  rw [radicalClass_def]
  exact ObjectProperty.isClosedUnderIsomorphisms_sInf fun _ hP ↦ hP.2.1

/-- The radical class $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`) is closed under small
colimits. -/
lemma isColimitClosed_radicalClass : (radicalClass A).IsColimitClosed := by
  rw [radicalClass_def]
  exact ObjectProperty.IsColimitClosed.sInf fun _ hP ↦ hP.2.2.1

/-- The radical class $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`) is closed under quotients. -/
lemma isQuotientClosed_radicalClass : (radicalClass A).IsQuotientClosed :=
  radicalClass_def A ▸ ObjectProperty.IsQuotientClosed.sInf (S := {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧
      P.IsQuotientClosed ∧ P.IsExtensionClosed}) (fun _ hP ↦ hP.2.2.2.1)

/-- The radical class $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`) is closed under group
extensions. -/
lemma isExtensionClosed_radicalClass : (radicalClass A).IsExtensionClosed :=
  radicalClass_def A ▸ ObjectProperty.IsExtensionClosed.sInf (S := {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧
      P.IsQuotientClosed ∧ P.IsExtensionClosed}) (fun _ hP ↦ hP.2.2.2.2)

/-- Minimality (induction principle) for `GrpCat.radicalClass`. -/
lemma radicalClass_le {P : ObjectProperty GrpCat.{u}} [hiso : P.IsClosedUnderIsomorphisms]
    (hA : P (GrpCat.of A)) (hcolim : P.IsColimitClosed) (hquot : P.IsQuotientClosed)
    (hext : P.IsExtensionClosed) :
    radicalClass A ≤ P := by
  rw [radicalClass_def]
  exact sInf_le ⟨hA, hiso, hcolim, hquot, hext⟩

/-- The generator $A$ belongs to $\overline{\mathcal{C}(A)}$ (`GrpCat.acyclicClass`). -/
lemma self_mem_acyclicClass : acyclicClass A (GrpCat.of A) := by
  rw [acyclicClass_def]
  exact ObjectProperty.mem_sInf_iff.2 fun _ hP ↦ hP.1

/- Global `IsClosedUnderIsomorphisms` instance on `acyclicClass A`: safe because the target head
is `GrpCat.acyclicClass`. -/
/-- The acyclic class $\overline{\mathcal{C}(A)}$ (`GrpCat.acyclicClass`) is closed under group
isomorphisms. -/
instance instIsClosedUnderIsomorphismsAcyclicClass :
    (acyclicClass A).IsClosedUnderIsomorphisms := by
  rw [acyclicClass_def]
  exact ObjectProperty.isClosedUnderIsomorphisms_sInf fun _ hP ↦ hP.2.1

/-- The acyclic class $\overline{\mathcal{C}(A)}$ (`GrpCat.acyclicClass`) is closed under small
colimits. -/
lemma isColimitClosed_acyclicClass : (acyclicClass A).IsColimitClosed := by
  rw [acyclicClass_def]
  exact ObjectProperty.IsColimitClosed.sInf fun _ hP ↦ hP.2.2.1

/-- The acyclic class $\overline{\mathcal{C}(A)}$ (`GrpCat.acyclicClass`) is closed under group
extensions. -/
lemma isExtensionClosed_acyclicClass : (acyclicClass A).IsExtensionClosed :=
  acyclicClass_def A ▸ ObjectProperty.IsExtensionClosed.sInf (S := {P : ObjectProperty GrpCat.{u} |
    P (GrpCat.of A) ∧ P.IsClosedUnderIsomorphisms ∧ P.IsColimitClosed ∧ P.IsExtensionClosed})
    (fun _ hP ↦ hP.2.2.2)

/-- Minimality (induction principle) for `GrpCat.acyclicClass`. -/
lemma acyclicClass_le {P : ObjectProperty GrpCat.{u}} [hiso : P.IsClosedUnderIsomorphisms]
    (hA : P (GrpCat.of A)) (hcolim : P.IsColimitClosed) (hext : P.IsExtensionClosed) :
    acyclicClass A ≤ P := by
  rw [acyclicClass_def]
  exact sInf_le ⟨hA, hiso, hcolim, hext⟩

/-- Inclusion $\mathcal{C}(A) \subseteq \overline{\mathcal{C}(A)}$ in the hierarchy of closed
group classes. -/
theorem cellularClass_le_acyclicClass : cellularClass A ≤ acyclicClass A :=
  cellularClass_le A (self_mem_acyclicClass A) (isColimitClosed_acyclicClass A)

/-- Inclusion $\mathcal{C}(A) \subseteq \mathcal{C}_q(A)$ in the hierarchy of closed group
classes. -/
theorem cellularClass_le_socularClass : cellularClass A ≤ socularClass A :=
  cellularClass_le A (self_mem_socularClass A) (isColimitClosed_socularClass A)

/-- Inclusion $\overline{\mathcal{C}(A)} \subseteq \mathcal{C}_t(A)$ in the hierarchy of closed
group classes. -/
theorem acyclicClass_le_radicalClass : acyclicClass A ≤ radicalClass A :=
  acyclicClass_le A (self_mem_radicalClass A) (isColimitClosed_radicalClass A)
    (isExtensionClosed_radicalClass A)

/-- Inclusion $\mathcal{C}_q(A) \subseteq \mathcal{C}_t(A)$ in the hierarchy of closed group
classes. -/
theorem socularClass_le_radicalClass : socularClass A ≤ radicalClass A :=
  socularClass_le A (self_mem_radicalClass A) (isColimitClosed_radicalClass A)
    (isQuotientClosed_radicalClass A)

/-- Generator monotonicity for `GrpCat.cellularClass`: if $B \in \mathcal{C}(A)$, then
$\mathcal{C}(B) \le \mathcal{C}(A)$. -/
lemma cellularClass_le_of_mem {B : Type u} [Group B] (hB : cellularClass A (GrpCat.of B)) :
    cellularClass B ≤ cellularClass A :=
  cellularClass_le B hB (isColimitClosed_cellularClass A)

/-- Generator monotonicity for `GrpCat.socularClass`: if $B \in \mathcal{C}_q(A)$, then
$\mathcal{C}_q(B) \le \mathcal{C}_q(A)$. -/
lemma socularClass_le_of_mem {B : Type u} [Group B] (hB : socularClass A (GrpCat.of B)) :
    socularClass B ≤ socularClass A :=
  socularClass_le B hB (isColimitClosed_socularClass A) (isQuotientClosed_socularClass A)

/-- Generator monotonicity for `GrpCat.radicalClass`: if $B \in \mathcal{C}_t(A)$, then
$\mathcal{C}_t(B) \le \mathcal{C}_t(A)$. -/
lemma radicalClass_le_of_mem {B : Type u} [Group B] (hB : radicalClass A (GrpCat.of B)) :
    radicalClass B ≤ radicalClass A :=
  radicalClass_le B hB (isColimitClosed_radicalClass A) (isQuotientClosed_radicalClass A)
    (isExtensionClosed_radicalClass A)

/-- Generator monotonicity for `GrpCat.acyclicClass`: if $B \in \overline{\mathcal{C}(A)}$, then
$\overline{\mathcal{C}(B)} \le \overline{\mathcal{C}(A)}$. -/
lemma acyclicClass_le_of_mem {B : Type u} [Group B] (hB : acyclicClass A (GrpCat.of B)) :
    acyclicClass B ≤ acyclicClass A :=
  acyclicClass_le B hB (isColimitClosed_acyclicClass A) (isExtensionClosed_acyclicClass A)

end GrpCat

end ClosedGroupClassesAndHierarchy

section SocularAndRadicalClassCharacterizations

/- Characterizations of `socularClass A` and `radicalClass A` on `GrpCat.{u}` operate in a single
fixed universe `u` so that small coproducts `Monoid.CoprodI` and ordinal radical chains remain in
`GrpCat.{u}`. -/
universe u

open CategoryTheory

namespace GrpCat

variable (A : Type u) [Group A]

omit [Group A] in
/-- If a subgroup $K$ of a free product `Monoid.CoprodI` over $G$ contains the canonical image of
every factor $G_i$, then $K = \top$. -/
private lemma coprodI_eq_top_of_range_of_le {ι : Type u} {G : ι → Type u} [∀ i, Group (G i)]
    (K : Subgroup (Monoid.CoprodI G))
    (hK : ∀ i, (Monoid.CoprodI.of (M := G) (i := i)).range ≤ K) :
    K = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let φ : Monoid.CoprodI G →* K :=
    Monoid.CoprodI.lift fun i ↦
      (Monoid.CoprodI.of (M := G) (i := i)).codRestrict K fun y ↦ hK i ⟨y, rfl⟩
  have hφ : K.subtype.comp φ = MonoidHom.id (Monoid.CoprodI G) := by
    ext i y
    simp [φ]
  have hx : (K.subtype.comp φ) x = x := DFunLike.congr_fun hφ x
  rw [← hx]
  exact (φ x).2

/-- Surjective group homomorphisms preserve $S_A G = \top$ (`Subgroup.groupSocle`). -/
lemma groupSocle_eq_top_of_surjective {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : Subgroup.groupSocle A G = ⊤) :
    Subgroup.groupSocle A H = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Subgroup.groupSocle A G := by rw [hG]; trivial
  exact Subgroup.map_groupSocle_le A f ⟨x, hx, rfl⟩

/-- Free products (`Monoid.CoprodI`) preserve $S_A(G_i) = \top$ (`Subgroup.groupSocle`). -/
lemma groupSocle_coprodI_eq_top {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)]
    (hG : ∀ i, Subgroup.groupSocle A (G i) = ⊤) :
    Subgroup.groupSocle A (Monoid.CoprodI G) = ⊤ := by
  apply coprodI_eq_top_of_range_of_le
  intro i
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Subgroup.groupSocle A (G i) := by rw [hG i]; trivial
  exact Subgroup.map_groupSocle_le A (Monoid.CoprodI.of (M := G) (i := i)) ⟨x, hx, rfl⟩

/-- Free products (`Monoid.CoprodI`) preserve $T_A(G_i) = \top$ (`Subgroup.groupRadical`). -/
lemma groupRadical_coprodI_eq_top {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)]
    (hG : ∀ i, Subgroup.groupRadical A (G i) = ⊤) :
    Subgroup.groupRadical A (Monoid.CoprodI G) = ⊤ := by
  apply coprodI_eq_top_of_range_of_le
  intro i
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Subgroup.groupRadical A (G i) := by rw [hG i]; trivial
  exact Subgroup.map_groupRadical_le A (Monoid.CoprodI.of (M := G) (i := i)) ⟨x, hx, rfl⟩

/-- The free product $\bigstar_{f : A \to^* H} A$ of copies of $A$ indexed by all group
homomorphisms $A \to^* H$. -/
def cellularFreeProd (H : Type u) [Group H] : Type u :=
  Monoid.CoprodI (fun _ : A →* H ↦ A)

/-- Definitional unfolding of `GrpCat.cellularFreeProd` as a `Monoid.CoprodI` over $A \to^* H$. -/
theorem cellularFreeProd_def (H : Type u) [Group H] :
    cellularFreeProd A H = Monoid.CoprodI (fun _ : A →* H ↦ A) :=
  rfl

/- Global `Group` instance on `cellularFreeProd A H`: safe because the target head is the
semireducible type `GrpCat.cellularFreeProd`. -/
/-- Group instance on `GrpCat.cellularFreeProd`. -/
instance instGroupCellularFreeProd (H : Type u) [Group H] : Group (cellularFreeProd A H) :=
  inferInstanceAs (Group (Monoid.CoprodI (fun _ : A →* H ↦ A)))

/-- Canonical coproduct injection $A \to^* F_0(A, H)$ into `GrpCat.cellularFreeProd` for a
homomorphism $f : A \to^* H$. -/
def cellularFreeProdOf {H : Type u} [Group H] (f : A →* H) : A →* cellularFreeProd A H :=
  Monoid.CoprodI.of (M := fun _ : A →* H ↦ A) (i := f)

/-- Definitional unfolding of `GrpCat.cellularFreeProdOf` via `Monoid.CoprodI.of`. -/
theorem cellularFreeProdOf_def {H : Type u} [Group H] (f : A →* H) :
    cellularFreeProdOf A f = Monoid.CoprodI.of (M := fun _ : A →* H ↦ A) (i := f) :=
  rfl

/-- Canonical evaluation homomorphism $\varepsilon : F_0(A, H) \to^* H$ on
`GrpCat.cellularFreeProd` induced by the identity on $A \to^* H$. -/
def cellularFreeProdEval (H : Type u) [Group H] : cellularFreeProd A H →* H :=
  Monoid.CoprodI.lift id

/-- Definitional unfolding of `GrpCat.cellularFreeProdEval` via `Monoid.CoprodI.lift`. -/
theorem cellularFreeProdEval_def (H : Type u) [Group H] :
    cellularFreeProdEval A H = Monoid.CoprodI.lift id :=
  rfl

/-- Evaluating `GrpCat.cellularFreeProdEval` on the $f$-th summand recovers $f$. -/
@[simp, grind =]
lemma cellularFreeProdEval_comp_of {H : Type u} [Group H] (f : A →* H) :
    (cellularFreeProdEval A H).comp (cellularFreeProdOf A f) = f :=
  Monoid.CoprodI.lift_comp_of id f

/-- Pointwise evaluation of `GrpCat.cellularFreeProdEval` on the $f$-th summand. -/
@[simp, grind =]
lemma cellularFreeProdEval_of {H : Type u} [Group H] (f : A →* H) (a : A) :
    cellularFreeProdEval A H (cellularFreeProdOf A f a) = f a :=
  DFunLike.congr_fun (cellularFreeProdEval_comp_of A f) a

/-- The range of `GrpCat.cellularFreeProdEval` is $S_A H$ (`Subgroup.groupSocle`). -/
lemma range_cellularFreeProdEval (H : Type u) [Group H] :
    (cellularFreeProdEval A H).range = Subgroup.groupSocle A H := by
  apply le_antisymm
  · rw [← Subgroup.map_top]
    have htop : (⊤ : Subgroup (cellularFreeProd A H)) =
        Subgroup.groupSocle A (cellularFreeProd A H) :=
      (groupSocle_coprodI_eq_top A (fun _ : A →* H ↦ A) fun _ ↦ Subgroup.groupSocle_self A).symm
    rw [htop]
    exact Subgroup.map_groupSocle_le A (cellularFreeProdEval A H)
  · rw [Subgroup.groupSocle_le_iff]
    intro f
    rintro _ ⟨a, rfl⟩
    exact ⟨cellularFreeProdOf A f a, cellularFreeProdEval_of A f a⟩

/-- The free product `GrpCat.cellularFreeProd` belongs to `GrpCat.cellularClass`. -/
lemma cellularFreeProd_mem_cellularClass (H : Type u) [Group H] :
    cellularClass A (GrpCat.of (cellularFreeProd A H)) :=
  (isColimitClosed_cellularClass A).coprodI (fun _ : A →* H ↦ A) fun _ ↦ self_mem_cellularClass A

/-- Characterization of the socular class: a group $G$ belongs to $\mathcal{C}_q(A)$
(`GrpCat.socularClass`) if and only if $S_A G = \top$ (`Subgroup.groupSocle`). -/
theorem socularClass_iff_groupSocle_eq_top (G : Type u) [Group G] :
    socularClass A (GrpCat.of G) ↔ Subgroup.groupSocle A G = ⊤ := by
  constructor
  · let P : ObjectProperty GrpCat.{u} := fun X ↦ Subgroup.groupSocle A X = ⊤
    have hquot : P.IsQuotientClosed := fun f hf hX ↦ groupSocle_eq_top_of_surjective A f hf hX
    have hiso : P.IsClosedUnderIsomorphisms := hquot.isClosedUnderIsomorphisms
    have hcolim : P.IsColimitClosed :=
      ObjectProperty.isColimitClosed_of_coprodI_of_isQuotientClosed
        (fun H _ hH ↦ groupSocle_coprodI_eq_top A H hH) hquot
    exact fun hG ↦ socularClass_le A (Subgroup.groupSocle_self A) hcolim hquot (GrpCat.of G) hG
  · intro hG
    have hsurj : Function.Surjective (cellularFreeProdEval A G) := by
      rw [← MonoidHom.range_eq_top, range_cellularFreeProdEval, hG]
    exact isQuotientClosed_socularClass A (cellularFreeProdEval A G) hsurj
      (cellularClass_le_socularClass A _ (cellularFreeProd_mem_cellularClass A G))

omit [Group A] in
/-- If a class $P$ of groups is closed under colimits and quotients, and a family of subgroups
$S : \alpha \to \mathrm{Subgroup}\,G$ satisfies $P(S_a)$ for all $a$, then $\bigsqcup_a S_a$
satisfies $P$. -/
lemma iSup_subgroup_mem_of_isQuotientClosed {P : ObjectProperty GrpCat.{u}}
    (hcolim : P.IsColimitClosed) (hquot : P.IsQuotientClosed)
    {G : Type u} [Group G] {α : Sort*} (S : α → Subgroup G)
    (hS : ∀ a, P (GrpCat.of (S a))) :
    P (GrpCat.of (⨆ a, S a : Subgroup G)) := by
  let I : Type u := {K : Subgroup G // ∃ a : α, K = S a}
  let ψ : Monoid.CoprodI (fun i : I ↦ i.1) →* (⨆ a, S a : Subgroup G) :=
    Monoid.CoprodI.lift fun i ↦
      Subgroup.inclusion (by
        rcases i.2 with ⟨a, ha⟩
        rw [ha]
        exact le_iSup S a)
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have hle : (⨆ a, S a : Subgroup G) ≤ ψ.range.map (⨆ a, S a : Subgroup G).subtype := by
      rw [iSup_le_iff]
      intro a x hx
      let i₀ : I := ⟨S a, ⟨a, rfl⟩⟩
      refine ⟨ψ (Monoid.CoprodI.of (M := fun i : I ↦ i.1) (i := i₀) ⟨x, hx⟩), ⟨_, rfl⟩, ?_⟩
      simp [ψ, Monoid.CoprodI.lift_of]
    rintro ⟨x, hx⟩ _
    rcases hle hx with ⟨y, hy, hxy⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hxy
    exact hy_eq ▸ hy
  have hcoprod : P (GrpCat.of (Monoid.CoprodI (fun i : I ↦ i.1))) := by
    apply hcolim.coprodI
    rintro ⟨K, a, rfl⟩
    exact hS a
  exact hquot ψ hsurj hcoprod

/-- If $K_0 \trianglelefteq G$ belongs to $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`), then the
preimage of $S_A(G / K_0)$ (`Subgroup.groupSocle`) in $G$ also belongs to $\mathcal{C}_t(A)$. -/
lemma comap_groupSocle_mem_radicalClass {G : Type u} [Group G] (K₀ : Subgroup G) [K₀.Normal]
    (hK₀ : radicalClass A (GrpCat.of K₀)) :
    radicalClass A
      (GrpCat.of ((Subgroup.groupSocle A (G ⧸ K₀)).comap (QuotientGroup.mk' K₀))) := by
  let K₁ : Subgroup G := (Subgroup.groupSocle A (G ⧸ K₀)).comap (QuotientGroup.mk' K₀)
  have hle : K₀ ≤ K₁ := by
    intro g hg
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
    exact one_mem _
  let N : Subgroup K₁ := K₀.comap K₁.subtype
  have hN_map : N.map K₁.subtype = K₀ := by
    ext g
    simp only [N, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, _, hx, hxg⟩ ↦ hxg ▸ hx, fun h ↦ ⟨g, hle h, h, rfl⟩⟩
  let hN_iso : K₀ ≃* N :=
    (MulEquiv.subgroupCongr hN_map.symm).trans
      (Subgroup.equivMapOfInjective N K₁.subtype K₁.subtype_injective).symm
  have hN_mem : radicalClass A (GrpCat.of N) :=
    (radicalClass A).prop_of_iso hN_iso.toGrpIso hK₀
  let ψ : K₁ →* G ⧸ K₀ := (QuotientGroup.mk' K₀).comp K₁.subtype
  have hker : ψ.ker = N := by
    ext x
    simp [ψ, N, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hrange : ψ.range = Subgroup.groupSocle A (G ⧸ K₀) := by
    ext y
    simp only [MonoidHom.mem_range, ψ, MonoidHom.comp_apply, Subtype.exists]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K₀ y
      exact ⟨g, hy, rfl⟩
  let eQ : (K₁ ⧸ N) ≃* Subgroup.groupSocle A (G ⧸ K₀) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange ψ).trans (MulEquiv.subgroupCongr hrange))
  have hsoc_mem : radicalClass A (GrpCat.of (Subgroup.groupSocle A (G ⧸ K₀))) :=
    socularClass_le_radicalClass A _
      ((socularClass_iff_groupSocle_eq_top A _).2 (Subgroup.groupSocle_groupSocle A (G ⧸ K₀)))
  have hQ_mem : radicalClass A (GrpCat.of (K₁ ⧸ N)) :=
    (radicalClass A).prop_of_iso eQ.symm.toGrpIso hsoc_mem
  exact isExtensionClosed_radicalClass A N hN_mem hQ_mem

/-- Every stage $T^\alpha_A(G)$ (`Subgroup.groupRadicalChain`) of the transfinite $A$-radical
chain belongs to $\mathcal{C}_t(A)$ (`GrpCat.radicalClass`). -/
lemma groupRadicalChain_mem_radicalClass (G : Type u) [Group G] (α : Ordinal.{u}) :
    radicalClass A (GrpCat.of (Subgroup.groupRadicalChain A G α)) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hsoc : radicalClass A (GrpCat.of (Subgroup.groupSocle A G)) :=
      socularClass_le_radicalClass A _
        ((socularClass_iff_groupSocle_eq_top A _).2 (Subgroup.groupSocle_groupSocle A G))
    exact (radicalClass A).prop_of_iso
      (MulEquiv.subgroupCongr (Subgroup.groupRadicalChain_zero A G).symm).toGrpIso hsoc
  | add_one β ih =>
    have hstep := comap_groupSocle_mem_radicalClass A (Subgroup.groupRadicalChain A G β) ih
    exact (radicalClass A).prop_of_iso
      (MulEquiv.subgroupCongr (Subgroup.groupRadicalChain_add_one A G β).symm).toGrpIso hstep
  | limit l hl ih =>
    have hS_mem : radicalClass A
        (GrpCat.of (⨆ β : Set.Iio l, Subgroup.groupRadicalChain A G β.1 : Subgroup G)) :=
      iSup_subgroup_mem_of_isQuotientClosed (isColimitClosed_radicalClass A)
        (isQuotientClosed_radicalClass A)
        (fun b : Set.Iio l ↦ Subgroup.groupRadicalChain A G b.1) (fun b ↦ ih b.1 b.2)
    exact (radicalClass A).prop_of_iso
      (MulEquiv.subgroupCongr (Subgroup.groupRadicalChain_limit A G hl).symm).toGrpIso hS_mem

/-- Characterization of the radical class: a group $G$ belongs to $\mathcal{C}_t(A)$
(`GrpCat.radicalClass`) if and only if $T_A G = \top$ (`Subgroup.groupRadical`). -/
theorem radicalClass_iff_groupRadical_eq_top (G : Type u) [Group G] :
    radicalClass A (GrpCat.of G) ↔ Subgroup.groupRadical A G = ⊤ := by
  constructor
  · let P : ObjectProperty GrpCat.{u} := fun X ↦ Subgroup.groupRadical A X = ⊤
    have hquot : P.IsQuotientClosed :=
      fun _ hf hX ↦ Subgroup.groupRadical_eq_top_of_surjective A hf hX
    have hiso : P.IsClosedUnderIsomorphisms := hquot.isClosedUnderIsomorphisms
    have hcolim : P.IsColimitClosed :=
      ObjectProperty.isColimitClosed_of_coprodI_of_isQuotientClosed
        (fun H _ hH ↦ groupRadical_coprodI_eq_top A H hH) hquot
    have hext : P.IsExtensionClosed :=
      fun N _ hN hQ ↦ Subgroup.groupRadical_eq_top_of_extension A N hN hQ
    exact fun hG ↦ radicalClass_le A (Subgroup.groupRadical_self A) hcolim hquot hext
      (GrpCat.of G) hG
  · intro hG
    let S : Ordinal.{u} → Subgroup G := Subgroup.groupRadicalChain A G
    have hS_mem : radicalClass A (GrpCat.of (⨆ α, S α : Subgroup G)) :=
      iSup_subgroup_mem_of_isQuotientClosed (isColimitClosed_radicalClass A)
        (isQuotientClosed_radicalClass A) S (groupRadicalChain_mem_radicalClass A G)
    have htop_eq : (⨆ α, S α : Subgroup G) = ⊤ := by
      rw [← Subgroup.groupRadical_eq_iSup_groupRadicalChain A G, hG]
    let eG : (⨆ α, S α : Subgroup G) ≃* G :=
      (MulEquiv.subgroupCongr htop_eq).trans Subgroup.topEquiv
    exact (radicalClass A).prop_of_iso eG.toGrpIso hS_mem

end GrpCat

end SocularAndRadicalClassCharacterizations
