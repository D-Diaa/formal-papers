module

public import TauCeti.Topology.Sheaves.SupportedCohomology.Module

/-!
# Closed Inclusions, Germ Supports, and Extension by Zero

This module develops canonical closed subspace inclusions, local and global germ supports of
sections of concrete presheaves and sheaves, the characterization of `TauCeti`'s closed-support
subgroups and submodules via germ supports, and unique global extension by zero outside closed
supports.

Given a presheaf `F` on a topological space `X` valued in a concrete category with zero morphisms,
the germ support `F.sectionSupport U s` of a section `s` over an open subset `U` consists of all
points `x ∈ X` belonging to `U` at which the germ `F.germ U x hx s` is nonzero. When `F` preserves
filtered colimits on underlying sets (including `AddCommGrpCat` and `ModuleCat R`), the zero locus
`U \ F.sectionSupport U s` is open in `X`, so `F.sectionSupport U s` is closed in the subspace
topology of `U` and `F.sectionSupport ⊤ s` is closed in `X` (`F.globalSectionSupport s`). When `F`
is a sheaf, `F.presheaf.sectionSupport U s = ∅ ↔ s = 0`, membership in `TauCeti`'s closed support
subgroup `F.supportedSections S U` (and submodule `F.supportedSubmodule S U`) holds iff
`F.presheaf.sectionSupport U s ⊆ S`, and any section whose germ support lies in a closed set
`K ⊆ U` extends uniquely by zero to a global section (`extendByZeroOfClosedSupport`,
`extendByZeroSection`, `extendByZeroOfClosedSupportAddHom`,
`extendByZeroOfClosedSupportLinearMap`).

## Main declarations

- `TopologicalSpace.Closeds.closedInclusion`: canonical closed embedding `TopCat.of S ⟶ X`.
- `TopCat.Presheaf.sectionSupport`, `TopCat.Presheaf.globalSectionSupport`: germ support of a
  local section and closed support of a global section.
- `TopCat.Presheaf.isOpen_diff_sectionSupport`,
  `TopCat.Presheaf.isClosed_preimage_val_sectionSupport`,
  `TopCat.Presheaf.isClosed_sectionSupport_top`: openness of the zero locus and relative/global
  closedness of germ supports.
- `TopCat.Sheaf.sectionSupport_eq_empty_iff`,
  `TopCat.Sheaf.map_complInclusion_eq_zero_iff_sectionSupport_subset`,
  `CategoryTheory.Sheaf.mem_supportedSections_iff_sectionSupport_subset`,
  `CategoryTheory.Sheaf.mem_supportedSubmodule_iff_sectionSupport_subset`: stalkwise vanishing and
  characterization of `TauCeti`'s `supportedSections` and `supportedSubmodule` via germ supports.
- `TopCat.Sheaf.extendByZeroOfClosedSupport`, `TopCat.Sheaf.extendByZeroSection`,
  `TopCat.Sheaf.extendByZeroOfClosedSupportAddHom`,
  `TopCat.Sheaf.extendByZeroOfClosedSupportLinearMap`: unique global extension by zero outside
  closed supports.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-! ### Canonical closed subspace inclusions and germ support of presheaf sections -/

namespace TopologicalSpace.Closeds

/-- The canonical closed subspace inclusion `i_S : TopCat.of S ⟶ X` of `S : Closeds X`. -/
def closedInclusion {X : TopCat.{u}} (S : Closeds X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Definitional unfolding of `TopologicalSpace.Closeds.closedInclusion`. -/
theorem closedInclusion_def {X : TopCat.{u}} (S : Closeds X) :
    S.closedInclusion = TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ := rfl

/-- Applying `S.closedInclusion` to `x : TopCat.of S` returns `x.1`. -/
@[simp, grind =]
theorem closedInclusion_apply {X : TopCat.{u}} (S : Closeds X) (x : TopCat.of S) :
    S.closedInclusion x = x.1 := rfl

/-- The underlying function of `S.closedInclusion` is `Subtype.val`. -/
@[simp]
theorem coe_closedInclusion {X : TopCat.{u}} (S : Closeds X) :
    (S.closedInclusion : ↥S → X) = Subtype.val := rfl

/-- The canonical inclusion `S.closedInclusion` of `S : Closeds X` is a closed embedding. -/
theorem isClosedEmbedding_closedInclusion {X : TopCat.{u}} (S : Closeds X) :
    Topology.IsClosedEmbedding S.closedInclusion :=
  S.isClosed.isClosedEmbedding_subtypeVal

/-- The range of `S.closedInclusion` is the underlying set `(S : Set X)`. -/
@[simp, grind =]
theorem range_closedInclusion {X : TopCat.{u}} (S : Closeds X) :
    Set.range S.closedInclusion = (S : Set X) := Subtype.range_coe_subtype

/-- Pulling back an open neighborhood `U` of `S` along `S.closedInclusion` yields `⊤`. -/
@[simp]
theorem map_closedInclusion_eq_top_of_subset {X : TopCat.{u}} (S : Closeds X) {U : Opens X}
    (hSU : (S : Set X) ⊆ (U : Set X)) :
    (Opens.map S.closedInclusion).obj U = ⊤ := by
  ext y; exact ⟨fun _ ↦ True.intro, fun _ ↦ hSU y.2⟩

end TopologicalSpace.Closeds

namespace TopCat.Presheaf

section Basic

variable {X : TopCat.{u}} {C : Type*} [Category.{u} C] [HasColimits C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC] [∀ A : C, Zero (CC A)]

/-- The germ support `supp_U(s)` of a section `s` of a concrete presheaf `F` over an open subset
`U` of `X`, consisting of all points `x ∈ U` at which the germ `F.germ U x hx s` is nonzero. -/
def sectionSupport (F : X.Presheaf C) (U : Opens X) (s : ToType (F.obj (op U))) : Set X :=
  {x : X | ∃ hx : x ∈ U, F.germ U x hx s ≠ 0}

/-- Definitional expansion of `TopCat.Presheaf.sectionSupport`. -/
theorem sectionSupport_def (F : X.Presheaf C) (U : Opens X) (s : ToType (F.obj (op U))) :
    F.sectionSupport U s = {x : X | ∃ hx : x ∈ U, F.germ U x hx s ≠ 0} := rfl

/-- Membership in `F.sectionSupport U s` holds iff `x ∈ U` and the germ of `s` at `x` is nonzero.
-/
@[grind =]
theorem mem_sectionSupport_iff (F : X.Presheaf C) (U : Opens X)
    (s : ToType (F.obj (op U))) (x : X) :
    x ∈ F.sectionSupport U s ↔ ∃ hx : x ∈ U, F.germ U x hx s ≠ 0 := Iff.rfl

/-- For a point `x ∈ U`, membership in `F.sectionSupport U s` is nonvanishing of the germ at `x`. -/
theorem mem_sectionSupport_iff_of_mem (F : X.Presheaf C) {U : Opens X}
    {s : ToType (F.obj (op U))} {x : X} (hx : x ∈ U) :
    x ∈ F.sectionSupport U s ↔ F.germ U x hx s ≠ 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- The germ support of a section over `U` is contained in `U`. -/
theorem sectionSupport_subset (F : X.Presheaf C) (U : Opens X) (s : ToType (F.obj (op U))) :
    F.sectionSupport U s ⊆ (U : Set X) := fun _ ⟨hx, _⟩ ↦ hx

/-- Restricting a section along an open inclusion `V ≤ U` intersects its germ support with `V`. -/
@[simp]
theorem sectionSupport_map_le (F : X.Presheaf C) {U V : Opens X} (h : V ≤ U)
    (s : ToType (F.obj (op U))) :
    F.sectionSupport V (F.map (homOfLE h).op s) = F.sectionSupport U s ∩ (V : Set X) := by
  ext x
  refine ⟨fun ⟨hxV, hg⟩ ↦ ?_, fun ⟨⟨_, hg⟩, hxV⟩ ↦ ⟨hxV, ?_⟩⟩
  · rw [F.germ_res_apply (homOfLE h) x hxV s] at hg; exact ⟨⟨h hxV, hg⟩, hxV⟩
  · rwa [F.germ_res_apply (homOfLE h) x hxV s]

/-- Every section over the empty open set `⊥` has empty germ support. -/
@[simp] theorem sectionSupport_bot (F : X.Presheaf C) (s : ToType (F.obj (op (⊥ : Opens X)))) :
    F.sectionSupport ⊥ s = ∅ := Set.subset_empty_iff.mp (F.sectionSupport_subset ⊥ s)

end Basic

section ZeroHom

variable {X : TopCat.{u}} {C : Type*} [Category.{u} C] [HasColimits C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
  [∀ A : C, Zero (CC A)] [∀ A B : C, ZeroHomClass (FC A B) (CC A) (CC B)]

/-- The zero section over `U` has empty germ support. -/
@[simp]
theorem sectionSupport_zero (F : X.Presheaf C) (U : Opens X) : F.sectionSupport U 0 = ∅ := by
  ext x
  simp [mem_sectionSupport_iff, show ∀ hx : x ∈ U, F.germ U x hx 0 = 0 from
    fun hx ↦ map_zero (ConcreteCategory.hom (F.germ U x hx))]

/-- A morphism of presheaves `α : F ⟶ G` shrinks germ supports on every open set `U`. -/
theorem sectionSupport_app_subset {F G : X.Presheaf C} (α : F ⟶ G) (U : Opens X)
    (s : ToType (F.obj (op U))) :
    G.sectionSupport U (α.app (op U) s) ⊆ F.sectionSupport U s := by
  rintro x ⟨hx, hg⟩
  refine ⟨hx, fun h0 ↦ hg ?_⟩
  rw [← stalkFunctor_map_germ_apply U x hx α s, h0]
  exact map_zero (ConcreteCategory.hom ((stalkFunctor C x).map α))

/-- If a presheaf morphism `α : F ⟶ G` is injective on stalks at all points of `U`, then it
preserves germ supports over `U` with equality. -/
theorem sectionSupport_app_eq_of_stalkFunctor_map_injective {F G : X.Presheaf C} (α : F ⟶ G)
    (U : Opens X) (hα : ∀ x ∈ U, Function.Injective ((stalkFunctor C x).map α))
    (s : ToType (F.obj (op U))) :
    G.sectionSupport U (α.app (op U) s) = F.sectionSupport U s := by
  refine (sectionSupport_app_subset α U s).antisymm fun x ⟨hx, hg⟩ ↦ ⟨hx, fun h0 ↦ hg ?_⟩
  apply hα x hx
  rw [stalkFunctor_map_germ_apply U x hx α s, h0]
  exact (map_zero (ConcreteCategory.hom ((stalkFunctor C x).map α))).symm

section FilteredColimits

variable [PreservesFilteredColimits (forget C)]

/-- The zero-germ locus `U \ F.sectionSupport U s` of any section `s` over `U` is open in `X`. -/
theorem isOpen_diff_sectionSupport (F : X.Presheaf C) (U : Opens X)
    (s : ToType (F.obj (op U))) : IsOpen ((U : Set X) \ F.sectionSupport U s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hxU, hxs⟩
  have hg : F.germ U x hxU s = F.germ U x hxU 0 := by
    have h0 : ¬ F.germ U x hxU s ≠ 0 := fun h ↦ hxs ⟨hxU, h⟩
    push Not at h0
    exact h0.trans (map_zero (ConcreteCategory.hom (F.germ U x hxU))).symm
  obtain ⟨W, hxW, iU, iV, he⟩ := F.germ_eq x hxU hxU s 0 hg
  have hiUV : iU = iV := Subsingleton.elim _ _
  subst hiUV
  have hsW : F.map iU.op s = 0 := he.trans (map_zero (ConcreteCategory.hom (F.map iU.op)))
  refine ⟨(W : Set X), fun y hyW ↦ ⟨iU.le hyW, fun ⟨_, hgy⟩ ↦ hgy ?_⟩, W.isOpen, hxW⟩
  rw [← F.germ_res_apply iU y hyW s, hsW]
  exact map_zero (ConcreteCategory.hom (F.germ W y hyW))

/-- For every open `U ⊆ X`, the germ support `F.sectionSupport U s` is closed in the subspace
topology of `U`. -/
theorem isClosed_preimage_val_sectionSupport (F : X.Presheaf C) (U : Opens X)
    (s : ToType (F.obj (op U))) : IsClosed (((↑) : U → X) ⁻¹' F.sectionSupport U s) := by
  rw [← isOpen_compl_iff]
  have hcompl : (((↑) : U → X) ⁻¹' F.sectionSupport U s)ᶜ =
      ((↑) : U → X) ⁻¹' ((U : Set X) \ F.sectionSupport U s) :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨y.2, hy⟩, fun hy ↦ hy.2⟩
  rw [hcompl]
  exact (F.isOpen_diff_sectionSupport U s).preimage continuous_subtype_val

/-- For every global section `s` over `⊤`, the germ support `F.sectionSupport ⊤ s` is closed in
the ambient space `X`. -/
theorem isClosed_sectionSupport_top (F : X.Presheaf C)
    (s : ToType (F.obj (op (⊤ : Opens X)))) : IsClosed (F.sectionSupport ⊤ s) := by
  rw [← isOpen_compl_iff]
  have hcompl : (F.sectionSupport ⊤ s)ᶜ = ((⊤ : Opens X) : Set X) \ F.sectionSupport ⊤ s := by
    ext x; simp
  rw [hcompl]
  exact F.isOpen_diff_sectionSupport ⊤ s

/-- The global germ support of a global section `s` over `⊤`, bundled as a closed subset of `X`. -/
def globalSectionSupport (F : X.Presheaf C)
    (s : ToType (F.obj (op (⊤ : Opens X)))) : Closeds X :=
  ⟨F.sectionSupport ⊤ s, F.isClosed_sectionSupport_top s⟩

/-- Definitional expansion of `TopCat.Presheaf.globalSectionSupport`. -/
theorem globalSectionSupport_def (F : X.Presheaf C) (s : ToType (F.obj (op (⊤ : Opens X)))) :
    F.globalSectionSupport s = ⟨F.sectionSupport ⊤ s, F.isClosed_sectionSupport_top s⟩ := rfl

/-- The underlying set of `F.globalSectionSupport s` is `F.sectionSupport ⊤ s`. -/
@[simp]
theorem coe_globalSectionSupport (F : X.Presheaf C) (s : ToType (F.obj (op (⊤ : Opens X)))) :
    ((F.globalSectionSupport s : Closeds X) : Set X) = F.sectionSupport ⊤ s := rfl

/-- Membership in `F.globalSectionSupport s` holds iff the germ of `s` at `x` is nonzero. -/
@[simp, grind =]
theorem mem_globalSectionSupport_iff (F : X.Presheaf C)
    (s : ToType (F.obj (op (⊤ : Opens X)))) (x : X) :
    x ∈ F.globalSectionSupport s ↔ F.germ ⊤ x True.intro s ≠ 0 :=
  F.mem_sectionSupport_iff_of_mem True.intro

/-- The zero global section has bottom (`∅`) global germ support. -/
@[simp] theorem globalSectionSupport_zero (F : X.Presheaf C) : F.globalSectionSupport 0 = ⊥ := by
  ext x; simp

/-- A morphism of presheaves `α : F ⟶ G` shrinks global germ supports. -/
theorem globalSectionSupport_app_le {F G : X.Presheaf C} (α : F ⟶ G)
    (s : ToType (F.obj (op (⊤ : Opens X)))) :
    G.globalSectionSupport (α.app (op ⊤) s) ≤ F.globalSectionSupport s :=
  sectionSupport_app_subset α ⊤ s

/-- A morphism of presheaves injective on all stalks preserves global germ supports with equality.
-/
theorem globalSectionSupport_app_eq_of_stalkFunctor_map_injective {F G : X.Presheaf C}
    (α : F ⟶ G) (hα : ∀ x : X, Function.Injective ((stalkFunctor C x).map α))
    (s : ToType (F.obj (op (⊤ : Opens X)))) :
    G.globalSectionSupport (α.app (op ⊤) s) = F.globalSectionSupport s :=
  Closeds.ext (sectionSupport_app_eq_of_stalkFunctor_map_injective α ⊤ (fun x _ ↦ hα x) s)

end FilteredColimits

end ZeroHom

section AddGroup

variable {X : TopCat.{u}} {C : Type*} [Category.{u} C] [HasColimits C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
  [∀ A : C, AddCommGroup (CC A)] [∀ A B : C, AddMonoidHomClass (FC A B) (CC A) (CC B)]

/-- Negating a section preserves its germ support. -/
@[simp] theorem sectionSupport_neg (F : X.Presheaf C) (U : Opens X) (s : ToType (F.obj (op U))) :
    F.sectionSupport U (-s) = F.sectionSupport U s := by
  ext x
  refine exists_congr fun hx ↦ ?_
  rw [show F.germ U x hx (-s) = -F.germ U x hx s from
    map_neg (ConcreteCategory.hom (F.germ U x hx)) s, neg_ne_zero]

/-- The germ support of a sum of two sections is contained in the union of their germ supports. -/
theorem sectionSupport_add_subset (F : X.Presheaf C) (U : Opens X)
    (s t : ToType (F.obj (op U))) :
    F.sectionSupport U (s + t) ⊆ F.sectionSupport U s ∪ F.sectionSupport U t := by
  rintro x ⟨hx, hg⟩
  rw [show F.germ U x hx (s + t) = F.germ U x hx s + F.germ U x hx t from
    map_add (ConcreteCategory.hom (F.germ U x hx)) s t] at hg
  by_cases hs : F.germ U x hx s = 0
  · exact Or.inr ⟨hx, fun ht ↦ hg (by rw [hs, ht, add_zero])⟩
  · exact Or.inl ⟨hx, hs⟩

/-- The germ support of a difference of two sections is contained in the union of their supports. -/
theorem sectionSupport_sub_subset (F : X.Presheaf C) (U : Opens X)
    (s t : ToType (F.obj (op U))) :
    F.sectionSupport U (s - t) ⊆ F.sectionSupport U s ∪ F.sectionSupport U t := by
  rw [sub_eq_add_neg, ← F.sectionSupport_neg U t]
  exact F.sectionSupport_add_subset U s (-t)

section FilteredAddGroup

variable [PreservesFilteredColimits (forget C)]

/-- Negating a global section preserves its global germ support. -/
@[simp]
theorem globalSectionSupport_neg (F : X.Presheaf C) (s : ToType (F.obj (op (⊤ : Opens X)))) :
    F.globalSectionSupport (-s) = F.globalSectionSupport s :=
  Closeds.ext (F.sectionSupport_neg ⊤ s)

/-- The global germ support of a sum `s + t` is bounded by the supremum of their supports. -/
theorem globalSectionSupport_add_le (F : X.Presheaf C)
    (s t : ToType (F.obj (op (⊤ : Opens X)))) :
    F.globalSectionSupport (s + t) ≤ F.globalSectionSupport s ⊔ F.globalSectionSupport t :=
  F.sectionSupport_add_subset ⊤ s t

/-- The global germ support of a difference `s - t` is bounded by the supremum of their supports. -/
theorem globalSectionSupport_sub_le (F : X.Presheaf C)
    (s t : ToType (F.obj (op (⊤ : Opens X)))) :
    F.globalSectionSupport (s - t) ≤ F.globalSectionSupport s ⊔ F.globalSectionSupport t :=
  F.sectionSupport_sub_subset ⊤ s t

end FilteredAddGroup

end AddGroup

section ModuleCat

variable {X : TopCat.{u}} {R : Type u} [Ring R] (F : X.Presheaf (ModuleCat.{u} R))

/-- Scalar multiplication by `r : R` shrinks the germ support of a module presheaf section. -/
theorem sectionSupport_smul_subset (U : Opens X) (r : R) (s : F.obj (op U)) :
    F.sectionSupport U (r • s) ⊆ F.sectionSupport U s := by
  rintro x ⟨hx, hg⟩
  refine ⟨hx, fun h0 ↦ hg ?_⟩
  rw [show F.germ U x hx (r • s) = r • F.germ U x hx s from
    map_smul (F.germ U x hx).hom r s, h0, smul_zero]

/-- Scalar multiplication by `r : R` shrinks the global germ support of a global module section. -/
theorem globalSectionSupport_smul_le (r : R) (s : F.obj (op (⊤ : Opens X))) :
    F.globalSectionSupport (r • s) ≤ F.globalSectionSupport s :=
  F.sectionSupport_smul_subset ⊤ r s

end ModuleCat

end TopCat.Presheaf

/-! ### Sheaf germ-support vanishing, closed-support bridge, and extension by zero -/

namespace TopCat.Sheaf

open TopCat.Presheaf

section SheafZero

variable {X : TopCat.{u}} {C : Type*} [Category.{u} C] [HasColimits C] [HasLimits C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [∀ A : C, Zero (CC A)] [∀ A B : C, ZeroHomClass (FC A B) (CC A) (CC B)]

/-- A section of a sheaf vanishes if and only if its germ support is empty. -/
@[simp] theorem sectionSupport_eq_empty_iff (F : X.Sheaf C) (U : Opens X)
    (s : ToType (F.obj.obj (op U))) : F.presheaf.sectionSupport U s = ∅ ↔ s = 0 := by
  refine ⟨fun h ↦ TopCat.Presheaf.section_ext F U s 0 fun x hx ↦ ?_, ?_⟩
  · have hx0 : x ∉ F.presheaf.sectionSupport U s := by rw [h]; exact Set.notMem_empty x
    have hg : ¬ F.presheaf.germ U x hx s ≠ 0 := fun hne ↦ hx0 ⟨hx, hne⟩
    push Not at hg
    exact hg.trans (map_zero (ConcreteCategory.hom (F.presheaf.germ U x hx))).symm
  · rintro rfl
    exact F.presheaf.sectionSupport_zero U

/-- The germ support of a sheaf section is nonempty if and only if the section is nonzero. -/
theorem nonempty_sectionSupport_iff (F : X.Sheaf C) (U : Opens X)
    (s : ToType (F.obj.obj (op U))) : (F.presheaf.sectionSupport U s).Nonempty ↔ s ≠ 0 :=
  Set.nonempty_iff_ne_empty.trans (not_congr (F.sectionSupport_eq_empty_iff U s))

/-- A global section of a sheaf vanishes if and only if its global germ support is `⊥`. -/
@[simp] theorem globalSectionSupport_eq_bot_iff (F : X.Sheaf C)
    (s : ToType (F.obj.obj (op (⊤ : Opens X)))) :
    F.presheaf.globalSectionSupport s = ⊥ ↔ s = 0 := by
  rw [← Closeds.coe_eq_empty, coe_globalSectionSupport, F.sectionSupport_eq_empty_iff]

/-- Restricting a sheaf section `s` on `U` to `U \ S` gives zero if and only if its germ support is
contained in the closed set `S`. -/
theorem map_complInclusion_eq_zero_iff_sectionSupport_subset (F : X.Sheaf C) (S : Closeds X)
    (U : Opens X) (s : ToType (F.obj.obj (op U))) :
    F.obj.map (S.complInclusion U).op s = 0 ↔ F.presheaf.sectionSupport U s ⊆ (S : Set X) := by
  rw [← F.sectionSupport_eq_empty_iff (U ⊓ S.compl), F.presheaf.sectionSupport_map_le inf_le_left]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Set.ext fun x ↦ ?_⟩
  · by_contra hxS
    have hmem : x ∈ F.presheaf.sectionSupport U s ∩ ((U ⊓ S.compl : Opens X) : Set X) :=
      ⟨hx, hx.1, hxS⟩
    rw [h] at hmem
    exact hmem
  · simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hxUcompl ↦ hxUcompl.2 (h hx)

/-- **Extension by zero outside a closed superset of the support**: if `K ⊆ U` is closed in `X` and
`F.presheaf.sectionSupport U s ⊆ K`, there exists a unique global section restricting to `s` on `U`
and to `0` on `X \ K`. -/
theorem existsUnique_extend_of_sectionSupport_subset_closed (F : X.Sheaf C) {U : Opens X}
    {s : ToType (F.obj.obj (op U))} {K : Closeds X}
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    ∃! t : ToType (F.obj.obj (op (⊤ : Opens X))),
      F.obj.map (homOfLE (le_top : U ≤ ⊤)).op t = s ∧
        F.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op t = 0 := by
  have hs0 : F.obj.map (K.complInclusion U).op s = 0 :=
    (F.map_complInclusion_eq_zero_iff_sectionSupport_subset K U s).mpr hsK
  let V : Bool → Opens X := fun b ↦ cond b U K.compl
  let sf : ∀ b, ToType (F.obj.obj (op (V b))) := fun b ↦ match b with | true => s | false => 0
  have hsf : TopCat.Presheaf.IsCompatible F.obj V sf := by
    rintro (_ | _) (_ | _)
    · exact (map_zero (ConcreteCategory.hom (F.obj.map _))).trans
        (map_zero (ConcreteCategory.hom (F.obj.map _))).symm
    · dsimp only [V, sf, Bool.cond_false, Bool.cond_true]
      refine (map_zero (ConcreteCategory.hom (F.obj.map _))).trans ?_
      have heq : (K.compl.infLERight U : K.compl ⊓ U ⟶ U) =
          homOfLE (le_inf inf_le_right inf_le_left) ≫ K.complInclusion U := Subsingleton.elim _ _
      rw [heq, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, hs0]
      exact (map_zero (ConcreteCategory.hom (F.obj.map _))).symm
    · dsimp only [V, sf, Bool.cond_false, Bool.cond_true]
      exact hs0.trans (map_zero (ConcreteCategory.hom (F.obj.map _))).symm
    · rfl
  have hcover : (⊤ : Opens X) ≤ iSup V := fun x _ ↦ by
    by_cases hxK : x ∈ (K : Set X)
    · exact Opens.mem_iSup.mpr ⟨true, hKU hxK⟩
    · exact Opens.mem_iSup.mpr ⟨false, hxK⟩
  obtain ⟨t, ht, hu⟩ := TopCat.Sheaf.existsUnique_gluing' F V ⊤
    (fun _ ↦ homOfLE le_top) hcover sf hsf
  refine ⟨t, ⟨ht true, ht false⟩, fun t' ⟨ht'₁, ht'₂⟩ ↦ hu t' ?_⟩
  rintro (_ | _)
  exacts [ht'₂, ht'₁]

/-- The global section obtained by extending `s ∈ F(U)` by zero outside a closed subset `K ⊆ U`
containing `F.presheaf.sectionSupport U s`. -/
noncomputable def extendByZeroOfClosedSupport (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    ToType (F.obj.obj (op (⊤ : Opens X))) :=
  (F.existsUnique_extend_of_sectionSupport_subset_closed hKU hsK).choose

/-- Definitional characterization of `TopCat.Sheaf.extendByZeroOfClosedSupport`. -/
theorem extendByZeroOfClosedSupport_def (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    F.extendByZeroOfClosedSupport s K hKU hsK =
      (F.existsUnique_extend_of_sectionSupport_subset_closed hKU hsK).choose := rfl

/-- Restricting `extendByZeroOfClosedSupport s K` back to `U` recovers `s`. -/
@[simp] theorem map_extendByZeroOfClosedSupport_self (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    F.obj.map (homOfLE (le_top : U ≤ ⊤)).op (F.extendByZeroOfClosedSupport s K hKU hsK) = s :=
  (F.existsUnique_extend_of_sectionSupport_subset_closed hKU hsK).choose_spec.1.1

/-- Restricting `extendByZeroOfClosedSupport s K` to `K.compl` yields `0`. -/
@[simp] theorem map_extendByZeroOfClosedSupport_compl (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    F.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op
      (F.extendByZeroOfClosedSupport s K hKU hsK) = 0 :=
  (F.existsUnique_extend_of_sectionSupport_subset_closed hKU hsK).choose_spec.1.2

/-- Uniqueness of `extendByZeroOfClosedSupport`: any global section restricting to `s` on `U` and
to `0` on `K.compl` equals `extendByZeroOfClosedSupport s K`. -/
theorem eq_extendByZeroOfClosedSupport_of_map_eq (F : X.Sheaf C) {U : Opens X}
    {s : ToType (F.obj.obj (op U))} {K : Closeds X}
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X))
    {t : ToType (F.obj.obj (op (⊤ : Opens X)))}
    (htU : F.obj.map (homOfLE (le_top : U ≤ ⊤)).op t = s)
    (htK : F.obj.map (homOfLE (le_top : K.compl ≤ ⊤)).op t = 0) :
    t = F.extendByZeroOfClosedSupport s K hKU hsK :=
  (F.existsUnique_extend_of_sectionSupport_subset_closed hKU hsK).choose_spec.2 t ⟨htU, htK⟩

/-- Restricting `extendByZeroOfClosedSupport` to any open `V ≤ U` agrees with restricting `s`. -/
theorem map_extendByZeroOfClosedSupport_of_le (F : X.Sheaf C) {U V : Opens X} (hVU : V ≤ U)
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    F.obj.map (homOfLE (le_top : V ≤ ⊤)).op (F.extendByZeroOfClosedSupport s K hKU hsK) =
      F.obj.map (homOfLE hVU).op s := by
  have heq : (homOfLE (le_top : V ≤ ⊤) : V ⟶ ⊤) =
      homOfLE hVU ≫ homOfLE (le_top : U ≤ ⊤) := Subsingleton.elim _ _
  rw [heq, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
    F.map_extendByZeroOfClosedSupport_self]

/-- Restricting `extendByZeroOfClosedSupport` to any open `W` disjoint from `K` gives `0`. -/
theorem map_extendByZeroOfClosedSupport_of_le_compl (F : X.Sheaf C) {U W : Opens X}
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X))
    (hWK : W ≤ K.compl) :
    F.obj.map (homOfLE (le_top : W ≤ ⊤)).op (F.extendByZeroOfClosedSupport s K hKU hsK) = 0 := by
  have heq : (homOfLE (le_top : W ≤ ⊤) : W ⟶ ⊤) =
      homOfLE hWK ≫ homOfLE (le_top : K.compl ≤ ⊤) := Subsingleton.elim _ _
  rw [heq, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
    F.map_extendByZeroOfClosedSupport_compl]
  exact map_zero (ConcreteCategory.hom (F.obj.map (homOfLE hWK).op))

/-- Extending `s ∈ F(U)` by zero outside `K ⊆ U` preserves the germ support exactly. -/
@[simp] theorem sectionSupport_extendByZeroOfClosedSupport (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (hsK : F.presheaf.sectionSupport U s ⊆ (K : Set X)) :
    F.presheaf.sectionSupport ⊤ (F.extendByZeroOfClosedSupport s K hKU hsK) =
      F.presheaf.sectionSupport U s := by
  have hU : F.presheaf.sectionSupport ⊤ (F.extendByZeroOfClosedSupport s K hKU hsK) ∩ (U : Set X) =
      F.presheaf.sectionSupport U s := by
    rw [← F.presheaf.sectionSupport_map_le (le_top : U ≤ ⊤),
      F.map_extendByZeroOfClosedSupport_self]
  have hK : F.presheaf.sectionSupport ⊤ (F.extendByZeroOfClosedSupport s K hKU hsK) ∩
      (K.compl : Set X) = ∅ := by
    rw [← F.presheaf.sectionSupport_map_le (le_top : K.compl ≤ ⊤),
      F.map_extendByZeroOfClosedSupport_compl, F.presheaf.sectionSupport_zero]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_cases hxU : x ∈ (U : Set X)
    · rw [← hU]; exact ⟨hx, hxU⟩
    · have hmem : x ∈ F.presheaf.sectionSupport ⊤ (F.extendByZeroOfClosedSupport s K hKU hsK) ∩
          (K.compl : Set X) := ⟨hx, fun hxK ↦ hxU (hKU hxK)⟩
      rw [hK] at hmem; exact False.elim hmem
  · rw [← hU] at hx; exact hx.1

/-- **Extension by zero of a section with closed germ support**: if `F.presheaf.sectionSupport U s`
is closed in the ambient space `X`, there exists a unique global section restricting to `s` on `U`
and to `0` on the open complement `X \ F.presheaf.sectionSupport U s`. -/
theorem existsUnique_extend_of_isClosed_sectionSupport (F : X.Sheaf C) {U : Opens X}
    {s : ToType (F.obj.obj (op U))} (hs : IsClosed (F.presheaf.sectionSupport U s)) :
    ∃! t : ToType (F.obj.obj (op (⊤ : Opens X))),
      F.obj.map (homOfLE (le_top : U ≤ ⊤)).op t = s ∧
        F.obj.map
          (homOfLE (le_top : (⟨F.presheaf.sectionSupport U s, hs⟩ : Closeds X).compl ≤ ⊤)).op
          t = 0 :=
  F.existsUnique_extend_of_sectionSupport_subset_closed (K := ⟨F.presheaf.sectionSupport U s, hs⟩)
    (F.presheaf.sectionSupport_subset U s) Set.Subset.rfl

/-- The global section obtained by extending `s ∈ F(U)` by zero outside its ambient-closed germ
support `F.presheaf.sectionSupport U s`. -/
noncomputable def extendByZeroSection (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (hs : IsClosed (F.presheaf.sectionSupport U s)) :
    ToType (F.obj.obj (op (⊤ : Opens X))) :=
  F.extendByZeroOfClosedSupport s ⟨F.presheaf.sectionSupport U s, hs⟩
    (F.presheaf.sectionSupport_subset U s) Set.Subset.rfl

/-- Definitional expansion of `TopCat.Sheaf.extendByZeroSection`. -/
theorem extendByZeroSection_def (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (hs : IsClosed (F.presheaf.sectionSupport U s)) :
    F.extendByZeroSection s hs =
      F.extendByZeroOfClosedSupport s ⟨F.presheaf.sectionSupport U s, hs⟩
        (F.presheaf.sectionSupport_subset U s) Set.Subset.rfl := rfl

/-- Restricting `extendByZeroSection s hs` back to `U` recovers `s`. -/
@[simp] theorem map_extendByZeroSection_self (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (hs : IsClosed (F.presheaf.sectionSupport U s)) :
    F.obj.map (homOfLE (le_top : U ≤ ⊤)).op (F.extendByZeroSection s hs) = s :=
  F.map_extendByZeroOfClosedSupport_self s ⟨F.presheaf.sectionSupport U s, hs⟩ _ _

/-- Restricting `extendByZeroSection s hs` to the complement of `F.presheaf.sectionSupport U s`
yields `0`. -/
@[simp] theorem map_extendByZeroSection_compl (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (hs : IsClosed (F.presheaf.sectionSupport U s)) :
    F.obj.map (homOfLE (le_top : (⟨F.presheaf.sectionSupport U s, hs⟩ : Closeds X).compl ≤ ⊤)).op
      (F.extendByZeroSection s hs) = 0 :=
  F.map_extendByZeroOfClosedSupport_compl s ⟨F.presheaf.sectionSupport U s, hs⟩ _ _

/-- Extending `s ∈ F(U)` by zero outside its closed germ support preserves the germ support. -/
@[simp] theorem sectionSupport_extendByZeroSection (F : X.Sheaf C) {U : Opens X}
    (s : ToType (F.obj.obj (op U))) (hs : IsClosed (F.presheaf.sectionSupport U s)) :
    F.presheaf.sectionSupport ⊤ (F.extendByZeroSection s hs) = F.presheaf.sectionSupport U s :=
  F.sectionSupport_extendByZeroOfClosedSupport s ⟨F.presheaf.sectionSupport U s, hs⟩ _ _

end SheafZero

end TopCat.Sheaf

namespace CategoryTheory.Sheaf

open TopCat.Presheaf TopCat.Sheaf

section SupportedBridge

variable {X : TopCat.{u}}

/-- A section `s ∈ F(U)` of a sheaf of abelian groups belongs to `F.supportedSections S U` if and
only if its germ support `F.presheaf.sectionSupport U s` is contained in `S`. -/
theorem mem_supportedSections_iff_sectionSupport_subset
    (F : X.Sheaf AddCommGrpCat.{u}) (S : Closeds X) (U : Opens X) (s : F.obj.obj (op U)) :
    s ∈ F.supportedSections S U ↔ F.presheaf.sectionSupport U s ⊆ (S : Set X) :=
  F.mem_supportedSections_iff.trans
    (TopCat.Sheaf.map_complInclusion_eq_zero_iff_sectionSupport_subset F S U s)

/-- For a global section `s ∈ F(⊤)` of an abelian sheaf, `s ∈ F.supportedSections S ⊤` iff
`F.presheaf.globalSectionSupport s ≤ S`. -/
theorem mem_supportedSections_top_iff_globalSectionSupport_le
    (F : X.Sheaf AddCommGrpCat.{u}) (S : Closeds X) (s : F.obj.obj (op ⊤)) :
    s ∈ F.supportedSections S ⊤ ↔ F.presheaf.globalSectionSupport s ≤ S :=
  F.mem_supportedSections_iff_sectionSupport_subset S ⊤ s

/-- A section `s ∈ F(U)` of a sheaf of `R`-modules belongs to `F.supportedSubmodule S U` if and
only if its germ support `F.presheaf.sectionSupport U s` is contained in `S`. -/
theorem mem_supportedSubmodule_iff_sectionSupport_subset
    {R : Type u} [CommRing R] (F : X.Sheaf (ModuleCat.{u} R)) (S : Closeds X) (U : Opens X)
    (s : F.obj.obj (op U)) :
    s ∈ F.supportedSubmodule S U ↔ F.presheaf.sectionSupport U s ⊆ (S : Set X) :=
  F.mem_supportedSubmodule_iff.trans
    (TopCat.Sheaf.map_complInclusion_eq_zero_iff_sectionSupport_subset F S U s)

/-- For a global section `s ∈ F(⊤)` of a module sheaf, `s ∈ F.supportedSubmodule S ⊤` iff
`F.presheaf.globalSectionSupport s ≤ S`. -/
theorem mem_supportedSubmodule_top_iff_globalSectionSupport_le
    {R : Type u} [CommRing R] (F : X.Sheaf (ModuleCat.{u} R)) (S : Closeds X)
    (s : F.obj.obj (op ⊤)) :
    s ∈ F.supportedSubmodule S ⊤ ↔ F.presheaf.globalSectionSupport s ≤ S :=
  F.mem_supportedSubmodule_iff_sectionSupport_subset S ⊤ s

end SupportedBridge

end CategoryTheory.Sheaf

namespace TopCat.Sheaf

open TopCat.Presheaf CategoryTheory.Sheaf

/-- Bundled additive homomorphism extending `K`-supported sections `Γ_K(U, F)` by zero to global
sections `F(⊤)` whenever `K ⊆ U` is closed in `X`. -/
noncomputable def extendByZeroOfClosedSupportAddHom {X : TopCat.{u}}
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) : F.supportedSections K U →+ F.obj.obj (op ⊤) where
  toFun s := F.extendByZeroOfClosedSupport s.1 K hKU
    ((F.mem_supportedSections_iff_sectionSupport_subset K U s.1).mp s.2)
  map_zero' := (F.eq_extendByZeroOfClosedSupport_of_map_eq hKU _ (map_zero _) (map_zero _)).symm
  map_add' s₁ s₂ := (F.eq_extendByZeroOfClosedSupport_of_map_eq hKU _
    (by rw [map_add, F.map_extendByZeroOfClosedSupport_self,
      F.map_extendByZeroOfClosedSupport_self]; rfl)
    (by rw [map_add, F.map_extendByZeroOfClosedSupport_compl,
      F.map_extendByZeroOfClosedSupport_compl, add_zero])).symm

/-- Applying `extendByZeroOfClosedSupportAddHom K hKU` evaluates `extendByZeroOfClosedSupport`. -/
@[simp] theorem extendByZeroOfClosedSupportAddHom_apply {X : TopCat.{u}}
    (F : X.Sheaf AddCommGrpCat.{u}) {U : Opens X} (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (s : F.supportedSections K U) :
    F.extendByZeroOfClosedSupportAddHom K hKU s =
      F.extendByZeroOfClosedSupport s.1 K hKU
        ((F.mem_supportedSections_iff_sectionSupport_subset K U s.1).mp s.2) := rfl

/-- Bundled `R`-linear map extending `K`-supported module sections `Γ_K(U, F)` by zero to global
sections `F(⊤)` whenever `K ⊆ U` is closed in `X`. -/
noncomputable def extendByZeroOfClosedSupportLinearMap {X : TopCat.{u}} {R : Type u} [CommRing R]
    (F : X.Sheaf (ModuleCat.{u} R)) {U : Opens X} (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) : F.supportedSubmodule K U →ₗ[R] F.obj.obj (op ⊤) where
  toFun s := F.extendByZeroOfClosedSupport s.1 K hKU
    ((F.mem_supportedSubmodule_iff_sectionSupport_subset K U s.1).mp s.2)
  map_add' s₁ s₂ := (F.eq_extendByZeroOfClosedSupport_of_map_eq hKU _
    (by rw [map_add, F.map_extendByZeroOfClosedSupport_self,
      F.map_extendByZeroOfClosedSupport_self]; rfl)
    (by rw [map_add, F.map_extendByZeroOfClosedSupport_compl,
      F.map_extendByZeroOfClosedSupport_compl, add_zero])).symm
  map_smul' r s := (F.eq_extendByZeroOfClosedSupport_of_map_eq hKU _
    (by rw [map_smul, F.map_extendByZeroOfClosedSupport_self]; rfl)
    (by rw [map_smul, F.map_extendByZeroOfClosedSupport_compl, smul_zero])).symm

/-- Applying `extendByZeroOfClosedSupportLinearMap K hKU` evaluates `extendByZeroOfClosedSupport`.
-/
@[simp]
theorem extendByZeroOfClosedSupportLinearMap_apply {X : TopCat.{u}} {R : Type u} [CommRing R]
    (F : X.Sheaf (ModuleCat.{u} R)) {U : Opens X} (K : Closeds X)
    (hKU : (K : Set X) ⊆ (U : Set X)) (s : F.supportedSubmodule K U) :
    F.extendByZeroOfClosedSupportLinearMap K hKU s =
      F.extendByZeroOfClosedSupport s.1 K hKU
        ((F.mem_supportedSubmodule_iff_sectionSupport_subset K U s.1).mp s.2) := rfl

end TopCat.Sheaf
