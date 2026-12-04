module

public import PaperLib.Topology.Compactness.CountableEnvelope
public import PaperLib.Topology.Sheaves.LocallyFree.Basic
public import Mathlib.CategoryTheory.Sites.Subsheaf

import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

/-!
# Submodule Sheaves and Locally-Free Subfunctor Sheafification

Countable trivializing covers for locally free sheaves on paracompact normal spaces, lattice and
restriction API for `SheafOfModules.Submodule`, the ambient submodule sheaf `submodulePresheaf` /
`submoduleSheaf`, and the canonical sheafification equivalence between the separated presheaf
`freeTypePresheaf F κ` of globally free submodules of type `κ` and the complete sheaf
`locallyFreeTypePresheaf F κ` of locally free submodules of type `κ` inside an arbitrary ambient
sheaf of modules `F : SheafOfModules.{u} R` over a (possibly non-commutative) sheaf of rings
`R : X.Sheaf RingCat.{u}`.

## Main declarations

- **Empty open & countable trivializing covers**: `isZero_of_eq_bot`, `overIsoFreeOfEqBot`,
  `IsLocallyFreeOfType.exists_countable_trivializing_cover`,
  `IsLocallyFreeOfType.exists_countable_trivializing_cover_of_r1`,
  `IsLocallyFreeOfType.exists_countable_trivializing_cover_of_t2`,
  `IsLocallyFreeOfRank.exists_countable_trivializing_cover`,
  `IsLocallyFreeOfRank.exists_countable_trivializing_cover_of_r1`,
  `IsLocallyFreeOfRank.exists_countable_trivializing_cover_of_t2`.
- **Submodule lattice & restriction**: `Submodule.bot_toSubmodule_obj`, `Submodule.mem_bot_iff`,
  `Submodule.top_toSubmodule_obj`, `Submodule.isZero_bot_toSheafOfModules`, `Submodule.topIso`,
  `Submodule.restrictOfLE`, `Submodule.restrictOfLEIsoOverMap`, `Submodule.over`,
  `Submodule.toGlobal`, `Submodule.overIso`, `Submodule.isLocallyFreeOfType_over_top_iff`,
  `fullyFaithfulOverTop`, `instFullOverFunctorTop`, `instFaithfulOverFunctorTop`,
  `isoOfOverTopIso`.
- **Ambient submodule sheaf**: `submodulePresheaf`, `isSheaf_submodulePresheaf`,
  `submodulePresheaf_eq_of_iSup_eq`, `submoduleSheaf`, `submoduleTopEquiv`.
- **Free & locally-free subfunctors and sheafification**: `freeTypeSubfunctor`,
  `locallyFreeTypeSubfunctor`, `sheafify_freeTypeSubfunctor_eq_locallyFreeTypeSubfunctor`,
  `freeTypePresheaf`, `isSeparated_freeTypePresheaf`, `freeTypePresheaf_eq_of_iSup_eq`,
  `locallyFreeTypePresheaf`, `isSheaf_locallyFreeTypePresheaf`, `freeTypeToLocallyFreeType`,
  `existsUnique_locallyFreeType_gluing_of_freeType_compatible`, `freeTypeSheaf`,
  `locallyFreeTypeSheaf`, `locallyFreeTypeSheafifyIsoFreeTypeSheaf`,
  `freeTypeSheafIsoLocallyFreeTypeSheaf`, `freeTypeSheafObjIsoLocallyFreeTypePresheaf`,
  `locallyFreeTypeTopEquiv`, `freeTypeSheafGlobalSectionsEquiv`.
- **Sharpness & rank-0 criteria**: `isIso_toSheafify_freeTypePresheaf_iff`,
  `not_isSheaf_freeTypePresheaf_of_exists_locallyFree_not_free`,
  `not_isIso_toSheafify_freeTypePresheaf_of_exists_locallyFree_not_free`,
  `not_isSheaf_freeTypePresheaf_of_exists_global_locallyFree_not_free`,
  `not_isIso_toSheafify_freeTypePresheaf_of_exists_global_locallyFree_not_free`,
  `isSheaf_freeTypePresheaf_of_isEmpty`, `isSheaf_freeTypePresheaf_fin_zero`,
  `uniqueFreeTypePresheafObjFinZero`, `isIso_toSheafify_freeTypePresheaf_fin_zero`.
- **Witnesses**: `bot_ne_top_submodule_unit_continuousReal_real`,
  `top_mem_freeTypeSubfunctor_unit_continuousReal_real`,
  `bot_mem_freeTypeSubfunctor_zero_unit_continuousReal_real`,
  `bot_notMem_freeTypeSubfunctor_unit_continuousReal_real`,
  `exists_nontrivial_freeTypeSubfunctor_and_not`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace ZeroObject

universe u v u₁ v₁

namespace SheafOfModules

noncomputable section

/-! ### Empty open trivialization and countable trivializing covers -/

section CountableCovers

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}} {M : SheafOfModules.{u} R} {κ : Type u}

/-- On an empty open `U = ⊥`, the restriction `M.over U` is a zero object. -/
theorem isZero_of_eq_bot {U : Opens X} (hU : U = ⊥) : IsZero (M.over U) := by
  have hsub (V : (Over U)ᵒᵖ) : Subsingleton ((M.over U).val.obj V) := by
    have hbot : V.unop.left = ⊥ := le_bot_iff.mp (V.unop.hom.le.trans hU.le)
    let F : X.Sheaf AddCommGrpCat.{u} := (toSheaf R).obj M
    have h0 : (0 : F.1.obj (op V.unop.left) ⟶ F.1.obj (op V.unop.left)) = 𝟙 _ :=
      (F.isTerminalOfEqEmpty hbot).hom_ext _ _
    exact ⟨fun a b ↦ (ConcreteCategory.congr_hom h0 a).symm.trans (ConcreteCategory.congr_hom h0 b)⟩
  refine IsZero.of_iso ?_ (Iso.refl _)
  rw [Limits.IsZero.iff_id_eq_zero]
  ext V s
  exact Subsingleton.elim _ _

/-- On an empty open `U = ⊥`, `M.over U` is canonically isomorphic to `free (R := R.over U) κ`
for every index type `κ`. -/
def overIsoFreeOfEqBot {U : Opens X} (hU : U = ⊥) :
    M.over U ≅ free (R := R.over U) κ :=
  (isZero_of_eq_bot (M := M) hU).iso
    (isZero_of_eq_bot (M := free (R := R) κ) hU |>.of_iso (overFreeIso (R := R) U κ).symm)

/-- On a paracompact normal space `X`, any locally free sheaf of modules of type `κ` admits a
countable open cover `W : ℕ → Opens X` with `iSup W = ⊤` on which it is trivialized. -/
theorem IsLocallyFreeOfType.exists_countable_trivializing_cover
    [ParacompactSpace X] [NormalSpace X] (h : M.IsLocallyFreeOfType κ) :
    ∃ W : ℕ → Opens X, iSup W = ⊤ ∧
      ∀ n : ℕ, Nonempty (M.over (W n) ≅ free (R := R.over (W n)) κ) := by
  classical
  obtain ⟨U, hUtop, he⟩ := isLocallyFreeOfType_iff_exists_cover.mp h
  obtain ⟨V, hdisj, hcard, hsub, hVtop⟩ :=
    TopologicalSpace.exists_countable_disjoint_opens_refinement_of_open_cover U hUtop
  refine ⟨fun n ↦ ⨆ F : Finset X, V n F, hVtop, fun n ↦ ?_⟩
  have htriv : ∀ F : Finset X,
      Nonempty (M.over (V n F) ≅ free (R := R.over (V n F)) κ) := fun F ↦ by
    by_cases hne : (V n F : Set X).Nonempty
    · have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hcard n F hne]; exact Nat.succ_pos n)
      obtain ⟨x, hxF⟩ := hFne
      exact ⟨overIsoFreeOfHom (R := R) (homOfLE (hsub n F x hxF)) (he x).some⟩
    · have hbot : V n F = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hne)
      exact ⟨overIsoFreeOfEqBot (M := M) hbot⟩
  exact ⟨overFreeIsoOfPairwiseDisjoint (V n) (hdisj n) fun F ↦ (htriv F).some⟩

/-- On a paracompact $R_1$ space `X`, any locally free sheaf of modules of type `κ` admits a
countable trivializing open cover. -/
theorem IsLocallyFreeOfType.exists_countable_trivializing_cover_of_r1
    [ParacompactSpace X] [R1Space X] (h : M.IsLocallyFreeOfType κ) :
    ∃ W : ℕ → Opens X, iSup W = ⊤ ∧
      ∀ n : ℕ, Nonempty (M.over (W n) ≅ free (R := R.over (W n)) κ) :=
  h.exists_countable_trivializing_cover

/-- On a paracompact Hausdorff ($T_2$) space `X`, any locally free sheaf of modules of type `κ`
admits a countable trivializing open cover. -/
theorem IsLocallyFreeOfType.exists_countable_trivializing_cover_of_t2
    [ParacompactSpace X] [T2Space X] (h : M.IsLocallyFreeOfType κ) :
    ∃ W : ℕ → Opens X, iSup W = ⊤ ∧
      ∀ n : ℕ, Nonempty (M.over (W n) ≅ free (R := R.over (W n)) κ) :=
  h.exists_countable_trivializing_cover

/-- On a paracompact normal space `X`, any locally free sheaf of rank `k` admits a countable
trivializing open cover. -/
theorem IsLocallyFreeOfRank.exists_countable_trivializing_cover
    [ParacompactSpace X] [NormalSpace X] {k : ℕ} (h : M.IsLocallyFreeOfRank k) :
    ∃ W : ℕ → Opens X, iSup W = ⊤ ∧
      ∀ n : ℕ, Nonempty (M.over (W n) ≅ free (R := R.over (W n)) (ULift.{u} (Fin k))) :=
  IsLocallyFreeOfType.exists_countable_trivializing_cover h

/-- On a paracompact $R_1$ space `X`, any locally free sheaf of rank `k` admits a countable
trivializing open cover. -/
theorem IsLocallyFreeOfRank.exists_countable_trivializing_cover_of_r1
    [ParacompactSpace X] [R1Space X] {k : ℕ} (h : M.IsLocallyFreeOfRank k) :
    ∃ W : ℕ → Opens X, iSup W = ⊤ ∧
      ∀ n : ℕ, Nonempty (M.over (W n) ≅ free (R := R.over (W n)) (ULift.{u} (Fin k))) :=
  IsLocallyFreeOfType.exists_countable_trivializing_cover_of_r1 h

/-- On a paracompact Hausdorff ($T_2$) space `X`, any locally free sheaf of rank `k` admits a
countable trivializing open cover. -/
theorem IsLocallyFreeOfRank.exists_countable_trivializing_cover_of_t2
    [ParacompactSpace X] [T2Space X] {k : ℕ} (h : M.IsLocallyFreeOfRank k) :
    ∃ W : ℕ → Opens X, iSup W = ⊤ ∧
      ∀ n : ℕ, Nonempty (M.over (W n) ≅ free (R := R.over (W n)) (ULift.{u} (Fin k))) :=
  IsLocallyFreeOfType.exists_countable_trivializing_cover_of_t2 h

end CountableCovers

/-! ### Lattice endpoints (`⊥`, `⊤`) for `SheafOfModules.Submodule` -/

section SubmoduleLattice

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
variable (M : SheafOfModules.{v} R)

/-- The bottom submodule of a sheaf of modules `M` has zero sections on every object `U`. -/
@[simp, grind =]
theorem Submodule.bot_toSubmodule_obj (U : Cᵒᵖ) :
    (⊥ : M.Submodule).toSubmodule.obj U = ⊥ := by
  let botM : M.Submodule :=
    { toSubmodule := ⊥
      isSheaf := fun {X} s hs ↦ by
        have hsheaf : Presieve.IsSheaf J
            (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
          (isSheaf_iff_isSheaf_of_type J _).mp
            (GrothendieckTopology.HasSheafCompose.isSheaf _ M.isSheaf)
        change s = 0
        refine (hsheaf.isSeparated _ hs).ext fun Y f hf ↦ ?_
        have h0 : M.val.map f.op s = 0 := hf
        exact h0.trans (map_zero (M.val.map f.op).hom).symm }
  have hle : (⊥ : M.Submodule) ≤ botM := bot_le
  exact le_bot_iff.mp (hle U)

/-- Membership in `(⊥ : M.Submodule)` at `U` is equivalent to equality with `0`. -/
@[grind =]
theorem Submodule.mem_bot_iff {U : Cᵒᵖ} {s : M.val.obj U} :
    s ∈ (⊥ : M.Submodule).toSubmodule.obj U ↔ s = 0 := by
  rw [Submodule.bot_toSubmodule_obj, _root_.Submodule.mem_bot]

/-- The top submodule of a sheaf of modules `M` has all sections of `M` on every object `U`. -/
@[simp, grind =]
theorem Submodule.top_toSubmodule_obj (U : Cᵒᵖ) :
    (⊤ : M.Submodule).toSubmodule.obj U = ⊤ := by
  let topM : M.Submodule :=
    { toSubmodule := ⊤
      isSheaf := fun _ _ _ ↦ trivial }
  have hle : topM ≤ (⊤ : M.Submodule) := le_top
  exact top_unique (hle U)

/-- The sheaf of modules associated to `(⊥ : M.Submodule)` is a zero object. -/
theorem Submodule.isZero_bot_toSheafOfModules :
    IsZero (⊥ : M.Submodule).toSheafOfModules := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  have hs : s.1 = 0 := (Submodule.mem_bot_iff M).mp s.2
  exact Subtype.ext hs

/-- A submodule of `M` whose associated sheaf is a zero object equals `⊥`. -/
theorem Submodule.eq_bot_of_isZero {M : SheafOfModules.{v} R} {S : M.Submodule}
    (hS : IsZero S.toSheafOfModules) : S = ⊥ := by
  ext U s
  rw [Submodule.mem_bot_iff]
  refine ⟨fun hs ↦ ?_, fun h0 ↦ h0 ▸ (S.toSubmodule.obj U).zero_mem⟩
  have h0 : (0 : S.toSheafOfModules ⟶ S.toSheafOfModules) = 𝟙 _ := hS.eq_of_src _ _
  have happ := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.val.app U) h0) ⟨s, hs⟩
  exact (congrArg Subtype.val happ).symm

/-- Canonical isomorphism `(⊤ : M.Submodule).toSheafOfModules ≅ M`. -/
def Submodule.topIso : (⊤ : M.Submodule).toSheafOfModules ≅ M :=
  have hmem : ∀ (U : Cᵒᵖ) (s : M.val.obj U), s ∈ (⊤ : M.Submodule).toSubmodule.obj U :=
    fun U _ ↦ by rw [Submodule.top_toSubmodule_obj]; trivial
  have : IsIso ((⊤ : M.Submodule).lift (𝟙 M) hmem) :=
    (⊤ : M.Submodule).isIso_lift (𝟙 M) hmem (fun _ _ _ h ↦ h) (fun _ s _ ↦ ⟨s, rfl⟩)
  (asIso ((⊤ : M.Submodule).lift (𝟙 M) hmem)).symm

@[simp, grind =]
theorem Submodule.topIso_hom : (Submodule.topIso M).hom = (⊤ : M.Submodule).ι := by
  have hmem : ∀ (U : Cᵒᵖ) (s : M.val.obj U), s ∈ (⊤ : M.Submodule).toSubmodule.obj U :=
    fun U _ ↦ by rw [Submodule.top_toSubmodule_obj]; trivial
  have : IsIso ((⊤ : M.Submodule).lift (𝟙 M) hmem) :=
    (⊤ : M.Submodule).isIso_lift (𝟙 M) hmem (fun _ _ _ h ↦ h) (fun _ s _ ↦ ⟨s, rfl⟩)
  change inv ((⊤ : M.Submodule).lift (𝟙 M) hmem) = (⊤ : M.Submodule).ι
  rw [IsIso.inv_eq_of_hom_inv_id ((⊤ : M.Submodule).lift_ι (𝟙 M) hmem)]

@[simp, grind =]
theorem Submodule.topIso_inv_ι : (Submodule.topIso M).inv ≫ (⊤ : M.Submodule).ι = 𝟙 M :=
  (⊤ : M.Submodule).lift_ι (𝟙 M) _

end SubmoduleLattice

/-! ### Restriction of submodules along open inclusions and the ambient submodule sheaf -/

section SubmoduleSheaf

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}

private lemma over_sieve_mem_iff {U : Opens X} {V : Over U} {S : Sieve V} :
    S ∈ ((Opens.grothendieckTopology X).over U) V ↔
      ∀ x ∈ V.left, ∃ (W : Opens X) (hWV : W ≤ V.left), x ∈ W ∧
        S (Over.homMk (CategoryTheory.homOfLE hWV) (Subsingleton.elim _ _) :
          Over.mk (CategoryTheory.homOfLE (hWV.trans V.hom.le)) ⟶ V) := by
  constructor
  · intro hS x hxV
    obtain ⟨W, hWV, ⟨Z, f, b, hSf, hfac⟩, hxW⟩ := hS x hxV
    refine ⟨W, hWV.le, hxW, ?_⟩
    have hWZ : W ≤ Z.left := b.le
    have hhom : (Over.homMk (CategoryTheory.homOfLE hWV.le) (Subsingleton.elim _ _) :
          Over.mk (CategoryTheory.homOfLE (hWV.le.trans V.hom.le)) ⟶ V) =
        (Over.homMk (CategoryTheory.homOfLE hWZ) (Subsingleton.elim _ _) :
          Over.mk (CategoryTheory.homOfLE (hWV.le.trans V.hom.le)) ⟶ Z) ≫ f := by
      ext; exact Subsingleton.elim _ _
    rw [hhom]
    exact S.downward_closed hSf _
  · intro h x hxV
    obtain ⟨W, hWV, hxW, hSW⟩ := h x hxV
    exact ⟨W, CategoryTheory.homOfLE hWV,
      ⟨Over.mk (CategoryTheory.homOfLE (hWV.trans V.hom.le)),
        Over.homMk (CategoryTheory.homOfLE hWV) (Subsingleton.elim _ _), 𝟙 W, hSW, by simp⟩, hxW⟩

namespace Submodule

variable {F : SheafOfModules.{u} R}

/-- Restrict a submodule `S` of `F.over U` along an open inclusion `V ≤ U` to a submodule of
`F.over V`. -/
def restrictOfLE {U V : Opens X} (S : (F.over U).Submodule) (hVU : V ≤ U) :
    (F.over V).Submodule where
  obj W := S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (W.unop.hom.le.trans hVU))))
  map {W₁ W₂} g s hs :=
    S.toSubmodule.map
      (Over.homMk g.unop.left (Subsingleton.elim _ _) :
        Over.mk (CategoryTheory.homOfLE (W₂.unop.hom.le.trans hVU)) ⟶
          Over.mk (CategoryTheory.homOfLE (W₁.unop.hom.le.trans hVU))).op hs
  isSheaf {W} s hs := by
    induction W with | op W =>
    let W' : Over U := Over.mk (CategoryTheory.homOfLE (W.hom.le.trans hVU))
    refine S.isSheaf (X := op W') s ?_
    rw [over_sieve_mem_iff] at hs ⊢
    intro x hxW
    obtain ⟨O, hOW, hxO, hSO⟩ := hs x hxW
    exact ⟨O, hOW, hxO, hSO⟩

/-- Definitional expansion of `(S.restrictOfLE hVU).toSubmodule.obj W`. -/
@[simp, grind =]
theorem restrictOfLE_obj {U V : Opens X} (S : (F.over U).Submodule) (hVU : V ≤ U)
    (W : (Over V)ᵒᵖ) :
    (S.restrictOfLE hVU).toSubmodule.obj W =
      S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (W.unop.hom.le.trans hVU)))) := rfl

@[simp, grind =]
theorem mem_restrictOfLE_iff {U V : Opens X} (S : (F.over U).Submodule) (hVU : V ≤ U)
    {W : (Over V)ᵒᵖ} {s : (F.over V).val.obj W} :
    s ∈ (S.restrictOfLE hVU).toSubmodule.obj W ↔
      s ∈ S.toSubmodule.obj
        (op (Over.mk (CategoryTheory.homOfLE (W.unop.hom.le.trans hVU)))) := Iff.rfl

@[simp, grind =]
theorem restrictOfLE_refl {U : Opens X} (S : (F.over U).Submodule) :
    S.restrictOfLE (le_refl U) = S := by
  ext1
  ext1 W
  rcases W with ⟨W⟩
  cases W with | mk left right hom =>
  cases right with | mk u =>
  cases u
  have hhom : CategoryTheory.homOfLE hom.le = hom := Subsingleton.elim _ _
  change S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE hom.le))) =
    S.toSubmodule.obj (op (Over.mk hom))
  rw [hhom]

@[simp, grind =]
theorem restrictOfLE_trans {U V W : Opens X} (S : (F.over U).Submodule)
    (hVU : V ≤ U) (hWV : W ≤ V) :
    (S.restrictOfLE hVU).restrictOfLE hWV = S.restrictOfLE (hWV.trans hVU) := by
  ext ⟨O⟩ s
  rfl

/-- Canonical isomorphism identifying `(S.restrictOfLE hVU).toSheafOfModules` with
`(overMap R (CategoryTheory.homOfLE hVU)).obj S.toSheafOfModules`. -/
def restrictOfLEIsoOverMap {U V : Opens X} (S : (F.over U).Submodule) (hVU : V ≤ U) :
    (S.restrictOfLE hVU).toSheafOfModules ≅
      (overMap.{u} R (CategoryTheory.homOfLE hVU)).obj S.toSheafOfModules :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk
      (fun W ↦
        have heq : (S.restrictOfLE hVU).toSubmodule.obj W =
            S.toSubmodule.obj ((Over.map (CategoryTheory.homOfLE hVU)).op.obj W) := by
          cases W with | op W =>
          cases W with | mk left right hom =>
          cases right with | mk u =>
          cases u
          have hhom : CategoryTheory.homOfLE (hom.le.trans hVU) =
              hom ≫ CategoryTheory.homOfLE hVU := Subsingleton.elim _ _
          change S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (hom.le.trans hVU)))) =
            S.toSubmodule.obj (op (Over.mk (hom ≫ CategoryTheory.homOfLE hVU)))
          rw [hhom]
        let := ((S.restrictOfLE hVU).toSheafOfModules.val.obj W).isModule
        let := (((overMap.{u} R (CategoryTheory.homOfLE hVU)).obj S.toSheafOfModules).val.obj
          W).isModule
        LinearEquiv.toModuleIso (LinearEquiv.ofEq (R := (R.over V).obj.obj W) _ _ heq))
      (fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl)

/-- If `S : (F.over U).Submodule` is globally free of type `κ`, then so is `S.restrictOfLE hVU`. -/
theorem restrictOfLE_iso_free {U V : Opens X} {S : (F.over U).Submodule} {κ : Type u}
    (hVU : V ≤ U) (e : S.toSheafOfModules ≅ free (R := R.over U) κ) :
    Nonempty ((S.restrictOfLE hVU).toSheafOfModules ≅ free (R := R.over V) κ) :=
  ⟨S.restrictOfLEIsoOverMap hVU ≪≫ (overMap.{u} R (CategoryTheory.homOfLE hVU)).mapIso e ≪≫
    overMapFreeIso (R := R) (CategoryTheory.homOfLE hVU) κ⟩

/-- Canonical isomorphism identifying `(S.restrictOfLE hVU).toSheafOfModules` with the slice
restriction `S.toSheafOfModules.over (Over.mk (CategoryTheory.homOfLE hVU))` along
`iteratedSliceEquivalence`. -/
def restrictOfLEIsoOverIterated {U V : Opens X} (S : (F.over U).Submodule) (hVU : V ≤ U) :
    (S.restrictOfLE hVU).toSheafOfModules ≅
      (Sheaf.iteratedSliceEquivalence.{u} R
        (Over.mk (CategoryTheory.homOfLE hVU))).inverse.obj
        (S.toSheafOfModules.over (Over.mk (CategoryTheory.homOfLE hVU))) :=
  let V' : Over U := Over.mk (CategoryTheory.homOfLE hVU)
  let F_inv : SheafOfModules.{u} ((R.over U).over V') ⥤ SheafOfModules.{u} (R.over V'.left) :=
    pushforward.{u} (F := (Over.iteratedSliceEquiv V').inverse) (𝟙 _)
  let e : (S.restrictOfLE hVU).toSheafOfModules ≅ F_inv.obj (S.toSheafOfModules.over V') :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun W ↦
          have heq : (S.restrictOfLE hVU).toSubmodule.obj W =
              S.toSubmodule.obj (op ((Over.iteratedSliceEquiv V').inverse.obj W.unop).left) := by
            cases W with | op W =>
            cases W with | mk left right hom =>
            cases right with | mk u =>
            cases u
            have hhom : CategoryTheory.homOfLE (hom.le.trans hVU) =
                hom ≫ CategoryTheory.homOfLE hVU := Subsingleton.elim _ _
            change S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (hom.le.trans hVU)))) =
              S.toSubmodule.obj (op (Over.mk (hom ≫ CategoryTheory.homOfLE hVU)))
            rw [hhom]
          let := ((S.restrictOfLE hVU).toSheafOfModules.val.obj W).isModule
          let := ((F_inv.obj (S.toSheafOfModules.over V')).val.obj W).isModule
          LinearEquiv.toModuleIso (LinearEquiv.ofEq (R := (R.over V).obj.obj W) _ _ heq))
        (fun _ _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl))
  e ≪≫ eqToIso (congrArg (fun G ↦ G.obj (S.toSheafOfModules.over V'))
    (Sheaf.iteratedSliceEquivalence_inverse.{u} R V').symm)

/-- Pointwise characterization: `S : (F.over U).Submodule` is locally free of type `κ` iff every
`x ∈ U` has an open neighborhood `V ≤ U` on which `S.restrictOfLE hVU` is free of type `κ`. -/
theorem isLocallyFreeOfType_iff_forall_exists_restrictOfLE {U : Opens X}
    (S : (F.over U).Submodule) (κ : Type u) :
    S.toSheafOfModules.IsLocallyFreeOfType κ ↔
      ∀ x ∈ U, ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
        Nonempty ((S.restrictOfLE hVU).toSheafOfModules ≅ free (R := R.over V) κ) := by
  constructor
  · intro h x hxU
    have hU := (over_sieve_mem_iff.mp (h (Over.mk (𝟙 U)))) x hxU
    obtain ⟨V, hVU, hxV, ⟨⟨W, ⟨eW⟩⟩, ⟨g⟩⟩⟩ := hU
    have hVW : V ≤ W.left := g.left.le
    let V' : Over U := Over.mk (CategoryTheory.homOfLE hVU)
    have eV' : S.toSheafOfModules.over V' ≅ free (R := (R.over U).over V') κ :=
      overIsoFreeOfHom (R := R.over U)
        (Over.homMk (CategoryTheory.homOfLE hVW) (Subsingleton.elim _ _)) eW
    let eqv := Sheaf.iteratedSliceEquivalence.{u} R V'
    have hcolim : IsColimit (eqv.inverse.mapCocone (freeCofan (R := (R.over U).over V') κ)) :=
      (eqv.symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
        |>.preserves (isColimitFreeCofan (R := (R.over U).over V') κ)).some
    have eV : (S.restrictOfLE hVU).toSheafOfModules ≅ free (R := R.over V) κ :=
      S.restrictOfLEIsoOverIterated hVU ≪≫ eqv.inverse.mapIso eV' ≪≫
        hcolim.coconePointsIsoOfNatIso (isColimitFreeCofan (R := R.over V) κ)
          (Discrete.natIso fun _ ↦ (Sheaf.iteratedSliceEquivalenceUnitSheafIso R V').symm)
    exact ⟨V, hVU, hxV, ⟨eV⟩⟩
  · intro h Y
    rw [over_sieve_mem_iff]
    intro x hxY
    obtain ⟨V, hVU, hxV, ⟨eV⟩⟩ := h x (Y.hom.le hxY)
    let W : Opens X := Y.left ⊓ V
    have hWY : W ≤ Y.left := inf_le_left
    have hWV : W ≤ V := inf_le_right
    have hWU : W ≤ U := hWV.trans hVU
    let W' : Over U := Over.mk (CategoryTheory.homOfLE hWU)
    obtain ⟨eW⟩ := restrictOfLE_iso_free (S := S.restrictOfLE hVU) hWV eV
    have eW_eq : (S.restrictOfLE hWU).toSheafOfModules ≅ free (R := R.over W) κ :=
      eqToIso (congrArg Submodule.toSheafOfModules (S.restrictOfLE_trans hVU hWV).symm) ≪≫ eW
    let eqv := Sheaf.iteratedSliceEquivalence.{u} R W'
    have hunit : eqv.functor.obj (unit (R.over W)) = unit ((R.over U).over W') := by
      rw [Sheaf.iteratedSliceEquivalence_functor]; rfl
    have hcolim : IsColimit (eqv.functor.mapCocone (freeCofan (R := R.over W) κ)) :=
      (eqv.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
        |>.preserves (isColimitFreeCofan (R := R.over W) κ)).some
    have eW_it : S.toSheafOfModules.over W' ≅ free (R := (R.over U).over W') κ :=
      (eqv.counitIso.app (S.toSheafOfModules.over W')).symm ≪≫
        eqv.functor.mapIso (S.restrictOfLEIsoOverIterated hWU).symm ≪≫
        eqv.functor.mapIso eW_eq ≪≫
        hcolim.coconePointsIsoOfNatIso (isColimitFreeCofan (R := (R.over U).over W') κ)
          (Discrete.natIso fun _ ↦ eqToIso hunit)
    exact ⟨W, hWY, ⟨hxY, hxV⟩, ⟨⟨W', ⟨eW_it⟩⟩, ⟨𝟙 W'⟩⟩⟩

/-- Restricting a locally free submodule `S : (F.over U).Submodule` along `V ≤ U` preserves
`IsLocallyFreeOfType κ`. -/
theorem isLocallyFreeOfType_restrictOfLE {U V : Opens X} {S : (F.over U).Submodule} {κ : Type u}
    (hS : S.toSheafOfModules.IsLocallyFreeOfType κ) (hVU : V ≤ U) :
    (S.restrictOfLE hVU).toSheafOfModules.IsLocallyFreeOfType κ := by
  rw [isLocallyFreeOfType_iff_forall_exists_restrictOfLE] at hS ⊢
  intro x hxV
  obtain ⟨W, hWU, hxW, ⟨eW⟩⟩ := hS x (hVU hxV)
  let O : Opens X := V ⊓ W
  have hOV : O ≤ V := inf_le_left
  have hOW : O ≤ W := inf_le_right
  obtain ⟨eO⟩ := restrictOfLE_iso_free (S := S.restrictOfLE hWU) hOW eW
  refine ⟨O, hOV, ⟨hxV, hxW⟩, ⟨?_⟩⟩
  have heq : (S.restrictOfLE hVU).restrictOfLE hOV = (S.restrictOfLE hWU).restrictOfLE hOW := by
    rw [S.restrictOfLE_trans, S.restrictOfLE_trans]
  exact eqToIso (congrArg Submodule.toSheafOfModules heq) ≪≫ eO

/-- Restrict a global submodule `S : F.Submodule` to an open subset `U : Opens X`. -/
def over (S : F.Submodule) (U : Opens X) : (F.over U).Submodule where
  obj W := S.toSubmodule.obj (op W.unop.left)
  map {_ _} g s hs := S.toSubmodule.map g.unop.left.op hs
  isSheaf {W} s hs := by
    induction W with | op W =>
    refine S.isSheaf (X := op W.left) s ?_
    intro x hxW
    obtain ⟨O, hOW, hxO, hSO⟩ := (over_sieve_mem_iff.mp hs) x hxW
    exact ⟨O, CategoryTheory.homOfLE hOW, hSO, hxO⟩

@[simp, grind =]
theorem over_obj (S : F.Submodule) (U : Opens X) (W : (Over U)ᵒᵖ) :
    (S.over U).toSubmodule.obj W = S.toSubmodule.obj (op W.unop.left) := rfl

@[simp, grind =]
theorem mem_over_iff (S : F.Submodule) (U : Opens X) {W : (Over U)ᵒᵖ}
    {s : (F.over U).val.obj W} :
    s ∈ (S.over U).toSubmodule.obj W ↔ s ∈ S.toSubmodule.obj (op W.unop.left) := Iff.rfl

@[simp, grind =]
theorem over_restrictOfLE (S : F.Submodule) {U V : Opens X} (hVU : V ≤ U) :
    (S.over U).restrictOfLE hVU = S.over V := by
  ext ⟨W⟩ s
  rfl

/-- Canonical isomorphism identifying `(S.over U).toSheafOfModules` with
`S.toSheafOfModules.over U`. -/
def overIso (S : F.Submodule) (U : Opens X) :
    (S.over U).toSheafOfModules ≅ S.toSheafOfModules.over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ rfl)

/-- Canonical equivalence between submodules of `F.over ⊤` and global submodules of `F`. -/
def toGlobal : (F.over ⊤).Submodule ≃ F.Submodule where
  toFun S :=
    { obj U := S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (le_top : U.unop ≤ ⊤))))
      map {U V} g s hs :=
        S.toSubmodule.map
          (Over.homMk g.unop (Subsingleton.elim _ _) :
            Over.mk (CategoryTheory.homOfLE (le_top : V.unop ≤ ⊤)) ⟶
              Over.mk (CategoryTheory.homOfLE (le_top : U.unop ≤ ⊤))).op hs
      isSheaf {U} s hs := by
        induction U with | op U =>
        let U' : Over (⊤ : Opens X) := Over.mk (CategoryTheory.homOfLE (le_top : U ≤ ⊤))
        refine S.isSheaf (X := op U') s ?_
        rw [over_sieve_mem_iff]
        intro x hxU
        obtain ⟨W, hWU, hSW, hxW⟩ := hs x hxU
        exact ⟨W, hWU.le, hxW, hSW⟩ }
  invFun S := S.over ⊤
  left_inv S := by
    ext1
    ext1 W
    rcases W with ⟨W⟩
    cases W with | mk left right hom =>
    cases right with | mk u =>
    cases u
    have hhom : CategoryTheory.homOfLE (le_top : left ≤ ⊤) = hom := Subsingleton.elim _ _
    change S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (le_top : left ≤ ⊤)))) =
      S.toSubmodule.obj (op (Over.mk hom))
    rw [hhom]
  right_inv S := by
    ext ⟨W⟩ s
    rfl

@[simp, grind =]
theorem toGlobal_obj (S : (F.over ⊤).Submodule) (U : (Opens X)ᵒᵖ) :
    (Submodule.toGlobal S).toSubmodule.obj U =
      S.toSubmodule.obj (op (Over.mk (CategoryTheory.homOfLE (le_top : U.unop ≤ ⊤)))) := rfl

@[simp, grind =]
theorem toGlobal_symm_apply (S : F.Submodule) :
    (Submodule.toGlobal (F := F)).symm S = S.over ⊤ := rfl

/-- Restricting a global submodule `S` to `⊤` preserves `IsLocallyFreeOfType κ`. -/
theorem isLocallyFreeOfType_over_top_iff (S : F.Submodule) (κ : Type u) :
    (S.over ⊤).toSheafOfModules.IsLocallyFreeOfType κ ↔
      S.toSheafOfModules.IsLocallyFreeOfType κ := by
  rw [isLocallyFreeOfType_congr (S.overIso ⊤), isLocallyFreeOfType_over_iff,
    isLocallyFreeOfType_iff]
  exact ⟨fun h x ↦ let ⟨V, hxV, _, hV⟩ := h x trivial; ⟨V, hxV, hV⟩,
    fun h x _ ↦ let ⟨V, hxV, hV⟩ := h x; ⟨V, hxV, le_top, hV⟩⟩

end Submodule

/-- Restriction `overFunctor R ⊤` of sheaves of `R`-modules to the terminal open `⊤ : Opens X` is
fully faithful. -/
def fullyFaithfulOverTop :
    (overFunctor.{v} R (⊤ : Opens X)).FullyFaithful where
  preimage {M N} f :=
    (fullyFaithfulForget R).preimage
      { app U := f.val.app (op (Over.mk (homOfLE (le_top : U.unop ≤ ⊤))))
        naturality {U V} g :=
          f.val.naturality
            (Over.homMk g.unop (Subsingleton.elim _ _) :
              Over.mk (homOfLE (le_top : V.unop ≤ ⊤)) ⟶
                Over.mk (homOfLE (le_top : U.unop ≤ ⊤))).op }
  map_preimage {M N} f := by
    ext ⟨W⟩ s
    cases W with | mk left right hom =>
    cases right with | mk u =>
    cases u
    have hhom : homOfLE (le_top : left ≤ ⊤) = hom := Subsingleton.elim _ _
    have hnat :=
      ConcreteCategory.congr_hom
        (f.val.naturality
          (Over.homMk (𝟙 left) (Subsingleton.elim _ _) :
            Over.mk hom ⟶ Over.mk (homOfLE (le_top : left ≤ ⊤))).op) s
    change (f.val.app (op (Over.mk (homOfLE (le_top : left ≤ ⊤))))) s =
      (f.val.app (op (Over.mk hom))) s
    cases hhom
    exact (M.val.map_id (op left) ▸ N.val.map_id (op left) ▸ hnat).symm
  preimage_map _ := by
    ext U s
    rfl

/-- `overFunctor R ⊤` is a full functor on sheaves of `R`-modules. -/
instance instFullOverFunctorTop : (overFunctor.{v} R (⊤ : Opens X)).Full :=
  (fullyFaithfulOverTop (R := R)).full

/-- `overFunctor R ⊤` is a faithful functor on sheaves of `R`-modules. -/
instance instFaithfulOverFunctorTop : (overFunctor.{v} R (⊤ : Opens X)).Faithful :=
  (fullyFaithfulOverTop (R := R)).faithful

/-- Descend an isomorphism `M.over ⊤ ≅ N.over ⊤` over the terminal open `⊤ : Opens X` to a global
isomorphism `M ≅ N`. -/
def isoOfOverTopIso {M N : SheafOfModules.{v} R} (e : M.over (⊤ : Opens X) ≅ N.over (⊤ : Opens X)) :
    M ≅ N :=
  (fullyFaithfulOverTop (R := R)).preimageIso e

@[simp, grind =]
theorem overFunctor_map_isoOfOverTopIso_hom {M N : SheafOfModules.{v} R}
    (e : M.over (⊤ : Opens X) ≅ N.over (⊤ : Opens X)) :
    (isoOfOverTopIso e).hom.over (⊤ : Opens X) = e.hom :=
  (fullyFaithfulOverTop (R := R)).map_preimage e.hom

@[simp, grind =]
theorem isoOfOverTopIso_hom_val_app {M N : SheafOfModules.{v} R}
    (e : M.over (⊤ : Opens X) ≅ N.over (⊤ : Opens X)) (U : (Opens X)ᵒᵖ) :
    (isoOfOverTopIso e).hom.val.app U =
      e.hom.val.app (op (Over.mk (homOfLE (le_top : U.unop ≤ ⊤)))) := rfl

/-- The presheaf of submodules of `F : SheafOfModules.{u} R`, sending an open `U` to
`(F.over U).Submodule` and an inclusion `V ≤ U` to `Submodule.restrictOfLE`. -/
def submodulePresheaf (F : SheafOfModules.{u} R) : (Opens X)ᵒᵖ ⥤ Type u where
  obj U := (F.over U.unop).Submodule
  map i := TypeCat.ofHom fun S ↦ S.restrictOfLE (leOfHom i.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun S ↦ S.restrictOfLE_refl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun S ↦
    (S.restrictOfLE_trans (leOfHom f.unop) (leOfHom g.unop)).symm

@[simp, grind =]
theorem submodulePresheaf_obj (F : SheafOfModules.{u} R) (U : (Opens X)ᵒᵖ) :
    (submodulePresheaf F).obj U = (F.over U.unop).Submodule := rfl

@[simp, grind =]
theorem submodulePresheaf_map_apply (F : SheafOfModules.{u} R) {U V : (Opens X)ᵒᵖ}
    (i : U ⟶ V) (S : (F.over U.unop).Submodule) :
    dsimp% (submodulePresheaf F).map i S = S.restrictOfLE (leOfHom i.unop) := rfl

/-- Open-cover locality for `submodulePresheaf F`: two submodules over `U` agreeing on an open
cover `V` of `U` are equal. -/
theorem submodulePresheaf_eq_of_iSup_eq {F : SheafOfModules.{u} R} {U : Opens X}
    {S₁ S₂ : (F.over U).Submodule} {ι : Type*} (V : ι → Opens X)
    (hVU : ∀ i, V i ≤ U) (hcov : (⨆ i, V i) = U)
    (h : ∀ i, S₁.restrictOfLE (hVU i) = S₂.restrictOfLE (hVU i)) :
    S₁ = S₂ := by
  ext ⟨W⟩ s
  constructor <;> intro hs
  · refine S₂.isSheaf (X := op W) s ?_
    rw [over_sieve_mem_iff]
    intro x hxW
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [hcov]; exact W.hom.le hxW)
    let O : Opens X := W.left ⊓ V i
    have hOW : O ≤ W.left := inf_le_left
    have hOV : O ≤ V i := inf_le_right
    refine ⟨O, hOW, ⟨hxW, hxi⟩, ?_⟩
    have h1 : (F.over U).val.map
        (Over.homMk (homOfLE hOW) (Subsingleton.elim _ _) :
          Over.mk (homOfLE (hOW.trans W.hom.le)) ⟶ W).op s ∈
        (S₁.restrictOfLE (hVU i)).toSubmodule.obj (op (Over.mk (homOfLE hOV))) :=
      S₁.toSubmodule.map
        (Over.homMk (homOfLE hOW) (Subsingleton.elim _ _) :
          Over.mk (homOfLE (hOW.trans W.hom.le)) ⟶ W).op hs
    rw [h i] at h1
    exact h1
  · refine S₁.isSheaf (X := op W) s ?_
    rw [over_sieve_mem_iff]
    intro x hxW
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (by rw [hcov]; exact W.hom.le hxW)
    let O : Opens X := W.left ⊓ V i
    have hOW : O ≤ W.left := inf_le_left
    have hOV : O ≤ V i := inf_le_right
    refine ⟨O, hOW, ⟨hxW, hxi⟩, ?_⟩
    have h2 : (F.over U).val.map
        (Over.homMk (homOfLE hOW) (Subsingleton.elim _ _) :
          Over.mk (homOfLE (hOW.trans W.hom.le)) ⟶ W).op s ∈
        (S₂.restrictOfLE (hVU i)).toSubmodule.obj (op (Over.mk (homOfLE hOV))) :=
      S₂.toSubmodule.map
        (Over.homMk (homOfLE hOW) (Subsingleton.elim _ _) :
          Over.mk (homOfLE (hOW.trans W.hom.le)) ⟶ W).op hs
    rw [← h i] at h2
    exact h2

/-- The ambient submodule presheaf `submodulePresheaf F` is a sheaf of types on `X`. -/
theorem isSheaf_submodulePresheaf (F : SheafOfModules.{u} R) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (submodulePresheaf F) := by
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types (submodulePresheaf F) ?_
  intro ι V sf hcompat
  let U : Opens X := ⨆ i, V i
  let sf' (i : ι) : (F.over (V i)).Submodule := sf i
  let res {A B : Opens X} (h : B ≤ A) (s : F.val.obj (op A)) : F.val.obj (op B) :=
    F.val.map (homOfLE h).op s
  have hres_comp {A B C : Opens X} (hCB : C ≤ B) (hBA : B ≤ A) (s : F.val.obj (op A)) :
      res hCB (res hBA s) = res (hCB.trans hBA) s := by
    change F.val.map (homOfLE hCB).op (F.val.map (homOfLE hBA).op s) =
      F.val.map (homOfLE (hCB.trans hBA)).op s
    rw [← PresheafOfModules.map_comp_apply]
    have hhom : (homOfLE hBA).op ≫ (homOfLE hCB).op = (homOfLE (hCB.trans hBA)).op :=
      Subsingleton.elim _ _
    rw [hhom]
  let gluedObj (W : (Over U)ᵒᵖ) :
      _root_.Submodule ((R.over U).obj.obj W) ((F.over U).val.obj W) :=
    { carrier := { s | ∀ i : ι,
        res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left) s ∈
          (sf' i).toSubmodule.obj
            (op (Over.mk (homOfLE (inf_le_right : W.unop.left ⊓ V i ≤ V i)))) }
      zero_mem' := fun i ↦ by
        have hz : res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left)
            (0 : F.val.obj (op W.unop.left)) = (0 : F.val.obj (op (W.unop.left ⊓ V i))) :=
          map_zero (F.val.map (homOfLE (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left)).op).hom
        change res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left)
          (0 : F.val.obj (op W.unop.left)) ∈ _
        rw [hz]
        exact ((sf' i).toSubmodule.obj _).zero_mem
      add_mem' := fun {a b} ha hb i ↦ by
        let a₀ : F.val.obj (op W.unop.left) := a
        let b₀ : F.val.obj (op W.unop.left) := b
        have hadd : res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left) (a₀ + b₀) =
            res inf_le_left a₀ + res inf_le_left b₀ :=
          map_add (F.val.map (homOfLE (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left)).op).hom a₀ b₀
        change res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left) (a₀ + b₀) ∈ _
        rw [hadd]
        exact ((sf' i).toSubmodule.obj _).add_mem (ha i) (hb i)
      smul_mem' := fun c {s} hs i ↦ by
        let s₀ : F.val.obj (op W.unop.left) := s
        let c₀ : R.obj.obj (op W.unop.left) := c
        have hsm : res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left) (c₀ • s₀) =
            (R.obj.map (homOfLE (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left)).op c₀) •
              res inf_le_left s₀ :=
          F.val.map_smul (homOfLE (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left)).op c₀ s₀
        change res (inf_le_left : W.unop.left ⊓ V i ≤ W.unop.left) (c₀ • s₀) ∈ _
        rw [hsm]
        exact ((sf' i).toSubmodule.obj _).smul_mem _ (hs i) }
  let S : (F.over U).Submodule :=
    { obj := gluedObj
      map {W₁ W₂} g s hs i := by
        let s₀ : F.val.obj (op W₁.unop.left) := s
        have hinc : W₂.unop.left ⊓ V i ≤ W₁.unop.left ⊓ V i :=
          inf_le_inf_right (V i) g.unop.left.le
        have hcomp : res (inf_le_left : W₂.unop.left ⊓ V i ≤ W₂.unop.left)
              (res g.unop.left.le s₀) =
            res hinc (res (inf_le_left : W₁.unop.left ⊓ V i ≤ W₁.unop.left) s₀) := by
          rw [hres_comp, hres_comp]
        change res (inf_le_left : W₂.unop.left ⊓ V i ≤ W₂.unop.left) (res g.unop.left.le s₀) ∈ _
        rw [hcomp]
        exact (sf' i).toSubmodule.map
          (Over.homMk (homOfLE hinc) (Subsingleton.elim _ _) :
            Over.mk (homOfLE (inf_le_right : W₂.unop.left ⊓ V i ≤ V i)) ⟶
              Over.mk (homOfLE (inf_le_right : W₁.unop.left ⊓ V i ≤ V i))).op (hs i)
      isSheaf {W} s hs := by
        induction W with | op W =>
        change ∀ i : ι, _
        intro i
        let s₀ : F.val.obj (op W.left) := s
        let Wi : Over (V i) := Over.mk (homOfLE (inf_le_right : W.left ⊓ V i ≤ V i))
        refine (sf' i).isSheaf (X := op Wi) (res inf_le_left s₀) ?_
        rw [over_sieve_mem_iff]
        intro x ⟨hxW, hxi⟩
        obtain ⟨O, hOW, hxO, hSO⟩ := (over_sieve_mem_iff.mp hs) x hxW
        let O' : Opens X := O ⊓ V i
        have hO'W : O' ≤ W.left ⊓ V i := inf_le_inf_right (V i) hOW
        refine ⟨O', hO'W, ⟨hxO, hxi⟩, ?_⟩
        have hO_mem := hSO i
        have heq : res hO'W (res (inf_le_left : W.left ⊓ V i ≤ W.left) s₀) =
            res (inf_le_left : O ⊓ V i ≤ O) (res hOW s₀) := by
          rw [hres_comp, hres_comp]
        change res hO'W (res (inf_le_left : W.left ⊓ V i ≤ W.left) s₀) ∈ _
        rw [heq]
        exact hO_mem }
  have hglue : ∀ i : ι, S.restrictOfLE (le_iSup V i) = sf' i := fun i ↦ by
    ext ⟨W⟩ s
    constructor
    · intro hs
      refine (sf' i).isSheaf (X := op W) s ?_
      rw [over_sieve_mem_iff]
      intro x hxW
      exact ⟨W.left ⊓ V i, inf_le_left, ⟨hxW, W.hom.le hxW⟩, hs i⟩
    · intro hs j
      have hc : (sf' i).restrictOfLE (inf_le_left : V i ⊓ V j ≤ V i) =
          (sf' j).restrictOfLE (inf_le_right : V i ⊓ V j ≤ V j) := hcompat i j
      have hW_le : W.left ⊓ V j ≤ V i ⊓ V j := inf_le_inf_right (V j) W.hom.le
      have hmem_i :
          res (inf_le_left : W.left ⊓ V j ≤ W.left) s ∈
            ((sf' i).restrictOfLE (inf_le_left : V i ⊓ V j ≤ V i)).toSubmodule.obj
              (op (Over.mk (homOfLE hW_le))) :=
        (sf' i).toSubmodule.map
          (Over.homMk (homOfLE (inf_le_left : W.left ⊓ V j ≤ W.left))
            (Subsingleton.elim _ _) :
            Over.mk (homOfLE (hW_le.trans inf_le_left)) ⟶ W).op hs
      rw [hc] at hmem_i
      exact hmem_i
  exact ⟨S, hglue, fun S' hS' ↦
    submodulePresheaf_eq_of_iSup_eq V (le_iSup V) rfl fun i ↦ (hS' i).trans (hglue i).symm⟩

/-- Bundled sheaf of submodules of `F : SheafOfModules.{u} R`. -/
def submoduleSheaf (F : SheafOfModules.{u} R) :
    Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ⟨submodulePresheaf F, isSheaf_submodulePresheaf F⟩

@[simp, grind =]
theorem submoduleSheaf_obj (F : SheafOfModules.{u} R) :
    (submoduleSheaf F).obj = submodulePresheaf F := rfl

/-- Canonical equivalence between global sections `(submodulePresheaf F).obj (op ⊤)` and
`F.Submodule`. -/
def submoduleTopEquiv (F : SheafOfModules.{u} R) :
    (submodulePresheaf F).obj (op ⊤) ≃ F.Submodule :=
  Submodule.toGlobal

@[simp, grind =]
theorem submoduleTopEquiv_apply (F : SheafOfModules.{u} R) (S : (F.over ⊤).Submodule) :
    dsimp% submoduleTopEquiv F S = Submodule.toGlobal S := rfl

@[simp, grind =]
theorem submoduleTopEquiv_symm_apply (F : SheafOfModules.{u} R) (S : F.Submodule) :
    dsimp% (submoduleTopEquiv F).symm S = S.over ⊤ := rfl

end SubmoduleSheaf

/-! ### Free-type and locally-free-type subfunctors and sheafification equivalence -/

section FreeAndLocallyFreeSubfunctors

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}

/-- Subfunctor of `submodulePresheaf F` selecting submodules `S` of `F.over U` that are globally
isomorphic to `free (R := R.over U) κ`. -/
def freeTypeSubfunctor (F : SheafOfModules.{u} R) (κ : Type u) :
    Subfunctor (submodulePresheaf F) where
  obj U := { S : (F.over U.unop).Submodule |
    Nonempty (S.toSheafOfModules ≅ free (R := R.over U.unop) κ) }
  map {_ _} i _ hS := Submodule.restrictOfLE_iso_free (leOfHom i.unop) hS.some

@[simp, grind =]
theorem mem_freeTypeSubfunctor_obj_iff (F : SheafOfModules.{u} R) (κ : Type u)
    {U : (Opens X)ᵒᵖ} {S : (F.over U.unop).Submodule} :
    S ∈ (freeTypeSubfunctor F κ).obj U ↔
      Nonempty (S.toSheafOfModules ≅ free (R := R.over U.unop) κ) := Iff.rfl

/-- Subfunctor of `submodulePresheaf F` selecting submodules `S` of `F.over U` that are locally
free of type `κ`. -/
def locallyFreeTypeSubfunctor (F : SheafOfModules.{u} R) (κ : Type u) :
    Subfunctor (submodulePresheaf F) where
  obj U := { S : (F.over U.unop).Submodule | S.toSheafOfModules.IsLocallyFreeOfType κ }
  map {_ _} i _ hS := Submodule.isLocallyFreeOfType_restrictOfLE hS (leOfHom i.unop)

@[simp, grind =]
theorem mem_locallyFreeTypeSubfunctor_obj_iff (F : SheafOfModules.{u} R) (κ : Type u)
    {U : (Opens X)ᵒᵖ} {S : (F.over U.unop).Submodule} :
    S ∈ (locallyFreeTypeSubfunctor F κ).obj U ↔ S.toSheafOfModules.IsLocallyFreeOfType κ := Iff.rfl

/-- Every free submodule of type `κ` is locally free of type `κ`. -/
theorem freeTypeSubfunctor_le_locallyFreeTypeSubfunctor (F : SheafOfModules.{u} R) (κ : Type u) :
    freeTypeSubfunctor F κ ≤ locallyFreeTypeSubfunctor F κ := fun U _ ⟨e⟩ ↦
  (isLocallyFreeOfType_free (R := R.over U.unop) κ).of_iso e.symm

/-- Grothendieck subfunctor sheafification of `freeTypeSubfunctor F κ` equals
`locallyFreeTypeSubfunctor F κ`. -/
theorem sheafify_freeTypeSubfunctor_eq_locallyFreeTypeSubfunctor
    (F : SheafOfModules.{u} R) (κ : Type u) :
    (freeTypeSubfunctor F κ).sheafify (Opens.grothendieckTopology X) =
      locallyFreeTypeSubfunctor F κ := by
  ext ⟨U⟩ S
  let S' : (F.over U).Submodule := S
  change (freeTypeSubfunctor F κ).sieveOfSection S' ∈ (Opens.grothendieckTopology X) U ↔
    S'.toSheafOfModules.IsLocallyFreeOfType κ
  rw [Submodule.isLocallyFreeOfType_iff_forall_exists_restrictOfLE]
  constructor
  · intro hS x hxU
    obtain ⟨V, hVU, hmem, hxV⟩ := hS x hxU
    exact ⟨V, hVU.le, hxV, hmem⟩
  · intro h x hxU
    obtain ⟨V, hVU, hxV, hfree⟩ := h x hxU
    exact ⟨V, homOfLE hVU, hfree, hxV⟩

/-- The presheaf of free submodules of `F` of type `κ` over open subsets of `X`. -/
def freeTypePresheaf (F : SheafOfModules.{u} R) (κ : Type u) : (Opens X)ᵒᵖ ⥤ Type u :=
  (freeTypeSubfunctor F κ).toFunctor

@[simp, grind =]
theorem freeTypePresheaf_obj (F : SheafOfModules.{u} R) (κ : Type u) (U : (Opens X)ᵒᵖ) :
    (freeTypePresheaf F κ).obj U = (freeTypeSubfunctor F κ).obj U := rfl

@[simp, grind =]
theorem freeTypePresheaf_map_coe (F : SheafOfModules.{u} R) (κ : Type u) {U V : (Opens X)ᵒᵖ}
    (i : U ⟶ V) (S : (freeTypePresheaf F κ).obj U) :
    dsimp% (((freeTypePresheaf F κ).map i S).1 : (F.over V.unop).Submodule) =
      S.1.restrictOfLE (leOfHom i.unop) := rfl

/-- The presheaf `freeTypePresheaf F κ` is separated (a monopresheaf). -/
theorem isSeparated_freeTypePresheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    Presheaf.IsSeparated (Opens.grothendieckTopology X) (freeTypePresheaf F κ) := by
  intro U S hS x y hxy
  have hsep : Presieve.IsSeparated (Opens.grothendieckTopology X) (freeTypePresheaf F κ) :=
    (freeTypeSubfunctor F κ).isSeparated
      ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_submodulePresheaf F)).isSeparated
  exact (hsep S hS).ext fun V f hf ↦ hxy V f hf

/-- Open-cover locality ("monopresheaf" property) for `freeTypePresheaf F κ`. -/
theorem freeTypePresheaf_eq_of_iSup_eq {F : SheafOfModules.{u} R} {κ : Type u} {U : Opens X}
    {S₁ S₂ : (freeTypePresheaf F κ).obj (op U)} {ι : Type*} (V : ι → Opens X)
    (hVU : ∀ i, V i ≤ U) (hcov : (⨆ i, V i) = U)
    (h : ∀ i, (freeTypePresheaf F κ).map (homOfLE (hVU i)).op S₁ =
      (freeTypePresheaf F κ).map (homOfLE (hVU i)).op S₂) :
    S₁ = S₂ :=
  Subtype.ext <| submodulePresheaf_eq_of_iSup_eq V hVU hcov fun i ↦ congrArg Subtype.val (h i)

/-- The complete presheaf of locally free submodules of `F` of type `κ` over open subsets of `X`. -/
def locallyFreeTypePresheaf (F : SheafOfModules.{u} R) (κ : Type u) : (Opens X)ᵒᵖ ⥤ Type u :=
  (locallyFreeTypeSubfunctor F κ).toFunctor

@[simp, grind =]
theorem locallyFreeTypePresheaf_obj (F : SheafOfModules.{u} R) (κ : Type u) (U : (Opens X)ᵒᵖ) :
    (locallyFreeTypePresheaf F κ).obj U = (locallyFreeTypeSubfunctor F κ).obj U := rfl

@[simp, grind =]
theorem locallyFreeTypePresheaf_map_coe (F : SheafOfModules.{u} R) (κ : Type u) {U V : (Opens X)ᵒᵖ}
    (i : U ⟶ V) (S : (locallyFreeTypePresheaf F κ).obj U) :
    dsimp% (((locallyFreeTypePresheaf F κ).map i S).1 : (F.over V.unop).Submodule) =
      S.1.restrictOfLE (leOfHom i.unop) := rfl

/-- The presheaf `locallyFreeTypePresheaf F κ` is a sheaf of types on `X`. -/
theorem isSheaf_locallyFreeTypePresheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (locallyFreeTypePresheaf F κ) := by
  rw [isSheaf_iff_isSheaf_of_type, locallyFreeTypePresheaf,
    ← sheafify_freeTypeSubfunctor_eq_locallyFreeTypeSubfunctor F κ]
  exact (freeTypeSubfunctor F κ).sheafify_isSheaf
    ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_submodulePresheaf F))

/-- Canonical sub-presheaf inclusion `freeTypePresheaf F κ ⟶ locallyFreeTypePresheaf F κ`. -/
def freeTypeToLocallyFreeType (F : SheafOfModules.{u} R) (κ : Type u) :
    freeTypePresheaf F κ ⟶ locallyFreeTypePresheaf F κ :=
  Subfunctor.homOfLe (freeTypeSubfunctor_le_locallyFreeTypeSubfunctor F κ)

@[simp, grind =]
theorem freeTypeToLocallyFreeType_app_coe (F : SheafOfModules.{u} R) (κ : Type u)
    (U : (Opens X)ᵒᵖ) (S : (freeTypePresheaf F κ).obj U) :
    dsimp% ((freeTypeToLocallyFreeType F κ).app U S).1 = S.1 := rfl

instance instMonoFreeTypeToLocallyFreeType (F : SheafOfModules.{u} R) (κ : Type u) :
    Mono (freeTypeToLocallyFreeType F κ) :=
  inferInstanceAs (Mono (Subfunctor.homOfLe (freeTypeSubfunctor_le_locallyFreeTypeSubfunctor F κ)))

instance instIsLocallyInjectiveFreeTypeToLocallyFreeType (F : SheafOfModules.{u} R) (κ : Type u) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (freeTypeToLocallyFreeType F κ) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun U S₁ S₂ h ↦ by
    have hval := congrArg (fun x : (locallyFreeTypePresheaf F κ).obj U ↦ x.1) h
    exact Subtype.ext hval

instance instIsLocallySurjectiveFreeTypeToLocallyFreeType (F : SheafOfModules.{u} R) (κ : Type u) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (freeTypeToLocallyFreeType F κ) where
  imageSieve_mem {U} S := by
    intro x hxU
    obtain ⟨V, hVU, hxV, hfree⟩ :=
      (Submodule.isLocallyFreeOfType_iff_forall_exists_restrictOfLE S.1 κ).mp S.2 x hxU
    exact ⟨V, homOfLE hVU, ⟨⟨S.1.restrictOfLE hVU, hfree⟩, rfl⟩, hxV⟩

/-- The inclusion `freeTypeToLocallyFreeType F κ` belongs to the localization class `W` of morphisms
inverted by sheafification. -/
theorem mem_W_freeTypeToLocallyFreeType (F : SheafOfModules.{u} R) (κ : Type u) :
    (Opens.grothendieckTopology X).W (freeTypeToLocallyFreeType F κ) :=
  (Opens.grothendieckTopology X).W_of_isLocallyBijective (freeTypeToLocallyFreeType F κ)

instance instIsIsoPresheafToSheafMapFreeTypeToLocallyFreeType
    (F : SheafOfModules.{u} R) (κ : Type u) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (Type u)).map
      (freeTypeToLocallyFreeType F κ)) :=
  ((Opens.grothendieckTopology X).W_iff (freeTypeToLocallyFreeType F κ)).mp
    (mem_W_freeTypeToLocallyFreeType F κ)

/-- Gluing of compatible free local submodules in `freeTypePresheaf F κ` into a unique locally free
submodule in `locallyFreeTypePresheaf F κ` over `⨆ i, V i`. -/
theorem existsUnique_locallyFreeType_gluing_of_freeType_compatible
    {F : SheafOfModules.{u} R} {κ : Type u} {ι : Type*} (V : ι → Opens X)
    (E : ∀ i : ι, (freeTypePresheaf F κ).obj (op (V i)))
    (hcompat : TopCat.Presheaf.IsCompatible (freeTypePresheaf F κ) V E) :
    ∃! S : (locallyFreeTypePresheaf F κ).obj (op (⨆ i, V i)),
      ∀ i : ι, (locallyFreeTypePresheaf F κ).map (Opens.leSupr V i).op S =
        (freeTypeToLocallyFreeType F κ).app (op (V i)) (E i) := by
  have hc : TopCat.Presheaf.IsCompatible (locallyFreeTypePresheaf F κ) V
      (fun i ↦ (freeTypeToLocallyFreeType F κ).app (op (V i)) (E i)) := fun i j ↦
    Subtype.ext (congrArg (fun x : (freeTypePresheaf F κ).obj (op (V i ⊓ V j)) ↦ x.1)
      (hcompat i j))
  exact TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types
    (isSheaf_locallyFreeTypePresheaf F κ) _ hc

/-- The sheafification of `freeTypePresheaf F κ` in
`Sheaf (Opens.grothendieckTopology X) (Type u)`. -/
def freeTypeSheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    Sheaf (Opens.grothendieckTopology X) (Type u) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (Type u)).obj (freeTypePresheaf F κ)

@[simp, grind =]
theorem freeTypeSheaf_obj (F : SheafOfModules.{u} R) (κ : Type u) :
    (freeTypeSheaf F κ).obj = sheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ) := rfl

/-- Bundled sheaf of locally free submodules of `F` of type `κ`. -/
def locallyFreeTypeSheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ⟨locallyFreeTypePresheaf F κ, isSheaf_locallyFreeTypePresheaf F κ⟩

@[simp, grind =]
theorem locallyFreeTypeSheaf_obj (F : SheafOfModules.{u} R) (κ : Type u) :
    (locallyFreeTypeSheaf F κ).obj = locallyFreeTypePresheaf F κ := rfl

/-- Canonical sheaf isomorphism identifying the sheafification of `locallyFreeTypePresheaf F κ`
with `freeTypeSheaf F κ`. -/
def locallyFreeTypeSheafifyIsoFreeTypeSheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    (presheafToSheaf (Opens.grothendieckTopology X) (Type u)).obj (locallyFreeTypePresheaf F κ) ≅
      freeTypeSheaf F κ :=
  (asIso ((presheafToSheaf (Opens.grothendieckTopology X) (Type u)).map
    (freeTypeToLocallyFreeType F κ))).symm

@[simp, grind =]
theorem locallyFreeTypeSheafifyIsoFreeTypeSheaf_inv_hom (F : SheafOfModules.{u} R) (κ : Type u) :
    (locallyFreeTypeSheafifyIsoFreeTypeSheaf F κ).inv.hom =
      sheafifyMap (Opens.grothendieckTopology X) (freeTypeToLocallyFreeType F κ) := rfl

/-- Canonical sheaf isomorphism `freeTypeSheaf F κ ≅ locallyFreeTypeSheaf F κ`. -/
def freeTypeSheafIsoLocallyFreeTypeSheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    freeTypeSheaf F κ ≅ locallyFreeTypeSheaf F κ :=
  (locallyFreeTypeSheafifyIsoFreeTypeSheaf F κ).symm ≪≫
    (sheafificationIso (locallyFreeTypeSheaf F κ)).symm

@[reassoc (attr := simp), grind =]
theorem toSheafify_freeTypeSheafIsoLocallyFreeTypeSheaf_hom
    (F : SheafOfModules.{u} R) (κ : Type u) :
    toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ) ≫
      (freeTypeSheafIsoLocallyFreeTypeSheaf F κ).hom.hom =
      freeTypeToLocallyFreeType F κ := by
  let hIso := isoSheafify (Opens.grothendieckTopology X) (isSheaf_locallyFreeTypePresheaf F κ)
  change toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ) ≫
      sheafifyMap (Opens.grothendieckTopology X) (freeTypeToLocallyFreeType F κ) ≫ hIso.inv = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
  exact (congrArg (freeTypeToLocallyFreeType F κ ≫ ·) hIso.hom_inv_id).trans (Category.comp_id _)

@[simp, grind =]
theorem freeTypeSheafIsoLocallyFreeTypeSheaf_hom_app_toSheafify
    (F : SheafOfModules.{u} R) (κ : Type u) (U : (Opens X)ᵒᵖ)
    (S : (freeTypePresheaf F κ).obj U) :
    dsimp% (freeTypeSheafIsoLocallyFreeTypeSheaf F κ).hom.hom.app U
        ((toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ)).app U S) =
      (freeTypeToLocallyFreeType F κ).app U S :=
  congrFun (congrArg (fun η ↦ η.app U) (toSheafify_freeTypeSheafIsoLocallyFreeTypeSheaf_hom F κ)) S

/-- Canonical presheaf isomorphism `(freeTypeSheaf F κ).obj ≅ locallyFreeTypePresheaf F κ`. -/
def freeTypeSheafObjIsoLocallyFreeTypePresheaf (F : SheafOfModules.{u} R) (κ : Type u) :
    (freeTypeSheaf F κ).obj ≅ locallyFreeTypePresheaf F κ :=
  (sheafToPresheaf (Opens.grothendieckTopology X) (Type u)).mapIso
    (freeTypeSheafIsoLocallyFreeTypeSheaf F κ)

@[simp, grind =]
theorem freeTypeSheafObjIsoLocallyFreeTypePresheaf_hom (F : SheafOfModules.{u} R) (κ : Type u) :
    (freeTypeSheafObjIsoLocallyFreeTypePresheaf F κ).hom =
      (freeTypeSheafIsoLocallyFreeTypeSheaf F κ).hom.hom := rfl

@[simp, grind =]
theorem freeTypeSheafObjIsoLocallyFreeTypePresheaf_inv (F : SheafOfModules.{u} R) (κ : Type u) :
    (freeTypeSheafObjIsoLocallyFreeTypePresheaf F κ).inv =
      (freeTypeSheafIsoLocallyFreeTypeSheaf F κ).inv.hom := rfl

/-- Canonical equivalence between global sections `(locallyFreeTypePresheaf F κ).obj (op ⊤)` and
`{S : F.Submodule // S.toSheafOfModules.IsLocallyFreeOfType κ}`. -/
def locallyFreeTypeTopEquiv (F : SheafOfModules.{u} R) (κ : Type u) :
    (locallyFreeTypePresheaf F κ).obj (op ⊤) ≃
      { S : F.Submodule // S.toSheafOfModules.IsLocallyFreeOfType κ } where
  toFun E := ⟨Submodule.toGlobal E.1, by
    have hE : (Submodule.toGlobal E.1).over ⊤ = E.1 := Submodule.toGlobal.left_inv E.1
    rw [← Submodule.isLocallyFreeOfType_over_top_iff, hE]
    exact E.2⟩
  invFun S := ⟨S.1.over ⊤, (Submodule.isLocallyFreeOfType_over_top_iff S.1 κ).mpr S.2⟩
  left_inv E := Subtype.ext (Submodule.toGlobal.left_inv E.1)
  right_inv S := Subtype.ext (Submodule.toGlobal.right_inv S.1)

@[simp, grind =]
theorem locallyFreeTypeTopEquiv_apply_val (F : SheafOfModules.{u} R) (κ : Type u)
    (E : (locallyFreeTypePresheaf F κ).obj (op ⊤)) :
    dsimp% (locallyFreeTypeTopEquiv F κ E).1 = Submodule.toGlobal E.1 := rfl

@[simp, grind =]
theorem locallyFreeTypeTopEquiv_symm_apply_val (F : SheafOfModules.{u} R) (κ : Type u)
    (S : { S : F.Submodule // S.toSheafOfModules.IsLocallyFreeOfType κ }) :
    dsimp% ((locallyFreeTypeTopEquiv F κ).symm S).1 = S.1.over ⊤ := rfl

/-- Canonical global-section bijection between `(freeTypeSheaf F κ).obj.obj (op ⊤)` and locally
free submodules of `F` of type `κ`. -/
def freeTypeSheafGlobalSectionsEquiv (F : SheafOfModules.{u} R) (κ : Type u) :
    (freeTypeSheaf F κ).obj.obj (op ⊤) ≃
      { S : F.Submodule // S.toSheafOfModules.IsLocallyFreeOfType κ } :=
  (((freeTypeSheafObjIsoLocallyFreeTypePresheaf F κ).app (op ⊤)).toEquiv).trans
    (locallyFreeTypeTopEquiv F κ)

@[simp, grind =]
theorem freeTypeSheafGlobalSectionsEquiv_apply_val (F : SheafOfModules.{u} R) (κ : Type u)
    (s : (freeTypeSheaf F κ).obj.obj (op ⊤)) :
    dsimp% (freeTypeSheafGlobalSectionsEquiv F κ s).1 =
      Submodule.toGlobal (((freeTypeSheafIsoLocallyFreeTypeSheaf F κ).hom.hom.app (op ⊤) s).1) :=
  rfl

@[simp, grind =]
theorem freeTypeSheafGlobalSectionsEquiv_symm_apply (F : SheafOfModules.{u} R) (κ : Type u)
    (S : { S : F.Submodule // S.toSheafOfModules.IsLocallyFreeOfType κ }) :
    dsimp% (freeTypeSheafGlobalSectionsEquiv F κ).symm S =
      (freeTypeSheafIsoLocallyFreeTypeSheaf F κ).inv.hom.app (op ⊤)
        ((locallyFreeTypeTopEquiv F κ).symm S) := rfl

@[grind =]
theorem freeTypeSheafGlobalSectionsEquiv_toSheafify_apply_val
    (F : SheafOfModules.{u} R) (κ : Type u) (S : (freeTypePresheaf F κ).obj (op ⊤)) :
    (freeTypeSheafGlobalSectionsEquiv F κ
        ((toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ)).app (op ⊤) S)).1 =
      Submodule.toGlobal S.1 :=
  congrArg (fun E : (locallyFreeTypePresheaf F κ).obj (op ⊤) ↦ Submodule.toGlobal E.1)
    (freeTypeSheafIsoLocallyFreeTypeSheaf_hom_app_toSheafify F κ (op ⊤) S)

/-! ### Sharpness criteria and empty-type / rank-0 completeness -/

/-- The sheafification unit `toSheafify` for `freeTypePresheaf F κ` is an isomorphism iff
`freeTypePresheaf F κ` is already a sheaf. -/
theorem isIso_toSheafify_freeTypePresheaf_iff (F : SheafOfModules.{u} R) (κ : Type u) :
    IsIso (toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ)) ↔
      Presheaf.IsSheaf (Opens.grothendieckTopology X) (freeTypePresheaf F κ) :=
  ⟨fun _ ↦ (Presheaf.isSheaf_of_iso_iff
      (asIso (toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ)))).mpr
      (freeTypeSheaf F κ).property,
    fun h ↦ (isoSheafify (Opens.grothendieckTopology X) h).isIso_hom⟩

/-- If there exists a submodule `S` of `F.over U` that is locally free of type `κ` but not globally
free of type `κ`, then `freeTypePresheaf F κ` is not a sheaf. -/
theorem not_isSheaf_freeTypePresheaf_of_exists_locallyFree_not_free
    {F : SheafOfModules.{u} R} {κ : Type u}
    (h : ∃ (U : Opens X) (S : (F.over U).Submodule),
      S.toSheafOfModules.IsLocallyFreeOfType κ ∧
        ¬ Nonempty (S.toSheafOfModules ≅ free (R := R.over U) κ)) :
    ¬ Presheaf.IsSheaf (Opens.grothendieckTopology X) (freeTypePresheaf F κ) := by
  intro hsheaf
  obtain ⟨U, S, hloc, hnotfree⟩ := h
  have heq : freeTypeSubfunctor F κ = locallyFreeTypeSubfunctor F κ := by
    rw [← sheafify_freeTypeSubfunctor_eq_locallyFreeTypeSubfunctor F κ]
    exact (freeTypeSubfunctor F κ).eq_sheafify
      ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_submodulePresheaf F))
      ((isSheaf_iff_isSheaf_of_type _ _).mp hsheaf)
  have hmem : S ∈ (freeTypeSubfunctor F κ).obj (op U) := by
    rw [heq]; exact hloc
  exact hnotfree hmem

/-- If there exists a locally free submodule of `F.over U` of type `κ` that is not globally free of
type `κ`, then `toSheafify` on `freeTypePresheaf F κ` is not an isomorphism. -/
theorem not_isIso_toSheafify_freeTypePresheaf_of_exists_locallyFree_not_free
    {F : SheafOfModules.{u} R} {κ : Type u}
    (h : ∃ (U : Opens X) (S : (F.over U).Submodule),
      S.toSheafOfModules.IsLocallyFreeOfType κ ∧
        ¬ Nonempty (S.toSheafOfModules ≅ free (R := R.over U) κ)) :
    ¬ IsIso (toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ)) := by
  rw [isIso_toSheafify_freeTypePresheaf_iff]
  exact not_isSheaf_freeTypePresheaf_of_exists_locallyFree_not_free h

/-- Global-submodule non-completeness criterion: if `F` admits a global submodule `S : F.Submodule`
that is locally free of type `κ` but not globally isomorphic to `free R κ`, then
`freeTypePresheaf F κ` is not a sheaf. -/
theorem not_isSheaf_freeTypePresheaf_of_exists_global_locallyFree_not_free
    {F : SheafOfModules.{u} R} {κ : Type u} (S : F.Submodule)
    (hloc : S.toSheafOfModules.IsLocallyFreeOfType κ)
    (hnotfree : ¬ Nonempty (S.toSheafOfModules ≅ free (R := R) κ)) :
    ¬ Presheaf.IsSheaf (Opens.grothendieckTopology X) (freeTypePresheaf F κ) := by
  refine not_isSheaf_freeTypePresheaf_of_exists_locallyFree_not_free
    ⟨⊤, S.over ⊤, (Submodule.isLocallyFreeOfType_over_top_iff S κ).mpr hloc, ?_⟩
  rintro ⟨e⟩
  exact hnotfree ⟨isoOfOverTopIso
    ((S.overIso ⊤).symm ≪≫ e ≪≫ (overFreeIso (R := R) ⊤ κ).symm)⟩

/-- Global-submodule non-completeness criterion for `toSheafify`: if `F` admits a global submodule
`S : F.Submodule` that is locally free of type `κ` but not globally isomorphic to `free R κ`, then
`toSheafify` on `freeTypePresheaf F κ` is not an isomorphism. -/
theorem not_isIso_toSheafify_freeTypePresheaf_of_exists_global_locallyFree_not_free
    {F : SheafOfModules.{u} R} {κ : Type u} (S : F.Submodule)
    (hloc : S.toSheafOfModules.IsLocallyFreeOfType κ)
    (hnotfree : ¬ Nonempty (S.toSheafOfModules ≅ free (R := R) κ)) :
    ¬ IsIso (toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F κ)) := by
  rw [isIso_toSheafify_freeTypePresheaf_iff]
  exact not_isSheaf_freeTypePresheaf_of_exists_global_locallyFree_not_free S hloc hnotfree

/-- For an empty index type `κ`, every locally free submodule of type `κ` is
`(⊥ : (F.over U).Submodule)` and is globally free of type `κ`, so `freeTypePresheaf F κ` is
already a sheaf. -/
theorem isSheaf_freeTypePresheaf_of_isEmpty (F : SheafOfModules.{u} R) (κ : Type u) [IsEmpty κ] :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (freeTypePresheaf F κ) := by
  have heq : freeTypeSubfunctor F κ = locallyFreeTypeSubfunctor F κ := by
    refine le_antisymm (freeTypeSubfunctor_le_locallyFreeTypeSubfunctor F κ) ?_
    intro ⟨U⟩ S hloc
    have hzero : IsZero S.toSheafOfModules := by
      rw [Limits.IsZero.iff_id_eq_zero]
      ext ⟨W⟩ ⟨s, hs⟩
      refine Subtype.ext ?_
      let s₀ : F.val.obj (op W.left) := s
      change s₀ = 0
      have hsheaf : Presieve.IsSheaf (Opens.grothendieckTopology X)
          (F.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
        (isSheaf_iff_isSheaf_of_type _ _).mp
          (GrothendieckTopology.HasSheafCompose.isSheaf _ F.isSheaf)
      let covS : Sieve W.left :=
        { arrows := fun O f ↦ F.val.map f.op s₀ = 0
          downward_closed := fun {O O'} {f} hf g ↦ by
            have h1 : F.val.map (g ≫ f).op s₀ = F.val.map g.op (F.val.map f.op s₀) :=
              PresheafOfModules.map_comp_apply F.val f.op g.op s₀
            exact h1.trans ((congrArg (F.val.map g.op) hf).trans
              (map_zero (F.val.map g.op).hom)) }
      have hcov : covS ∈ (Opens.grothendieckTopology X) W.left := by
        intro x hxW
        obtain ⟨V, hVU, hxV, ⟨eV⟩⟩ :=
          (Submodule.isLocallyFreeOfType_iff_forall_exists_restrictOfLE S κ).mp hloc x
            (W.hom.le hxW)
        have hVzero : IsZero (S.restrictOfLE hVU).toSheafOfModules :=
          (TauCeti.SheafOfModules.isZero_free (S := R.over V) κ).of_iso eV
        have hVbot : S.restrictOfLE hVU = ⊥ := Submodule.eq_bot_of_isZero hVzero
        refine ⟨W.left ⊓ V, homOfLE inf_le_left, ?_, ⟨hxW, hxV⟩⟩
        have hmem : (F.val.map (homOfLE (inf_le_left : W.left ⊓ V ≤ W.left)).op s₀ :
              F.val.obj (op (W.left ⊓ V))) ∈
            (S.restrictOfLE hVU).toSubmodule.obj (op (Over.mk (homOfLE inf_le_right))) :=
          S.toSubmodule.map
            (Over.homMk (homOfLE (inf_le_left : W.left ⊓ V ≤ W.left))
              (Subsingleton.elim _ _) :
              Over.mk (homOfLE (inf_le_left.trans W.hom.le)) ⟶ W).op hs
        rw [hVbot] at hmem
        exact (Submodule.mem_bot_iff (F.over V)).mp hmem
      exact (hsheaf.isSeparated covS hcov).ext fun O f hf ↦
        hf.trans (map_zero (F.val.map f.op).hom).symm
    exact ⟨hzero.iso (TauCeti.SheafOfModules.isZero_free (S := R.over U) κ)⟩
  rw [freeTypePresheaf, heq]
  exact isSheaf_locallyFreeTypePresheaf F κ

/-- For rank `0` (`ULift (Fin 0)`), `freeTypePresheaf F (ULift.{u} (Fin 0))` is always a sheaf. -/
theorem isSheaf_freeTypePresheaf_fin_zero (F : SheafOfModules.{u} R) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (freeTypePresheaf F (ULift.{u} (Fin 0))) :=
  isSheaf_freeTypePresheaf_of_isEmpty F (ULift.{u} (Fin 0))

/-- Over every open `U`, `(freeTypePresheaf F (ULift.{u} (Fin 0))).obj U` has a unique element,
namely `(⊥ : (F.over U.unop).Submodule)`. -/
@[instance_reducible]
def uniqueFreeTypePresheafObjFinZero (F : SheafOfModules.{u} R) (U : (Opens X)ᵒᵖ) :
    Unique ((freeTypePresheaf F (ULift.{u} (Fin 0))).obj U) where
  default := ⟨(⊥ : (F.over U.unop).Submodule),
    ⟨(Submodule.isZero_bot_toSheafOfModules (F.over U.unop)).iso
      (isZero_free_fin_zero (R := R.over U.unop))⟩⟩
  uniq S := Subtype.ext <| Submodule.eq_bot_of_isZero <|
    (isZero_free_fin_zero (R := R.over U.unop)).of_iso S.2.some

/-- For rank `0`, the sheafification unit `toSheafify` on `freeTypePresheaf F (ULift (Fin 0))` is
an isomorphism. -/
theorem isIso_toSheafify_freeTypePresheaf_fin_zero (F : SheafOfModules.{u} R) :
    IsIso (toSheafify (Opens.grothendieckTopology X) (freeTypePresheaf F (ULift.{u} (Fin 0)))) :=
  (isIso_toSheafify_freeTypePresheaf_iff F (ULift.{u} (Fin 0))).mpr
    (isSheaf_freeTypePresheaf_fin_zero F)

end FreeAndLocallyFreeSubfunctors

/-! ### Positive and negative `[Nontrivial]` witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: the top submodule of `(unit C⁰_ℝ).over ⊤` belongs to
`freeTypeSubfunctor (unit C⁰_ℝ) (ULift (Fin 1))`. -/
theorem top_mem_freeTypeSubfunctor_unit_continuousReal_real :
    (⊤ : ((unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).over ⊤).Submodule) ∈
      (freeTypeSubfunctor (unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ)))
        (ULift.{0} (Fin 1))).obj (op ⊤) := by
  let R := TopCat.continuousRealRingSheaf (TopCat.of ℝ)
  let e : PUnit.{1} ≃ ULift.{0} (Fin 1) :=
    ⟨fun _ ↦ ⟨0⟩, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  exact ⟨Submodule.topIso ((unit R).over ⊤) ≪≫
    eqToIso (over_unit (R := R) ⊤) ≪≫
    (TauCeti.SheafOfModules.freePUnitIsoUnit (R.over ⊤)).symm ≪≫
    freeEquivIso e⟩

/-- Negative witness on `ℝ`: the zero submodule `(⊥)` of `(unit C⁰_ℝ).over ⊤` does not belong to
`freeTypeSubfunctor (unit C⁰_ℝ) (ULift (Fin 1))`. -/
theorem bot_notMem_freeTypeSubfunctor_unit_continuousReal_real :
    (⊥ : ((unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).over ⊤).Submodule) ∉
      (freeTypeSubfunctor (unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ)))
        (ULift.{0} (Fin 1))).obj (op ⊤) := by
  rintro ⟨e⟩
  let R := TopCat.continuousRealRingSheaf (TopCat.of ℝ)
  let W : (Over (⊤ : Opens (TopCat.of ℝ)))ᵒᵖ := op (Over.mk (𝟙 ⊤))
  have h0 : Subsingleton (((⊥ : ((unit R).over ⊤).Submodule).toSheafOfModules).val.obj W) :=
    ⟨fun a b ↦ Subtype.ext <| ((Submodule.mem_bot_iff _).mp a.2).trans
      ((Submodule.mem_bot_iff _).mp b.2).symm⟩
  have : Subsingleton ((free (R := R.over ⊤) (ULift.{0} (Fin 1))).val.obj W) :=
    ((evaluation (R.over ⊤) W).mapIso e).toLinearEquiv.toEquiv.subsingleton_congr.mp h0
  have : Nontrivial (R.obj.obj (op ⊤)) :=
    nontrivial_continuousRealRingSheaf_of_mem (x := (0 : ℝ)) trivial
  exact not_subsingleton (Fin 1 → R.obj.obj (op ⊤))
    (freeFinEvalEquiv (R := R.over ⊤) 1 W).toEquiv.symm.subsingleton

/-- Distinctness witness on `ℝ`: `⊥ ≠ ⊤` as submodules of `(unit C⁰_ℝ).over ⊤`. -/
theorem bot_ne_top_submodule_unit_continuousReal_real :
    (⊥ : ((unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).over ⊤).Submodule) ≠ ⊤ :=
  fun h ↦ bot_notMem_freeTypeSubfunctor_unit_continuousReal_real
    (h ▸ top_mem_freeTypeSubfunctor_unit_continuousReal_real)

/-- Rank-0 witness on `ℝ`: the zero submodule `⊥` of `(unit C⁰_ℝ).over ⊤` belongs to
`freeTypeSubfunctor (unit C⁰_ℝ) (ULift (Fin 0))`. -/
theorem bot_mem_freeTypeSubfunctor_zero_unit_continuousReal_real :
    (⊥ : ((unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).over ⊤).Submodule) ∈
      (freeTypeSubfunctor (unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ)))
        (ULift.{0} (Fin 0))).obj (op ⊤) :=
  ⟨(Submodule.isZero_bot_toSheafOfModules _).iso (isZero_free_fin_zero)⟩

/-- Bundled non-vacuity and non-tautology witness for `freeTypeSubfunctor` on `ℝ`. -/
theorem exists_nontrivial_freeTypeSubfunctor_and_not :
    Nontrivial ((TopCat.continuousRealRingSheaf (TopCat.of ℝ)).obj.obj (op ⊤)) ∧
    (∃ S : ((unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).over ⊤).Submodule,
      S ∈ (freeTypeSubfunctor (unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ)))
        (ULift.{0} (Fin 1))).obj (op ⊤)) ∧
    (∃ S : ((unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ))).over ⊤).Submodule,
      S ∉ (freeTypeSubfunctor (unit (TopCat.continuousRealRingSheaf (TopCat.of ℝ)))
        (ULift.{0} (Fin 1))).obj (op ⊤)) :=
  ⟨nontrivial_continuousRealRingSheaf_of_mem (x := (0 : ℝ)) trivial,
    ⟨⊤, top_mem_freeTypeSubfunctor_unit_continuousReal_real⟩,
    ⟨⊥, bot_notMem_freeTypeSubfunctor_unit_continuousReal_real⟩⟩

end Witnesses

end

end SheafOfModules
