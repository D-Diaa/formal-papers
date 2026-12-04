module

public import PaperLib.AlgebraicTopology.PersistentHomology.ElderRule
public import PaperLib.CategoryTheory.Exact.GrothendieckGroup.Devissage

import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# Categorical Filtration Bridge for Finite Submodule Filtrations

This module bridges the concrete linear-algebraic theory of finite exhaustive submodule filtrations
`Submodule.FiniteFiltration` (`PaperLib.AlgebraicTopology.PersistentHomology.ElderRule`) with
Mathlib's functorial monomorphism-diagram filtrations `CategoryTheory.Filtration` and abelian
dévissage filtrations `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration`
(`PaperLib.CategoryTheory.Exact.GrothendieckGroup.Devissage`) in the abelian category
`ModuleCat R`.

For any ring $R$, $R$-module $M$, and $m \in \mathbb{N}$:
- `Submodule.FiniteFiltration.toCategoryFiltration` embeds a submodule filtration $F$ into
  `CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1))` via the canonical subtype
  monomorphisms $F(k) \hookrightarrow M$, with initial zero object and terminal isomorphism.
- `Submodule.FiniteFiltration.ofCategoryFiltration` extracts a submodule filtration
  $k \mapsto \mathrm{range}(G.\iota_k)$ from any exhaustive `CategoryTheory.Filtration` $G$ on
  `ModuleCat.of R M`, satisfies `ofCategoryFiltration_toCategoryFiltration`, and lifts to a
  canonical filtered-object isomorphism `filteredObjectIsoOfCategoryFiltration` inducing step
  cokernel isomorphisms `cokernelOfCategoryFiltrationIso`.
- `Submodule.FiniteFiltration.stepQuotientShortComplex` packages the step short exact sequence
  $0 \to F(i) \to F(i + 1) \to F(i + 1) / F(i) \to 0$ (verified via
  `Submodule.shortExact_quotientShortComplex`), identifying each categorical step cokernel with the
  concrete submodule quotient `F(i + 1) ⧸ (F i).comap (F i.succ).subtype`
  (`cokernelToCategoryFiltrationIso`).
- `Submodule.FiniteFiltration.toObjectPropertyFiniteFiltration` and the exact `iff` theorems
  `CategoryTheory.ObjectProperty.hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration_iso`
  and `CategoryTheory.ObjectProperty.hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration`
  characterize abelian dévissage filtrability in `ModuleCat R` via concrete finite submodule
  filtrations.
- On the two-dimensional rational plane `Fin 2 → ℚ`, `Submodule.ratPlaneObjectPropertyFiltration`
  and `Submodule.exists_nontrivial_submoduleFiltration_bridge_witness` exhibit a concrete
  `[Nontrivial]` length-$2$ filtration witness for $1$-dimensional step quotients that does not
  itself have dimension $1$.

## Main declarations

- `Submodule.FiniteFiltration.toCategoryFiltration`,
  `Submodule.FiniteFiltration.toCategoryFiltration_obj`,
  `Submodule.FiniteFiltration.toCategoryFiltration_ι_app`,
  `Submodule.FiniteFiltration.toCategoryFiltration_diagram_map`,
  `Submodule.FiniteFiltration.isZero_toCategoryFiltration_obj_zero`,
  `Submodule.FiniteFiltration.isIso_toCategoryFiltration_ι_last`
- `Submodule.FiniteFiltration.ofCategoryFiltration`,
  `Submodule.FiniteFiltration.ofCategoryFiltration_apply`,
  `Submodule.FiniteFiltration.ofCategoryFiltration_toCategoryFiltration`,
  `Submodule.FiniteFiltration.filteredObjectIsoOfCategoryFiltration`,
  `Submodule.FiniteFiltration.filteredObjectIsoOfCategoryFiltration_hom_hom`,
  `Submodule.FiniteFiltration.filteredObjectIsoOfCategoryFiltration_inv_hom`,
  `Submodule.FiniteFiltration.cokernelOfCategoryFiltrationIso`
- `Submodule.FiniteFiltration.stepQuotientShortComplex`,
  `Submodule.FiniteFiltration.stepQuotientShortComplex_shortExact`,
  `Submodule.FiniteFiltration.cokernelToCategoryFiltrationIso`,
  `Submodule.FiniteFiltration.cokernel_π_cokernelToCategoryFiltrationIso_hom`,
  `Submodule.FiniteFiltration.finrank_stepQuotient_eq_stepMultiplicity`
- `Submodule.FiniteFiltration.toObjectPropertyFiniteFiltration`,
  `Submodule.FiniteFiltration.length_toObjectPropertyFiniteFiltration`,
  `Submodule.FiniteFiltration.hasFiniteFiltration`
- `CategoryTheory.ObjectProperty.hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration_iso`,
  `CategoryTheory.ObjectProperty.hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration`
- `Submodule.ratPlaneStepQuotient_finrank`, `Submodule.ratPlaneObjectPropertyFiltration`,
  `Submodule.length_ratPlaneObjectPropertyFiltration`,
  `Submodule.exists_nontrivial_submoduleFiltration_bridge_witness`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Submodule

namespace FiniteFiltration

section Ring

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {m : ℕ}

/-! ### Functorial `CategoryTheory.Filtration` representation -/

/-- The functorial monomorphism-diagram filtration in `ModuleCat.{v} R` associated to a finite
exhaustive submodule filtration $F$ on $M$, sending $k$ to the subtype inclusion
$F(k) \hookrightarrow M$. -/
def toCategoryFiltration (F : Submodule.FiniteFiltration R M m) :
    CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)) where
  toMonoOver :=
    { obj := fun k ↦
        have : Mono (ModuleCat.ofHom (F k).subtype) :=
          (ModuleCat.mono_iff_injective _).mpr (F k).injective_subtype
        MonoOver.mk (ModuleCat.ofHom (F k).subtype)
      map := fun {k l} h ↦
        MonoOver.homMk
          (ModuleCat.ofHom (Submodule.inclusion (F.mono (leOfHom h))))
          (by ext x; rfl)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Object at stage $k$ of `F.toCategoryFiltration` is `ModuleCat.of R (F k)`. -/
@[grind =]
theorem toCategoryFiltration_obj (F : Submodule.FiniteFiltration R M m) (k : Fin (m + 1)) :
    F.toCategoryFiltration.obj k = ModuleCat.of R (F k) := rfl

/-- Inclusion leg at stage $k$ of `F.toCategoryFiltration` is `(F k).subtype`. -/
@[grind =]
theorem toCategoryFiltration_ι_app (F : Submodule.FiniteFiltration R M m) (k : Fin (m + 1)) :
    F.toCategoryFiltration.ι.app k = ModuleCat.ofHom (F k).subtype := rfl

/-- Transition morphism of `F.toCategoryFiltration` along `h : k ⟶ l`. -/
@[grind =]
theorem toCategoryFiltration_diagram_map (F : Submodule.FiniteFiltration R M m)
    {k l : Fin (m + 1)} (h : k ⟶ l) :
    F.toCategoryFiltration.diagram.map h =
      ModuleCat.ofHom (Submodule.inclusion (F.mono (leOfHom h))) := rfl

/-- The initial term `F.toCategoryFiltration.obj 0` is a zero object in `ModuleCat.{v} R`. -/
theorem isZero_toCategoryFiltration_obj_zero (F : Submodule.FiniteFiltration R M m) :
    IsZero (F.toCategoryFiltration.obj 0) := by
  rw [IsZero.iff_id_eq_zero]
  ext ⟨x, hx⟩
  rw [F.apply_zero, Submodule.mem_bot] at hx
  exact Subtype.ext hx

/-- The terminal inclusion `F.toCategoryFiltration.ι.app (Fin.last m)` is an isomorphism in
`ModuleCat.{v} R`. -/
theorem isIso_toCategoryFiltration_ι_last (F : Submodule.FiniteFiltration R M m) :
    IsIso (F.toCategoryFiltration.ι.app (Fin.last m)) := by
  let e : ModuleCat.of R (F (Fin.last m)) ≅ ModuleCat.of R M :=
    (LinearEquiv.ofTop (F (Fin.last m)) F.apply_last).toModuleIso
  exact inferInstanceAs (IsIso e.hom)

/-! ### Extraction of a submodule filtration from a `CategoryTheory.Filtration` -/

/-- Extract a finite exhaustive submodule filtration on $M$ from a functorial filtration
`G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1))` with initial zero
object and terminal isomorphism, sending $k$ to $\mathrm{range}(G.\iota_k)$. -/
def ofCategoryFiltration {m : ℕ}
    (G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m))) :
    Submodule.FiniteFiltration R M m where
  toOrderHom :=
    { toFun := fun k ↦ LinearMap.range (G.ι.app k).hom
      monotone' := fun k l hkl ↦ by
        have hnat : G.diagram.map (homOfLE hkl) ≫ G.ι.app l = G.ι.app k := by
          simpa using G.ι.naturality (homOfLE hkl)
        rintro _ ⟨y, rfl⟩
        exact ⟨G.diagram.map (homOfLE hkl) y,
          congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hnat)) y⟩ }
  bot_eq := by
    change LinearMap.range (G.ι.app 0).hom = ⊥
    rw [eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y = 0 := by
      have hid : 𝟙 (G.obj 0) = 0 := h0.eq_of_src _ _
      simpa using congrFun (congrArg DFunLike.coe (congrArg ModuleCat.Hom.hom hid)) y
    simp [hy]
  top_eq := by
    change LinearMap.range (G.ι.app (Fin.last m)).hom = ⊤
    exact ModuleCat.range_eq_top_of_epi (G.ι.app (Fin.last m))

/-- Evaluation of `ofCategoryFiltration G h0 hm` at stage $k$ as `LinearMap.range (G.ι.app k).hom`.
-/
@[simp, grind =]
theorem ofCategoryFiltration_apply {m : ℕ}
    (G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m))) (k : Fin (m + 1)) :
    ofCategoryFiltration G h0 hm k = LinearMap.range (G.ι.app k).hom := rfl

/-- Extracting the submodule filtration from `F.toCategoryFiltration` recovers `F`. -/
@[simp, grind =]
theorem ofCategoryFiltration_toCategoryFiltration (F : Submodule.FiniteFiltration R M m) :
    ofCategoryFiltration F.toCategoryFiltration
      F.isZero_toCategoryFiltration_obj_zero
      F.isIso_toCategoryFiltration_ι_last = F :=
  FiniteFiltration.ext (OrderHom.ext _ _ (funext fun k ↦ Submodule.range_subtype (F k)))

/-- Canonical isomorphism in `FilteredObject (ModuleCat.{v} R) (Fin (m + 1))` over
`𝟙 (ModuleCat.of R M)` identifying the filtration induced by `ofCategoryFiltration G h0 hm` with
`G`. -/
noncomputable def filteredObjectIsoOfCategoryFiltration {m : ℕ}
    (G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m))) :
    (⟨ModuleCat.of R M, (ofCategoryFiltration G h0 hm).toCategoryFiltration⟩ :
      FilteredObject (ModuleCat.{v} R) (Fin (m + 1))) ≅
      ⟨ModuleCat.of R M, G⟩ :=
  FilteredObject.isoMk (Iso.refl (ModuleCat.of R M))
    (fun k ↦
      (LinearEquiv.ofInjective (G.ι.app k).hom
        ((ModuleCat.mono_iff_injective (G.ι.app k)).mp inferInstance)).symm.toModuleIso)
    (fun k ↦ by
      ext x
      exact congrArg Subtype.val
        ((LinearEquiv.ofInjective (G.ι.app k).hom
          ((ModuleCat.mono_iff_injective (G.ι.app k)).mp inferInstance)).apply_symm_apply x))

/-- Forward underlying morphism of `filteredObjectIsoOfCategoryFiltration` is the identity. -/
@[simp, grind =]
theorem filteredObjectIsoOfCategoryFiltration_hom_hom {m : ℕ}
    (G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m))) :
    (filteredObjectIsoOfCategoryFiltration G h0 hm).hom.hom = 𝟙 (ModuleCat.of R M) := rfl

/-- Inverse underlying morphism of `filteredObjectIsoOfCategoryFiltration` is the identity. -/
@[simp, grind =]
theorem filteredObjectIsoOfCategoryFiltration_inv_hom {m : ℕ}
    (G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m))) :
    (filteredObjectIsoOfCategoryFiltration G h0 hm).inv.hom = 𝟙 (ModuleCat.of R M) := rfl

/-- Step-cokernel isomorphism induced by `filteredObjectIsoOfCategoryFiltration` comparing each step
cokernel of `(ofCategoryFiltration G h0 hm).toCategoryFiltration` with that of `G`. -/
noncomputable def cokernelOfCategoryFiltrationIso {m : ℕ}
    (G : CategoryTheory.Filtration (ModuleCat.of R M) (Fin (m + 1)))
    (h0 : IsZero (G.obj 0))
    (hm : IsIso (G.ι.app (Fin.last m))) (i : Fin m) :
    cokernel ((ofCategoryFiltration G h0 hm).toCategoryFiltration.diagram.map
      (homOfLE i.castSucc_le_succ)) ≅
      cokernel (G.diagram.map (homOfLE i.castSucc_le_succ)) :=
  let e := filteredObjectIsoOfCategoryFiltration G h0 hm
  let levelIso (k : Fin (m + 1)) :
      (ofCategoryFiltration G h0 hm).toCategoryFiltration.obj k ≅ G.obj k :=
    { hom := e.hom.natTrans.app k
      inv := e.inv.natTrans.app k
      hom_inv_id := congrArg (fun f ↦ f.natTrans.app k) e.hom_inv_id
      inv_hom_id := congrArg (fun f ↦ f.natTrans.app k) e.inv_hom_id }
  cokernel.mapIso _ _ (levelIso i.castSucc) (levelIso i.succ)
    (e.hom.natTrans.naturality (homOfLE i.castSucc_le_succ))

/-! ### Step quotient short exact sequences and cokernel identification -/

/-- The canonical step short complex
$F(i) \hookrightarrow F(i + 1) \twoheadrightarrow F(i + 1) / F(i)$ in `ModuleCat.{v} R`. -/
@[simps -isSimp]
def stepQuotientShortComplex (F : Submodule.FiniteFiltration R M m) (i : Fin m) :
    ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (Submodule.inclusion (F.mono i.castSucc_le_succ)))
    (ModuleCat.ofHom ((F i.castSucc).comap (F i.succ).subtype).mkQ)
    (by
      ext ⟨x, hx⟩
      change ((F i.castSucc).comap (F i.succ).subtype).mkQ
        ⟨x, F.mono i.castSucc_le_succ hx⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx)

/-- The canonical step short complex `F.stepQuotientShortComplex i` is short exact, obtained by
transporting `Submodule.shortExact_quotientShortComplex` along the identification of $F(i)$ with
its preimage inside $F(i + 1)$. -/
theorem stepQuotientShortComplex_shortExact (F : Submodule.FiniteFiltration R M m) (i : Fin m) :
    (F.stepQuotientShortComplex i).ShortExact := by
  let U : Submodule R (F i.succ) := (F i.castSucc).comap (F i.succ).subtype
  let e₁ : F i.castSucc ≃ₗ[R] U :=
    { toFun := fun x ↦ ⟨⟨x.1, F.mono i.castSucc_le_succ x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : U.quotientShortComplex ≅ F.stepQuotientShortComplex i :=
    ShortComplex.isoMk e₁.symm.toModuleIso (Iso.refl _) (Iso.refl _)
      (by ext ⟨⟨x, _⟩, _⟩; rfl) (by ext x; rfl)
  exact ShortComplex.shortExact_of_iso iso (Submodule.shortExact_quotientShortComplex U)

/-- Canonical isomorphism identifying the categorical step cokernel of `F.toCategoryFiltration` at
step $i$ with the concrete submodule quotient $F(i + 1) / F(i)$. -/
noncomputable def cokernelToCategoryFiltrationIso (F : Submodule.FiniteFiltration R M m)
    (i : Fin m) :
    cokernel (F.toCategoryFiltration.diagram.map (homOfLE i.castSucc_le_succ)) ≅
      ModuleCat.of R ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype) :=
  IsColimit.coconePointUniqueUpToIso
    (cokernelIsCokernel (F.toCategoryFiltration.diagram.map (homOfLE i.castSucc_le_succ)))
    (F.stepQuotientShortComplex_shortExact i).gIsCokernel

/-- The cokernel isomorphism `cokernelToCategoryFiltrationIso` intertwines `cokernel.π` with the
canonical quotient projection `mkQ`. -/
@[reassoc]
theorem cokernel_π_cokernelToCategoryFiltrationIso_hom (F : Submodule.FiniteFiltration R M m)
    (i : Fin m) :
    cokernel.π (F.toCategoryFiltration.diagram.map (homOfLE i.castSucc_le_succ)) ≫
      (F.cokernelToCategoryFiltrationIso i).hom =
      ModuleCat.ofHom ((F i.castSucc).comap (F i.succ).subtype).mkQ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (F.toCategoryFiltration.diagram.map (homOfLE i.castSucc_le_succ)))
    (F.stepQuotientShortComplex_shortExact i).gIsCokernel WalkingParallelPair.one

/-! ### Bridge to abelian dévissage `PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration` -/

/-- Build an abelian dévissage filtration
`PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration P (ModuleCat.of R M)` of length $m$
directly from a concrete `Submodule.FiniteFiltration R M m` whose step quotients satisfy `P`,
without requiring `P` to be closed under isomorphisms. -/
noncomputable def toObjectPropertyFiniteFiltration (F : Submodule.FiniteFiltration R M m)
    {P : ObjectProperty (ModuleCat.{v} R)}
    (hP : ∀ i : Fin m,
      P (ModuleCat.of R ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype))) :
    PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration P (ModuleCat.of R M) :=
  PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.ofFiltrationOfExistsIso
    F.toCategoryFiltration
    F.isZero_toCategoryFiltration_obj_zero
    F.isIso_toCategoryFiltration_ι_last
    (fun i ↦ ⟨_, hP i, ⟨F.cokernelToCategoryFiltrationIso i⟩⟩)

/-- Length of `F.toObjectPropertyFiniteFiltration hP` equals `m`. -/
@[simp, grind =]
lemma length_toObjectPropertyFiniteFiltration (F : Submodule.FiniteFiltration R M m)
    {P : ObjectProperty (ModuleCat.{v} R)}
    (hP : ∀ i : Fin m,
      P (ModuleCat.of R ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype))) :
    (F.toObjectPropertyFiniteFiltration hP).length = m :=
  PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration.length_ofFiltrationOfExistsIso _ _ _ _

/-- A concrete submodule filtration whose step quotients satisfy `P` witnesses
`PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration P (ModuleCat.of R M)`. -/
theorem hasFiniteFiltration (F : Submodule.FiniteFiltration R M m)
    {P : ObjectProperty (ModuleCat.{v} R)}
    (hP : ∀ i : Fin m,
      P (ModuleCat.of R ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype))) :
    PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration P (ModuleCat.of R M) :=
  (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff P (ModuleCat.of R M)).mpr
    ⟨F.toObjectPropertyFiniteFiltration hP⟩

end Ring

section DivisionRing

/-- Over a finite-dimensional vector space over a division ring, the dimension of the step quotient
$F(i + 1) / F(i)$ equals `F.stepMultiplicity i`. -/
theorem finrank_stepQuotient_eq_stepMultiplicity {K : Type u} [DivisionRing K]
    {Z : Type v} [AddCommGroup Z] [Module K Z] [Module.Finite K Z] {m : ℕ}
    (F : Submodule.FiniteFiltration K Z m) (i : Fin m) :
    Module.finrank K
      ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype) = F.stepMultiplicity i := by
  let U : Submodule K (F i.succ) := (F i.castSucc).comap (F i.succ).subtype
  have hadd : Module.finrank K ((F i.succ) ⧸ U) + Module.finrank K U =
      Module.finrank K (F i.succ) :=
    Submodule.finrank_quotient_add_finrank U
  let e : F i.castSucc ≃ₗ[K] U :=
    { toFun := fun x ↦ ⟨⟨x.1, F.mono i.castSucc_le_succ x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hU : Module.finrank K U = Module.finrank K (F i.castSucc) := e.symm.finrank_eq
  rw [hU] at hadd
  dsimp only [U] at hadd
  rw [FiniteFiltration.stepMultiplicity_def]
  omega

end DivisionRing

end FiniteFiltration

end Submodule

namespace CategoryTheory.ObjectProperty

section ModuleCatBridge

variable {R : Type u} [Ring R]

/-- **Submodule filtration characterization of `hasFiniteFiltration` in `ModuleCat.{v} R`
(general `P`).** For any object property `P` on `ModuleCat.{v} R` (without assuming closure under
isomorphisms), `ModuleCat.of R M` admits a finite `P`-filtration if and only if $M$ admits a finite
exhaustive submodule filtration $F$ whose step quotients $F(i + 1) / F(i)$ are each isomorphic to
an object satisfying `P`. -/
theorem hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration_iso
    (P : ObjectProperty (ModuleCat.{v} R)) (M : Type v) [AddCommGroup M] [Module R M] :
    PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration P (ModuleCat.of R M) ↔
      ∃ (m : ℕ) (F : Submodule.FiniteFiltration R M m),
        ∀ i : Fin m, ∃ Q : ModuleCat.{v} R, P Q ∧
          Nonempty (ModuleCat.of R ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype) ≅ Q) := by
  rw [PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration_iff_exists_filtration_iso]
  constructor
  · rintro ⟨m, G, h0, hm, hstep⟩
    refine ⟨m, Submodule.FiniteFiltration.ofCategoryFiltration G h0 hm, fun i ↦ ?_⟩
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := hstep i
    exact ⟨Q, hQ, ⟨((Submodule.FiniteFiltration.cokernelToCategoryFiltrationIso
      (Submodule.FiniteFiltration.ofCategoryFiltration G h0 hm) i).symm.trans
      (Submodule.FiniteFiltration.cokernelOfCategoryFiltrationIso G h0 hm i)).trans eQ⟩⟩
  · rintro ⟨m, F, hstep⟩
    refine ⟨m, F.toCategoryFiltration, F.isZero_toCategoryFiltration_obj_zero,
      F.isIso_toCategoryFiltration_ι_last, fun i ↦ ?_⟩
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := hstep i
    exact ⟨Q, hQ, ⟨(F.cokernelToCategoryFiltrationIso i).trans eQ⟩⟩

/-- **Submodule filtration characterization of `hasFiniteFiltration` in `ModuleCat.{v} R`
(isomorphism-closed `P`).** When `P` is closed under isomorphisms, `ModuleCat.of R M` admits a
finite `P`-filtration if and only if $M$ admits a finite exhaustive submodule filtration $F$ whose
step quotients $F(i + 1) / F(i)$ all satisfy `P`. -/
theorem hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration
    (P : ObjectProperty (ModuleCat.{v} R)) [P.IsClosedUnderIsomorphisms]
    (M : Type v) [AddCommGroup M] [Module R M] :
    PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration P (ModuleCat.of R M) ↔
      ∃ (m : ℕ) (F : Submodule.FiniteFiltration R M m),
        ∀ i : Fin m,
          P (ModuleCat.of R ((F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype)) := by
  rw [hasFiniteFiltration_moduleCat_iff_exists_submoduleFiltration_iso]
  constructor
  · rintro ⟨m, F, hstep⟩
    refine ⟨m, F, fun i ↦ ?_⟩
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := hstep i
    exact P.prop_of_iso eQ.symm hQ
  · rintro ⟨m, F, hstep⟩
    exact ⟨m, F, fun i ↦ ⟨_, hstep i, ⟨Iso.refl _⟩⟩⟩

end ModuleCatBridge

end CategoryTheory.ObjectProperty

namespace Submodule

/-! ### Concrete `[Nontrivial]` rational plane bridge witness -/

section RatPlaneBridgeWitness

/-- Both step quotients of `ratPlaneCoordFiltration` on $\mathrm{Fin}\,2 \to \mathbb{Q}$ are
$1$-dimensional over $\mathbb{Q}$. -/
@[simp]
theorem ratPlaneStepQuotient_finrank (i : Fin 2) :
    Module.finrank ℚ
      ((ratPlaneCoordFiltration i.succ) ⧸
        (ratPlaneCoordFiltration i.castSucc).comap
          (ratPlaneCoordFiltration i.succ).subtype) = 1 := by
  rw [ratPlaneCoordFiltration.finrank_stepQuotient_eq_stepMultiplicity,
    stepMultiplicity_ratPlaneCoordFiltration]

/-- Concrete length-$2$ abelian dévissage filtration on `ModuleCat.of ℚ (Fin 2 → ℚ)` with
$1$-dimensional step quotients, induced by `ratPlaneCoordFiltration`. -/
noncomputable def ratPlaneObjectPropertyFiltration :
    PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration
      (fun V : ModuleCat.{0} ℚ ↦ Module.finrank ℚ V = 1)
      (ModuleCat.of ℚ (Fin 2 → ℚ)) :=
  ratPlaneCoordFiltration.toObjectPropertyFiniteFiltration ratPlaneStepQuotient_finrank

/-- Length of `ratPlaneObjectPropertyFiltration` equals `2`. -/
@[simp, grind =]
lemma length_ratPlaneObjectPropertyFiltration :
    ratPlaneObjectPropertyFiltration.length = 2 :=
  ratPlaneCoordFiltration.length_toObjectPropertyFiniteFiltration ratPlaneStepQuotient_finrank

/-- Non-vacuity and separation witness for the categorical filtration bridge on the `[Nontrivial]`
rational plane `Fin 2 → ℚ`: `ModuleCat.of ℚ (Fin 2 → ℚ)` admits a length-$2$ dévissage filtration
with $1$-dimensional step quotients while not itself having dimension $1$. -/
theorem exists_nontrivial_submoduleFiltration_bridge_witness :
    Nontrivial (Fin 2 → ℚ) ∧
      PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration
        (fun V : ModuleCat.{0} ℚ ↦ Module.finrank ℚ V = 1)
        (ModuleCat.of ℚ (Fin 2 → ℚ)) ∧
      ratPlaneObjectPropertyFiltration.length = 2 ∧
      Module.finrank ℚ (ModuleCat.of ℚ (Fin 2 → ℚ)) ≠ 1 := by
  refine ⟨inferInstance,
    (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff
      (fun V : ModuleCat.{0} ℚ ↦ Module.finrank ℚ V = 1)
      (ModuleCat.of ℚ (Fin 2 → ℚ))).mpr ⟨ratPlaneObjectPropertyFiltration⟩,
    length_ratPlaneObjectPropertyFiltration, ?_⟩
  change Module.finrank ℚ (Fin 2 → ℚ) ≠ 1
  rw [Module.finrank_fin_fun]
  decide

end RatPlaneBridgeWitness

end Submodule
