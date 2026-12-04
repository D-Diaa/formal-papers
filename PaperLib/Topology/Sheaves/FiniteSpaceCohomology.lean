module

public import PaperLib.Topology.Sheaves.FiniteSpacePoset
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Sheafify
public import TauCeti.Topology.Sheaves.Flasque.Resolution

import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Derived-Functor Sheaf Cohomology of the Constant Sheaf on Poset Spaces

This module constructs the standard flasque resolution of the constant sheaf `R` on a partial
order `P` equipped with its upper-set (Alexandrov) topology `TopCat.of (WithUpperSet P)` and
proves that the right derived functors of global sections agree canonically with the explicit
poset cohomology `TopCat.PosetCohomology P R n` from
`PaperLib.Topology.Sheaves.FiniteSpacePoset`.

## Main declarations

- `TopCat.principalOpen`, `TopCat.stalkIsoPrincipalOpen`: minimal open neighborhoods in
  `WithUpperSet P` and the canonical isomorphism between stalks and sections over principal opens.
- `TopCat.standardResolutionSheaf`, `TopCat.isFlasque_standardResolutionSheaf`,
  `TopCat.standardResolutionComplex`, `TopCat.standardResolutionAug`,
  `TopCat.quasiIso_standardResolutionAug`: the flasque standard resolution of the constant sheaf
  `R` on `TopCat.of (WithUpperSet P)`.
- `TopCat.globalSectionsStandardResolutionIso`: canonical isomorphism identifying global sections
  of the standard resolution with `TopCat.posetCochainComplex P R`.
- `TopCat.constantSheafCohomologyIsoPosetCohomology`,
  `TopCat.constantSheafCohomologyEquivPosetCohomology`: canonical isomorphism identifying the
  right derived global sections of the constant sheaf with poset cohomology.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology ZeroObject

universe u

namespace TopCat

section SheafCohomology

/-- The minimal open neighborhood `↑p = {q | p ≤ q}` of `p` in `WithUpperSet P`. -/
@[expose] def principalOpen {P : Type u} [PartialOrder P] (p : P) :
    Opens (TopCat.of (WithUpperSet P)) :=
  ⟨Set.Ici (WithUpperSet.toUpperSet p),
    IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici (WithUpperSet.toUpperSet p))⟩

@[simp]
lemma mem_principalOpen {P : Type u} [PartialOrder P] (p : P) (x : WithUpperSet P) :
    x ∈ principalOpen p ↔ p ≤ WithUpperSet.ofUpperSet x := by
  rfl

lemma self_mem_principalOpen {P : Type u} [PartialOrder P] (x : TopCat.of (WithUpperSet P)) :
    x ∈ principalOpen (WithUpperSet.ofUpperSet (α := P) x) :=
  show WithUpperSet.ofUpperSet (α := P) x ≤
      WithUpperSet.ofUpperSet (α := P) x from le_rfl

lemma principalOpen_le_of_mem {P : Type u} [PartialOrder P] {x : TopCat.of (WithUpperSet P)}
    {U : Opens (TopCat.of (WithUpperSet P))} (hx : x ∈ U) :
    principalOpen (WithUpperSet.ofUpperSet (α := P) x) ≤ U :=
  fun _ hq ↦ (IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen) hq hx

/-- On `WithUpperSet P`, the stalk of any presheaf at `x` is canonically isomorphic to its
sections over the minimal open neighborhood `principalOpen (WithUpperSet.ofUpperSet x)`. -/
noncomputable def stalkIsoPrincipalOpen {C : Type*} [Category.{u} C] [HasColimits C]
    {P : Type u} [PartialOrder P] (F : TopCat.Presheaf C (TopCat.of (WithUpperSet P)))
    (x : TopCat.of (WithUpperSet P)) :
    F.stalk x ≅ F.obj (op (principalOpen (WithUpperSet.ofUpperSet (α := P) x))) :=
  let U₀ : OpenNhds x :=
    ⟨principalOpen (WithUpperSet.ofUpperSet (α := P) x), self_mem_principalOpen x⟩
  let c : Cocone ((OpenNhds.inclusion x).op ⋙ F) :=
    { pt := ((OpenNhds.inclusion x).op ⋙ F).obj (op U₀)
      ι :=
        { app := fun U ↦
            ((OpenNhds.inclusion x).op ⋙ F).map
              (homOfLE (principalOpen_le_of_mem U.unop.2) : U₀ ⟶ U.unop).op
          naturality := fun {_ _} _ ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [← Functor.map_comp]
            rfl } }
  { hom := colimit.desc ((OpenNhds.inclusion x).op ⋙ F) c
    inv := F.germ (principalOpen (WithUpperSet.ofUpperSet (α := P) x)) x
      (self_mem_principalOpen x)
    hom_inv_id := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro U hxU
      let V : OpenNhds x := ⟨U, hxU⟩
      change colimit.ι ((OpenNhds.inclusion x).op ⋙ F) (op V) ≫
          colimit.desc ((OpenNhds.inclusion x).op ⋙ F) c ≫
            colimit.ι ((OpenNhds.inclusion x).op ⋙ F) (op U₀) =
        colimit.ι ((OpenNhds.inclusion x).op ⋙ F) (op V) ≫ 𝟙 _
      rw [colimit.ι_desc_assoc, Category.comp_id]
      exact colimit.w ((OpenNhds.inclusion x).op ⋙ F)
        (homOfLE (principalOpen_le_of_mem hxU) : U₀ ⟶ V).op
    inv_hom_id := (colimit.ι_desc c (op U₀)).trans (F.map_id _) }

@[reassoc]
lemma stalkIsoPrincipalOpen_inv_naturality {C : Type*} [Category.{u} C] [HasColimits C]
    {P : Type u} [PartialOrder P] {F G : TopCat.Presheaf C (TopCat.of (WithUpperSet P))}
    (α : F ⟶ G) (x : TopCat.of (WithUpperSet P)) :
    (stalkIsoPrincipalOpen F x).inv ≫
        (TopCat.Presheaf.stalkFunctor C x).map α =
      α.app (op (principalOpen (WithUpperSet.ofUpperSet (α := P) x))) ≫
        (stalkIsoPrincipalOpen G x).inv :=
  TopCat.Presheaf.stalkFunctor_map_germ
    (principalOpen (WithUpperSet.ofUpperSet (α := P) x)) x (self_mem_principalOpen x) α

/-- A strict `n`-chain in `P` all of whose vertices lie in an open subset `U` of
`WithUpperSet P`. -/
abbrev PosetStrictChainIn {P : Type u} [PartialOrder P]
    (U : Opens (TopCat.of (WithUpperSet P))) (n : ℕ) : Type u :=
  {c : PosetStrictChain P n // ∀ i, WithUpperSet.toUpperSet (c i) ∈ U}

/-- Since an open set `U` in `WithUpperSet P` is an upper set, a strict chain lies in `U` if and
only if its initial vertex `c 0` lies in `U`. -/
lemma mem_posetStrictChainIn_iff_zero {P : Type u} [PartialOrder P]
    {U : Opens (TopCat.of (WithUpperSet P))} {n : ℕ} (c : PosetStrictChain P n) :
    (∀ i, WithUpperSet.toUpperSet (c i) ∈ U) ↔ WithUpperSet.toUpperSet (c 0) ∈ U :=
  ⟨fun h ↦ h 0, fun h0 i ↦
    (IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen)
      (WithUpperSet.toUpperSet_le_iff.mpr (c.monotone (Fin.zero_le i))) h0⟩

/-- The underlying presheaf of `n`-cochains on `TopCat.of (WithUpperSet P)`. -/
@[expose] def standardResolutionPresheaf (P : Type u) [PartialOrder P] (R : Type u) [Ring R]
    (n : ℕ) : TopCat.Presheaf (ModuleCat.{u} R) (TopCat.of (WithUpperSet P)) where
  obj U := ModuleCat.of R (PosetStrictChainIn U.unop n → R)
  map {_ _} i := ModuleCat.ofHom
    { toFun := fun s c ↦ s ⟨c.1, fun k ↦ i.unop.le (c.2 k)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The standard resolution presheaf of `n`-cochains satisfies the sheaf axiom on
`TopCat.of (WithUpperSet P)`. -/
theorem isSheaf_standardResolutionPresheaf (P : Type u) [PartialOrder P] (R : Type u) [Ring R]
    (n : ℕ) : (standardResolutionPresheaf P R n).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  have hex : ∀ c : PosetStrictChainIn (iSup U) n,
      ∃ i : ι, ∀ k, WithUpperSet.toUpperSet (c.1 k) ∈ U i := fun c ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (c.2 0)
    exact ⟨i, (mem_posetStrictChainIn_iff_zero c.1).mpr hi⟩
  refine ⟨fun c ↦ sf (Classical.choose (hex c)) ⟨c.1, Classical.choose_spec (hex c)⟩, ?_, ?_⟩
  · intro j; funext c
    let c' : PosetStrictChainIn (iSup U) n := ⟨c.1, fun k ↦ le_iSup U j (c.2 k)⟩
    exact congrFun (hcomp (Classical.choose (hex c')) j)
      ⟨c.1, fun k ↦ ⟨Classical.choose_spec (hex c') k, c.2 k⟩⟩
  · intro t ht; funext c
    exact congrFun (ht (Classical.choose (hex c))) ⟨c.1, Classical.choose_spec (hex c)⟩

/-- The `n`-th sheaf of the standard resolution of the constant sheaf on
`TopCat.of (WithUpperSet P)`. -/
@[expose] def standardResolutionSheaf (P : Type u) [PartialOrder P] (R : Type u) [Ring R]
    (n : ℕ) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
      (ModuleCat.{u} R) :=
  ⟨standardResolutionPresheaf P R n, isSheaf_standardResolutionPresheaf P R n⟩

/-- Every term `standardResolutionSheaf P R n` is a flasque sheaf. -/
theorem isFlasque_standardResolutionSheaf (P : Type u) [PartialOrder P] (R : Type u) [Ring R]
    (n : ℕ) :
    TopCat.Presheaf.IsFlasque (standardResolutionSheaf P R n).obj where
  epi {_ V} _ := by
    classical
    rw [ModuleCat.epi_iff_surjective]
    intro s
    refine ⟨fun c ↦ if h : ∀ k, WithUpperSet.toUpperSet (c.1 k) ∈ V.unop then s ⟨c.1, h⟩ else 0,
      ?_⟩
    funext c
    exact dite_eq_left_of_eq_true (eq_true c.2)

/-- The coboundary morphism
`standardResolutionSheaf P R n ⟶ standardResolutionSheaf P R (n + 1)`. -/
@[expose] def standardResolutionDiff (P : Type u) [PartialOrder P] (R : Type u) [Ring R] (n : ℕ) :
    standardResolutionSheaf P R n ⟶ standardResolutionSheaf P R (n + 1) :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
      { toFun := fun x c ↦
          ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * x ⟨c.1.face i, fun k ↦ c.2 (i.succAbove k)⟩
        map_add' := fun x y ↦ by funext c; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          funext c
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, (Commute.neg_one_left r).pow_left (i : ℕ), mul_assoc] }
     naturality := fun _ _ _ ↦ rfl }⟩

/-- The standard resolution coboundary differentials square to zero. -/
theorem standardResolutionDiff_comp (P : Type u) [PartialOrder P] (R : Type u) [Ring R] (n : ℕ) :
    standardResolutionDiff P R n ≫ standardResolutionDiff P R (n + 1) = 0 := by
  classical
  apply CategoryTheory.Sheaf.hom_ext
  ext U x; funext c
  let x' : PosetCochain P R n := fun d ↦
    if hd : ∀ k, WithUpperSet.toUpperSet (d k) ∈ U.unop then x ⟨d, hd⟩ else 0
  have hdd := congrFun (congrArg (fun f : _ →ₗ[R] _ ↦ f x')
    (posetCoboundary_comp_posetCoboundary P R n)) c.1
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    posetCoboundary_apply] at hdd
  change (∑ j : Fin (n + 3), (-1 : R) ^ (j : ℕ) *
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) *
        x ⟨(c.1.face j).face i, fun k ↦ c.2 (j.succAbove (i.succAbove k))⟩) = 0
  rw [← hdd]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  have hmem : ∀ k, WithUpperSet.toUpperSet (((c.1.face j).face i) k) ∈ U.unop :=
    fun k ↦ c.2 (j.succAbove (i.succAbove k))
  dsimp only [x']
  split_ifs with h
  · rfl
  · exact absurd hmem h

/-- The standard flasque resolution cochain complex of sheaves of `R`-modules on
`TopCat.of (WithUpperSet P)`. -/
@[expose] def standardResolutionComplex (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
        (ModuleCat.{u} R)) ℕ :=
  CochainComplex.of
    (standardResolutionSheaf P R)
    (standardResolutionDiff P R)
    (standardResolutionDiff_comp P R)

@[simp]
lemma standardResolutionComplex_X (P : Type u) [PartialOrder P] (R : Type u) [Ring R] (n : ℕ) :
    (standardResolutionComplex P R).X n = standardResolutionSheaf P R n := by
  rfl

@[simp]
lemma standardResolutionComplex_d (P : Type u) [PartialOrder P] (R : Type u) [Ring R] (n : ℕ) :
    (standardResolutionComplex P R).d n (n + 1) = standardResolutionDiff P R n := by
  simp [standardResolutionComplex]

private def standardResolutionPresheafAug (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    (Functor.const (Opens (TopCat.of (WithUpperSet P)))ᵒᵖ).obj (ModuleCat.of R R) ⟶
      (standardResolutionSheaf P R 0).obj where
  app _ := ModuleCat.ofHom
    { toFun := fun r _ ↦ r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- Degree-`0` augmentation from the constant sheaf `R` to `standardResolutionSheaf P R 0`. -/
noncomputable def standardResolutionAugZero (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    (CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
      (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⟶ standardResolutionSheaf P R 0 :=
  ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
    (ModuleCat.{u} R)).homEquiv
      ((Functor.const _).obj (ModuleCat.of R R)) (standardResolutionSheaf P R 0)).symm
    (standardResolutionPresheafAug P R)

private lemma toSheafify_comp_standardResolutionAugZero (P : Type u) [PartialOrder P]
    (R : Type u) [Ring R] :
    CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
        ((Functor.const _).obj (ModuleCat.of R R)) ≫
      (standardResolutionAugZero P R).hom = standardResolutionPresheafAug P R :=
  ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
    (ModuleCat.{u} R)).homEquiv
      ((Functor.const _).obj (ModuleCat.of R R)) (standardResolutionSheaf P R 0)).apply_symm_apply _

private lemma standardResolutionAugZero_comp_diff (P : Type u) [PartialOrder P] (R : Type u)
    [Ring R] :
    standardResolutionAugZero P R ≫ (standardResolutionComplex P R).d 0 1 = 0 := by
  let J := Opens.grothendieckTopology (TopCat.of (WithUpperSet P))
  let adj := sheafificationAdjunction J (ModuleCat.{u} R)
  let Fconst := (Functor.const (Opens (TopCat.of (WithUpperSet P)))ᵒᵖ).obj (ModuleCat.of R R)
  let f₀ : (presheafToSheaf J (ModuleCat.{u} R)).obj Fconst ⟶ standardResolutionSheaf P R 0 :=
    standardResolutionAugZero P R
  suffices h : f₀ ≫ standardResolutionDiff P R 0 = 0 by
    rw [standardResolutionComplex_d]
    exact h
  apply (adj.homEquiv Fconst (standardResolutionSheaf P R 1)).injective
  have hL : adj.homEquiv Fconst (standardResolutionSheaf P R 1)
      (f₀ ≫ standardResolutionDiff P R 0) =
      standardResolutionPresheafAug P R ≫ (standardResolutionDiff P R 0).hom := by
    rw [adj.homEquiv_naturality_right]
    change (adj.homEquiv Fconst (standardResolutionSheaf P R 0))
        ((adj.homEquiv Fconst (standardResolutionSheaf P R 0)).symm
          (standardResolutionPresheafAug P R)) ≫ _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hR : adj.homEquiv Fconst (standardResolutionSheaf P R 1)
      (0 : (presheafToSheaf J (ModuleCat.{u} R)).obj Fconst ⟶
        standardResolutionSheaf P R 1) = 0 := by
    change CategoryTheory.toSheafify J Fconst ≫
        (0 : (presheafToSheaf J (ModuleCat.{u} R)).obj Fconst ⟶
          standardResolutionSheaf P R 1).hom = 0
    exact comp_zero
  rw [hL, hR]
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  funext c
  let r' : R := r
  change ∑ i : Fin 2, (-1 : R) ^ (i : ℕ) * r' = 0
  rw [Fin.sum_univ_two]
  simp

/-- The augmentation morphism from the constant sheaf `R` (concentrated in degree `0`) to the
standard flasque resolution `standardResolutionComplex P R`. -/
noncomputable def standardResolutionAug (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    (CochainComplex.single₀ _).obj
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
        (ModuleCat.{u} R)).obj (ModuleCat.of R R)) ⟶ standardResolutionComplex P R :=
  (CochainComplex.fromSingle₀Equiv (standardResolutionComplex P R) _).symm
    ⟨standardResolutionAugZero P R, standardResolutionAugZero_comp_diff P R⟩

private def sectionsPrincipalOpenEquiv {P : Type u} [PartialOrder P] (p : P) (R : Type u)
    [Ring R] (n : ℕ) :
    ((standardResolutionSheaf P R n).obj.obj (op (principalOpen p))) ≃ₗ[R]
      PosetCochain {q : P // p ≤ q} R n where
  toFun s c := s ⟨c.trans (OrderEmbedding.subtype _), fun k ↦ (c k).2⟩
  invFun x c :=
    x (OrderEmbedding.ofStrictMono (fun k ↦ ⟨c.1 k, c.2 k⟩) fun _ _ hij ↦ c.1.strictMono hij)
  left_inv s := by funext c; congr 1
  right_inv x := by funext c; congr 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The principal upper set `{q : P // p ≤ q}` has least element `p`. -/
local instance instOrderBotPrincipalUpset {P : Type u} [PartialOrder P] (p : P) :
    OrderBot {q : P // p ≤ q} where
  bot := ⟨p, le_rfl⟩
  bot_le q := q.2

private lemma sectionsPrincipalOpenEquiv_diff {P : Type u} [PartialOrder P] (p : P) (R : Type u)
    [Ring R] (n : ℕ) (x : (standardResolutionSheaf P R n).obj.obj (op (principalOpen p))) :
    sectionsPrincipalOpenEquiv p R (n + 1)
        ((standardResolutionDiff P R n).hom.app (op (principalOpen p)) x) =
      posetCoboundary {q : P // p ≤ q} R n (sectionsPrincipalOpenEquiv p R n x) := by
  funext c
  rw [posetCoboundary_apply]
  rfl

private noncomputable def stalkConstSheafIso (P : Type u) [PartialOrder P] (R : Type u) [Ring R]
    (x : TopCat.of (WithUpperSet P)) :
    TopCat.Presheaf.stalk
        ((CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
          (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj x ≅
      ModuleCat.of R R :=
  let J := Opens.grothendieckTopology (TopCat.of (WithUpperSet P))
  let Fconst : TopCat.Presheaf (ModuleCat.{u} R) (TopCat.of (WithUpperSet P)) :=
    (Functor.const (Opens (TopCat.of (WithUpperSet P)))ᵒᵖ).obj (ModuleCat.of R R)
  have : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
      (CategoryTheory.toSheafify J Fconst)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
  (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
      (CategoryTheory.toSheafify J Fconst))).symm ≪≫
    stalkIsoPrincipalOpen Fconst x

private lemma stalkConstSheafIso_inv_comp_aug (P : Type u) [PartialOrder P] (R : Type u) [Ring R]
    (x : TopCat.of (WithUpperSet P)) :
    (stalkConstSheafIso P R x).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
          (standardResolutionAugZero P R).hom =
      (standardResolutionPresheafAug P R).app (op (principalOpen (WithUpperSet.ofUpperSet x))) ≫
        (stalkIsoPrincipalOpen (standardResolutionSheaf P R 0).obj x).inv := by
  let X := TopCat.of (WithUpperSet P)
  let J := Opens.grothendieckTopology X
  let Fconst : TopCat.Presheaf (ModuleCat.{u} R) X :=
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R)
  let eF : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj Fconst ≅
      Fconst.obj (op (principalOpen (WithUpperSet.ofUpperSet x))) :=
    stalkIsoPrincipalOpen Fconst x
  let α₀ : CategoryTheory.sheafify J Fconst ⟶ (standardResolutionSheaf P R 0).obj :=
    (standardResolutionAugZero P R).hom
  have hcomp : CategoryTheory.toSheafify J Fconst ≫ α₀ = standardResolutionPresheafAug P R :=
    toSheafify_comp_standardResolutionAugZero P R
  change eF.inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (CategoryTheory.toSheafify J Fconst) ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map α₀ = _
  rw [← Functor.map_comp, hcomp]
  exact stalkIsoPrincipalOpen_inv_naturality (standardResolutionPresheafAug P R) x

private lemma stalk_map_of_app_eq {P : Type u} [PartialOrder P] {R : Type u} [Ring R]
    {F G : TopCat.Presheaf (ModuleCat.{u} R) (TopCat.of (WithUpperSet P))}
    (α : F ⟶ G) (x : TopCat.of (WithUpperSet P))
    (s : F.obj (op (principalOpen (WithUpperSet.ofUpperSet x)))) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map α
        ((stalkIsoPrincipalOpen F x).inv s) =
      (stalkIsoPrincipalOpen G x).inv
        (α.app (op (principalOpen (WithUpperSet.ofUpperSet x))) s) :=
  ConcreteCategory.congr_hom (stalkIsoPrincipalOpen_inv_naturality α x) s

private lemma app_of_stalk_map_eq_zero {P : Type u} [PartialOrder P] {R : Type u} [Ring R]
    {F G : TopCat.Presheaf (ModuleCat.{u} R) (TopCat.of (WithUpperSet P))}
    (α : F ⟶ G) (x : TopCat.of (WithUpperSet P)) (y : F.stalk x)
    (hy : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map α y = 0) :
    α.app (op (principalOpen (WithUpperSet.ofUpperSet x)))
      ((stalkIsoPrincipalOpen F x).hom y) = 0 := by
  have h1 := stalk_map_of_app_eq α x ((stalkIsoPrincipalOpen F x).hom y)
  have hyy : (stalkIsoPrincipalOpen F x).inv ((stalkIsoPrincipalOpen F x).hom y) = y :=
    ConcreteCategory.congr_hom (stalkIsoPrincipalOpen F x).hom_inv_id y
  rw [hyy, hy] at h1
  have h2 := congrArg (stalkIsoPrincipalOpen G x).hom h1.symm
  have hL : (stalkIsoPrincipalOpen G x).hom ((stalkIsoPrincipalOpen G x).inv
      (α.app (op (principalOpen (WithUpperSet.ofUpperSet x)))
        ((stalkIsoPrincipalOpen F x).hom y))) =
      α.app (op (principalOpen (WithUpperSet.ofUpperSet x)))
        ((stalkIsoPrincipalOpen F x).hom y) :=
    ConcreteCategory.congr_hom (stalkIsoPrincipalOpen G x).inv_hom_id _
  rw [hL] at h2
  exact h2.trans (map_zero _)

private lemma mono_standardResolutionAugZero (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    Mono (standardResolutionAugZero P R) := by
  let J := Opens.grothendieckTopology (TopCat.of (WithUpperSet P))
  let F₀ := (CategoryTheory.constantSheaf J (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  have hS : (ShortComplex.mk (0 : (0 : CategoryTheory.Sheaf J (ModuleCat.{u} R)) ⟶ F₀)
      (standardResolutionAugZero P R) (by simp)).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    refine ⟨0, ?_⟩
    rw [map_zero]
    let p : P := WithUpperSet.ofUpperSet x
    let eC := stalkConstSheafIso P R x
    let e0 := stalkIsoPrincipalOpen (standardResolutionSheaf P R 0).obj x
    let y' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj F₀.obj := y
    have hy' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
        (standardResolutionAugZero P R).hom y' = 0 := hy
    set r : R := eC.hom y'
    have hylift : eC.inv r = y' := ConcreteCategory.congr_hom eC.hom_inv_id y'
    have hcomp := ConcreteCategory.congr_hom (stalkConstSheafIso_inv_comp_aug P R x) r
    have h1 : e0.inv ((standardResolutionPresheafAug P R).app (op (principalOpen p)) r) = 0 := by
      have hcomp' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
          (standardResolutionAugZero P R).hom (eC.inv r) =
        e0.inv ((standardResolutionPresheafAug P R).app (op (principalOpen p)) r) := hcomp
      rw [hylift, hy'] at hcomp'
      exact hcomp'.symm
    have h2 : (standardResolutionPresheafAug P R).app (op (principalOpen p)) r = 0 := by
      have h := congrArg e0.hom h1
      have hL : e0.hom (e0.inv ((standardResolutionPresheafAug P R).app (op (principalOpen p)) r)) =
          (standardResolutionPresheafAug P R).app (op (principalOpen p)) r :=
        ConcreteCategory.congr_hom e0.inv_hom_id _
      rw [hL] at h
      exact h.trans (map_zero _)
    let c0 : PosetStrictChainIn (principalOpen p) 0 :=
      ⟨OrderEmbedding.ofStrictMono (fun _ ↦ p) (fun _ _ h ↦ by omega), fun _ ↦ le_rfl⟩
    have hr : r = 0 := congrFun h2 c0
    have hy0 : y' = 0 := by
      rw [← hylift, hr]
      exact map_zero _
    exact hy0.symm
  exact ShortComplex.Exact.mono_g hS (by simp)

private lemma exact_standardResolutionAugZero_diff (P : Type u) [PartialOrder P] (R : Type u)
    [Ring R] :
    (ShortComplex.mk (standardResolutionAugZero P R) ((standardResolutionComplex P R).d 0 1)
      (standardResolutionAugZero_comp_diff P R)).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  let p : P := WithUpperSet.ofUpperSet x
  let eC := stalkConstSheafIso P R x
  let e0 := stalkIsoPrincipalOpen (standardResolutionSheaf P R 0).obj x
  let y' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj
      (standardResolutionSheaf P R 0).obj := y
  let s0 := e0.hom y'
  have hy' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
      (standardResolutionDiff P R 0).hom y' = 0 := by
    have hy0 : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
        ((standardResolutionComplex P R).d 0 1).hom y' = 0 := hy
    have hd : ((standardResolutionComplex P R).d 0 1).hom = (standardResolutionDiff P R 0).hom :=
      congrArg InducedCategory.Hom.hom (standardResolutionComplex_d P R 0)
    rwa [hd] at hy0
  have hd0 : (standardResolutionDiff P R 0).hom.app (op (principalOpen p)) s0 = 0 :=
    app_of_stalk_map_eq_zero (standardResolutionDiff P R 0).hom x y' hy'
  have hd0' : posetCoboundary {q : P // p ≤ q} R 0 (sectionsPrincipalOpenEquiv p R 0 s0) = 0 := by
    rw [← sectionsPrincipalOpenEquiv_diff p R 0 s0, hd0, map_zero]
  obtain ⟨r, hr⟩ :=
    (mem_ker_posetCoboundary_zero_iff_of_orderBot {q : P // p ≤ q} R _).mp
      (LinearMap.mem_ker.mpr hd0')
  refine ⟨eC.inv r, ?_⟩
  have hcomp : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
      (standardResolutionAugZero P R).hom (eC.inv r) =
      e0.inv ((standardResolutionPresheafAug P R).app (op (principalOpen p)) r) :=
    ConcreteCategory.congr_hom (stalkConstSheafIso_inv_comp_aug P R x) r
  have hs0_eq : (standardResolutionPresheafAug P R).app (op (principalOpen p)) r = s0 := by
    apply (sectionsPrincipalOpenEquiv p R 0).injective
    rw [hr]; rfl
  have hs0y : e0.inv s0 = y' := ConcreteCategory.congr_hom e0.hom_inv_id y'
  exact hcomp.trans (by rw [hs0_eq, hs0y])

private lemma exact_standardResolutionComplex_succ (P : Type u) [PartialOrder P] (R : Type u)
    [Ring R] (n : ℕ) :
    ((standardResolutionComplex P R).sc' n (n + 1) (n + 2)).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  let p : P := WithUpperSet.ofUpperSet x
  let en := stalkIsoPrincipalOpen (standardResolutionSheaf P R n).obj x
  let en1 := stalkIsoPrincipalOpen (standardResolutionSheaf P R (n + 1)).obj x
  let y' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj
      (standardResolutionSheaf P R (n + 1)).obj := y
  let s1 := en1.hom y'
  have hy' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
      (standardResolutionDiff P R (n + 1)).hom y' = 0 := by
    have hy0 : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
        ((standardResolutionComplex P R).d (n + 1) (n + 2)).hom y' = 0 := hy
    have hd : ((standardResolutionComplex P R).d (n + 1) (n + 2)).hom =
        (standardResolutionDiff P R (n + 1)).hom :=
      congrArg InducedCategory.Hom.hom (standardResolutionComplex_d P R (n + 1))
    rwa [hd] at hy0
  have hd1 : (standardResolutionDiff P R (n + 1)).hom.app (op (principalOpen p)) s1 = 0 :=
    app_of_stalk_map_eq_zero (standardResolutionDiff P R (n + 1)).hom x y' hy'
  have hd1' : posetCoboundary {q : P // p ≤ q} R (n + 1)
      (sectionsPrincipalOpenEquiv p R (n + 1) s1) = 0 := by
    rw [← sectionsPrincipalOpenEquiv_diff p R (n + 1) s1, hd1, map_zero]
  obtain ⟨z, hz⟩ := posetCoboundary_exact_of_orderBot {q : P // p ≤ q} R n _ hd1'
  let s0 := (sectionsPrincipalOpenEquiv p R n).symm z
  refine ⟨en.inv s0, ?_⟩
  have hds0 : (standardResolutionDiff P R n).hom.app (op (principalOpen p)) s0 = s1 := by
    apply (sectionsPrincipalOpenEquiv p R (n + 1)).injective
    rw [sectionsPrincipalOpenEquiv_diff, LinearEquiv.apply_symm_apply, hz]
  have hs1y : en1.inv s1 = y' := ConcreteCategory.congr_hom en1.hom_inv_id y'
  have hd : ((standardResolutionComplex P R).d n (n + 1)).hom =
      (standardResolutionDiff P R n).hom :=
    congrArg InducedCategory.Hom.hom (standardResolutionComplex_d P R n)
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
      ((standardResolutionComplex P R).d n (n + 1)).hom (en.inv s0) = y'
  rw [hd]
  exact (stalk_map_of_app_eq (standardResolutionDiff P R n).hom x s0).trans
    (by rw [hds0, hs1y])

/-- The standard resolution augmentation `constantSheaf(R)[0] ⟶ standardResolutionComplex P R` is
a quasi-isomorphism. -/
instance quasiIso_standardResolutionAug (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    QuasiIso (standardResolutionAug P R) := by
  let F₀ := (CategoryTheory.constantSheaf
    (Opens.grothendieckTopology (TopCat.of (WithUpperSet P))) (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    let S₁ := ((CochainComplex.single₀ _).obj F₀).sc' 0 0 1
    let S₂ := (standardResolutionComplex P R).sc' 0 0 1
    let φ : S₁ ⟶ S₂ :=
      (HomologicalComplex.shortComplexFunctor' _ (ComplexShape.up ℕ) 0 0 1).map
        (standardResolutionAug P R)
    change ShortComplex.QuasiIso φ
    rw [ShortComplex.quasiIso_iff]
    have hS1f : S₁.f = 0 := ((CochainComplex.single₀ _).obj F₀).shape 0 0 (by simp)
    have hS1g : S₁.g = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 F₀ 1 (by simp)).eq_of_tgt _ 0
    have hS2f : S₂.f = 0 := (standardResolutionComplex P R).shape 0 0 (by simp)
    have hτ2 : φ.τ₂ = standardResolutionAugZero P R :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    have : IsIso S₁.iCycles := S₁.isIso_iCycles hS1g
    have : IsIso S₁.homologyπ := S₁.isIso_homologyπ hS1f
    have : IsIso S₂.homologyπ := S₂.isIso_homologyπ hS2f
    let f₀ : S₁.X₂ ⟶ S₂.X₂ := standardResolutionAugZero P R
    let S0 := ShortComplex.mk (X₁ := S₁.X₂) (X₂ := S₂.X₂) (X₃ := S₂.X₃)
      f₀ S₂.g (standardResolutionAugZero_comp_diff P R)
    have hS0 : S0.Exact := exact_standardResolutionAugZero_diff P R
    have : Mono f₀ := mono_standardResolutionAugZero P R
    have : Mono S0.toCycles := mono_of_mono_fac (h := f₀) S0.toCycles_i
    have : Epi S0.toCycles := hS0.epi_toCycles
    have : IsIso S0.toCycles := isIso_of_mono_of_epi S0.toCycles
    let eCyc : S0.cycles ≅ S₂.cycles :=
      { hom := S₂.liftCycles S0.iCycles S0.iCycles_g
        inv := S0.liftCycles S₂.iCycles S₂.iCycles_g
        hom_inv_id := by
          rw [← cancel_mono S0.iCycles, Category.assoc, S0.liftCycles_i, S₂.liftCycles_i,
            Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono S₂.iCycles, Category.assoc, S₂.liftCycles_i, S0.liftCycles_i,
            Category.id_comp] }
    have hcyc : S₁.iCycles ≫ S0.toCycles ≫ eCyc.hom = ShortComplex.cyclesMap φ := by
      rw [← cancel_mono S₂.iCycles, Category.assoc, Category.assoc]
      dsimp only [eCyc]
      rw [S₂.liftCycles_i, S0.toCycles_i, ShortComplex.cyclesMap_i]
      exact congrArg (S₁.iCycles ≫ ·) hτ2.symm
    have : IsIso eCyc.hom := Iso.isIso_hom eCyc
    have : IsIso (S0.toCycles ≫ eCyc.hom) := IsIso.comp_isIso
    have : IsIso (S₁.iCycles ≫ S0.toCycles ≫ eCyc.hom) := IsIso.comp_isIso
    have : IsIso (ShortComplex.cyclesMap φ) := by rw [← hcyc]; infer_instance
    have : IsIso (S₁.homologyπ ≫ ShortComplex.homologyMap φ) := by
      rw [ShortComplex.homologyπ_naturality φ]; infer_instance
    exact IsIso.of_isIso_comp_left S₁.homologyπ (ShortComplex.homologyMap φ)
  | succ m =>
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let K₀ := (CochainComplex.single₀ _).obj F₀
    have hsrc : IsZero (K₀.homology (m + 1)) :=
      (K₀.sc (m + 1)).isZero_homology_of_isZero_X₂
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 F₀ (m + 1)
          (Nat.succ_ne_zero m))
    have htgt : IsZero ((standardResolutionComplex P R).homology (m + 1)) :=
      IsZero.of_iso
        ((ShortComplex.exact_iff_isZero_homology _).mp (exact_standardResolutionComplex_succ P R m))
        ((standardResolutionComplex P R).homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp))
    exact isIso_of_source_target_iso_zero _ hsrc.isoZero htgt.isoZero

private theorem isFlasque_of_injective_moduleCat_ring {X : TopCat.{u}} {R : Type u} [Ring R]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) [Injective F] :
    TopCat.Presheaf.IsFlasque F.obj where
  epi {U V} i := by
    let J := Opens.grothendieckTopology X
    rw [ModuleCat.epi_iff_surjective]
    intro s
    let pV : TopCat.Presheaf (ModuleCat.{u} R) X := yoneda.obj V.unop ⋙ ModuleCat.free R
    let pU : TopCat.Presheaf (ModuleCat.{u} R) X := yoneda.obj U.unop ⋙ ModuleCat.free R
    let α : pV ⟶ pU := Functor.whiskerRight (yoneda.map i.unop) (ModuleCat.free R)
    have : ∀ W, Mono (α.app W) := fun W ↦ by
      rw [ModuleCat.mono_iff_injective]
      exact Finsupp.mapDomain_injective (f := fun f : W.unop ⟶ V.unop ↦ f ≫ i.unop)
        fun _ _ _ ↦ Subsingleton.elim _ _
    have : Mono α := NatTrans.mono_of_mono_app α
    let jV := (presheafToSheaf J (ModuleCat.{u} R)).obj pV
    let jU := (presheafToSheaf J (ModuleCat.{u} R)).obj pU
    let f : jV ⟶ jU := (presheafToSheaf J (ModuleCat.{u} R)).map α
    have : Mono f := Functor.map_mono (presheafToSheaf J (ModuleCat.{u} R)) α
    let adjW := (ModuleCat.adj R).whiskerRight (Opens X)ᵒᵖ
    let eV : (jV ⟶ F) ≃ F.obj.obj V :=
      ((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv pV F).trans
        ((adjW.homEquiv (yoneda.obj V.unop) F.obj).trans
          (yonedaEquiv (F := F.obj ⋙ CategoryTheory.forget (ModuleCat.{u} R))))
    let eU : (jU ⟶ F) ≃ F.obj.obj U :=
      ((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv pU F).trans
        ((adjW.homEquiv (yoneda.obj U.unop) F.obj).trans
          (yonedaEquiv (F := F.obj ⋙ CategoryTheory.forget (ModuleCat.{u} R))))
    let h : jU ⟶ F := Injective.factorThru (eV.symm s) f
    refine ⟨eU h, ?_⟩
    have hnat : F.obj.map i (eU h) = eV (f ≫ h) := by
      dsimp only [eU, eV, Equiv.trans_apply]
      rw [(sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv_naturality_left α h]
      have h2 :
          (adjW.homEquiv (yoneda.obj V.unop) F.obj)
            (α ≫ ((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv pU F) h) =
          yoneda.map i.unop ≫
            (adjW.homEquiv (yoneda.obj U.unop) F.obj)
              (((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv pU F) h) :=
        adjW.homEquiv_naturality_left (yoneda.map i.unop) _
      rw [h2]
      let β := (adjW.homEquiv (yoneda.obj U.unop) F.obj)
        (((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv pU F) h)
      have hnatβ := ConcreteCategory.congr_hom (β.naturality i) (𝟙 U.unop)
      simpa [yonedaEquiv] using hnatβ.symm
    rw [hnat, Injective.comp_factorThru]
    exact eV.apply_symm_apply s

/-- The global sections functor `Sheaf.Γ` on `TopCat.of (WithUpperSet P)` with values in
`ModuleCat.{u} R` is additive. -/
theorem sheafΓ_additive (P : Type u) [PartialOrder P] (R : Type u) [Ring R] :
    (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
      (ModuleCat.{u} R)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Global sections of `standardResolutionComplex P R` are canonically isomorphic to
`posetCochainComplex P R`. -/
noncomputable def globalSectionsStandardResolutionIso (P : Type u) [PartialOrder P] (R : Type u)
    [Ring R] :
    have := sheafΓ_additive P R
    ((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
      (ModuleCat.{u} R)).mapHomologicalComplex _).obj (standardResolutionComplex P R) ≅
      posetCochainComplex P R := by
  have := sheafΓ_additive P R
  let J := Opens.grothendieckTopology (TopCat.of (WithUpperSet P))
  let eΓ := CategoryTheory.Sheaf.ΓNatIsoSheafSections J (ModuleCat.{u} R) isTerminalTop
  let topIso (n : ℕ) :
      ((sheafSections J (ModuleCat.{u} R)).obj (op ⊤)).obj (standardResolutionSheaf P R n) ≅
        ModuleCat.of R (PosetCochain P R n) :=
    LinearEquiv.toModuleIso
      { toFun := fun x c ↦ x ⟨c, fun _ ↦ Set.mem_univ _⟩
        invFun := fun y c ↦ y c.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eΓ.app (standardResolutionSheaf P R n) ≪≫ topIso n) ?_
  intro n m hnm
  have hm : n + 1 = m := hnm
  subst hm
  change (eΓ.app (standardResolutionSheaf P R n)).hom ≫ (topIso n).hom ≫
      (posetCochainComplex P R).d n (n + 1) =
    (CategoryTheory.Sheaf.Γ J (ModuleCat.{u} R)).map ((standardResolutionComplex P R).d n (n + 1)) ≫
      (eΓ.app (standardResolutionSheaf P R (n + 1))).hom ≫ (topIso (n + 1)).hom
  rw [standardResolutionComplex_d, posetCochainComplex_d]
  have hnatΓ := eΓ.hom.naturality (standardResolutionDiff P R n)
  calc
    (eΓ.app (standardResolutionSheaf P R n)).hom ≫
        (topIso n).hom ≫ ModuleCat.ofHom (posetCoboundary P R n)
      = (eΓ.app (standardResolutionSheaf P R n)).hom ≫
          ((sheafSections J (ModuleCat.{u} R)).obj (op ⊤)).map (standardResolutionDiff P R n) ≫
            (topIso (n + 1)).hom := by
        congr 1
        ext x c
        exact posetCoboundary_apply P R n _ c
    _ = ((CategoryTheory.Sheaf.Γ J (ModuleCat.{u} R)).map (standardResolutionDiff P R n) ≫
          (eΓ.app (standardResolutionSheaf P R (n + 1))).hom) ≫
            (topIso (n + 1)).hom := by
        rw [← Category.assoc]
        exact congrArg (· ≫ (topIso (n + 1)).hom) hnatΓ.symm
    _ = (CategoryTheory.Sheaf.Γ J (ModuleCat.{u} R)).map (standardResolutionDiff P R n) ≫
          (eΓ.app (standardResolutionSheaf P R (n + 1))).hom ≫
            (topIso (n + 1)).hom := Category.assoc _ _ _

/-- **Derived-functor sheaf cohomology of the constant sheaf on a poset equals poset cohomology**:
for any partial order `P`, ring `R`, and degree `n`, the `n`-th right derived functor of global
sections of the constant sheaf `R` on `TopCat.of (WithUpperSet P)` is canonically isomorphic in
`ModuleCat.{u} R` to `(posetCochainComplex P R).homology n`. -/
noncomputable def constantSheafCohomologyIsoPosetCohomology (P : Type u) [PartialOrder P]
    (R : Type u) [Ring R] (n : ℕ) :
    have := sheafΓ_additive P R
    ((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
      (ModuleCat.{u} R)).rightDerived n).obj
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
        (ModuleCat.{u} R)).obj (ModuleCat.of R R)) ≅
      (posetCochainComplex P R).homology n := by
  have := sheafΓ_additive P R
  let X := TopCat.of (WithUpperSet P)
  let J := Opens.grothendieckTopology X
  have : (CategoryTheory.Sheaf.isFlasque X (ModuleCat.{u} R)).IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ CategoryTheory.Sheaf.isFlasque_iff.mpr
      (@TopCat.Presheaf.IsFlasque.of_iso _ _ _ _ _ ((sheafToPresheaf _ _).mapIso e)
        (CategoryTheory.Sheaf.isFlasque_iff.mp h))⟩
  exact Functor.rightDerivedObjIsoOfResolution
      (CategoryTheory.Sheaf.Γ J (ModuleCat.{u} R))
      (CategoryTheory.Sheaf.isFlasque X (ModuleCat.{u} R))
      (fun _ _ ↦ CategoryTheory.Sheaf.isFlasque_iff.mpr (isFlasque_of_injective_moduleCat_ring _))
      (fun S hS h₁ h₂ ↦
        have : TopCat.Presheaf.IsFlasque S.X₁.obj := CategoryTheory.Sheaf.isFlasque_iff.mp h₁
        have : TopCat.Presheaf.IsFlasque S.X₂.obj := CategoryTheory.Sheaf.isFlasque_iff.mp h₂
        CategoryTheory.Sheaf.isFlasque_iff.mpr hS.isFlasque_X₃_of_isFlasque)
      (fun S hS h₁ _ ↦
        have : TopCat.Presheaf.IsFlasque S.X₁.obj := CategoryTheory.Sheaf.isFlasque_iff.mp h₁
        hS.map_Γ_of_isFlasque)
      (standardResolutionAug P R)
      (fun k ↦ CategoryTheory.Sheaf.isFlasque_iff.mpr (isFlasque_standardResolutionSheaf P R k))
      n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (globalSectionsStandardResolutionIso P R)

/-- Linear equivalence version of `constantSheafCohomologyIsoPosetCohomology`, identifying the
`n`-th right derived global sections of the constant sheaf `R` on `TopCat.of (WithUpperSet P)`
with the explicit poset cohomology module `PosetCohomology P R n`. -/
noncomputable def constantSheafCohomologyEquivPosetCohomology (P : Type u) [PartialOrder P]
    (R : Type u) [Ring R] (n : ℕ) :
    have := sheafΓ_additive P R
    (((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
      (ModuleCat.{u} R)).rightDerived n).obj
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of (WithUpperSet P)))
        (ModuleCat.{u} R)).obj (ModuleCat.of R R))) ≃ₗ[R]
      PosetCohomology P R n :=
  have := sheafΓ_additive P R
  (constantSheafCohomologyIsoPosetCohomology P R n ≪≫
    (posetCohomologyIsoHomology P R n).symm).toLinearEquiv

end SheafCohomology

end TopCat
