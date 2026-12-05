module

public import PaperLib.CategoryTheory.Enriched.EnrichedCatLimits
public import TauCeti.Algebra.Homology.LinearHomComplex.Enrichment
public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.DGNerve.Nerve
public import TauCeti.AlgebraicTopology.DGNerve.RightMappingSpace
public import TauCeti.CategoryTheory.DG.HomComplexData

import TauCeti.Data.Fin.Basic

/-!
# Finite Limit Preservation and the Strict Segal Characterization for the Differential Graded Nerve

Building on `TauCeti.AlgebraicTopology.DGNerve` and
`PaperLib.CategoryTheory.Enriched.EnrichedCatLimits`, this module packages the differential
graded nerve as a functor `TauCeti.dgNerveFunctor : TauCeti.DGCat R ⥤ SSet`, proves preservation of
initiality, terminal objects, binary Cartesian products, pullbacks, and all finite limits, proves
naturality and unconditional `0`- and `1`-dimensional bijectivity of `TauCeti.dgNerve.fromNerve`,
and establishes the four-way `TFAE` characterizing strict Segal differential graded nerves.

## Main declarations
- `SSet.IsDiscrete`: discrete simplicial sets, with equivalences to `constHomEquiv` and `toπ₀`.
- `TauCeti.DGCat`, `TauCeti.dgNerveFunctor`: differential graded categories and `DGCat R ⥤ SSet`.
- `TauCeti.dgNerve.nonempty_isInitial_iff_isEmpty`, `TauCeti.dgNerve.isTerminalOfUnique`,
  `TauCeti.dgNerveTerminalIsoUnit`, `TauCeti.dgNerveTerminalIsoStdSimplex₀`: initial and terminal.
- `TauCeti.DGNerve.Simplex.prodEquiv`, `TauCeti.dgNerveProdIso`,
  `TauCeti.dgNerve.isPullback_pullbackVCat`, `TauCeti.instPreservesFiniteLimitsDgNerveFunctor`:
  binary products, pullbacks, and `PreservesFiniteLimits` for `dgNerveFunctor R`.
- `TauCeti.dgNerve.fromNerve_naturality`, `TauCeti.dgNerve.bijective_fromNerve_app_zero`,
  `TauCeti.dgNerve.bijective_fromNerve_app_one`: naturality and low-dimensional invertibility.
- `TauCeti.dgNerve.isStrictSegal_tfae`, `TauCeti.PosDegBoolDG`,
  `TauCeti.dgNerve.not_isStrictSegal_cochainComplex_int`: strict Segal `TFAE` and `ℤ`-witnesses.
-/

public section
open CategoryTheory Limits Finset Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  TauCeti TauCeti.DGNerve
universe w w' v u

/-! ### 1. Discrete simplicial sets -/
namespace SSet
/-- A simplicial set `K` is **discrete** if every `n`-simplex of `K` lies in the image of
`K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op`, i.e., every simplex is totally degenerate. -/
@[mk_iff] class IsDiscrete (K : SSet.{w}) : Prop where
  /-- Every `n`-simplex of `K` lies in the image of `K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op`. -/
  surjective_map_const : ∀ n : ℕ, Function.Surjective (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)

/-- `K` is discrete iff every `n`-simplex equals the constant simplex on its initial vertex. -/
theorem isDiscrete_iff_eq_map_const (K : SSet.{w}) :
    K.IsDiscrete ↔ ∀ (n : ℕ) (x : K _⦋n⦌),
      x = K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) := by
  rw [isDiscrete_iff]
  refine ⟨fun h n x ↦ ?_, fun h n x ↦ ⟨K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x, (h n x).symm⟩⟩
  obtain ⟨y, rfl⟩ := h n x
  rw [map_map_const_zero, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]
  simp

/-- Every constant simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj ι` is discrete. -/
instance instIsDiscreteConst (ι : Type w) :
    IsDiscrete ((Functor.const SimplexCategoryᵒᵖ).obj ι) := ⟨fun _ x ↦ ⟨x, rfl⟩⟩

/-- Discreteness of simplicial sets is invariant under isomorphism. -/
theorem IsDiscrete.of_iso {K L : SSet.{w}} [K.IsDiscrete] (e : K ≅ L) : L.IsDiscrete where
  surjective_map_const n y := by
    obtain ⟨x, hx⟩ := IsDiscrete.surjective_map_const (K := K) n (e.inv.app (op ⦋n⦌) y)
    refine ⟨e.hom.app (op ⦋0⦌) x, ?_⟩
    rw [← NatTrans.naturality_apply e.hom (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x, hx]
    exact Iso.inv_hom_id_app_apply e (op ⦋n⦌) y

/-- Isomorphic simplicial sets are simultaneously discrete or non-discrete. -/
theorem isDiscrete_congr {K L : SSet.{w}} (e : K ≅ L) : K.IsDiscrete ↔ L.IsDiscrete :=
  ⟨fun _ ↦ IsDiscrete.of_iso e, fun _ ↦ IsDiscrete.of_iso e.symm⟩

/-- `K` is discrete iff `(constHomEquiv (K _⦋0⦌)).symm id : const(K₀) ⟶ K` is an isomorphism. -/
theorem isDiscrete_iff_isIso_constHomEquiv_symm (K : SSet.{w}) :
    K.IsDiscrete ↔ IsIso ((constHomEquiv (K _⦋0⦌)).symm id) :=
  ⟨fun h ↦ isIso_constHomEquiv_symm Function.bijective_id h.surjective_map_const,
    fun _ ↦ IsDiscrete.of_iso (asIso ((constHomEquiv (K _⦋0⦌)).symm id))⟩

/-- `K` is discrete iff `K.toπ₀ : K ⟶ const(π₀ K)` is an isomorphism of simplicial sets. -/
theorem isDiscrete_iff_isIso_toπ₀ (K : SSet.{w}) : K.IsDiscrete ↔ IsIso K.toπ₀ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsDiscrete.of_iso (asIso K.toπ₀).symm⟩
  have hIso : IsIso ((constHomEquiv (K _⦋0⦌)).symm id) :=
    (isDiscrete_iff_isIso_constHomEquiv_symm K).mp h
  let e := asIso ((constHomEquiv (K _⦋0⦌)).symm id)
  have hg0 (z : K _⦋0⦌) : e.inv.app (op ⦋0⦌) z = z := by
    have hz := e.hom_inv_id_app_apply (op ⦋0⦌) z
    rwa [show e.hom.app (op ⦋0⦌) z = z from constHomEquiv_symm_app_zero (K _⦋0⦌) id z] at hz
  have : IsIso (↾(π₀.mk (X := K)) : K _⦋0⦌ ⟶ π₀ K) := (isIso_iff_bijective _).mpr
    ⟨fun x y hxy ↦ by simpa [hg0] using congrArg (homConstEquiv (K _⦋0⦌) K e.inv) hxy,
      π₀.mk_surjective⟩
  have hcomp : ((constHomEquiv (K _⦋0⦌)).symm id) ≫ K.toπ₀ =
      (Functor.const SimplexCategoryᵒᵖ).map (↾(π₀.mk (X := K))) := by
    apply (constHomEquiv (K _⦋0⦌)).injective; ext x; simp
  exact IsIso.of_isIso_fac_left hcomp

/-- `SSet.uliftFunctor` preserves and reflects `SSet.IsDiscrete`. -/
@[simp, grind =] theorem isDiscrete_uliftFunctor_obj_iff (K : SSet.{w}) :
    (SSet.uliftFunctor.{w', w}.obj K).IsDiscrete ↔ K.IsDiscrete := by
  simp only [isDiscrete_iff]
  refine ⟨fun h n x ↦ ?_, fun h n x ↦ ?_⟩
  · obtain ⟨⟨y⟩, hy⟩ := h n (ULift.up x); exact ⟨y, congrArg ULift.down hy⟩
  · obtain ⟨y, hy⟩ := h n x.down; exact ⟨ULift.up y, ULift.ext hy⟩

/-- Every right mapping space of a strict Segal simplicial set is discrete. -/
instance instIsDiscreteRightMappingSpaceOfIsStrictSegal (X : SSet.{w}) [X.IsStrictSegal]
    (x y : X _⦋0⦌) : IsDiscrete (X.rightMappingSpace x y : SSet.{w}) :=
  IsDiscrete.of_iso (rightMappingSpace.constEdgeIso x y)

/-- Positive non-vacuity witness for `SSet.IsDiscrete`: the constant simplicial set on `ℤ` has
nontrivial vertices and is discrete. -/
theorem isDiscrete_const_int : Nontrivial (((Functor.const SimplexCategoryᵒᵖ).obj ℤ) _⦋0⦌) ∧
    IsDiscrete ((Functor.const SimplexCategoryᵒᵖ).obj ℤ) :=
  ⟨inferInstanceAs (Nontrivial ℤ), inferInstance⟩

/-- Negative non-tautology witness for `SSet.IsDiscrete`: `Δ[1]` has nontrivial vertices (`0 ≠ 1`)
and is not discrete because its identity `1`-simplex is not constant. -/
theorem not_isDiscrete_stdSimplex_one :
    Nontrivial ((Δ[1] : SSet.{w}) _⦋0⦌) ∧ ¬ IsDiscrete (Δ[1] : SSet.{w}) := by
  refine ⟨⟨⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
    fun h ↦ absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)⟩⟩, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := h.surjective_map_const 1 (yonedaEquiv (𝟙 (Δ[1] : SSet.{w})))
  have h0 := congrArg (fun s : (Δ[1] : SSet.{w}) _⦋1⦌ ↦ s 0) hv
  have h1 := congrArg (fun s : (Δ[1] : SSet.{w}) _⦋1⦌ ↦ s 1) hv
  simp only [stdSimplex.obj_map_apply, stdSimplex.yonedaEquiv_id_apply] at h0 h1
  have hv01 : v ((op (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).unop.toOrderHom 0) =
      v ((op (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).unop.toOrderHom 1) :=
    congrArg v (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)
  exact absurd (h0.symm.trans (hv01.trans h1)) (by decide)
end SSet

/-! ### 2. The category of differential graded categories and the nerve functor -/
namespace TauCeti
/-- The category `DGCat R` of `R`-linear differential graded categories and differential graded
functors, realized as `CategoryTheory.EnrichedCat` over `CochainComplex (ModuleCat.{v} R) ℤ`. -/
abbrev DGCat (R : Type v) [CommRing R] : Type (max (u + 1) (v + 1)) :=
  EnrichedCat.{v, v + 1, u} (CochainComplex (ModuleCat.{v} R) ℤ)

/-- The differential graded nerve functor `DGCat R ⥤ SSet`, sending `C` to `dgNerve R C.α` and
`F` to `EnrichedFunctor.mapDGNerve F`. -/
@[expose] noncomputable def dgNerveFunctor (R : Type v) [CommRing R] :
    DGCat.{v, u} R ⥤ SSet.{max u v} where
  obj C := dgNerve R C.α; map F := EnrichedFunctor.mapDGNerve F
  map_id C := EnrichedFunctor.id_mapDGNerve (R := R) (C := C.α)
  map_comp F G := EnrichedFunctor.comp_mapDGNerve F G

/-- Unfolding formula for `TauCeti.dgNerveFunctor`. -/
theorem dgNerveFunctor_def (R : Type v) [CommRing R] :
    dgNerveFunctor.{v, u} R =
      { obj := fun C ↦ dgNerve R C.α, map := fun F ↦ EnrichedFunctor.mapDGNerve F
        map_id := fun C ↦ EnrichedFunctor.id_mapDGNerve (R := R) (C := C.α)
        map_comp := fun F G ↦ EnrichedFunctor.comp_mapDGNerve F G } := rfl

/-- Object action of `TauCeti.dgNerveFunctor`. -/
@[simp, grind =] theorem dgNerveFunctor_obj (R : Type v) [CommRing R] (C : DGCat.{v, u} R) :
    (dgNerveFunctor.{v, u} R).obj C = dgNerve R C.α := rfl

/-- Morphism action of `TauCeti.dgNerveFunctor`. -/
@[simp, grind =] theorem dgNerveFunctor_map (R : Type v) [CommRing R] {C D : DGCat.{v, u} R}
    (F : C ⟶ D) : (dgNerveFunctor.{v, u} R).map F = EnrichedFunctor.mapDGNerve F := rfl

/-! ### 3. Initial and terminal differential graded nerves -/
namespace dgNerve
section Initial
variable (R : Type v) [CommRing R] (C : Type u) [DGCategory R C]
/-- When `C` has empty object type, `dgNerve R C` is an initial object in `SSet`. -/
noncomputable def isInitialOfIsEmpty [IsEmpty C] : IsInitial (dgNerve R C) :=
  SSet.isInitialOfNotNonempty fun ⟨x⟩ ↦ isEmptyElim (dgNerveEquiv R C x)

/-- `dgNerve R C` is initial in `SSet` if and only if `C` is empty. -/
theorem nonempty_isInitial_iff_isEmpty : Nonempty (IsInitial (dgNerve R C)) ↔ IsEmpty C := by
  refine ⟨fun ⟨hI⟩ ↦ ⟨fun X ↦ ?_⟩, fun _ ↦ ⟨isInitialOfIsEmpty R C⟩⟩
  exact PEmpty.elim ((hI.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty)).app (op ⦋0⦌)
    ((dgNerveEquiv R C).symm X))
end Initial
/-- The differential graded nerve of `EnrichedCat.initialVCat` is initial in `SSet`. -/
noncomputable def isInitialInitialVCat (R : Type v) [CommRing R] :
    IsInitial ((dgNerveFunctor.{v, u} R).obj
      (EnrichedCat.initialVCat.{v, v + 1, u} (CochainComplex (ModuleCat.{v} R) ℤ))) :=
  have : IsEmpty EnrichedCat.InitialVCatObj.{u} := ⟨fun x ↦ nomatch x⟩
  isInitialOfIsEmpty R EnrichedCat.InitialVCatObj.{u}
end dgNerve
/-- `dgNerveFunctor R` preserves initial objects (`Limits.PreservesColimit (Functor.empty _) _`). -/
noncomputable instance instPreservesColimitEmptyDgNerveFunctor (R : Type v) [CommRing R] :
    PreservesColimit (Functor.empty.{0} (DGCat.{v, u} R)) (dgNerveFunctor.{v, u} R) :=
  preservesColimit_of_preserves_colimit_cocone (EnrichedCat.initialVCatIsInitial.{v, v + 1, u} _)
    ((Limits.isColimitMapCoconeEmptyCoconeEquiv _ _).symm (dgNerve.isInitialInitialVCat R))
namespace DGNerve.Simplex
/-- If `C` has a unique object `default` and `DGHom R (-(m : ℤ)) default default` is subsingleton
for every `m : ℕ`, then `DGNerve.Simplex R C n` has a unique inhabitant in every dimension `n`. -/
@[instance_reducible]
noncomputable def uniqueOfUnique (R : Type v) [CommRing R] (C : Type u) [DGCategory R C] [Unique C]
    (hHom : ∀ m : ℕ, Subsingleton (DGHom R (-(m : ℤ)) (default : C) default)) (n : ℕ) :
    Unique (Simplex R C n) where
  default := (vertex (default : C)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom
  uniq x := by
    have hobj : x.obj = fun _ ↦ (default : C) := funext fun _ ↦ Subsingleton.elim _ _
    rw [← x.copy_eq (fun _ ↦ default) hobj]
    refine ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
    obtain rfl : d = -((#S : ℕ) : ℤ) := by omega
    exact @Subsingleton.elim _ (hHom #S) _ _
end DGNerve.Simplex
private noncomputable def spanHom {R : Type v} [CommRing R] {M : ModuleCat.{v} R} (m : M) :
    ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)

private lemma spanHom_comp {R : Type v} [CommRing R] {M N : ModuleCat.{v} R} (m : M) (φ : M ⟶ N) :
    spanHom m ≫ φ = spanHom (φ.hom m) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext_ring; simp [spanHom]

private lemma spanHom_injective {R : Type v} [CommRing R] {M : ModuleCat.{v} R} {m₁ m₂ : M}
    (h : spanHom m₁ = spanHom m₂) : m₁ = m₂ := by
  simpa [spanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)
namespace dgNerve
section Terminal
variable (R : Type v) [CommRing R]
/-- If `C` has a unique object `default` and `DGHom R (-(m : ℤ)) default default` is subsingleton
for every `m : ℕ`, then `dgNerve R C` is terminal in `SSet`. -/
noncomputable def isTerminalOfUnique (C : Type u) [DGCategory R C] [Unique C]
    (hHom : ∀ m : ℕ, Subsingleton (DGHom R (-(m : ℤ)) (default : C) default)) :
    IsTerminal (dgNerve R C) :=
  let u := Simplex.uniqueOfUnique R C hHom
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun Δ ↦ ↾fun _ ↦ (u Δ.unop.len).default
               naturality := fun _ Δ' _ ↦ by ext; exact ((u Δ'.unop.len).uniq _).symm })
    (fun _ _ ↦ by ext Δ x; exact (u Δ.unop.len).uniq _)

/-- Every nonpositive-degree Hom module in `terminalVCat` is subsingleton. -/
theorem subsingleton_terminalVCat_dgHom (m : ℕ) :
    Subsingleton (DGHom R (-(m : ℤ)) (default : EnrichedCat.TerminalVCatObj.{u}) default) :=
  let hT : IsTerminal ((⊤_ CochainComplex (ModuleCat.{v} R) ℤ).X (-(m : ℤ))) :=
    IsTerminal.isTerminalObj (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) _) _
      terminalIsTerminal
  Subsingleton.intro fun _ _ ↦ spanHom_injective (hT.hom_ext _ _)

/-- Every simplex level of `dgNerve R (terminalVCat _).α` has a unique element. -/
noncomputable instance instUniqueSimplexTerminalVCat (n : ℕ) : Unique (Simplex R
    (EnrichedCat.terminalVCat.{v, v + 1, u} (CochainComplex (ModuleCat.{v} R) ℤ)).α n) :=
  Simplex.uniqueOfUnique R EnrichedCat.TerminalVCatObj.{u}
    (subsingleton_terminalVCat_dgHom.{v, u} R) n

/-- The differential graded nerve of `EnrichedCat.terminalVCat` is terminal in `SSet`. -/
noncomputable def isTerminalTerminalVCat : IsTerminal (dgNerve R
    (EnrichedCat.terminalVCat.{v, v + 1, u} (CochainComplex (ModuleCat.{v} R) ℤ)).α) :=
  isTerminalOfUnique R EnrichedCat.TerminalVCatObj.{u} (subsingleton_terminalVCat_dgHom.{v, u} R)
end Terminal
end dgNerve
section TerminalPreservation
variable (R : Type v) [CommRing R]
/-- Canonical isomorphism `dgNerve R (terminalVCat _).α ≅ 𝟙_ SSet`. -/
noncomputable def dgNerveTerminalIsoUnit : dgNerve R (EnrichedCat.terminalVCat.{v, v + 1, u}
    (CochainComplex (ModuleCat.{v} R) ℤ)).α ≅ 𝟙_ SSet.{max u v} :=
  (dgNerve.isTerminalTerminalVCat R).uniqueUpToIso isTerminalTensorUnit

/-- Canonical isomorphism `dgNerve R (terminalVCat _).α ≅ Δ[0]`. -/
noncomputable def dgNerveTerminalIsoStdSimplex₀ : dgNerve R (EnrichedCat.terminalVCat.{v, v + 1, u}
    (CochainComplex (ModuleCat.{v} R) ℤ)).α ≅ (Δ[0] : SSet.{max u v}) :=
  (dgNerve.isTerminalTerminalVCat R).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

/-- `dgNerveFunctor R` preserves terminal objects (`Limits.PreservesLimit (Functor.empty _) _`). -/
noncomputable instance instPreservesLimitEmptyDgNerveFunctor :
    PreservesLimit (Functor.empty.{0} (DGCat.{v, u} R)) (dgNerveFunctor.{v, u} R) :=
  preservesLimit_of_preserves_limit_cone (EnrichedCat.terminalVCatIsTerminal.{v, v + 1, u} _)
    ((Limits.isLimitMapConeEmptyConeEquiv _ _).symm (dgNerve.isTerminalTerminalVCat R))
end TerminalPreservation
end TauCeti

/-! ### 4. Degreewise Hom-complex limit helpers and joint functoriality -/
noncomputable section HomLimitHelpers
variable {R : Type v} [CommRing R]
namespace TauCeti
private lemma dgMap_dgDifferential_eq_boundary_of_coh
    {P C₁ : Type u} [DGCategory R P] [DGCategory R C₁]
    (π : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P C₁)
    {n : ℕ} (obj : Fin (n + 1) → P) (coh : Coherences R obj) (x : Simplex R C₁ n)
    (hobj : x.obj = fun i ↦ π.obj (obj i))
    (hcoh : ∀ i j S d hij hS hd,
      π.dgMap d (coh i j S d hij hS hd) = (x.copy _ hobj).coh i j S d hij hS hd)
    (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ)
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    π.dgMap (d + 1) (dgDifferential R d (coh i j S d hij hS hd)) =
      π.dgMap (d + 1) (boundary R coh i j S d hij hS hd) := by
  refine (π.dgMap_dgDifferential _).trans
    ((congrArg (dgDifferential R d) (hcoh i j S d hij hS hd)).trans
      (((x.copy _ hobj).dgDifferential_coh i j S d hij hS hd).trans ?_))
  rw [boundary_def, boundary_def, map_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [map_zsmul_unit, map_sub, map_zsmul_unit, π.dgMap_dgComp]
  exact congrArg (_ • ·) (congrArg₂ (· - ·) (hcoh _ _ _ _ _ _ _).symm
    (congrArg _ (congrArg₂ (fun a b ↦ dgComp R a b _)
      (hcoh _ _ _ _ _ _ _).symm (hcoh _ _ _ _ _ _ _).symm)))

private def mkSimplexOfJointDGMap
    {P C₁ C₂ : Type u} [DGCategory R P] [DGCategory R C₁] [DGCategory R C₂]
    (π₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P C₁)
    (π₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P C₂)
    (hext : ∀ {x y : P} {d : ℤ} {w₁ w₂ : DGHom R d x y},
      π₁.dgMap d w₁ = π₁.dgMap d w₂ → π₂.dgMap d w₁ = π₂.dgMap d w₂ → w₁ = w₂)
    {n : ℕ} (obj : Fin (n + 1) → P) (coh : Coherences R obj)
    (x₁ : Simplex R C₁ n) (x₂ : Simplex R C₂ n)
    (hobj₁ : x₁.obj = fun i ↦ π₁.obj (obj i)) (hobj₂ : x₂.obj = fun i ↦ π₂.obj (obj i))
    (hcoh₁ : ∀ i j S d hij hS hd,
      π₁.dgMap d (coh i j S d hij hS hd) = (x₁.copy _ hobj₁).coh i j S d hij hS hd)
    (hcoh₂ : ∀ i j S d hij hS hd,
      π₂.dgMap d (coh i j S d hij hS hd) = (x₂.copy _ hobj₂).coh i j S d hij hS hd) :
    Simplex R P n where
  obj := obj; coh := coh
  coh_self i := hext
    ((hcoh₁ i i ∅ 0 le_rfl (empty_subset _) (by simp)).trans
      (((x₁.copy _ hobj₁).coh_self i).trans (π₁.dgMap_dgId (obj i)).symm))
    ((hcoh₂ i i ∅ 0 le_rfl (empty_subset _) (by simp)).trans
      (((x₂.copy _ hobj₂).coh_self i).trans (π₂.dgMap_dgId (obj i)).symm))
  dgDifferential_coh i j S d hij hS hd := hext
    (dgMap_dgDifferential_eq_boundary_of_coh π₁ obj coh x₁ hobj₁ hcoh₁ i j S d hij hS hd)
    (dgMap_dgDifferential_eq_boundary_of_coh π₂ obj coh x₂ hobj₂ hcoh₂ i j S d hij hS hd)

private lemma eq_mapDGNerveSimplex_of_joint {P C₁ : Type u} [DGCategory R P] [DGCategory R C₁]
    (π₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P C₁)
    {n : ℕ} (z : Simplex R P n) (x₁ : Simplex R C₁ n) (hobj : x₁.obj = fun i ↦ π₁.obj (z.obj i))
    (hcoh : ∀ i j S d hij hS hd,
      π₁.dgMap d (z.coh i j S d hij hS hd) = (x₁.copy _ hobj).coh i j S d hij hS hd) :
    π₁.mapDGNerveSimplex z = x₁ := by
  rw [← x₁.copy_eq _ hobj]
  exact Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq (hcoh i j S d hij hS hd)

private lemma simplex_ext_of_jointFunctors
    {P C₁ C₂ : Type u} [DGCategory R P] [DGCategory R C₁] [DGCategory R C₂]
    (π₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P C₁)
    (π₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P C₂)
    (hobj_ext : ∀ {a b : P}, π₁.obj a = π₁.obj b → π₂.obj a = π₂.obj b → a = b)
    (hext : ∀ {x y : P} {d : ℤ} {w₁ w₂ : DGHom R d x y},
      π₁.dgMap d w₁ = π₁.dgMap d w₂ → π₂.dgMap d w₁ = π₂.dgMap d w₂ → w₁ = w₂)
    {n : ℕ} {z₁ z₂ : Simplex R P n}
    (h₁ : π₁.mapDGNerveSimplex z₁ = π₁.mapDGNerveSimplex z₂)
    (h₂ : π₂.mapDGNerveSimplex z₁ = π₂.mapDGNerveSimplex z₂) : z₁ = z₂ := by
  have hobj : z₁.obj = z₂.obj := funext fun i ↦
    hobj_ext (congrArg (fun s : Simplex R C₁ n ↦ s.obj i) h₁)
      (congrArg (fun s : Simplex R C₂ n ↦ s.obj i) h₂)
  have hc₁ : π₁.mapDGNerveSimplex (z₁.copy z₂.obj hobj) = π₁.mapDGNerveSimplex z₂ := by
    rwa [Simplex.copy_eq]
  have hc₂ : π₂.mapDGNerveSimplex (z₁.copy z₂.obj hobj) = π₂.mapDGNerveSimplex z₂ := by
    rwa [Simplex.copy_eq]
  rw [← z₁.copy_eq z₂.obj hobj]
  exact Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq (hext
    (eq_of_heq (congr_arg_heq (fun s : Simplex R C₁ n ↦ s.coh i j S d hij hS hd) hc₁))
    (eq_of_heq (congr_arg_heq (fun s : Simplex R C₂ n ↦ s.coh i j S d hij hS hd) hc₂)))

private def evalProdIsLimit (K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ) (d : ℤ) :=
  mapIsLimitOfPreservesOfIsLimit (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) d)
    (Limits.prod.fst : K₁ ⨯ K₂ ⟶ K₁) Limits.prod.snd (prodIsProd K₁ K₂)

private def complexProdLift {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ} {d : ℤ}
    (u : K₁.X d) (v : K₂.X d) : (K₁ ⨯ K₂).X d :=
  ((BinaryFan.IsLimit.lift' (evalProdIsLimit K₁ K₂ d) (spanHom u) (spanHom v)).1).hom (1 : R)

private lemma complexProdLift_fst {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ} {d : ℤ}
    (u : K₁.X d) (v : K₂.X d) :
    ((Limits.prod.fst : K₁ ⨯ K₂ ⟶ K₁).f d).hom (complexProdLift u v) = u := by
  have h := (BinaryFan.IsLimit.lift' (evalProdIsLimit K₁ K₂ d) (spanHom u) (spanHom v)).2.1
  simpa [complexProdLift, spanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)

private lemma complexProdLift_snd {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ} {d : ℤ}
    (u : K₁.X d) (v : K₂.X d) :
    ((Limits.prod.snd : K₁ ⨯ K₂ ⟶ K₂).f d).hom (complexProdLift u v) = v := by
  have h := (BinaryFan.IsLimit.lift' (evalProdIsLimit K₁ K₂ d) (spanHom u) (spanHom v)).2.2
  simpa [complexProdLift, spanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)

private lemma complexProd_ext {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ} {d : ℤ}
    {w₁ w₂ : (K₁ ⨯ K₂).X d}
    (h₁ : ((Limits.prod.fst : K₁ ⨯ K₂ ⟶ K₁).f d).hom w₁ =
      ((Limits.prod.fst : K₁ ⨯ K₂ ⟶ K₁).f d).hom w₂)
    (h₂ : ((Limits.prod.snd : K₁ ⨯ K₂ ⟶ K₂).f d).hom w₁ =
      ((Limits.prod.snd : K₁ ⨯ K₂ ⟶ K₂).f d).hom w₂) : w₁ = w₂ :=
  spanHom_injective (BinaryFan.IsLimit.hom_ext (evalProdIsLimit K₁ K₂ d)
    (by change _ ≫ (Limits.prod.fst : K₁ ⨯ K₂ ⟶ K₁).f d = _ ≫ _; simp [spanHom_comp, h₁])
    (by change _ ≫ (Limits.prod.snd : K₁ ⨯ K₂ ⟶ K₂).f d = _ ≫ _; simp [spanHom_comp, h₂]))

private def evalPullbackIsLimit {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) (d : ℤ) :=
  isLimitOfHasPullbackOfPreservesLimit (HomologicalComplex.eval _ _ d) φ ψ

private lemma spanHom_pullback_cond {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ} {u : K₁.X d} {v : K₂.X d}
    (huv : (φ.f d).hom u = (ψ.f d).hom v) : spanHom u ≫ φ.f d = spanHom v ≫ ψ.f d := by
  rw [spanHom_comp, spanHom_comp, huv]

private def complexPullbackLift {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ}
    (u : K₁.X d) (v : K₂.X d) (huv : (φ.f d).hom u = (ψ.f d).hom v) : (Limits.pullback φ ψ).X d :=
  (PullbackCone.IsLimit.lift (evalPullbackIsLimit φ ψ d) (spanHom u) (spanHom v)
    (spanHom_pullback_cond φ ψ huv)).hom 1

private lemma complexPullbackLift_fst {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ}
    (u : K₁.X d) (v : K₂.X d) (huv : (φ.f d).hom u = (ψ.f d).hom v) :
    ((Limits.pullback.fst φ ψ).f d).hom (complexPullbackLift φ ψ u v huv) = u := by
  have h := PullbackCone.IsLimit.lift_fst (evalPullbackIsLimit φ ψ d) (spanHom u) (spanHom v)
    (spanHom_pullback_cond φ ψ huv)
  simpa [complexPullbackLift, spanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) 1

private lemma complexPullbackLift_snd {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K₁ ⟶ K₃) (ψ : K₂ ⟶ K₃) {d : ℤ}
    (u : K₁.X d) (v : K₂.X d) (huv : (φ.f d).hom u = (ψ.f d).hom v) :
    ((Limits.pullback.snd φ ψ).f d).hom (complexPullbackLift φ ψ u v huv) = v := by
  have h := PullbackCone.IsLimit.lift_snd (evalPullbackIsLimit φ ψ d) (spanHom u) (spanHom v)
    (spanHom_pullback_cond φ ψ huv)
  simpa [complexPullbackLift, spanHom] using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) 1

private lemma complexPullback_ext {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    {φ : K₁ ⟶ K₃} {ψ : K₂ ⟶ K₃} {d : ℤ} {w₁ w₂ : (Limits.pullback φ ψ).X d}
    (h₁ : ((Limits.pullback.fst φ ψ).f d).hom w₁ = ((Limits.pullback.fst φ ψ).f d).hom w₂)
    (h₂ : ((Limits.pullback.snd φ ψ).f d).hom w₁ = ((Limits.pullback.snd φ ψ).f d).hom w₂) :
    w₁ = w₂ :=
  spanHom_injective (PullbackCone.IsLimit.hom_ext (evalPullbackIsLimit φ ψ d)
    (by change _ ≫ (Limits.pullback.fst φ ψ).f d = _ ≫ _; simp [spanHom_comp, h₁])
    (by change _ ≫ (Limits.pullback.snd φ ψ).f d = _ ≫ _; simp [spanHom_comp, h₂]))

private lemma eqToHom_f_hom_eq_of_heq {C : Type u} [DGCategory R C] {X₁ Y₁ X₂ Y₂ : C}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (hEq : (X₁ ⟶[CochainComplex (ModuleCat.{v} R) ℤ] Y₁) =
      (X₂ ⟶[CochainComplex (ModuleCat.{v} R) ℤ] Y₂))
    {d : ℤ} {u : DGHom R d X₂ Y₂} {v : DGHom R d X₁ Y₁} (huv : v ≍ u) :
    u = ((eqToHom hEq).f d).hom v := by
  subst hX hY; obtain rfl := eq_of_heq huv; simp
end TauCeti

/-! ### 5. Binary Cartesian products of differential graded nerves -/
namespace CategoryTheory.EnrichedFunctor
/-- A differential graded functor sends `Simplex.edge φ` to the edge of `F.dgMap 0 φ.1`. -/
@[simp, grind =] theorem mapDGNerveSimplex_edge
    {C : Type u} {D : Type w} [DGCategory R C] [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {X Y : C} (φ : dgCycles R X Y) :
    F.mapDGNerveSimplex (Simplex.edge φ) =
      Simplex.edge ⟨F.dgMap 0 φ.1, F.dgMap_mem_dgCycles φ.2⟩ :=
  (Simplex.eq_edge _).trans (congrArg Simplex.edge (Subtype.ext
    ((F.mapDGNerveSimplex_coh (Simplex.edge φ) 0 1 ∅ 0 (by decide) (empty_subset _)
      (by simp)).trans (congrArg _ (Simplex.edge_coh_zero_one φ)))))
end CategoryTheory.EnrichedFunctor
namespace TauCeti
namespace DGNerve.Simplex
private lemma prod_dgMap_ext {A B : DGCat.{v, u} R} {p q : (EnrichedCat.prodVCat A B).α} {d : ℤ}
    {w₁ w₂ : DGHom R d p q}
    (h₁ : (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap d w₁ =
      (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap d w₂)
    (h₂ : (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap d w₁ =
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap d w₂) : w₁ = w₂ :=
  complexProd_ext
    (((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap_apply _).symm.trans
      (h₁.trans ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap_apply _)))
    (((EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap_apply _).symm.trans
      (h₂.trans ((EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap_apply _)))

/-- Pairing two `n`-simplices in `A` and `B` into an `n`-simplex of `EnrichedCat.prodVCat A B`. -/
def prodPair (A B : DGCat.{v, u} R) {n : ℕ} (x : Simplex R A.α n) (y : Simplex R B.α n) :
    Simplex R (EnrichedCat.prodVCat A B).α n :=
  mkSimplexOfJointDGMap (EnrichedCat.prodFst A B) (EnrichedCat.prodSnd A B) prod_dgMap_ext
    (fun i ↦ (x.obj i, y.obj i))
    (fun i j S d hij hS hd ↦ complexProdLift (x.coh i j S d hij hS hd) (y.coh i j S d hij hS hd))
    x y rfl rfl
    (fun _ _ _ _ _ _ _ ↦ ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap_apply _).trans
      (complexProdLift_fst _ _))
    (fun _ _ _ _ _ _ _ ↦ ((EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap_apply _).trans
      (complexProdLift_snd _ _))

/-- Vertex action of `Simplex.prodPair`. -/
@[simp, grind =] theorem prodPair_obj (A B : DGCat.{v, u} R) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n) (i : Fin (n + 1)) :
    (prodPair A B x y).obj i = (x.obj i, y.obj i) := by rw [prodPair]; rfl

/-- Projecting `prodPair A B x y` along `EnrichedCat.prodFst` recovers `x`. -/
@[simp, grind =] theorem prodFst_mapDGNerveSimplex_prodPair (A B : DGCat.{v, u} R) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n) :
    (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex (prodPair A B x y) = x :=
  eq_mapDGNerveSimplex_of_joint (EnrichedCat.prodFst A B) (prodPair A B x y) x rfl
    fun i j S d hij hS hd ↦ ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap_apply
      _).trans (complexProdLift_fst (x.coh i j S d hij hS hd) _)

/-- Projecting `prodPair A B x y` along `EnrichedCat.prodSnd` recovers `y`. -/
@[simp, grind =] theorem prodSnd_mapDGNerveSimplex_prodPair (A B : DGCat.{v, u} R) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n) :
    (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex (prodPair A B x y) = y :=
  eq_mapDGNerveSimplex_of_joint (EnrichedCat.prodSnd A B) (prodPair A B x y) y rfl
    fun i j S d hij hS hd ↦ ((EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap_apply
      _).trans (complexProdLift_snd _ (y.coh i j S d hij hS hd))

/-- Two simplices in `EnrichedCat.prodVCat A B` agree when their projections to `A` and `B` do. -/
theorem prodSimplex_ext {A B : DGCat.{v, u} R} {n : ℕ}
    {z₁ z₂ : Simplex R (EnrichedCat.prodVCat A B).α n}
    (h₁ : (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z₁ =
      (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z₂)
    (h₂ : (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z₁ =
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z₂) : z₁ = z₂ :=
  simplex_ext_of_jointFunctors (EnrichedCat.prodFst A B) (EnrichedCat.prodSnd A B)
    (fun ha hb ↦ Prod.ext ha hb) prod_dgMap_ext h₁ h₂

/-- Canonical equivalence between `n`-simplices of `dgNerve R (EnrichedCat.prodVCat A B).α` and
pairs of `n`-simplices in `dgNerve R A.α` and `dgNerve R B.α`. -/
def prodEquiv (A B : DGCat.{v, u} R) (n : ℕ) :
    Simplex R (EnrichedCat.prodVCat A B).α n ≃ Simplex R A.α n × Simplex R B.α n where
  toFun z := ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z,
    (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z)
  invFun xy := prodPair A B xy.1 xy.2
  left_inv z := prodSimplex_ext (prodFst_mapDGNerveSimplex_prodPair A B
    ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z) _)
    (prodSnd_mapDGNerveSimplex_prodPair A B _ _)
  right_inv xy := Prod.ext (prodFst_mapDGNerveSimplex_prodPair A B xy.1 xy.2)
    (prodSnd_mapDGNerveSimplex_prodPair A B xy.1 xy.2)

/-- Unfolding formula for `Simplex.prodEquiv` on an `n`-simplex `z`. -/
theorem prodEquiv_def (A B : DGCat.{v, u} R) {n : ℕ}
    (z : Simplex R (EnrichedCat.prodVCat A B).α n) :
    prodEquiv A B n z = ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z,
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z) := by
  rw [prodEquiv]; rfl

/-- First component of `Simplex.prodEquiv`. -/
@[simp, grind =] theorem prodEquiv_apply_fst (A B : DGCat.{v, u} R) {n : ℕ}
    (z : Simplex R (EnrichedCat.prodVCat A B).α n) : (prodEquiv A B n z).1 =
      (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z := by
  rw [prodEquiv]; rfl

/-- Second component of `Simplex.prodEquiv`. -/
@[simp, grind =] theorem prodEquiv_apply_snd (A B : DGCat.{v, u} R) {n : ℕ}
    (z : Simplex R (EnrichedCat.prodVCat A B).α n) : (prodEquiv A B n z).2 =
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z := by
  rw [prodEquiv]; rfl

/-- Inverse evaluation formula for `Simplex.prodEquiv`. -/
@[simp, grind =] theorem prodEquiv_symm_apply (A B : DGCat.{v, u} R) {n : ℕ}
    (xy : Simplex R A.α n × Simplex R B.α n) :
    (prodEquiv A B n).symm xy = prodPair A B xy.1 xy.2 := by rw [prodEquiv]; rfl
end DGNerve.Simplex
private lemma lift_mapDGNerve_app (A B : DGCat.{v, u} R) (Δ : SimplexCategoryᵒᵖ)
    (z : (dgNerve R (EnrichedCat.prodVCat A B).α).obj Δ) :
    dsimp% (CartesianMonoidalCategory.lift
      (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerve
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerve).app Δ z =
      Simplex.prodEquiv A B Δ.unop.len z := by
  let π₁ : EnrichedFunctor _ (EnrichedCat.prodVCat A B).α A.α := EnrichedCat.prodFst A B
  let π₂ : EnrichedFunctor _ (EnrichedCat.prodVCat A B).α B.α := EnrichedCat.prodSnd A B
  have hf1 : (fst (dgNerve R A.α) (dgNerve R B.α)).app Δ
      ((CartesianMonoidalCategory.lift π₁.mapDGNerve π₂.mapDGNerve).app Δ z) =
      π₁.mapDGNerveSimplex z := (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CartesianMonoidalCategory.lift_fst π₁.mapDGNerve π₂.mapDGNerve) Δ) z).trans
    (EnrichedFunctor.mapDGNerve_app π₁ z)
  have hf2 : (snd (dgNerve R A.α) (dgNerve R B.α)).app Δ
      ((CartesianMonoidalCategory.lift π₁.mapDGNerve π₂.mapDGNerve).app Δ z) =
      π₂.mapDGNerveSimplex z := (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CartesianMonoidalCategory.lift_snd π₁.mapDGNerve π₂.mapDGNerve) Δ) z).trans
    (EnrichedFunctor.mapDGNerve_app π₂ z)
  exact Prod.ext (hf1.trans (Simplex.prodEquiv_apply_fst A B z).symm)
    (hf2.trans (Simplex.prodEquiv_apply_snd A B z).symm)

/-- The differential graded nerve preserves binary Cartesian products: for `A, B : DGCat R`,
`dgNerve R (EnrichedCat.prodVCat A B).α ≅ dgNerve R A.α ⊗ dgNerve R B.α` in `SSet`. -/
def dgNerveProdIso (A B : DGCat.{v, u} R) :
    dgNerve R (EnrichedCat.prodVCat A B).α ≅ dgNerve R A.α ⊗ dgNerve R B.α :=
  let h := CartesianMonoidalCategory.lift
    (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerve
    (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerve
  { hom := h
    inv :=
      { app := fun Δ ↦ ↾fun xy ↦ (Simplex.prodEquiv A B Δ.unop.len).symm xy
        naturality := fun Δ Δ' α ↦ by
          ext xy
          apply (Simplex.prodEquiv A B Δ'.unop.len).injective
          exact ((Simplex.prodEquiv A B Δ'.unop.len).apply_symm_apply _).trans
            ((congrArg ((dgNerve R A.α ⊗ dgNerve R B.α).map α)
              (((Simplex.prodEquiv A B Δ.unop.len).apply_symm_apply xy).symm.trans
                (lift_mapDGNerve_app A B Δ _).symm)).trans
              ((NatTrans.naturality_apply h α _).symm.trans (lift_mapDGNerve_app A B Δ' _))) }
    hom_inv_id := by
      ext Δ z
      exact (congrArg (Simplex.prodEquiv A B Δ.unop.len).symm (lift_mapDGNerve_app A B Δ z)).trans
        ((Simplex.prodEquiv A B Δ.unop.len).symm_apply_apply z)
    inv_hom_id := by
      apply NatTrans.ext; ext Δ xy
      exact (lift_mapDGNerve_app A B Δ _).trans
        ((Simplex.prodEquiv A B Δ.unop.len).apply_symm_apply xy) }

/-- Unfolding formula for `(dgNerveProdIso A B).hom`. -/
theorem dgNerveProdIso_hom_def (A B : DGCat.{v, u} R) :
    (dgNerveProdIso A B).hom = CartesianMonoidalCategory.lift
      (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerve
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerve := by rw [dgNerveProdIso]

/-- First projection compatibility for `dgNerveProdIso`. -/
@[reassoc (attr := simp)] theorem dgNerveProdIso_hom_fst (A B : DGCat.{v, u} R) :
    (dgNerveProdIso A B).hom ≫ fst (dgNerve R A.α) (dgNerve R B.α) =
      (EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerve := by
  rw [dgNerveProdIso]; exact CartesianMonoidalCategory.lift_fst _ _

/-- Second projection compatibility for `dgNerveProdIso`. -/
@[reassoc (attr := simp)] theorem dgNerveProdIso_hom_snd (A B : DGCat.{v, u} R) :
    (dgNerveProdIso A B).hom ≫ snd (dgNerve R A.α) (dgNerve R B.α) =
      (EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerve := by
  rw [dgNerveProdIso]; exact CartesianMonoidalCategory.lift_snd _ _

/-- Naturality of `dgNerveProdIso` with respect to pairing `EnrichedCat.prodLift`. -/
@[reassoc (attr := simp)]
theorem mapDGNerve_prodLift_comp_dgNerveProdIso_hom {X A B : DGCat.{v, u} R}
    (f : X ⟶ A) (g : X ⟶ B) :
    (EnrichedCat.prodLift f g : EnrichedFunctor _ X.α (EnrichedCat.prodVCat A B).α).mapDGNerve ≫
        (dgNerveProdIso A B).hom =
      CartesianMonoidalCategory.lift (f : EnrichedFunctor _ X.α A.α).mapDGNerve
        (g : EnrichedFunctor _ X.α B.α).mapDGNerve := by
  apply CartesianMonoidalCategory.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgNerveProdIso_hom_fst A B)).trans
      (((Functor.map_comp (dgNerveFunctor.{v, u} R) _ _).symm.trans
        (congrArg (dgNerveFunctor.{v, u} R).map (EnrichedCat.prodLift_fst f g))).trans
        (CartesianMonoidalCategory.lift_fst _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgNerveProdIso_hom_snd A B)).trans
      (((Functor.map_comp (dgNerveFunctor.{v, u} R) _ _).symm.trans
        (congrArg (dgNerveFunctor.{v, u} R).map (EnrichedCat.prodLift_snd f g))).trans
        (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- Naturality of `dgNerveProdIso` with respect to differential graded functors `f : A ⟶ A'` and
`g : B ⟶ B'`. -/
@[reassoc]
theorem dgNerveProdIso_naturality {A A' B B' : DGCat.{v, u} R} (f : A ⟶ A') (g : B ⟶ B') :
    (dgNerveFunctor.{v, u} R).map
        (EnrichedCat.prodLift (EnrichedCat.prodFst A B ≫ f) (EnrichedCat.prodSnd A B ≫ g)) ≫
      (dgNerveProdIso A' B').hom =
      (dgNerveProdIso A B).hom ≫
        ((dgNerveFunctor.{v, u} R).map f ⊗ₘ (dgNerveFunctor.{v, u} R).map g) := by
  refine (mapDGNerve_prodLift_comp_dgNerveProdIso_hom _ _).trans ?_
  apply CartesianMonoidalCategory.hom_ext
  · exact (CartesianMonoidalCategory.lift_fst _ _).trans
      (((Functor.map_comp (dgNerveFunctor.{v, u} R) _ _).trans
        (congrArg (· ≫ (dgNerveFunctor.{v, u} R).map f) (dgNerveProdIso_hom_fst A B).symm)).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((dgNerveProdIso A B).hom ≫ ·)
            (CartesianMonoidalCategory.tensorHom_fst _ _).symm)))
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans
      (((Functor.map_comp (dgNerveFunctor.{v, u} R) _ _).trans
        (congrArg (· ≫ (dgNerveFunctor.{v, u} R).map g) (dgNerveProdIso_hom_snd A B).symm)).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((dgNerveProdIso A B).hom ≫ ·)
            (CartesianMonoidalCategory.tensorHom_snd _ _).symm)))

/-- Action of `dgNerveProdIso` on vertices. -/
@[simp, grind =]
theorem dgNerveProdIso_hom_app_vertex (A B : DGCat.{v, u} R) (X : (EnrichedCat.prodVCat A B).α) :
    dsimp% (dgNerveProdIso A B).hom.app (op ⦋0⦌) (Simplex.vertex X) =
      (Simplex.vertex X.1, Simplex.vertex X.2) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (dgNerveProdIso_hom_def A B) (op ⦋0⦌)) _).trans
    ((lift_mapDGNerve_app A B (op ⦋0⦌) _).trans ((Simplex.prodEquiv_def A B _).trans (Prod.ext
      ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex_vertex X)
      ((EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex_vertex X))))

/-- Action of `(dgNerveProdIso A B).inv` on vertices. -/
@[simp, grind =] theorem dgNerveProdIso_inv_app_vertex (A B : DGCat.{v, u} R) (X : A.α) (Y : B.α) :
    (dsimp% (dgNerveProdIso A B).inv.app (op ⦋0⦌)
      (Simplex.vertex (R := R) X, Simplex.vertex (R := R) Y)) =
      Simplex.vertex (R := R) (C := (EnrichedCat.prodVCat A B).α) (X, Y) :=
  (congrArg ((dgNerveProdIso A B).inv.app (op ⦋0⦌))
    (dgNerveProdIso_hom_app_vertex A B ((X, Y) : (EnrichedCat.prodVCat A B).α)).symm).trans
    ((dgNerveProdIso A B).hom_inv_id_app_apply (op ⦋0⦌) _)

/-- Action of `dgNerveProdIso` on `1`-simplices constructed from closed degree-zero morphisms. -/
@[simp] theorem dgNerveProdIso_hom_app_edge (A B : DGCat.{v, u} R)
    {X Y : (EnrichedCat.prodVCat A B).α} (φ : dgCycles R X Y) :
    dsimp% (dgNerveProdIso A B).hom.app (op ⦋1⦌) (Simplex.edge φ) =
      (Simplex.edge ⟨(EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).dgMap 0 φ.1,
          EnrichedFunctor.dgMap_mem_dgCycles _ φ.2⟩,
        Simplex.edge ⟨(EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).dgMap 0 φ.1,
          EnrichedFunctor.dgMap_mem_dgCycles _ φ.2⟩) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (dgNerveProdIso_hom_def A B) (op ⦋1⦌)) _).trans
    ((lift_mapDGNerve_app A B (op ⦋1⦌) _).trans ((Simplex.prodEquiv_def A B _).trans (Prod.ext
      ((EnrichedCat.prodFst A B : EnrichedFunctor _ _ A.α).mapDGNerveSimplex_edge φ)
      ((EnrichedCat.prodSnd A B : EnrichedFunctor _ _ B.α).mapDGNerveSimplex_edge φ))))

variable (R) in
/-- `dgNerveFunctor R` preserves binary products for any pair `(A, B)`. -/
instance instPreservesLimitPairDgNerveFunctor (A B : DGCat.{v, u} R) :
    PreservesLimit (pair A B) (dgNerveFunctor.{v, u} R) :=
  preservesLimit_of_preserves_limit_cone (EnrichedCat.prodIsLimit A B) <|
    (Limits.isLimitMapConeBinaryFanEquiv (dgNerveFunctor.{v, u} R)
      (EnrichedCat.prodFst A B) (EnrichedCat.prodSnd A B)).symm <|
      IsLimit.ofIsoLimit (CartesianMonoidalCategory.tensorProductIsBinaryProduct
        (dgNerve R A.α) (dgNerve R B.α)) <|
        BinaryFan.ext (dgNerveProdIso A B).symm
          ((Iso.inv_comp_eq (dgNerveProdIso A B)).mpr (dgNerveProdIso_hom_fst A B).symm).symm
          ((Iso.inv_comp_eq (dgNerveProdIso A B)).mpr (dgNerveProdIso_hom_snd A B).symm).symm

variable (R) in
/-- `dgNerveFunctor R` preserves all limits of shape `Discrete WalkingPair`. -/
instance instPreservesLimitsOfShapeWalkingPairDgNerveFunctor :
    PreservesLimitsOfShape (Discrete WalkingPair) (dgNerveFunctor.{v, u} R) :=
  ⟨fun {K} ↦ preservesLimit_of_iso_diagram (dgNerveFunctor.{v, u} R) (diagramIsoPair K).symm⟩

/-! ### 6. Pullbacks and finite limits of differential graded nerves -/
namespace DGNerve.Simplex
private def pullbackObj {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n)
    (hxy : (f : EnrichedFunctor _ A.α C.α).mapDGNerveSimplex x =
      (g : EnrichedFunctor _ B.α C.α).mapDGNerveSimplex y) (i : Fin (n + 1)) :
    (EnrichedCat.pullbackVCat f g).α :=
  ⟨x.obj i, y.obj i, congrArg (fun s : Simplex R C.α n ↦ s.obj i) hxy⟩

private lemma pullbackPair_coh_cond {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n)
    (hxy : (f : EnrichedFunctor _ A.α C.α).mapDGNerveSimplex x =
      (g : EnrichedFunctor _ B.α C.α).mapDGNerveSimplex y)
    (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ)
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (((f : EnrichedFunctor _ A.α C.α).map (x.obj i) (x.obj j)).f d).hom
        (x.coh i j S d hij hS hd) =
      (((g : EnrichedFunctor _ B.α C.α).map (y.obj i) (y.obj j) ≫
        eqToHom (EnrichedCat.pullbackHomEq
          (pullbackObj f g x y hxy i) (pullbackObj f g x y hxy j))).f d).hom
        (y.coh i j S d hij hS hd) := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]
  have hc := congr_arg_heq (fun s : Simplex R C.α n ↦ s.coh i j S d hij hS hd) hxy.symm
  rw [EnrichedFunctor.mapDGNerveSimplex_coh, EnrichedFunctor.mapDGNerveSimplex_coh] at hc
  exact eqToHom_f_hom_eq_of_heq (congrArg (fun s : Simplex R C.α n ↦ s.obj i) hxy).symm
    (congrArg (fun s : Simplex R C.α n ↦ s.obj j) hxy).symm _ hc

private lemma pullback_dgMap_ext {A B C : DGCat.{v, u} R} {f : A ⟶ C} {g : B ⟶ C}
    {p q : (EnrichedCat.pullbackVCat f g).α} {d : ℤ} {w₁ w₂ : DGHom R d p q}
    (h₁ : (EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).dgMap d w₁ =
      (EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).dgMap d w₂)
    (h₂ : (EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).dgMap d w₁ =
      (EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).dgMap d w₂) : w₁ = w₂ :=
  complexPullback_ext
    (((EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).dgMap_apply _).symm.trans
      (h₁.trans ((EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).dgMap_apply _)))
    (((EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).dgMap_apply _).symm.trans
      (h₂.trans ((EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).dgMap_apply _)))

/-- Assemble compatible `n`-simplices `x` of `dgNerve R A.α` and `y` of `dgNerve R B.α` with equal
images in `dgNerve R C.α` into an `n`-simplex of `dgNerve R (EnrichedCat.pullbackVCat f g).α`. -/
def pullbackPair {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n)
    (hxy : (f : EnrichedFunctor _ A.α C.α).mapDGNerveSimplex x =
      (g : EnrichedFunctor _ B.α C.α).mapDGNerveSimplex y) :
    Simplex R (EnrichedCat.pullbackVCat f g).α n :=
  mkSimplexOfJointDGMap (EnrichedCat.pullbackFst f g) (EnrichedCat.pullbackSnd f g)
    pullback_dgMap_ext (pullbackObj f g x y hxy)
    (fun i j S d hij hS hd ↦ complexPullbackLift ((f : EnrichedFunctor _ A.α C.α).map _ _)
      ((g : EnrichedFunctor _ B.α C.α).map _ _ ≫ eqToHom (EnrichedCat.pullbackHomEq _ _))
      (x.coh i j S d hij hS hd) (y.coh i j S d hij hS hd)
      (pullbackPair_coh_cond f g x y hxy i j S d hij hS hd)) x y rfl rfl
    (fun i j S d hij hS hd ↦ ((EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).dgMap_apply
      _).trans (complexPullbackLift_fst _ _ _ _
        (pullbackPair_coh_cond f g x y hxy i j S d hij hS hd)))
    (fun i j S d hij hS hd ↦ ((EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).dgMap_apply
      _).trans (complexPullbackLift_snd _ _ _ _
        (pullbackPair_coh_cond f g x y hxy i j S d hij hS hd)))

/-- Vertex action of `Simplex.pullbackPair`. -/
@[simp, grind =] theorem pullbackPair_obj {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}
    (x : Simplex R A.α n) (y : Simplex R B.α n)
    (hxy : (f : EnrichedFunctor _ A.α C.α).mapDGNerveSimplex x =
      (g : EnrichedFunctor _ B.α C.α).mapDGNerveSimplex y) (i : Fin (n + 1)) :
    (pullbackPair f g x y hxy).obj i =
      ⟨x.obj i, y.obj i, congrArg (fun s : Simplex R C.α n ↦ s.obj i) hxy⟩ := by
  rw [pullbackPair]; rfl

/-- Projecting `pullbackPair f g x y hxy` along `EnrichedCat.pullbackFst` recovers `x`. -/
@[simp, grind =] theorem pullbackFst_mapDGNerveSimplex_pullbackPair {A B C : DGCat.{v, u} R}
    (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} (x : Simplex R A.α n) (y : Simplex R B.α n)
    (hxy : (f : EnrichedFunctor _ A.α C.α).mapDGNerveSimplex x =
      (g : EnrichedFunctor _ B.α C.α).mapDGNerveSimplex y) :
    (EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).mapDGNerveSimplex
      (pullbackPair f g x y hxy) = x :=
  eq_mapDGNerveSimplex_of_joint (EnrichedCat.pullbackFst f g) (pullbackPair f g x y hxy) x rfl
    fun i j S d hij hS hd ↦ ((EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).dgMap_apply
      _).trans (complexPullbackLift_fst _ _ _ _
        (pullbackPair_coh_cond f g x y hxy i j S d hij hS hd))

/-- Projecting `pullbackPair f g x y hxy` along `EnrichedCat.pullbackSnd` recovers `y`. -/
@[simp, grind =] theorem pullbackSnd_mapDGNerveSimplex_pullbackPair {A B C : DGCat.{v, u} R}
    (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} (x : Simplex R A.α n) (y : Simplex R B.α n)
    (hxy : (f : EnrichedFunctor _ A.α C.α).mapDGNerveSimplex x =
      (g : EnrichedFunctor _ B.α C.α).mapDGNerveSimplex y) :
    (EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).mapDGNerveSimplex
      (pullbackPair f g x y hxy) = y :=
  eq_mapDGNerveSimplex_of_joint (EnrichedCat.pullbackSnd f g) (pullbackPair f g x y hxy) y rfl
    fun i j S d hij hS hd ↦ ((EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).dgMap_apply
      _).trans (complexPullbackLift_snd _ _ _ _
        (pullbackPair_coh_cond f g x y hxy i j S d hij hS hd))

/-- Two simplices in `EnrichedCat.pullbackVCat f g` agree when their projections to `A` and `B`
agree. -/
theorem pullbackSimplex_ext {A B C : DGCat.{v, u} R} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ}
    {z₁ z₂ : Simplex R (EnrichedCat.pullbackVCat f g).α n}
    (h₁ : (EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z₁ =
      (EnrichedCat.pullbackFst f g : EnrichedFunctor _ _ A.α).mapDGNerveSimplex z₂)
    (h₂ : (EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z₁ =
      (EnrichedCat.pullbackSnd f g : EnrichedFunctor _ _ B.α).mapDGNerveSimplex z₂) : z₁ = z₂ :=
  simplex_ext_of_jointFunctors (EnrichedCat.pullbackFst f g) (EnrichedCat.pullbackSnd f g)
    (fun ha hb ↦ EnrichedCat.PullbackVCatObj.ext ha hb) pullback_dgMap_ext h₁ h₂
end DGNerve.Simplex
namespace dgNerve
/-- The image of `(pullbackFst f g, pullbackSnd f g)` under `dgNerveFunctor R` is a limit pullback
cone in `SSet`. -/
def pullbackConeIsLimit {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) :
    IsLimit (PullbackCone.mk
      ((dgNerveFunctor.{v, u} R).map (EnrichedCat.pullbackFst f g))
      ((dgNerveFunctor.{v, u} R).map (EnrichedCat.pullbackSnd f g))
      ((Functor.map_comp _ _ _).symm.trans (((dgNerveFunctor.{v, u} R).congr_map
        (EnrichedCat.pullbackIsPullback f g).w).trans (Functor.map_comp _ _ _)))) := by
  let π₁ : EnrichedFunctor _ (EnrichedCat.pullbackVCat f g).α A.α := EnrichedCat.pullbackFst f g
  let π₂ : EnrichedFunctor _ (EnrichedCat.pullbackVCat f g).α B.α := EnrichedCat.pullbackSnd f g
  refine PullbackCone.IsLimit.mk _
    (fun s ↦
      { app := fun Δ ↦ ↾fun p ↦ Simplex.pullbackPair f g (s.fst.app Δ p) (s.snd.app Δ p)
          ((EnrichedFunctor.mapDGNerve_app (f : EnrichedFunctor _ A.α C.α) _).symm.trans
            ((ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) p).trans
              (EnrichedFunctor.mapDGNerve_app (g : EnrichedFunctor _ B.α C.α) _)))
        naturality := fun Δ Δ' α ↦ by
          ext p; apply Simplex.pullbackSimplex_ext
          · exact (Simplex.pullbackFst_mapDGNerveSimplex_pullbackPair f g _ _ _).trans
              ((NatTrans.naturality_apply s.fst α p).trans ((congrArg (fun z : Simplex R A.α
                Δ.unop.len ↦ z.map α.unop.toOrderHom)
                (Simplex.pullbackFst_mapDGNerveSimplex_pullbackPair f g _ _ _)).symm.trans
                (π₁.mapDGNerveSimplex_map _ α.unop.toOrderHom).symm))
          · exact (Simplex.pullbackSnd_mapDGNerveSimplex_pullbackPair f g _ _ _).trans
              ((NatTrans.naturality_apply s.snd α p).trans ((congrArg (fun z : Simplex R B.α
                Δ.unop.len ↦ z.map α.unop.toOrderHom)
                (Simplex.pullbackSnd_mapDGNerveSimplex_pullbackPair f g _ _ _)).symm.trans
                (π₂.mapDGNerveSimplex_map _ α.unop.toOrderHom).symm)) })
    (fun s ↦ by
      ext Δ p; exact (EnrichedFunctor.mapDGNerve_app π₁ _).trans
        (Simplex.pullbackFst_mapDGNerveSimplex_pullbackPair f g _ _ _))
    (fun s ↦ by
      ext Δ p; exact (EnrichedFunctor.mapDGNerve_app π₂ _).trans
        (Simplex.pullbackSnd_mapDGNerveSimplex_pullbackPair f g _ _ _))
    (fun s m hm₁ hm₂ ↦ by
      ext Δ p; apply Simplex.pullbackSimplex_ext
      · exact (EnrichedFunctor.mapDGNerve_app π₁ _).symm.trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) p).trans
            (Simplex.pullbackFst_mapDGNerveSimplex_pullbackPair f g _ _ _).symm)
      · exact (EnrichedFunctor.mapDGNerve_app π₂ _).symm.trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) p).trans
            (Simplex.pullbackSnd_mapDGNerveSimplex_pullbackPair f g _ _ _).symm))

/-- `dgNerveFunctor R` maps `EnrichedCat.pullbackVCat f g` to a pullback square in `SSet`. -/
theorem isPullback_pullbackVCat {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback ((dgNerveFunctor.{v, u} R).map (EnrichedCat.pullbackFst f g))
      ((dgNerveFunctor.{v, u} R).map (EnrichedCat.pullbackSnd f g))
      ((dgNerveFunctor.{v, u} R).map f) ((dgNerveFunctor.{v, u} R).map g) :=
  IsPullback.of_isLimit (pullbackConeIsLimit f g)
end dgNerve
end TauCeti
end HomLimitHelpers
namespace TauCeti
noncomputable section PullbackPreservation
variable (R : Type v) [CommRing R]
/-- `dgNerveFunctor R` preserves pullbacks along any cospan `(f, g)` in `DGCat R`. -/
instance instPreservesLimitCospanDgNerveFunctor {A B C : DGCat.{v, u} R} (f : A ⟶ C) (g : B ⟶ C) :
    PreservesLimit (cospan f g) (dgNerveFunctor.{v, u} R) :=
  preservesLimit_of_preserves_limit_cone (EnrichedCat.pullbackIsLimit f g)
    ((PullbackCone.isLimitMapConeEquiv _ (dgNerveFunctor.{v, u} R)).symm
      (dgNerve.pullbackConeIsLimit f g))

/-- `dgNerveFunctor R` preserves all limits of shape `WalkingCospan`. -/
instance instPreservesLimitsOfShapeWalkingCospanDgNerveFunctor :
    PreservesLimitsOfShape WalkingCospan (dgNerveFunctor.{v, u} R) :=
  ⟨fun {K} ↦ preservesLimit_of_iso_diagram (dgNerveFunctor.{v, u} R) (diagramIsoCospan K).symm⟩

/-- `dgNerveFunctor R` preserves all finite limits. -/
instance instPreservesFiniteLimitsDgNerveFunctor :
    PreservesFiniteLimits (dgNerveFunctor.{v, u} R) :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (dgNerveFunctor.{v, u} R) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (dgNerveFunctor.{v, u} R)
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks (dgNerveFunctor.{v, u} R)

/-- `dgNerveFunctor R` preserves all finite products. -/
instance instPreservesFiniteProductsDgNerveFunctor :
    PreservesFiniteProducts (dgNerveFunctor.{v, u} R) := inferInstance
end PullbackPreservation

/-! ### 7. Naturality and low-dimensional bijectivity of the ordinary nerve comparison -/
namespace dgNerve
noncomputable section NerveComparison
variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
private lemma mapDGNerveSimplex_ofComposableArrows {D : Type u} [DGCategory R D] {n : ℕ}
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : ComposableArrows (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C) n) :
    F.mapDGNerveSimplex (Simplex.ofComposableArrows G) =
      Simplex.ofComposableArrows ((F.forget.mapComposableArrows n).obj G) := by
  refine Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  by_cases hS0 : S = ∅
  · subst hS0; obtain rfl : d = 0 := by simpa using hd
    rw [EnrichedFunctor.mapDGNerveSimplex_coh, Simplex.ofComposableArrows_coh_empty,
      Simplex.ofComposableArrows_coh_empty]
    exact (F.dgClosedHom_forget_map (G.map hij.hom)).symm
  · rw [EnrichedFunctor.mapDGNerveSimplex_coh, Simplex.ofComposableArrows_coh_of_ne_empty G hS0,
      Simplex.ofComposableArrows_coh_of_ne_empty _ hS0, map_zero]; rfl

/-- Naturality of the ordinary nerve comparison `dgNerve.fromNerve` with respect to differential
graded functors `F`. -/
@[reassoc] theorem fromNerve_naturality {D : Type u} [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    fromNerve R C ≫ F.mapDGNerve = nerveMap F.forget ≫ fromNerve R D := by
  ext ⟨Δ⟩ G; induction Δ using SimplexCategory.rec with | _ n
  exact ((EnrichedFunctor.mapDGNerve_app F ((fromNerve R C).app (op ⦋n⦌) G)).trans
    (congrArg F.mapDGNerveSimplex (fromNerve_app_apply R C G))).trans
    ((mapDGNerveSimplex_ofComposableArrows F G).trans
      ((congrArg Simplex.ofComposableArrows
        (ConcreteCategory.congr_hom (nerveMap_app F.forget (op ⦋n⦌)) G)).symm.trans
        (fromNerve_app_apply R D ((nerveMap F.forget).app (op ⦋n⦌) G)).symm))

private def toComposableArrowsOne (x : Simplex R C 1) :
    ComposableArrows (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C) 1 :=
  ComposableArrows.mk₁ (X₀ := ForgetEnrichment.of _ (x.obj 0))
    (X₁ := ForgetEnrichment.of _ (x.obj 1))
    (dgClosedHomOf R (x.coh 0 1 ∅ 0 (by decide) (empty_subset _) (by simp))
      x.coh_zero_one_mem_dgCycles)

private lemma ofComposableArrows_toComposableArrowsOne (x : Simplex R C 1) :
    Simplex.ofComposableArrows (toComposableArrowsOne x) = x := by
  have hobj : (Simplex.ofComposableArrows (toComposableArrowsOne x)).obj = x.obj := by
    ext i; fin_cases i <;> rfl
  refine Simplex.ext hobj fun i j S d hij hS hd ↦ ?_
  obtain rfl := Fin.eq_empty_of_subset_Ioo_of_le_two (by decide) hS
  obtain rfl : d = 0 := by simpa using hd
  fin_cases i <;> fin_cases j
  · rw [(Simplex.ofComposableArrows _).coh_self, x.coh_self]; rfl
  · exact (heq_of_eq (Simplex.ofComposableArrows_coh_empty (toComposableArrowsOne x) hij)).trans
      (heq_of_eq (dgClosedHom_dgClosedHomOf R _ _))
  · exact absurd hij (by decide)
  · rw [(Simplex.ofComposableArrows _).coh_self, x.coh_self]; rfl

private lemma toComposableArrowsOne_ofComposableArrows
    (G : ComposableArrows (ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) C) 1) :
    toComposableArrowsOne (Simplex.ofComposableArrows G) = G := by
  refine ComposableArrows.ext₁ rfl rfl ((Eq.trans ?_ (Category.comp_id _).symm).trans
    (Category.id_comp _).symm)
  apply dgClosedHom_injective R
  change dgClosedHom R (dgClosedHomOf R _ _) = _
  rw [dgClosedHom_dgClosedHomOf, Simplex.ofComposableArrows_coh_empty]; rfl
variable (R C)
/-- Without any degree-vanishing assumption on `C`, `(fromNerve R C).app (op ⦋0⦌)` is bijective. -/
theorem bijective_fromNerve_app_zero : Function.Bijective ((fromNerve R C).app (op ⦋0⦌)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x : (dgNerve R C).obj (op ⦋0⦌) ↦ ComposableArrows.mk₀ (ForgetEnrichment.of _ (x.obj 0)),
      fun G ↦ (congrArg (fun x : Simplex R C 0 ↦ ComposableArrows.mk₀
        (ForgetEnrichment.of _ (x.obj 0))) (fromNerve_app_apply R C G)).trans
        (ComposableArrows.ext₀ rfl),
      fun x ↦ (fromNerve_app_apply R C (Δ := op ⦋0⦌)
        (ComposableArrows.mk₀ (ForgetEnrichment.of _ (x.obj 0)))).trans (Simplex.ext_zero rfl)⟩

/-- Without any degree-vanishing assumption on `C`, `(fromNerve R C).app (op ⦋1⦌)` is bijective. -/
theorem bijective_fromNerve_app_one : Function.Bijective ((fromNerve R C).app (op ⦋1⦌)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x : (dgNerve R C).obj (op ⦋1⦌) ↦ toComposableArrowsOne x,
      fun G ↦ (congrArg toComposableArrowsOne (fromNerve_app_apply R C G)).trans
        (toComposableArrowsOne_ofComposableArrows G),
      fun x ↦ (fromNerve_app_apply R C (Δ := op ⦋1⦌) (toComposableArrowsOne x)).trans
        (ofComposableArrows_toComposableArrowsOne x)⟩

/-- Unconditional `IsIso` instance on `(fromNerve R C).app (op ⦋0⦌)`. -/
instance instIsIsoFromNerveAppZero : IsIso ((fromNerve R C).app (op ⦋0⦌)) :=
  (isIso_iff_bijective _).mpr (bijective_fromNerve_app_zero R C)

/-- Unconditional `IsIso` instance on `(fromNerve R C).app (op ⦋1⦌)`. -/
instance instIsIsoFromNerveAppOne : IsIso ((fromNerve R C).app (op ⦋1⦌)) :=
  (isIso_iff_bijective _).mpr (bijective_fromNerve_app_one R C)
end NerveComparison
end dgNerve
end TauCeti

/-! ### 8. Four-way strict Segal characterization and witnesses -/
namespace CochainComplex
private noncomputable def probeSimplexChainMap {R : Type v} [Ring R]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (m : ℕ) (w : K.X (-((m + 1 : ℕ) : ℤ))) :
    K.SimplexChainMap (m + 1) where
  val J d :=
    if h1 : J = univ ∧ d = -((m + 1 : ℕ) : ℤ) then (K.XIsoOfEq h1.2.symm).hom w
    else if h2 : J = univ.erase 0 ∧ d = -((m + 1 : ℕ) : ℤ) + 1 then
      (K.XIsoOfEq h2.2.symm).hom ((K.d (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1)).hom w)
    else 0
  val_eq_zero_of_ne J d hne := by
    split_ifs with h1 h2
    · exfalso; apply hne; rw [h1.1, h1.2, card_univ, Fintype.card_fin]; push_cast; omega
    · exfalso; apply hne
      rw [h2.1, h2.2, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]; push_cast; omega
    · rfl
  val_empty := by
    split_ifs with h1 h2
    · exact absurd h1.1 univ_nonempty.ne_empty.symm
    · exact absurd (congrArg card h2.1) (by simp)
    · rfl
  d_val J d := by
    by_cases h1 : J = univ ∧ d = -((m + 1 : ℕ) : ℤ)
    · rcases h1 with ⟨rfl, rfl⟩
      rw [dite_eq_left ⟨rfl, rfl⟩, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        ModuleCat.id_apply, sum_eq_single (0 : Fin (m + 2))]
      · have h0 : #{s ∈ (univ : Finset (Fin (m + 2))) | s < 0} = 0 := by simp
        rw [h0, Nat.cast_zero, Int.negOnePow_zero, one_smul, dite_eq_right (by simp),
          dite_eq_left ⟨rfl, rfl⟩, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
          ModuleCat.id_apply]
      · intro j _ hj0
        have hje : (univ : Finset (Fin (m + 2))).erase j ≠ univ := by simp
        have hje0 : (univ : Finset (Fin (m + 2))).erase j ≠ univ.erase 0 := fun heq ↦ hj0 <|
          absurd rfl (mem_erase.mp (heq ▸ mem_erase.mpr ⟨hj0.symm, mem_univ 0⟩)).1
        rw [dite_eq_right (fun h ↦ hje h.1), dite_eq_right (fun h ↦ hje0 h.1), smul_zero]
      · simp
    · rw [dite_eq_right h1]
      have hLHS : ((K.d d (d + 1)).hom (if h2 : J = univ.erase 0 ∧ d = -((m + 1 : ℕ) : ℤ) + 1 then
          (K.XIsoOfEq h2.2.symm).hom ((K.d (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1)).hom w)
          else 0)) = 0 := by
        split_ifs with h2
        · rcases h2 with ⟨_, rfl⟩
          have hd2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.d_comp_d
            (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1) (-((m + 1 : ℕ) : ℤ) + 1 + 1))) w
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] at hd2
          rwa [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.id_apply]
        · exact map_zero _
      rw [hLHS]; refine (sum_eq_zero fun j hj ↦ ?_).symm
      have hcard_lt : #(J.erase j) < m + 2 := by
        have := card_erase_lt_of_mem hj; have := J.card_le_univ
        rw [Fintype.card_fin] at this; omega
      have hn1 : ¬ (J.erase j = univ) := fun he ↦ by
        rw [he, card_univ, Fintype.card_fin] at hcard_lt; omega
      have hn2 : ¬ (J.erase j = univ.erase 0 ∧ d + 1 = -((m + 1 : ℕ) : ℤ) + 1) := fun h ↦ by
        have := card_erase_add_one hj
        rw [h.1, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin] at this
        exact h1 ⟨eq_univ_of_card J (by rw [Fintype.card_fin]; omega), by omega⟩
      rw [dite_eq_right (fun h ↦ hn1 h.1), dite_eq_right hn2, smul_zero]

/-- If the simplicial set `K.simplexChainMaps` of normalized simplex chain maps into a cochain
complex `K` is discrete, then `K.X d` vanishes (`Subsingleton`) in every negative degree `d < 0`. -/
theorem subsingleton_X_of_isDiscrete_simplexChainMaps {R : Type v} [Ring R]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) [K.simplexChainMaps.IsDiscrete]
    (d : ℤ) (hd : d < 0) : Subsingleton (K.X d) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = -((m + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
  have hw (w : K.X (-((m + 1 : ℕ) : ℤ))) : w = 0 := by
    let g := probeSimplexChainMap K m w
    obtain ⟨g₀, hg₀⟩ := SSet.IsDiscrete.surjective_map_const (K := K.simplexChainMaps) (m + 1) g
    let g₀' : K.SimplexChainMap 0 := g₀
    have hval := congrArg (fun x : K.SimplexChainMap (m + 1) ↦
      x.val univ (-((m + 1 : ℕ) : ℤ))) (hg₀ : g₀'.map _ = g)
    have hg_univ : g.val univ (-((m + 1 : ℕ) : ℤ)) = w := by simp [g, probeSimplexChainMap]
    have hmap_zero : (g₀'.map (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0).toOrderHom).val
        univ (-((m + 1 : ℕ) : ℤ)) = 0 := by
      rw [SimplexChainMap.map_val, ite_eq_right]; intro hc
      have hle := card_le_univ ((univ : Finset (Fin (m + 2))).image
        (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0).toOrderHom)
      simp only [card_univ, Fintype.card_fin] at hle hc; omega
    exact hg_univ.symm.trans (hval.symm.trans hmap_zero)
  exact Subsingleton.intro fun w₁ w₂ ↦ (hw w₁).trans (hw w₂).symm
end CochainComplex
namespace TauCeti
namespace dgNerve
section StrictSegalTFAE
variable (R : Type v) [CommRing R] (C : Type u) [DGCategory R C]
private lemma isIso_fromNerve_of_subsingleton_neg
    (h : ∀ (X Y : C) (d : ℤ), d < 0 → Subsingleton (DGHom R d X Y)) : IsIso (fromNerve R C) := by
  rw [← nerveIso_hom R C h]; infer_instance

private lemma subsingleton_neg_of_forall_isDiscrete_rightMappingSpace
    (h : ∀ X Y : C, SSet.IsDiscrete (((dgNerve R C).rightMappingSpace
      ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y) : SSet.{max u v})))
    (X Y : C) (d : ℤ) (hd : d < 0) : Subsingleton (DGHom R d X Y) :=
  let _ := h X Y
  have := (SSet.isDiscrete_uliftFunctor_obj_iff (dgHomComplex R X Y).simplexChainMaps).mp
    (SSet.IsDiscrete.of_iso (rightMappingSpaceIso X Y))
  CochainComplex.subsingleton_X_of_isDiscrete_simplexChainMaps (dgHomComplex R X Y) d hd

/-- `dgNerve.fromNerve R C` is an isomorphism iff all Hom complexes vanish in negative degrees. -/
theorem isIso_fromNerve_iff :
    IsIso (fromNerve R C) ↔ ∀ (X Y : C) (d : ℤ), d < 0 → Subsingleton (DGHom R d X Y) :=
  ⟨fun _ ↦ subsingleton_neg_of_forall_isDiscrete_rightMappingSpace R C fun _ _ ↦
      let _ := SSet.IsStrictSegal.of_iso (asIso (fromNerve R C)); inferInstance,
    isIso_fromNerve_of_subsingleton_neg R C⟩

/-- `dgNerve R C` is strict Segal iff all Hom complexes vanish in negative degrees. -/
theorem isStrictSegal_iff :
    (dgNerve R C).IsStrictSegal ↔ ∀ (X Y : C) (d : ℤ), d < 0 → Subsingleton (DGHom R d X Y) :=
  ⟨fun _ ↦ subsingleton_neg_of_forall_isDiscrete_rightMappingSpace R C fun _ _ ↦ inferInstance,
    fun h ↦ let _ := isIso_fromNerve_of_subsingleton_neg R C h
      SSet.IsStrictSegal.of_iso (asIso (fromNerve R C))⟩

/-- All right mapping spaces of `dgNerve R C` are discrete iff all Hom complexes vanish in
strictly negative degrees. -/
theorem forall_isDiscrete_rightMappingSpace_iff :
    (∀ X Y : C, SSet.IsDiscrete (((dgNerve R C).rightMappingSpace
      ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y) : SSet.{max u v}))) ↔
      ∀ (X Y : C) (d : ℤ), d < 0 → Subsingleton (DGHom R d X Y) :=
  ⟨subsingleton_neg_of_forall_isDiscrete_rightMappingSpace R C,
    fun h _ _ ↦ let _ := (isStrictSegal_iff R C).mpr h; inferInstance⟩

/-- **Four-way characterization of strict Segal differential graded nerves**: for any `R`-linear
differential graded category `C`, negative-degree vanishing of Hom complexes, invertibility of
`dgNerve.fromNerve R C`, `SSet.IsStrictSegal` on `dgNerve R C`, and discreteness of all right
mapping spaces of `dgNerve R C` are equivalent. -/
theorem isStrictSegal_tfae :
    List.TFAE [∀ (X Y : C) (d : ℤ), d < 0 → Subsingleton (DGHom R d X Y), IsIso (fromNerve R C),
      (dgNerve R C).IsStrictSegal, ∀ X Y : C, SSet.IsDiscrete (((dgNerve R C).rightMappingSpace
        ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y) : SSet.{max u v}))] := by
  tfae_have 1 ↔ 2 := (isIso_fromNerve_iff R C).symm
  tfae_have 1 ↔ 3 := (isStrictSegal_iff R C).symm
  tfae_have 1 ↔ 4 := (forall_isDiscrete_rightMappingSpace_iff R C).symm
  tfae_finish
end StrictSegalTFAE
end dgNerve
noncomputable section StrictSegalWitnesses
/-- Two-object carrier (`false` and `true`) for a differential graded category with nontrivial
degree-`+1` morphisms from `false` to `true` and zero morphisms in all negative degrees. -/
@[ext] structure PosDegBoolDG : Type where
  /-- Underlying `Bool` object (`false` or `true`). -/
  val : Bool
  deriving DecidableEq

/-- `PosDegBoolDG` has two distinct objects `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivialPosDegBoolDG : Nontrivial PosDegBoolDG :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg PosDegBoolDG.val h)⟩⟩

private abbrev singleComplex (R : Type v) [CommRing R] (k : ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.up ℤ) k).obj (ModuleCat.of R R)

private def zeroComplex (R : Type v) [CommRing R] : CochainComplex (ModuleCat.{v} R) ℤ where
  X _ := ModuleCat.of R PUnit; d _ _ := 0; shape _ _ _ := rfl; d_comp_d' _ _ _ _ _ := zero_comp

private def singleEquiv {R : Type v} [CommRing R] {k d : ℤ} (h : d = k) :
    (singleComplex R k).X d ≃ₗ[R] R := (((singleComplex R k).XIsoOfEq h).trans
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k (ModuleCat.of R R))).toLinearEquiv

private lemma subsingleton_singleComplex_of_ne {R : Type v} [CommRing R] {k d : ℤ} (h : d ≠ k) :
    Subsingleton ((singleComplex R k).X d) :=
  let hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) k (ModuleCat.of R R) d h
  Subsingleton.intro fun _ _ ↦ spanHom_injective (hz.eq_of_tgt _ _)

private instance instSubsingletonZeroComplex {R : Type v} [CommRing R] (d : ℤ) :
    Subsingleton ((zeroComplex R).X d) := inferInstanceAs (Subsingleton PUnit)

private def mulSingle {R : Type v} [CommRing R] {k₁ k₂ k₃ p q n : ℤ}
    (hk : k₁ + k₂ = k₃) (hpq : p + q = n) :
    (singleComplex R k₁).X p →ₗ[R] (singleComplex R k₂).X q →ₗ[R] (singleComplex R k₃).X n :=
  if hp : p = k₁ then
    if hq : q = k₂ then
      LinearMap.mk₂ R
        (fun a b ↦ (singleEquiv (by omega : n = k₃)).symm (singleEquiv hp a * singleEquiv hq b))
        (fun a₁ a₂ b ↦ by rw [map_add, add_mul, map_add])
        (fun r a b ↦ by rw [map_smul, smul_mul_assoc, map_smul])
        (fun a b₁ b₂ ↦ by rw [map_add, mul_add, map_add])
        (fun r a b ↦ by rw [map_smul, mul_smul_comm, map_smul])
    else 0
  else 0

private lemma mulSingle_assoc {R : Type v} [CommRing R]
    {k₁ k₂ k₃ pqk qrk k₄ p q r pq qr n : ℤ}
    (h12 : k₁ + k₂ = pqk) (h23 : k₂ + k₃ = qrk) (h123 : k₁ + k₂ + k₃ = k₄)
    (hpq : p + q = pq) (hqr : q + r = qr) (hpqr : p + q + r = n)
    (a : (singleComplex R k₁).X p) (b : (singleComplex R k₂).X q) (c : (singleComplex R k₃).X r) :
    mulSingle (by omega : pqk + k₃ = k₄) (by omega : pq + r = n) (mulSingle h12 hpq a b) c =
      mulSingle (by omega : k₁ + qrk = k₄) (by omega : p + qr = n) a (mulSingle h23 hqr b c) := by
  by_cases hn : n = k₄
  · by_cases hp : p = k₁
    · by_cases hq : q = k₂
      · simp [mulSingle, hp, hq, (by omega : r = k₃), (by omega : pq = pqk),
          (by omega : qr = qrk), mul_assoc]
      · by_cases hqrk : qr = qrk <;> simp [mulSingle, hp, hq, hqrk]
    · simp [mulSingle, hp]
  · exact @Subsingleton.elim _ (subsingleton_singleComplex_of_ne hn) _ _

private lemma mulSingle_id_left {R : Type v} [CommRing R] {k q : ℤ}
    (g : (singleComplex R k).X q) :
    mulSingle (zero_add k) (zero_add q) ((singleEquiv (R := R) rfl).symm 1) g = g := by
  by_cases hq : q = k
  · simp [mulSingle, hq]
  · exact @Subsingleton.elim _ (subsingleton_singleComplex_of_ne hq) _ _

private lemma mulSingle_id_right {R : Type v} [CommRing R] {k p : ℤ}
    (f : (singleComplex R k).X p) :
    mulSingle (add_zero k) (add_zero p) f ((singleEquiv (R := R) rfl).symm 1) = f := by
  by_cases hp : p = k
  · simp [mulSingle, hp]
  · exact @Subsingleton.elim _ (subsingleton_singleComplex_of_ne hp) _ _

/-- Explicit Hom-complex data on `PosDegBoolDG` with `Hom(false, false) = Hom(true, true) = R[0]`,
`Hom(false, true) = R[-1]` concentrated in cohomological degree `+1`, and `Hom(true, false) = 0`. -/
def posDegBoolDGData (R : Type v) [CommRing R] : DGCategoryData R PosDegBoolDG where
  hom X Y := match X.val, Y.val with
    | false, false | true, true => singleComplex R 0
    | false, true => singleComplex R 1 | true, false => zeroComplex R
  comp {X Y Z} p q n h := match X, Y, Z with
    | ⟨false⟩, ⟨false⟩, ⟨false⟩ | ⟨true⟩, ⟨true⟩, ⟨true⟩ => mulSingle (zero_add 0) h
    | ⟨false⟩, ⟨false⟩, ⟨true⟩ => mulSingle (zero_add 1) h
    | ⟨false⟩, ⟨true⟩, ⟨true⟩ => mulSingle (add_zero 1) h
    | ⟨false⟩, ⟨true⟩, ⟨false⟩ | ⟨true⟩, ⟨false⟩, ⟨false⟩
    | ⟨true⟩, ⟨false⟩, ⟨true⟩ | ⟨true⟩, ⟨true⟩, ⟨false⟩ => 0
  id X := match X with | ⟨false⟩ | ⟨true⟩ => (singleEquiv rfl).symm 1
  d_comp {X Y Z p q n} h f g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
      first | rfl | simp [singleComplex, HomologicalComplex.single_obj_d]
  comp_assoc {W X Y Z p q r pq qr n} hpq hqr h f g k := by
    rcases W with ⟨_ | _⟩ <;> rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      rcases Z with ⟨_ | _⟩ <;> first | exact mulSingle_assoc _ _ (by omega) hpq hqr h f g k | simp
  id_comp {X Y q} g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      first | exact mulSingle_id_left g | exact Subsingleton.elim _ _
  comp_id {X Y p} f := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      first | exact mulSingle_id_right f | exact Subsingleton.elim _ _

/-- Differential graded category instance on `PosDegBoolDG` induced by `posDegBoolDGData R`. -/
instance instDGCategoryPosDegBoolDG (R : Type v) [CommRing R] : DGCategory R PosDegBoolDG :=
  (posDegBoolDGData R).toDGCategory

/-- Linear equivalence `DGHom R 1 ⟨false⟩ ⟨true⟩ ≃ₗ[R] R` in `PosDegBoolDG`. -/
def posDegBoolDGHomOneLinearEquiv (R : Type v) [CommRing R] :
    DGHom R 1 (⟨false⟩ : PosDegBoolDG) ⟨true⟩ ≃ₗ[R] R := singleEquiv rfl

private lemma dgHomComplex_posDegBoolDG (R : Type v) [CommRing R] (X Y : PosDegBoolDG) :
    dgHomComplex R X Y = match X.val, Y.val with
      | false, false | true, true => singleComplex R 0
      | false, true => singleComplex R 1 | true, false => zeroComplex R := by
  change (posDegBoolDGData R).hom X Y = _; rw [posDegBoolDGData]
namespace dgNerve
/-- Over `ℤ`, `PosDegBoolDG` has nontrivial degree-`+1` morphisms from `⟨false⟩` to `⟨true⟩`. -/
theorem nontrivial_dgHom_one_posDegBoolDG :
    Nontrivial (DGHom ℤ 1 (⟨false⟩ : PosDegBoolDG) ⟨true⟩) :=
  (posDegBoolDGHomOneLinearEquiv ℤ).symm.injective.nontrivial

/-- Every negative-degree Hom module in `PosDegBoolDG` over `R` is subsingleton. -/
theorem subsingleton_dgHom_neg_posDegBoolDG (R : Type v) [CommRing R]
    (X Y : PosDegBoolDG) (d : ℤ) (hd : d < 0) : Subsingleton (DGHom R d X Y) := by
  change Subsingleton ((dgHomComplex R X Y).X d)
  rw [dgHomComplex_posDegBoolDG R X Y]
  rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> first
    | infer_instance
    | exact subsingleton_singleComplex_of_ne (R := R) (by omega)

/-- Positive witness for `dgNerve.isStrictSegal_tfae`: `dgNerve ℤ PosDegBoolDG` satisfies
`IsStrictSegal` while `Nontrivial (DGHom ℤ 1 ⟨false⟩ ⟨true⟩)`. -/
theorem isStrictSegal_posDegBoolDG : (dgNerve ℤ PosDegBoolDG).IsStrictSegal ∧
    Nontrivial (DGHom ℤ 1 (⟨false⟩ : PosDegBoolDG) ⟨true⟩) :=
  ⟨(isStrictSegal_iff ℤ PosDegBoolDG).mpr (subsingleton_dgHom_neg_posDegBoolDG ℤ),
    nontrivial_dgHom_one_posDegBoolDG⟩

/-- `CochainComplex (ModuleCat.{0} ℤ) ℤ` is a nontrivial object carrier (`ℤ[0] ≠ ℤ[1]`). -/
theorem nontrivial_cochainComplex_int : Nontrivial (CochainComplex (ModuleCat.{0} ℤ) ℤ) :=
  ⟨⟨singleComplex ℤ 0, singleComplex ℤ (-1), fun h ↦ by
    have : Nontrivial ((singleComplex ℤ 0).X 0) :=
      (singleEquiv (R := ℤ) (k := 0) (d := 0) rfl).symm.injective.nontrivial
    have : Subsingleton ((singleComplex ℤ 0).X 0) :=
      h ▸ subsingleton_singleComplex_of_ne (R := ℤ) (k := -1) (d := 0) (by decide)
    exact false_of_nontrivial_of_subsingleton ((singleComplex ℤ 0).X 0)⟩⟩

/-- Negative witness for `dgNerve.isStrictSegal_tfae`: the differential graded nerve
`dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)` is **not** strict Segal because `ℤ[0]` to `ℤ[1]`
carries a nonzero degree-`(-1)` cochain. -/
theorem not_isStrictSegal_cochainComplex_int :
    ¬ (dgNerve ℤ (CochainComplex (ModuleCat.{0} ℤ) ℤ)).IsStrictSegal := by
  rw [isStrictSegal_iff]; intro hneg
  let e0 := singleEquiv (R := ℤ) (k := 0) (d := 0) rfl
  let em1 := singleEquiv (R := ℤ) (k := -1) (d := -1) rfl
  let φ : (singleComplex ℤ 0).X 0 ⟶ (singleComplex ℤ (-1)).X (-1) :=
    ModuleCat.ofHom (em1.symm.toLinearMap.comp e0.toLinearMap)
  have h0c : (0 : DGHom ℤ (-1) (singleComplex ℤ 0) (singleComplex ℤ (-1))) =
      CochainComplex.HomComplex.Cochain.single φ (-1) :=
    @Subsingleton.elim _ (hneg _ _ (-1) (by decide)) _ _
  have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (CochainComplex.HomComplex.Cochain.congr_v h0c 0 (-1) (by omega))) (e0.symm 1)
  rw [CochainComplex.HomComplex.Cochain.zero_v,
    CochainComplex.HomComplex.Cochain.single_v φ (-1) (by omega)] at hv
  change (0 : (singleComplex ℤ (-1)).X (-1)) = em1.symm (e0 (e0.symm 1)) at hv
  simpa using congrArg em1 hv
end dgNerve
end StrictSegalWitnesses
end TauCeti
