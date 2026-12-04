/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BundleDetIso
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.Topology.KrullDimension.Basic

/-!
# Vector-bundle degree equals determinant degree on a regular proper curve

This module proves that on a proper integral curve `C` over a field `k` whose codimension-one
local rings are discrete valuation rings, the Euler-characteristic degree of any vector bundle `E`
of constant rank `r` equals the degree of its determinant line bundle `det E = ⋀^r E`:

`E.vectorBundleDegree k = ((FiniteLocallyFreeSheaf.determinant C r).obj E).eulerDegree k`.

## Proof outline

We induct on the rank `r`:
1. **`r = 0`**: Every rank-`0` bundle is zero, isomorphic to `FixedRank.free C 0`, and its
   determinant is trivial (`determinantZeroIso`).
2. **`r + 1`**:
   - Pick a codimension-one point `y` of `C`, giving a positive-degree line bundle
     `L₀ := (WeilDivisor.ofPoint y).toInvertibleSheaf`.
   - Twist `E` by `L₀^n` for `n` large so `χ(E ⊗ L₀^n) > 0`, producing a nonzero morphism
     `s : L₁ ⟶ E` from an invertible sheaf `L₁`.
   - Saturate `s` by letting `ξ : Spec κ(η) ⟶ C` be the generic-point morphism,
     `Q₀ := cokernel s`, `φ := cokernel.π s ≫ unit.app Q₀ : E ⟶ ξ_* ξ^* Q₀`,
     `L := ker φ`, `Q := im φ`.
   - Both `L` and `Q` are finite-type quasi-coherent sheaves with torsion-free stalks over the PIDs
     `𝒪_{C, x}`, hence locally free by `isFiniteLocallyFree_of_flat_stalks`, fitting into a short
     exact sequence `0 → L → E → Q → 0` of ranks `1`, `r + 1`, `r`.
   - Combine `FixedRank.vectorBundleDegree_add_of_shortExact_of_isCurveOver`,
     `determinantShortExactIso`, `LineBundleClass.eulerDegree_mul`, and the induction hypothesis.

## Main declarations

* `TauCeti.AlgebraicGeometry.vectorBundleDegree_eq_eulerDegree_determinant`: equality of the
  Euler-characteristic degree of a constant-rank vector bundle and the degree of its determinant
  line bundle on a regular proper curve.
* `TauCeti.AlgebraicGeometry.modStalkMap`, `TauCeti.AlgebraicGeometry.modStalkMap_germ`,
  `TauCeti.AlgebraicGeometry.modStalkMap_comp`,
  `TauCeti.AlgebraicGeometry.sectionsFunctor_map_injective_of_mono`,
  `TauCeti.AlgebraicGeometry.exists_codimensionOnePoint_of_isCurveOver`,
  `TauCeti.AlgebraicGeometry.isTorsionFree_of_isLocalizedModule`,
  `TauCeti.AlgebraicGeometry.primeIdealOf_genericPoint_eq_bot`,
  `TauCeti.AlgebraicGeometry.finrank_stalk_genericPoint_eq_rank`,
  `TauCeti.AlgebraicGeometry.stalkMap_exact_of_cokernel`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-! ### Stalk maps and section-level injectivity of morphisms of `𝒪_X`-modules -/

/-- The `𝒪_{X, x}`-linear map on stalks induced by a morphism `f : M ⟶ N` of
`𝒪_X`-modules. -/
def modStalkMap {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (x : X) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.mapPresheaf
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, b, rfl⟩ := M.presheaf.exists_germ_eq m
    let W : X.Opens := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    have ha : X.presheaf.germ U x hxU a = X.presheaf.germ W x hxW
        (X.presheaf.map (homOfLE inf_le_left).op a) :=
      (X.presheaf.germ_res_apply (homOfLE inf_le_left) x hxW a).symm
    have hb : M.presheaf.germ V x hxV b = M.presheaf.germ W x hxW
        (M.presheaf.map (homOfLE inf_le_right).op b) :=
      (M.presheaf.germ_res_apply (homOfLE inf_le_right) x hxW b).symm
    rw [ha, hb, ← M.germ_smul x W hxW]
    let g : M.presheaf.stalk x → N.presheaf.stalk x :=
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.mapPresheaf
    have hg (m' : Γ(M, W)) :
        g (M.presheaf.germ W x hxW m') = N.presheaf.germ W x hxW (f.app W m') :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f.mapPresheaf m'
    change g (M.presheaf.germ W x hxW _) =
      X.presheaf.germ W x hxW _ • g (M.presheaf.germ W x hxW _)
    rw [hg, hg, Scheme.Modules.Hom.app_smul, N.germ_smul x W hxW]

/-- Naturality of `modStalkMap` with respect to germs on any open neighborhood of `x`. -/
lemma modStalkMap_germ {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (x : X) (hx : x ∈ U) (m : Γ(M, U)) :
    modStalkMap f x (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (f.app U m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf m

/-- Functoriality of `modStalkMap` with respect to composition. -/
lemma modStalkMap_comp {X : Scheme.{u}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) (x : X)
    (m : M.presheaf.stalk x) :
    modStalkMap (f ≫ g) x m = modStalkMap g x (modStalkMap f x m) := by
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (f ≫ g).mapPresheaf) m = _
  rw [show (f ≫ g).mapPresheaf = f.mapPresheaf ≫ g.mapPresheaf from Functor.map_comp _ f g,
    Functor.map_comp]
  rfl

/-- Monomorphisms of `𝒪_X`-modules are injective on sections over every open subset `U`. -/
lemma sectionsFunctor_map_injective_of_mono {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Function.Injective ((sectionsFunctor U).map f).hom := by
  have : Mono (C := SheafOfModules X.ringCatSheaf) f := inferInstanceAs (Mono (C := X.Modules) f)
  have := (SheafOfModules.evaluation X.ringCatSheaf (op U)).map_mono f
  exact (ModuleCat.mono_iff_injective _).mp this

/-- A proper integral curve over `k` has at least one codimension-one point. -/
theorem exists_codimensionOnePoint_of_isCurveOver (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k] :
    Nonempty (CodimensionOnePoint C) := by
  by_contra h
  have hall : ∀ x : C, Order.coheight x = 0 := by
    intro x
    have hle : Order.coheight x ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k) x
    by_contra hne
    have h1 : Order.coheight x = 1 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        exact hne (Order.lt_one_iff.mp hlt)
      · exact heq
    exact h ⟨⟨x, h1⟩⟩
  have hsup : ⨆ x : C, (Order.coheight x : WithBot ℕ∞) ≤ 0 := iSup_le fun x ↦ by
    rw [hall x]; rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight,
    Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at hsup
  exact absurd hsup (by decide)

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [C.IsCurveOver k]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-! ### Stalks and positive-degree line bundles on a regular proper curve -/

include k in
/-- Every stalk of a regular proper curve is a principal ideal domain (the function field at the
generic point, or a discrete valuation ring at every closed point). -/
private theorem isPrincipalIdealRing_and_isDomain_stalk (x : C) :
    IsPrincipalIdealRing (C.presheaf.stalk x) ∧ IsDomain (C.presheaf.stalk x) := by
  by_cases hx : x = genericPoint C
  · subst hx
    let : Field (C.presheaf.stalk (genericPoint C)) := inferInstanceAs (Field C.functionField)
    exact ⟨inferInstance, inferInstance⟩
  · have hco : Order.coheight x = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le).mpr hx
    have : IsDiscreteValuationRing (C.presheaf.stalk x) :=
      ‹∀ y : CodimensionOnePoint C,
        IsDiscreteValuationRing (C.presheaf.stalk y.1)› ⟨x, hco⟩
    exact ⟨inferInstance, inferInstance⟩

/-- The trivial invertible sheaf `𝒪_C` is of finite type. -/
private lemma isFiniteType_trivial_obj (X : Scheme.{u}) :
    (InvertibleSheaf.trivial X).obj.IsFiniteType := by
  have h : ((InvertibleSheaf.toFixedRankOne X).obj (InvertibleSheaf.trivial X)).obj.obj =
      (InvertibleSheaf.trivial X).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  rw [← h]
  infer_instance

/-- Repeated tensor power of an invertible sheaf. -/
private def invertiblePow (L : InvertibleSheaf C) : ℕ → InvertibleSheaf C
  | 0 => InvertibleSheaf.trivial C
  | n + 1 => InvertibleSheaf.tensorProduct (invertiblePow L n) L

private lemma eulerDegree_invertiblePow (L : InvertibleSheaf C) (n : ℕ) :
    (invertiblePow L n).eulerDegree k = (n : ℤ) * L.eulerDegree k := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  have : (InvertibleSheaf.trivial C).obj.IsFiniteType := isFiniteType_trivial_obj C
  have := finiteDimensional_cohomology_of_isCurveOver k (InvertibleSheaf.trivial C).obj 1
  induction n with
  | zero =>
    simp [invertiblePow, InvertibleSheaf.eulerDegree_trivial]
  | succ n ih =>
    change (InvertibleSheaf.tensorProduct (invertiblePow L n) L).eulerDegree k = _
    rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
      LineBundleClass.eulerDegree_mul k (Scheme.IsCurveOver.coheight_le_one (k := k)),
      LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk, ih]
    push_cast
    ring

/-- On a regular proper curve `C`, there exists a line bundle of strictly positive degree. -/
private theorem exists_pos_eulerDegree_invertibleSheaf :
    ∃ L₀ : InvertibleSheaf C, 0 < L₀.eulerDegree k := by
  obtain ⟨y⟩ := exists_codimensionOnePoint_of_isCurveOver k (C := C)
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  have : (InvertibleSheaf.trivial C).obj.IsFiniteType := isFiniteType_trivial_obj C
  have := finiteDimensional_cohomology_of_isCurveOver k (InvertibleSheaf.trivial C).obj 1
  have hX : ∀ z : C, Order.coheight z ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  let D : SchemeWeilDivisor C := WeilDivisor.ofPoint y
  let L₀ : InvertibleSheaf C := SchemeWeilDivisor.toInvertibleSheaf hX D
  refine ⟨L₀, ?_⟩
  have hdeg : L₀.eulerDegree k = SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) D :=
    InvertibleSheaf.eulerDegree_eq_relativeDegree k hX
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX D))
  rw [hdeg, SchemeWeilDivisor.relativeDegree_ofPoint]
  have hclosed : IsClosed ({(y : C)} : Set C) :=
    TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hX y.property
  have hne : (C ↘ Spec (.of k)).residueDegree y ≠ 0 :=
    Scheme.Hom.residueDegree_ne_zero_of_isClosed _ hclosed
  omega

include k in
/-- Every vector bundle of positive rank on a regular proper curve admits a nonzero morphism from
some invertible sheaf. -/
private theorem exists_nonzero_hom_invertible {r : ℕ} (E : FixedRank C (r + 1)) :
    ∃ (L : InvertibleSheaf C) (s : L.obj ⟶ E.obj.obj), s ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := exists_pos_eulerDegree_invertibleSheaf k (C := C)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr
      (by exact_mod_cast (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le)
  have : (InvertibleSheaf.trivial C).obj.IsFiniteType := isFiniteType_trivial_obj C
  have := finiteDimensional_cohomology_of_isCurveOver k (InvertibleSheaf.trivial C).obj 0
  have := finiteDimensional_cohomology_of_isCurveOver k (InvertibleSheaf.trivial C).obj 1
  have := finiteDimensional_cohomology_of_isCurveOver k E.obj.obj 0
  have := finiteDimensional_cohomology_of_isCurveOver k E.obj.obj 1
  let base : ℤ := E.vectorBundleDegree k + ((r + 1 : ℕ) : ℤ) *
    eulerCharBelow k C (InvertibleSheaf.trivial C).obj 2
  obtain ⟨n, hn⟩ :
      ∃ n : ℕ, 0 < base + ((r + 1 : ℕ) : ℤ) * ((n : ℤ) * L₀.eulerDegree k) := by
    let m : ℕ := Int.toNat (max 0 (1 - base))
    refine ⟨m, ?_⟩
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
    have h1 : (1 - base : ℤ) ≤ (m : ℤ) := by dsimp only [m]; omega
    have h2 : (1 : ℤ) ≤ L₀.eulerDegree k := by omega
    have h3 : (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by omega
    have h4 : (m : ℤ) ≤ (m : ℤ) * L₀.eulerDegree k := by nlinarith
    have h5 : (m : ℤ) * L₀.eulerDegree k ≤
        ((r + 1 : ℕ) : ℤ) * ((m : ℤ) * L₀.eulerDegree k) := by
      nlinarith
    linarith
  let L : InvertibleSheaf C := invertiblePow L₀ n
  have hχ : 0 < eulerCharBelow k C (E.twist L).obj.obj 2 := by
    have htw := FixedRank.vectorBundleDegree_twist k E L
    rw [FixedRank.vectorBundleDegree_def, eulerDegree_invertiblePow k L₀ n] at htw
    have : eulerCharBelow k C (E.twist L).obj.obj 2 =
        base + ((r + 1 : ℕ) : ℤ) * ((n : ℤ) * L₀.eulerDegree k) := by
      dsimp only [base]
      linarith
    linarith
  rw [FixedRank.twist_obj_obj, eulerCharBelow_two] at hχ
  have hH0_pos : 0 < Module.finrank k (Scheme.Modules.Cohomology (E.obj.obj ⊗ L.obj) 0) := by
    omega
  have hH0_nontriv : Nontrivial (Scheme.Modules.Cohomology (E.obj.obj ⊗ L.obj) 0) :=
    Module.nontrivial_of_finrank_pos hH0_pos
  obtain ⟨c, hc⟩ := exists_ne (0 : Scheme.Modules.Cohomology (E.obj.obj ⊗ L.obj) 0)
  let σ : Γ(E.obj.obj ⊗ L.obj, ⊤) :=
    (Scheme.Modules.cohomologyZeroEquiv (E.obj.obj ⊗ L.obj)) c
  have hσ : σ ≠ 0 :=
    fun h ↦ hc ((Scheme.Modules.cohomologyZeroEquiv _).injective (h.trans (map_zero _).symm))
  let t : (𝟙_ C.Modules) ⟶ E.obj.obj ⊗ L.obj := (E.obj.obj ⊗ L.obj).unitHomEquivTop.symm σ
  have ht : t ≠ 0 := fun h ↦ hσ (by
    have := congrArg (E.obj.obj ⊗ L.obj).unitHomEquivTop h
    rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_zero] at this
    exact this)
  let evIso : L.obj ⊗ L.dual.obj ≅ 𝟙_ C.Modules :=
    (InvertibleSheaf.tensorProductObjIso L L.dual).symm ≪≫
      ((SheafOfModules.isInvertible C).ι.mapIso (InvertibleSheaf.tensorDualIso L)) ≪≫
      InvertibleSheaf.trivialObjIsoUnit C
  let s : L.dual.obj ⟶ E.obj.obj :=
    (λ_ L.dual.obj).inv ≫ (t ▷ L.dual.obj) ≫ (α_ E.obj.obj L.obj L.dual.obj).hom ≫
      (E.obj.obj ◁ evIso.hom) ≫ (ρ_ E.obj.obj).hom
  refine ⟨L.dual, s, fun hs ↦ ht ?_⟩
  have htd : t ▷ L.dual.obj = 0 := by
    have h1 : (λ_ L.dual.obj).inv ≫ (t ▷ L.dual.obj) ≫
        ((α_ E.obj.obj L.obj L.dual.obj).hom ≫
          (E.obj.obj ◁ evIso.hom) ≫ (ρ_ E.obj.obj).hom) = 0 := by
      simpa only [Category.assoc] using hs
    have h2 : t ▷ L.dual.obj ≫
        ((α_ E.obj.obj L.obj L.dual.obj).hom ≫
          (E.obj.obj ◁ evIso.hom) ≫ (ρ_ E.obj.obj).hom) = 0 := by
      simpa using congrArg ((λ_ L.dual.obj).hom ≫ ·) h1
    have : IsIso ((α_ E.obj.obj L.obj L.dual.obj).hom ≫
        (E.obj.obj ◁ evIso.hom) ≫ (ρ_ E.obj.obj).hom) := by
      infer_instance
    exact (cancel_mono _).mp (h2.trans zero_comp.symm)
  let : MonoidalPreadditive C.Modules := TauCeti.SheafOfModules.monoidalPreadditive C.sheaf
  let eLL : L.dual.obj ⊗ L.obj ≅ 𝟙_ C.Modules := β_ L.dual.obj L.obj ≪≫ evIso
  have htdL : (t ▷ L.dual.obj) ▷ L.obj = 0 := by
    rw [htd, MonoidalPreadditive.zero_whiskerRight]
  have hnat : (α_ _ _ _).hom ≫ (t ▷ (L.dual.obj ⊗ L.obj)) =
      ((t ▷ L.dual.obj) ▷ L.obj) ≫ (α_ _ _ _).hom :=
    (MonoidalCategory.associator_naturality_left t L.dual.obj L.obj).symm
  have h1 : t ▷ (L.dual.obj ⊗ L.obj) = 0 := by
    rw [htdL, zero_comp] at hnat
    simpa using congrArg ((α_ _ _ _).inv ≫ ·) hnat
  have h2 : t ▷ (𝟙_ C.Modules) = 0 := by
    have h3 : (𝟙_ C.Modules ◁ eLL.inv) ≫ (t ▷ (L.dual.obj ⊗ L.obj)) ≫
        ((E.obj.obj ⊗ L.obj) ◁ eLL.hom) = t ▷ (𝟙_ C.Modules) := by
      rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    rw [h1, zero_comp, comp_zero] at h3
    exact h3.symm
  have h3 : (ρ_ (𝟙_ C.Modules)).inv ≫ (t ▷ (𝟙_ C.Modules)) ≫
      (ρ_ (E.obj.obj ⊗ L.obj)).hom = t := by
    rw [MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h2, zero_comp, comp_zero] at h3
  exact h3.symm

/-! ### Helper lemmas for localization and generic stalks -/

/-- Localization of a torsion-free module over an integral domain at a multiplicative submonoid
not containing `0` is torsion-free. -/
lemma isTorsionFree_of_isLocalizedModule
    {A : Type u} [CommRing A] [IsDomain A]
    {S : Submonoid A} (h0 : (0 : A) ∉ S)
    {R : Type u} [CommRing R] [Algebra A R] [IsLocalization S R]
    {M : Type u} [AddCommGroup M] [Module A M] [Module.IsTorsionFree A M]
    {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N]
    (f : M →ₗ[A] N) [IsLocalizedModule S f] :
    Module.IsTorsionFree R N := by
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors (M := S) R fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero fun h ↦ h0 (h ▸ hs)
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r n hrn ↦ ?_
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S r
  obtain ⟨⟨m, t⟩, ht⟩ := IsLocalizedModule.surj S f n
  have h1 : f (a • m) = 0 := by
    calc f (a • m) = a • f m := f.map_smul a m
      _ = (algebraMap A R a) • f m := (algebraMap_smul R a (f m)).symm
      _ = (r * algebraMap A R s) • (t • n) := by rw [← hs, ← ht]
      _ = (r * algebraMap A R s) • ((algebraMap A R (t : A)) • n) := by
        rw [Submonoid.smul_def, ← algebraMap_smul R (t : A) n]
      _ = ((algebraMap A R s) * (algebraMap A R (t : A))) • (r • n) := by
        rw [smul_smul, smul_smul]; ring_nf
      _ = 0 := by rw [hrn, smul_zero]
  have h2 : f (a • m) = f 0 := h1.trans f.map_zero.symm
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_iff_exists S f).mp h2
  rw [smul_zero, Submonoid.smul_def, smul_smul] at hu
  rcases smul_eq_zero.mp hu with hua | hm0
  · left
    have hu0 : (u : A) ≠ 0 := fun h ↦ h0 (h ▸ u.2)
    have ha0 : a = 0 := (mul_eq_zero.mp hua).resolve_left hu0
    rw [ha0, map_zero] at hs
    have hsu : IsUnit (algebraMap A R s) := IsLocalization.map_units R s
    exact hsu.mul_left_eq_zero.mp hs
  · right
    rw [hm0, map_zero] at ht
    have htu : IsUnit (algebraMap A R t) := IsLocalization.map_units R t
    have htn : (algebraMap A R (t : A)) • n = 0 := by
      rwa [algebraMap_smul, ← Submonoid.smul_def]
    exact htu.smul_eq_zero.mp htn

/-- On an integral scheme, the prime ideal corresponding to the generic point in any nonempty
affine open `U` is `⊥`. -/
lemma primeIdealOf_genericPoint_eq_bot {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) (hηU : genericPoint X ∈ U) :
    (hU.primeIdealOf ⟨genericPoint X, hηU⟩).asIdeal = ⊥ := by
  have : Nonempty U := ⟨⟨genericPoint X, hηU⟩⟩
  let p₀ : PrimeSpectrum Γ(X, U) := ⟨⊥, Ideal.isPrime_bot⟩
  let p₀' : Spec Γ(X, U) := p₀
  have hspec : genericPoint X ⤳ hU.fromSpec p₀' := genericPoint_specializes _
  have hfg : hU.fromSpec (hU.primeIdealOf ⟨genericPoint X, hηU⟩) = genericPoint X :=
    hU.fromSpec_primeIdealOf ⟨genericPoint X, hηU⟩
  rw [← hfg] at hspec
  have hle : hU.primeIdealOf ⟨genericPoint X, hηU⟩ ≤ p₀ :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr
      (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp hspec)
  exact le_antisymm hle bot_le

/-- On an integral scheme, the stalk rank of a finite locally free sheaf at the generic point
equals the vector-space dimension of its generic stalk over the function field. -/
lemma finrank_stalk_genericPoint_eq_rank {X : Scheme.{u}} [IsIntegral X]
    (F : FiniteLocallyFreeSheaf X) :
    let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
    Module.finrank (X.presheaf.stalk (genericPoint X))
      (F.obj.presheaf.stalk (genericPoint X)) = F.rank (genericPoint X) := by
  let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have hV' : IsAffineOpen V := hV
  have : IsOpenImmersion hV'.fromSpec := hV'.isOpenImmersion_fromSpec
  let xη : V := ⟨genericPoint X, hηV⟩
  let : Algebra Γ(X, V) (X.presheaf.stalk xη.1) := X.presheaf.algebra_section_stalk xη
  let : Module Γ(X, V) (F.obj.presheaf.stalk xη.1) := F.obj.moduleSectionStalk xη
  let : IsScalarTower Γ(X, V) (X.presheaf.stalk xη.1) (F.obj.presheaf.stalk xη.1) :=
    F.obj.isScalarTower_sectionStalk xη
  let p : Spec Γ(X, V) := hV'.primeIdealOf xη
  have hlocK : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk xη.1) :=
    hV'.isLocalization_stalk xη
  have hlocF : IsLocalizedModule p.asIdeal.primeCompl (F.obj.germₗ xη) :=
    F.obj.isLocalizedModule_germₗ xη hV'
  let ePull : (restrictFunctor hV'.fromSpec).obj F.obj ≅
      ((FiniteLocallyFreeSheaf.pullback hV'.fromSpec).obj F).obj :=
    (restrictFunctorIsoPullback hV'.fromSpec).app F.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hV'.fromSpec F).symm
  let F' : FiniteLocallyFreeSheaf (Spec Γ(X, V)) :=
    ⟨(restrictFunctor hV'.fromSpec).obj F.obj,
      (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, V))).prop_of_iso
        ePull.symm ((FiniteLocallyFreeSheaf.pullback hV'.fromSpec).obj F).property⟩
  have hfp := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ F'
  let eΓ : Γ(F.obj, V) ≃ₗ[Γ(X, V)] moduleSpecΓFunctor.obj F'.obj :=
    F.obj.fromSpecSectionsEquiv hV'
  have : Module.Finite Γ(X, V) (moduleSpecΓFunctor.obj F'.obj) := hfp.1
  have : Module.Projective Γ(X, V) (moduleSpecΓFunctor.obj F'.obj) := hfp.2
  have : Module.Finite Γ(X, V) Γ(F.obj, V) := Module.Finite.equiv eΓ.symm
  have : Module.Projective Γ(X, V) Γ(F.obj, V) := Module.Projective.of_equiv eΓ.symm
  have hF_rank : F.rank (genericPoint X) = Module.rankAtStalk Γ(F.obj, V) p := by
    have hr1 : F'.rank p = F.rank (hV'.fromSpec p) := by
      have h := congrArg (fun q : LocallyConstant _ ℕ ↦ q p)
        (FiniteLocallyFreeSheaf.rank_eq_of_iso
          (E := F') (F := (FiniteLocallyFreeSheaf.pullback hV'.fromSpec).obj F) ePull)
      exact h.trans (FiniteLocallyFreeSheaf.rank_pullback_apply hV'.fromSpec F p)
    have hpη : hV'.fromSpec p = genericPoint X := hV'.fromSpec_primeIdealOf xη
    rw [hpη] at hr1
    rw [← hr1, FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk]
    let eLoc :
        LocalizedModule p.asIdeal.primeCompl Γ(F.obj, V) ≃ₗ[Localization.AtPrime p.asIdeal]
          LocalizedModule p.asIdeal.primeCompl (moduleSpecΓFunctor.obj F'.obj) :=
      LinearEquiv.ofLinearMap
        (LocalizedModule.map p.asIdeal.primeCompl eΓ.toLinearMap)
        (LocalizedModule.map p.asIdeal.primeCompl eΓ.symm.toLinearMap)
        (by ext m; induction m using LocalizedModule.induction_on with | h x s => simp)
        (by ext m; induction m using LocalizedModule.induction_on with | h x s => simp)
    exact eLoc.finrank_eq.symm
  rw [hF_rank]
  let L := Localization.AtPrime p.asIdeal
  let eAlg : L ≃ₐ[Γ(X, V)] X.presheaf.stalk xη.1 :=
    IsLocalization.algEquiv p.asIdeal.primeCompl L (X.presheaf.stalk xη.1)
  let eR : L ≃+* X.presheaf.stalk xη.1 := eAlg.toRingEquiv
  have : Module.Finite (X.presheaf.stalk xη.1) (F.obj.presheaf.stalk xη.1) :=
    Module.Finite.equiv (F.obj.isBaseChange_germₗ xη hV').equiv
  have : Nontrivial L := eR.symm.injective.nontrivial
  let g1 : LocalizedModule p.asIdeal.primeCompl Γ(F.obj, V) ≃ₗ[Γ(X, V)]
      F.obj.presheaf.stalk xη.1 :=
    IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Γ(F.obj, V))
      (F.obj.germₗ xη)
  have hg1_smul (r : L) (m : LocalizedModule p.asIdeal.primeCompl Γ(F.obj, V)) :
      g1 (r • m) = eR r • g1 m := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.asIdeal.primeCompl r
    have hsr : eR r * algebraMap Γ(X, V) (X.presheaf.stalk xη.1) s =
        algebraMap Γ(X, V) (X.presheaf.stalk xη.1) a := by
      have := congrArg eAlg hs
      rw [map_mul, eAlg.commutes, eAlg.commutes] at this
      exact this
    have hsu : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk xη.1) s) :=
      IsLocalization.map_units (X.presheaf.stalk xη.1) s
    refine (hsu.smul_left_cancel).mp ?_
    calc (algebraMap Γ(X, V) (X.presheaf.stalk xη.1) s) • g1 (r • m)
        = g1 ((s : Γ(X, V)) • (r • m)) := by
          rw [algebraMap_smul, ← g1.map_smul]
      _ = g1 ((r * algebraMap Γ(X, V) L s) • m) := by
          congr 1; rw [← algebraMap_smul L, smul_smul, mul_comm]
      _ = g1 ((algebraMap Γ(X, V) L a) • m) := by rw [hs]
      _ = g1 (a • m) := by rw [algebraMap_smul]
      _ = a • g1 m := g1.map_smul a m
      _ = (algebraMap Γ(X, V) (X.presheaf.stalk xη.1) a) • g1 m :=
          (algebraMap_smul (X.presheaf.stalk xη.1) a (g1 m)).symm
      _ = (eR r * algebraMap Γ(X, V) (X.presheaf.stalk xη.1) s) • g1 m := by rw [hsr]
      _ = (algebraMap Γ(X, V) (X.presheaf.stalk xη.1) s) • (eR r • g1 m) := by
          rw [mul_comm, mul_smul]
  let b := Module.Free.chooseBasis (X.presheaf.stalk xη.1) (F.obj.presheaf.stalk xη.1)
  let ι := Module.Free.ChooseBasisIndex (X.presheaf.stalk xη.1) (F.obj.presheaf.stalk xη.1)
  have : Fintype ι := inferInstance
  let eFinsuppL : LocalizedModule p.asIdeal.primeCompl Γ(F.obj, V) ≃ₗ[L] (ι →₀ L) :=
    { toFun := fun m ↦ (b.repr (g1 m)).mapRange eR.symm (map_zero eR.symm)
      invFun := fun f ↦ g1.symm (b.repr.symm (f.mapRange eR (map_zero eR)))
      left_inv := fun m ↦ by
        have hmr : ((b.repr (g1 m)).mapRange eR.symm (map_zero eR.symm)).mapRange eR
            (map_zero eR) = b.repr (g1 m) := by
          ext i
          simp [eR.apply_symm_apply]
        dsimp only
        rw [hmr, b.repr.symm_apply_apply, g1.symm_apply_apply]
      right_inv := fun f ↦ by
        ext i
        simp [g1.apply_symm_apply, eR.symm_apply_apply]
      map_add' := fun m₁ m₂ ↦ by
        ext i; simp [map_add]
      map_smul' := fun r m ↦ by
        ext i
        simp [hg1_smul, _root_.map_smul, eR.symm_apply_apply] }
  have h1 : Module.finrank (X.presheaf.stalk xη.1) (F.obj.presheaf.stalk xη.1) =
      Fintype.card ι := Module.finrank_eq_card_basis b
  have h2 : Module.rankAtStalk Γ(F.obj, V) p = Fintype.card ι := by
    change Module.finrank L (LocalizedModule p.asIdeal.primeCompl Γ(F.obj, V)) = _
    rw [eFinsuppL.finrank_eq, Module.finrank_finsupp_self]
  exact h1.trans h2.symm

/-- On an affine open `V`, sections of a morphism `f` and its cokernel projection form an exact
sequence of `Γ(X, V)`-modules. -/
private lemma sections_exact_of_cokernel {X : Scheme.{u}} {M₁ M₂ : X.Modules}
    [M₁.IsQuasicoherent] [M₂.IsQuasicoherent] (f : M₁ ⟶ M₂)
    {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Exact
      ((((sectionsFunctor V).map f).hom : Γ(M₁, V) →ₗ[Γ(X, V)] Γ(M₂, V)))
      ((((sectionsFunctor V).map (cokernel.π f)).hom :
        Γ(M₂, V) →ₗ[Γ(X, V)] Γ(cokernel f, V))) := by
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let R := Γ(X, V)
  let M₁' := (restrictFunctor hV.fromSpec).obj M₁
  let M₂' := (restrictFunctor hV.fromSpec).obj M₂
  let f' := (restrictFunctor hV.fromSpec).map f
  have : M₁'.IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec M₁
  have : M₂'.IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec M₂
  let fΓ : moduleSpecΓFunctor.obj M₁' ⟶ moduleSpecΓFunctor.obj M₂' :=
    moduleSpecΓFunctor.map f'
  let eCok : (restrictFunctor hV.fromSpec).obj (cokernel f) ≅ cokernel f' :=
    PreservesCokernel.iso (restrictFunctor hV.fromSpec) f
  let eTilde : (tilde.functor R).obj (cokernel fΓ) ≅ cokernel f' := tildeCokernelIso f'
  let eΓ : moduleSpecΓFunctor.obj ((restrictFunctor hV.fromSpec).obj (cokernel f)) ≅
      cokernel fΓ :=
    moduleSpecΓFunctor.mapIso eCok ≪≫
      moduleSpecΓFunctor.mapIso eTilde.symm ≪≫
      ((tilde.toTildeΓNatIso (R := R)).app (cokernel fΓ)).symm
  let fV : Γ(M₁, V) →ₗ[R] Γ(M₂, V) := ((sectionsFunctor V).map f).hom
  let πV : Γ(M₂, V) →ₗ[R] Γ(cokernel f, V) := ((sectionsFunctor V).map (cokernel.π f)).hom
  let e₁ : Γ(M₁, V) ≃ₗ[R] moduleSpecΓFunctor.obj M₁' := M₁.fromSpecSectionsEquiv hV
  let e₂ : Γ(M₂, V) ≃ₗ[R] moduleSpecΓFunctor.obj M₂' := M₂.fromSpecSectionsEquiv hV
  let e₃ : Γ(cokernel f, V) ≃ₗ[R] ((cokernel fΓ : ModuleCat.{u} R) : Type u) :=
    ((cokernel f).fromSpecSectionsEquiv hV).trans eΓ.toLinearEquiv
  have hnat_f (a : Γ(M₁, V)) : fΓ.hom (e₁ a) = e₂ (fV a) :=
    Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality M₁ f hV a
  have hcomm : moduleSpecΓFunctor.map ((restrictFunctor hV.fromSpec).map (cokernel.π f)) ≫
      eΓ.hom = cokernel.π fΓ := by
    have h1 : (restrictFunctor hV.fromSpec).map (cokernel.π f) ≫ eCok.hom = cokernel.π f' :=
      PreservesCokernel.π_iso_hom (restrictFunctor hV.fromSpec) f
    let ε₂ : (tilde.functor R).obj (moduleSpecΓFunctor.obj M₂') ⟶ M₂' :=
      (tilde.adjunction (R := R)).counit.app M₂'
    have hfac : ε₂ ≫ cokernel.π f' =
        (tilde.functor R).map (cokernel.π fΓ) ≫ eTilde.hom :=
      (Scheme.Modules.map_π_comp_tildeCokernelIso_hom f').symm
    have h2 : ε₂ ≫ (cokernel.π f' ≫ eTilde.inv) =
        (tilde.functor R).map (cokernel.π fΓ) := by
      rw [← Category.assoc, hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h3 : (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M₂') ≫
        moduleSpecΓFunctor.map ε₂ = 𝟙 _ :=
      (tilde.adjunction (R := R)).right_triangle_components M₂'
    have h4 : cokernel.π fΓ ≫ ((tilde.toTildeΓNatIso (R := R)).app (cokernel fΓ)).hom =
        (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M₂') ≫
          moduleSpecΓFunctor.map ((tilde.functor R).map (cokernel.π fΓ)) :=
      (tilde.adjunction (R := R)).unit.naturality (cokernel.π fΓ)
    have h7 : moduleSpecΓFunctor.map (cokernel.π f' ≫ eTilde.inv) =
        cokernel.π fΓ ≫ ((tilde.toTildeΓNatIso (R := R)).app (cokernel fΓ)).hom := by
      calc moduleSpecΓFunctor.map (cokernel.π f' ≫ eTilde.inv)
          = 𝟙 _ ≫ moduleSpecΓFunctor.map (cokernel.π f' ≫ eTilde.inv) := (Category.id_comp _).symm
        _ = ((tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M₂') ≫
              moduleSpecΓFunctor.map ε₂) ≫
              moduleSpecΓFunctor.map (cokernel.π f' ≫ eTilde.inv) := by
            rw [h3]; rfl
        _ = (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M₂') ≫
              moduleSpecΓFunctor.map (ε₂ ≫ (cokernel.π f' ≫ eTilde.inv)) := by
            rw [Category.assoc, ← Functor.map_comp]
        _ = cokernel.π fΓ ≫ ((tilde.toTildeΓNatIso (R := R)).app (cokernel fΓ)).hom := by
            rw [h2, ← h4]
    have heΓ : eΓ.hom = moduleSpecΓFunctor.map eCok.hom ≫
        moduleSpecΓFunctor.map eTilde.inv ≫
        ((tilde.toTildeΓNatIso (R := R)).app (cokernel fΓ)).inv := rfl
    rw [heΓ, ← Category.assoc, ← Functor.map_comp, h1, ← Category.assoc,
      ← Functor.map_comp, h7, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hnat_π (b : Γ(M₂, V)) : (cokernel.π fΓ).hom (e₂ b) = e₃ (πV b) := by
    have hπ1 : (moduleSpecΓFunctor.map ((restrictFunctor hV.fromSpec).map (cokernel.π f))).hom
        (e₂ b) = ((cokernel f).fromSpecSectionsEquiv hV) (πV b) :=
      Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality M₂ (cokernel.π f) hV b
    have hpt := ConcreteCategory.congr_hom hcomm (e₂ b)
    change eΓ.hom ((moduleSpecΓFunctor.map ((restrictFunctor hV.fromSpec).map
        (cokernel.π f))).hom (e₂ b)) = (cokernel.π fΓ).hom (e₂ b) at hpt
    rw [hπ1] at hpt
    exact hpt.symm
  have hΓex : Function.Exact fΓ.hom (cokernel.π fΓ).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((ShortComplex.mk fΓ (cokernel.π fΓ) (cokernel.condition fΓ)).exact_of_g_is_cokernel
        (cokernelIsCokernel fΓ))
  change Function.Exact fV πV
  intro y
  constructor
  · intro hy
    have hy' : (cokernel.π fΓ).hom (e₂ y) = 0 := by rw [hnat_π, hy, map_zero]
    obtain ⟨x', hx'⟩ := (hΓex (e₂ y)).mp hy'
    refine ⟨e₁.symm x', e₂.injective ?_⟩
    rw [← hnat_f, e₁.apply_symm_apply]
    exact hx'
  · rintro ⟨a, rfl⟩
    apply e₃.injective
    rw [← hnat_π, ← hnat_f, map_zero]
    exact (hΓex _).mpr ⟨e₁ a, rfl⟩

/-- For a morphism `f : M₁ ⟶ M₂` of quasi-coherent sheaves on an affine open `V`,
base change along `Γ(X, V) → 𝒪_{X, x}` gives an exact sequence of stalks at `x ∈ V`. -/
lemma stalkMap_exact_of_cokernel {X : Scheme.{u}} {M₁ M₂ : X.Modules}
    [M₁.IsQuasicoherent] [M₂.IsQuasicoherent] (f : M₁ ⟶ M₂)
    {V : X.Opens} (hV : IsAffineOpen V) (x : V) :
    Function.Exact (modStalkMap f x.1) (modStalkMap (cokernel.π f) x.1) := by
  let R := Γ(X, V)
  let fV : Γ(M₁, V) →ₗ[R] Γ(M₂, V) := ((sectionsFunctor V).map f).hom
  let πV : Γ(M₂, V) →ₗ[R] Γ(cokernel f, V) := ((sectionsFunctor V).map (cokernel.π f)).hom
  have hexV : Function.Exact fV πV := sections_exact_of_cokernel f hV
  let : Algebra Γ(X, V) (X.presheaf.stalk x.1) := X.presheaf.algebra_section_stalk x
  let : Module Γ(X, V) (M₁.presheaf.stalk x.1) := M₁.moduleSectionStalk x
  let : Module Γ(X, V) (M₂.presheaf.stalk x.1) := M₂.moduleSectionStalk x
  let : Module Γ(X, V) ((cokernel f).presheaf.stalk x.1) := (cokernel f).moduleSectionStalk x
  let : IsScalarTower Γ(X, V) (X.presheaf.stalk x.1) (M₁.presheaf.stalk x.1) :=
    M₁.isScalarTower_sectionStalk x
  let : IsScalarTower Γ(X, V) (X.presheaf.stalk x.1) (M₂.presheaf.stalk x.1) :=
    M₂.isScalarTower_sectionStalk x
  let : IsScalarTower Γ(X, V) (X.presheaf.stalk x.1) ((cokernel f).presheaf.stalk x.1) :=
    (cokernel f).isScalarTower_sectionStalk x
  have : IsLocalization (hV.primeIdealOf x).asIdeal.primeCompl (X.presheaf.stalk x.1) :=
    hV.isLocalization_stalk x
  have : Module.Flat R (X.presheaf.stalk x.1) :=
    IsLocalization.flat (X.presheaf.stalk x.1) (hV.primeIdealOf x).asIdeal.primeCompl
  have hbc : Function.Exact
      (fV.baseChange (X.presheaf.stalk x.1))
      (πV.baseChange (X.presheaf.stalk x.1)) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_exact (X.presheaf.stalk x.1) hexV
  let e₁ := (M₁.isBaseChange_germₗ x hV).equiv
  let e₂ := (M₂.isBaseChange_germₗ x hV).equiv
  let e₃ := ((cokernel f).isBaseChange_germₗ x hV).equiv
  have hcomm_f (z : X.presheaf.stalk x.1 ⊗[R] Γ(M₁, V)) :
      modStalkMap f x.1 (e₁ z) = e₂ (fV.baseChange (X.presheaf.stalk x.1) z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul r m =>
      rw [LinearMap.baseChange_tmul]
      change modStalkMap f x.1 ((M₁.isBaseChange_germₗ x hV).equiv (r ⊗ₜ m)) =
        (M₂.isBaseChange_germₗ x hV).equiv (r ⊗ₜ fV m)
      rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, _root_.map_smul]
      congr 1
      rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact modStalkMap_germ f V x.1 x.2 m
  have hcomm_π (z : X.presheaf.stalk x.1 ⊗[R] Γ(M₂, V)) :
      modStalkMap (cokernel.π f) x.1 (e₂ z) =
        e₃ (πV.baseChange (X.presheaf.stalk x.1) z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul r m =>
      rw [LinearMap.baseChange_tmul]
      change modStalkMap (cokernel.π f) x.1 ((M₂.isBaseChange_germₗ x hV).equiv (r ⊗ₜ m)) =
        ((cokernel f).isBaseChange_germₗ x hV).equiv (r ⊗ₜ πV m)
      rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, _root_.map_smul]
      congr 1
      rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact modStalkMap_germ (cokernel.π f) V x.1 x.2 m
  intro y
  constructor
  · intro hy
    have hy' : πV.baseChange (X.presheaf.stalk x.1) (e₂.symm y) = 0 := by
      apply e₃.injective
      rw [← hcomm_π, e₂.apply_symm_apply, hy, map_zero]
    obtain ⟨z, hz⟩ := (hbc (e₂.symm y)).mp hy'
    refine ⟨e₁ z, ?_⟩
    rw [hcomm_f, hz, e₂.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    rw [← e₁.apply_symm_apply a, hcomm_f, hcomm_π]
    rw [(hbc _).mpr ⟨e₁.symm a, rfl⟩, map_zero]

/-! ### Rank-one saturation on a regular proper curve -/

include k in
/-- The kernel of `φ : E ⟶ ξ_* ξ^* (cokernel s)` on a regular curve has flat stalks. -/
private lemma saturation_kernel_flat {r : ℕ} (E : FixedRank C (r + 1))
    {M : C.Modules} [M.IsQuasicoherent] (φ : E.obj.obj ⟶ M)
    (hLft : (kernel φ).IsFiniteType) (x : C) :
    Module.Flat (C.presheaf.stalk x) ((kernel φ).presheaf.stalk x) := by
  have hLqc : (kernel φ).IsQuasicoherent := isQuasicoherent_kernel φ
  have ⟨_, _⟩ := isPrincipalIdealRing_and_isDomain_stalk k x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : Algebra Γ(C, U) (C.presheaf.stalk x) := C.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let : Module Γ(C, U) ((kernel φ).presheaf.stalk x) :=
    (kernel φ).moduleSectionStalk ⟨x, hxU⟩
  let : Module Γ(C, U) (E.obj.obj.presheaf.stalk x) := E.obj.obj.moduleSectionStalk ⟨x, hxU⟩
  let : IsScalarTower Γ(C, U) (C.presheaf.stalk x) ((kernel φ).presheaf.stalk x) :=
    (kernel φ).isScalarTower_sectionStalk ⟨x, hxU⟩
  let : IsScalarTower Γ(C, U) (C.presheaf.stalk x) (E.obj.obj.presheaf.stalk x) :=
    E.obj.obj.isScalarTower_sectionStalk ⟨x, hxU⟩
  have : IsLocalization (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (C.presheaf.stalk x) :=
    hU'.isLocalization_stalk ⟨x, hxU⟩
  have : Module.Finite Γ(C, U) Γ(kernel φ, U) :=
    (Scheme.Modules.isFiniteType_iff_finite_sections (kernel φ)).mp hLft U hU'
  have : Module.Finite (C.presheaf.stalk x) ((kernel φ).presheaf.stalk x) :=
    Module.Finite.equiv ((kernel φ).isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv
  have hE_tf : Module.IsTorsionFree (C.presheaf.stalk x) (E.obj.obj.presheaf.stalk x) := by
    have ⟨_, _, _⟩ := affineOpen_fixedRank_data U hU' E
    have : Module.Flat (C.presheaf.stalk x) (E.obj.obj.presheaf.stalk x) :=
      Module.Flat.of_linearEquiv (E.obj.obj.isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv.symm
    infer_instance
  have hL_inj : Function.Injective (modStalkMap (kernel.ι φ) x) := by
    let fU : Γ(kernel φ, U) →ₗ[Γ(C, U)] Γ(E.obj.obj, U) :=
      ((sectionsFunctor U).map (kernel.ι φ)).hom
    have hinjU : Function.Injective fU := sectionsFunctor_map_injective_of_mono (kernel.ι φ) U
    let eL := ((kernel φ).isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv
    let eE := (E.obj.obj.isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv
    have : Module.Flat Γ(C, U) (C.presheaf.stalk x) :=
      IsLocalization.flat (C.presheaf.stalk x) (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    have hbc : Function.Injective (fU.baseChange (C.presheaf.stalk x)) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ hinjU
    have hcomm (z : C.presheaf.stalk x ⊗[Γ(C, U)] Γ(kernel φ, U)) :
        modStalkMap (kernel.ι φ) x (eL z) =
          eE (fU.baseChange (C.presheaf.stalk x) z) := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp [map_add, ha, hb]
      | tmul r m =>
        rw [LinearMap.baseChange_tmul]
        change modStalkMap (kernel.ι φ) x
            (((kernel φ).isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv (r ⊗ₜ m)) =
          (E.obj.obj.isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv (r ⊗ₜ fU m)
        rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, _root_.map_smul]
        congr 1
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact modStalkMap_germ (kernel.ι φ) U x hxU m
    intro a b hab
    apply eL.symm.injective
    apply hbc
    apply eE.injective
    rw [← hcomm, ← hcomm, eL.apply_symm_apply, eL.apply_symm_apply, hab]
  have : Module.IsTorsionFree (C.presheaf.stalk x) ((kernel φ).presheaf.stalk x) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r m hrm ↦ ?_
    have h1 : r • (modStalkMap (kernel.ι φ) x m) = 0 := by
      rw [← _root_.map_smul, hrm, map_zero]
    rcases smul_eq_zero.mp h1 with hr | hm
    · exact Or.inl hr
    · exact Or.inr (hL_inj (hm.trans (map_zero _).symm))
  have : Module.Free (C.presheaf.stalk x) ((kernel φ).presheaf.stalk x) :=
    Module.free_of_finite_type_torsion_free'
  infer_instance

include k in
omit [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y.1)] in
/-- The pushforward of the generic-point pullback of a quasicoherent module sheaf on a curve is
quasicoherent. -/
private lemma isQuasicoherent_pushforward_pullback_genericPoint (Q : C.Modules)
    [Q.IsQuasicoherent] :
    ((pushforward (C.fromSpecResidueField (genericPoint C))).obj
      ((Scheme.Modules.pullback
        (C.fromSpecResidueField (genericPoint C))).obj Q)).IsQuasicoherent := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  let κ : CommRingCat.{u} := C.residueField (genericPoint C)
  let ξ : Spec κ ⟶ C := C.fromSpecResidueField (genericPoint C)
  have : IsNoetherian (Spec κ) := inferInstance
  have : QuasiCompact ξ := inferInstance
  have : QuasiSeparated ξ := inferInstance
  have : ((Scheme.Modules.pullback ξ).obj Q).IsQuasicoherent := inferInstance
  exact isQuasicoherent_pushforward ((Scheme.Modules.pullback ξ).obj Q) ξ

include k in
/-- The image of a morphism into `ξ_* N` (pushforward from the generic point `ξ`) on a regular
curve has torsion-free, hence flat, stalks. -/
private lemma saturation_image_flat {E Q : C.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (φ : E ⟶ (pushforward (C.fromSpecResidueField (genericPoint C))).obj
      ((Scheme.Modules.pullback (C.fromSpecResidueField (genericPoint C))).obj Q))
    (hQft : (image φ).IsFiniteType) (x : C) :
    Module.Flat (C.presheaf.stalk x) ((image φ).presheaf.stalk x) := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  let η : C := genericPoint C
  let K : CommRingCat.{u} := C.presheaf.stalk η
  let : Field K := inferInstanceAs (Field C.functionField)
  let κ : CommRingCat.{u} := C.residueField η
  let ξ : Spec κ ⟶ C := C.fromSpecResidueField η
  have : ((pushforward ξ).obj ((Scheme.Modules.pullback ξ).obj Q)).IsQuasicoherent :=
    isQuasicoherent_pushforward_pullback_genericPoint k Q
  have hQqc : (image φ).IsQuasicoherent := isQuasicoherent_image φ
  have ⟨_, _⟩ := isPrincipalIdealRing_and_isDomain_stalk k x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : Algebra Γ(C, U) (C.presheaf.stalk x) := C.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let : Module Γ(C, U) ((image φ).presheaf.stalk x) := (image φ).moduleSectionStalk ⟨x, hxU⟩
  let : IsScalarTower Γ(C, U) (C.presheaf.stalk x) ((image φ).presheaf.stalk x) :=
    (image φ).isScalarTower_sectionStalk ⟨x, hxU⟩
  have : IsLocalization (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (C.presheaf.stalk x) :=
    hU'.isLocalization_stalk ⟨x, hxU⟩
  have : Module.Finite Γ(C, U) Γ(image φ, U) :=
    (Scheme.Modules.isFiniteType_iff_finite_sections (image φ)).mp hQft U hU'
  have : Module.Finite (C.presheaf.stalk x) ((image φ).presheaf.stalk x) :=
    Module.Finite.equiv ((image φ).isBaseChange_germₗ ⟨x, hxU⟩ hU').equiv
  have hηU : η ∈ U := (genericPoint_specializes x).mem_open U.isOpen hxU
  have hQ_U_tf : Module.IsTorsionFree Γ(C, U) Γ(image φ, U) := by
    have hinjU : Function.Injective ((image.ι φ).app U) :=
      sectionsFunctor_map_injective_of_mono (image.ι φ) U
    have hgerm_inj : Function.Injective (C.presheaf.germ U η hηU) := by
      let : Algebra Γ(C, U) K := C.presheaf.algebra_section_stalk ⟨η, hηU⟩
      have h0 : (hU'.primeIdealOf ⟨η, hηU⟩).asIdeal = ⊥ :=
        primeIdealOf_genericPoint_eq_bot hU' hηU
      have hloc : IsLocalization (nonZeroDivisors Γ(C, U)) K := by
        have h1 : IsLocalization (hU'.primeIdealOf ⟨η, hηU⟩).asIdeal.primeCompl K :=
          hU'.isLocalization_stalk ⟨η, hηU⟩
        convert h1 using 1
        ext a
        simp [h0, mem_nonZeroDivisors_iff_ne_zero]
      exact IsLocalization.injective K (le_refl (nonZeroDivisors Γ(C, U)))
    have hξ_inj : Function.Injective (ξ.app U) := by
      have hcomp :
          ξ.app U ≫ (C.residueFieldSectionsIso η hηU).hom = C.evaluation U η hηU :=
        Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom η hηU
      have heval_inj : Function.Injective (C.evaluation U η hηU) := by
        have hgr : C.presheaf.germ U η hηU ≫ C.residue η = C.evaluation U η hηU :=
          C.germ_residue η hηU
        rw [← hgr]
        exact (C.residue η).hom.injective.comp hgerm_inj
      intro a b hab
      apply heval_inj
      rw [← hcomp]
      exact congrArg (C.residueFieldSectionsIso η hηU).hom hab
    let eRes : Γ(Spec κ, ξ ⁻¹ᵁ U) ≃+* κ :=
      (C.residueFieldSectionsIso η hηU).commRingCatIsoToRingEquiv
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a m ham ↦ ?_
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      apply hinjU
      let y : Γ((Scheme.Modules.pullback ξ).obj Q, ξ ⁻¹ᵁ U) := (image.ι φ).app U m
      have h1 : (ξ.app U).hom a • y = 0 := by
        change a • ((image.ι φ).app U m) = 0
        rw [← Scheme.Modules.Hom.app_smul, ham, map_zero]
      have hξa : (ξ.app U).hom a ≠ 0 :=
        fun hz ↦ ha (hξ_inj (hz.trans (map_zero (ξ.app U).hom).symm))
      have hene : eRes ((ξ.app U).hom a) ≠ 0 :=
        fun hz ↦ hξa (eRes.injective (hz.trans (map_zero eRes).symm))
      have hunit : IsUnit ((ξ.app U).hom a) := by
        refine isUnit_iff_exists_inv.mpr ⟨eRes.symm (eRes ((ξ.app U).hom a))⁻¹, ?_⟩
        apply eRes.injective
        rw [map_mul, eRes.apply_symm_apply, mul_inv_cancel₀ hene, map_one]
      obtain ⟨u, hu⟩ := hunit
      have hy0 : y = 0 := by
        rw [← inv_smul_smul u y, Units.smul_def u y, hu, h1, smul_zero]
      exact hy0.trans (map_zero _).symm
  have h0S : (0 : Γ(C, U)) ∉ (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
    fun h ↦ h (Ideal.zero_mem _)
  have : IsLocalizedModule (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ((image φ).germₗ ⟨x, hxU⟩) := (image φ).isLocalizedModule_germₗ ⟨x, hxU⟩ hU'
  have : Module.IsTorsionFree (C.presheaf.stalk x) ((image φ).presheaf.stalk x) :=
    isTorsionFree_of_isLocalizedModule h0S ((image φ).germₗ ⟨x, hxU⟩)
  have : Module.Free (C.presheaf.stalk x) ((image φ).presheaf.stalk x) :=
    Module.free_of_finite_type_torsion_free'
  infer_instance

include k in
omit [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y.1)] in
/-- On an integral curve, the kernel of the saturation morphism `φ` has generic rank `1`. -/
private lemma saturation_kernel_rank_eq_one {r : ℕ} (E : FixedRank C (r + 1))
    (L₁ : InvertibleSheaf C) (s : L₁.obj ⟶ E.obj.obj) (hs : s ≠ 0)
    (hL_flf : Scheme.Modules.isFiniteLocallyFree C
      (kernel (cokernel.π s ≫ (pullbackPushforwardAdjunction
        (C.fromSpecResidueField (genericPoint C))).unit.app (cokernel s))))
    (hLft : (kernel (cokernel.π s ≫ (pullbackPushforwardAdjunction
      (C.fromSpecResidueField (genericPoint C))).unit.app (cokernel s))).IsFiniteType) :
    FiniteLocallyFreeSheaf.rank ⟨_, hL_flf⟩ (genericPoint C) = 1 := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  let η : C := genericPoint C
  let K : CommRingCat.{u} := C.presheaf.stalk η
  let : Field K := inferInstanceAs (Field C.functionField)
  let κ : CommRingCat.{u} := C.residueField η
  let ξ : Spec κ ⟶ C := C.fromSpecResidueField η
  let Q₀ : C.Modules := cokernel s
  have : Q₀.IsQuasicoherent := isQuasicoherent_cokernel s
  let π₀ : E.obj.obj ⟶ Q₀ := cokernel.π s
  let φ : E.obj.obj ⟶ (pushforward ξ).obj ((Scheme.Modules.pullback ξ).obj Q₀) :=
    π₀ ≫ (pullbackPushforwardAdjunction ξ).unit.app Q₀
  have : ((pushforward ξ).obj ((Scheme.Modules.pullback ξ).obj Q₀)).IsQuasicoherent :=
    isQuasicoherent_pushforward_pullback_genericPoint k Q₀
  let Lmod : C.Modules := kernel φ
  have hLqc : Lmod.IsQuasicoherent := isQuasicoherent_kernel φ
  let Lflf : FiniteLocallyFreeSheaf C := ⟨Lmod, hL_flf⟩
  -- Find an affine open `V` where `s.app V ≠ 0`.
  have hexV : ∃ V : C.affineOpens, s.app V.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hs
    apply Scheme.Modules.hom_ext
    intro W
    ext m
    apply TopCat.Presheaf.IsSheaf.section_ext E.obj.obj.isSheaf
    intro x hxW
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open hxW W.2
    refine ⟨V, hVW, hxV, ?_⟩
    have hnat := ConcreteCategory.congr_hom (s.val.naturality (homOfLE hVW).op) m
    have h0 : E.obj.obj.presheaf.map (homOfLE hVW).op (s.app W m) = 0 := by
      have h1 : E.obj.obj.presheaf.map (homOfLE hVW).op (s.app W m) =
          s.app V (L₁.obj.presheaf.map (homOfLE hVW).op m) := hnat.symm
      rw [h1, hall ⟨V, hV⟩]
      rfl
    change E.obj.obj.presheaf.map (homOfLE hVW).op (s.app W m) =
      E.obj.obj.presheaf.map (homOfLE hVW).op 0
    rw [map_zero]
    exact h0
  obtain ⟨⟨V, hV⟩, hsV⟩ := hexV
  have hVne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hsV
    ext m
    have : Subsingleton Γ(E.obj.obj, V) :=
      ⟨fun _ _ ↦ E.obj.obj.isSheaf.section_ext fun x hx ↦ (h.false ⟨x, hx⟩).elim⟩
    exact Subsingleton.elim _ _
  have hηV : η ∈ V := by
    obtain ⟨x, hx⟩ := hVne
    exact (genericPoint_specializes x).mem_open V.isOpen hx
  have hV' : IsAffineOpen V := hV
  let : Algebra Γ(C, V) K := C.presheaf.algebra_section_stalk ⟨η, hηV⟩
  let : Module Γ(C, V) (L₁.obj.presheaf.stalk η) := L₁.obj.moduleSectionStalk ⟨η, hηV⟩
  let : Module Γ(C, V) (Lmod.presheaf.stalk η) := Lmod.moduleSectionStalk ⟨η, hηV⟩
  let : Module Γ(C, V) (E.obj.obj.presheaf.stalk η) := E.obj.obj.moduleSectionStalk ⟨η, hηV⟩
  let : IsScalarTower Γ(C, V) K (L₁.obj.presheaf.stalk η) :=
    L₁.obj.isScalarTower_sectionStalk ⟨η, hηV⟩
  let : IsScalarTower Γ(C, V) K (Lmod.presheaf.stalk η) :=
    Lmod.isScalarTower_sectionStalk ⟨η, hηV⟩
  let : IsScalarTower Γ(C, V) K (E.obj.obj.presheaf.stalk η) :=
    E.obj.obj.isScalarTower_sectionStalk ⟨η, hηV⟩
  have hlocK : IsLocalization (hV'.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl K :=
    hV'.isLocalization_stalk ⟨η, hηV⟩
  have : Module.Flat Γ(C, V) K :=
    IsLocalization.flat K (hV'.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl
  -- 1. `modStalkMap s η ≠ 0` since `s.app V ≠ 0` and `E.obj.obj.germₗ` is injective on `V`.
  have hs_stalk_ne : modStalkMap s η ≠ 0 := by
    intro hzero
    apply hsV
    ext m
    have hE_tf : Module.IsTorsionFree Γ(C, V) Γ(E.obj.obj, V) := by
      have ⟨_, _, _⟩ := affineOpen_fixedRank_data V hV' E
      infer_instance
    have hEgerm_inj : Function.Injective (E.obj.obj.presheaf.germ V η hηV) := by
      let S := (hV'.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl
      have hlocE : IsLocalizedModule S (E.obj.obj.germₗ ⟨η, hηV⟩) :=
        E.obj.obj.isLocalizedModule_germₗ ⟨η, hηV⟩ hV'
      intro a b hab
      have hab' : E.obj.obj.germₗ ⟨η, hηV⟩ a = E.obj.obj.germₗ ⟨η, hηV⟩ b := by
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact hab
      obtain ⟨u, hu⟩ :=
        (IsLocalizedModule.eq_iff_exists S (E.obj.obj.germₗ ⟨η, hηV⟩)).mp hab'
      have hu0 : (u : Γ(C, V)) ≠ 0 := fun h ↦ u.2 (h ▸ Ideal.zero_mem _)
      have hsub : (u : Γ(C, V)) • (a - b) = 0 := by
        rw [smul_sub, ← Submonoid.smul_def, ← Submonoid.smul_def, hu, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hu0)
    apply hEgerm_inj
    change E.obj.obj.presheaf.germ V η hηV (s.app V m) = E.obj.obj.presheaf.germ V η hηV 0
    rw [map_zero, ← modStalkMap_germ, hzero]
    rfl
  -- 2. `s` factors through `Lmod = kernel φ`, so `1 ≤ finrank K (Lmod.stalk η)`.
  have hsφ : s ≫ φ = 0 := by
    dsimp only [φ]
    rw [← Category.assoc, cokernel.condition, zero_comp]
  let s' : L₁.obj ⟶ Lmod := kernel.lift φ s hsφ
  have hs'_stalk_ne : modStalkMap s' η ≠ 0 := by
    intro hz
    apply hs_stalk_ne
    have hfac : s' ≫ kernel.ι φ = s := kernel.lift_ι φ s hsφ
    rw [← hfac]
    ext x
    rw [modStalkMap_comp, hz]
    simp
  have hL_ge : 1 ≤ Module.finrank K (Lmod.presheaf.stalk η) := by
    have : Module.Finite Γ(C, V) Γ(Lmod, V) :=
      (Scheme.Modules.isFiniteType_iff_finite_sections Lmod).mp hLft V hV'
    have : Module.Finite K (Lmod.presheaf.stalk η) :=
      Module.Finite.equiv (Lmod.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv
    have hnt : Nontrivial (Lmod.presheaf.stalk η) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hs'_stalk_ne (Subsingleton.elim _ _)
    exact Nat.succ_le_of_lt Module.finrank_pos
  -- 3. `kernel.ι φ` at `η` is injective and maps into `ker (modStalkMap π₀ η) = range s_η`.
  have hL_inj : Function.Injective (modStalkMap (kernel.ι φ) η) := by
    let fV : Γ(Lmod, V) →ₗ[Γ(C, V)] Γ(E.obj.obj, V) :=
      ((sectionsFunctor V).map (kernel.ι φ)).hom
    have hinjV : Function.Injective fV := sectionsFunctor_map_injective_of_mono (kernel.ι φ) V
    let eL := (Lmod.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv
    let eE := (E.obj.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv
    have hbc : Function.Injective (fV.baseChange K) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ hinjV
    have hcomm (z : K ⊗[Γ(C, V)] Γ(Lmod, V)) :
        modStalkMap (kernel.ι φ) η (eL z) = eE (fV.baseChange K z) := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp [map_add, ha, hb]
      | tmul r m =>
        rw [LinearMap.baseChange_tmul]
        change modStalkMap (kernel.ι φ) η
            ((Lmod.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv (r ⊗ₜ m)) =
          (E.obj.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv (r ⊗ₜ fV m)
        rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, _root_.map_smul]
        congr 1
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact modStalkMap_germ (kernel.ι φ) V η hηV m
    intro a b hab
    apply eL.symm.injective
    apply hbc
    apply eE.injective
    rw [← hcomm, ← hcomm, eL.apply_symm_apply, eL.apply_symm_apply, hab]
  have hcomp_zero : ∀ z : Lmod.presheaf.stalk η,
      modStalkMap π₀ η (modStalkMap (kernel.ι φ) η z) = 0 := by
    have heKκ_bij : Function.Bijective (C.residue η).hom :=
      ⟨(C.residue η).hom.injective, C.residue_surjective η⟩
    let eKκ : K ≃+* κ := RingEquiv.ofBijective (C.residue η).hom heKκ_bij
    have hunit_ker (q : Γ(Q₀, V))
        (hq : ((pullbackPushforwardAdjunction ξ).unit.app Q₀).app V q = 0) :
        Q₀.presheaf.germ V η hηV q = 0 := by
      have htop : ξ ⁻¹ᵁ V = ⊤ := Scheme.fromSpecResidueField_preimage_eq_top η hηV
      have hres_iso : IsIso (homOfLE le_top : ξ ⁻¹ᵁ V ⟶ ⊤) := homOfLE_isIso_of_eq _ htop
      have hres_bij : Function.Bijective (((Scheme.Modules.pullback ξ).obj Q₀).presheaf.map
          (homOfLE le_top : ξ ⁻¹ᵁ V ⟶ ⊤).op) :=
        ConcreteCategory.bijective_of_isIso _
      have hle_eq : ((Scheme.Modules.pullback ξ).obj Q₀).presheaf.map
          (homOfLE le_top : ξ ⁻¹ᵁ V ⟶ ⊤).op
          (Scheme.Hom.pullbackSectionsLE ξ Q₀ V ⊤ htop.ge q) =
          ((pullbackPushforwardAdjunction ξ).unit.app Q₀).app V q := by
        have hid : (homOfLE htop.ge : ⊤ ⟶ ξ ⁻¹ᵁ V).op ≫
            (homOfLE le_top : ξ ⁻¹ᵁ V ⟶ ⊤).op = 𝟙 _ := by
          rw [← op_comp, Subsingleton.elim (homOfLE le_top ≫ homOfLE htop.ge) (𝟙 _), op_id]
        rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply,
          ← CategoryTheory.Functor.map_comp, hid, CategoryTheory.Functor.map_id,
          ConcreteCategory.id_apply]
        exact Scheme.Hom.pullbackSections_apply ξ Q₀ V q
      have hsec0 : Scheme.Hom.pullbackSectionsLE ξ Q₀ V ⊤ htop.ge q = 0 :=
        hres_bij.1 (hle_eq.trans (hq.trans (map_zero _).symm))
      have htmul0 : (1 : κ) ⊗ₜ[K] Q₀.presheaf.germ V η hηV q = 0 := by
        apply (residueFieldPullbackSectionsEquiv η Q₀).injective
        rw [residueFieldPullbackSectionsEquiv_tmul_germ η Q₀ hηV 1 q, one_smul, hsec0,
          map_zero]
      let collapse : κ ⊗[K] Q₀.presheaf.stalk η →ₗ[K] Q₀.presheaf.stalk η :=
        TensorProduct.lift
          { toFun := fun c ↦
              { toFun := fun v ↦ eKκ.symm c • v
                map_add' := fun v₁ v₂ ↦ smul_add _ _ _
                map_smul' := fun r v ↦ by simp [smul_smul, mul_comm] }
            map_add' := fun c₁ c₂ ↦ by ext v; simp [add_smul]
            map_smul' := fun r c ↦ by
              ext v
              have hrc : eKκ.symm (r • c) = r * eKκ.symm c := by
                apply eKκ.injective
                rw [eKκ.apply_symm_apply, map_mul, eKκ.apply_symm_apply, Algebra.smul_def]
                rfl
              simp [hrc, mul_smul] }
      have hcol := congrArg collapse htmul0
      simpa [collapse] using hcol
    intro z
    have hlocL := Lmod.isLocalizedModule_germₗ ⟨η, hηV⟩ hV'
    obtain ⟨⟨m, t⟩, ht⟩ :=
      IsLocalizedModule.surj (hV'.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl
        (Lmod.germₗ ⟨η, hηV⟩) z
    have htu : IsUnit (algebraMap Γ(C, V) K t) := IsLocalization.map_units K t
    refine (htu.smul_left_cancel).mp ?_
    rw [smul_zero, ← _root_.map_smul, ← _root_.map_smul, algebraMap_smul,
      ← Submonoid.smul_def, ht]
    rw [Scheme.Modules.germₗ_apply, modStalkMap_germ, modStalkMap_germ]
    apply hunit_ker
    have hcond : ((kernel.ι φ ≫ φ).app V) m = 0 := by
      have h := ConcreteCategory.congr_hom
        (congrArg (fun α : Lmod ⟶ _ ↦ α.app V) (kernel.condition φ)) m
      exact h.trans rfl
    exact hcond
  have hL_le : Module.finrank K (Lmod.presheaf.stalk η) ≤ 1 := by
    have hex_cok : Function.Exact (modStalkMap s η) (modStalkMap π₀ η) :=
      stalkMap_exact_of_cokernel s hV' ⟨η, hηV⟩
    have hsub : LinearMap.range (modStalkMap (kernel.ι φ) η) ≤
        LinearMap.range (modStalkMap s η) := by
      rintro _ ⟨z, rfl⟩
      exact (hex_cok _).mp (hcomp_zero z)
    let L₁fr : FixedRank C 1 := (InvertibleSheaf.toFixedRankOne C).obj L₁
    have hL₁_eq : L₁fr.obj.obj = L₁.obj := by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
    have hfinL₁ : Module.finrank K (L₁.obj.presheaf.stalk η) = 1 := by
      have h := finrank_stalk_genericPoint_eq_rank L₁fr.obj
      rw [L₁fr.rank_apply] at h
      rw [← hL₁_eq]
      exact h
    have hfdE : Module.Finite K (E.obj.obj.presheaf.stalk η) := by
      have ⟨_, _, _⟩ := affineOpen_fixedRank_data V hV' E
      exact Module.Finite.equiv (E.obj.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv
    have h1 : Module.finrank K (Lmod.presheaf.stalk η) =
        Module.finrank K (LinearMap.range (modStalkMap (kernel.ι φ) η)) :=
      (LinearEquiv.ofInjective _ hL_inj).finrank_eq
    have h2 : Module.finrank K (LinearMap.range (modStalkMap (kernel.ι φ) η)) ≤
        Module.finrank K (LinearMap.range (modStalkMap s η)) :=
      Submodule.finrank_mono hsub
    have h3 : Module.finrank K (LinearMap.range (modStalkMap s η)) ≤
        Module.finrank K (L₁.obj.presheaf.stalk η) := by
      have : L₁.obj.IsFiniteType := by rw [← hL₁_eq]; infer_instance
      have : Module.Finite Γ(C, V) Γ(L₁.obj, V) :=
        (Scheme.Modules.isFiniteType_iff_finite_sections L₁.obj).mp inferInstance V hV'
      have hfdL₁ : Module.Finite K (L₁.obj.presheaf.stalk η) :=
        Module.Finite.equiv (L₁.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv
      have hrn : Module.finrank K (LinearMap.range (modStalkMap s η)) +
          Module.finrank K (LinearMap.ker (modStalkMap s η)) =
          Module.finrank K (L₁.obj.presheaf.stalk η) :=
        LinearMap.finrank_range_add_finrank_ker (modStalkMap s η)
      omega
    omega
  have h := finrank_stalk_genericPoint_eq_rank Lflf
  change Module.finrank K (Lmod.presheaf.stalk η) = Lflf.rank η at h
  change Lflf.rank η = 1
  omega

/-- Ranks are additive on a short exact sequence of finite locally free sheaves on an integral
scheme (checked at the generic point). -/
private lemma shortExact_rank_add_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (L E Q : FiniteLocallyFreeSheaf X)
    (f : L.obj ⟶ E.obj) (g : E.obj ⟶ Q.obj) (w : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g w).ShortExact) :
    L.rank (genericPoint X) + Q.rank (genericPoint X) = E.rank (genericPoint X) := by
  let η : X := genericPoint X
  let K : CommRingCat.{u} := X.presheaf.stalk η
  let : Field K := inferInstanceAs (Field X.functionField)
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have hV' : IsAffineOpen V := hV
  have : IsOpenImmersion hV'.fromSpec := hV'.isOpenImmersion_fromSpec
  let : Algebra Γ(X, V) K := X.presheaf.algebra_section_stalk ⟨η, hηV⟩
  let : Module Γ(X, V) (L.obj.presheaf.stalk η) := L.obj.moduleSectionStalk ⟨η, hηV⟩
  let : Module Γ(X, V) (E.obj.presheaf.stalk η) := E.obj.moduleSectionStalk ⟨η, hηV⟩
  let : Module Γ(X, V) (Q.obj.presheaf.stalk η) := Q.obj.moduleSectionStalk ⟨η, hηV⟩
  let : IsScalarTower Γ(X, V) K (L.obj.presheaf.stalk η) :=
    L.obj.isScalarTower_sectionStalk ⟨η, hηV⟩
  let : IsScalarTower Γ(X, V) K (E.obj.presheaf.stalk η) :=
    E.obj.isScalarTower_sectionStalk ⟨η, hηV⟩
  let : IsScalarTower Γ(X, V) K (Q.obj.presheaf.stalk η) :=
    Q.obj.isScalarTower_sectionStalk ⟨η, hηV⟩
  have : IsLocalization (hV'.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl K :=
    hV'.isLocalization_stalk ⟨η, hηV⟩
  have : Module.Flat Γ(X, V) K :=
    IsLocalization.flat K (hV'.primeIdealOf ⟨η, hηV⟩).asIdeal.primeCompl
  have hS' : ((ShortComplex.mk f g w).map (restrictFunctor hV'.fromSpec)).ShortExact :=
    ShortComplex.ShortExact.map_of_exact hSE (restrictFunctor hV'.fromSpec)
  have : ((ShortComplex.mk f g w).map (restrictFunctor hV'.fromSpec)).X₂.IsQuasicoherent :=
    isQuasicoherent_restrictFunctor hV'.fromSpec E.obj
  have : ((ShortComplex.mk f g w).map (restrictFunctor hV'.fromSpec)).X₃.IsQuasicoherent :=
    isQuasicoherent_restrictFunctor hV'.fromSpec Q.obj
  have hSΓ : (((ShortComplex.mk f g w).map (restrictFunctor hV'.fromSpec)).map
      moduleSpecΓFunctor).ShortExact :=
    TauCeti.AlgebraicGeometry.shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS'
  let eLΓ : Γ(L.obj, V) ≃ₗ[Γ(X, V)]
      moduleSpecΓFunctor.obj ((restrictFunctor hV'.fromSpec).obj L.obj) :=
    L.obj.fromSpecSectionsEquiv hV'
  let eEΓ : Γ(E.obj, V) ≃ₗ[Γ(X, V)]
      moduleSpecΓFunctor.obj ((restrictFunctor hV'.fromSpec).obj E.obj) :=
    E.obj.fromSpecSectionsEquiv hV'
  let eQΓ : Γ(Q.obj, V) ≃ₗ[Γ(X, V)]
      moduleSpecΓFunctor.obj ((restrictFunctor hV'.fromSpec).obj Q.obj) :=
    Q.obj.fromSpecSectionsEquiv hV'
  let fV : Γ(L.obj, V) →ₗ[Γ(X, V)] Γ(E.obj, V) := ((sectionsFunctor V).map f).hom
  let gV : Γ(E.obj, V) →ₗ[Γ(X, V)] Γ(Q.obj, V) := ((sectionsFunctor V).map g).hom
  have : Mono f := hSE.mono_f
  have : Epi g := hSE.epi_g
  have hfV : Function.Injective fV := sectionsFunctor_map_injective_of_mono f V
  have hgV : Function.Surjective gV :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen g V hV'
  have hnat_f (a : Γ(L.obj, V)) :
      (moduleSpecΓFunctor.map ((restrictFunctor hV'.fromSpec).map f)).hom (eLΓ a) =
        eEΓ (fV a) :=
    Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality L.obj f hV' a
  have hnat_g (y : Γ(E.obj, V)) :
      (moduleSpecΓFunctor.map ((restrictFunctor hV'.fromSpec).map g)).hom (eEΓ y) =
        eQΓ (gV y) :=
    Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality E.obj g hV' y
  have hfgV : Function.Exact fV gV := by
    have hfgΓ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSΓ.exact
    intro y
    constructor
    · intro hy
      have hy' : (moduleSpecΓFunctor.map ((restrictFunctor hV'.fromSpec).map g)).hom
          (eEΓ y) = 0 := by
        rw [hnat_g, hy, map_zero]
      obtain ⟨x', hx'⟩ := (hfgΓ (eEΓ y)).mp hy'
      refine ⟨eLΓ.symm x', eEΓ.injective ?_⟩
      rw [← hnat_f, eLΓ.apply_symm_apply]
      exact hx'
    · rintro ⟨a, rfl⟩
      apply eQΓ.injective
      rw [← hnat_g, ← hnat_f, map_zero]
      exact (hfgΓ _).mpr ⟨eLΓ a, rfl⟩
  have hfK : Function.Injective (fV.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hfV
  have hgK : Function.Surjective (gV.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective K hgV
  have hfgK : Function.Exact (fV.baseChange K) (gV.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_exact K hfgV
  have hfdE : Module.Finite K (K ⊗[Γ(X, V)] Γ(E.obj, V)) := by
    have : Module.Finite Γ(X, V) Γ(E.obj, V) :=
      (Scheme.Modules.isFiniteType_iff_finite_sections E.obj).mp inferInstance V hV'
    infer_instance
  have hrn := LinearMap.finrank_range_add_finrank_ker (gV.baseChange K)
  have hrange : LinearMap.range (gV.baseChange K) = ⊤ := LinearMap.range_eq_top.mpr hgK
  have hker : LinearMap.ker (gV.baseChange K) = LinearMap.range (fV.baseChange K) :=
    LinearMap.exact_iff.mp hfgK
  rw [hrange, finrank_top, hker, ← (LinearEquiv.ofInjective _ hfK).finrank_eq] at hrn
  have heL : Module.finrank K (K ⊗[Γ(X, V)] Γ(L.obj, V)) =
      Module.finrank K (L.obj.presheaf.stalk η) :=
    (L.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv.finrank_eq
  have heE : Module.finrank K (K ⊗[Γ(X, V)] Γ(E.obj, V)) =
      Module.finrank K (E.obj.presheaf.stalk η) :=
    (E.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv.finrank_eq
  have heQ : Module.finrank K (K ⊗[Γ(X, V)] Γ(Q.obj, V)) =
      Module.finrank K (Q.obj.presheaf.stalk η) :=
    (Q.obj.isBaseChange_germₗ ⟨η, hηV⟩ hV').equiv.finrank_eq
  have hLrk : Module.finrank K (L.obj.presheaf.stalk η) = L.rank η :=
    finrank_stalk_genericPoint_eq_rank L
  have hQrk : Module.finrank K (Q.obj.presheaf.stalk η) = Q.rank η :=
    finrank_stalk_genericPoint_eq_rank Q
  have hErk : Module.finrank K (E.obj.presheaf.stalk η) = E.rank η :=
    finrank_stalk_genericPoint_eq_rank E
  change L.rank η + Q.rank η = E.rank η
  omega

include k in
/-- Saturation of a nonzero morphism `s : L₁ ⟶ E` on a regular proper curve `C` produces a short
exact sequence `0 → L → E → Q → 0` of vector bundles with `rank L = 1` and `rank Q = r`. -/
private theorem exists_rankOne_shortExact {r : ℕ} (E : FixedRank C (r + 1)) :
    ∃ (L : FixedRank C 1) (Q : FixedRank C r)
      (f : L.obj.obj ⟶ E.obj.obj) (g : E.obj.obj ⟶ Q.obj.obj) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨L₁, s, hs⟩ := exists_nonzero_hom_invertible k E
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  let η : C := genericPoint C
  let ξ : Spec (C.residueField η) ⟶ C := C.fromSpecResidueField η
  let Q₀ : C.Modules := cokernel s
  have : Q₀.IsQuasicoherent := isQuasicoherent_cokernel s
  let π₀ : E.obj.obj ⟶ Q₀ := cokernel.π s
  let φ : E.obj.obj ⟶ (pushforward ξ).obj ((Scheme.Modules.pullback ξ).obj Q₀) :=
    π₀ ≫ (pullbackPushforwardAdjunction ξ).unit.app Q₀
  have : ((pushforward ξ).obj ((Scheme.Modules.pullback ξ).obj Q₀)).IsQuasicoherent :=
    isQuasicoherent_pushforward_pullback_genericPoint k Q₀
  let Lmod : C.Modules := kernel φ
  let Qmod : C.Modules := image φ
  have hLqc : Lmod.IsQuasicoherent := isQuasicoherent_kernel φ
  have hQqc : Qmod.IsQuasicoherent := isQuasicoherent_image φ
  have hw : kernel.ι φ ≫ factorThruImage φ = 0 := by
    rw [← cancel_mono (image.ι φ), Category.assoc, image.fac, kernel.condition, zero_comp]
  have hSE : (ShortComplex.mk (kernel.ι φ) (factorThruImage φ) hw).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ kernel.lift φ k (by
        dsimp only at hk
        rw [← image.fac φ, ← Category.assoc, hk, zero_comp]))
      (fun k hk ↦ kernel.lift_ι _ _ _)
      (fun k hk m hm ↦ ?_)
    apply equalizer.hom_ext
    simpa using hm
  have hLft : Lmod.IsFiniteType := by
    rw [Scheme.Modules.isFiniteType_iff_finite_sections]
    intro U hU
    have : IsNoetherianRing Γ(C, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : Module.Finite Γ(C, U) Γ(E.obj.obj, U) :=
      (Scheme.Modules.isFiniteType_iff_finite_sections E.obj.obj).mp inferInstance U hU
    have : IsNoetherian Γ(C, U) Γ(E.obj.obj, U) :=
      isNoetherian_of_isNoetherianRing_of_finite Γ(C, U) Γ(E.obj.obj, U)
    let f : Γ(Lmod, U) →ₗ[Γ(C, U)] Γ(E.obj.obj, U) :=
      ((sectionsFunctor U).map (kernel.ι φ)).hom
    exact Module.Finite.of_injective f (sectionsFunctor_map_injective_of_mono (kernel.ι φ) U)
  have hQft : Qmod.IsFiniteType := by
    rw [Scheme.Modules.isFiniteType_iff_finite_sections]
    intro U hU
    have : Module.Finite Γ(C, U) Γ(E.obj.obj, U) :=
      (Scheme.Modules.isFiniteType_iff_finite_sections E.obj.obj).mp inferInstance U hU
    let g : Γ(E.obj.obj, U) →ₗ[Γ(C, U)] Γ(Qmod, U) :=
      ((sectionsFunctor U).map (factorThruImage φ)).hom
    exact Module.Finite.of_surjective g
      (Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (factorThruImage φ) U hU)
  have hL_flf : Scheme.Modules.isFiniteLocallyFree C Lmod :=
    isFiniteLocallyFree_of_flat_stalks Lmod (saturation_kernel_flat k E φ hLft)
  have hQ_flf : Scheme.Modules.isFiniteLocallyFree C Qmod :=
    isFiniteLocallyFree_of_flat_stalks Qmod (saturation_image_flat k φ hQft)
  let Lflf : FiniteLocallyFreeSheaf C := ⟨Lmod, hL_flf⟩
  let Qflf : FiniteLocallyFreeSheaf C := ⟨Qmod, hQ_flf⟩
  have hLrk : Lflf.rank η = 1 := saturation_kernel_rank_eq_one k E L₁ s hs hL_flf hLft
  have hadd : Lflf.rank η + Qflf.rank η = r + 1 := by
    have h := shortExact_rank_add_genericPoint Lflf E.obj Qflf
      (kernel.ι φ) (factorThruImage φ) hw hSE
    rw [E.rank_apply] at h
    exact h
  have hQrk : Qflf.rank η = r := by omega
  let Lvb : FixedRank C 1 :=
    ⟨Lflf, (isConstantRank_iff Lflf 1).mpr fun x ↦
      (congrFun (Lflf.rank.isLocallyConstant.eq_const η) x).trans hLrk⟩
  let Qvb : FixedRank C r :=
    ⟨Qflf, (isConstantRank_iff Qflf r).mpr fun x ↦
      (congrFun (Qflf.rank.isLocallyConstant.eq_const η) x).trans hQrk⟩
  exact ⟨Lvb, Qvb, kernel.ι φ, factorThruImage φ, hw, hSE⟩

/-! ### Main theorem: `deg E = deg (det E)` on a regular proper curve -/

/-- Every rank-`0` vector bundle on a scheme is a zero object. -/
private lemma isZero_of_fixedRank_zero {X : Scheme.{u}} (F : FixedRank X 0) :
    IsZero F.obj.obj := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  apply TopCat.Presheaf.IsSheaf.section_ext F.obj.obj.isSheaf
  intro x hxU
  obtain ⟨W, hxW, σ, _, hfin⟩ := F.obj.exists_generatingSections x
  refine ⟨U ⊓ W, inf_le_left, ⟨hxU, hxW⟩, ?_⟩
  have hcard : Nat.card σ.I = 0 := by
    rw [← F.obj.rank_apply_eq_natCard hxW σ, F.rank_apply]
  have hEmpty : IsEmpty σ.I := by
    have : Finite σ.I := hfin
    exact (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr hfin)
  have hfree_zero : IsZero (SheafOfModules.free (R := X.ringCatSheaf.over W) σ.I) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    exact (SheafOfModules.freeHomEquiv _).injective (by ext i; exact IsEmpty.elim hEmpty i)
  have hW_zero : IsZero (F.obj.obj.over W) :=
    IsZero.of_iso hfree_zero (asIso σ.π).symm
  have h0 : 𝟙 (F.obj.obj.over W) = 0 := hW_zero.eq_of_src _ _
  have ha := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj.obj.over W ⟶ F.obj.obj.over W ↦
      α.val.app (.op (Over.mk (homOfLE inf_le_right : U ⊓ W ⟶ W)))) h0)
    (F.obj.obj.presheaf.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op m)
  have h1 : F.obj.obj.presheaf.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op m = 0 := ha
  simp [h1]

/-- **The degree of a vector bundle on a regular proper curve equals the degree of its
determinant.** -/
theorem vectorBundleDegree_eq_eulerDegree_determinant {r : ℕ} (E : FixedRank C r) :
    E.vectorBundleDegree k = ((determinant C r).obj E).eulerDegree k := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  have : (InvertibleSheaf.trivial C).obj.IsFiniteType := isFiniteType_trivial_obj C
  have := finiteDimensional_cohomology_of_isCurveOver k (InvertibleSheaf.trivial C).obj 1
  induction r with
  | zero =>
    let e : E.obj.obj ≅ (FixedRank.free C 0).obj.obj :=
      (isZero_of_fixedRank_zero E).iso (isZero_of_fixedRank_zero (FixedRank.free C 0))
    rw [FixedRank.vectorBundleDegree_congr k e, FixedRank.vectorBundleDegree_free,
      InvertibleSheaf.eulerDegree_congr k
        ((SheafOfModules.isInvertible C).ι.mapIso ((determinantZeroIso C).app E))]
    dsimp only [Functor.const_obj_obj]
    rw [InvertibleSheaf.eulerDegree_trivial]
  | succ r ih =>
    obtain ⟨L, Q, f, g, w, hSE⟩ := exists_rankOne_shortExact k E
    have hdeg_add : E.vectorBundleDegree k = L.vectorBundleDegree k + Q.vectorBundleDegree k :=
      FixedRank.vectorBundleDegree_add_of_shortExact_of_isCurveOver k hSE (by omega)
    have hL : L.vectorBundleDegree k = ((determinant C 1).obj L).eulerDegree k := by
      rw [FixedRank.vectorBundleDegree_eq_eulerDegree_toInvertible]
      exact InvertibleSheaf.eulerDegree_congr k
        (eqToIso (FixedRank.toInvertible_obj_obj C L) ≪≫
          ((Scheme.Modules.isFiniteLocallyFree C).ι.mapIso ((determinantOneIso C).app L)).symm)
    have hQ : Q.vectorBundleDegree k = ((determinant C r).obj Q).eulerDegree k := ih Q
    let E' : FixedRank C (1 + r) :=
      ⟨E.obj, (isConstantRank_iff E.obj (1 + r)).mpr fun x ↦
        (E.rank_apply x).trans (Nat.add_comm r 1)⟩
    have hdetIso :
        InvertibleSheaf.tensorProduct ((determinant C 1).obj L) ((determinant C r).obj Q) ≅
          (determinant C (1 + r)).obj E' :=
      determinantShortExactIso (E₂ := E') hSE
    have hdetEq : ((determinant C (1 + r)).obj E').obj ≅ ((determinant C (r + 1)).obj E).obj :=
      eqToIso (by
        rw [determinant_obj_obj, determinant_obj_obj]
        exact congrArg (fun n ↦ (SheafOfModules.exteriorPower C.sheaf n).obj E.obj.obj)
          (Nat.add_comm 1 r))
    have hdetDeg :
        ((determinant C 1).obj L).eulerDegree k + ((determinant C r).obj Q).eulerDegree k =
          ((determinant C (r + 1)).obj E).eulerDegree k := by
      rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
        ← LineBundleClass.eulerDegree_mul k (Scheme.IsCurveOver.coheight_le_one (k := k)),
        ← LineBundleClass.mk_tensorProduct, LineBundleClass.eulerDegree_mk]
      exact InvertibleSheaf.eulerDegree_congr k
        (((SheafOfModules.isInvertible C).ι.mapIso hdetIso) ≪≫ hdetEq)
    linarith

end

end TauCeti.AlgebraicGeometry
