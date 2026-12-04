/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
public import TauCeti.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperIntersection

/-!
# Stalk Length and Integral-Scheme Snapper Multiplicity

This module develops stalk lengths of `𝒪_X`-modules and the integral-scheme multiplicity formula
for Snapper intersection numbers:

* `AlgebraicGeometry.stalkLength`: the length of the stalk `M_x` over `𝒪_{X, x}`.
* `AlgebraicGeometry.stalkLinearMap`, `AlgebraicGeometry.stalkLinearEquiv`, and
  `AlgebraicGeometry.unitStalkLinearEquiv`: `𝒪_{X, x}`-linear stalk maps and equivalences.
* `AlgebraicGeometry.stalkLength_congr`, `AlgebraicGeometry.stalkLength_tensor_invertible`,
  `AlgebraicGeometry.stalkLength_unit_genericPoint`,
  `AlgebraicGeometry.stalkLength_pushforward_closedImmersion`, and
  `AlgebraicGeometry.stalkLength_shortExact`: invariance and exactness properties of stalk length.
* `AlgebraicGeometry.length_stalk_ne_top_of_minimal_support`: finiteness of stalk length at minimal
  points of the support of a coherent module on a locally Noetherian scheme.
* `AlgebraicGeometry.topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral`: proper closed subsets
  of an integral finite-type `k`-scheme have strictly smaller topological Krull dimension.
* `AlgebraicGeometry.snapperDiff_eq_stalkLength_mul_unit_of_isIntegral`: on an integral proper
  `k`-scheme `Z` of dimension `≤ d` carrying an ample line bundle,
  `Δ_{L₁, …, L_d}(G) = length(G_η) · Δ_{L₁, …, L_d}(𝒪_Z)`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

noncomputable section

section StalkLength

variable {X : Scheme.{u}}

private lemma isQuasicoherent_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isFiniteType_invertibleObj (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

/-- Exact stalk functor `X.Modules ⥤ AddCommGrpCat.{u}` at a point `x : X`. -/
@[expose] def moduleStalkFunctor (X : Scheme.{u}) (x : X) :
    X.Modules ⥤ AddCommGrpCat.{u} :=
  toSheaf X ⋙ TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

instance preservesFiniteLimits_moduleStalkFunctor (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits (moduleStalkFunctor X x) :=
  comp_preservesFiniteLimits _ _

instance preservesFiniteColimits_moduleStalkFunctor (X : Scheme.{u}) (x : X) :
    PreservesFiniteColimits (moduleStalkFunctor X x) :=
  comp_preservesFiniteColimits _ _

/-- The length of the stalk `M_x` as a module over the local ring `𝒪_{X, x}` (as a natural number,
returning `0` when the stalk has infinite length). -/
def stalkLength (M : X.Modules) (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat

/-- A zero stalk has stalk length `0`. -/
theorem stalkLength_eq_zero_of_subsingleton (M : X.Modules) (x : X)
    [Subsingleton (M.presheaf.stalk x)] :
    stalkLength M x = 0 := by
  unfold stalkLength
  rw [Module.length_eq_zero]
  rfl

/-- When `M_x` has finite length over `𝒪_{X, x}`, its stalk length is positive iff `M_x` is
nontrivial. -/
theorem stalkLength_pos_iff_nontrivial_of_ne_top (M : X.Modules) (x : X)
    (hfin : Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) ≠ ⊤) :
    0 < stalkLength M x ↔ Nontrivial (M.presheaf.stalk x) := by
  unfold stalkLength
  cases hv : Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) with
  | top => exact (hfin hv).elim
  | coe m =>
    rw [ENat.toNat_natCast, ← Module.length_pos_iff (R := X.presheaf.stalk x), hv]
    exact_mod_cast Iff.rfl

/-- Linear map on stalks at `x` induced by a morphism `f : M ⟶ N` of `𝒪_X`-modules. -/
def stalkLinearMap {M N : X.Modules} (f : M ⟶ N) (x : X) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  PresheafOfModules.stalkMapCommRing (S := X.presheaf) x f.val

/-- `stalkLinearMap f x` agrees pointwise with `(moduleStalkFunctor X x).map f`. -/
theorem stalkLinearMap_eq_moduleStalkFunctor_map {M N : X.Modules} (f : M ⟶ N) (x : X)
    (g : M.presheaf.stalk x) :
    stalkLinearMap f x g = (moduleStalkFunctor X x).map f g := by
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq g
  have h1 : stalkLinearMap f x (M.presheaf.germ U x hxU s) =
      N.presheaf.germ U x hxU (f.val.app (op U) s) :=
    PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x f.val U hxU s
  have h2 : (moduleStalkFunctor X x).map f (M.presheaf.germ U x hxU s) =
      N.presheaf.germ U x hxU (f.mapPresheaf.app (op U) s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU f.mapPresheaf s
  exact h1.trans h2.symm

/-- The stalk linear map of the identity morphism is the identity linear map. -/
@[simp]
theorem stalkLinearMap_id (M : X.Modules) (x : X) :
    stalkLinearMap (𝟙 M) x = LinearMap.id := by
  ext g
  rw [stalkLinearMap_eq_moduleStalkFunctor_map]
  let g' : (moduleStalkFunctor X x).obj M := g
  exact congrArg (fun u : (moduleStalkFunctor X x).obj M ⟶ _ ↦ u g')
    ((moduleStalkFunctor X x).map_id M)

private lemma stalkLinearMap_comp {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) (x : X) :
    stalkLinearMap (f ≫ g) x = (stalkLinearMap g x).comp (stalkLinearMap f x) := by
  ext m
  rw [LinearMap.comp_apply, stalkLinearMap_eq_moduleStalkFunctor_map,
    stalkLinearMap_eq_moduleStalkFunctor_map, stalkLinearMap_eq_moduleStalkFunctor_map]
  let m' : (moduleStalkFunctor X x).obj M := m
  exact congrArg (fun u : (moduleStalkFunctor X x).obj M ⟶ _ ↦ u m')
    ((moduleStalkFunctor X x).map_comp f g)

/-- Linear equivalence on stalks at `x` induced by an isomorphism `e : M ≅ N` of `𝒪_X`-modules. -/
def stalkLinearEquiv {M N : X.Modules} (e : M ≅ N) (x : X) :
    M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkLinearMap e.hom x) (stalkLinearMap e.inv x)
    (by rw [← stalkLinearMap_comp, e.inv_hom_id, stalkLinearMap_id])
    (by rw [← stalkLinearMap_comp, e.hom_inv_id, stalkLinearMap_id])

/-- Isomorphic `𝒪_X`-modules have the same stalk length at every point. -/
theorem stalkLength_congr {M N : X.Modules} (e : M ≅ N) (x : X) :
    stalkLength M x = stalkLength N x := by
  unfold stalkLength
  rw [(stalkLinearEquiv e x).length_eq]

private def stalkMapOverSection {M N : X.Modules} {U : X.Opens}
    (φ : M.over U ⟶ N.over U) {x : X} (hxU : x ∈ U) (V : X.Opens) (hxV : x ∈ V) :
    M.val.obj (op V) →+ N.presheaf.stalk x :=
  (N.presheaf.germ (V ⊓ U) x (⟨hxV, hxU⟩ : x ∈ V ⊓ U)).hom.comp
    ((φ.val.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))).hom.toAddMonoidHom.comp
      (M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op).hom)

private lemma stalkMapOverSection_compat {M N : X.Modules} {U : X.Opens}
    (φ : M.over U ⟶ N.over U) {x : X} (hxU : x ∈ U)
    {V W : X.Opens} (i : V ⟶ W) (hxV : x ∈ V) (m : M.val.obj (op W)) :
    stalkMapOverSection φ hxU V hxV (M.val.map i.op m) =
      stalkMapOverSection φ hxU W (i.le hxV) m := by
  have hxVU : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  have hxWU : x ∈ W ⊓ U := ⟨i.le hxV, hxU⟩
  let m' : Γ(M, W) := m
  change N.presheaf.germ (V ⊓ U) x hxVU
      (φ.val.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))
        (M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op (M.presheaf.map i.op m'))) =
    N.presheaf.germ (W ⊓ U) x hxWU
      (φ.val.app (op (Over.mk (homOfLE inf_le_right : W ⊓ U ⟶ U)))
        (M.presheaf.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op m'))
  let j : V ⊓ U ⟶ W ⊓ U := homOfLE (inf_le_inf i.le le_rfl)
  let k : Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U) ⟶
      Over.mk (homOfLE inf_le_right : W ⊓ U ⟶ U) := Over.homMk j
  have hm : M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op (M.presheaf.map i.op m') =
      M.presheaf.map j.op (M.presheaf.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op m') := by
    rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
      ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    rfl
  rw [hm]
  have hnat := PresheafOfModules.naturality_apply φ.val k.op
    (M.presheaf.map (homOfLE inf_le_left : W ⊓ U ⟶ W).op m')
  exact (congrArg (N.presheaf.germ (V ⊓ U) x hxVU) hnat).trans
    (TopCat.Presheaf.germ_res_apply N.presheaf j x hxVU _)

private lemma stalkMapOverSection_smul {M N : X.Modules} {U : X.Opens}
    (φ : M.over U ⟶ N.over U) {x : X} (hxU : x ∈ U)
    (V : X.Opens) (hxV : x ∈ V) (r : Γ(X, V)) (m : Γ(M, V)) :
    stalkMapOverSection φ hxU V hxV (r • m) =
      X.presheaf.germ V x hxV r • stalkMapOverSection φ hxU V hxV m := by
  have hxVU : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  let rVU : Γ(X, V ⊓ U) := X.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op r
  let mVU : Γ(M, V ⊓ U) := M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op m
  let φVU : Γ(M, V ⊓ U) →ₗ[Γ(X, V ⊓ U)] Γ(N, V ⊓ U) :=
    (φ.val.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))).hom
  have hsm : M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op (r • m) = rVU • mVU :=
    M.map_smul (homOfLE inf_le_left : V ⊓ U ⟶ V) r m
  have hφsm : φVU (rVU • mVU) = rVU • φVU mVU := φVU.map_smul rVU mVU
  change N.presheaf.germ (V ⊓ U) x hxVU (φVU (M.presheaf.map (homOfLE inf_le_left).op (r • m))) =
    X.presheaf.germ V x hxV r • N.presheaf.germ (V ⊓ U) x hxVU (φVU mVU)
  rw [hsm, hφsm, N.germ_smul x (V ⊓ U) hxVU]
  congr 1
  exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_left : V ⊓ U ⟶ V) x hxVU r

/-- Stalk linear map induced by a morphism on the slice over an open neighborhood `U` of `x`. -/
private def stalkMapOverCommRing {M N : X.Modules} {U : X.Opens}
    (φ : M.over U ⟶ N.over U) {x : X} (hxU : x ∈ U) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  M.val.stalkLiftCommRing (S := X.presheaf) x
    (stalkMapOverSection φ hxU)
    (stalkMapOverSection_compat φ hxU)
    (stalkMapOverSection_smul φ hxU)

private lemma stalkMapOverCommRing_germ {M N : X.Modules} {U : X.Opens}
    (φ : M.over U ⟶ N.over U) {x : X} (hxU : x ∈ U) {V : X.Opens} (i : V ⟶ U)
    (hxV : x ∈ V) (m : Γ(M, V)) :
    stalkMapOverCommRing φ hxU (M.presheaf.germ V x hxV m) =
      N.presheaf.germ V x hxV (φ.val.app (op (Over.mk i)) m) := by
  have hxVU : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  have hg : stalkMapOverCommRing φ hxU (M.presheaf.germ V x hxV m) =
      N.presheaf.germ (V ⊓ U) x hxVU
        (φ.val.app (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))
          (M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op m)) :=
    M.val.stalkLiftCommRing_germ (S := X.presheaf) x
      (stalkMapOverSection φ hxU) (stalkMapOverSection_compat φ hxU)
      (stalkMapOverSection_smul φ hxU) V hxV m
  let k : Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U) ⟶ Over.mk i :=
    Over.homMk (homOfLE inf_le_left)
  exact hg.trans ((congrArg (N.presheaf.germ (V ⊓ U) x hxVU)
    (PresheafOfModules.naturality_apply φ.val k.op m)).trans
      (TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE inf_le_left) x hxVU _))

private def stalkLinearEquivOfOverIso {M N : X.Modules} {U : X.Opens}
    (e : M.over U ≅ N.over U) {x : X} (hxU : x ∈ U) :
    M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMapOverCommRing e.hom hxU) (stalkMapOverCommRing e.inv hxU)
    (by
      ext g
      obtain ⟨V, hVU, hxV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq N.presheaf g hxU
      let s' : Γ(M, V) := e.inv.val.app (op (Over.mk (homOfLE hVU))) s
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        stalkMapOverCommRing_germ e.inv hxU (homOfLE hVU) hxV s]
      change stalkMapOverCommRing e.hom hxU (M.presheaf.germ V x hxV s') = _
      rw [stalkMapOverCommRing_germ e.hom hxU (homOfLE hVU) hxV s']
      congr 1
      exact congrArg (fun u : N.over U ⟶ N.over U ↦
        u.val.app (op (Over.mk (homOfLE hVU))) s) e.inv_hom_id)
    (by
      ext g
      obtain ⟨V, hVU, hxV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf g hxU
      let s' : Γ(N, V) := e.hom.val.app (op (Over.mk (homOfLE hVU))) s
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        stalkMapOverCommRing_germ e.hom hxU (homOfLE hVU) hxV s]
      change stalkMapOverCommRing e.inv hxU (N.presheaf.germ V x hxV s') = _
      rw [stalkMapOverCommRing_germ e.inv hxU (homOfLE hVU) hxV s']
      congr 1
      exact congrArg (fun u : M.over U ⟶ M.over U ↦
        u.val.app (op (Over.mk (homOfLE hVU))) s) e.hom_inv_id)

/-- Tensoring a module by an invertible sheaf does not change its stalk length at any point. -/
@[simp]
theorem stalkLength_tensor_invertible (M : X.Modules) (L : InvertibleSheaf X) (x : X) :
    stalkLength (M ⊗ L.obj) x = stalkLength M x := by
  have _ : L.obj.IsQuasicoherent := isQuasicoherent_invertibleObj L
  obtain ⟨U, t, hxU⟩ := exists_mem_trivialization L.obj x
  let eL : (Scheme.Modules.pullback U.ι).obj L.obj ≅ 𝟙_ U.toScheme.Modules :=
    ((restrictFunctorIsoPullback U.ι).app L.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t).symm
  let ePull : (Scheme.Modules.pullback U.ι).obj (M ⊗ L.obj) ≅
      (Scheme.Modules.pullback U.ι).obj M :=
    ((pullbackTensorRightIso U.ι L.obj).app M) ≪≫
      whiskerLeftIso ((Scheme.Modules.pullback U.ι).obj M) eL ≪≫
      (ρ_ ((Scheme.Modules.pullback U.ι).obj M))
  let eRest : (M ⊗ L.obj).restrict U.ι ≅ M.restrict U.ι :=
    ((restrictFunctorIsoPullback U.ι).app (M ⊗ L.obj)) ≪≫ ePull ≪≫
      ((restrictFunctorIsoPullback U.ι).app M).symm
  let eOver : (M ⊗ L.obj).over U ≅ M.over U :=
    ((Scheme.Modules.overEquiv U).unitIso.app ((M ⊗ L.obj).over U)) ≪≫
      (Scheme.Modules.overEquiv U).inverse.mapIso
        (((Scheme.Modules.overFunctorEquiv U).app (M ⊗ L.obj)) ≪≫ eRest ≪≫
          ((Scheme.Modules.overFunctorEquiv U).app M).symm) ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app (M.over U)).symm
  unfold stalkLength
  rw [(stalkLinearEquivOfOverIso eOver hxU).length_eq]

/-- The stalk of the structure sheaf `𝟙_ X.Modules` at `x` is linearly equivalent to `𝒪_{X, x}`. -/
def unitStalkLinearEquiv (X : Scheme.{u}) (x : X) :
    (𝟙_ X.Modules).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x := by
  let M1 : X.Modules := 𝟙_ X.Modules
  let φ : M1.presheaf.stalk x →ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
    M1.val.stalkLiftCommRing (S := X.presheaf) x
      (fun U hxU ↦ (X.presheaf.germ U x hxU).hom.toAddMonoidHom)
      (fun {U V} i hxU r ↦ TopCat.Presheaf.germ_res_apply X.presheaf i x hxU r)
      (fun U hxU r m ↦ (X.presheaf.germ U x hxU).hom.map_mul r m)
  let oneTop : Γ(M1, ⊤) := (1 : Γ(X, ⊤))
  let e1 : M1.presheaf.stalk x := M1.presheaf.germ ⊤ x (Opens.mem_top x) oneTop
  let ψ : X.presheaf.stalk x →ₗ[X.presheaf.stalk x] M1.presheaf.stalk x :=
    LinearMap.toSpanSingleton (X.presheaf.stalk x) (M1.presheaf.stalk x) e1
  refine LinearEquiv.ofLinearMap φ ψ ?_ ?_
  · apply LinearMap.ext_ring
    change φ ((1 : X.presheaf.stalk x) • e1) = 1
    rw [one_smul]
    have h1 : φ e1 = X.presheaf.germ ⊤ x (Opens.mem_top x) (1 : Γ(X, ⊤)) :=
      M1.val.stalkLiftCommRing_germ (S := X.presheaf) x _ _ _ ⊤ (Opens.mem_top x) oneTop
    exact h1.trans (map_one (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom)
  · ext g
    obtain ⟨U, hxU, r, rfl⟩ := M1.presheaf.exists_germ_eq g
    let rX : Γ(X, U) := r
    let oneU : Γ(M1, U) := (1 : Γ(X, U))
    change (φ (M1.presheaf.germ U x hxU r)) • e1 = M1.presheaf.germ U x hxU r
    have hφ : φ (M1.presheaf.germ U x hxU r) = X.presheaf.germ U x hxU rX :=
      M1.val.stalkLiftCommRing_germ (S := X.presheaf) x _ _ _ U hxU r
    rw [hφ]
    have he1 : e1 = M1.presheaf.germ U x hxU oneU := by
      have hres := TopCat.Presheaf.germ_res_apply M1.presheaf U.leTop x hxU oneTop
      have hmap : M1.presheaf.map U.leTop.op oneTop = oneU :=
        map_one (X.presheaf.map U.leTop.op).hom
      change M1.presheaf.germ ⊤ x (Opens.mem_top x) oneTop = _
      rw [← hres, hmap]
    rw [he1, ← M1.germ_smul x U hxU rX oneU]
    congr 1
    exact mul_one rX

/-- On an integral scheme, the stalk length of the structure sheaf at the generic point is `1`. -/
@[simp]
theorem stalkLength_unit_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    stalkLength (𝟙_ X.Modules) (genericPoint X) = 1 := by
  unfold stalkLength
  rw [(unitStalkLinearEquiv X (genericPoint X)).length_eq]
  let R := X.presheaf.stalk (genericPoint X)
  have hunit : ∀ a : R, a ≠ 0 → IsUnit a := fun a ha ↦
    isUnit_iff_ne_zero.mpr (show (a : X.functionField) ≠ 0 from ha)
  have hsimp : IsSimpleOrder (Submodule R R) := by
    refine ⟨fun I ↦ ?_⟩
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact Ideal.eq_top_of_isUnit_mem I haI (hunit a ha0)
  have _ : IsSimpleModule R R := (isSimpleModule_iff R R).mpr hsimp
  rw [Module.length_eq_one (R := R) (M := R)]
  rfl

/-- Stalk length is preserved by pushforward along a closed immersion `i : Z ⟶ X`. -/
theorem stalkLength_pushforward_closedImmersion {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules) (z : Z) :
    stalkLength ((pushforward i).obj G) (i.base z) = stalkLength G z := by
  let R := X.presheaf.stalk (i.base z)
  let S := Z.presheaf.stalk z
  let σ : R →+* S := (i.stalkMap z).hom
  let _ : Algebra R S := σ.toAlgebra
  let _ : Module R (G.presheaf.stalk z) := Module.compHom (G.presheaf.stalk z) σ
  have _ : IsScalarTower R S (G.presheaf.stalk z) := IsScalarTower.of_compHom R S _
  have hσ_surj : Function.Surjective σ := by
    intro g
    obtain ⟨W, hzW, s, rfl⟩ := Z.presheaf.exists_germ_eq g
    obtain ⟨_, ⟨U, hU, rfl⟩, hizU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (i.base z)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVle⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open
        (⟨hzW, hizU⟩ : z ∈ W ⊓ (i ⁻¹ᵁ U)) (W ⊓ (i ⁻¹ᵁ U)).isOpen
    have hpreAff : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
    obtain ⟨fZ, hfZle, hzfZ⟩ := hpreAff.exists_basicOpen_le (⟨z, hzV⟩ : V) hizU
    obtain ⟨fX, hfX⟩ := i.app_surjective U hU fZ
    have hpre_fX : i ⁻¹ᵁ X.basicOpen fX = Z.basicOpen fZ := by
      rw [Scheme.preimage_basicOpen, hfX]
    have hizfX : i.base z ∈ X.basicOpen fX := by
      change z ∈ i ⁻¹ᵁ X.basicOpen fX; rw [hpre_fX]; exact hzfZ
    have haff_fX : IsAffineOpen (X.basicOpen fX) := hU.basicOpen fX
    let s' : Γ(Z, i ⁻¹ᵁ X.basicOpen fX) :=
      Z.presheaf.map (homOfLE (hpre_fX.le.trans (hfZle.trans (hVle.trans inf_le_left)))).op s
    obtain ⟨r, hr⟩ := i.app_surjective (X.basicOpen fX) haff_fX s'
    refine ⟨X.presheaf.germ (X.basicOpen fX) (i.base z) hizfX r, ?_⟩
    change i.stalkMap z (X.presheaf.germ (X.basicOpen fX) (i.base z) hizfX r) = _
    rw [Scheme.Hom.germ_stalkMap_apply, hr]
    exact TopCat.Presheaf.germ_res_apply Z.presheaf
      (homOfLE (hpre_fX.le.trans (hfZle.trans (hVle.trans inf_le_left)))) z hizfX s
  let φ : ((pushforward i).obj G).presheaf.stalk (i.base z) →ₗ[R] G.presheaf.stalk z :=
    ((pushforward i).obj G).val.stalkLiftCommRing (S := X.presheaf) (i.base z)
      (fun V hzV ↦ (G.presheaf.germ (i ⁻¹ᵁ V) z hzV).hom)
      (fun {V W} j hzV s ↦ TopCat.Presheaf.germ_res_apply G.presheaf
        ((Opens.map i.base).map j) z hzV s)
      (fun V hzV r s ↦ by
        let s' : Γ(G, i ⁻¹ᵁ V) := s
        change G.presheaf.germ (i ⁻¹ᵁ V) z hzV (i.app V r • s') =
          σ (X.presheaf.germ V (i.base z) hzV r) • G.presheaf.germ (i ⁻¹ᵁ V) z hzV s'
        rw [G.germ_smul z (i ⁻¹ᵁ V) hzV]
        congr 1
        exact (Scheme.Hom.germ_stalkMap_apply i V z hzV r).symm)
  have hφ_germ (V : X.Opens) (hzV : i.base z ∈ V) (s : Γ((pushforward i).obj G, V)) :
      φ (((pushforward i).obj G).presheaf.germ V (i.base z) hzV s) =
        G.presheaf.germ (i ⁻¹ᵁ V) z hzV s :=
    ((pushforward i).obj G).val.stalkLiftCommRing_germ (S := X.presheaf) (i.base z) _ _ _ V hzV s
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro g₁ g₂ h
      obtain ⟨V₁, hz₁, s₁, rfl⟩ := ((pushforward i).obj G).presheaf.exists_germ_eq g₁
      obtain ⟨V₂, hz₂, s₂, rfl⟩ := ((pushforward i).obj G).presheaf.exists_germ_eq g₂
      rw [hφ_germ, hφ_germ] at h
      let s₁' : Γ(G, i ⁻¹ᵁ V₁) := s₁
      let s₂' : Γ(G, i ⁻¹ᵁ V₂) := s₂
      obtain ⟨W, hzW, j₁, j₂, hWeq⟩ := TopCat.Presheaf.germ_eq G.presheaf z hz₁ hz₂ s₁' s₂' h
      obtain ⟨Uset, hUopen, hUeq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
      let U : X.Opens := ⟨Uset, hUopen⟩
      have hzU : i.base z ∈ U := by
        have : z ∈ i.base ⁻¹' Uset := hUeq.symm ▸ hzW; exact this
      let V' : X.Opens := (V₁ ⊓ V₂) ⊓ U
      have hzV' : i.base z ∈ V' := ⟨⟨hz₁, hz₂⟩, hzU⟩
      have hpreV' : i ⁻¹ᵁ V' ≤ W := fun y hy ↦ by
        have : y ∈ i.base ⁻¹' Uset := hy.2; rwa [hUeq] at this
      rw [← TopCat.Presheaf.germ_res_apply ((pushforward i).obj G).presheaf
          (homOfLE (inf_le_left.trans inf_le_left) : V' ⟶ V₁) (i.base z) hzV' s₁,
        ← TopCat.Presheaf.germ_res_apply ((pushforward i).obj G).presheaf
          (homOfLE (inf_le_left.trans inf_le_right) : V' ⟶ V₂) (i.base z) hzV' s₂]
      congr 1
      let k₁ : i ⁻¹ᵁ V' ⟶ i ⁻¹ᵁ V₁ :=
        (Opens.map i.base).map (homOfLE (inf_le_left.trans inf_le_left))
      let k₂ : i ⁻¹ᵁ V' ⟶ i ⁻¹ᵁ V₂ :=
        (Opens.map i.base).map (homOfLE (inf_le_left.trans inf_le_right))
      change G.presheaf.map k₁.op s₁' = G.presheaf.map k₂.op s₂'
      have h1 : k₁ = homOfLE hpreV' ≫ j₁ := Subsingleton.elim _ _
      have h2 : k₂ = homOfLE hpreV' ≫ j₂ := Subsingleton.elim _ _
      rw [h1, h2, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hWeq]
    · intro g
      obtain ⟨W, hzW, s, rfl⟩ := G.presheaf.exists_germ_eq g
      obtain ⟨Uset, hUopen, hUeq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
      let U : X.Opens := ⟨Uset, hUopen⟩
      have hpre : i ⁻¹ᵁ U = W := Opens.ext hUeq
      have hzU : i.base z ∈ U := by
        have : z ∈ i.base ⁻¹' Uset := hUeq.symm ▸ hzW; exact this
      let s' : Γ((pushforward i).obj G, U) := G.presheaf.map (eqToHom hpre).op s
      refine ⟨((pushforward i).obj G).presheaf.germ U (i.base z) hzU s', ?_⟩
      rw [hφ_germ]
      exact TopCat.Presheaf.germ_res_apply G.presheaf (eqToHom hpre) z hzU s
  unfold stalkLength
  rw [(LinearEquiv.ofBijective φ hφ_bij).length_eq]
  exact congrArg ENat.toNat (Module.length_eq_of_surjective (R := S) (S := R) hσ_surj)

/-- Stalk length is additive on short exact sequences when the middle stalk has finite length. -/
theorem stalkLength_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) (x : X)
    (hfin : Module.length (X.presheaf.stalk x) (S.X₂.presheaf.stalk x) ≠ ⊤) :
    stalkLength S.X₂ x = stalkLength S.X₁ x + stalkLength S.X₃ x := by
  let Sx := S.map (moduleStalkFunctor X x)
  have hSx : Sx.ShortExact := hS.map_of_exact (moduleStalkFunctor X x)
  have hfeq : (stalkLinearMap S.f x : S.X₁.presheaf.stalk x → S.X₂.presheaf.stalk x) = Sx.f :=
    funext (stalkLinearMap_eq_moduleStalkFunctor_map S.f x)
  have hgeq : (stalkLinearMap S.g x : S.X₂.presheaf.stalk x → S.X₃.presheaf.stalk x) = Sx.g :=
    funext (stalkLinearMap_eq_moduleStalkFunctor_map S.g x)
  have hf_inj : Function.Injective (stalkLinearMap S.f x) := by
    rw [hfeq]; exact (AddCommGrpCat.mono_iff_injective Sx.f).mp hSx.mono_f
  have hg_surj : Function.Surjective (stalkLinearMap S.g x) := by
    rw [hgeq]; exact (AddCommGrpCat.epi_iff_surjective Sx.g).mp hSx.epi_g
  have hex : Function.Exact (stalkLinearMap S.f x) (stalkLinearMap S.g x) := fun b ↦ by
    have h := (ShortComplex.ab_exact_iff_function_exact Sx).mp hSx.exact b
    constructor
    · intro hb
      rw [stalkLinearMap_eq_moduleStalkFunctor_map] at hb
      obtain ⟨a, ha⟩ := h.mp hb
      exact ⟨a, (stalkLinearMap_eq_moduleStalkFunctor_map S.f x a).trans ha⟩
    · rintro ⟨a, rfl⟩
      rw [stalkLinearMap_eq_moduleStalkFunctor_map]
      exact h.mpr ⟨a, (stalkLinearMap_eq_moduleStalkFunctor_map S.f x a).symm⟩
  have hlen : Module.length (X.presheaf.stalk x) (S.X₂.presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) (S.X₁.presheaf.stalk x) +
        Module.length (X.presheaf.stalk x) (S.X₃.presheaf.stalk x) :=
    Module.length_eq_add_of_exact (stalkLinearMap S.f x) (stalkLinearMap S.g x)
      hf_inj hg_surj hex
  have h1ne : Module.length (X.presheaf.stalk x) (S.X₁.presheaf.stalk x) ≠ ⊤ := by
    intro htop; rw [htop, top_add] at hlen; exact hfin hlen
  have h3ne : Module.length (X.presheaf.stalk x) (S.X₃.presheaf.stalk x) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hlen; exact hfin hlen
  unfold stalkLength
  rw [hlen, ENat.toNat_add h1ne h3ne]

/-- If `x` is a minimal point of `supportSet M` under specialization (no point of `supportSet M`
strictly generalizes `x`), then the stalk `M_x` has finite length over `𝒪_{X, x}`. -/
theorem length_stalk_ne_top_of_minimal_support [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X)
    (hmin : ∀ y ∈ supportSet M, y ⤳ x → y = x) :
    Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) ≠ ⊤ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(X, U)
  let A := X.presheaf.stalk x
  let N := M.presheaf.stalk x
  let p := hU.primeIdealOf ⟨x, hxU⟩
  let _ : Algebra R A := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let _ : Module R N := M.moduleSectionStalk ⟨x, hxU⟩
  have _ : IsScalarTower R A N := M.isScalarTower_sectionStalk ⟨x, hxU⟩
  have _ : IsLocalization.AtPrime A p.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  have hRnoeth : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have _ : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl A hRnoeth
  have hMfin : Module.Finite R Γ(M, U) :=
    Scheme.Modules.finite_sections_of_isAffineOpen M U hU
  have hloc : IsLocalizedModule p.asIdeal.primeCompl (M.germₗ ⟨x, hxU⟩) :=
    M.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  have hNAfin : Module.Finite A N := by
    let _ := Classical.decEq N
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Γ(M, U))
    refine ⟨⟨s.image (M.germₗ ⟨x, hxU⟩), eq_top_iff.mpr fun n _ ↦ ?_⟩⟩
    obtain ⟨⟨m, t⟩, hm⟩ := hloc.surj n
    obtain ⟨u, hu⟩ := IsLocalization.map_units A t
    have hsm : m ∈ Submodule.span R (s : Set Γ(M, U)) := hs.symm ▸ Submodule.mem_top
    have hgm : M.germₗ ⟨x, hxU⟩ m ∈ Submodule.span A (s.image (M.germₗ ⟨x, hxU⟩) : Set N) := by
      refine Submodule.span_induction ?_
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ ha ↦ ?_) hsm
      · intro b hb
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      · rw [LinearMap.map_smul, ← algebraMap_smul A r]
        exact Submodule.smul_mem _ _ ha
    have hn_eq : n = (u⁻¹ : Aˣ) • M.germₗ ⟨x, hxU⟩ m := by
      have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨x, hxU⟩ m := by
        rw [algebraMap_smul]; exact hm
      rw [← hu] at h1
      calc n = u⁻¹ • (u • n) := by rw [inv_smul_smul]
        _ = u⁻¹ • M.germₗ ⟨x, hxU⟩ m := congrArg (u⁻¹ • ·) ((Units.smul_def u n).trans h1)
    rw [hn_eq]
    exact Submodule.smul_mem _ _ hgm
  let I : Ideal A := Module.annihilator A N
  let Q := A ⧸ I
  have _ : IsNoetherianRing Q := inferInstance
  have hkrull : Ring.KrullDimLE 0 Q := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    let q : Ideal A := P.comap (Ideal.Quotient.mk I)
    have hqP : q.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) P
    have hIq : I ≤ q := fun a ha ↦ by
      change Ideal.Quotient.mk I a ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact P.zero_mem
    let q' : Ideal R := q.comap (algebraMap R A)
    have hq'P : q'.IsPrime := Ideal.comap_isPrime (algebraMap R A) q
    have hq'le : q' ≤ p.asIdeal := by
      intro r hr
      by_contra hrp
      have hu : IsUnit (algebraMap R A r) :=
        IsLocalization.map_units A (⟨r, hrp⟩ : p.asIdeal.primeCompl)
      exact hqP.ne_top (Ideal.eq_top_of_isUnit_mem q hr hu)
    have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    let y : X := hU.fromSpec ⟨q', hq'P⟩
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨⟨q', hq'P⟩, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hy_prime : hU.primeIdealOf ⟨y, hyU⟩ = ⟨q', hq'P⟩ := by
      apply hU.fromSpec.isOpenEmbedding.injective
      exact hU.fromSpec_primeIdealOf ⟨y, hyU⟩
    have hyx : y ⤳ x := by
      have hsp : (⟨q', hq'P⟩ : PrimeSpectrum R) ⤳ p :=
        (PrimeSpectrum.le_iff_specializes _ _).mp hq'le
      have hsp' := hsp.map hU.fromSpec.continuous
      rwa [hU.fromSpec_primeIdealOf] at hsp'
    have hann : Module.annihilator R Γ(M, U) ≤ q' := by
      intro r hr
      apply hIq
      rw [Module.mem_annihilator]
      intro n
      obtain ⟨⟨m, t⟩, hm⟩ := hloc.surj n
      obtain ⟨u, hu⟩ := IsLocalization.map_units A t
      have hn_eq : n = (u⁻¹ : Aˣ) • M.germₗ ⟨x, hxU⟩ m := by
        have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨x, hxU⟩ m := by
          rw [algebraMap_smul]; exact hm
        rw [← hu] at h1
        calc n = u⁻¹ • (u • n) := by rw [inv_smul_smul]
          _ = u⁻¹ • M.germₗ ⟨x, hxU⟩ m := congrArg (u⁻¹ • ·) ((Units.smul_def u n).trans h1)
      rw [hn_eq, smul_comm, algebraMap_smul, ← LinearMap.map_smul,
        Module.mem_annihilator.mp hr m, map_zero, smul_zero]
    have hysupp : y ∈ supportSet M := by
      have hMall : ∀ V : X.affineOpens, Module.Finite Γ(X, V) Γ(M, V) :=
        fun V ↦ Scheme.Modules.finite_sections_of_isAffineOpen M V.1 V.2
      have hzero : y ∈ X.zeroLocus (U := U) (Module.annihilator R Γ(M, U)) ↔
          Module.annihilator R Γ(M, U) ≤ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
        simp [Scheme.mem_zeroLocus_iff,
          hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hyU⟩, IsConcreteLE.le_iff]
        rfl
      rw [mem_supportSet_iff, ← M.mem_support_annihilator_iff_nontrivial_stalk hMall,
        Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU,
        Scheme.Modules.annihilator_ideal, hzero, hy_prime]
      exact hann
    have hy_eq : y = x := hmin y hysupp hyx
    have hq'_eq : q' = p.asIdeal := by
      have h := congrArg (fun z : U ↦ (hU.primeIdealOf z).asIdeal)
        (Subtype.ext (show (⟨y, hyU⟩ : U).1 = (⟨x, hxU⟩ : U).1 from hy_eq))
      rw [hy_prime] at h
      exact h
    have hq_eq : q = IsLocalRing.maximalIdeal A := by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hqP.ne_top) fun a ha ↦ ?_
      obtain ⟨⟨r, s⟩, hsr⟩ := IsLocalization.surj p.asIdeal.primeCompl a
      have hr : r ∈ p.asIdeal := by
        by_contra hrp
        have hru : IsUnit (algebraMap R A r) :=
          IsLocalization.map_units A (⟨r, hrp⟩ : p.asIdeal.primeCompl)
        have hau : IsUnit a := isUnit_of_mul_isUnit_left (hsr ▸ hru)
        exact IsLocalRing.notMem_maximalIdeal.mpr hau ha
      have hra : algebraMap R A r ∈ q := by
        change r ∈ q'
        rw [hq'_eq]
        exact hr
      obtain ⟨u, hu⟩ := IsLocalization.map_units A s
      have ha_eq : a = (u⁻¹ : Aˣ) • algebraMap R A r := by
        rw [← hsr, ← hu, Units.smul_def, smul_eq_mul, mul_comm a (u : A), ← mul_assoc,
          Units.inv_mul, one_mul]
      rw [ha_eq]
      exact q.smul_mem _ hra
    have hq_max : q.IsMaximal := hq_eq ▸ IsLocalRing.maximalIdeal.isMaximal A
    rw [Ideal.isMaximal_iff]
    refine ⟨P.eq_top_iff_one.not.mp hP.ne_top, fun J x hPJ hxP hxJ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have haq : a ∉ q := hxP
    have htop : q ⊔ Ideal.span {a} = ⊤ :=
      by_contra fun hne ↦
        haq (hq_max.eq_of_le hne le_sup_left ▸
          (le_sup_right : Ideal.span {a} ≤ q ⊔ Ideal.span {a}) (Ideal.subset_span rfl))
    have h1 : (1 : A) ∈ q ⊔ Ideal.span {a} := htop.symm ▸ Submodule.mem_top
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
    have h1Q : (1 : Q) = Ideal.Quotient.mk I b +
        Ideal.Quotient.mk I a * Ideal.Quotient.mk I r := by
      have := congrArg (Ideal.Quotient.mk I) hbc
      simpa only [map_add, map_mul, map_one] using this.symm
    rw [h1Q]
    exact J.add_mem (hPJ hb) (J.mul_mem_right _ hxJ)
  have _ : IsArtinianRing Q := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let endQ : Q →+* AddMonoid.End N :=
    Ideal.Quotient.lift I (Module.toAddMonoidEnd A N) fun a ha ↦ by
      ext n; exact Module.mem_annihilator.mp ha n
  let _ : Module Q N := Module.compHom N endQ
  have _ : IsScalarTower A Q N := IsScalarTower.of_algebraMap_smul fun a n ↦ rfl
  have _ : Module.Finite Q N := Module.Finite.of_restrictScalars_finite A Q N
  have _ : IsArtinian Q N := isArtinian_of_fg_of_artinian' (R := Q) (M := N)
  have _ : _root_.IsNoetherian Q N := isNoetherian_of_isNoetherianRing_of_finite Q N
  have hQne : Module.length Q N ≠ ⊤ := Module.length_ne_top
  rwa [Module.length_eq_of_surjective (R := Q) (S := A) Ideal.Quotient.mk_surjective]

/-- On an integral scheme locally of finite type over a field, any proper closed subset has
strictly smaller topological Krull dimension than the whole scheme. -/
theorem topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral {k : Type u} [Field k]
    {Z : Scheme.{u}} [IsIntegral Z] [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    {S : Set Z} (hSclosed : IsClosed S) (hη : genericPoint Z ∉ S) :
    topologicalKrullDim S < topologicalKrullDim Z := by
  have hZdim : topologicalKrullDim Z =
      ((Algebra.trdeg k (Z.residueField (genericPoint Z))).toNat : WithBot ℕ∞) := by
    have hcl : closure ({genericPoint Z} : Set Z) = Set.univ := genericPoint_spec Z
    rw [← (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq, ← hcl]
    exact topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField k (genericPoint Z)
  set d : ℕ := (Algebra.trdeg k (Z.residueField (genericPoint Z))).toNat
  rw [hZdim]
  by_contra hnot
  have hge : (d : WithBot ℕ∞) ≤ topologicalKrullDim S := le_of_not_gt hnot
  obtain ⟨p, hp⟩ := Order.le_krullDim_iff.mp hge
  let f : IrreducibleCloseds S → IrreducibleCloseds Z := fun C ↦
    ⟨Subtype.val '' C.carrier,
      C.isIrreducible.image Subtype.val continuous_subtype_val.continuousOn,
      hSclosed.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed⟩
  have hf_strict : StrictMono f := fun C₁ C₂ hlt ↦
    lt_of_le_of_ne (Set.image_mono hlt.le) fun heq ↦ hlt.ne
      (IrreducibleCloseds.ext (Set.image_injective.mpr Subtype.val_injective
        (congrArg SetLike.coe heq)))
  let q : LTSeries (IrreducibleCloseds Z) := p.map f hf_strict
  let topC : IrreducibleCloseds Z :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
  have hlast : q.last < topC := by
    refine lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ hη ?_
    have hmem : genericPoint Z ∈ (q.last : Set Z) := heq ▸ Set.mem_univ _
    have hmem' : genericPoint Z ∈ Subtype.val '' (p.last : Set S) := hmem
    obtain ⟨⟨y, hyS⟩, _, rfl⟩ := hmem'
    exact hyS
  let q' : LTSeries (IrreducibleCloseds Z) := q.snoc topC hlast
  have hlen : (q'.length : WithBot ℕ∞) ≤ topologicalKrullDim Z :=
    Order.LTSeries.length_le_krullDim q'
  rw [hZdim] at hlen
  have hq'len : q'.length = d + 1 := by
    simp [q', q, hp]
  rw [hq'len] at hlen
  have hnat : d + 1 ≤ d := by exact_mod_cast hlen
  omega

/-- **Integral-scheme Snapper multiplicity formula**: on an integral proper `k`-scheme `Z` of
dimension `≤ d` carrying an ample line bundle `H`, the `d`-fold Snapper difference of any coherent
sheaf `G` equals its generic stalk length times the `d`-fold Snapper difference of `𝒪_Z`. -/
theorem snapperDiff_eq_stalkLength_mul_unit_of_isIntegral (k : Type u) [Field k] [Infinite k]
    {Z : Scheme.{u}} [IsIntegral Z] [Z.Over (Spec (.of k))] [IsProper (Z ↘ Spec (.of k))]
    (H : InvertibleSheaf Z) (hH : H.IsAmple)
    {d : ℕ} (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
    (Ls : List (InvertibleSheaf Z)) (hLs : Ls.length = d)
    (G : Z.Modules) [G.IsCoherent] :
    snapperDiff k Ls G =
      (stalkLength G (genericPoint Z) : ℤ) * snapperDiff k Ls (𝟙_ Z.Modules) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
  have _ : IsLocallyNoetherian Z := inferInstance
  let _ : HasFiniteBiproducts Z.Modules := Abelian.hasFiniteBiproducts
  have hlen_fin : ∀ (F : Z.Modules) [F.IsCoherent],
      Module.length (Z.presheaf.stalk (genericPoint Z))
        (F.presheaf.stalk (genericPoint Z)) ≠ ⊤ := by
    intro F _
    refine length_stalk_ne_top_of_minimal_support F (genericPoint Z) fun y _ hy ↦ ?_
    have hcl_y : closure ({y} : Set Z) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
      have hgen_z : genericPoint Z ⤳ z :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Z).symm ▸ Set.mem_univ z)
      exact specializes_iff_mem_closure.mp (hy.trans hgen_z)
    exact ((genericPoint_spec Z).eq hcl_y).symm
  have hsupp_le : ∀ (F : Z.Modules), supportDim F ≤ (d : WithBot ℕ∞) := fun F ↦
    Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hd
  suffices h : ∀ (r : ℕ) (F : Z.Modules) [F.IsCoherent],
      stalkLength F (genericPoint Z) = r →
      snapperDiff k Ls F = (r : ℤ) * snapperDiff k Ls (𝟙_ Z.Modules) from
    h (stalkLength G (genericPoint Z)) G rfl
  intro r
  induction r with
  | zero =>
    intro F _ h0
    simp only [Nat.cast_zero, zero_mul]
    have hlen0 : Module.length (Z.presheaf.stalk (genericPoint Z))
        (F.presheaf.stalk (genericPoint Z)) = 0 := by
      have hne := hlen_fin F
      unfold stalkLength at h0
      cases hval : Module.length (Z.presheaf.stalk (genericPoint Z))
          (F.presheaf.stalk (genericPoint Z)) with
      | top => exact (hne hval).elim
      | coe m =>
        rw [hval, ENat.toNat_natCast] at h0
        simp [h0]
    have hsub : Subsingleton (F.presheaf.stalk (genericPoint Z)) :=
      Module.length_eq_zero_iff.mp hlen0
    have hη_not : genericPoint Z ∉ supportSet F := by
      rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial]
      exact not_not.mpr hsub
    have hlt : supportDim F < (Ls.length : WithBot ℕ∞) := by
      rw [hLs]
      exact (topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
        (isClosed_supportSet F) hη_not).trans_le hd
    exact snapperDiff_eq_zero_of_supportDim_lt k H hH Ls F hlt
  | succ r ih =>
    intro F _ hr
    obtain ⟨m₀, hm₀⟩ := serre_theoremA_of_isAmple (R := k) H hH F
    obtain ⟨N, φ, hφ⟩ := hm₀ m₀ le_rfl
    let F' : Z.Modules := F ⊗ (H.zpow (m₀ : ℤ)).obj
    have _ : (H.zpow (m₀ : ℤ)).obj.IsFinitePresentation :=
      (isCoherent_iff_isFinitePresentation _).mp
        ((isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
          ⟨isQuasicoherent_invertibleObj _, isFiniteType_invertibleObj _⟩)
    have _ : F'.IsCoherent := Scheme.Modules.isCoherent_tensorObj_of_left F _
    have hF'_snap : snapperDiff k Ls F' = snapperDiff k Ls F := by
      have hsupF : supportDim F ≤ (Ls.length : WithBot ℕ∞) := hLs ▸ hsupp_le F
      exact snapperDiff_tensor_right_eq_of_supportDim_le k H hH Ls F hsupF (H.zpow (m₀ : ℤ))
    have hF'_len : stalkLength F' (genericPoint Z) = r + 1 :=
      (stalkLength_tensor_invertible F (H.zpow (m₀ : ℤ)) (genericPoint Z)).trans hr
    have hF'_nt : Nontrivial (F'.presheaf.stalk (genericPoint Z)) := by
      have hpos : 0 < Module.length (Z.presheaf.stalk (genericPoint Z))
          (F'.presheaf.stalk (genericPoint Z)) := by
        have hne := hlen_fin F'
        unfold stalkLength at hF'_len
        cases hval : Module.length (Z.presheaf.stalk (genericPoint Z))
            (F'.presheaf.stalk (genericPoint Z)) with
        | top => exact (hne hval).elim
        | coe m =>
          rw [hval, ENat.toNat_natCast] at hF'_len
          rw [hF'_len]
          exact_mod_cast Nat.succ_pos r
      exact Module.length_pos_iff.mp hpos
    let stalkF := moduleStalkFunctor Z (genericPoint Z)
    have _ : stalkF.Additive := Functor.additive_of_preserves_binary_products stalkF
    have hex_i : ∃ i : Fin N,
        stalkLinearMap (biproduct.ι (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫ φ) (genericPoint Z) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hepi : Epi (stalkF.map φ) := stalkF.map_epi φ
      have hzero : stalkF.map φ = 0 := by
        have hfac : φ = ∑ i : Fin N,
            biproduct.π (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫
              (biproduct.ι (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫ φ) := by
          calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
            _ = (∑ i : Fin N, biproduct.π (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫
                  biproduct.ι (fun _ : Fin N ↦ 𝟙_ Z.Modules) i) ≫ φ := by
                rw [biproduct.total]
            _ = ∑ i : Fin N, biproduct.π (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫
                  (biproduct.ι (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫ φ) := by
                rw [Preadditive.sum_comp]
                exact Finset.sum_congr rfl fun _ _ ↦ Category.assoc _ _ _
        rw [hfac, Functor.map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Functor.map_comp]
        have hi0 : stalkF.map (biproduct.ι (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫ φ) = 0 := by
          ext g
          have hgi := congrArg (fun f ↦ f g) (hall i)
          exact (stalkLinearMap_eq_moduleStalkFunctor_map _ _ g).symm.trans hgi
        rw [hi0, Limits.comp_zero]
      have _ : Nontrivial (stalkF.obj F') := hF'_nt
      obtain ⟨y, hy⟩ := exists_ne (0 : stalkF.obj F')
      obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective (stalkF.map φ)).mp hepi y
      rw [hzero] at hx
      exact hy hx.symm
    obtain ⟨i, hi⟩ := hex_i
    let ψ : 𝟙_ Z.Modules ⟶ F' := biproduct.ι (fun _ : Fin N ↦ 𝟙_ Z.Modules) i ≫ φ
    have _ : (kernel ψ).IsCoherent := inferInstance
    have _ : (cokernel ψ).IsCoherent := inferInstance
    have hunit : ∀ a : Z.presheaf.stalk (genericPoint Z), a ≠ 0 → IsUnit a := fun a ha ↦
      isUnit_iff_ne_zero.mpr (show (a : Z.functionField) ≠ 0 from ha)
    have hψ_inj : Function.Injective (stalkLinearMap ψ (genericPoint Z)) := by
      let eU := unitStalkLinearEquiv Z (genericPoint Z)
      let f : Z.presheaf.stalk (genericPoint Z) →ₗ[Z.presheaf.stalk (genericPoint Z)]
          F'.presheaf.stalk (genericPoint Z) :=
        (stalkLinearMap ψ (genericPoint Z)).comp eU.symm.toLinearMap
      have hfne : f ≠ 0 := by
        intro h0
        apply hi
        ext g
        have := congrArg (fun h ↦ h (eU g)) h0
        simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, LinearMap.zero_apply] using this
      have hf1 : f 1 ≠ 0 := fun h1 ↦ hfne (LinearMap.ext_ring h1)
      intro a b hab
      apply eU.injective
      have hfab : f (eU a - eU b) = 0 := by
        rw [← map_sub eU]
        change stalkLinearMap ψ (genericPoint Z) (eU.symm (eU (a - b))) = 0
        rw [eU.symm_apply_apply, map_sub, hab, sub_self]
      have hsc : (eU a - eU b) • f 1 = 0 := by
        rw [← f.map_smul, smul_eq_mul, mul_one]; exact hfab
      by_contra hne
      have hsub_ne : eU a - eU b ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨u, hu⟩ := hunit (eU a - eU b) hsub_ne
      apply hf1
      calc f 1 = u⁻¹ • (u • f 1) := by rw [inv_smul_smul]
        _ = u⁻¹ • ((eU a - eU b) • f 1) := by
          congr 1
          exact (Units.smul_def u (f 1)).trans (congrArg (· • f 1) hu)
        _ = 0 := by rw [hsc, smul_zero]
    have hker_sub : Subsingleton ((kernel ψ).presheaf.stalk (genericPoint Z)) := by
      have hmono_ker : Mono (stalkF.map (kernel.ι ψ)) := stalkF.map_mono (kernel.ι ψ)
      refine (subsingleton_iff_forall_eq 0).mpr fun g ↦ ?_
      have h0 : stalkLinearMap ψ (genericPoint Z) (stalkLinearMap (kernel.ι ψ) (genericPoint Z) g) =
          0 := by
        rw [← LinearMap.comp_apply, ← stalkLinearMap_comp, kernel.condition]
        rw [stalkLinearMap_eq_moduleStalkFunctor_map]
        change stalkF.map (0 : kernel ψ ⟶ F') g = 0
        rw [stalkF.map_zero]; rfl
      have h1 : stalkLinearMap (kernel.ι ψ) (genericPoint Z) g = 0 :=
        hψ_inj (h0.trans (map_zero _).symm)
      have h2 : stalkF.map (kernel.ι ψ) g = stalkF.map (kernel.ι ψ) 0 := by
        rw [map_zero]
        exact (stalkLinearMap_eq_moduleStalkFunctor_map _ _ g).symm.trans h1
      exact (AddCommGrpCat.mono_iff_injective (stalkF.map (kernel.ι ψ))).mp hmono_ker h2
    have hker_snap : snapperDiff k Ls (kernel ψ) = 0 := by
      have hη_not : genericPoint Z ∉ supportSet (kernel ψ) := by
        rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial]
        exact not_not.mpr hker_sub
      exact snapperDiff_eq_zero_of_supportDim_lt k H hH Ls (kernel ψ)
        (hLs ▸ (topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
          (isClosed_supportSet (kernel ψ)) hη_not).trans_le hd)
    have hcok_len : stalkLength (cokernel ψ) (genericPoint Z) = r := by
      let hScok : ShortComplex Z.Modules := ShortComplex.mk ψ (cokernel.π ψ) (cokernel.condition ψ)
      have hex_cok : (hScok.map stalkF).Exact :=
        (ShortComplex.exact_of_g_is_cokernel hScok (cokernelIsCokernel ψ)).map stalkF
      have hepi_cok : Epi (stalkF.map (cokernel.π ψ)) := stalkF.map_epi (cokernel.π ψ)
      have hπeq : (stalkLinearMap (cokernel.π ψ) (genericPoint Z) :
            F'.presheaf.stalk (genericPoint Z) → (cokernel ψ).presheaf.stalk (genericPoint Z)) =
          (hScok.map stalkF).g :=
        funext (stalkLinearMap_eq_moduleStalkFunctor_map (cokernel.π ψ) (genericPoint Z))
      have hlen_add := Module.length_eq_add_of_exact
        (stalkLinearMap ψ (genericPoint Z)) (stalkLinearMap (cokernel.π ψ) (genericPoint Z))
        hψ_inj
        (by rw [hπeq]; exact (AddCommGrpCat.epi_iff_surjective _).mp hepi_cok)
        (fun b ↦ by
          have h := (ShortComplex.ab_exact_iff_function_exact (hScok.map stalkF)).mp hex_cok b
          constructor
          · intro hb
            rw [stalkLinearMap_eq_moduleStalkFunctor_map] at hb
            obtain ⟨a, ha⟩ := h.mp hb
            exact ⟨a, (stalkLinearMap_eq_moduleStalkFunctor_map ψ (genericPoint Z) a).trans ha⟩
          · rintro ⟨a, rfl⟩
            rw [stalkLinearMap_eq_moduleStalkFunctor_map]
            exact h.mpr ⟨a, (stalkLinearMap_eq_moduleStalkFunctor_map ψ (genericPoint Z) a).symm⟩)
      have hneF' := hlen_fin F'
      have hneU : Module.length (Z.presheaf.stalk (genericPoint Z))
          ((𝟙_ Z.Modules).presheaf.stalk (genericPoint Z)) ≠ ⊤ := by
        intro htop; rw [htop, top_add] at hlen_add; exact hneF' hlen_add
      have hneC : Module.length (Z.presheaf.stalk (genericPoint Z))
          ((cokernel ψ).presheaf.stalk (genericPoint Z)) ≠ ⊤ := by
        intro htop; rw [htop, add_top] at hlen_add; exact hneF' hlen_add
      have hnat : stalkLength F' (genericPoint Z) =
          stalkLength (𝟙_ Z.Modules) (genericPoint Z) +
            stalkLength (cokernel ψ) (genericPoint Z) := by
        unfold stalkLength
        rw [hlen_add, ENat.toNat_add hneU hneC]
      rw [hF'_len, stalkLength_unit_genericPoint Z] at hnat
      omega
    have hdiff := snapperDiff_sub_eq_cokernel_sub_kernel k H hH Ls ψ
    rw [hF'_snap, hker_snap, ih (cokernel ψ) hcok_len] at hdiff
    push_cast
    linarith

end StalkLength

end

end AlgebraicGeometry
