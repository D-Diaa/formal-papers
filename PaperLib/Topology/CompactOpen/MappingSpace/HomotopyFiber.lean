module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality

import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
import TauCeti.Topology.Homotopy.MappingPath.PathFibration
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Weak Homotopy Invariance of Homotopy Fibers and Eventual Deformation Retractions

This module establishes point-set-assumption-free weak homotopy invariance theorems for native
compact-open path spaces, loop spaces, and mapping-path homotopy fibers, together with a general
weak homotopy equivalence criterion for subspace inclusions admitting an eventual local deformation
retraction parameterized by the half-open interval `(0, 1]`:

1. **Path-space and loop-space weak homotopy invariance**: bundled continuous path postcomposition
   `PaperLib.Path.mapContinuousMap` and
   `PaperLib.Path.isWeakHomotopyEquivalence_mapContinuousMap`, proving that if `b : C(Y, Y')` is a
   weak homotopy equivalence, then `PaperLib.Path.mapContinuousMap b y₀ y₁` is a weak homotopy
   equivalence for all endpoints `y₀, y₁ : Y` (including when `Path y₀ y₁` is empty).
2. **Mapping-path homotopy fibers and Cartesian projection splittings**: functorial weak homotopy
   invariance `PaperLib.MappingPathFiber.isWeakHomotopyEquivalence_map` across arbitrary universe
   levels via Serre-fibration fiber comparison, explicit Cartesian second-projection splitting
   `PaperLib.MappingPathFiber.prodSndHomeomorph` and homotopy equivalence
   `PaperLib.MappingPathFiber.prodSndHomotopyEquiv`, and weak homotopy equivalence
   `PaperLib.MappingPathFiber.isWeakHomotopyEquivalence_fst_comp_proj` for split evaluation
   squares.
3. **Eventual deformation retractions on `(0, 1]`**: the property
   `PaperLib.ContinuousMap.IsEventualRetractOnIoc`, uniform compact absorption
   `PaperLib.ContinuousMap.IsEventualRetractOnIoc.exists_forall_mem_of_compact`, weak homotopy
   equivalence `PaperLib.ContinuousMap.IsEventualRetractOnIoc.isWeakHomotopyEquivalence_subtypeVal`
   of `(s : Set X) ↪ X`, and concrete positive and negative benchmark witnesses on `ℝ` under linear
   scaling `PaperLib.ContinuousMap.realScaleIoc`.

## Main definitions

* `PaperLib.Path.mapContinuousMap`.
* `PaperLib.MappingPathFiber.prodSndHomeomorph`,
  `PaperLib.MappingPathFiber.prodSndHomotopyEquiv`.
* `PaperLib.ContinuousMap.IsEventualRetractOnIoc`, `PaperLib.ContinuousMap.realScaleIoc`.

## Main results

* `PaperLib.Path.mapContinuousMap_comp_prepend`,
  `PaperLib.Path.isWeakHomotopyEquivalence_mapContinuousMap`.
* `PaperLib.MappingPathFiber.isWeakHomotopyEquivalence_map`,
  `PaperLib.MappingPathFiber.isWeakHomotopyEquivalence_fst_comp_proj`.
* `PaperLib.ContinuousMap.isEventualRetractOnIoc_iff`,
  `PaperLib.ContinuousMap.IsEventualRetractOnIoc.exists_forall_mem_of_compact`,
  `PaperLib.ContinuousMap.IsEventualRetractOnIoc.isWeakHomotopyEquivalence_subtypeVal`,
  `PaperLib.ContinuousMap.isEventualRetractOnIoc_Ioo_realScaleIoc`,
  `PaperLib.ContinuousMap.isWeakHomotopyEquivalence_subtypeVal_Ioo_neg_one_one`,
  `PaperLib.ContinuousMap.not_isEventualRetractOnIoc_singleton_zero_realScaleIoc`,
  `PaperLib.ContinuousMap.not_isEventualRetractOnIoc_Ioo_one_two_realScaleIoc`.

## References

* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. 78 (1963), 223–255,
  DOI `10.2307/1970341`.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer, 1978,
  DOI `10.1007/978-1-4612-6318-0`.
* E. H. Spanier, *Algebraic Topology*, Springer, 1981, DOI `10.1007/978-1-4684-9322-1`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

namespace PaperLib

open CategoryTheory Set Topology.Homotopy unitInterval
open scoped ContinuousMap Topology

universe u v u' v'

/-! ### Path-space and loop-space weak homotopy invariance -/

namespace Path

section MapContinuousMap

variable {Y Y' Y'' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Y'']

/-- Postcomposition of paths `γ ↦ γ.map b.continuous` as a bundled continuous map
`C(Path y₀ y₁, Path (b y₀) (b y₁))` in the compact-open topology. -/
def mapContinuousMap (b : C(Y, Y')) (y₀ y₁ : Y) :
    C(_root_.Path y₀ y₁, _root_.Path (b y₀) (b y₁)) :=
  ⟨fun γ ↦ γ.map b.continuous,
    _root_.Path.continuous_uncurry_iff.mp (b.continuous.comp continuous_eval)⟩

/-- Definitional formula for `PaperLib.Path.mapContinuousMap`. -/
theorem mapContinuousMap_def (b : C(Y, Y')) (y₀ y₁ : Y) :
    mapContinuousMap b y₀ y₁ =
      ⟨fun γ ↦ γ.map b.continuous,
        _root_.Path.continuous_uncurry_iff.mp (b.continuous.comp continuous_eval)⟩ :=
  (rfl)

@[simp, grind =]
theorem mapContinuousMap_apply (b : C(Y, Y')) (y₀ y₁ : Y) (γ : _root_.Path y₀ y₁) :
    mapContinuousMap b y₀ y₁ γ = γ.map b.continuous :=
  (rfl)

/-- Path postcomposition by the identity continuous map is the identity on `Path y₀ y₁`. -/
@[simp]
theorem mapContinuousMap_id (y₀ y₁ : Y) :
    mapContinuousMap (_root_.ContinuousMap.id Y) y₀ y₁ =
      _root_.ContinuousMap.id (_root_.Path y₀ y₁) := by
  ext γ t
  rfl

/-- Path postcomposition preserves composition of continuous maps. -/
theorem mapContinuousMap_comp (b' : C(Y', Y'')) (b : C(Y, Y')) (y₀ y₁ : Y) :
    (mapContinuousMap b' (b y₀) (b y₁)).comp (mapContinuousMap b y₀ y₁) =
      mapContinuousMap (b'.comp b) y₀ y₁ := by
  ext γ t
  rfl

/-- Bundled path postcomposition commutes strictly with `Path.prepend`. -/
@[simp]
theorem mapContinuousMap_comp_prepend (b : C(Y, Y')) {y₀ y₁ : Y} (α : _root_.Path y₀ y₁)
    (y₂ : Y) :
    (mapContinuousMap b y₀ y₂).comp (_root_.Path.prepend α y₂) =
      (_root_.Path.prepend (α.map b.continuous) (b y₂)).comp (mapContinuousMap b y₁ y₂) := by
  ext γ : 1
  simp

/-- Loop-space special case: if `b : C(Y, Y')` is a weak homotopy equivalence, then for every
basepoint `y : Y`, `PaperLib.Path.mapContinuousMap b y y : C(Ω Y y, Ω Y' (b y))` is a weak homotopy
equivalence. -/
private theorem isWeakHomotopyEquivalence_mapContinuousMap_self {b : C(Y, Y')}
    (hb : b.IsWeakHomotopyEquivalence) (y : Y) :
    (mapContinuousMap b y y).IsWeakHomotopyEquivalence := by
  let M : C(Ω Y y, Ω Y' (b y)) := mapContinuousMap b y y
  have hb₁ : Function.Bijective (FundamentalGroup.mapOfEq b (rfl : b y = b y)) :=
    hb.mapOfEq_bijective rfl
  have hmap_fg (γ : Ω Y y) :
      FundamentalGroup.mapOfEq b (rfl : b y = b y)
          (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk (M γ)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    simp only [_root_.Path.Homotopic.Quotient.cast_rfl_rfl]
    exact congrArg CategoryTheory.End.of (_root_.Path.Homotopic.Quotient.mk_map γ b).symm
  refine _root_.ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2 ⟨?_, ?_, ?_⟩
  · intro γ'
    obtain ⟨g, hg⟩ :=
      hb₁.surjective (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk γ'))
    obtain ⟨γ, hγ⟩ := _root_.Path.Homotopic.Quotient.mk_surjective g.asHom
    have hg_mk : FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk γ) = g :=
      CategoryTheory.End.ext hγ
    rw [← hg_mk, hmap_fg] at hg
    have hhom : (M γ).Homotopic γ' :=
      Quotient.exact (congrArg CategoryTheory.End.asHom hg)
    exact ⟨γ, _root_.Path.joined_iff_homotopic.2 hhom⟩
  · intro γ₁ γ₂ hJ
    have hhom' : (M γ₁).Homotopic (M γ₂) := _root_.Path.joined_iff_homotopic.1 hJ
    have hfg_eq :
        FundamentalGroup.mapOfEq b (rfl : b y = b y)
            (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk γ₁)) =
          FundamentalGroup.mapOfEq b (rfl : b y = b y)
            (FundamentalGroup.fromPath (_root_.Path.Homotopic.Quotient.mk γ₂)) := by
      rw [hmap_fg, hmap_fg]
      exact congrArg CategoryTheory.End.of (Quotient.sound hhom')
    have hγ_eq := hb₁.injective hfg_eq
    exact _root_.Path.joined_iff_homotopic.2
      (Quotient.exact (congrArg CategoryTheory.End.asHom hγ_eq))
  · intro m γ
    have hrefl : Function.Bijective
        (HomotopyGroup.map (N := Fin (m + 1)) M
          (rfl : M (_root_.Path.refl y) = M (_root_.Path.refl y))) := by
      have hshift :
          ⇑(HomotopyGroup.pathLoopSpaceMulEquiv (X := Y') (x := b y) m) ∘
              HomotopyGroup.map (N := Fin (m + 1)) M
                (rfl : M (_root_.Path.refl y) = _root_.Path.refl (b y)) =
            HomotopyGroup.map (N := Fin (m + 2)) b (rfl : b y = b y) ∘
              ⇑(HomotopyGroup.pathLoopSpaceMulEquiv (X := Y) (x := y) m) := by
        funext c
        simp only [Function.comp_apply]
        exact (congrArg (HomotopyGroup.pathLoopSpaceMulEquiv m)
          (HomotopyGroup.map_congr rfl _ _ c)).trans
          (b.pathLoopSpaceMulEquiv_map (rfl : b y = b y) M (fun _ _ ↦ rfl) m c)
      have hcomp_bij : Function.Bijective
          (HomotopyGroup.map (N := Fin (m + 2)) b (rfl : b y = b y) ∘
            ⇑(HomotopyGroup.pathLoopSpaceMulEquiv (X := Y) (x := y) m)) :=
        (hb.bijective (m + 2) y).comp (MulEquiv.bijective _)
      rw [← hshift] at hcomp_bij
      exact (Function.Bijective.of_comp_iff' (MulEquiv.bijective _) _).1 hcomp_bij
    -- Transport bijectivity from `Path.refl y` to `γ` via `prependHomotopyEquiv γ y`.
    let e₁ : Ω Y y ≃ₕ Ω Y y := _root_.Path.prependHomotopyEquiv γ y
    let e₂ : Ω Y' (b y) ≃ₕ Ω Y' (b y) := _root_.Path.prependHomotopyEquiv (M γ) (b y)
    have hsq : e₂.toFun.comp M = M.comp e₁.toFun := by
      ext ℓ : 1
      change e₂ (M ℓ) = M (e₁ ℓ)
      simp [e₁, e₂, M]
    have hbij_prep : Function.Bijective
        (HomotopyGroup.map (N := Fin (m + 1)) M
          (rfl : M (e₁.toFun (_root_.Path.refl y)) = M (e₁.toFun (_root_.Path.refl y)))) :=
      ⟨(e₁.isWeakHomotopyEquivalence.injective_map_iff_of_comp_eq
          e₂.isWeakHomotopyEquivalence hsq (Fin (m + 1)) (_root_.Path.refl y)).2 hrefl.1,
        (e₁.isWeakHomotopyEquivalence.surjective_map_iff_of_comp_eq
          e₂.isWeakHomotopyEquivalence hsq (Fin (m + 1)) (_root_.Path.refl y)).2 hrefl.2⟩
    exact (M.bijective_map_iff_of_path
      (_root_.Path.joined_prependHomotopyEquiv_refl γ).somePath).1 hbij_prep

/-- If `b : C(Y, Y')` is a weak homotopy equivalence, then for all endpoints `y₀, y₁ : Y`
(including when `Path y₀ y₁` is empty), `PaperLib.Path.mapContinuousMap b y₀ y₁` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_mapContinuousMap {b : C(Y, Y')}
    (hb : b.IsWeakHomotopyEquivalence) (y₀ y₁ : Y) :
    (mapContinuousMap b y₀ y₁).IsWeakHomotopyEquivalence := by
  by_cases hJ : Joined y₀ y₁
  · let α : _root_.Path y₀ y₁ := hJ.somePath
    let e₁ : Ω Y y₁ ≃ₕ _root_.Path y₀ y₁ := _root_.Path.prependHomotopyEquiv α y₁
    let e₂ : Ω Y' (b y₁) ≃ₕ _root_.Path (b y₀) (b y₁) :=
      _root_.Path.prependHomotopyEquiv (α.map b.continuous) (b y₁)
    have hsq : (mapContinuousMap b y₀ y₁).comp e₁.toFun =
        e₂.toFun.comp (mapContinuousMap b y₁ y₁) := by
      ext ℓ : 1
      change mapContinuousMap b y₀ y₁ (e₁ ℓ) = e₂ (mapContinuousMap b y₁ y₁ ℓ)
      simp [e₁, e₂]
    have hcomp : ((mapContinuousMap b y₀ y₁).comp e₁.toFun).IsWeakHomotopyEquivalence := by
      rw [hsq]
      exact e₂.isWeakHomotopyEquivalence.comp
        (isWeakHomotopyEquivalence_mapContinuousMap_self hb y₁)
    exact e₁.isWeakHomotopyEquivalence.of_precomp hcomp
  · have hJ' : ¬ Joined (b y₀) (b y₁) := mt hb.joined_iff.mp hJ
    refine ⟨fun γ' ↦ (hJ' ⟨γ'⟩).elim, fun _ γ ↦ (hJ ⟨γ⟩).elim⟩

end MapContinuousMap

end Path

/-! ### Weak homotopy invariance of `TauCeti.MappingPathFiber` and Cartesian projections -/

namespace MappingPathFiber

/-- Homeomorphism casting both endpoints of a native path space along endpoint equalities. -/
private def pathCastHomeomorph {K : Type*} [TopologicalSpace K] {x₀ x₁ y₀ y₁ : K}
    (h₀ : y₀ = x₀) (h₁ : y₁ = x₁) : _root_.Path x₀ x₁ ≃ₜ _root_.Path y₀ y₁ where
  toFun γ := γ.cast h₀ h₁
  invFun γ := γ.cast h₀.symm h₁.symm
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := _root_.Path.continuous_uncurry_iff.mp continuous_eval
  continuous_invFun := _root_.Path.continuous_uncurry_iff.mp continuous_eval

private theorem pathCastHomeomorph_apply {K : Type*} [TopologicalSpace K] {x₀ x₁ y₀ y₁ : K}
    (h₀ : y₀ = x₀) (h₁ : y₁ = x₁) (γ : _root_.Path x₀ x₁) (t : I) :
    pathCastHomeomorph h₀ h₁ γ t = γ t :=
  rfl

/-- Single-universe Serre-fibration proof of weak homotopy invariance of
`TauCeti.MappingPathFiber.map`. -/
private theorem isWeakHomotopyEquivalence_map_sameUniverse {B K B' K' : Type u}
    [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace B'] [TopologicalSpace K']
    {f : C(B, K)} {f' : C(B', K')} {a : C(B, B')} {b : C(K, K')}
    (h : b.comp f = f'.comp a) {k : K} {k' : K'} (hk : b k = k')
    (ha : a.IsWeakHomotopyEquivalence) (hb : b.IsWeakHomotopyEquivalence) :
    (TauCeti.MappingPathFiber.map a b h hk).IsWeakHomotopyEquivalence := by
  let E : _root_.TopCat.{u} := _root_.TopCat.of (TauCeti.MappingPathFiber f k)
  let E' : _root_.TopCat.{u} := _root_.TopCat.of (TauCeti.MappingPathFiber f' k')
  let p : E ⟶ _root_.TopCat.of B := _root_.TopCat.ofHom (TauCeti.MappingPathFiber.proj f k)
  let p' : E' ⟶ _root_.TopCat.of B' := _root_.TopCat.ofHom (TauCeti.MappingPathFiber.proj f' k')
  let F : E ⟶ E' := _root_.TopCat.ofHom (TauCeti.MappingPathFiber.map a b h hk)
  let G : _root_.TopCat.of B ⟶ _root_.TopCat.of B' := _root_.TopCat.ofHom a
  have hp : TauCeti.TopCat.serreFibrations p :=
    (TauCeti.MappingPathFiber.isHurewiczFibration_proj.{0} f k).mem_serreFibrations
  have hp' : TauCeti.TopCat.serreFibrations p' :=
    (TauCeti.MappingPathFiber.isHurewiczFibration_proj.{0} f' k').mem_serreFibrations
  have sq : CommSq F p p' G :=
    ⟨ConcreteCategory.hom_ext _ _ <| _root_.ContinuousMap.congr_fun <|
      TauCeti.MappingPathFiber.proj_comp_map a b h hk⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq hp hp' sq ha fun x ↦ ?_
  have hx : b (f x) = f' (a x) := DFunLike.congr_fun h x
  let φ₁ := TauCeti.MappingPathFiber.projFiberHomeomorphPath f k x
  let φ₂ := TauCeti.MappingPathFiber.projFiberHomeomorphPath f' k' (a x)
  let ψ := pathCastHomeomorph hx.symm hk.symm
  have hfib_eq : (sq.fiberMap x).hom =
      φ₂.symm.toHomotopyEquiv.toFun.comp
        (ψ.toHomotopyEquiv.toFun.comp
          ((PaperLib.Path.mapContinuousMap b (f x) k).comp φ₁.toHomotopyEquiv.toFun)) := by
    refine _root_.ContinuousMap.ext fun q ↦ Subtype.ext (Subtype.ext ?_)
    have hq_fst : q.1.val.1 = x :=
      (TauCeti.MappingPathFiber.proj_apply f k q.1).symm.trans (p.apply_coe_fiber x q)
    have hlhs : ((sq.fiberMap x).hom q).1.val = (a q.1.val.1, b.comp q.1.val.2) :=
      (congrArg Subtype.val (sq.fiberMap_apply_coe x q)).trans
        (TauCeti.MappingPathFiber.map_val a b h hk q.1)
    let γ' : _root_.Path (f' (a x)) k' := ψ (PaperLib.Path.mapContinuousMap b (f x) k (φ₁ q))
    have hrhs : ((φ₂.symm.toHomotopyEquiv.toFun.comp
        (ψ.toHomotopyEquiv.toFun.comp
          ((PaperLib.Path.mapContinuousMap b (f x) k).comp φ₁.toHomotopyEquiv.toFun))) q).1.val =
        (a x, γ'.toContinuousMap) := by
      change (φ₂.symm.toHomotopyEquiv (ψ.toHomotopyEquiv
        (PaperLib.Path.mapContinuousMap b (f x) k (φ₁.toHomotopyEquiv q)))).1.val =
        (a x, γ'.toContinuousMap)
      simp only [Homeomorph.coe_toHomotopyEquiv]
      exact TauCeti.MappingPathFiber.projFiberHomeomorphPath_symm_val_val f' k' (a x) γ'
    refine (hlhs.trans ?_).trans hrhs.symm
    refine Prod.ext (congrArg a hq_fst) (_root_.ContinuousMap.ext fun t ↦ ?_)
    simp only [_root_.ContinuousMap.comp_apply, _root_.Path.coe_toContinuousMap, γ', ψ,
      pathCastHomeomorph_apply, PaperLib.Path.mapContinuousMap_apply, _root_.Path.map_coe,
      Function.comp_apply]
    exact congrArg b (TauCeti.MappingPathFiber.projFiberHomeomorphPath_apply f k x q t).symm
  rw [hfib_eq]
  exact φ₂.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
    (ψ.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
      ((PaperLib.Path.isWeakHomotopyEquivalence_mapContinuousMap hb (f x) k).comp
        φ₁.toHomotopyEquiv.isWeakHomotopyEquivalence))

/-- Homeomorphism on `TauCeti.MappingPathFiber` induced by homeomorphisms of the base and target
spaces. -/
private def congrHomeomorph {B : Type u} {K : Type v} {B' : Type u'} {K' : Type v'}
    [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace B'] [TopologicalSpace K']
    {f : C(B, K)} {f' : C(B', K')} (eB : B ≃ₜ B') (eK : K ≃ₜ K')
    (h : _root_.ContinuousMap.comp eK f = f'.comp eB) {k : K} {k' : K'} (hk : eK k = k') :
    TauCeti.MappingPathFiber f k ≃ₜ TauCeti.MappingPathFiber f' k' where
  toFun := TauCeti.MappingPathFiber.map (eB : C(B, B')) (eK : C(K, K')) h hk
  invFun := TauCeti.MappingPathFiber.map (eB.symm : C(B', B)) (eK.symm : C(K', K))
    (_root_.ContinuousMap.ext fun b' ↦ eK.symm_apply_eq.mpr <| by
      simpa using (DFunLike.congr_fun h (eB.symm b')).symm)
    (eK.symm_apply_eq.mpr hk.symm)
  left_inv p := by
    apply Subtype.ext
    rw [TauCeti.MappingPathFiber.map_val, TauCeti.MappingPathFiber.map_val]
    refine Prod.ext (eB.symm_apply_apply p.val.1) (_root_.ContinuousMap.ext fun t ↦ ?_)
    exact eK.symm_apply_apply (p.val.2 t)
  right_inv p' := by
    apply Subtype.ext
    rw [TauCeti.MappingPathFiber.map_val, TauCeti.MappingPathFiber.map_val]
    refine Prod.ext (eB.apply_symm_apply p'.val.1) (_root_.ContinuousMap.ext fun t ↦ ?_)
    exact eK.apply_symm_apply (p'.val.2 t)
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

private theorem congrHomeomorph_val {B : Type u} {K : Type v} {B' : Type u'} {K' : Type v'}
    [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace B'] [TopologicalSpace K']
    {f : C(B, K)} {f' : C(B', K')} (eB : B ≃ₜ B') (eK : K ≃ₜ K')
    (h : _root_.ContinuousMap.comp eK f = f'.comp eB) {k : K} {k' : K'} (hk : eK k = k')
    (p : TauCeti.MappingPathFiber f k) :
    (congrHomeomorph eB eK h hk p).val = (eB p.val.1, (eK : C(K, K')).comp p.val.2) :=
  TauCeti.MappingPathFiber.map_val _ _ _ _ p

private theorem congrHomeomorph_symm_val {B : Type u} {K : Type v} {B' : Type u'} {K' : Type v'}
    [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace B'] [TopologicalSpace K']
    {f : C(B, K)} {f' : C(B', K')} (eB : B ≃ₜ B') (eK : K ≃ₜ K')
    (h : _root_.ContinuousMap.comp eK f = f'.comp eB) {k : K} {k' : K'} (hk : eK k = k')
    (p' : TauCeti.MappingPathFiber f' k') :
    ((congrHomeomorph eB eK h hk).symm p').val =
      (eB.symm p'.val.1, (eK.symm : C(K', K)).comp p'.val.2) :=
  TauCeti.MappingPathFiber.map_val _ _ _ _ p'

/-- **Weak homotopy invariance of `TauCeti.MappingPathFiber`.** Given a commutative square
`b ∘ f = f' ∘ a` sending `k` to `k'`, if both `a` and `b` are weak homotopy equivalences, then
`TauCeti.MappingPathFiber.map a b h hk` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_map
    {B : Type u} {K : Type v} {B' : Type u'} {K' : Type v'}
    [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace B'] [TopologicalSpace K']
    {f : C(B, K)} {f' : C(B', K')} {a : C(B, B')} {b : C(K, K')}
    (h : b.comp f = f'.comp a) {k : K} {k' : K'} (hk : b k = k')
    (ha : a.IsWeakHomotopyEquivalence) (hb : b.IsWeakHomotopyEquivalence) :
    (TauCeti.MappingPathFiber.map a b h hk).IsWeakHomotopyEquivalence := by
  -- Lift all four spaces into a common universe `max u v u' v'` via `Homeomorph.ulift`.
  let eB : ULift.{max v u' v'} B ≃ₜ B := Homeomorph.ulift
  let eK : ULift.{max u u' v'} K ≃ₜ K := Homeomorph.ulift
  let eB' : ULift.{max u v v'} B' ≃ₜ B' := Homeomorph.ulift
  let eK' : ULift.{max u v u'} K' ≃ₜ K' := Homeomorph.ulift
  let fL : C(ULift.{max v u' v'} B, ULift.{max u u' v'} K) :=
    (eK.symm : C(K, _)).comp (f.comp (eB : C(_, B)))
  let fL' : C(ULift.{max u v v'} B', ULift.{max u v u'} K') :=
    (eK'.symm : C(K', _)).comp (f'.comp (eB' : C(_, B')))
  let aL : C(ULift.{max v u' v'} B, ULift.{max u v v'} B') :=
    (eB'.symm : C(B', _)).comp (a.comp (eB : C(_, B)))
  let bL : C(ULift.{max u u' v'} K, ULift.{max u v u'} K') :=
    (eK'.symm : C(K', _)).comp (b.comp (eK : C(_, K)))
  have hL : bL.comp fL = fL'.comp aL :=
    _root_.ContinuousMap.ext fun x ↦ congrArg eK'.symm (DFunLike.congr_fun h (eB x))
  have hkL : bL (eK.symm k) = eK'.symm k' := congrArg eK'.symm hk
  have haL : aL.IsWeakHomotopyEquivalence :=
    eB'.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
      (ha.comp eB.toHomotopyEquiv.isWeakHomotopyEquivalence)
  have hbL : bL.IsWeakHomotopyEquivalence :=
    eK'.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
      (hb.comp eK.toHomotopyEquiv.isWeakHomotopyEquivalence)
  have hfDom : _root_.ContinuousMap.comp (eK : C(_, K)) fL = f.comp (eB : C(_, B)) :=
    _root_.ContinuousMap.ext fun x ↦ eK.apply_symm_apply (f (eB x))
  have hkDom : eK (eK.symm k) = k := eK.apply_symm_apply k
  have hfCod : _root_.ContinuousMap.comp (eK' : C(_, K')) fL' = f'.comp (eB' : C(_, B')) :=
    _root_.ContinuousMap.ext fun x ↦ eK'.apply_symm_apply (f' (eB' x))
  have hkCod : eK' (eK'.symm k') = k' := eK'.apply_symm_apply k'
  let eDom : TauCeti.MappingPathFiber fL (eK.symm k) ≃ₜ TauCeti.MappingPathFiber f k :=
    congrHomeomorph eB eK hfDom hkDom
  let eCod : TauCeti.MappingPathFiber fL' (eK'.symm k') ≃ₜ TauCeti.MappingPathFiber f' k' :=
    congrHomeomorph eB' eK' hfCod hkCod
  have hfactor : TauCeti.MappingPathFiber.map a b h hk =
      eCod.toHomotopyEquiv.toFun.comp
        ((TauCeti.MappingPathFiber.map aL bL hL hkL).comp eDom.symm.toHomotopyEquiv.toFun) := by
    refine _root_.ContinuousMap.ext fun p ↦ Subtype.ext ?_
    change (TauCeti.MappingPathFiber.map a b h hk p).val =
      (eCod.toHomotopyEquiv
        (TauCeti.MappingPathFiber.map aL bL hL hkL (eDom.symm.toHomotopyEquiv p))).val
    simp only [Homeomorph.coe_toHomotopyEquiv]
    dsimp only [eCod, eDom]
    rw [congrHomeomorph_val, TauCeti.MappingPathFiber.map_val, TauCeti.MappingPathFiber.map_val,
      congrHomeomorph_symm_val]
    refine Prod.ext ?_ (_root_.ContinuousMap.ext fun t ↦ ?_)
    · simp [aL, eB, eB']
    · simp [bL, eK, eK']
  rw [hfactor]
  exact eCod.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
    ((isWeakHomotopyEquivalence_map_sameUniverse hL hkL haL hbL).comp
      eDom.symm.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- The mapping-path homotopy fiber of `ContinuousMap.snd : C(A × B, B)` over `b₀ : B` splits
homeomorphically as `A × TauCeti.MappingPathFiber (ContinuousMap.id B) b₀`. -/
def prodSndHomeomorph (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] (b₀ : B) :
    TauCeti.MappingPathFiber (_root_.ContinuousMap.snd : C(A × B, B)) b₀ ≃ₜ
      A × TauCeti.MappingPathFiber (_root_.ContinuousMap.id B) b₀ where
  toFun p := (p.val.1.1, ⟨(p.val.1.2, p.val.2), p.property⟩)
  invFun q := ⟨((q.1, q.2.val.1), q.2.val.2), q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_subtype_val.fst.fst.prodMk
      ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
  continuous_invFun :=
    ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _

/-- Definitional formula for `PaperLib.MappingPathFiber.prodSndHomeomorph`. -/
theorem prodSndHomeomorph_def (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] (b₀ : B) :
    prodSndHomeomorph A B b₀ =
      { toFun := fun p ↦ (p.val.1.1, ⟨(p.val.1.2, p.val.2), p.property⟩)
        invFun := fun q ↦ ⟨((q.1, q.2.val.1), q.2.val.2), q.2.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          continuous_subtype_val.fst.fst.prodMk
            ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
        continuous_invFun :=
          ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst).prodMk
            (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _ } :=
  (rfl)

@[simp, grind =]
theorem prodSndHomeomorph_apply (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] (b₀ : B)
    (p : TauCeti.MappingPathFiber (_root_.ContinuousMap.snd : C(A × B, B)) b₀) :
    prodSndHomeomorph A B b₀ p = (p.val.1.1, ⟨(p.val.1.2, p.val.2), p.property⟩) :=
  (rfl)

@[simp, grind =]
theorem prodSndHomeomorph_symm_apply (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) (q : A × TauCeti.MappingPathFiber (_root_.ContinuousMap.id B) b₀) :
    (prodSndHomeomorph A B b₀).symm q = ⟨((q.1, q.2.val.1), q.2.val.2), q.2.property⟩ :=
  (rfl)

/-- Homotopy equivalence `TauCeti.MappingPathFiber (ContinuousMap.snd : C(A × B, B)) b₀ ≃ₕ A`
projecting to `p ↦ p.val.1.1` with section
`a ↦ ⟨((a, b₀), ContinuousMap.const I b₀), rfl, rfl⟩`, obtained by contracting the fixed-endpoint
path space `TauCeti.MappingPathFiber (ContinuousMap.id B) b₀`. -/
noncomputable def prodSndHomotopyEquiv (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) :
    _root_.ContinuousMap.HomotopyEquiv
      (TauCeti.MappingPathFiber (_root_.ContinuousMap.snd : C(A × B, B)) b₀) A where
  toFun := _root_.ContinuousMap.fst.comp (TauCeti.MappingPathFiber.proj _root_.ContinuousMap.snd b₀)
  invFun := ⟨fun a ↦ ⟨((a, b₀), _root_.ContinuousMap.const I b₀), rfl, rfl⟩,
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _⟩
  left_inv := by
    let c₀ : TauCeti.MappingPathFiber (_root_.ContinuousMap.id B) b₀ :=
      ⟨(b₀, _root_.ContinuousMap.const I b₀), rfl, rfl⟩
    obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic (TauCeti.MappingPathFiber (_root_.ContinuousMap.id B) b₀)
    have hconst :
        (_root_.ContinuousMap.const
            (TauCeti.MappingPathFiber (_root_.ContinuousMap.id B) b₀) c).Homotopic
          (_root_.ContinuousMap.const _ c₀) :=
      ⟨{ toFun tq := H (σ tq.1, c₀)
         continuous_toFun := H.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
           continuous_const)
         map_zero_left _ := by simp
         map_one_left _ := by simp }⟩
    have hHom :
        (_root_.ContinuousMap.id
            (TauCeti.MappingPathFiber (_root_.ContinuousMap.id B) b₀)).Homotopic
          (_root_.ContinuousMap.const _ c₀) :=
      _root_.ContinuousMap.Homotopic.trans ⟨H⟩ hconst
    obtain ⟨K⟩ := hHom
    refine ⟨{
      toFun tp := (prodSndHomeomorph A B b₀).symm
        (tp.2.val.1.1, K.symm (tp.1, (prodSndHomeomorph A B b₀ tp.2).2))
      continuous_toFun := (prodSndHomeomorph A B b₀).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).fst.fst.prodMk
          (K.symm.continuous.comp (continuous_fst.prodMk
            (((prodSndHomeomorph A B b₀).continuous.comp continuous_snd).snd))))
      map_zero_left p := by
        have hK₀ : K.symm (0, (prodSndHomeomorph A B b₀ p).2) = c₀ := K.symm.apply_zero _
        rw [hK₀]
        apply Subtype.ext
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        simp
      map_one_left p := by
        have hK₁ : K.symm (1, (prodSndHomeomorph A B b₀ p).2) =
            (prodSndHomeomorph A B b₀ p).2 := K.symm.apply_one _
        rw [hK₁]
        exact (prodSndHomeomorph A B b₀).symm_apply_apply p }⟩
  right_inv := by
    have hcomp :
        (_root_.ContinuousMap.fst.comp
            (TauCeti.MappingPathFiber.proj _root_.ContinuousMap.snd b₀)).comp
          ⟨fun a ↦ ⟨((a, b₀), _root_.ContinuousMap.const I b₀), rfl, rfl⟩,
            ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _⟩ =
          _root_.ContinuousMap.id A := by
      ext a
      simp
    rw [hcomp]

/-- The forward map of `PaperLib.MappingPathFiber.prodSndHomotopyEquiv` is
`ContinuousMap.fst.comp (TauCeti.MappingPathFiber.proj ContinuousMap.snd b₀)`. -/
theorem prodSndHomotopyEquiv_toFun (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) :
    (prodSndHomotopyEquiv A B b₀).toFun =
      _root_.ContinuousMap.fst.comp (TauCeti.MappingPathFiber.proj _root_.ContinuousMap.snd b₀) :=
  (rfl)

@[simp, grind =]
theorem prodSndHomotopyEquiv_apply (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) (p : TauCeti.MappingPathFiber (_root_.ContinuousMap.snd : C(A × B, B)) b₀) :
    prodSndHomotopyEquiv A B b₀ p = p.val.1.1 := by
  change (_root_.ContinuousMap.fst.comp
    (TauCeti.MappingPathFiber.proj _root_.ContinuousMap.snd b₀)) p = p.val.1.1
  simp

@[simp, grind =]
theorem prodSndHomotopyEquiv_symm_apply (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    (b₀ : B) (a : A) :
    (prodSndHomotopyEquiv A B b₀).symm a =
      ⟨((a, b₀), _root_.ContinuousMap.const I b₀), rfl, rfl⟩ :=
  (rfl)

/-- Given a commutative square `ContinuousMap.snd.comp ev = dev.comp ι` where `ev : C(X, A × Z)`
and `dev : C(Y, Z)` are weak homotopy equivalences, for every `y₀ : Y` the composite
`(ContinuousMap.fst.comp ev).comp (TauCeti.MappingPathFiber.proj ι y₀) :
C(TauCeti.MappingPathFiber ι y₀, A)` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_fst_comp_proj
    {X Y A Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace Z]
    {ι : C(X, Y)} {ev : C(X, A × Z)} {dev : C(Y, Z)}
    (h : _root_.ContinuousMap.snd.comp ev = dev.comp ι)
    (hev : ev.IsWeakHomotopyEquivalence) (hdev : dev.IsWeakHomotopyEquivalence) (y₀ : Y) :
    ((_root_.ContinuousMap.fst.comp ev).comp
      (TauCeti.MappingPathFiber.proj ι y₀)).IsWeakHomotopyEquivalence := by
  have hmap :
      (TauCeti.MappingPathFiber.map (f := ι)
        (f' := (_root_.ContinuousMap.snd : C(A × Z, Z)))
        ev dev h.symm (rfl : dev y₀ = dev y₀)).IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_map h.symm rfl hev hdev
  have hcomp_eq : ((_root_.ContinuousMap.fst.comp ev).comp (TauCeti.MappingPathFiber.proj ι y₀)) =
      (prodSndHomotopyEquiv A Z (dev y₀)).toFun.comp
        (TauCeti.MappingPathFiber.map ev dev h.symm (rfl : dev y₀ = dev y₀)) := by
    ext p
    simp [prodSndHomotopyEquiv_toFun]
  rw [hcomp_eq]
  exact (prodSndHomotopyEquiv A Z (dev y₀)).isWeakHomotopyEquivalence.comp hmap

end MappingPathFiber

/-! ### Eventual deformation retractions on `(0, 1]` and weak homotopy equivalence -/

namespace ContinuousMap

section EventualRetract

variable {X : Type*} [TopologicalSpace X]

/-- A continuous family `H : C(X × Set.Ioc (0 : ℝ) 1, X)` is an **eventual (local) deformation
retraction onto `s : Set X` on `(0, 1]`** if `H(x, 1) = x` on `X`, `H` maps `s × (0, 1]` into `s`,
and every point `x : X` admits an open neighborhood `U` and a positive threshold `ε ∈ (0, 1]` such
that `H(y, t) ∈ s` whenever `y ∈ U` and `t ≤ ε`. -/
structure IsEventualRetractOnIoc (s : Set X) (H : C(X × Set.Ioc (0 : ℝ) 1, X)) : Prop where
  /-- At parameter `1`, `H` acts as the identity on `X`. -/
  map_one : ∀ x : X, H (x, ⟨1, Set.right_mem_Ioc.mpr zero_lt_one⟩) = x
  /-- The subset `s` is invariant under `H(-, t)` for all `t ∈ (0, 1]`. -/
  mapsTo : ∀ x ∈ s, ∀ t : Set.Ioc (0 : ℝ) 1, H (x, t) ∈ s
  /-- Every point of `X` has an open neighborhood absorbed into `s` for sufficiently small
  `t ∈ (0, 1]`. -/
  eventually_mem : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ U, ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) ≤ ε → H (y, t) ∈ s

/-- Characterization of `PaperLib.ContinuousMap.IsEventualRetractOnIoc` as a conjunction of its
three defining conditions. -/
@[grind =]
theorem isEventualRetractOnIoc_iff {s : Set X} {H : C(X × Set.Ioc (0 : ℝ) 1, X)} :
    IsEventualRetractOnIoc s H ↔
      (∀ x : X, H (x, ⟨1, Set.right_mem_Ioc.mpr zero_lt_one⟩) = x) ∧
        (∀ x ∈ s, ∀ t : Set.Ioc (0 : ℝ) 1, H (x, t) ∈ s) ∧
        (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
          ∃ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ U, ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) ≤ ε →
            H (y, t) ∈ s) :=
  ⟨fun h ↦ ⟨h.map_one, h.mapsTo, h.eventually_mem⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsEventualRetractOnIoc

/-- Positive uniform lower bound strictly below `1` for any finite family in `(0, 1]`. -/
private theorem exists_Ioo_le_finset {ι : Type*} (F : Finset ι) {ε₀ : ι → ℝ}
    (hε₀ : ∀ i ∈ F, ε₀ i ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ i ∈ F, ε ≤ ε₀ i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a F' ha ih =>
    obtain ⟨ε', hε', hle'⟩ := ih (fun i hi ↦ hε₀ i (Finset.mem_insert_of_mem hi))
    have ha_pos : (0 : ℝ) < ε₀ a := (hε₀ a (Finset.mem_insert_self a F')).1
    refine ⟨min (ε₀ a) ε', ⟨lt_min ha_pos hε'.1, lt_of_le_of_lt (min_le_right _ _) hε'.2⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hle' i hi')

/-- **Compact absorption.** Any continuous map `g : C(K, X)` from a compact space `K` is uniformly
absorbed into `s` at all parameters `t ≤ ε` for some `ε ∈ (0, 1)`. -/
theorem exists_forall_mem_of_compact {s : Set X} {H : C(X × Set.Ioc (0 : ℝ) 1, X)}
    (hH : IsEventualRetractOnIoc s H) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, X)) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ k : K, ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) ≤ ε → H (g k, t) ∈ s := by
  choose U hU_open hkU ε₀ hε₀ hmem using fun k : K ↦ hH.eventually_mem (g k)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun k : K ↦ g ⁻¹' U k)
    (fun k ↦ (hU_open k).preimage g.continuous)
    (fun k _ ↦ Set.mem_iUnion.2 ⟨k, hkU k⟩)
  obtain ⟨ε, hε, hε_le⟩ := exists_Ioo_le_finset F (fun k _ ↦ hε₀ k)
  refine ⟨ε, hε, fun k t ht ↦ ?_⟩
  obtain ⟨i, hiF, hki⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ k))
  exact hmem i (g k) hki t (le_trans ht (hε_le i hiF))

/-- Straight-line parameter interpolation `(u, t) ↦ (1 - u) + u * t` in `Set.Ioc (0 : ℝ) 1`. -/
private def interpIoc (u : I) (t : Set.Ioc (0 : ℝ) 1) : Set.Ioc (0 : ℝ) 1 :=
  ⟨(1 - (u : ℝ)) + (u : ℝ) * (t : ℝ), by
    have hu₀ : (0 : ℝ) ≤ u := u.2.1
    have hu₁ : (u : ℝ) ≤ 1 := u.2.2
    have ht₀ : (0 : ℝ) < t := t.2.1
    have ht₁ : (t : ℝ) ≤ 1 := t.2.2
    exact ⟨by nlinarith, by nlinarith⟩⟩

private theorem continuous_interpIoc (t : Set.Ioc (0 : ℝ) 1) :
    Continuous (fun u : I ↦ interpIoc u t) :=
  ((continuous_const.sub continuous_subtype_val).add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _

private theorem interpIoc_zero (t : Set.Ioc (0 : ℝ) 1) :
    interpIoc 0 t = ⟨1, Set.right_mem_Ioc.mpr zero_lt_one⟩ :=
  Subtype.ext (by simp [interpIoc])

private theorem interpIoc_one (t : Set.Ioc (0 : ℝ) 1) : interpIoc 1 t = t :=
  Subtype.ext (by simp [interpIoc])

/-- Stage map `x ↦ H(x, t)` on the ambient space `X`. -/
private def stageMap (H : C(X × Set.Ioc (0 : ℝ) 1, X)) (t : Set.Ioc (0 : ℝ) 1) : C(X, X) :=
  ⟨fun x ↦ H (x, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Homotopy from `ContinuousMap.id X` to `stageMap H t` along `interpIoc`. -/
private def stageHomotopy {s : Set X} {H : C(X × Set.Ioc (0 : ℝ) 1, X)}
    (hH : IsEventualRetractOnIoc s H) (t : Set.Ioc (0 : ℝ) 1) :
    (_root_.ContinuousMap.id X).Homotopy (stageMap H t) where
  toFun ux := H (ux.2, interpIoc ux.1 t)
  continuous_toFun := H.continuous.comp
    (continuous_snd.prodMk ((continuous_interpIoc t).comp continuous_fst))
  map_zero_left x := by
    change H (x, interpIoc 0 t) = x
    rw [interpIoc_zero]
    exact hH.map_one x
  map_one_left x := by
    change H (x, interpIoc 1 t) = stageMap H t x
    rw [interpIoc_one]
    rfl

/-- Restricted stage map `x ↦ H(x, t)` on the subspace `s`. -/
private def stageSubMap {s : Set X} {H : C(X × Set.Ioc (0 : ℝ) 1, X)}
    (hH : IsEventualRetractOnIoc s H) (t : Set.Ioc (0 : ℝ) 1) : C(s, s) :=
  ⟨fun x ↦ ⟨H (x.1, t), hH.mapsTo x.1 x.2 t⟩,
    (H.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

/-- Homotopy from `ContinuousMap.id s` to `stageSubMap hH t` on `s` along `interpIoc`. -/
private def stageSubHomotopy {s : Set X} {H : C(X × Set.Ioc (0 : ℝ) 1, X)}
    (hH : IsEventualRetractOnIoc s H) (t : Set.Ioc (0 : ℝ) 1) :
    (_root_.ContinuousMap.id s).Homotopy (stageSubMap hH t) where
  toFun ux := ⟨H (ux.2.1, interpIoc ux.1 t), hH.mapsTo ux.2.1 ux.2.2 (interpIoc ux.1 t)⟩
  continuous_toFun := (H.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_interpIoc t).comp continuous_fst))).subtype_mk _
  map_zero_left x := Subtype.ext <| by
    change H (x.1, interpIoc 0 t) = x.1
    rw [interpIoc_zero]
    exact hH.map_one x.1
  map_one_left x := Subtype.ext <| by
    change H (x.1, interpIoc 1 t) = H (x.1, t)
    rw [interpIoc_one]

/-- **Weak homotopy equivalence of eventual retracts.** If `s : Set X` admits an eventual
deformation retraction `H` on `(0, 1]`, then the subspace inclusion `ContinuousMap.subtypeVal s` is
a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_subtypeVal {s : Set X} {H : C(X × Set.Ioc (0 : ℝ) 1, X)}
    (hH : IsEventualRetractOnIoc s H) :
    (_root_.ContinuousMap.subtypeVal s).IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨U, _, hyU, ε, hε, hmem⟩ := hH.eventually_mem y
    let t : Set.Ioc (0 : ℝ) 1 := ⟨ε, hε⟩
    refine ⟨⟨H (y, t), hmem y hyU t le_rfl⟩, ?_⟩
    exact ⟨((stageHomotopy hH t).evalAt y).symm⟩
  bijective d x₀ := by
    let ι : C(s, X) := _root_.ContinuousMap.subtypeVal s
    refine ⟨fun α₁ α₂ hα ↦ ?_, fun β ↦ ?_⟩
    · induction α₁ using Quotient.inductionOn with | h p₁ => ?_
      induction α₂ using Quotient.inductionOn with | h p₂ => ?_
      obtain ⟨K⟩ := Quotient.exact hα
      obtain ⟨ε, hε, hK⟩ := hH.exists_forall_mem_of_compact K.toContinuousMap
      let t : Set.Ioc (0 : ℝ) 1 := ⟨ε, hε.1, hε.2.le⟩
      let rS : C(s, s) := stageSubMap hH t
      let KS : _root_.ContinuousMap.HomotopyRel
          (GenLoop.map rS (rfl : rS x₀ = rS x₀) p₁ : C(I^(Fin d), s))
          (GenLoop.map rS (rfl : rS x₀ = rS x₀) p₂ : C(I^(Fin d), s))
          (Cube.boundary (Fin d)) :=
        { toFun uz := ⟨H (K uz, t), hK uz t le_rfl⟩
          continuous_toFun :=
            (H.continuous.comp (K.continuous.prodMk continuous_const)).subtype_mk _
          map_zero_left z := Subtype.ext <| by simp [rS, stageSubMap, K.apply_zero z]
          map_one_left z := Subtype.ext <| by simp [rS, stageSubMap, K.apply_one z]
          prop' u z hz := Subtype.ext <| by simp [rS, stageSubMap, K.eq_fst u hz] }
      let c₁ : π_ d s x₀ := ⟦p₁⟧
      let c₂ : π_ d s x₀ := ⟦p₂⟧
      have hrS_eq :
          HomotopyGroup.map (N := Fin d) rS (rfl : rS x₀ = rS x₀) c₁ =
            HomotopyGroup.map (N := Fin d) rS (rfl : rS x₀ = rS x₀) c₂ :=
        Quotient.sound ⟨KS⟩
      have hrS_trans (c : π_ d s x₀) :
          HomotopyGroup.map (N := Fin d) rS (rfl : rS x₀ = rS x₀) c =
            TauCeti.homotopyGroupEquivOfPath ((stageSubHomotopy hH t).evalAt x₀) c := by
        have hc := congrFun
          (HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy
            (N := Fin d) (stageSubHomotopy hH t) x₀) c
        rwa [Function.comp_apply, HomotopyGroup.map_id_apply] at hc
      rw [hrS_trans c₁, hrS_trans c₂] at hrS_eq
      exact (TauCeti.homotopyGroupEquivOfPath ((stageSubHomotopy hH t).evalAt x₀)).injective hrS_eq
    · induction β using Quotient.inductionOn with | h q => ?_
      obtain ⟨ε, hε, hq⟩ := hH.exists_forall_mem_of_compact (q : C(I^(Fin d), X))
      let t : Set.Ioc (0 : ℝ) 1 := ⟨ε, hε.1, hε.2.le⟩
      let rX : C(X, X) := stageMap H t
      let rS : C(s, s) := stageSubMap hH t
      let qS : Ω^ (Fin d) s (rS x₀) :=
        ⟨⟨fun z ↦ ⟨H (q z, t), hq z t le_rfl⟩,
            (H.continuous.comp (q.1.continuous.prodMk continuous_const)).subtype_mk _⟩,
          fun z hz ↦ Subtype.ext (congrArg (fun w ↦ H (w, t)) (q.2 z hz))⟩
      let cq : π_ d X (ι x₀) := ⟦q⟧
      let cqS : π_ d s (rS x₀) := ⟦qS⟧
      let γS : _root_.Path x₀ (rS x₀) := (stageSubHomotopy hH t).evalAt x₀
      have hγX : γS.map ι.continuous = (stageHomotopy hH t).evalAt (ι x₀) := by
        ext u
        rfl
      have hbase : ι (rS x₀) = rX (ι x₀) := rfl
      have hι_qS : HomotopyGroup.map (N := Fin d) ι hbase cqS =
          TauCeti.homotopyGroupEquivOfPath (γS.map ι.continuous) cq := by
        have hgl : GenLoop.map ι hbase qS =
            GenLoop.map rX (rfl : rX (ι x₀) = rX (ι x₀)) q := by
          ext z
          rw [GenLoop.map_apply, GenLoop.map_apply]
          rfl
        have hmap_eq : HomotopyGroup.map (N := Fin d) ι hbase cqS =
            HomotopyGroup.map (N := Fin d) rX (rfl : rX (ι x₀) = rX (ι x₀)) cq :=
          (HomotopyGroup.map_mk ι hbase qS).trans
            ((congrArg _ hgl).trans (HomotopyGroup.map_mk rX _ q).symm)
        have hrX := congrFun
          (HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy
            (N := Fin d) (stageHomotopy hH t) (ι x₀)) cq
        rw [Function.comp_apply, HomotopyGroup.map_id_apply, ← hγX] at hrX
        exact hmap_eq.trans hrX
      refine ⟨(TauCeti.homotopyGroupEquivOfPath γS).symm cqS, ?_⟩
      change HomotopyGroup.map ι rfl ((TauCeti.homotopyGroupEquivOfPath γS).symm cqS) = cq
      rw [TauCeti.homotopyGroupEquivOfPath_symm,
        TauCeti.map_homotopyGroupEquivOfPath ι γS.symm cqS,
        ← _root_.Path.map_symm, ← TauCeti.homotopyGroupEquivOfPath_symm,
        Equiv.symm_apply_eq]
      exact hι_qS

end IsEventualRetractOnIoc

end EventualRetract

/-! ### Non-vacuity and sharpness witnesses on `ℝ` -/

section RealWitness

/-- Linear rescaling `(x, t) ↦ t * x` on `ℝ × (0, 1]` as a bundled continuous map into `ℝ`. -/
def realScaleIoc : C(ℝ × Set.Ioc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ (p.2 : ℝ) * p.1, (continuous_subtype_val.comp continuous_snd).mul continuous_fst⟩

/-- Definitional formula for `PaperLib.ContinuousMap.realScaleIoc`. -/
theorem realScaleIoc_def :
    realScaleIoc =
      ⟨fun p ↦ (p.2 : ℝ) * p.1,
        (continuous_subtype_val.comp continuous_snd).mul continuous_fst⟩ :=
  (rfl)

@[simp, grind =]
theorem realScaleIoc_apply (x : ℝ) (t : Set.Ioc (0 : ℝ) 1) :
    realScaleIoc (x, t) = (t : ℝ) * x :=
  (rfl)

/-- Linear rescaling `H(x, t) = t * x` on `ℝ × (0, 1]` is an eventual deformation retraction onto
the bounded open interval `Set.Ioo (-1 : ℝ) 1`. -/
theorem isEventualRetractOnIoc_Ioo_realScaleIoc :
    IsEventualRetractOnIoc (Set.Ioo (-1 : ℝ) 1) realScaleIoc where
  map_one x := one_mul x
  mapsTo x hx t := by
    rw [realScaleIoc_apply]
    have ht₀ : (0 : ℝ) < t := t.2.1
    have ht₁ : (t : ℝ) ≤ 1 := t.2.2
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  eventually_mem x := by
    let M : ℝ := |x| + 2
    have hM_two : (2 : ℝ) ≤ M := by
      have h0 : (0 : ℝ) ≤ |x| := abs_nonneg x
      linarith
    have hM_pos : (0 : ℝ) < M := by linarith
    refine ⟨Set.Ioo (x - 1) (x + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      1 / M, ⟨one_div_pos.mpr hM_pos, div_le_one_of_le₀ (by linarith) hM_pos.le⟩, ?_⟩
    intro y hy t ht
    rw [realScaleIoc_apply]
    have ht₀ : (0 : ℝ) < t := t.2.1
    have htM : (t : ℝ) * M ≤ 1 := (le_div_iff₀ hM_pos).mp ht
    have hy_lo : -M < y := by
      have hnx : -|x| ≤ x := neg_abs_le x
      linarith [hy.1]
    have hy_hi : y < M := by
      have hx_abs : x ≤ |x| := le_abs_self x
      linarith [hy.2]
    have hmul_lo : (t : ℝ) * (-M) < (t : ℝ) * y := mul_lt_mul_of_pos_left hy_lo ht₀
    have hmul_hi : (t : ℝ) * y < (t : ℝ) * M := mul_lt_mul_of_pos_left hy_hi ht₀
    exact ⟨by linarith, by linarith⟩

/-- Concrete non-vacuity consequence: the open-interval inclusion `(-1, 1) ↪ ℝ` is a weak homotopy
equivalence via `PaperLib.ContinuousMap.isEventualRetractOnIoc_Ioo_realScaleIoc`. -/
theorem isWeakHomotopyEquivalence_subtypeVal_Ioo_neg_one_one :
    (_root_.ContinuousMap.subtypeVal (Set.Ioo (-1 : ℝ) 1)).IsWeakHomotopyEquivalence :=
  isEventualRetractOnIoc_Ioo_realScaleIoc.isWeakHomotopyEquivalence_subtypeVal

/-- Boundary-sharpness witness: although `{0} ⊆ ℝ` is a deformation retract at `t = 0`, linear
rescaling `H(x, t) = t * x` on the half-open interval `(0, 1]` is *not* an eventual retraction onto
`{0}`, because `t * 1 = t > 0` never reaches `0` for `t ∈ (0, 1]`. -/
theorem not_isEventualRetractOnIoc_singleton_zero_realScaleIoc :
    ¬ IsEventualRetractOnIoc ({0} : Set ℝ) realScaleIoc := by
  intro h
  obtain ⟨U, _, h1U, ε, hε, hmem⟩ := h.eventually_mem 1
  have h0 : realScaleIoc (1, ⟨ε, hε⟩) ∈ ({0} : Set ℝ) := hmem 1 h1U ⟨ε, hε⟩ le_rfl
  rw [realScaleIoc_apply, mul_one, Set.mem_singleton_iff] at h0
  exact hε.1.ne' h0

/-- Invariance-sharpness witness: linear rescaling `H(x, t) = t * x` on `(0, 1]` is not an eventual
retraction onto `Set.Ioo (1 : ℝ) 2`, since scaling by `1 / 2` moves `3 / 2 ∈ (1, 2)` outside
`(1, 2)`. -/
theorem not_isEventualRetractOnIoc_Ioo_one_two_realScaleIoc :
    ¬ IsEventualRetractOnIoc (Set.Ioo (1 : ℝ) 2) realScaleIoc := by
  intro h
  have hmem := h.mapsTo (3 / 2) ⟨by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩
  rw [realScaleIoc_apply] at hmem
  norm_num at hmem

end RealWitness

end ContinuousMap

end PaperLib
