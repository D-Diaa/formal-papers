/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
public import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.Theorem
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Homotopy.Relative.Deformation
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Relative Pair Transfer, Mayer–Vietoris Splittings, and Disk-Boundary Vanishing

Under standard Lean axioms, this module develops three general tools for topological pairs `(X, A)`
and nested subspaces `A ⊆ U ⊆ X`:

1. **Homotopy, homology, and Hurewicz transfer across subspace equivalences**:
   A strong deformation retraction of `U` onto `A` yields a homotopy equivalence `A ≃ₕ U` whose
   forward map is the subset inclusion `A ↪ U`
   (`exists_homotopyEquiv_inclusion_of_isStrongDeformationRetract`). Whenever `A ↪ U` is a weak
   homotopy equivalence (respectively, the forward map of a homotopy equivalence `A ≃ₕ U`), the pair
   inclusion `(X, A) ⟶ (X, U)` induces bijections on relative homotopy groups and preserves
   triviality in all degrees (`bijective_relHomotopyGroupMap_of_isWeakHomotopyEquivalence`,
   `subsingleton_relHomotopyGroup_of_isWeakHomotopyEquivalence`), induces isomorphisms on relative
   singular homology and cohomology (`isIso_singularHomologyMap_of_homotopyEquiv_subset`,
   `isIso_singularCohomologyMap_of_homotopyEquiv_subset`), and transfers the hypotheses and
   canonical bijectivity of the relative Hurewicz homomorphism in every degree `d ≥ 2`
   (`relativeHurewicz_of_homotopyEquiv_subset`, `relHurewiczAddEquivOfHomotopyEquivSubset`).
2. **Mayer–Vietoris cohomology exactness and vanishing-intersection splittings**:
   Using the canonical singular cohomology restriction map `mayerVietorisRestriction` and
   difference map `mayerVietorisDifference`, `MayerVietorisExact A B R k M q` records four-term
   Mayer–Vietoris exactness for subsets `A, B ⊆ X` (including exactness at `H^{q-1}(A ∩ B)` and
   `H^q(A ∪ B)` for `q ≥ 1`, and injectivity of restriction at `q = 0`). This holds unconditionally
   whenever `A` and `B` are open in `A ∪ B` (`mayerVietorisExact_of_isOpen`). When
   `H^{q-1}(A ∩ B)` (for `q ≠ 0`) and `H^q(A ∩ B)` vanish, the canonical restriction map is an
   isomorphism `H^q(A ∪ B) ≃+ H^q(A) × H^q(B)`
   (`bijective_mayerVietorisRestriction_of_inter_subsingleton`, `mayerVietorisRestrictionEquiv`),
   yielding finite-union product splittings `H^q(⋃ α ∈ S, strata α) ≃+ (↥S → G)` by induction
   (`singularCohomology_biUnion_addEquiv_pi`).
3. **Disk-boundary vanishing, forward pullback vanishing, and Kronecker linear independence**:
   The boundary sphere `S^d` of a continuous `(d + 1)`-disk `Φ : D^{d+1} ⟶ X` vanishes in
   `H_d(X, B; R)` (`diskBoundary_singularHomologyMap_eq_zero_of_extension`), so any finite family of
   relative disk-pair classes summing to `[S^d] ∈ H_d(S^d, φ⁻¹(U); ULift ℤ)` pushes forward to zero
   in `H_d(X, U; ULift ℤ)` and lifts to zero in `π_d(X, A, b)` along the canonical relative
   Hurewicz isomorphism (`sum_relHomologyClassOfDiskMap_eq_zero_of_disk_extension`,
   `sum_lift_relHomologyClassOfDiskMap_eq_zero_of_disk_extension`). Contravariantly, pulling back a
   relative cohomology class along a map homotopic into `A` kills `π_{X,A}^*(w)`
   (`singularCohomologyMap_singularCohomologyπ_eq_zero_of_homotopic_range_subset`), and Kronecker
   duality against homology classes implies `k`-linear independence in `H^d(P; R, M)`
   (`linearIndependent_of_singularKronecker_eq_ite`).

## Main declarations

All public declarations live in `namespace PaperLib.AlgebraicTopology`:

- `ofSubsetInclusion`, `exists_homotopyEquiv_inclusion_of_isStrongDeformationRetract`,
  `bijective_relHomotopyGroupMap_of_isWeakHomotopyEquivalence`,
  `subsingleton_relHomotopyGroup_zero_of_isWeakHomotopyEquivalence`,
  `subsingleton_relHomotopyGroup_of_isWeakHomotopyEquivalence`,
  `isIso_singularHomologyMap_of_homotopyEquiv_subset`,
  `isIso_singularCohomologyMap_of_homotopyEquiv_subset`,
  `relativeHurewicz_of_homotopyEquiv_subset`, `relHurewiczAddEquivOfHomotopyEquivSubset`.
- `mayerVietorisRestriction`, `mayerVietorisDifference`, `MayerVietorisExact`,
  `mayerVietorisExact_of_isOpen`, `mayerVietorisExact_of_isOpen_ambient`,
  `bijective_mayerVietorisRestriction_of_inter_subsingleton`, `mayerVietorisRestrictionEquiv`,
  `singularCohomology_union_addEquiv_of_inter_subsingleton`,
  `singularCohomology_biUnion_addEquiv_pi`.
- `diskBoundary_singularHomologyMap_eq_zero_of_extension`, `relHomologyClassOfDiskMap`,
  `sum_relHomologyClassOfDiskMap_eq_zero_of_disk_extension`,
  `sum_lift_relHomologyClassOfDiskMap_eq_zero_of_disk_extension`,
  `singularCohomologyMap_singularCohomologyπ_eq_zero_of_homotopic_range_subset`,
  `linearIndependent_of_singularKronecker_eq_ite`,
  `linearIndependent_of_singularKronecker_ulift_eq_ite`.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN: `0-521-79540-0`.
- G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics **61**,
  Springer-Verlag, New York, 1978, DOI: `10.1007/978-1-4612-6318-0`, ISBN: `0-387-90336-4`.
- J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, Graduate Studies in Mathematics
  **35**, American Mathematical Society, 2001, DOI: `10.1090/gsm/035`, ISBN: `0-8218-2160-1`.
- G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics **139**, Springer-Verlag,
  New York, 1993, DOI: `10.1007/978-1-4757-6848-0`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology
open scoped ContinuousMap Topology.Homotopy

namespace PaperLib.AlgebraicTopology

universe w v u

/-! ### 1. Relative Homotopy & Homology Transfer Across Subspace Homotopy Equivalences -/

section SubspaceInclusion

/-- Pair inclusion `(X, A) ⟶ (X, U)` induced by `A ⊆ U`. -/
@[expose]
def ofSubsetInclusion {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) :
    TopPair.ofSubset A ⟶ TopPair.ofSubset U :=
  TopPair.ofSubsetMap (𝟙 X) ((fun _ hx ↦ hAU hx) : MapsTo (𝟙 X) A U)

/-- First component of `ofSubsetInclusion` is the identity on `X`. -/
@[simp]
theorem ofSubsetInclusion_fst {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) :
    TopPair.Hom.fst (ofSubsetInclusion hAU) = 𝟙 X :=
  TopPair.ofSubsetMap_fst (𝟙 X) ((fun _ hx ↦ hAU hx) : MapsTo (𝟙 X) A U)

/-- Second component of `ofSubsetInclusion` is the continuous inclusion `A ↪ U`. -/
@[simp]
theorem ofSubsetInclusion_snd {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) :
    TopPair.Hom.snd (ofSubsetInclusion hAU) = TopCat.ofHom (ContinuousMap.inclusion hAU) :=
  TopCat.ext fun x ↦ Subtype.ext
    (TopPair.ofSubsetMap_snd_apply (𝟙 X) ((fun _ hx ↦ hAU hx) : MapsTo (𝟙 X) A U) x)

/-- Pointwise action of the second component of `ofSubsetInclusion`. -/
theorem ofSubsetInclusion_snd_apply {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (b : A) :
    ((TopPair.Hom.snd (ofSubsetInclusion hAU)).hom b).1 = b.1 := by
  rw [ofSubsetInclusion_snd]; rfl

end SubspaceInclusion

/-- A strong deformation retraction of `U` onto `A ⊆ U` yields a homotopy equivalence `A ≃ₕ U`
whose forward map is the subset inclusion `A ↪ U`. -/
theorem exists_homotopyEquiv_inclusion_of_isStrongDeformationRetract
    {X : Type*} [TopologicalSpace X] {A U : Set X} (hAU : A ⊆ U)
    (hSDR : TauCeti.IsStrongDeformationRetract (Subtype.val ⁻¹' A : Set U)) :
    ∃ e : A ≃ₕ U, e.toFun = ContinuousMap.inclusion hAU := by
  obtain ⟨r, hr, ⟨H⟩⟩ := (TauCeti.isStrongDeformationRetract_def _).mp hSDR
  let P : Set U := Subtype.val ⁻¹' A
  let hAP : A ≃ₜ P :=
    { toFun := fun a ↦ ⟨⟨a.1, hAU a.2⟩, a.2⟩, invFun := fun p ↦ ⟨p.1.1, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _,
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let ePU : P ≃ₕ U := ContinuousMap.HomotopyEquiv.ofRetraction (Set.subset_univ P)
    (r.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun p ↦ hr p)
    { toFun := fun q ↦ ⟨H.symm (q.1, q.2.1), trivial⟩
      continuous_toFun := (H.symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun y ↦ Subtype.ext (H.symm.map_zero_left y.1)
      map_one_left := fun y ↦ Subtype.ext (H.symm.map_one_left y.1) } |>.trans
    (Homeomorph.Set.univ U).toHomotopyEquiv
  exact ⟨hAP.toHomotopyEquiv.trans ePU, ContinuousMap.ext fun a ↦ Subtype.ext
    (congrArg Subtype.val (ContinuousMap.HomotopyEquiv.coe_ofRetraction_apply
      (Set.subset_univ P) _ _ _ (hAP a)))⟩

section RelHomotopyTransfer

private theorem bijective_snd_ofSubsetInclusion {Y : TopCat.{u}} {B U : Set Y} (hBU : B ⊆ U)
    (he : (ContinuousMap.inclusion hBU).IsWeakHomotopyEquivalence) (b : B)
    (M : Type v) [Finite M] :
    let X₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩
    let Y₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩
    let φ : X₀ ⟶ Y₀ := ⟨ofSubsetInclusion hBU,
      Subtype.ext (ofSubsetInclusion_snd_apply hBU b)⟩
    Function.Bijective (HomotopyGroup.map (N := M) (TopPair.Hom.snd φ.toTopPairHom).hom
      φ.map_basepoint) := by
  intro X₀ Y₀ φ
  have hfun : (HomotopyGroup.map (N := M) (TopPair.Hom.snd φ.toTopPairHom).hom
      φ.map_basepoint :
      HomotopyGroup M X₀.pair.snd X₀.basepoint →
        HomotopyGroup M Y₀.pair.snd Y₀.basepoint) =
      HomotopyGroup.map (ContinuousMap.inclusion hBU) rfl :=
    funext (HomotopyGroup.map_congr
      (congrArg TopCat.Hom.hom (ofSubsetInclusion_snd hBU)) φ.map_basepoint rfl)
  rw [hfun]; exact he.map_bijective M b

private theorem homotopyGroupMap_snd_ofSubsetInclusion {Y : TopCat.{u}} {B U : Set Y} (hBU : B ⊆ U)
    (b : B) {M : Type v} (c : HomotopyGroup M (TopPair.ofSubset B).snd b) :
    let X₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩
    let Y₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩
    let φ : X₀ ⟶ Y₀ := ⟨ofSubsetInclusion hBU,
      Subtype.ext (ofSubsetInclusion_snd_apply hBU b)⟩
    HomotopyGroup.map Y₀.pair.map.hom rfl
        (HomotopyGroup.map (TopPair.Hom.snd φ.toTopPairHom).hom φ.map_basepoint c) =
      HomotopyGroup.map X₀.pair.map.hom rfl c := by
  intro X₀ Y₀ φ
  have hcomp : Y₀.pair.map.hom.comp (TopPair.Hom.snd φ.toTopPairHom).hom = X₀.pair.map.hom :=
    ContinuousMap.ext fun x ↦ ofSubsetInclusion_snd_apply hBU x
  rw [HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr hcomp _ rfl c

private theorem relHomotopyGroupMap_ofHomotopyGroup_ofSubsetInclusion {Y : TopCat.{u}}
    {B U : Set Y} (hBU : B ⊆ U) (b : B) {N : Type v}
    (z : HomotopyGroup (Option N) (TopPair.ofSubset B).fst ((TopPair.ofSubset B).map b)) :
    let X₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩
    let Y₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩
    let φ : X₀ ⟶ Y₀ := ⟨ofSubsetInclusion hBU,
      Subtype.ext (ofSubsetInclusion_snd_apply hBU b)⟩
    TauCeti.RelHomotopyGroup.map φ (TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := X₀) z) =
      TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := Y₀) z := by
  intro X₀ Y₀ φ
  rw [TauCeti.RelHomotopyGroup.map_ofHomotopyGroup]
  have hid : (HomotopyGroup.map (TopPair.Hom.fst φ.toTopPairHom).hom φ.fst_map_basepoint z :
      HomotopyGroup (Option N) Y b.1) = z :=
    (HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (ofSubsetInclusion_fst hBU))
      φ.fst_map_basepoint rfl z).trans (HomotopyGroup.map_id_apply z)
  exact congrArg (TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := Y₀)) hid

/-- Relative-homotopy Five Lemma for `(Y, B, b) ⟶ (Y, U, b)` when `B ↪ U` is a weak homotopy
equivalence (`Nonempty N`, covering `π_k` for `k ≥ 2`). -/
theorem bijective_relHomotopyGroupMap_of_isWeakHomotopyEquivalence
    {Y : TopCat.{u}} {B U : Set Y} (hBU : B ⊆ U)
    (he : (ContinuousMap.inclusion hBU).IsWeakHomotopyEquivalence)
    (b : B) (N : Type v) [Finite N] [Nonempty N] [DecidableEq N] :
    Function.Bijective (TauCeti.RelHomotopyGroup.mapHom (N := N)
      ⟨ofSubsetInclusion hBU, Subtype.ext (ofSubsetInclusion_snd_apply hBU b)⟩ :
      TauCeti.RelHomotopyGroup N ⟨TopPair.ofSubset B, b⟩ →*
        TauCeti.RelHomotopyGroup N ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩) := by
  let X₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩
  let Y₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩
  let φ : X₀ ⟶ Y₀ := ⟨ofSubsetInclusion hBU,
    Subtype.ext (ofSubsetInclusion_snd_apply hBU b)⟩
  let f : TauCeti.RelHomotopyGroup N X₀ →* TauCeti.RelHomotopyGroup N Y₀ :=
    TauCeti.RelHomotopyGroup.mapHom φ
  let jSub : C(X₀.pair.snd, Y₀.pair.snd) := (TopPair.Hom.snd φ.toTopPairHom).hom
  let g₀ : HomotopyGroup N X₀.pair.snd X₀.basepoint →*
      HomotopyGroup N Y₀.pair.snd Y₀.basepoint :=
    HomotopyGroup.mapHom jSub φ.map_basepoint
  let g₁ : HomotopyGroup (Option N) X₀.pair.snd X₀.basepoint →*
      HomotopyGroup (Option N) Y₀.pair.snd Y₀.basepoint :=
    HomotopyGroup.mapHom jSub φ.map_basepoint
  have hg₀_bij : Function.Bijective g₀ := bijective_snd_ofSubsetInclusion hBU he b N
  have hg₁_bij : Function.Bijective g₁ := bijective_snd_ofSubsetInclusion hBU he b (Option N)
  have hbdry (a) :
      TauCeti.RelHomotopyGroup.boundary (f a) = g₀ (TauCeti.RelHomotopyGroup.boundary a) := by
    simpa [f, g₀, jSub] using
      DFunLike.congr_fun (TauCeti.RelHomotopyGroup.boundaryHom_comp_mapHom (N := N) φ) a
  have hi_comm {M : Type v} (c : HomotopyGroup M X₀.pair.snd X₀.basepoint) :
      HomotopyGroup.map Y₀.pair.map.hom rfl
          (HomotopyGroup.map jSub φ.map_basepoint c) =
        HomotopyGroup.map X₀.pair.map.hom rfl c :=
    homotopyGroupMap_snd_ofSubsetInclusion hBU b c
  have hj_comm (z : HomotopyGroup (Option N) X₀.pair.fst (X₀.pair.map X₀.basepoint)) :
      f (TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := X₀) z) =
        TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := Y₀) z :=
    (TauCeti.RelHomotopyGroup.mapHom_apply φ _).trans
      (relHomotopyGroupMap_ofHomotopyGroup_ofSubsetInclusion hBU b z)
  refine ⟨(injective_iff_map_eq_one f).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hbd : g₀ (TauCeti.RelHomotopyGroup.boundary x) = 1 := by
      rw [← hbdry x, hx, TauCeti.RelHomotopyGroup.boundary_one]
    have hbx : TauCeti.RelHomotopyGroup.boundary x = ⟦GenLoop.const⟧ := by
      rw [← HomotopyGroup.one_def]
      exact hg₀_bij.injective (hbd.trans (_root_.map_one g₀).symm)
    obtain ⟨z, hz⟩ := (@TauCeti.RelHomotopyGroup.mem_range_ofHomotopyGroup_iff N X₀ x).mpr hbx
    have hjz : TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := Y₀) z = default := by
      rw [← hj_comm z, hz]; exact hx.trans TauCeti.RelHomotopyGroup.one_eq_default
    obtain ⟨w, hw⟩ := (@TauCeti.RelHomotopyGroup.mem_range_homotopyGroupMap_iff N Y₀ z).mpr hjz
    obtain ⟨u, hu⟩ := hg₁_bij.surjective w
    have hiu : HomotopyGroup.map X₀.pair.map.hom rfl u = z := by
      rw [← hi_comm u]
      exact (congrArg (HomotopyGroup.map Y₀.pair.map.hom rfl) hu).trans hw
    rw [← hz, ← hiu, TauCeti.RelHomotopyGroup.ofHomotopyGroup_homotopyGroupMap,
      ← TauCeti.RelHomotopyGroup.one_eq_default]
  · obtain ⟨a, ha⟩ := hg₀_bij.surjective (TauCeti.RelHomotopyGroup.boundary y)
    have hia : HomotopyGroup.map X₀.pair.map.hom rfl a =
        (⟦GenLoop.const⟧ : HomotopyGroup N X₀.pair.fst (X₀.pair.map X₀.basepoint)) := by
      rw [← hi_comm a]
      exact (congrArg (HomotopyGroup.map Y₀.pair.map.hom rfl) ha).trans
        (TauCeti.RelHomotopyGroup.homotopyGroupMap_boundary y)
    obtain ⟨x₀, hx₀⟩ := (@TauCeti.RelHomotopyGroup.mem_range_boundary_iff N X₀ a).mpr hia
    have hbd_prod : TauCeti.RelHomotopyGroup.boundary (y * (f x₀)⁻¹) =
        (⟦GenLoop.const⟧ : HomotopyGroup N Y₀.pair.snd Y₀.basepoint) := by
      rw [TauCeti.RelHomotopyGroup.boundary_mul,
        ← TauCeti.RelHomotopyGroup.boundaryHom_apply (f x₀)⁻¹,
        map_inv, TauCeti.RelHomotopyGroup.boundaryHom_apply, hbdry x₀, hx₀, ha, mul_inv_cancel]
      exact HomotopyGroup.one_def
    obtain ⟨z, hz⟩ := (@TauCeti.RelHomotopyGroup.mem_range_ofHomotopyGroup_iff N Y₀ _).mpr hbd_prod
    refine ⟨TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := X₀) z * x₀, ?_⟩
    rw [_root_.map_mul f, hj_comm z, hz, inv_mul_cancel_right]

/-- Relative-`π₁` triviality transfer across a weak homotopy equivalence of subspaces. -/
theorem subsingleton_relHomotopyGroup_zero_of_isWeakHomotopyEquivalence
    {Y : TopCat.{u}} {B U : Set Y} (hBU : B ⊆ U)
    (he : (ContinuousMap.inclusion hBU).IsWeakHomotopyEquivalence) (b : B)
    (hU : Subsingleton (TauCeti.RelHomotopyGroup (Fin 0) ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩)) :
    Subsingleton (TauCeti.RelHomotopyGroup (Fin 0) ⟨TopPair.ofSubset B, b⟩) := by
  let X₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩
  let Y₀ : TauCeti.BasedTopPair.{u} := ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩
  let φ : X₀ ⟶ Y₀ := ⟨ofSubsetInclusion hBU,
    Subtype.ext (ofSubsetInclusion_snd_apply hBU b)⟩
  let jSub : C(X₀.pair.snd, Y₀.pair.snd) := (TopPair.Hom.snd φ.toTopPairHom).hom
  have hg₀_inj := (bijective_snd_ofSubsetInclusion hBU he b (Fin 0)).injective
  have hg₁_surj := (bijective_snd_ofSubsetInclusion hBU he b (Option (Fin 0))).surjective
  have htriv (z : TauCeti.RelHomotopyGroup (Fin 0) X₀) : z = default := by
    have hmap : TauCeti.RelHomotopyGroup.map φ z = default := hU.elim _ _
    have hbd : HomotopyGroup.map jSub φ.map_basepoint
          (TauCeti.RelHomotopyGroup.boundary z) =
        HomotopyGroup.map jSub φ.map_basepoint
          (⟦GenLoop.const⟧ : HomotopyGroup (Fin 0) X₀.pair.snd X₀.basepoint) := by
      rw [← TauCeti.RelHomotopyGroup.boundary_map φ z, hmap,
        TauCeti.RelHomotopyGroup.default_eq, TauCeti.RelHomotopyGroup.boundary_mk,
        TauCeti.RelGenLoop.boundary_const, HomotopyGroup.map_mk, GenLoop.map_const]
    obtain ⟨w, hw⟩ := (@TauCeti.RelHomotopyGroup.mem_range_ofHomotopyGroup_iff (Fin 0) X₀ z).mpr
      (hg₀_inj hbd)
    have hw' : TauCeti.RelHomotopyGroup.ofHomotopyGroup (X := Y₀) w = default := by
      rw [← relHomotopyGroupMap_ofHomotopyGroup_ofSubsetInclusion hBU b w, hw, hmap]
    obtain ⟨u, hu⟩ :=
      (@TauCeti.RelHomotopyGroup.mem_range_homotopyGroupMap_iff (Fin 0) Y₀ w).mpr hw'
    obtain ⟨v, hv⟩ := hg₁_surj u
    have hiv : HomotopyGroup.map X₀.pair.map.hom rfl v = w := by
      rw [← hu, ← hv]; exact (homotopyGroupMap_snd_ofSubsetInclusion hBU b v).symm
    rw [← hw, ← hiv, TauCeti.RelHomotopyGroup.ofHomotopyGroup_homotopyGroupMap]
  exact ⟨fun x y ↦ (htriv x).trans (htriv y).symm⟩

/-- Relative-homotopy triviality transfer in every degree `k + 1` (`Fin k`) across a weak
homotopy equivalence of subspaces `B ↪ U`. -/
theorem subsingleton_relHomotopyGroup_of_isWeakHomotopyEquivalence
    {Y : TopCat.{u}} {B U : Set Y} (hBU : B ⊆ U)
    (he : (ContinuousMap.inclusion hBU).IsWeakHomotopyEquivalence) (b : B) (k : ℕ)
    (hU : Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset U, ⟨b.1, hBU b.2⟩⟩)) :
    Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩) := by
  cases k with
  | zero => exact subsingleton_relHomotopyGroup_zero_of_isWeakHomotopyEquivalence hBU he b hU
  | succ k' =>
    have := hU
    exact (bijective_relHomotopyGroupMap_of_isWeakHomotopyEquivalence hBU he b
      (Fin (k' + 1))).injective.subsingleton

end RelHomotopyTransfer

section SingularTransfer

/-- A homotopy equivalence `e : A ≃ₕ U` whose forward map is the subset inclusion `A ↪ U`
induces an isomorphism `H_k(X, A; R) ≅ H_k(X, U; R)` in every degree `k`. -/
theorem isIso_singularHomologyMap_of_homotopyEquiv_subset
    {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (e : A ≃ₕ U)
    (he : e.toFun = ContinuousMap.inclusion hAU)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofSubsetInclusion hAU) R k) := by
  have hfst (m : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst (ofSubsetInclusion hAU))) R m) :=
    by
      rw [← TauCeti.singularHomologyFunctor_obj_map]
      exact (ofSubsetInclusion_fst hAU).symm ▸ Functor.map_isIso _ (𝟙 X)
  have hsnd (m : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (ofSubsetInclusion hAU))) R m) :=
    by
      rw [← TauCeti.singularHomologyFunctor_obj_map]
      have hEq : (TopPair.Hom.snd (ofSubsetInclusion hAU) : TopCat.of A ⟶ TopCat.of U) =
          TopCat.ofHom e.toFun := by rw [ofSubsetInclusion_snd, he]
      have hiso : IsIso (((_root_.AlgebraicTopology.singularHomologyFunctor C m).obj R).map
          (TopCat.ofHom e.toFun)) := by rw [← e.singularHomologyIso_hom R m]; infer_instance
      exact hEq.symm ▸ hiso
  exact TopPair.isIso_singularHomologyMap_of_isIso R (ofSubsetInclusion hAU) k
    (hfst k) (hsnd k) (fun m _ ↦ hfst m) (fun m _ ↦ hsnd m)

/-- A homotopy equivalence `e : A ≃ₕ U` whose forward map is the subset inclusion `A ↪ U`
induces an isomorphism `H^q(X, U; R, M) ≅ H^q(X, A; R, M)` in every degree `q`. -/
theorem isIso_singularCohomologyMap_of_homotopyEquiv_subset
    {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (e : A ≃ₕ U)
    (he : e.toFun = ContinuousMap.inclusion hAU)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (ofSubsetInclusion hAU) q) :=
  TopPair.isIso_singularCohomologyMap_of_forall_isIso (ofSubsetInclusion hAU)
    (fun m ↦ by
      rw [ofSubsetInclusion_fst]; change IsIso (TopCat.singularCohomologyMap (𝟙 X) m)
      rw [TopCat.singularCohomologyMap_id]; infer_instance)
    (fun m ↦ by rw [ofSubsetInclusion_snd, ← he]; exact e.isIso_singularCohomologyMap R k M m) q

private def relHomULiftZCast {P : TopPair.{w}} {a b : ℕ} (h : a = b) :
    ↑(P.singularHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) a :
        ModuleCat (ULift.{w} ℤ)) ≃+
      ↑(P.singularHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) b :
        ModuleCat (ULift.{w} ℤ)) := by
  subst h; exact AddEquiv.refl _

private theorem relHomULiftZCast_apply {P : TopPair.{w}} {a b : ℕ} (h : a = b)
    (x : ↑(P.singularHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) a :
      ModuleCat (ULift.{w} ℤ))) :
    relHomULiftZCast h x = h ▸ x := by
  subst h; rfl

/-- **Unconditional relative Hurewicz transfer**: if `U ⊆ X` is simply connected, `(X, U)` is
`(d - 1)`-connected (`2 ≤ d`), and `A ⊆ U` admits a homotopy equivalence `e : A ≃ₕ U` with
`e.toFun = inclusion hAU`, then `A` is simply connected, `(X, A)` is `(d - 1)`-connected, and the
canonical integral relative Hurewicz homomorphism
`hurewiczULiftIntHom ⟨TopPair.ofSubset A, b⟩ (d - 2)` is bijective. -/
theorem relativeHurewicz_of_homotopyEquiv_subset
    {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (e : A ≃ₕ U)
    (he : e.toFun = ContinuousMap.inclusion hAU) (d : ℕ) (hd : 2 ≤ d)
    [hscU : SimplyConnectedSpace U] (hjoinU : ∀ x : X, ∃ u ∈ U, Joined x u) (b : A)
    (hsubU : ∀ k : ℕ, k < d - 1 →
      Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset U, ⟨b.1, hAU b.2⟩⟩)) :
    SimplyConnectedSpace A ∧ (∀ x : X, ∃ a ∈ A, Joined x a) ∧
      (∀ k : ℕ, k < d - 1 →
        Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset A, b⟩)) ∧
      Function.Bijective
        (TauCeti.RelHomotopyGroup.hurewiczULiftIntHom ⟨TopPair.ofSubset A, b⟩ (d - 2)) := by
  have he_weak : (ContinuousMap.inclusion hAU).IsWeakHomotopyEquivalence := by
    rw [← he]; exact e.isWeakHomotopyEquivalence
  have hscA : SimplyConnectedSpace A := e.simplyConnectedSpace (hY := hscU)
  have hjoinA (x : X) : ∃ a ∈ A, Joined x a := by
    obtain ⟨u, hu, hxu⟩ := hjoinU x
    obtain ⟨a, ha⟩ := he_weak.exists_joined ⟨u, hu⟩
    exact ⟨a.1, a.2, hxu.trans (ha.symm.map continuous_subtype_val)⟩
  have hsubA (k : ℕ) (hk : k < d - 1) :
      Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset A, b⟩) :=
    subsingleton_relHomotopyGroup_of_isWeakHomotopyEquivalence hAU he_weak b k (hsubU k hk)
  exact ⟨hscA, hjoinA, hsubA,
    @TauCeti.RelHomotopyGroup.bijective_hurewiczULiftIntHom_of_simplyConnected X A
      hscA b (d - 2) hjoinA (fun k hk ↦ hsubA k (by omega))⟩

/-- Canonical relative Hurewicz additive isomorphism
`π_d(X, A, b) ≃+ H_d(X, A; ULift.{w} ℤ)` induced by `hurewiczULiftIntHom` across a subspace
homotopy equivalence `A ≃ₕ U` (`2 ≤ d`). -/
def relHurewiczAddEquivOfHomotopyEquivSubset
    {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (e : A ≃ₕ U)
    (he : e.toFun = ContinuousMap.inclusion hAU) (d : ℕ) (hd : 2 ≤ d)
    [SimplyConnectedSpace U] (hjoinU : ∀ x : X, ∃ u ∈ U, Joined x u) (b : A)
    (hsubU : ∀ k : ℕ, k < d - 1 →
      Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset U, ⟨b.1, hAU b.2⟩⟩)) :
    Additive (TauCeti.RelHomotopyGroup (Fin (d - 2 + 1)) ⟨TopPair.ofSubset A, b⟩) ≃+
      ↑((TopPair.ofSubset A).singularHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d :
        ModuleCat (ULift.{w} ℤ)) :=
  (AddEquiv.ofBijective
    (TauCeti.RelHomotopyGroup.hurewiczULiftIntHom ⟨TopPair.ofSubset A, b⟩ (d - 2))
    (relativeHurewicz_of_homotopyEquiv_subset hAU e he d hd hjoinU b hsubU).2.2.2).trans
    (relHomULiftZCast (by omega))

/-- Evaluation of `relHurewiczAddEquivOfHomotopyEquivSubset` agrees with the canonical
`hurewiczULiftIntHom` map transported along `d - 2 + 2 = d`. -/
@[simp]
theorem relHurewiczAddEquivOfHomotopyEquivSubset_apply
    {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (e : A ≃ₕ U)
    (he : e.toFun = ContinuousMap.inclusion hAU) (d : ℕ) (hd : 2 ≤ d)
    [SimplyConnectedSpace U] (hjoinU : ∀ x : X, ∃ u ∈ U, Joined x u) (b : A)
    (hsubU : ∀ k : ℕ, k < d - 1 →
      Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset U, ⟨b.1, hAU b.2⟩⟩))
    (a : Additive (TauCeti.RelHomotopyGroup (Fin (d - 2 + 1)) ⟨TopPair.ofSubset A, b⟩)) :
    relHurewiczAddEquivOfHomotopyEquivSubset hAU e he d hd hjoinU b hsubU a =
      (by omega : d - 2 + 2 = d) ▸
        TauCeti.RelHomotopyGroup.hurewiczULiftIntHom ⟨TopPair.ofSubset A, b⟩ (d - 2) a :=
  relHomULiftZCast_apply (by omega) _

end SingularTransfer

/-! ### 2. Mayer–Vietoris Cohomology Exactness and Splittings -/

section MayerVietorisSplitting

section MVDef
variable {X : TopCat.{w}} (A B : Set X) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
  [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ)

/-- Canonical singular cohomology restriction homomorphism
`H^q(A ∪ B) →+ H^q(A) × H^q(B)`. -/
@[expose]
def mayerVietorisRestriction :
    ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M q) →+
      ↑((TopCat.of ↥A).singularCohomology R k M q) ×
        ↑((TopCat.of ↥B).singularCohomology R k M q) where
  toFun x :=
    (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion Set.subset_union_left))
        q x,
     TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion Set.subset_union_right))
        q x)
  map_zero' := by simp
  map_add' x y := by simp

/-- Evaluation of `mayerVietorisRestriction` on a cohomology class. -/
@[simp, grind =]
theorem mayerVietorisRestriction_apply
    (x : ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M q)) :
    mayerVietorisRestriction A B R k M q x =
      (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.subset_union_left)) q x,
       TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.subset_union_right)) q x) := rfl

/-- Canonical singular cohomology difference homomorphism
`H^q(A) × H^q(B) →+ H^q(A ∩ B)`, sending `(a, b)` to `a|_{A ∩ B} - b|_{A ∩ B}`. -/
@[expose]
def mayerVietorisDifference :
    ↑((TopCat.of ↥A).singularCohomology R k M q) ×
      ↑((TopCat.of ↥B).singularCohomology R k M q) →+
    ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M q) where
  toFun y :=
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))
        q y.1 -
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))
        q y.2
  map_zero' := by simp
  map_add' y₁ y₂ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

/-- Evaluation of `mayerVietorisDifference` on a pair of cohomology classes. -/
@[simp, grind =]
theorem mayerVietorisDifference_apply
    (y : ↑((TopCat.of ↥A).singularCohomology R k M q) ×
      ↑((TopCat.of ↥B).singularCohomology R k M q)) :
    mayerVietorisDifference A B R k M q y =
      TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) q y.1 -
        TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) q y.2 := rfl

/-- Four-term Mayer–Vietoris exactness for two subsets `A, B ⊆ X` in singular cohomology at
degree `q`, with respect to the canonical restriction and difference homomorphisms (exact at
`H^{q-1}(A ∩ B)` and `H^q(A ∪ B)` for `q ≥ 1`, injective restriction at `q = 0`, and exact at
`H^q(A) × H^q(B)`). -/
@[expose]
def MayerVietorisExact : Prop :=
  (match q with
   | 0 => Function.Injective (mayerVietorisRestriction A B R k M 0)
   | m + 1 =>
     ∃ δ : ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M m) →+
         ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M (m + 1)),
       (∀ z, δ z = 0 ↔ z ∈ Set.range (mayerVietorisDifference A B R k M m)) ∧
       (∀ x, mayerVietorisRestriction A B R k M (m + 1) x = 0 ↔ x ∈ Set.range δ)) ∧
  (∀ y, mayerVietorisDifference A B R k M q y = 0 ↔
    y ∈ Set.range (mayerVietorisRestriction A B R k M q))

/-- Unfolding equivalence for `PaperLib.AlgebraicTopology.MayerVietorisExact`. -/
@[grind =]
theorem mayerVietorisExact_iff :
    MayerVietorisExact A B R k M q ↔
      (match q with
       | 0 => Function.Injective (mayerVietorisRestriction A B R k M 0)
       | m + 1 =>
         ∃ δ : ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M m) →+
             ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M (m + 1)),
           (∀ z, δ z = 0 ↔ z ∈ Set.range (mayerVietorisDifference A B R k M m)) ∧
           (∀ x, mayerVietorisRestriction A B R k M (m + 1) x = 0 ↔ x ∈ Set.range δ)) ∧
      (∀ y, mayerVietorisDifference A B R k M q y = 0 ↔
        y ∈ Set.range (mayerVietorisRestriction A B R k M q)) := Iff.rfl

end MVDef

private def preimageValHomeo {X : Type*} [TopologicalSpace X] (Uab S : Set X) (hS : S ⊆ Uab) :
    ↥(Subtype.val ⁻¹' S : Set ↥Uab) ≃ₜ ↥S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, hS x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def cohomHomeoAddEquiv {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ↑((TopCat.of X).singularCohomology R k M q) ≃+ ↑((TopCat.of Y).singularCohomology R k M q) :=
  (((TauCeti.singularCohomologyFunctor R k M q).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).op).symm.toLinearEquiv).toAddEquiv

private theorem cohomHomeoAddEquiv_apply {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (x : ↑((TopCat.of X).singularCohomology R k M q)) :
    cohomHomeoAddEquiv R k M q e x =
      TopCat.singularCohomologyMap (TopCat.ofHom (e.symm : C(Y, X))) q x := by
  rfl

private theorem cohomHomeoAddEquiv_symm_apply {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (y : ↑((TopCat.of Y).singularCohomology R k M q)) :
    (cohomHomeoAddEquiv R k M q e).symm y =
      TopCat.singularCohomologyMap (TopCat.ofHom (e : C(X, Y))) q y := by
  rfl

private def moduleBiprodAddEquiv {k : Type*} [Ring k] (A B : ModuleCat.{v} k) :
    ↑(A ⊞ B) ≃+ ↑A × ↑B where
  toFun z := ((biprod.fst : A ⊞ B ⟶ A).hom z, (biprod.snd : A ⊞ B ⟶ B).hom z)
  invFun p := (biprod.inl : A ⟶ A ⊞ B).hom p.1 + (biprod.inr : B ⟶ A ⊞ B).hom p.2
  left_inv z := by
    have htot := congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ φ.hom z) (biprod.total (X := A) (Y := B))
    rwa [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_id] at htot
  right_inv p := by ext <;> simp [← ModuleCat.comp_apply]
  map_add' _ _ := by simp

private theorem comp_singularCohomologyMap_apply {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ)
    (x : ↑(Z.singularCohomology R k M q)) :
    TopCat.singularCohomologyMap f q (TopCat.singularCohomologyMap g q x) =
      TopCat.singularCohomologyMap (f ≫ g) q x := by
  rw [TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]

/-- Unconditional Mayer–Vietoris exactness whenever `A` and `B` are open in `A ∪ B`, in every
degree `q : ℕ`. -/
theorem mayerVietorisExact_of_isOpen {X : TopCat.{w}} {A B : Set X}
    (hA : IsOpen (Subtype.val ⁻¹' A : Set ↥(A ∪ B)))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set ↥(A ∪ B)))
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) :
    MayerVietorisExact A B R k M q := by
  let U : Set (TopCat.of ↥(A ∪ B)) := Subtype.val ⁻¹' A
  let V : Set (TopCat.of ↥(A ∪ B)) := Subtype.val ⁻¹' B
  have hUV : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x ↦ x.2
  let hUHomeo : ↥U ≃ₜ ↥A := preimageValHomeo (A ∪ B) A Set.subset_union_left
  let hVHomeo : ↥V ≃ₜ ↥B := preimageValHomeo (A ∪ B) B Set.subset_union_right
  let hUVHomeo : ↥(U ∩ V) ≃ₜ ↥(A ∩ B) := preimageValHomeo (A ∪ B) (A ∩ B)
    (Set.inter_subset_left.trans Set.subset_union_left)
  let eU (n : ℕ) := cohomHomeoAddEquiv R k M n hUHomeo
  let eV (n : ℕ) := cohomHomeoAddEquiv R k M n hVHomeo
  let eUV (n : ℕ) := cohomHomeoAddEquiv R k M n hUVHomeo
  let bip (n : ℕ) := TopCat.singularCohomologyMayerVietorisToBiprod R k M U V n
  let fromBip (n : ℕ) := TopCat.singularCohomologyMayerVietorisFromBiprod R k M U V n
  let HU (n : ℕ) : ModuleCat.{v} k := (TopCat.of ↥U).singularCohomology R k M n
  let HV (n : ℕ) : ModuleCat.{v} k := (TopCat.of ↥V).singularCohomology R k M n
  let eAll (n : ℕ) := (moduleBiprodAddEquiv (HU n) (HV n)).trans ((eU n).prodCongr (eV n))
  have htoProd (n : ℕ) :
      (eAll n).toAddMonoidHom.comp (bip n).hom.toAddMonoidHom =
        mayerVietorisRestriction A B R k M n := by
    refine AddMonoidHom.ext fun x ↦ Prod.ext ?_ ?_
    · change eU n ((biprod.fst : HU n ⊞ HV n ⟶ HU n).hom ((bip n).hom x)) = _
      rw [← ModuleCat.comp_apply, TopCat.singularCohomologyMayerVietorisToBiprod_fst,
        cohomHomeoAddEquiv_apply, comp_singularCohomologyMap_apply]; rfl
    · change eV n ((biprod.snd : HU n ⊞ HV n ⟶ HV n).hom ((bip n).hom x)) = _
      rw [← ModuleCat.comp_apply, TopCat.singularCohomologyMayerVietorisToBiprod_snd,
        cohomHomeoAddEquiv_apply, comp_singularCohomologyMap_apply]; rfl
  have hfromProd (n : ℕ) :
      (eUV n).toAddMonoidHom.comp
          ((fromBip n).hom.toAddMonoidHom.comp (eAll n).symm.toAddMonoidHom) =
        mayerVietorisDifference A B R k M n := by
    refine AddMonoidHom.ext fun y ↦ ?_
    have hy : y = (y.1, 0) + (0, y.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hy, map_add]
    have h1 : eUV n ((fromBip n).hom ((eAll n).symm (y.1, 0))) =
        TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) n y.1 := by
      have heAll : (eAll n).symm (y.1, (0 : ↑((TopCat.of ↥B).singularCohomology R k M n))) =
          (biprod.inl : HU n ⟶ HU n ⊞ HV n).hom ((eU n).symm y.1) := by
        change (biprod.inl : HU n ⟶ HU n ⊞ HV n).hom ((eU n).symm y.1) +
            (biprod.inr : HV n ⟶ HU n ⊞ HV n).hom ((eV n).symm 0) = _
        rw [map_zero, map_zero, add_zero]
      rw [heAll, ← ModuleCat.comp_apply, TopCat.inl_singularCohomologyMayerVietorisFromBiprod,
        cohomHomeoAddEquiv_apply, cohomHomeoAddEquiv_symm_apply,
        comp_singularCohomologyMap_apply, comp_singularCohomologyMap_apply]
      rfl
    have h2 : eUV n ((fromBip n).hom ((eAll n).symm (0, y.2))) =
        -TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) n y.2 := by
      have heAll : (eAll n).symm ((0 : ↑((TopCat.of ↥A).singularCohomology R k M n)), y.2) =
          (biprod.inr : HV n ⟶ HU n ⊞ HV n).hom ((eV n).symm y.2) := by
        change (biprod.inl : HU n ⟶ HU n ⊞ HV n).hom ((eU n).symm 0) +
            (biprod.inr : HV n ⟶ HU n ⊞ HV n).hom ((eV n).symm y.2) = _
        rw [map_zero, map_zero, zero_add]
      rw [heAll, ← ModuleCat.comp_apply, TopCat.inr_singularCohomologyMayerVietorisFromBiprod]
      change eUV n (-(TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V))) n
          ((eV n).symm y.2))) = _
      rw [map_neg, cohomHomeoAddEquiv_apply, cohomHomeoAddEquiv_symm_apply,
        comp_singularCohomologyMap_apply, comp_singularCohomologyMap_apply]
      rfl
    change eUV n ((fromBip n).hom ((eAll n).symm (y.1, 0))) +
        eUV n ((fromBip n).hom ((eAll n).symm (0, y.2))) =
      mayerVietorisDifference A B R k M n (y.1 + 0, 0 + y.2)
    rw [h1, h2, add_zero, zero_add, mayerVietorisDifference_apply, sub_eq_add_neg]
  have hex₂ := TopCat.singularCohomologyMayerVietoris_exact₂ R k M hA hB hUV q
  have hfrom (y) : mayerVietorisDifference A B R k M q y = 0 ↔
      y ∈ Set.range (mayerVietorisRestriction A B R k M q) := by
    rw [← hfromProd q, ← htoProd q]
    have heq : ((eUV q).toAddMonoidHom.comp
        ((fromBip q).hom.toAddMonoidHom.comp (eAll q).symm.toAddMonoidHom)) y = 0 ↔
        (fromBip q).hom ((eAll q).symm y) = 0 := by
      change eUV q ((fromBip q).hom ((eAll q).symm y)) = 0 ↔ _; exact (eUV q).map_eq_zero_iff
    rw [heq]; refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex₂ ((eAll q).symm y) h
      exact ⟨x, by change eAll q ((bip q).hom x) = y; rw [hx, (eAll q).apply_symm_apply]⟩
    · have hx' : (bip q).hom x = (eAll q).symm y :=
        (eAll q).injective (by rw [(eAll q).apply_symm_apply]; exact hx)
      rw [← hx']; exact congrArg (fun φ ↦ φ.hom x)
        (TopCat.singularCohomologyMayerVietorisToBiprod_fromBiprod R k M U V q)
  have hker (x) : mayerVietorisRestriction A B R k M q x = 0 ↔ (bip q).hom x = 0 := by
    rw [← htoProd q]
    change eAll q ((bip q).hom x) = 0 ↔ _; exact (eAll q).map_eq_zero_iff
  cases q with
  | zero =>
    have hinj : Function.Injective (bip 0).hom := (ModuleCat.mono_iff_injective (bip 0)).mp
      (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero R k M hA hB hUV)
    refine ⟨?_, hfrom⟩
    change Function.Injective (mayerVietorisRestriction A B R k M 0)
    rw [← htoProd 0]
    exact (eAll 0).injective.comp hinj
  | succ m =>
    let eUV_m := (eUV m).symm
    let δ₀ := TopCat.singularCohomologyMayerVietorisδ R k M hA hB hUV m (m + 1) rfl
    let δ : ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M m) →+
        ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M (m + 1)) :=
      δ₀.hom.toAddMonoidHom.comp eUV_m.toAddMonoidHom
    have hex₁ := TopCat.singularCohomologyMayerVietoris_exact₁ R k M hA hB hUV m (m + 1) rfl
    have hex₃ := TopCat.singularCohomologyMayerVietoris_exact₃ R k M hA hB hUV m (m + 1) rfl
    refine ⟨⟨δ, fun z ↦ ?_, fun x ↦ ?_⟩, hfrom⟩
    · rw [← hfromProd m]; refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex₃ (eUV_m z) h
        refine ⟨eAll m u, ?_⟩
        change eUV m ((fromBip m).hom ((eAll m).symm (eAll m u))) = z
        rw [(eAll m).symm_apply_apply, hu]; exact (eUV m).apply_symm_apply z
      · rw [← hy]
        change δ₀.hom (eUV_m (eUV m ((fromBip m).hom ((eAll m).symm y)))) = 0
        rw [show eUV_m (eUV m ((fromBip m).hom ((eAll m).symm y))) =
            (fromBip m).hom ((eAll m).symm y) from (eUV m).symm_apply_apply _]
        exact congrArg (fun φ ↦ φ.hom ((eAll m).symm y))
          (TopCat.singularCohomologyMayerVietorisFromBiprod_δ R k M hA hB hUV m (m + 1) rfl)
    · rw [hker]; refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex₁ x h
        have hw' : δ₀.hom w = x := hw
        refine ⟨eUV_m.symm w, ?_⟩
        change δ₀.hom (eUV_m (eUV_m.symm w)) = x; rw [eUV_m.apply_symm_apply]; exact hw'
      · rw [← hw]; exact congrArg (fun φ ↦ φ.hom (eUV_m w))
          (TopCat.singularCohomologyMayerVietorisδ_toBiprod R k M hA hB hUV m (m + 1) rfl)

/-- Unconditional Mayer–Vietoris exactness for two open subsets `A, B ⊆ X` in every degree `q`. -/
theorem mayerVietorisExact_of_isOpen_ambient {X : TopCat.{w}} {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ) :
    MayerVietorisExact A B R k M q :=
  mayerVietorisExact_of_isOpen
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) R k M q

/-- Mayer–Vietoris vanishing-intersection splitting: if `MayerVietorisExact A B R k M q` holds and
`H^{q-1}(A ∩ B)` (when `q ≠ 0`) and `H^q(A ∩ B)` are trivial, then the canonical restriction map
`mayerVietorisRestriction A B R k M q` is bijective. -/
theorem bijective_mayerVietorisRestriction_of_inter_subsingleton {X : TopCat.{w}}
    {A B : Set X} {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {q : ℕ}
    (hMV : MayerVietorisExact A B R k M q)
    (h1 : q ≠ 0 → Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M (q - 1)))
    (h2 : Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M q)) :
    Function.Bijective (mayerVietorisRestriction A B R k M q) := by
  obtain ⟨hex₁, hex₂⟩ := hMV
  refine ⟨?_, fun y ↦ (hex₂ y).mp (Subsingleton.elim _ 0)⟩
  cases q with
  | zero => exact hex₁
  | succ m =>
    obtain ⟨δ, _, hδ⟩ := hex₁
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨w, rfl⟩ := (hδ x).mp hx
    rw [(h1 (Nat.succ_ne_zero m)).elim w 0, map_zero]

/-- Canonical additive equivalence `H^q(A ∪ B) ≃+ H^q(A) × H^q(B)` induced by
`mayerVietorisRestriction` when `MayerVietorisExact A B R k M q` holds and `H^{q-1}(A ∩ B)`
(when `q ≠ 0`) and `H^q(A ∩ B)` vanish. -/
@[expose]
def mayerVietorisRestrictionEquiv {X : TopCat.{w}}
    {A B : Set X} {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {q : ℕ}
    (hMV : MayerVietorisExact A B R k M q)
    (h1 : q ≠ 0 → Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M (q - 1)))
    (h2 : Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M q)) :
    ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M q) ≃+
      ↑((TopCat.of ↥A).singularCohomology R k M q) ×
        ↑((TopCat.of ↥B).singularCohomology R k M q) :=
  AddEquiv.ofBijective (mayerVietorisRestriction A B R k M q)
    (bijective_mayerVietorisRestriction_of_inter_subsingleton hMV h1 h2)

/-- Evaluation of `mayerVietorisRestrictionEquiv` is the canonical restriction map. -/
@[simp, grind =]
theorem mayerVietorisRestrictionEquiv_apply {X : TopCat.{w}}
    {A B : Set X} {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {q : ℕ}
    (hMV : MayerVietorisExact A B R k M q)
    (h1 : q ≠ 0 → Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M (q - 1)))
    (h2 : Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M q))
    (x : ↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M q)) :
    mayerVietorisRestrictionEquiv hMV h1 h2 x =
      mayerVietorisRestriction A B R k M q x := rfl

/-- Nonempty existence form of the Mayer–Vietoris vanishing-intersection splitting. -/
theorem singularCohomology_union_addEquiv_of_inter_subsingleton {X : TopCat.{w}}
    {A B : Set X} {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {q : ℕ}
    (hMV : MayerVietorisExact A B R k M q)
    (h1 : q ≠ 0 → Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M (q - 1)))
    (h2 : Subsingleton ↑((TopCat.of ↥(A ∩ B)).singularCohomology R k M q)) :
    Nonempty (↑((TopCat.of ↥(A ∪ B)).singularCohomology R k M q) ≃+
      ↑((TopCat.of ↥A).singularCohomology R k M q) ×
        ↑((TopCat.of ↥B).singularCohomology R k M q)) :=
  ⟨mayerVietorisRestrictionEquiv hMV h1 h2⟩

/-- Finite-union Mayer–Vietoris induction: `H^q(⋃ s ∈ S, strata s; R, k, M) ≃+ (↥S → G)`. -/
theorem singularCohomology_biUnion_addEquiv_pi {ι : Type*} {X : TopCat.{w}}
    (strata : ι → Set X) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    (G : Type*) [AddCommGroup G] (q : ℕ) (S : Finset ι)
    (hS : ∀ α ∈ S, Nonempty (↑((TopCat.of ↥(strata α)).singularCohomology R k M q) ≃+ G))
    (hMV : ∀ T ⊆ S, ∀ α ∈ S, α ∉ T →
      MayerVietorisExact (⋃ β ∈ T, strata β) (strata α) R k M q ∧
      (q ≠ 0 → Subsingleton ↑((TopCat.of ↥((⋃ β ∈ T, strata β) ∩ strata α)).singularCohomology
        R k M (q - 1))) ∧
      Subsingleton ↑((TopCat.of ↥((⋃ β ∈ T, strata β) ∩ strata α)).singularCohomology
        R k M q)) :
    Nonempty (↑((TopCat.of ↥(⋃ α ∈ S, strata α)).singularCohomology R k M q) ≃+ (↥S → G)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : IsEmpty (TopCat.of ↥(⋃ α ∈ (∅ : Finset ι), strata α)) := by
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]; exact ⟨fun x ↦ x.2⟩
    have hsub1 : Subsingleton
        ↑((TopCat.of ↥(⋃ α ∈ (∅ : Finset ι), strata α)).singularCohomology R k M q) :=
      ModuleCat.isZero_iff_subsingleton.mp (TauCeti.isZero_singularCohomology_of_isEmpty R k M _ q)
    have hsub2 : Subsingleton (↥(∅ : Finset ι) → G) :=
      ⟨fun _ _ ↦ funext fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
    let eEmpty : ↑((TopCat.of ↥(⋃ α ∈ (∅ : Finset ι), strata α)).singularCohomology R k M q) ≃+
        (↥(∅ : Finset ι) → G) :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ hsub1.elim _ _,
        right_inv := fun _ ↦ hsub2.elim _ _, map_add' := fun _ _ ↦ hsub2.elim _ _ }
    exact ⟨eEmpty⟩
  | @insert α T hαT ih =>
    have hTsub : T ⊆ insert α T := Finset.subset_insert α T
    obtain ⟨ihE⟩ := ih (fun β hβ ↦ hS β (hTsub hβ))
      (fun T' hT' β hβ hnot ↦ hMV T' (hT'.trans hTsub) β (hTsub hβ) hnot)
    obtain ⟨hMVα, h1α, h2α⟩ := hMV T hTsub α (Finset.mem_insert_self α T) hαT
    obtain ⟨eUnion⟩ := singularCohomology_union_addEquiv_of_inter_subsingleton hMVα h1α h2α
    obtain ⟨eα⟩ := hS α (Finset.mem_insert_self α T)
    have hunion : (⋃ β ∈ insert α T, strata β) = (⋃ β ∈ T, strata β) ∪ strata α := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_union]
      exact ⟨fun ⟨β, hβ, hx⟩ ↦ hβ.elim (fun h ↦ Or.inr (h ▸ hx)) (fun h ↦ Or.inl ⟨β, h, hx⟩),
        fun h ↦ h.elim (fun ⟨β, hβ, hx⟩ ↦ ⟨β, Or.inr hβ, hx⟩) (fun hx ↦ ⟨α, Or.inl rfl, hx⟩)⟩
    let isoCoh := cohomHomeoAddEquiv R k M q (Homeomorph.setCongr hunion)
    let ePi : (↥T → G) × G ≃+ (↥(insert α T) → G) :=
      { toFun := fun p β ↦
          if h : β.1 = α then p.2 else p.1 ⟨β.1, (Finset.mem_insert.mp β.2).resolve_left h⟩
        invFun := fun f ↦
          (fun β ↦ f ⟨β.1, Finset.mem_insert_of_mem β.2⟩, f ⟨α, Finset.mem_insert_self α T⟩)
        left_inv := fun p ↦ Prod.ext
          (funext fun β ↦ by simp [show β.1 ≠ α from fun h ↦ hαT (h ▸ β.2)]) (by simp)
        right_inv := fun f ↦ funext fun β ↦ by
          by_cases h : β.1 = α <;> simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
        map_add' := fun _ _ ↦ funext fun β ↦ by by_cases h : β.1 = α <;> simp [h] }
    exact ⟨isoCoh.trans (eUnion.trans ((ihE.prodCongr eα).trans ePi))⟩

private def cohomPointZeroAddEquiv (X : TopCat.{0}) [Unique X] :
    ↑(X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) ≃+ ℤ :=
  (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) X
    ).toLinearEquiv.toAddEquiv.trans
    { toFun := fun f ↦ f.hom 1, invFun := fun k ↦ ModuleCat.ofHom (k • LinearMap.id),
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ by simp }

private theorem cohomZeroDiscreteFinsetAddEquiv (α : Type) [Fintype α] [TopologicalSpace α]
    [DiscreteTopology α] :
    Nonempty (↑((TopCat.of ↥(⋃ i ∈ (Finset.univ : Finset α),
      ({i} : Set α))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) ≃+
      (α → ℤ)) := by
  let R := ModuleCat.of ℤ ℤ
  let strata : α → Set (TopCat.of α) := fun i ↦ {i}
  obtain ⟨e⟩ := singularCohomology_biUnion_addEquiv_pi strata R ℤ R ℤ 0 Finset.univ
    (fun a _ ↦ by
      have : Unique (TopCat.of ↥(strata a)) := ⟨⟨⟨a, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
      exact ⟨cohomPointZeroAddEquiv _⟩)
    (fun T _ a _ haT ↦ by
      have hdisj : (⋃ b ∈ T, strata b) ∩ strata a = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
          Set.mem_empty_iff_false, iff_false, not_and, strata]
        rintro ⟨b, hbT, rfl⟩ rfl; exact haT hbT
      have : IsEmpty (TopCat.of ↥((⋃ b ∈ T, strata b) ∩ strata a)) := by rw [hdisj]; infer_instance
      have hSub : Subsingleton
          ↑((TopCat.of ↥((⋃ b ∈ T, strata b) ∩ strata a)).singularCohomology R ℤ R 0) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (TauCeti.isZero_singularCohomology_of_isEmpty R ℤ R _ 0)
      exact ⟨mayerVietorisExact_of_isOpen (isOpen_discrete _) (isOpen_discrete _) R ℤ R 0,
        fun h0 ↦ absurd rfl h0, hSub⟩)
  let eFin : (↥(Finset.univ : Finset α) → ℤ) ≃+ (α → ℤ) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩, invFun := fun f i ↦ f i.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨e.trans eFin⟩

/-- Positive non-vacuity check: `MayerVietorisExact` and `singularCohomology_biUnion_addEquiv_pi`
recover `H⁰(Fin 3; ℤ) ≃+ (Fin 3 → ℤ)`. -/
example :
    Nontrivial (Fin 3) ∧
      Nonempty (↑((TopCat.of ↥(⋃ i ∈ (Finset.univ : Finset (Fin 3)),
        ({i} : Set (Fin 3)))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) ≃+
        (Fin 3 → ℤ)) :=
  ⟨inferInstance, cohomZeroDiscreteFinsetAddEquiv (Fin 3)⟩

/-- Negative sharpness check: on discrete `Bool` with `A = Set.univ` and `B = {true}` in degree
`0`, `MayerVietorisExact` holds, `H⁰(A ∩ B; ℤ)` is nontrivial, and `H⁰(A ∪ B; ℤ)` is not
isomorphic to `H⁰(A; ℤ) × H⁰(B; ℤ)`. -/
example :
    Nontrivial Bool ∧
      MayerVietorisExact (X := TopCat.of Bool) Set.univ ({true} : Set Bool)
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ∧
      Nontrivial ↑((TopCat.of ↥((Set.univ : Set Bool) ∩ {true})).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) ∧
      IsEmpty (↑((TopCat.of ↥((Set.univ : Set Bool) ∪ {true})).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) ≃+
        ↑((TopCat.of ↥(Set.univ : Set Bool)).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) ×
          ↑((TopCat.of ↥({true} : Set Bool)).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0)) := by
  let R := ModuleCat.of ℤ ℤ
  have hMV := mayerVietorisExact_of_isOpen (X := TopCat.of Bool)
    (A := Set.univ) (B := ({true} : Set Bool)) (isOpen_discrete _) (isOpen_discrete _) R ℤ R 0
  have : Unique (TopCat.of ↥((Set.univ : Set Bool) ∩ {true})) :=
    ⟨⟨⟨true, trivial, rfl⟩⟩, fun x ↦ Subtype.ext x.2.2⟩
  let eInter := cohomPointZeroAddEquiv (TopCat.of ↥((Set.univ : Set Bool) ∩ {true}))
  have hNInter : Nontrivial ↑((TopCat.of ↥((Set.univ : Set Bool) ∩ {true})).singularCohomology
      R ℤ R 0) := ⟨⟨eInter.symm 0, eInter.symm 1, fun h ↦ zero_ne_one (eInter.symm.injective h)⟩⟩
  have huniv : (⋃ b ∈ (Finset.univ : Finset Bool), ({b} : Set Bool)) = Set.univ := by ext x; simp
  obtain ⟨eDisc⟩ := cohomZeroDiscreteFinsetAddEquiv Bool
  let eBool := (cohomHomeoAddEquiv R ℤ R 0 (Homeomorph.setCongr huniv)).symm.trans eDisc
  let eUnion := cohomHomeoAddEquiv R ℤ R 0
    (Homeomorph.setCongr (Set.univ_union ({true} : Set Bool)))
  have : Unique (TopCat.of ↥({true} : Set Bool)) := ⟨⟨⟨true, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  let eB := cohomPointZeroAddEquiv (TopCat.of ↥({true} : Set Bool))
  refine ⟨inferInstance, hMV, hNInter, ⟨fun e ↦ ?_⟩⟩
  let eComp : (Bool → ℤ) ≃+ (Bool → ℤ) × ℤ :=
    eBool.symm.trans (eUnion.symm.trans (e.trans (eBool.prodCongr eB)))
  let mkHom (r : (Bool → ZMod 2) × ZMod 2) : ((Bool → ℤ) × ℤ) →+ ZMod 2 :=
    { toFun := fun v ↦ v.1 false • r.1 false + v.1 true • r.1 true + v.2 • r.2
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Pi.add_apply, add_smul, Prod.snd_add]; abel }
  let liftHom : ((Bool → ZMod 2) × ZMod 2) → (Bool → ZMod 2) :=
    fun p b ↦ mkHom p (eComp (Pi.single b 1))
  have hinj : Function.Injective liftHom := fun p q hpq ↦ by
    have hcomp : (mkHom p).comp eComp.toAddMonoidHom = (mkHom q).comp eComp.toAddMonoidHom :=
      AddMonoidHom.ext fun w ↦ by
        have hw : w = w false • Pi.single false 1 + w true • Pi.single true 1 := by
          ext b; cases b <;> simp
        rw [hw, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
        exact congrArg₂ (· + ·) (congrArg (w false • ·) (congrFun hpq false))
          (congrArg (w true • ·) (congrFun hpq true))
    have hmk : mkHom p = mkHom q := AddMonoidHom.ext fun v ↦ by
      simpa using DFunLike.congr_fun hcomp (eComp.symm v)
    refine Prod.ext (funext fun b ↦ ?_) (by simpa [mkHom] using DFunLike.congr_fun hmk (0, 1))
    have hb := DFunLike.congr_fun hmk (Pi.single b 1, 0); cases b <;> simpa [mkHom] using hb
  have hle := Fintype.card_le_of_injective liftHom hinj
  have h3 : Fintype.card (Bool → ZMod 2) = 4 := by decide
  have h4 : Fintype.card ((Bool → ZMod 2) × ZMod 2) = 8 := by decide
  omega

end MayerVietorisSplitting

/-! ### 3. Disk-Boundary Vanishing, Forward Compression Vanishing, and Kronecker Independence -/

section DiskBoundaryVanishing

/-- Unconditional vanishing of the boundary sphere `S^d = TopCat.diskBoundary (d + 1)` that bounds
a continuous `(d + 1)`-disk `Φ : D^{d+1} ⟶ X` in `H_d(X, B; R)` (`1 ≤ d`). -/
theorem diskBoundary_singularHomologyMap_eq_zero_of_extension {d : ℕ} (hd : 1 ≤ d)
    {X : TopCat.{w}} (B : Set X) (Φ : TopCat.disk.{w} (d + 1) ⟶ X)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) :
    let φ := TopCat.diskBoundaryInclusion (d + 1) ≫ Φ
    (TauCeti.diskBoundaryFundamentalClass R (φ ⁻¹' B) ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B := φ ⁻¹' B) (B' := B) φ (Set.mapsTo_preimage _ _)) R d) = 0 := by
  intro φ; dsimp only [φ]
  rw [TauCeti.diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap]
  have hzero : IsZero (((_root_.AlgebraicTopology.singularHomologyFunctor C d).obj R).obj
      (TopCat.disk.{w} (d + 1))) :=
    @TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ _ _ _ _ R
      (TopCat.disk.{w} (d + 1)) (TauCeti.TopCat.contractibleSpace_disk (d + 1)) d (by omega)
  have hmap0 : SSet.homologyMap (TopCat.toSSet.map (TopCat.diskBoundaryInclusion (d + 1))) R d =
      0 := hzero.eq_of_tgt _ _
  have hcomp0 :
      SSet.homologyMap (TopCat.toSSet.map (TopCat.diskBoundaryInclusion (d + 1) ≫ Φ)) R d = 0 := by
    rw [TopCat.toSSet.map_comp, SSet.homologyMap_comp, hmap0, zero_comp]
  have h0 :
      (0 : (TopCat.toSSet.obj (TopCat.diskBoundary (d + 1))).homology R d ⟶
        (TopCat.toSSet.obj X).homology R d) ≫ (TopPair.ofSubset B).singularHomologyπ R d = 0 :=
    zero_comp
  refine (congrArg (fun f ↦
    (TauCeti.reducedSingularHomologyTopCatSphereIso R d).inv ≫
      (TauCeti.reducedSingularHomologyι R d).app (TopCat.diskBoundary (d + 1)) ≫
        f ≫ (TopPair.ofSubset B).singularHomologyπ R d) hcomp0).trans ?_
  refine (congrArg (fun g ↦
    (TauCeti.reducedSingularHomologyTopCatSphereIso R d).inv ≫
      (TauCeti.reducedSingularHomologyι R d).app (TopCat.diskBoundary (d + 1)) ≫ g) h0).trans ?_
  exact (congrArg ((TauCeti.reducedSingularHomologyTopCatSphereIso R d).inv ≫ ·) comp_zero).trans
    comp_zero

/-- Relative `ULift.{w} ℤ`-homology class pushed forward from a disk-pair map
`φ : TauCeti.diskBoundaryPair.{w} d ⟶ P`. -/
@[expose]
def relHomologyClassOfDiskMap {d : ℕ} {P : TopPair.{w}}
    (φ : TauCeti.diskBoundaryPair.{w} d ⟶ P) :
    ↑(P.singularHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d :
      ModuleCat (ULift.{w} ℤ)) :=
  TopPair.singularHomologyMap φ (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d
    ((TauCeti.singularHomologyDiskBoundaryPairIso
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d).inv (1 : ULift.{w} ℤ))

/-- Functoriality of `relHomologyClassOfDiskMap` under composition of pair morphisms. -/
@[simp]
theorem relHomologyClassOfDiskMap_comp {d : ℕ} {P Q : TopPair.{w}}
    (φ : TauCeti.diskBoundaryPair.{w} d ⟶ P) (ψ : P ⟶ Q) :
    relHomologyClassOfDiskMap (φ ≫ ψ) =
      TopPair.singularHomologyMap ψ (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d
        (relHomologyClassOfDiskMap φ) := by
  unfold relHomologyClassOfDiskMap
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]

/-- Vanishing of the sum of pushed-forward disk-pair classes in `H_d(X, U; ULift.{w} ℤ)` whenever
their sum equals `[S^d] ∈ H_d(S^d, φ⁻¹(U); ULift.{w} ℤ)` and `φ = ∂Φ` extends across a
`(d + 1)`-disk `Φ : D^{d+1} ⟶ X` (`1 ≤ d`). -/
theorem sum_relHomologyClassOfDiskMap_eq_zero_of_disk_extension {X : TopCat.{w}} (U : Set X)
    {d : ℕ} (hd : 1 ≤ d) (Φ : TopCat.disk.{w} (d + 1) ⟶ X) {ι : Type*} [Fintype ι]
    (m : ι → (TauCeti.diskBoundaryPair.{w} d ⟶
      TopPair.ofSubset ((TopCat.diskBoundaryInclusion (d + 1) ≫ Φ) ⁻¹' U)))
    (hsum : (TauCeti.diskBoundaryFundamentalClass (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))
        ((TopCat.diskBoundaryInclusion (d + 1) ≫ Φ) ⁻¹' U :
          Set (TopCat.diskBoundary.{w} (d + 1)))).hom (1 : ULift.{w} ℤ) =
      ∑ i : ι, relHomologyClassOfDiskMap (m i)) :
    let φ := TopCat.diskBoundaryInclusion (d + 1) ≫ Φ
    let j : TopPair.ofSubset (φ ⁻¹' U) ⟶ TopPair.ofSubset U :=
      TopPair.ofSubsetMap φ (Set.mapsTo_preimage _ _)
    ∑ i : ι, relHomologyClassOfDiskMap (m i ≫ j) = 0 := by
  intro φ j
  let R := ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)
  have hzero := congrArg (fun f ↦ f.hom (1 : ULift.{w} ℤ))
    (diskBoundary_singularHomologyMap_eq_zero_of_extension hd U Φ R)
  rw [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hzero
  have hsum_push := congrArg (TopPair.singularHomologyMap j R d) hsum
  rw [hzero, map_sum] at hsum_push
  simpa only [relHomologyClassOfDiskMap_comp] using hsum_push.symm

/-- Lifting `sum_relHomologyClassOfDiskMap_eq_zero_of_disk_extension` to `π_d(X, A, b)` via the
canonical relative Hurewicz isomorphism `relHurewiczAddEquivOfHomotopyEquivSubset` and subspace
homotopy-equivalence transfer (`2 ≤ d`). -/
theorem sum_lift_relHomologyClassOfDiskMap_eq_zero_of_disk_extension
    {X : TopCat.{w}} {A U : Set X} (hAU : A ⊆ U) (e : A ≃ₕ U)
    (he : e.toFun = ContinuousMap.inclusion hAU) {d : ℕ} (hd : 2 ≤ d) [SimplyConnectedSpace U]
    (hjoinU : ∀ x : X, ∃ u ∈ U, Joined x u) (b : A)
    (hsubU : ∀ k : ℕ, k < d - 1 →
      Subsingleton (TauCeti.RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset U, ⟨b.1, hAU b.2⟩⟩))
    (Φ : TopCat.disk.{w} (d + 1) ⟶ X) {ι : Type*} [Fintype ι]
    (m : ι → (TauCeti.diskBoundaryPair.{w} d ⟶
      TopPair.ofSubset ((TopCat.diskBoundaryInclusion (d + 1) ≫ Φ) ⁻¹' U)))
    (hsum : (TauCeti.diskBoundaryFundamentalClass (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))
        ((TopCat.diskBoundaryInclusion (d + 1) ≫ Φ) ⁻¹' U :
          Set (TopCat.diskBoundary.{w} (d + 1)))).hom (1 : ULift.{w} ℤ) =
      ∑ i : ι, relHomologyClassOfDiskMap (m i)) :
    let φ := TopCat.diskBoundaryInclusion (d + 1) ≫ Φ
    let j : TopPair.ofSubset (φ ⁻¹' U) ⟶ TopPair.ofSubset U :=
      TopPair.ofSubsetMap φ (Set.mapsTo_preimage _ _)
    let hIso := isIso_singularHomologyMap_of_homotopyEquiv_subset hAU e he
      (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d
    let eHom := (@asIso _ _ _ _ _ hIso).toLinearEquiv.toAddEquiv
    let eHur := relHurewiczAddEquivOfHomotopyEquivSubset hAU e he d hd hjoinU b hsubU
    let liftClass : ↑((TopPair.ofSubset U).singularHomology
          (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) d : ModuleCat (ULift.{w} ℤ)) →+
        Additive (TauCeti.RelHomotopyGroup (Fin (d - 2 + 1)) ⟨TopPair.ofSubset A, b⟩) :=
      eHur.symm.toAddMonoidHom.comp eHom.symm.toAddMonoidHom
    liftClass (∑ i : ι, relHomologyClassOfDiskMap (m i ≫ j)) = 0 ∧
      ∀ l : List ι, l.Nodup → (∀ i : ι, i ∈ l) →
        (l.map fun i ↦ liftClass (relHomologyClassOfDiskMap (m i ≫ j))).sum = 0 := by
  intro φ j hIso eHom eHur liftClass
  have hsum0 := sum_relHomologyClassOfDiskMap_eq_zero_of_disk_extension U (by omega) Φ m hsum
  refine ⟨by rw [hsum0, map_zero], fun l hnod hmem ↦ ?_⟩
  have hmap (l' : List ι) : (l'.map fun i ↦ liftClass (relHomologyClassOfDiskMap (m i ≫ j))).sum =
      liftClass (l'.map fun i ↦ relHomologyClassOfDiskMap (m i ≫ j)).sum := by
    induction l' with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, map_add, ih]
  have hlist : (l.map fun i ↦ relHomologyClassOfDiskMap (m i ≫ j)).sum =
      ∑ i : ι, relHomologyClassOfDiskMap (m i ≫ j) := by
    classical rw [← List.sum_toFinset _ hnod]; congr 1; ext i; simp [hmem i]
  rw [hmap l, hlist, hsum0, map_zero]

end DiskBoundaryVanishing

section ForwardVanishingAndKronecker

/-- **Unconditional forward vanishing for subspace compression**: for any `M, X`, `A ⊆ X`,
`w ∈ H^q(X, A; R, N)`, and homotopic maps `f, f' : C(M, X)` with `Set.range f' ⊆ A`, the
pullback `f^* (π_{X,A}^* w)` vanishes in `H^q(M; R, N)`. -/
theorem singularCohomologyMap_singularCohomologyπ_eq_zero_of_homotopic_range_subset
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (N : C)
    {M X : TopCat.{w}} {A : Set X} {q : ℕ}
    (w : (TopPair.ofSubset A).singularCohomology R k N q)
    {f f' : C(M, X)} (hf : f.Homotopic f') (hr : Set.range f' ⊆ A) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := N) (TopCat.ofHom f) q
      ((TopPair.ofSubset A).singularCohomologyπ R k N q w) = 0 := by
  obtain ⟨H⟩ := hf
  have hH : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom f') :=
    { toFun := fun p ↦ H (p.1, p.2), continuous_toFun := H.continuous,
      map_zero_left := fun x ↦ H.map_zero_left x, map_one_left := fun x ↦ H.map_one_left x }
  rw [hH.congr_singularCohomologyMap R k N q]
  have hMaps : MapsTo (TopCat.ofHom f') Set.univ A := fun x _ ↦ hr ⟨x, rfl⟩
  have hnat := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := N)
    (TopPair.ofSubsetMap (TopCat.ofHom f') hMaps) q
  rw [TopPair.ofSubsetMap_fst (TopCat.ofHom f') hMaps] at hnat
  have hEq := ConcreteCategory.congr_hom hnat w
  simp only [ConcreteCategory.comp_apply] at hEq
  exact hEq.trans (by rw [TopPair.singularCohomologyπ_ofSubset_univ]; rfl)

/-- **Kronecker-dual `k`-linear independence**: if `u : ι → H^d(P; R, M)` and `μ : ι → H_d(P; R)`
satisfy `⟨u i, μ j⟩ = if i = j then e else 0` for an element `e : M` with trivial annihilator in
`k`, then `u` is `k`-linearly independent in `H^d(P; R, M)`. -/
theorem linearIndependent_of_singularKronecker_eq_ite {k : Type*} [CommRing k] {P : TopPair.{w}}
    {d : ℕ} {ι : Type*} [DecidableEq ι] {R M : ModuleCat.{w} k} {e : ↑M}
    (he : ∀ c : k, c • e = 0 → c = 0)
    (u : ι → ↑(P.singularCohomology R k M d : ModuleCat.{w} k))
    (μ : ι → ↑(P.singularHomology (C := ModuleCat.{w} k) R d : ModuleCat.{w} k))
    (hdual : ∀ i j : ι,
      (P.singularKronecker k d (u i)).hom (μ j) = if i = j then e else 0) :
    LinearIndependent k u := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let ev : ↑(P.singularCohomology R k M d : ModuleCat.{w} k) →ₗ[k] ↑M :=
    { toFun := fun w ↦ (P.singularKronecker (R := R) (M := M) k d w).hom (μ j)
      map_add' := fun x y ↦ by rw [map_add, ModuleCat.hom_add, LinearMap.add_apply]
      map_smul' := fun c x ↦ by
        rw [LinearMap.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have h0 : ev (∑ i ∈ s, g i • u i) = 0 := by rw [hg, map_zero]
  rw [map_sum] at h0
  have hterm (i : ι) : ev (g i • u i) = g i • (if i = j then e else 0) := by
    rw [ev.map_smul]; exact congrArg (g i • ·) (hdual i j)
  have h0' : (∑ i ∈ s, g i • (if i = j then e else 0)) = 0 := by
    rwa [← Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hsum : (∑ i ∈ s, g i • (if i = j then e else 0)) = g j • e := by
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd hj h)).trans ?_
    · simp [hij]
    · simp
  rw [hsum] at h0'
  exact he (g j) h0'

/-- Specialization of `linearIndependent_of_singularKronecker_eq_ite` to integral `ULift ℤ`
coefficients. -/
theorem linearIndependent_of_singularKronecker_ulift_eq_ite {P : TopPair.{w}} {d : ℕ} {ι : Type*}
    [DecidableEq ι]
    (u : ι → ↑(P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) d : ModuleCat.{w} ℤ))
    (μ : ι → ↑(P.singularHomology (C := ModuleCat.{w} ℤ)
      (ModuleCat.of ℤ (ULift.{w} ℤ)) d : ModuleCat.{w} ℤ))
    (hdual : ∀ i j : ι,
      ((P.singularKronecker ℤ d (u i)).hom (μ j)).down = if i = j then (1 : ℤ) else 0) :
    LinearIndependent ℤ u := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let ev : ↑(P.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) d : ModuleCat.{w} ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun w ↦ ((P.singularKronecker (C := ModuleCat.{w} ℤ) ℤ d w).hom (μ j)).down
      map_add' := fun x y ↦ by rw [map_add, ModuleCat.hom_add, LinearMap.add_apply]; rfl
      map_smul' := fun c x ↦ by
        rw [LinearMap.map_smul]
        have hlin : (c • (P.singularKronecker (R := ModuleCat.of ℤ (ULift.{w} ℤ))
            (M := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ d x)) =
            zsmulAddGroupHom c (P.singularKronecker ℤ d x) :=
          Int.cast_smul_eq_zsmul ℤ c _
        have hval : (c • (P.singularKronecker (R := ModuleCat.of ℤ (ULift.{w} ℤ))
            (M := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ d x)).hom (μ j) =
            c • (P.singularKronecker (R := ModuleCat.of ℤ (ULift.{w} ℤ))
              (M := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ d x).hom (μ j) := by
          rw [hlin]
          change (c • (P.singularKronecker (R := ModuleCat.of ℤ (ULift.{w} ℤ))
            (M := ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ d x)).hom (μ j) = _
          rw [ModuleCat.hom_zsmul, ← Int.cast_smul_eq_zsmul ℤ c, Int.cast_id,
            LinearMap.smul_apply]
        exact (congrArg ULift.down hval).trans (smul_eq_mul c _) }
  have h0 := (congrArg ev hg).trans (map_zero ev)
  rw [map_sum] at h0
  have hterm (i : ι) := (ev.map_smul (g i) (u i)).trans (smul_eq_mul (g i) (ev (u i)))
  have h0' : (∑ i ∈ s, g i * (if i = j then 1 else 0)) = 0 := by
    rw [← Finset.sum_congr rfl fun i _ ↦ ?_]
    · exact h0
    · exact (hterm i).trans (congrArg (g i * ·) (hdual i j))
  have hsum : (∑ i ∈ s, g i * (if i = j then 1 else 0)) = g j := by
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd hj h)).trans ?_
    · simp [hij]
    · simp
  exact hsum.symm.trans h0'

end ForwardVanishingAndKronecker

end PaperLib.AlgebraicTopology

end
