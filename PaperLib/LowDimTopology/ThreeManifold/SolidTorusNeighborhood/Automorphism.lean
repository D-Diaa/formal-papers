module

public import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.RadialCollar
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Exterior
public import TauCeti.Topology.Circle.MatrixAction

import TauCeti.LowDimTopology.SolidTorusNeighborhood.MatrixAction

/-!
# Core Homotopy Type, Framing Symmetries, and the Meridian-Stabilizing Parabolic Group

This module develops the homotopy type, framing automorphism group, and boundary-extension theory
of the model closed solid torus `SolidTorus = D² × S¹` and solid-torus neighbourhoods
`IsSolidTorusNeighborhood f Φ`:

0. **Point-set exterior transport**: disjointness
   `IsSolidTorusNeighborhood.disjoint_knotExterior_range`, preimage functoriality
   `preimage_knotExterior_comp` under open embeddings (and any injective map), and restricted
   exterior homeomorphisms `knotExteriorHomeomorphOfHomeomorph`.
1. **Core homotopy and `π₁`**: radial strong deformation retraction `coreRetractHomotopy`,
   `homotopyEquivCircle : SolidTorus ≃ₕ Circle`, `instPathConnectedSpace`, winding isomorphism
   `fundamentalGroupMulEquiv : π₁(SolidTorus, p) ≃* Multiplicative ℤ`, core generator
   `zpowers_coreInclusion_expLoop`, and nullhomotopy `meridianBoundaryLoop_homotopic_refl`.
2. **Framing symmetries**: `rotateDiscHom`, `invCircle`, `twistHom`, injectivity of `twist` and
   `rotateDisc`, dihedral twist conjugation laws, commutation with radial scaling `scale`
   (`rotateDisc_scale`, `invCircle_scale`), and invariance of `IsSolidTorusNeighborhood`, closed
   ranges, open-torus images, and `knotExterior`.
3. **Meridian-stabilizing parabolic subgroup**: `meridianParabolic`, `±1` upper-triangular block
   form, `exists_continuousMap_boundaryInclusion_torusMap_iff` (`M 1 0 = 0`),
   `meridianParabolic_tfae`, and shear/coordinate-swap witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LowDimTopology.knotExteriorHomeomorphOfHomeomorph`
* `PaperLib.LowDimTopology.SolidTorus.coreInclusion`,
  `PaperLib.LowDimTopology.SolidTorus.sndProj`,
  `PaperLib.LowDimTopology.SolidTorus.coreRetractHomotopy`,
  `PaperLib.LowDimTopology.SolidTorus.homotopyEquivCircle`,
  `PaperLib.LowDimTopology.SolidTorus.instPathConnectedSpace`,
  `PaperLib.LowDimTopology.SolidTorus.fundamentalGroupMulEquiv`,
  `PaperLib.LowDimTopology.SolidTorus.meridianDiskHomotopy`
* `PaperLib.LowDimTopology.SolidTorus.rotateDisc`,
  `PaperLib.LowDimTopology.SolidTorus.rotateDiscHom`,
  `PaperLib.LowDimTopology.SolidTorus.invCircle`,
  `PaperLib.LowDimTopology.SolidTorus.twistHom`
* `PaperLib.LowDimTopology.SolidTorus.meridianParabolic`,
  `PaperLib.LowDimTopology.SolidTorus.meridianParabolicElement`,
  `PaperLib.LowDimTopology.SolidTorus.shearMatrix`

## Main results

* `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.disjoint_knotExterior_range`,
  `PaperLib.LowDimTopology.preimage_knotExterior_comp_of_injective`,
  `PaperLib.LowDimTopology.preimage_knotExterior_comp`,
  `PaperLib.LowDimTopology.knotExteriorHomeomorphOfHomeomorph_refl`,
  `PaperLib.LowDimTopology.knotExteriorHomeomorphOfHomeomorph_exteriorBoundaryInclusion`
* `PaperLib.LowDimTopology.SolidTorus.sndProj_comp_coreInclusion`,
  `PaperLib.LowDimTopology.SolidTorus.bijective_fundamentalGroup_map_coreInclusion`,
  `PaperLib.LowDimTopology.SolidTorus.zpowers_coreInclusion_expLoop`,
  `PaperLib.LowDimTopology.SolidTorus.meridianBoundaryLoop_homotopic_refl`,
  `PaperLib.LowDimTopology.SolidTorus.nullhomotopic_meridianBoundaryMap`
* `PaperLib.LowDimTopology.SolidTorus.rotateDisc_injective`,
  `PaperLib.LowDimTopology.SolidTorus.twist_injective`,
  `PaperLib.LowDimTopology.SolidTorus.rotateDisc_twist`,
  `PaperLib.LowDimTopology.SolidTorus.rotateDisc_scale`,
  `PaperLib.LowDimTopology.SolidTorus.conjDisc_twist`,
  `PaperLib.LowDimTopology.SolidTorus.invCircle_twist`,
  `PaperLib.LowDimTopology.SolidTorus.invCircle_scale`,
  `PaperLib.LowDimTopology.SolidTorus.conjDisc_trans_invCircle_twist`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_twist`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_rotateDisc`,
  `PaperLib.LowDimTopology.IsSolidTorusNeighborhood.comp_invCircle`,
  `PaperLib.LowDimTopology.range_comp_twist`,
  `PaperLib.LowDimTopology.range_comp_conjDisc`,
  `PaperLib.LowDimTopology.image_comp_twist_setOf_norm_lt_one`,
  `PaperLib.LowDimTopology.knotExterior_comp_twist`
* `PaperLib.LowDimTopology.SolidTorus.mem_meridianParabolic_iff_exists`,
  `PaperLib.LowDimTopology.SolidTorus.exists_continuousMap_boundaryInclusion_torusMap_iff`,
  `PaperLib.LowDimTopology.SolidTorus.meridianParabolic_tfae`,
  `PaperLib.LowDimTopology.SolidTorus.exists_homeomorph_boundaryInclusion_torusHomeomorph_iff`,
  `PaperLib.LowDimTopology.SolidTorus.not_exists_continuousMap_boundaryInclusion_swap`

## References

- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley,
  CA, 1976, ISBN `0-914098-16-0`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002,
  ISBN `0-521-79540-0`.

## Tags

solid torus, fundamental group, framing twist, meridian parabolic, Dehn surgery
-/

public section

noncomputable section

open Metric Set Function Topology
open scoped ComplexConjugate ContinuousMap Matrix unitInterval

namespace PaperLib.LowDimTopology

open TauCeti

/-! ### 0. Point-set exterior transport and disjointness -/

section PointSetExterior

/-- The knot exterior `knotExterior (Φ := Φ)` is disjoint from the core circle image `range f`. -/
theorem IsSolidTorusNeighborhood.disjoint_knotExterior_range {X : Type*} [TopologicalSpace X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ) :
    Disjoint (knotExterior (Φ := Φ)) (range f) :=
  Set.disjoint_left.mpr fun _ hx hxf ↦ (mem_knotExterior.mp hx) (h.range_subset_image hxf)

/-- For any injective map `e : X → Y` and `Φ : SolidTorus → X`, the preimage under `e` of
`knotExterior (Φ := e ∘ Φ)` equals `knotExterior (Φ := Φ)`. -/
theorem preimage_knotExterior_comp_of_injective {X Y : Type*} (Φ : SolidTorus → X)
    {e : X → Y} (he : Injective e) :
    e ⁻¹' knotExterior (Φ := e ∘ Φ) = knotExterior (Φ := Φ) := by
  ext x
  simp only [mem_preimage, mem_knotExterior, image_comp, he.mem_set_image]

/-- For an open topological embedding `e : X → Y`, the preimage under `e` of
`knotExterior (Φ := e ∘ Φ)` equals `knotExterior (Φ := Φ)`. -/
theorem preimage_knotExterior_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : SolidTorus → X) {e : X → Y} (he : IsOpenEmbedding e) :
    e ⁻¹' knotExterior (Φ := e ∘ Φ) = knotExterior (Φ := Φ) :=
  preimage_knotExterior_comp_of_injective Φ he.injective

/-- A homeomorphism `e : X ≃ₜ Y` restricts to a homeomorphism
`knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := e ∘ Φ)`. -/
def knotExteriorHomeomorphOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : SolidTorus → X) (e : X ≃ₜ Y) :
    knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := e ∘ Φ) :=
  e.subtype fun x ↦ by
    have hx : x ∈ knotExterior (Φ := Φ) ↔ x ∈ e ⁻¹' knotExterior (Φ := e ∘ Φ) := by
      rw [preimage_knotExterior_comp_of_injective Φ e.injective]
    exact hx

/-- The ambient value of `knotExteriorHomeomorphOfHomeomorph Φ e x` is `e x`. -/
@[simp, grind =]
theorem coe_knotExteriorHomeomorphOfHomeomorph_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (Φ : SolidTorus → X) (e : X ≃ₜ Y)
    (x : knotExterior (Φ := Φ)) :
    (knotExteriorHomeomorphOfHomeomorph Φ e x : Y) = e x := (rfl)

/-- The ambient value of `(knotExteriorHomeomorphOfHomeomorph Φ e).symm y` is `e.symm y`. -/
@[simp, grind =]
theorem coe_knotExteriorHomeomorphOfHomeomorph_symm_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (Φ : SolidTorus → X) (e : X ≃ₜ Y)
    (y : knotExterior (Φ := e ∘ Φ)) :
    ((knotExteriorHomeomorphOfHomeomorph Φ e).symm y : X) = e.symm y := (rfl)

/-- Restricting the identity homeomorphism `Homeomorph.refl X` to `knotExterior (Φ := Φ)`
yields the identity homeomorphism on `knotExterior (Φ := Φ)`. -/
@[simp]
theorem knotExteriorHomeomorphOfHomeomorph_refl {X : Type*} [TopologicalSpace X]
    (Φ : SolidTorus → X) :
    knotExteriorHomeomorphOfHomeomorph Φ (Homeomorph.refl X) =
      Homeomorph.refl (knotExterior (Φ := Φ)) := by
  ext1 x; rfl

/-- `knotExteriorHomeomorphOfHomeomorph Φ e` intertwines the boundary torus inclusions of `h`
and `h.comp e.isOpenEmbedding`. -/
@[simp]
theorem knotExteriorHomeomorphOfHomeomorph_exteriorBoundaryInclusion
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : Circle → X}
    {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ) (e : X ≃ₜ Y)
    (q : Circle × Circle) :
    knotExteriorHomeomorphOfHomeomorph Φ e (h.exteriorBoundaryInclusion q) =
      (h.comp e.isOpenEmbedding).exteriorBoundaryInclusion q := by
  apply Subtype.ext
  rw [coe_knotExteriorHomeomorphOfHomeomorph_apply, h.coe_exteriorBoundaryInclusion_apply,
    (h.comp e.isOpenEmbedding).coe_exteriorBoundaryInclusion_apply]
  rfl

end PointSetExterior

/-! ### 1. Core homotopy equivalence, fundamental group, and meridional nullhomotopy -/

namespace SolidTorus

open TauCeti.SolidTorus

/-- The core circle inclusion `z ↦ (0, z)` of `Circle` into `SolidTorus = D² × S¹`. -/
@[expose] def coreInclusion : C(Circle, SolidTorus) :=
  ⟨fun z ↦ (0, z), continuous_const.prodMk continuous_id⟩

/-- Evaluation of `coreInclusion` at `z : Circle` is `(0, z)`. -/
@[simp, grind =] theorem coreInclusion_apply (z : Circle) : coreInclusion z = (0, z) := (rfl)

/-- The core inclusion `Circle → SolidTorus` is a topological embedding. -/
theorem isEmbedding_coreInclusion : IsEmbedding coreInclusion :=
  IsEmbedding.of_comp coreInclusion.continuous continuous_snd IsEmbedding.id

/-- The core inclusion `Circle → SolidTorus` is a closed topological embedding. -/
theorem isClosedEmbedding_coreInclusion : IsClosedEmbedding coreInclusion :=
  coreInclusion.continuous.isClosedEmbedding isEmbedding_coreInclusion.injective

/-- The range of `coreInclusion` is the core circle `{p : SolidTorus | (p.1 : ℂ) = 0}`. -/
theorem range_coreInclusion : range coreInclusion = {p : SolidTorus | (p.1 : ℂ) = 0} := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨p.2, Prod.ext (Subtype.ext (by simpa using hp.symm)) rfl⟩⟩
  rintro ⟨z, rfl⟩; simp

/-- The longitudinal projection `(w, z) ↦ z` from `SolidTorus = D² × S¹` onto `Circle`. -/
@[expose] def sndProj : C(SolidTorus, Circle) := ⟨Prod.snd, continuous_snd⟩

/-- Evaluation of `sndProj` at `p : SolidTorus` is `p.2`. -/
@[simp, grind =] theorem sndProj_apply (p : SolidTorus) : sndProj p = p.2 := (rfl)

/-- Composing longitudinal projection with core inclusion is the identity on `Circle`. -/
@[simp, grind =]
theorem sndProj_comp_coreInclusion : sndProj.comp coreInclusion = ContinuousMap.id Circle := (rfl)

/-- The radial strong deformation retraction `(s, (w, z)) ↦ ((1 - s) • w, z)` from the identity on
`SolidTorus` onto `coreInclusion.comp sndProj`, fixing `range coreInclusion` pointwise at every
`s ∈ unitInterval`. -/
def coreRetractHomotopy :
    ContinuousMap.HomotopyRel (ContinuousMap.id SolidTorus)
      (coreInclusion.comp sndProj) (range coreInclusion) where
  toFun q :=
    (⟨(1 - (q.1 : ℝ)) • (q.2.1 : ℂ),
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) q.2.1.2
        ⟨sub_nonneg.mpr q.1.2.2, sub_le_self 1 q.1.2.1⟩⟩, q.2.2)
  continuous_toFun :=
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_snd))
  map_zero_left p := Prod.ext (Subtype.ext (by simp)) rfl
  map_one_left p := Prod.ext (Subtype.ext (by simp)) rfl
  prop' := by rintro s _ ⟨z, rfl⟩; exact Prod.ext (Subtype.ext (by simp)) rfl

/-- Explicit point-level formula for `coreRetractHomotopy`. -/
theorem coreRetractHomotopy_def (s : I) (p : SolidTorus) :
    coreRetractHomotopy (s, p) =
      (⟨(1 - (s : ℝ)) • (p.1 : ℂ),
        (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) p.1.2
          ⟨sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩⟩, p.2) := (rfl)

/-- The complex meridian coordinate of `coreRetractHomotopy (s, p)` is `(1 - s) • (p.1 : ℂ)`. -/
@[simp, grind =] theorem coe_coreRetractHomotopy_fst (s : I) (p : SolidTorus) :
    ((coreRetractHomotopy (s, p)).1 : ℂ) = (1 - (s : ℝ)) • (p.1 : ℂ) := (rfl)

/-- `coreRetractHomotopy` leaves the longitudinal `Circle` coordinate unchanged. -/
@[simp, grind =] theorem coreRetractHomotopy_snd (s : I) (p : SolidTorus) :
    (coreRetractHomotopy (s, p)).2 = p.2 := (rfl)

/-- `coreRetractHomotopy` fixes every core point `(0, z)` for all `s ∈ unitInterval`. -/
@[simp, grind =] theorem coreRetractHomotopy_zero_pt (s : I) (z : Circle) :
    coreRetractHomotopy (s, (0, z)) = (0, z) := Prod.ext (Subtype.ext (by simp)) rfl

/-- The longitudinal projection `sndProj` and core inclusion `coreInclusion` form mutually inverse
homotopy equivalences between `SolidTorus` and `Circle`. -/
@[expose] def homotopyEquivCircle : SolidTorus ≃ₕ Circle where
  toFun := sndProj
  invFun := coreInclusion
  left_inv := ⟨coreRetractHomotopy.toHomotopy.symm⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)⟩

/-- Explicit structure definition of `homotopyEquivCircle`. -/
theorem homotopyEquivCircle_def :
    homotopyEquivCircle =
      { toFun := sndProj, invFun := coreInclusion,
        left_inv := ⟨coreRetractHomotopy.toHomotopy.symm⟩,
        right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)⟩ } := (rfl)

/-- Evaluation of `homotopyEquivCircle` at `p : SolidTorus` is `p.2`. -/
@[simp, grind =] theorem homotopyEquivCircle_apply (p : SolidTorus) : homotopyEquivCircle p = p.2 :=
  (rfl)

/-- The forward continuous map of `homotopyEquivCircle` is `sndProj`. -/
theorem homotopyEquivCircle_toFun : homotopyEquivCircle.toFun = sndProj := (rfl)

/-- Evaluation of `homotopyEquivCircle.symm` at `z : Circle` is `(0, z)`. -/
@[simp, grind =] theorem homotopyEquivCircle_symm_apply (z : Circle) :
    homotopyEquivCircle.symm z = (0, z) := (rfl)

/-- The inverse continuous map of `homotopyEquivCircle` is `coreInclusion`. -/
theorem homotopyEquivCircle_invFun : homotopyEquivCircle.invFun = coreInclusion :=
  (rfl)

/-- The model closed solid torus `D² × S¹` is path-connected. -/
scoped instance instPathConnectedSpace : PathConnectedSpace SolidTorus :=
  homotopyEquivCircle.symm.pathConnectedSpace

/-- The canonical group isomorphism `π₁(SolidTorus, p) ≃* Multiplicative ℤ` induced by the
longitudinal homotopy equivalence `sndProj : SolidTorus → Circle` followed by the winding-number
isomorphism `Circle.fundamentalGroupMulEquiv p.2`. -/
def fundamentalGroupMulEquiv (p : SolidTorus) :
    _root_.FundamentalGroup SolidTorus p ≃* Multiplicative ℤ :=
  (homotopyEquivCircle.fundamentalGroupMulEquiv p).trans (Circle.fundamentalGroupMulEquiv p.2)

/-- Explicit composition definition of `fundamentalGroupMulEquiv`. -/
theorem fundamentalGroupMulEquiv_def (p : SolidTorus) :
    fundamentalGroupMulEquiv p =
      (homotopyEquivCircle.fundamentalGroupMulEquiv p).trans
        (Circle.fundamentalGroupMulEquiv p.2) := (rfl)

/-- The homomorphism `(π₂)_* : π₁(SolidTorus, p) →* π₁(Circle, p.2)` induced by longitudinal
projection is bijective at every basepoint `p`. -/
theorem bijective_fundamentalGroup_map_sndProj (p : SolidTorus) :
    Function.Bijective (_root_.FundamentalGroup.map sndProj p) :=
  homotopyEquivCircle.fundamentalGroup_map_bijective p

/-- Under `fundamentalGroupMulEquiv`, every loop class maps via `(π₂)_*` followed by
`Circle.fundamentalGroupMulEquiv`. -/
theorem fundamentalGroupMulEquiv_apply (p : SolidTorus)
    (γ : _root_.FundamentalGroup SolidTorus p) :
    fundamentalGroupMulEquiv p γ =
      Circle.fundamentalGroupMulEquiv (sndProj p) (_root_.FundamentalGroup.map sndProj p γ) := by
  have h₁ : homotopyEquivCircle.fundamentalGroupMulEquiv p γ =
      _root_.FundamentalGroup.map sndProj p γ := by
    refine (ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_apply homotopyEquivCircle p
      γ).trans ?_
    change HomotopyGroup.pi1EquivFundamentalGroup
      (HomotopyGroup.map sndProj rfl (HomotopyGroup.pi1EquivFundamentalGroup.symm γ)) =
        _root_.FundamentalGroup.map sndProj p γ
    rw [HomotopyGroup.pi1EquivFundamentalGroup_map, Equiv.apply_symm_apply,
      _root_.FundamentalGroup.mapOfEq_rfl]
  exact congrArg (Circle.fundamentalGroupMulEquiv (sndProj p)) h₁

/-- On path classes, `fundamentalGroupMulEquiv` computes the winding degree of the projected loop
in `Circle`. -/
theorem fundamentalGroupMulEquiv_fromPath {p : SolidTorus} (γ : Path p p) :
    fundamentalGroupMulEquiv p
      (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (Circle.degree (γ.map sndProj.continuous)) := by
  rw [fundamentalGroupMulEquiv_apply, FundamentalGroup.map_fromPath,
    Circle.fundamentalGroupMulEquiv_fromPath]

/-- On `π₁(Circle, z₀)`, composing `(π₂)_*` with `(ι₀)_*` is the identity homomorphism. -/
@[simp, grind =] theorem fundamentalGroup_map_sndProj_comp_coreInclusion (z₀ : Circle) :
    (_root_.FundamentalGroup.map sndProj (coreInclusion z₀)).comp
      (_root_.FundamentalGroup.map coreInclusion z₀) =
      MonoidHom.id (_root_.FundamentalGroup Circle z₀) :=
  (_root_.FundamentalGroup.map_comp sndProj coreInclusion z₀).symm.trans
    (_root_.FundamentalGroup.map_id z₀)

/-- On `π₁(SolidTorus, coreInclusion z₀)`, composing `(ι₀)_*` with `(π₂)_*` is the identity
homomorphism. -/
@[simp, grind =] theorem fundamentalGroup_map_coreInclusion_comp_sndProj (z₀ : Circle) :
    (_root_.FundamentalGroup.map coreInclusion z₀).comp
      (_root_.FundamentalGroup.map sndProj (coreInclusion z₀)) =
      MonoidHom.id (_root_.FundamentalGroup SolidTorus (coreInclusion z₀)) :=
  MonoidHom.ext fun γ ↦ (bijective_fundamentalGroup_map_sndProj (coreInclusion z₀)).injective <|
    DFunLike.congr_fun (fundamentalGroup_map_sndProj_comp_coreInclusion z₀)
      (_root_.FundamentalGroup.map sndProj (coreInclusion z₀) γ)

/-- At any core basepoint `coreInclusion z₀ = (0, z₀)`, the induced homomorphism
`(ι₀)_* : π₁(Circle, z₀) →* π₁(SolidTorus, coreInclusion z₀)` is bijective and two-sided inverse to
`(π₂)_*`. -/
theorem bijective_fundamentalGroup_map_coreInclusion (z₀ : Circle) :
    Function.Bijective (_root_.FundamentalGroup.map coreInclusion z₀) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨_root_.FundamentalGroup.map sndProj (coreInclusion z₀),
      DFunLike.congr_fun (fundamentalGroup_map_sndProj_comp_coreInclusion z₀),
      DFunLike.congr_fun (fundamentalGroup_map_coreInclusion_comp_sndProj z₀)⟩

/-- Under `fundamentalGroupMulEquiv`, the image of `α ∈ π₁(Circle, z₀)` along `coreInclusion` has
the same winding class as `Circle.fundamentalGroupMulEquiv z₀ α`. -/
@[simp, grind =] theorem fundamentalGroupMulEquiv_map_coreInclusion (z₀ : Circle)
    (α : _root_.FundamentalGroup Circle z₀) :
    fundamentalGroupMulEquiv (coreInclusion z₀) (_root_.FundamentalGroup.map coreInclusion z₀ α) =
      Circle.fundamentalGroupMulEquiv z₀ α :=
  (fundamentalGroupMulEquiv_apply (coreInclusion z₀) _).trans
    (congrArg (Circle.fundamentalGroupMulEquiv z₀)
      (DFunLike.congr_fun (fundamentalGroup_map_sndProj_comp_coreInclusion z₀) α))

/-- The inverse of `fundamentalGroupMulEquiv (coreInclusion z₀)` pushes `Circle`'s inverse winding
isomorphism forward along `coreInclusion`. -/
@[simp, grind =] theorem fundamentalGroupMulEquiv_symm_coreInclusion (z₀ : Circle)
    (n : Multiplicative ℤ) :
    (fundamentalGroupMulEquiv (coreInclusion z₀)).symm n =
      _root_.FundamentalGroup.map coreInclusion z₀
        ((Circle.fundamentalGroupMulEquiv z₀).symm n) :=
  (fundamentalGroupMulEquiv (coreInclusion z₀)).symm_apply_eq.mpr
    ((MulEquiv.apply_symm_apply (Circle.fundamentalGroupMulEquiv z₀) n).symm.trans
      (fundamentalGroupMulEquiv_map_coreInclusion z₀ _).symm)

/-- Under `fundamentalGroupMulEquiv (coreInclusion 1)`, the counterclockwise core loop
`t ↦ coreInclusion (Circle.expLoop t) = (0, e^{2πit})` maps to the positive generator `ofAdd 1`. -/
@[simp, grind =] theorem fundamentalGroupMulEquiv_coreInclusion_expLoop :
    fundamentalGroupMulEquiv (coreInclusion 1)
      (_root_.FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Circle.expLoop.map coreInclusion.continuous))) =
      Multiplicative.ofAdd 1 := by
  rw [fundamentalGroupMulEquiv_fromPath]
  exact congrArg Multiplicative.ofAdd
    ((Circle.degree_congr _ Circle.expLoop fun _ ↦ rfl).trans Circle.degree_expLoop)

/-- The homotopy class of the counterclockwise core loop `t ↦ coreInclusion (e^{2πit})` generates
`π₁(SolidTorus, coreInclusion 1)`. -/
theorem zpowers_coreInclusion_expLoop :
    Subgroup.zpowers
      (_root_.FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Circle.expLoop.map coreInclusion.continuous))) = ⊤ :=
  Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one (d := sndProj)
    (bijective_fundamentalGroup_map_sndProj (coreInclusion 1)).injective
    ((Circle.degree_congr _ Circle.expLoop fun _ ↦ rfl).trans Circle.degree_expLoop)

/-- Explicit based path homotopy in `SolidTorus` contracting the meridional boundary loop
`t ↦ boundaryInclusion (e^{2πit}, z₀)` radially across the meridian disc `D² × {z₀}` to the
constant loop at `boundaryInclusion (1, z₀)` via `K(s, t) = ((1 - s) • e^{2πit} + s • 1, z₀)`. -/
def meridianDiskHomotopy (z₀ : Circle) :
    Path.Homotopy
      ((Circle.expLoop.map (Continuous.prodMk_left z₀)).map
        isEmbedding_boundaryInclusion.continuous)
      (Path.refl (boundaryInclusion (1, z₀))) where
  toFun q :=
    (⟨(1 - (q.1 : ℝ)) • (Circle.expLoop q.2 : ℂ) + (q.1 : ℝ) • (1 : ℂ),
      (convex_closedBall (0 : ℂ) 1)
        (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)
        (mem_closedBall_zero_iff.mpr norm_one.le)
        (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 _)⟩, z₀)
  continuous_toFun :=
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _).prodMk
      continuous_const
  map_zero_left t := Prod.ext (Subtype.ext (by simp)) (by simp)
  map_one_left t := Prod.ext (Subtype.ext (by simp)) (by simp)
  prop' := by rintro s t (rfl | rfl) <;> exact Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Explicit point-level formula for `meridianDiskHomotopy`. -/
theorem meridianDiskHomotopy_def (z₀ : Circle) (s t : I) :
    meridianDiskHomotopy z₀ (s, t) =
      (⟨(1 - (s : ℝ)) • (Circle.expLoop t : ℂ) + (s : ℝ) • (1 : ℂ),
        (convex_closedBall (0 : ℂ) 1)
          (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)
          (mem_closedBall_zero_iff.mpr norm_one.le)
          (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 _)⟩, z₀) := (rfl)

/-- The complex meridian coordinate of `meridianDiskHomotopy z₀ (s, t)` is
`(1 - s) • (Circle.expLoop t : ℂ) + s • 1`. -/
@[simp, grind =] theorem coe_meridianDiskHomotopy_fst (z₀ : Circle) (s t : I) :
    ((meridianDiskHomotopy z₀ (s, t)).1 : ℂ) =
      (1 - (s : ℝ)) • (Circle.expLoop t : ℂ) + (s : ℝ) • (1 : ℂ) := (rfl)

/-- The longitudinal `Circle` coordinate of `meridianDiskHomotopy z₀ (s, t)` is constant `z₀`. -/
@[simp, grind =] theorem meridianDiskHomotopy_snd (z₀ : Circle) (s t : I) :
    (meridianDiskHomotopy z₀ (s, t)).2 = z₀ := (rfl)

/-- Every meridional boundary loop `t ↦ boundaryInclusion (e^{2πit}, z₀)` is based-nullhomotopic in
`SolidTorus` relative to `boundaryInclusion (1, z₀)`. -/
theorem meridianBoundaryLoop_homotopic_refl (z₀ : Circle) :
    (((Circle.expLoop.map (Continuous.prodMk_left z₀)).map
      isEmbedding_boundaryInclusion.continuous)).Homotopic
      (Path.refl (boundaryInclusion (1, z₀))) :=
  ⟨meridianDiskHomotopy z₀⟩

/-- Every meridional boundary circle `a ↦ boundaryInclusion (a, z₀)` is freely nullhomotopic in
`SolidTorus` to `(0, z₀)` via `(s, a) ↦ ((1 - s) • a, z₀)`. -/
theorem nullhomotopic_meridianBoundaryMap (z₀ : Circle) :
    ContinuousMap.Nullhomotopic
      ((⟨boundaryInclusion, isEmbedding_boundaryInclusion.continuous⟩ :
          C(Circle × Circle, SolidTorus)).comp
        ⟨fun a : Circle ↦ (a, z₀), Continuous.prodMk_left z₀⟩) :=
  ⟨(0, z₀), ⟨{
    toFun q :=
      (⟨(1 - (q.1 : ℝ)) • (q.2 : ℂ), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr q.1.2.2)]
        exact sub_le_self 1 q.1.2.1⟩, z₀)
    continuous_toFun :=
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk continuous_const)
    map_zero_left a := Prod.ext (Subtype.ext (by simp)) (by simp)
    map_one_left a := Prod.ext (Subtype.ext (by simp)) (by simp) }⟩⟩

/-! ### 2. Meridian-disc rotations, longitudinal inversion, and dihedral twist relations -/

/-- Meridian-disc rotation `(w, z) ↦ (α w, z)` of `SolidTorus = D² × S¹` by `α : Circle`. -/
def rotateDisc (α : Circle) : SolidTorus ≃ₜ SolidTorus where
  toFun p := (⟨(α : ℂ) * (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
    rw [norm_mul, Circle.norm_coe, one_mul]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2)
  invFun p := (⟨((α⁻¹ : Circle) : ℂ) * (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
    rw [norm_mul, Circle.norm_coe, one_mul]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2)
  left_inv p := Prod.ext (Subtype.ext (by simp)) rfl
  right_inv p := Prod.ext (Subtype.ext (by simp)) rfl
  continuous_toFun :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  continuous_invFun :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd

/-- Explicit point-level formula for `rotateDisc`. -/
theorem rotateDisc_def (α : Circle) (p : SolidTorus) :
    rotateDisc α p = (⟨(α : ℂ) * (p.1 : ℂ), mem_closedBall_zero_iff.mpr <| by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2) :=
  (rfl)

/-- The complex meridian coordinate of `rotateDisc α p` is `(α : ℂ) * (p.1 : ℂ)`. -/
@[simp, grind =] theorem coe_rotateDisc_fst (α : Circle) (p : SolidTorus) :
    ((rotateDisc α p).1 : ℂ) = (α : ℂ) * (p.1 : ℂ) := (rfl)

/-- Meridian-disc rotation leaves the longitudinal `Circle` coordinate unchanged. -/
@[simp, grind =] theorem rotateDisc_snd (α : Circle) (p : SolidTorus) :
    (rotateDisc α p).2 = p.2 := (rfl)

/-- The inverse of `rotateDisc α` is `rotateDisc α⁻¹`. -/
@[simp, grind =] theorem rotateDisc_symm (α : Circle) : (rotateDisc α).symm = rotateDisc α⁻¹ := by
  ext1 p; rfl

/-- Meridian-disc rotation by `1 : Circle` is the identity homeomorphism on `SolidTorus`. -/
@[simp, grind =] theorem rotateDisc_one : rotateDisc 1 = Homeomorph.refl SolidTorus :=
  Homeomorph.ext fun p ↦ Prod.ext (Subtype.ext (by simp)) rfl

/-- Applying `rotateDisc α` after `rotateDisc β` equals `rotateDisc (α * β)`. -/
@[simp, grind =] theorem rotateDisc_rotateDisc (α β : Circle) (p : SolidTorus) :
    rotateDisc α (rotateDisc β p) = rotateDisc (α * β) p :=
  Prod.ext (Subtype.ext (by simp [mul_assoc])) rfl

/-- Meridian-disc rotation of a product equals the composition of rotations. -/
theorem rotateDisc_mul (α β : Circle) :
    rotateDisc (α * β) = (rotateDisc β).trans (rotateDisc α) :=
  Homeomorph.ext fun p ↦ (rotateDisc_rotateDisc α β p).symm

/-- Every meridian-disc rotation fixes the core circle `{0} × S¹` pointwise. -/
@[simp, grind =] theorem rotateDisc_zero (α : Circle) (z : Circle) : rotateDisc α (0, z) = (0, z) :=
  Prod.ext (Subtype.ext (by simp)) rfl

/-- On the boundary torus, `rotateDisc α` multiplies the meridian circle coordinate by `α`. -/
@[simp, grind =] theorem rotateDisc_boundaryInclusion (α : Circle) (q : Circle × Circle) :
    rotateDisc α (boundaryInclusion q) = boundaryInclusion (α * q.1, q.2) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Meridian-disc rotation as a group homomorphism `Circle →* (SolidTorus ≃ₜ SolidTorus)`. -/
def rotateDiscHom : Circle →* (SolidTorus ≃ₜ SolidTorus) where
  toFun := rotateDisc
  map_one' := rotateDisc_one
  map_mul' α β := (rotateDisc_mul α β).trans (Homeomorph.mul_def (rotateDisc α) (rotateDisc β)).symm

/-- Evaluation of `rotateDiscHom` at `α : Circle` is `rotateDisc α`. -/
@[simp, grind =] theorem rotateDiscHom_apply (α : Circle) : rotateDiscHom α = rotateDisc α := (rfl)

/-- Meridian-disc rotation `α ↦ rotateDisc α` is injective. -/
theorem rotateDisc_injective : Function.Injective rotateDisc := fun _ _ h ↦
  Circle.ext <| by
    simpa using congrArg (fun e : SolidTorus ≃ₜ SolidTorus ↦ ((e (boundaryInclusion (1, 1))).1 : ℂ))
      h

/-- The group homomorphism `rotateDiscHom : Circle →* (SolidTorus ≃ₜ SolidTorus)` is injective. -/
theorem rotateDiscHom_injective : Function.Injective rotateDiscHom := rotateDisc_injective

/-- Longitudinal inversion `(w, z) ↦ (w, z⁻¹)` of `SolidTorus = D² × S¹`. -/
def invCircle : SolidTorus ≃ₜ SolidTorus where
  toFun p := (p.1, p.2⁻¹)
  invFun p := (p.1, p.2⁻¹)
  left_inv p := Prod.ext rfl (inv_inv p.2)
  right_inv p := Prod.ext rfl (inv_inv p.2)
  continuous_toFun := continuous_fst.prodMk (continuous_inv.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_inv.comp continuous_snd)

/-- Explicit point-level formula for `invCircle`. -/
theorem invCircle_def (p : SolidTorus) : invCircle p = (p.1, p.2⁻¹) := (rfl)

/-- Longitudinal inversion leaves the meridian-disc coordinate unchanged. -/
@[simp, grind =] theorem invCircle_fst (p : SolidTorus) : (invCircle p).1 = p.1 := (rfl)

/-- Longitudinal inversion inverts the `Circle` coordinate `p.2`. -/
@[simp, grind =] theorem invCircle_snd (p : SolidTorus) : (invCircle p).2 = p.2⁻¹ := (rfl)

/-- `invCircle` is its own inverse homeomorphism. -/
@[simp, grind =] theorem invCircle_symm : invCircle.symm = invCircle := (rfl)

/-- Applying `invCircle` twice recovers the original point. -/
@[simp, grind =] theorem invCircle_invCircle (p : SolidTorus) : invCircle (invCircle p) = p :=
  invCircle.symm_apply_apply p

/-- Longitudinal inversion is an involutive self-homeomorphism of `SolidTorus`. -/
theorem invCircle_trans_invCircle : invCircle.trans invCircle = Homeomorph.refl SolidTorus :=
  Homeomorph.ext invCircle_invCircle

/-- On the core circle, `invCircle` sends `(0, z)` to `(0, z⁻¹)`. -/
@[simp, grind =] theorem invCircle_zero (z : Circle) : invCircle (0, z) = (0, z⁻¹) := (rfl)

/-- On the boundary torus, `invCircle` inverts the longitudinal `Circle` coordinate. -/
@[simp, grind =] theorem invCircle_boundaryInclusion (q : Circle × Circle) :
    invCircle (boundaryInclusion q) = boundaryInclusion (q.1, q.2⁻¹) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Longitudinal inversion agrees as a map with `Prod.map id (Homeomorph.inv Circle)`. -/
theorem coe_invCircle_eq_prodMap :
    (invCircle : SolidTorus → SolidTorus) = Prod.map id (Homeomorph.inv Circle) := (rfl)

/-- Meridian-disc twists packaged as a group homomorphism
`Multiplicative ℤ →* (SolidTorus ≃ₜ SolidTorus)`. -/
def twistHom : Multiplicative ℤ →* (SolidTorus ≃ₜ SolidTorus) where
  toFun m := twist m.toAdd
  map_one' := twist_zero
  map_mul' m n := by rw [toAdd_mul, add_comm, twist_add, Homeomorph.mul_def]

/-- Evaluation of `twistHom` at `m : Multiplicative ℤ` is `twist m.toAdd`. -/
@[simp, grind =] theorem twistHom_apply (m : Multiplicative ℤ) : twistHom m = twist m.toAdd := (rfl)

/-- Every meridian-disc twist fixes the core circle `{0} × S¹` pointwise. -/
@[simp, grind =] theorem twist_zero_pt (n : ℤ) (z : Circle) : twist n (0, z) = (0, z) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

private theorem eq_zero_of_twist_eq_refl {n : ℤ} (hn : twist n = Homeomorph.refl SolidTorus) :
    n = 0 := by
  by_contra hne
  let r : ℝ := (|n| : ℝ) + 1
  have hr : 0 < r := by positivity
  let z : Circle := Circle.exp (2 * Real.pi / r)
  have hz1 : twist n (boundaryInclusion (1, z)) = boundaryInclusion (1, z) :=
    DFunLike.congr_fun hn (boundaryInclusion (1, z))
  have hz2 : z ^ n = 1 := by
    have hfst := congrArg (fun p : SolidTorus ↦ (p.1 : ℂ)) hz1
    rw [twist_boundaryInclusion, coe_boundaryInclusion_fst, coe_boundaryInclusion_fst,
      Circle.coe_mul, Circle.coe_one, one_mul] at hfst
    exact Circle.ext hfst
  have hexp : Circle.exp ((n : ℝ) * (2 * Real.pi / r)) = 1 := by rwa [Circle.exp_intCast_mul]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp
  have hnr : (n : ℝ) = (m : ℝ) * r := by
    have hdiv : (n : ℝ) / r * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
      calc (n : ℝ) / r * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi / r) := by ring
        _ = (m : ℝ) * (2 * Real.pi) := hm
    exact (div_eq_iff hr.ne').mp (mul_right_cancel₀ Real.two_pi_pos.ne' hdiv)
  have hnz : n = m * (|n| + 1) := by dsimp only [r] at hnr; exact_mod_cast hnr
  have habs : |n| = |m| * (|n| + 1) := by
    calc |n| = |m * (|n| + 1)| := congrArg abs hnz
      _ = |m| * |(|n| + 1)| := abs_mul m (|n| + 1)
      _ = |m| * (|n| + 1) := by rw [abs_of_nonneg (a := |n| + 1) (by positivity)]
  have hn_pos : 0 < |n| := abs_pos.mpr hne
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at habs; omega
  · have hm_pos : 1 ≤ |m| := Int.one_le_abs hm0
    nlinarith

/-- The meridian-disc twist map `n ↦ SolidTorus.twist n` is injective. -/
theorem twist_injective : Function.Injective twist := by
  intro m n h
  have hsub : twist (m - n) = Homeomorph.refl SolidTorus := by
    rw [sub_eq_add_neg, twist_add, h, ← twist_add, add_neg_cancel, twist_zero]
  exact sub_eq_zero.mp (eq_zero_of_twist_eq_refl hsub)

/-- The homomorphism `twistHom : Multiplicative ℤ →* (SolidTorus ≃ₜ SolidTorus)` is injective. -/
theorem twistHom_injective : Function.Injective twistHom :=
  twist_injective.comp Multiplicative.toAdd.injective

/-- Every meridian-disc rotation commutes pointwise with every meridian-disc twist. -/
theorem rotateDisc_twist (α : Circle) (n : ℤ) (p : SolidTorus) :
    rotateDisc α (twist n p) = twist n (rotateDisc α p) :=
  Prod.ext (Subtype.ext (by simp [mul_assoc])) (by simp)

/-- Every meridian-disc twist commutes as a homeomorphism with every meridian-disc rotation. -/
theorem twist_trans_rotateDisc (n : ℤ) (α : Circle) :
    (twist n).trans (rotateDisc α) = (rotateDisc α).trans (twist n) :=
  Homeomorph.ext (rotateDisc_twist α n)

/-- `twist n` and `rotateDisc α` commute in the homeomorphism group `SolidTorus ≃ₜ SolidTorus`. -/
theorem commute_twist_rotateDisc (n : ℤ) (α : Circle) : Commute (twist n) (rotateDisc α) := by
  rw [Commute, SemiconjBy, Homeomorph.mul_def, Homeomorph.mul_def]
  exact (twist_trans_rotateDisc n α).symm

/-- Every meridian-disc rotation commutes pointwise with every radial scaling `scale r`. -/
theorem rotateDisc_scale (α : Circle) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    rotateDisc α (scale r hr₀ hr₁ p) = scale r hr₀ hr₁ (rotateDisc α p) :=
  Prod.ext (Subtype.ext (by simp [Complex.real_smul, mul_left_comm])) (by simp)

/-- Meridian-disc conjugation is an involutive self-homeomorphism of `SolidTorus`. -/
theorem conjDisc_trans_conjDisc : conjDisc.trans conjDisc = Homeomorph.refl SolidTorus :=
  Homeomorph.ext conjDisc_conjDisc

/-- Meridian-disc conjugation and longitudinal inversion commute pointwise. -/
theorem conjDisc_invCircle (p : SolidTorus) : conjDisc (invCircle p) = invCircle (conjDisc p) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Meridian-disc conjugation and longitudinal inversion commute as self-homeomorphisms. -/
theorem conjDisc_trans_invCircle : conjDisc.trans invCircle = invCircle.trans conjDisc :=
  Homeomorph.ext fun p ↦ (conjDisc_invCircle p).symm

/-- Meridian-disc conjugation inverts twists: `conjDisc (twist n p) = twist (-n) (conjDisc p)`. -/
theorem conjDisc_twist (n : ℤ) (p : SolidTorus) :
    conjDisc (twist n p) = twist (-n) (conjDisc p) :=
  Prod.ext (Subtype.ext (by simp [← Circle.coe_inv_eq_conj, zpow_neg])) (by simp)

/-- Homeomorphism-composition form of dihedral twist inversion under `conjDisc`. -/
theorem twist_trans_conjDisc (n : ℤ) : (twist n).trans conjDisc = conjDisc.trans (twist (-n)) :=
  Homeomorph.ext (conjDisc_twist n)

/-- Longitudinal inversion inverts twists: `invCircle (twist n p) = twist (-n) (invCircle p)`. -/
theorem invCircle_twist (n : ℤ) (p : SolidTorus) :
    invCircle (twist n p) = twist (-n) (invCircle p) :=
  Prod.ext (Subtype.ext (by simp [zpow_neg])) (by simp)

/-- Homeomorphism-composition form of dihedral twist inversion under `invCircle`. -/
theorem twist_trans_invCircle (n : ℤ) : (twist n).trans invCircle = invCircle.trans (twist (-n)) :=
  Homeomorph.ext (invCircle_twist n)

/-- Longitudinal inversion commutes pointwise with every radial scaling `scale r`. -/
theorem invCircle_scale (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (p : SolidTorus) :
    invCircle (scale r hr₀ hr₁ p) = scale r hr₀ hr₁ (invCircle p) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- The composite involution `conjDisc.trans invCircle` commutes pointwise with `twist n`. -/
theorem conjDisc_trans_invCircle_twist (n : ℤ) (p : SolidTorus) :
    (conjDisc.trans invCircle) (twist n p) = twist n ((conjDisc.trans invCircle) p) := by
  simp only [Homeomorph.trans_apply, conjDisc_twist, invCircle_twist, neg_neg]

/-- Homeomorphism-composition commutation of `conjDisc.trans invCircle` with `twist n`. -/
theorem twist_trans_conjDisc_trans_invCircle (n : ℤ) :
    (twist n).trans (conjDisc.trans invCircle) = (conjDisc.trans invCircle).trans (twist n) :=
  Homeomorph.ext (conjDisc_trans_invCircle_twist n)

private theorem image_setOf_norm_lt_one_eq_of_norm_eq (e : SolidTorus ≃ₜ SolidTorus)
    (hn : ∀ p : SolidTorus, ‖((e p).1 : ℂ)‖ = ‖(p.1 : ℂ)‖) :
    e '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩⟩
  · rintro ⟨q, hq, rfl⟩; simpa [hn q] using hq
  · have hsymm : ‖((e.symm p).1 : ℂ)‖ = ‖(p.1 : ℂ)‖ := by
      simpa [e.apply_symm_apply] using (hn (e.symm p)).symm
    simpa [hsymm] using hp

/-- Every meridian-disc twist maps the open solid torus `{p | ‖(p.1 : ℂ)‖ < 1}` onto itself. -/
@[simp, grind =] theorem image_twist_setOf_norm_lt_one (n : ℤ) :
    twist n '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} :=
  image_setOf_norm_lt_one_eq_of_norm_eq (twist n) fun p ↦ by simp

/-- Every meridian-disc rotation maps the open solid torus `{p | ‖(p.1 : ℂ)‖ < 1}` onto itself. -/
@[simp, grind =] theorem image_rotateDisc_setOf_norm_lt_one (α : Circle) :
    rotateDisc α '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} :=
  image_setOf_norm_lt_one_eq_of_norm_eq (rotateDisc α) fun p ↦ by simp

/-- Meridian-disc conjugation maps the open solid torus `{p | ‖(p.1 : ℂ)‖ < 1}` onto itself. -/
@[simp, grind =] theorem image_conjDisc_setOf_norm_lt_one :
    conjDisc '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} :=
  image_setOf_norm_lt_one_eq_of_norm_eq conjDisc fun p ↦ by simp

/-- Longitudinal inversion maps the open solid torus `{p | ‖(p.1 : ℂ)‖ < 1}` onto itself. -/
@[simp, grind =] theorem image_invCircle_setOf_norm_lt_one :
    invCircle '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} :=
  image_setOf_norm_lt_one_eq_of_norm_eq invCircle fun _ ↦ rfl

/-- Longitudinal reparametrization `Prod.map id g` maps the open solid torus
`{p | ‖(p.1 : ℂ)‖ < 1}` onto itself for every circle homeomorphism `g`. -/
@[simp, grind =] theorem image_prodMap_id_setOf_norm_lt_one (g : Circle ≃ₜ Circle) :
    Prod.map id g '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} :=
  image_setOf_norm_lt_one_eq_of_norm_eq ((Homeomorph.refl _).prodCongr g) fun _ ↦ rfl

end SolidTorus

section FramingInvariance

variable {X : Type*}

/-- Precomposing a map `Φ : SolidTorus → X` with `SolidTorus.twist n` leaves its range unchanged. -/
theorem range_comp_twist (Φ : SolidTorus → X) (n : ℤ) :
    range (Φ ∘ SolidTorus.twist n) = range Φ := (SolidTorus.twist n).surjective.range_comp Φ

/-- Precomposing a map `Φ : SolidTorus → X` with `SolidTorus.rotateDisc α` leaves its range
unchanged. -/
theorem range_comp_rotateDisc (Φ : SolidTorus → X) (α : Circle) :
    range (Φ ∘ SolidTorus.rotateDisc α) = range Φ :=
  (SolidTorus.rotateDisc α).surjective.range_comp Φ

/-- Precomposing a map `Φ : SolidTorus → X` with `SolidTorus.conjDisc` leaves its range
unchanged. -/
theorem range_comp_conjDisc (Φ : SolidTorus → X) :
    range (Φ ∘ SolidTorus.conjDisc) = range Φ := SolidTorus.conjDisc.surjective.range_comp Φ

/-- Precomposing a map `Φ : SolidTorus → X` with `SolidTorus.invCircle` leaves its range
unchanged. -/
theorem range_comp_invCircle (Φ : SolidTorus → X) :
    range (Φ ∘ SolidTorus.invCircle) = range Φ := SolidTorus.invCircle.surjective.range_comp Φ

/-- Precomposing a map `Φ : SolidTorus → X` with `Prod.map id g` for a circle homeomorphism `g`
leaves its range unchanged. -/
@[simp, grind =] theorem range_comp_prodMap_id (Φ : SolidTorus → X) (g : Circle ≃ₜ Circle) :
    range (Φ ∘ Prod.map id g) = range Φ := ((Homeomorph.refl _).prodCongr g).surjective.range_comp Φ

/-- Precomposing `Φ : SolidTorus → X` with `SolidTorus.twist n` leaves the image of the open solid
torus unchanged. -/
theorem image_comp_twist_setOf_norm_lt_one (Φ : SolidTorus → X) (n : ℤ) :
    (Φ ∘ SolidTorus.twist n) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [image_comp, SolidTorus.image_twist_setOf_norm_lt_one]

/-- Precomposing `Φ : SolidTorus → X` with `SolidTorus.rotateDisc α` leaves the image of the open
solid torus unchanged. -/
theorem image_comp_rotateDisc_setOf_norm_lt_one (Φ : SolidTorus → X) (α : Circle) :
    (Φ ∘ SolidTorus.rotateDisc α) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [image_comp, SolidTorus.image_rotateDisc_setOf_norm_lt_one]

/-- Precomposing `Φ : SolidTorus → X` with `SolidTorus.conjDisc` leaves the image of the open solid
torus unchanged. -/
theorem image_comp_conjDisc_setOf_norm_lt_one (Φ : SolidTorus → X) :
    (Φ ∘ SolidTorus.conjDisc) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [image_comp, SolidTorus.image_conjDisc_setOf_norm_lt_one]

/-- Precomposing `Φ : SolidTorus → X` with `SolidTorus.invCircle` leaves the image of the open solid
torus unchanged. -/
theorem image_comp_invCircle_setOf_norm_lt_one (Φ : SolidTorus → X) :
    (Φ ∘ SolidTorus.invCircle) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [image_comp, SolidTorus.image_invCircle_setOf_norm_lt_one]

/-- Precomposing `Φ : SolidTorus → X` with `Prod.map id g` for a circle homeomorphism `g` leaves the
image of the open solid torus unchanged. -/
theorem image_comp_prodMap_id_setOf_norm_lt_one (Φ : SolidTorus → X)
    (g : Circle ≃ₜ Circle) :
    (Φ ∘ Prod.map id g) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [image_comp, SolidTorus.image_prodMap_id_setOf_norm_lt_one]

private theorem knotExterior_eq_of_image_eq {Φ Ψ : SolidTorus → X}
    (h : Ψ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}) :
    knotExterior (Φ := Ψ) = knotExterior (Φ := Φ) := by ext x; simp only [mem_knotExterior, h]

/-- Precomposing a solid-torus map with `SolidTorus.twist n` leaves `knotExterior` unchanged. -/
@[simp, grind =] theorem knotExterior_comp_twist (Φ : SolidTorus → X) (n : ℤ) :
    knotExterior (Φ := Φ ∘ SolidTorus.twist n) = knotExterior (Φ := Φ) :=
  knotExterior_eq_of_image_eq (image_comp_twist_setOf_norm_lt_one Φ n)

/-- Precomposing a map with `SolidTorus.rotateDisc α` leaves `knotExterior` unchanged. -/
@[simp, grind =] theorem knotExterior_comp_rotateDisc (Φ : SolidTorus → X) (α : Circle) :
    knotExterior (Φ := Φ ∘ SolidTorus.rotateDisc α) = knotExterior (Φ := Φ) :=
  knotExterior_eq_of_image_eq (image_comp_rotateDisc_setOf_norm_lt_one Φ α)

/-- Precomposing a solid-torus map with `SolidTorus.conjDisc` leaves `knotExterior` unchanged. -/
@[simp, grind =] theorem knotExterior_comp_conjDisc (Φ : SolidTorus → X) :
    knotExterior (Φ := Φ ∘ SolidTorus.conjDisc) = knotExterior (Φ := Φ) :=
  knotExterior_eq_of_image_eq (image_comp_conjDisc_setOf_norm_lt_one Φ)

/-- Precomposing a solid-torus map with `SolidTorus.invCircle` leaves `knotExterior` unchanged. -/
@[simp, grind =] theorem knotExterior_comp_invCircle (Φ : SolidTorus → X) :
    knotExterior (Φ := Φ ∘ SolidTorus.invCircle) = knotExterior (Φ := Φ) :=
  knotExterior_eq_of_image_eq (image_comp_invCircle_setOf_norm_lt_one Φ)

/-- Precomposing a solid-torus map with `Prod.map id g` for any circle homeomorphism `g` leaves
`knotExterior` unchanged. -/
@[simp, grind =] theorem knotExterior_comp_prodMap_id (Φ : SolidTorus → X) (g : Circle ≃ₜ Circle) :
    knotExterior (Φ := Φ ∘ Prod.map id g) = knotExterior (Φ := Φ) :=
  knotExterior_eq_of_image_eq (image_comp_prodMap_id_setOf_norm_lt_one Φ g)

namespace IsSolidTorusNeighborhood

variable [TopologicalSpace X] {f : Circle → X} {Φ : SolidTorus → X}

/-- Precomposing a solid-torus neighbourhood `Φ` of `f` with a meridian-disc twist `twist n` yields
a solid-torus neighbourhood of the same loop `f`. -/
theorem comp_twist (h : IsSolidTorusNeighborhood f Φ) (n : ℤ) :
    IsSolidTorusNeighborhood f (Φ ∘ SolidTorus.twist n) where
  isEmbedding := h.isEmbedding.comp (SolidTorus.twist n).isEmbedding
  apply_zero z := by rw [Function.comp_apply, SolidTorus.twist_zero_pt, h.apply_zero]
  isOpen_image := by rw [image_comp_twist_setOf_norm_lt_one]; exact h.isOpen_image

/-- Precomposing a solid-torus neighbourhood `Φ` of `f` with a meridian-disc rotation
`rotateDisc α` yields a solid-torus neighbourhood of the same loop `f`. -/
theorem comp_rotateDisc (h : IsSolidTorusNeighborhood f Φ) (α : Circle) :
    IsSolidTorusNeighborhood f (Φ ∘ SolidTorus.rotateDisc α) where
  isEmbedding := h.isEmbedding.comp (SolidTorus.rotateDisc α).isEmbedding
  apply_zero z := by rw [Function.comp_apply, SolidTorus.rotateDisc_zero, h.apply_zero]
  isOpen_image := by rw [image_comp_rotateDisc_setOf_norm_lt_one]; exact h.isOpen_image

/-- Precomposing a solid-torus neighbourhood `Φ` of `f` with longitudinal inversion `invCircle`
yields a solid-torus neighbourhood of the reversed loop `z ↦ f z⁻¹`. -/
theorem comp_invCircle (h : IsSolidTorusNeighborhood f Φ) :
    IsSolidTorusNeighborhood (fun z ↦ f z⁻¹) (Φ ∘ SolidTorus.invCircle) :=
  h.comp_prodMap (Homeomorph.inv Circle)

end IsSolidTorusNeighborhood

end FramingInvariance

/-! ### 3. Meridian-stabilizing parabolic subgroup and monomial extension classification -/

namespace SolidTorus

open TauCeti.SolidTorus

/-- The meridian-stabilizing parabolic subgroup `{A : GL (Fin 2) ℤ | A 1 0 = 0}` of invertible
`2 × 2` integer matrices fixing the meridian line `ℤ · (1, 0)` up to sign. -/
def meridianParabolic : Subgroup (GL (Fin 2) ℤ) where
  carrier := {A : GL (Fin 2) ℤ | A 1 0 = 0}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at hA
    change (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at hB
    change ((A * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  inv_mem' {A} hA := by
    change (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at hA
    have hcop : IsCoprime (A 0 0) (A 1 0) := A.isCoprime_col 0
    rw [hA, isCoprime_zero_right] at hcop
    have hprod : ((A⁻¹ * A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [inv_mul_cancel]; rfl
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, mul_zero, add_zero] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right hcop.ne_zero

/-- Carrier-set characterization of `meridianParabolic`. -/
theorem meridianParabolic_def :
    (meridianParabolic : Set (GL (Fin 2) ℤ)) = {A : GL (Fin 2) ℤ | A 1 0 = 0} := (rfl)

/-- An invertible integer `2 × 2` matrix `A` belongs to `meridianParabolic` iff `A 1 0 = 0`. -/
@[simp, grind =] theorem mem_meridianParabolic_iff {A : GL (Fin 2) ℤ} :
    A ∈ meridianParabolic ↔ A 1 0 = 0 := Iff.rfl

/-- Explicit upper-triangular element `Matrix.of ![![ε, k], ![0, δ]]` of `GL (Fin 2) ℤ` for
`ε, δ : ℤˣ` and `k : ℤ`. -/
def meridianParabolicElement (ε δ : ℤˣ) (k : ℤ) : GL (Fin 2) ℤ where
  val := Matrix.of ![![(ε : ℤ), k], ![0, (δ : ℤ)]]
  inv := Matrix.of ![![(ε : ℤ), -(ε : ℤ) * (δ : ℤ) * k], ![0, (δ : ℤ)]]
  val_inv := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The underlying integer matrix of `meridianParabolicElement ε δ k` is
`Matrix.of ![![ε, k], ![0, δ]]`. -/
@[simp, grind =] theorem coe_meridianParabolicElement (ε δ : ℤˣ) (k : ℤ) :
    (meridianParabolicElement ε δ k : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(ε : ℤ), k], ![0, (δ : ℤ)]] := (rfl)

/-- The underlying integer matrix of `(meridianParabolicElement ε δ k)⁻¹` is
`Matrix.of ![![ε, -ε * δ * k], ![0, δ]]`. -/
theorem coe_meridianParabolicElement_inv (ε δ : ℤˣ) (k : ℤ) :
    (((meridianParabolicElement ε δ k)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(ε : ℤ), -(ε : ℤ) * (δ : ℤ) * k], ![0, (δ : ℤ)]] := (rfl)

/-- Every `meridianParabolicElement ε δ k` belongs to `meridianParabolic`. -/
theorem meridianParabolicElement_mem (ε δ : ℤˣ) (k : ℤ) :
    meridianParabolicElement ε δ k ∈ meridianParabolic := (rfl)

/-- Upper-triangular `±1` block characterization of `meridianParabolic`: an invertible `2 × 2`
integer matrix `A` lies in `meridianParabolic` if and only if
`A = Matrix.of ![![ε, k], ![0, δ]]` for some units `ε, δ : ℤˣ` and integer `k : ℤ`. -/
theorem mem_meridianParabolic_iff_exists (A : GL (Fin 2) ℤ) :
    A ∈ meridianParabolic ↔
      ∃ (ε δ : ℤˣ) (k : ℤ),
        (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(ε : ℤ), k], ![0, (δ : ℤ)]] := by
  rw [mem_meridianParabolic_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨_, _, _, hM⟩ ↦ congrFun (congrFun hM 1) 0⟩
  have h₀ := A.isCoprime_col 0
  have h₁ := A.isCoprime_row 1
  rw [hA, isCoprime_zero_right] at h₀
  rw [hA, isCoprime_zero_left] at h₁
  obtain ⟨ε, hε⟩ := h₀
  obtain ⟨δ, hδ⟩ := h₁
  refine ⟨ε, δ, A 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j
  · exact hε.symm
  · rfl
  · exact hA
  · exact hδ.symm

private def discZPow (m : ℤ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  if 0 ≤ m then
    { toFun w := ⟨(w : ℂ) ^ m.natAbs, mem_closedBall_zero_iff.mpr <| by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp w.2)⟩
      continuous_toFun := (continuous_subtype_val.pow m.natAbs).subtype_mk _ }
  else
    { toFun w := ⟨conj (w : ℂ) ^ m.natAbs, mem_closedBall_zero_iff.mpr <| by
        rw [norm_pow, RCLike.norm_conj]
        exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp w.2)⟩
      continuous_toFun :=
        ((Complex.continuous_conj.comp continuous_subtype_val).pow m.natAbs).subtype_mk _ }

private theorem coe_discZPow_circle (m : ℤ) (a : Circle) :
    (discZPow m ⟨a, mem_closedBall_zero_iff.mpr (Circle.norm_coe a).le⟩ : ℂ) =
      ((a ^ m : Circle) : ℂ) := by
  by_cases hm : 0 ≤ m
  · simp only [discZPow, hm, ↓reduceIte, ContinuousMap.coe_mk]
    have hm' : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
    conv_rhs => rw [← hm', zpow_natCast, Circle.coe_pow]
  · simp only [discZPow, hm, ↓reduceIte, ContinuousMap.coe_mk, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_pow]
    congr 1
    have hm' : m = -(m.natAbs : ℤ) := by omega
    conv_rhs => rw [hm', zpow_neg, zpow_natCast, ← inv_pow]

/-- **Classification of monomial torus self-maps extending continuously over `SolidTorus`.** For
any `2 × 2` integer matrix `M`, the monomial torus map `M.torusMap` extends across
`boundaryInclusion` to a continuous self-map of `SolidTorus` if and only if `M 1 0 = 0`. -/
theorem exists_continuousMap_boundaryInclusion_torusMap_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (∃ ψ : C(SolidTorus, SolidTorus),
      ∀ q, ψ (boundaryInclusion q) = boundaryInclusion (M.torusMap q)) ↔ M 1 0 = 0 := by
  constructor
  · rintro ⟨ψ, hψ⟩
    let γ₀ : Path (1 : Circle) 1 :=
      { toFun t := Circle.expLoop t ^ M 1 0
        continuous_toFun := (continuous_zpow (G := Circle) (M 1 0)).comp Circle.expLoop.continuous
        source' := by simp
        target' := by simp }
    let y : Circle := sndProj (ψ (boundaryInclusion (1, 1)))
    let F : C(I × I, Circle) := (sndProj.comp ψ).comp (meridianDiskHomotopy 1).toContinuousMap
    have hdeg₀ : Circle.degree γ₀ = M 1 0 :=
      Circle.degree_eq_of_sub_eq γ₀ (θ := fun t : I ↦ (M 1 0 : ℝ) * (2 * Real.pi * t))
        (by fun_prop) (fun t ↦ by simp [γ₀, Circle.exp_intCast_mul]) (n := M 1 0) (by simp)
    have hhom : Circle.degree γ₀ = Circle.degree (Path.refl y) := by
      refine Circle.degree_eq_of_homotopy γ₀ (Path.refl y) F (fun t ↦ ?_) (fun t ↦ ?_)
        (fun s ↦ ?_)
      · change sndProj (ψ ((meridianDiskHomotopy 1) (0, t))) = Circle.expLoop t ^ M 1 0
        rw [(meridianDiskHomotopy 1).apply_zero t]
        change sndProj (ψ (boundaryInclusion (Circle.expLoop t, 1))) = Circle.expLoop t ^ M 1 0
        simp [hψ, Matrix.torusMap_apply]
      · change sndProj (ψ ((meridianDiskHomotopy 1) (1, t))) = y
        rw [(meridianDiskHomotopy 1).apply_one t]; rfl
      · change sndProj (ψ ((meridianDiskHomotopy 1) (s, 0))) =
            sndProj (ψ ((meridianDiskHomotopy 1) (s, 1)))
        rw [(meridianDiskHomotopy 1).source s, (meridianDiskHomotopy 1).target s]
    rw [Circle.degree_refl] at hhom
    exact hdeg₀.symm.trans hhom
  · intro hM
    refine ⟨{
      toFun p :=
        (⟨(discZPow (M 0 0) p.1 : ℂ) * ((p.2 ^ M 0 1 : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr <| by
            rw [norm_mul, Circle.norm_coe, mul_one]
            exact mem_closedBall_zero_iff.mp (discZPow (M 0 0) p.1).2⟩, p.2 ^ M 1 1)
      continuous_toFun :=
        ((((continuous_subtype_val.comp ((discZPow (M 0 0)).continuous.comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_zpow (G := Circle) (M 0 1)).comp
            continuous_snd))).subtype_mk _).prodMk
          ((continuous_zpow (G := Circle) (M 1 1)).comp continuous_snd)) }, fun q ↦ ?_⟩
    refine Prod.ext (Subtype.ext ?_) (by simp [Matrix.torusMap_apply, hM])
    change (discZPow (M 0 0) (boundaryInclusion q).1 : ℂ) *
        (((boundaryInclusion q).2 ^ M 0 1 : Circle) : ℂ) =
      ((boundaryInclusion (M.torusMap q)).1 : ℂ)
    have hfst : (boundaryInclusion q).1 =
        ⟨q.1, mem_closedBall_zero_iff.mpr (Circle.norm_coe q.1).le⟩ :=
      Subtype.ext (coe_boundaryInclusion_fst q)
    rw [hfst, coe_discZPow_circle, boundaryInclusion_snd, coe_boundaryInclusion_fst,
      Matrix.torusMap_apply, Circle.coe_mul]

/-- **Classification of `GL (Fin 2) ℤ` boundary homeomorphisms extending over `SolidTorus`.** For
any `A : GL (Fin 2) ℤ`, membership in `meridianParabolic`, vanishing of `A 1 0`, extensibility of
`A.torusHomeomorph` to a self-homeomorphism of `SolidTorus`, and extensibility of
`A.torusHomeomorph` to a continuous self-map of `SolidTorus` are equivalent. -/
theorem meridianParabolic_tfae (A : GL (Fin 2) ℤ) :
    List.TFAE
      [A ∈ meridianParabolic,
       A 1 0 = 0,
       ∃ ψ : SolidTorus ≃ₜ SolidTorus,
         ∀ q, ψ (boundaryInclusion q) = boundaryInclusion (A.torusHomeomorph q),
       ∃ ψ : C(SolidTorus, SolidTorus),
         ∀ q, ψ (boundaryInclusion q) = boundaryInclusion (A.torusHomeomorph q)] := by
  tfae_have 1 ↔ 2 := mem_meridianParabolic_iff
  tfae_have 2 → 3 := exists_homeomorph_boundaryInclusion_torusHomeomorph A
  tfae_have 3 → 4 := fun ⟨ψ, hψ⟩ ↦ ⟨⟨ψ, ψ.continuous⟩, hψ⟩
  tfae_have 4 → 2 := by
    rintro ⟨ψ, hψ⟩
    refine (exists_continuousMap_boundaryInclusion_torusMap_iff (A : Matrix (Fin 2) (Fin 2) ℤ)).mp
      ⟨ψ, fun q ↦ ?_⟩
    rw [← Matrix.GeneralLinearGroup.coe_torusHomeomorph A]
    exact hψ q
  tfae_finish

/-- `A.torusHomeomorph` extends to a self-homeomorphism of `SolidTorus` iff
`A ∈ meridianParabolic`. -/
theorem exists_homeomorph_boundaryInclusion_torusHomeomorph_iff (A : GL (Fin 2) ℤ) :
    (∃ ψ : SolidTorus ≃ₜ SolidTorus,
      ∀ q, ψ (boundaryInclusion q) = boundaryInclusion (A.torusHomeomorph q)) ↔
      A ∈ meridianParabolic :=
  (meridianParabolic_tfae A).out 3 1

/-- `A.torusHomeomorph` extends to a continuous self-map of `SolidTorus` iff
`A ∈ meridianParabolic`. -/
theorem exists_continuousMap_boundaryInclusion_torusHomeomorph_iff (A : GL (Fin 2) ℤ) :
    (∃ ψ : C(SolidTorus, SolidTorus),
      ∀ q, ψ (boundaryInclusion q) = boundaryInclusion (A.torusHomeomorph q)) ↔
      A ∈ meridianParabolic :=
  (meridianParabolic_tfae A).out 4 1

/-- The upper-triangular integer shear matrix `Matrix.of ![![1, k], ![0, 1]]` in `GL (Fin 2) ℤ`. -/
def shearMatrix (k : ℤ) : GL (Fin 2) ℤ := meridianParabolicElement 1 1 k

/-- Definitional identity expressing `shearMatrix k` as `meridianParabolicElement 1 1 k`. -/
theorem shearMatrix_def (k : ℤ) : shearMatrix k = meridianParabolicElement 1 1 k := (rfl)

/-- The underlying integer matrix of `shearMatrix k` is `Matrix.of ![![1, k], ![0, 1]]`. -/
@[simp, grind =] theorem coe_shearMatrix (k : ℤ) :
    (shearMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, k], ![0, 1]] := (rfl)

/-- Every shear matrix `shearMatrix k` belongs to `meridianParabolic`. -/
theorem shearMatrix_mem_meridianParabolic (k : ℤ) : shearMatrix k ∈ meridianParabolic :=
  meridianParabolicElement_mem 1 1 k

/-- The shear matrix `shearMatrix k` equals the identity matrix precisely when `k = 0`. -/
@[simp, grind =] theorem shearMatrix_eq_one_iff (k : ℤ) : shearMatrix k = 1 ↔ k = 0 := by
  refine ⟨fun h ↦ congrArg (fun M : GL (Fin 2) ℤ ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h, ?_⟩
  rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Non-triviality witness for `meridianParabolic`: `shearMatrix 1` is a non-identity element of
`meridianParabolic`. -/
theorem exists_ne_one_mem_meridianParabolic :
    ∃ A : GL (Fin 2) ℤ, A ≠ 1 ∧ A ∈ meridianParabolic :=
  ⟨shearMatrix 1, by simp, shearMatrix_mem_meridianParabolic 1⟩

/-- Negative witness for `meridianParabolic`: the coordinate-swap matrix
`Matrix.GeneralLinearGroup.swap ℤ 0 1` does not belong to `meridianParabolic`. -/
theorem swap_notMem_meridianParabolic :
    Matrix.GeneralLinearGroup.swap ℤ (0 : Fin 2) 1 ∉ meridianParabolic := by
  rw [mem_meridianParabolic_iff]; decide

/-- The coordinate-swap homeomorphism `q ↦ q.swap` of the boundary torus `Circle × Circle` admits
no continuous extension across `SolidTorus`. -/
theorem not_exists_continuousMap_boundaryInclusion_swap :
    ¬ ∃ ψ : C(SolidTorus, SolidTorus),
      ∀ q : Circle × Circle, ψ (boundaryInclusion q) = boundaryInclusion q.swap := by
  intro ⟨ψ, hψ⟩
  apply swap_notMem_meridianParabolic
  refine (exists_continuousMap_boundaryInclusion_torusHomeomorph_iff
    (Matrix.GeneralLinearGroup.swap ℤ (0 : Fin 2) 1)).mp ⟨ψ, fun q ↦ ?_⟩
  rw [Matrix.GeneralLinearGroup.torusHomeomorph_swap]
  simpa using hψ q

end SolidTorus

end PaperLib.LowDimTopology
