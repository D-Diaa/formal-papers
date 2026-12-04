/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Slice.AmbientIsotopy
public import TauCeti.KnotTheory.Slice.ShakeGenus

import PaperLib.LowDimTopology.DehnSurgery.SeifertRealization
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Sphere

/-!
# Meridian Twist Framing Shift, Zero-Framed Neighborhoods, and the Zero-Shake Genus

This module develops the tubular-framing and symmetry theory of Akbulut's and Piccirillo's
`0`-shake genus in dimension three on top of `TauCeti.KnotTheory.Slice.ShakeGenus`,
`PaperLib.LowDimTopology.DehnSurgery.SeifertRealization`, and
`PaperLib.KnotTheory.Slice.AmbientIsotopy`, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Universal `0`-framed neighborhoods via meridian-disc twists**:
   reusing `TauCeti.IsSolidTorusNeighborhood.preferredSolidTorusMap` from
   `PaperLib.LowDimTopology.DehnSurgery.SeifertRealization` (twisting any solid-torus
   neighborhood by `-h.framingNumber h₁ h₂`), every `C²` or smooth knot in `S³` admits a
   `0`-framed solid-torus neighborhood unconditionally.
2. **Unconditional slice vanishing and symmetries of the `0`-shake genus**:
   every smoothly slice knot in `S³` bounds a `0`-shake surface of genus `0` and therefore has
   vanishing `0`-shake genus unconditionally. Transporting `0`-shake surfaces along damped sphere
   diffeotopies (`PaperLib.KnotTheory.Slice.ZeroShakeSurface.mapDiffeotopy`), ambient linear
   isometries (`PaperLib.KnotTheory.Slice.SmoothCircleEmbedding.mapLinearIsometryEquiv`), and smooth
   circle diffeomorphisms proves smooth ambient-isotopy invariance, reflection/mirror invariance,
   circle-diffeomorphism invariance, canonical descent to
   `PaperLib.KnotTheory.Slice.UnorientedSmoothCircleEmbedding.zeroShakeGenus`, and the unoriented
   non-slice witness under `TauCeti.PiccirilloShakeGenusTheorem`.

## Main definitions

* `PaperLib.KnotTheory.Slice.SmoothCircleEmbedding.mapLinearIsometryEquiv`: ambient transport of a
  smooth knot in a unit sphere along a linear isometry equivalence.
* `PaperLib.KnotTheory.Slice.ZeroShakeSurface.mapDiffeotopy`: transport of a `0`-shake surface
  along a smooth sphere diffeotopy via its damped closed-ball extension.
* `PaperLib.KnotTheory.Slice.UnorientedSmoothCircleEmbedding.zeroShakeGenus`: the `0`-shake genus
  of an unoriented smooth knot in `S³`.

## Main results

* `PaperLib.KnotTheory.Slice.exists_zeroFramed_isSolidTorusNeighborhood_of_contMDiff`,
  `PaperLib.KnotTheory.Slice.exists_zeroFramed_isSolidTorusNeighborhood`,
  `PaperLib.KnotTheory.Slice.exists_framingNumber_eq_zero_isSolidTorusNeighborhood`: universal
  existence of `0`-framed solid-torus neighborhoods for `C²` and smooth knots in `S³`.
* `PaperLib.KnotTheory.Slice.nonempty_zeroShakeSurface_of_isSmoothlySlice`,
  `PaperLib.KnotTheory.Slice.nonempty_zeroShakeSurface_greatCircle`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_eq_zero_of_isSmoothlySlice`,
  `PaperLib.KnotTheory.Slice.not_isSmoothlySlice_of_zeroShakeGenus_ne_zero`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_greatCircle`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_connectedSum_reverseMirror`: unconditional slice
  vanishing and examples.
* `PaperLib.KnotTheory.Slice.SmoothEmbedding.SmoothAmbientIsotopic.zeroShakeGenus_eq`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_mapLinearIsometryEquiv`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_reflection`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_mirror`,
  `PaperLib.KnotTheory.Slice.zeroShakeGenus_compDiffeomorph`,
  `PaperLib.KnotTheory.Slice.PiccirilloShakeGenusTheorem.exists_unoriented_not_isSmoothlySlice`,
  `PaperLib.KnotTheory.Slice.UnorientedSmoothCircleEmbedding.zeroShakeGenus_forgetOrientation`,
  `PaperLib.KnotTheory.Slice.UnorientedSmoothCircleEmbedding.zeroShakeGenus_congr_range`,
  `PaperLib.KnotTheory.Slice.UnorientedSmoothCircleEmbedding.zeroShakeGenus_greatCircle`:
  ambient-isotopy, orthogonal-reflection, mirror, and reparametrization invariance and unoriented
  `0`-shake genus API, together with
  `PaperLib.KnotTheory.Slice.UnorientedSmoothCircleEmbedding.IsSmoothlySlice.zeroShakeGenus_eq_zero`
  for smoothly slice unoriented knots.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, Chapters 1, 2, 8, and 9, ISBN 0-387-98254-X.
* D. Rolfsen, *Knots and Links* (1976), Mathematics Lecture Series 7, Publish or Perish, Chapter 9,
  ISBN 0-914098-16-0.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus* (1999), Graduate Studies in
  Mathematics 20, American Mathematical Society, Chapter 5, Sections 5.3–5.4, doi:10.1090/gsm/020,
  ISBN 0-8218-0994-6.
* S. Akbulut, *On 2-dimensional homology classes of 4-manifolds* (1977), Mathematical Proceedings
  of the Cambridge Philosophical Society 82, 99–106.
* L. Piccirillo, *Shake genus and slice genus* (2019), Geometry & Topology 23, 2665–2684,
  doi:10.2140/gt.2019.23.2665.

## Tags

knot theory, slice genus, zero-shake genus, solid torus neighborhood, Seifert framing,
ambient isotopy
-/

public section

noncomputable section

open CategoryTheory Limits Manifold Metric Module Set Topology TauCeti
open scoped ContDiff EuclideanSpace Manifold

namespace PaperLib.KnotTheory.Slice

/-! ### 1. Ambient linear isometry transport on smooth knots -/

namespace SmoothCircleEmbedding

section LinearIsometryEquiv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = n + 1)]

/-- Transport a smooth knot `K` in the unit sphere of `E` along a linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] F` to obtain the smooth knot `e ∘ K` in the unit sphere of `F`. -/
def mapLinearIsometryEquiv (K : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (e : E ≃ₗᵢ[ℝ] F) : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1) :=
  SmoothEmbedding.transDiffeomorph K (e.unitSphereDiffeomorph (n := n) (k := n) ∞)

/-- `mapLinearIsometryEquiv` is ambient transport along `e.unitSphereDiffeomorph ∞`. -/
theorem mapLinearIsometryEquiv_def
    (K : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (e : E ≃ₗᵢ[ℝ] F) :
    mapLinearIsometryEquiv K e =
      SmoothEmbedding.transDiffeomorph K (e.unitSphereDiffeomorph (n := n) (k := n) ∞) := by
  rfl

/-- Evaluating `mapLinearIsometryEquiv K e` at `z` yields `e (K z)` in the ambient space `F`. -/
@[simp, grind =]
theorem coe_mapLinearIsometryEquiv_apply
    (K : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (e : E ≃ₗᵢ[ℝ] F) (z : Circle) :
    (mapLinearIsometryEquiv K e z : F) = e (K z) := by
  rw [mapLinearIsometryEquiv_def, SmoothEmbedding.transDiffeomorph_apply,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]

/-- Transporting a smooth knot along the identity linear isometry equivalence leaves it
unchanged. -/
@[simp, grind =]
theorem mapLinearIsometryEquiv_refl
    (K : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    mapLinearIsometryEquiv K (_root_.LinearIsometryEquiv.refl ℝ E) = K :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext (coe_mapLinearIsometryEquiv_apply K _ z)

/-- Iterated ambient transport of a smooth knot along linear isometry equivalences agrees with
transport along their composition. -/
@[simp, grind =]
theorem mapLinearIsometryEquiv_trans {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [Fact (finrank ℝ G = n + 1)] (K : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (e : E ≃ₗᵢ[ℝ] F) (e' : F ≃ₗᵢ[ℝ] G) :
    mapLinearIsometryEquiv (mapLinearIsometryEquiv K e) e' =
      mapLinearIsometryEquiv K (e.trans e') :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by
    rw [coe_mapLinearIsometryEquiv_apply, coe_mapLinearIsometryEquiv_apply,
      coe_mapLinearIsometryEquiv_apply, LinearIsometryEquiv.trans_apply]

/-- Orientation reversal commutes with ambient transport along a linear isometry equivalence. -/
@[simp, grind =]
theorem reverse_mapLinearIsometryEquiv
    (K : TauCeti.SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (e : E ≃ₗᵢ[ℝ] F) :
    (mapLinearIsometryEquiv K e).reverse = mapLinearIsometryEquiv K.reverse e :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext (by
    simp only [TauCeti.SmoothCircleEmbedding.reverse_apply, coe_mapLinearIsometryEquiv_apply])

end LinearIsometryEquiv

end SmoothCircleEmbedding

/-! ### 2. Universal zero-framed neighborhoods and properties of the zero-shake genus -/

section ZeroShakeGenus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 3 + 1)]

/-- Every `C²` embedded circle `f : Circle → sphere (0 : E) 1` in `S³` admits a solid-torus
neighborhood inside any prescribed neighborhood `U ∈ 𝓝ˢ (range f)` whose push-off longitude is
null-homologous in `(range f)ᶜ` (framing number `0`). -/
theorem exists_zeroFramed_isSolidTorusNeighborhood_of_contMDiff
    {f : Circle → sphere (0 : E) 1} (hf : ContMDiff (𝓡 1) (𝓡 3) 2 f)
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 3) f z))
    (hinj : Function.Injective f) {U : Set (sphere (0 : E) 1)} (hU : U ∈ 𝓝ˢ (Set.range f)) :
    ∃ Ψ : SolidTorus → sphere (0 : E) 1, ∃ hΨ : IsSolidTorusNeighborhood f Ψ,
      Set.range Ψ ⊆ U ∧ hΨ.boundaryHomologyMap (hΨ.framedBoundaryTorus.basis 1) = 0 := by
  obtain ⟨Φ, hΦ, hΦU⟩ := exists_isSolidTorusNeighborhood_sphere hf himm hinj hU
  have h₁ := isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    (Fact.out : finrank ℝ E = 3 + 1) (by norm_num : 1 ≠ 3)
  have h₂ := isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    (Fact.out : finrank ℝ E = 3 + 1) (by norm_num : 2 ≠ 3)
  refine ⟨hΦ.preferredSolidTorusMap h₁ h₂,
    hΦ.isSolidTorusNeighborhood_preferredSolidTorusMap h₁ h₂, ?_,
    hΦ.boundaryHomologyMap_preferredSolidTorusMap_basis_one h₁ h₂⟩
  rw [hΦ.preferredSolidTorusMap_def, Set.range_comp]
  exact (Set.image_subset_range _ _).trans hΦU

/-- Every smooth knot `K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)` in `S³` admits a
solid-torus neighborhood whose push-off longitude is null-homologous in `(range K)ᶜ`. -/
theorem exists_zeroFramed_isSolidTorusNeighborhood
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)) :
    ∃ Ψ : SolidTorus → sphere (0 : E) 1, ∃ hΨ : IsSolidTorusNeighborhood K Ψ,
      hΨ.boundaryHomologyMap (hΨ.framedBoundaryTorus.basis 1) = 0 := by
  obtain ⟨Ψ, hΨ, -, hl⟩ := exists_zeroFramed_isSolidTorusNeighborhood_of_contMDiff
    (K.contMDiff.of_le (by simp)) (K.isImmersion.mfderiv_injective (by simp))
    K.isEmbedding.injective Filter.univ_mem
  exact ⟨Ψ, hΨ, hl⟩

/-- Every smooth knot `K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)` in `S³` admits a
solid-torus neighborhood with framing number `0`. -/
theorem exists_framingNumber_eq_zero_isSolidTorusNeighborhood
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1))
    (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : E) 1))))
    (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : E) 1)))) :
    ∃ Ψ : SolidTorus → sphere (0 : E) 1, ∃ hΨ : IsSolidTorusNeighborhood K Ψ,
      hΨ.framingNumber h₁ h₂ = 0 := by
  obtain ⟨Ψ, hΨ, hl⟩ := exists_zeroFramed_isSolidTorusNeighborhood K
  exact ⟨Ψ, hΨ, (hΨ.framingNumber_eq_zero_iff h₁ h₂).2 hl⟩

/-- Every smoothly slice knot `K` in `S³` bounds a `0`-shake surface. -/
theorem nonempty_zeroShakeSurface_of_isSmoothlySlice
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)} (h : IsSmoothlySlice K) :
    Nonempty (TauCeti.ZeroShakeSurface K) := by
  obtain ⟨Φ, hΦ⟩ := h.elim
  obtain ⟨Ψ, hΨ, hl⟩ := exists_zeroFramed_isSolidTorusNeighborhood K
  exact ⟨hΦ.toZeroShakeSurface hΨ hl⟩

/-- Every equatorial great circle in `S³` bounds a `0`-shake surface. -/
theorem nonempty_zeroShakeSurface_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    Nonempty (TauCeti.ZeroShakeSurface (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι)) :=
  nonempty_zeroShakeSurface_of_isSmoothlySlice (isSmoothlySlice_greatCircle ι)

/-- Every smoothly slice knot `K` in `S³` has `0`-shake genus `0` unconditionally (without
assuming a `0`-framed solid-torus neighborhood in advance). -/
theorem zeroShakeGenus_eq_zero_of_isSmoothlySlice
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)} (h : IsSmoothlySlice K) :
    zeroShakeGenus K = 0 := by
  obtain ⟨Ψ, hΨ, hl⟩ := exists_zeroFramed_isSolidTorusNeighborhood K
  exact h.zeroShakeGenus_eq_zero hΨ hl

/-- Nonvanishing of `zeroShakeGenus K` obstructs smooth sliceness of `K` in `D⁴`. -/
theorem not_isSmoothlySlice_of_zeroShakeGenus_ne_zero
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)} (h : zeroShakeGenus K ≠ 0) :
    ¬ IsSmoothlySlice K :=
  fun hs ↦ h (zeroShakeGenus_eq_zero_of_isSmoothlySlice hs)

/-- Every equatorial great circle in `S³` has `0`-shake genus `0`. -/
@[scoped simp, scoped grind =]
theorem zeroShakeGenus_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    zeroShakeGenus (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι) = 0 :=
  zeroShakeGenus_eq_zero_of_isSmoothlySlice (isSmoothlySlice_greatCircle ι)

/-- Every connected sum `K # reverseMirror ι K` in connected-sum position in `S³` has `0`-shake
genus `0`. -/
@[scoped simp, scoped grind =]
theorem zeroShakeGenus_connectedSum_reverseMirror {ι : ℂ →ₗᵢ[ℝ] E}
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (h : TauCeti.SmoothCircleEmbedding.IsConnectedSumPosition ι K) :
    zeroShakeGenus
      (TauCeti.SmoothCircleEmbedding.connectedSum K
        (TauCeti.SmoothCircleEmbedding.reverseMirror ι K) h h.reverseMirror) = 0 :=
  zeroShakeGenus_eq_zero_of_isSmoothlySlice
    (TauCeti.SmoothCircleEmbedding.isSmoothlySlice_connectedSum_reverseMirror h)

/-- Transporting a knot in `S³` by any ambient linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F`
(including any orthogonal reflection) preserves its `0`-shake genus. -/
@[simp, grind =]
theorem zeroShakeGenus_mapLinearIsometryEquiv {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fact (finrank ℝ F = 3 + 1)]
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)) (e : E ≃ₗᵢ[ℝ] F) :
    zeroShakeGenus (SmoothCircleEmbedding.mapLinearIsometryEquiv K e) = zeroShakeGenus K :=
  zeroShakeGenus_congr_linearIsometryEquiv e
    (SmoothCircleEmbedding.coe_mapLinearIsometryEquiv_apply K e)

/-- Reflecting a knot in `S³` across any orthogonal complement `Uᗮ` of a complete subspace `U ≤ E`
preserves its `0`-shake genus. -/
@[grind =]
theorem zeroShakeGenus_reflection (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)) :
    zeroShakeGenus (SmoothCircleEmbedding.mapLinearIsometryEquiv K U.reflection) =
      zeroShakeGenus K :=
  zeroShakeGenus_mapLinearIsometryEquiv K U.reflection

end ZeroShakeGenus

section MirrorShakeGenus

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Mirroring a knot in `S³ ⊆ ℝ⁴` preserves its `0`-shake genus. -/
@[scoped simp, scoped grind =]
theorem zeroShakeGenus_mirror
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    zeroShakeGenus K.mirror = zeroShakeGenus K :=
  zeroShakeGenus_congr_linearIsometryEquiv _ K.coe_mirror_apply

/-- Under **Piccirillo's theorem**, there exists an unoriented smooth knot in `S³ ⊆ ℝ⁴` with
positive smooth slice genus that is not smoothly slice. -/
theorem PiccirilloShakeGenusTheorem.exists_unoriented_not_isSmoothlySlice
    (h : TauCeti.PiccirilloShakeGenusTheorem) :
    ∃ u : TauCeti.UnorientedSmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      0 < u.sliceGenus ∧ ¬ u.IsSmoothlySlice := by
  obtain ⟨K, -, hpos, hns⟩ := h.exists_not_isSmoothlySlice
  refine ⟨K.forgetOrientation, ?_, ?_⟩
  · rwa [TauCeti.UnorientedSmoothCircleEmbedding.sliceGenus_forgetOrientation]
  · rwa [TauCeti.UnorientedSmoothCircleEmbedding.isSmoothlySlice_forgetOrientation]

end MirrorShakeGenus

/-! ### 3. Diffeotopy transport, reparametrization invariance, and unoriented zero-shake genus -/

section ShakeIsotopyAndUnoriented

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 3 + 1)]

/-- Transport a `0`-shake surface `S` for `K` along a smooth diffeotopy `Φ` of `S³` carrying `K` to
`K'`, via `Φ.closedBallDiffeomorph` on `D⁴` and `Φ.final` on the `0`-framed solid torus in `S³`. -/
@[expose] def ZeroShakeSurface.mapDiffeotopy
    {K K' : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (S : TauCeti.ZeroShakeSurface K) (Φ : Diffeotopy (𝓡 3) ∞ (sphere (0 : E) 1))
    (hK' : ∀ z, Φ.final (K z) = K' z) :
    TauCeti.ZeroShakeSurface K' where
  carrier := S.carrier
  toFun := Φ.closedBallDiffeomorph ∘ S.toFun
  isSmoothEmbedding :=
    isSmoothEmbedding_diffeomorph_comp S.isSmoothEmbedding Φ.closedBallDiffeomorph
  preimage_boundary := by
    rw [← S.preimage_boundary]
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, boundary_closedBall,
      mem_sphere_zero_iff_norm, Diffeotopy.norm_closedBallDiffeomorph]
  solidTorus := Φ.final ∘ S.solidTorus
  isSolidTorusNeighborhood := by
    have hK : ⇑K' = Φ.final ∘ K := funext fun z ↦ (hK' z).symm
    exact hK ▸ S.isSolidTorusNeighborhood.comp Φ.final.toHomeomorph.isOpenEmbedding
  boundaryHomologyMap_longitude := by
    have hmaps (x : ↥(Set.range K)ᶜ) : Φ.final x ∈ (Set.range K')ᶜ := by
      rintro ⟨z, hz⟩
      exact x.2 ⟨z, Φ.final.injective ((hK' z).trans hz)⟩
    exact S.isSolidTorusNeighborhood.boundaryHomologyMap_basis_one_eq_zero_of_map _
      (ContinuousMap.id Circle)
      ⟨fun x ↦ ⟨Φ.final x, hmaps x⟩, (Φ.final.continuous.comp continuous_subtype_val).subtype_mk _⟩
      (fun _ _ hx ↦ congrArg Φ.final hx) S.boundaryHomologyMap_longitude
  parallels := S.parallels
  norm_lt_one_of_mem_parallels := S.norm_lt_one_of_mem_parallels
  boundaryMap := S.boundaryMap
  solidTorus_boundaryMap x := by
    have hSx : S.toFun x =
        ⟨S.solidTorus (S.boundaryMap x),
          sphere_subset_closedBall (S.solidTorus (S.boundaryMap x)).2⟩ :=
      Subtype.ext (S.solidTorus_boundaryMap x).symm
    rw [Function.comp_apply, Function.comp_apply, hSx, Φ.coe_closedBallDiffeomorph_sphere]
  range_boundaryMap := S.range_boundaryMap
  map_ker_eq_top := S.map_ker_eq_top

/-- Transporting a `ZeroShakeSurface` along a sphere diffeotopy preserves its carrier surface. -/
@[simp, grind =]
theorem ZeroShakeSurface.carrier_mapDiffeotopy
    {K K' : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (S : TauCeti.ZeroShakeSurface K) (Φ : Diffeotopy (𝓡 3) ∞ (sphere (0 : E) 1))
    (hK' : ∀ z, Φ.final (K z) = K' z) :
    (ZeroShakeSurface.mapDiffeotopy S Φ hK').carrier = S.carrier :=
  rfl

/-- Transporting a `ZeroShakeSurface` along a sphere diffeotopy preserves its parallel curves
data. -/
@[simp, grind =]
theorem ZeroShakeSurface.parallels_mapDiffeotopy
    {K K' : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (S : TauCeti.ZeroShakeSurface K) (Φ : Diffeotopy (𝓡 3) ∞ (sphere (0 : E) 1))
    (hK' : ∀ z, Φ.final (K z) = K' z) :
    (ZeroShakeSurface.mapDiffeotopy S Φ hK').parallels = S.parallels :=
  rfl

/-- Transporting a `ZeroShakeSurface` along a sphere diffeotopy preserves its genus. -/
@[simp, grind =]
theorem ZeroShakeSurface.genus_mapDiffeotopy
    {K K' : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (S : TauCeti.ZeroShakeSurface K) (Φ : Diffeotopy (𝓡 3) ∞ (sphere (0 : E) 1))
    (hK' : ∀ z, Φ.final (K z) = K' z) :
    (ZeroShakeSurface.mapDiffeotopy S Φ hK').genus = S.genus := by
  rw [TauCeti.ZeroShakeSurface.genus_def, TauCeti.ZeroShakeSurface.genus_def]
  rfl

/-- Smoothly ambient isotopic knots in `S³` have equal `0`-shake genus. -/
theorem SmoothEmbedding.SmoothAmbientIsotopic.zeroShakeGenus_eq
    {K K' : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (h : K.SmoothAmbientIsotopic K') :
    zeroShakeGenus K = zeroShakeGenus K' := by
  obtain ⟨Φ, hΦ⟩ := TauCeti.SmoothEmbedding.smoothAmbientIsotopic_def.1 h
  obtain ⟨Φ', hΦ'⟩ := TauCeti.SmoothEmbedding.smoothAmbientIsotopic_def.1 h.symm
  refine le_antisymm (le_zeroShakeGenus_iff.2 fun S ↦ ?_) (le_zeroShakeGenus_iff.2 fun S ↦ ?_)
  · rw [← ZeroShakeSurface.genus_mapDiffeotopy S Φ' hΦ']
    exact zeroShakeGenus_le_genus (ZeroShakeSurface.mapDiffeotopy S Φ' hΦ')
  · rw [← ZeroShakeSurface.genus_mapDiffeotopy S Φ hΦ]
    exact zeroShakeGenus_le_genus (ZeroShakeSurface.mapDiffeotopy S Φ hΦ)

/-- Precomposing a knot in `S³` with any smooth self-diffeomorphism of `Circle` preserves its
`0`-shake genus. -/
@[scoped simp, scoped grind =]
theorem zeroShakeGenus_compDiffeomorph
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1))
    (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    zeroShakeGenus (K.compDiffeomorph σ) = zeroShakeGenus K :=
  zeroShakeGenus_congr_range (SmoothEmbedding.range_compDiffeomorph K σ)

namespace UnorientedSmoothCircleEmbedding

/-- The **`0`-shake genus** of an unoriented smooth knot in `S³`. -/
def zeroShakeGenus
    (u : TauCeti.UnorientedSmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)) : ℕ∞ :=
  ⨅ K : {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1) // K.forgetOrientation = u},
    TauCeti.zeroShakeGenus K.1

/-- Unfolding formula for `UnorientedSmoothCircleEmbedding.zeroShakeGenus`. -/
theorem zeroShakeGenus_def
    (u : TauCeti.UnorientedSmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)) :
    zeroShakeGenus u =
      ⨅ K :
          {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1) // K.forgetOrientation = u},
        TauCeti.zeroShakeGenus K.1 := by
  rfl

/-- The `0`-shake genus of `K.forgetOrientation` equals the `0`-shake genus of `K`. -/
@[simp, grind =]
theorem zeroShakeGenus_forgetOrientation
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)) :
    zeroShakeGenus K.forgetOrientation = TauCeti.zeroShakeGenus K :=
  TauCeti.UnorientedSmoothCircleEmbedding.iInf_forgetOrientation_eq
    TauCeti.zeroShakeGenus (fun _ ↦ zeroShakeGenus_reverse) K

/-- Unoriented smooth knots in `S³` with the same image have equal `0`-shake genus. -/
theorem zeroShakeGenus_congr_range
    {u u' : TauCeti.UnorientedSmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (h : u.range = u'.range) :
    zeroShakeGenus u = zeroShakeGenus u' :=
  TauCeti.UnorientedSmoothCircleEmbedding.iInf_forgetOrientation_congr_range
    TauCeti.zeroShakeGenus TauCeti.zeroShakeGenus_congr_range h

/-- Every smoothly slice unoriented smooth knot in `S³` has `0`-shake genus `0`. -/
theorem IsSmoothlySlice.zeroShakeGenus_eq_zero
    {u : TauCeti.UnorientedSmoothCircleEmbedding (𝓡 3) (sphere (0 : E) 1)}
    (h : u.IsSmoothlySlice) :
    zeroShakeGenus u = 0 := by
  revert h
  refine u.inductionOn fun K ↦ ?_
  rw [TauCeti.UnorientedSmoothCircleEmbedding.isSmoothlySlice_forgetOrientation,
    zeroShakeGenus_forgetOrientation]
  exact zeroShakeGenus_eq_zero_of_isSmoothlySlice

/-- Every unoriented equatorial great circle in `S³` has `0`-shake genus `0`. -/
@[grind =]
theorem zeroShakeGenus_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    zeroShakeGenus (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι).forgetOrientation = 0 :=
  IsSmoothlySlice.zeroShakeGenus_eq_zero
    (TauCeti.UnorientedSmoothCircleEmbedding.isSmoothlySlice_greatCircle ι)

end UnorientedSmoothCircleEmbedding

end ShakeIsotopyAndUnoriented

end PaperLib.KnotTheory.Slice
