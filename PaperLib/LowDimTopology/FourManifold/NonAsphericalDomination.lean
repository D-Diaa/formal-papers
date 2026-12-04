/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.FourManifold.Geometry
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.QuotientGroup.Finite
import PaperLib.AlgebraicTopology.ClassifyingSpace.AsphericalFactorization
import PaperLib.AlgebraicTopology.ClassifyingSpace.Cohomology
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel
import PaperLib.Geometry.Euclidean.BieberbachLowDim
import PaperLib.Geometry.Riemannian.ProductIsometry
import PaperLib.GroupTheory.Geometric.SelbergTorsionFree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Non-Domination from Non-Aspherical Four-Geometries to Aspherical Manifolds

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that no closed connected oriented four-dimensional topological manifold modeled on a
non-aspherical four-dimensional geometry (`S⁴`, `ℂP²`, `S² × S²`, `S³ × ℝ`, `S² × ℝ²`, or
`S² × ℍ²`) admits a continuous map of nonzero topological degree into a closed connected oriented
four-manifold whose higher homotopy groups `π_k` (`k ≥ 2`) vanish.

## Main results

* `PaperLib.LowDimTopology.FourManifold.` +
  `subsingleton_classifyingSpace_singularCohomology_of_isCompact`:
  `H^4(BΓ; ℝ) = 0` for any properly discontinuous subgroup `Γ` of isometries of a compact
  four-geometry (`S⁴`, `ℂP²`, or `S² × S²`).
* `PaperLib.LowDimTopology.FourManifold.subsingleton_classifyingSpace_singularCohomology_s3ProdR`:
  `H^4(BΓ; ℝ) = 0` for any properly discontinuous subgroup `Γ ≤ Isom(S³ × ℝ)`.
* `PaperLib.LowDimTopology.FourManifold.subsingleton_classifyingSpace_singularCohomology_s2ProdR2`:
  `H^4(BΓ; ℝ) = 0` for any properly discontinuous cocompact subgroup `Γ ≤ Isom(S² × ℝ²)`.
* `PaperLib.LowDimTopology.FourManifold.subsingleton_classifyingSpace_singularCohomology_s2ProdH2`:
  `H^4(BΓ; ℝ) = 0` for any properly discontinuous cocompact subgroup `Γ ≤ Isom(S² × ℍ²)`.
* `PaperLib.LowDimTopology.FourManifold.` +
  `subsingleton_classifyingSpace_singularCohomology_of_not_isAspherical`:
  `H^4(BΓ; ℝ) = 0` for any properly discontinuous cocompact subgroup `Γ ≤ Isom(G.Space)` when
  `¬ G.IsAspherical`.
* `PaperLib.LowDimTopology.FourManifold.degree_eq_zero_of_hasGeometricStructure4D_nonAspherical`:
  every continuous map `f : C(M, N)` from a closed connected oriented 4-manifold `M` modeled on a
  non-aspherical 4-geometry into a closed connected oriented 4-manifold `N` with `π_k(N) = 0` for
  all `k ≥ 2` has topological degree `0`.

## References

* C. Neofytidis and W. Zhang, *Geometric structures, the Gromov order, Kodaira dimensions and
  simplicial volume*, Pacific J. Math. **315** (2021), 209–233, `doi:10.2140/pjm.2021.315.209`.
* J. A. Hillman, *Four-manifolds, geometries and knots*, Geom. Topol. Monogr. **5**, Geometry &
  Topology Publications, Coventry, 2002, `doi:10.48550/arxiv.math/0212142`.
* L. S. Charlap, *Bieberbach Groups and Flat Manifolds*, Universitext, Springer, New York, 1986,
  `doi:10.1007/978-1-4613-8687-2`.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics **87**, Springer-Verlag,
  New York, 1982, `doi:10.1007/978-1-4684-9327-6`.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin, 1999,
  `doi:10.1007/978-3-662-12494-9`.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **68**, Springer-Verlag, Berlin, 1972, `doi:10.1007/978-3-642-86426-1`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative MulAction Set TauCeti Topology
open PaperLib.AlgebraicTopology.ClassifyingSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

namespace PaperLib.LowDimTopology.FourManifold

section Helpers

private lemma subsingleton_classifyingSpace_singularCohomology_of_finite
    (G : Type) [Group G] [Finite G] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace G)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  have hunit : IsUnit (Nat.card G : ℝ) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact TauCeti.subsingleton_classifyingSpace_singularCohomology_of_isUnit_natCard ℝ ℝ hunit 3

private lemma subsingleton_classifyingSpace_singularCohomology_of_transfer
    {Γ Λ K : Type} [Group Γ] [Group Λ] [Group K]
    (proj : Γ →* Λ) (hproj : Function.Surjective proj) [Finite proj.ker]
    (H : Subgroup Λ) [H.FiniteIndex] (e : H ≃* K)
    (hK : Subsingleton ((TopCat.of (TauCeti.classifyingSpace K)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4)) :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  have hK_grp : Subsingleton (groupCohomology (Rep.trivial ℝ K ℝ) 4) :=
    (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology ℝ K ℝ 4).symm.toLinearEquiv
      |>.toEquiv.subsingleton
  have hker_e : Finite e.toMonoidHom.ker := by
    have : Subsingleton e.toMonoidHom.ker := ⟨fun a b ↦ Subtype.ext (e.injective (by
      have ha : e a.1 = 1 := a.2
      have hb : e b.1 = 1 := b.2
      exact ha.trans hb.symm))⟩
    infer_instance
  have hH_grp : Subsingleton (groupCohomology (Rep.trivial ℝ H ℝ) 4) :=
    PaperLib.GroupTheory.Geometric.subsingleton_groupCohomology_trivial_of_surjective_of_finite_ker
      e.toMonoidHom e.surjective 4 hK_grp
  have hΛ_grp : Subsingleton (groupCohomology (Rep.trivial ℝ Λ ℝ) 4) :=
    PaperLib.GroupTheory.Geometric.subsingleton_groupCohomology_trivial_of_finiteIndex H 4 hH_grp
  have hΓ_grp : Subsingleton (groupCohomology (Rep.trivial ℝ Γ ℝ) 4) :=
    PaperLib.GroupTheory.Geometric.subsingleton_groupCohomology_trivial_of_surjective_of_finite_ker
      proj hproj 4 hΛ_grp
  exact subsingleton_classifyingSpace_singularCohomology_real_of_groupCohomology Γ 4

private lemma finite_of_surjective_of_finite_ker
    {Γ Λ : Type*} [Group Γ] [Group Λ]
    (proj : Γ →* Λ) (hproj : Function.Surjective proj) [Finite proj.ker] [Finite Λ] :
    Finite Γ := by
  have hquot : Finite (Γ ⧸ proj.ker) :=
    Finite.of_equiv Λ (QuotientGroup.quotientKerEquivOfSurjective proj hproj).toEquiv.symm
  refine Finite.of_injective
    (α := Γ) (β := (Γ ⧸ proj.ker) × proj.ker)
    (fun γ ↦ (QuotientGroup.mk γ,
      ⟨(Quotient.out (QuotientGroup.mk γ : Γ ⧸ proj.ker))⁻¹ * γ,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk γ))⟩))
    fun γ₁ γ₂ h ↦ ?_
  have hq : (QuotientGroup.mk γ₁ : Γ ⧸ proj.ker) = QuotientGroup.mk γ₂ := congrArg Prod.fst h
  have hk : (Quotient.out (QuotientGroup.mk γ₁ : Γ ⧸ proj.ker))⁻¹ * γ₁ =
      (Quotient.out (QuotientGroup.mk γ₂ : Γ ⧸ proj.ker))⁻¹ * γ₂ :=
    congrArg (fun p : (Γ ⧸ proj.ker) × proj.ker ↦ p.2.1) h
  rw [hq] at hk
  exact mul_left_cancel hk

private lemma lorentzToLinearEquivHom_injective (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Function.Injective (fun g : TauCeti.OrthochronousLorentz V ↦ g.toEquiv.toLinearEquiv) := by
  intro g₁ g₂ h
  apply TauCeti.OrthochronousLorentz.ext
  intro v
  exact LinearEquiv.congr_fun h v

private def lorentzToLinearEquivHom (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    TauCeti.OrthochronousLorentz V →* ((ℝ × V) ≃ₗ[ℝ] (ℝ × V)) where
  toFun g := g.toEquiv.toLinearEquiv
  map_one' := LinearEquiv.ext fun v ↦ by
    change (1 : TauCeti.OrthochronousLorentz V) v = v
    simp
  map_mul' g₁ g₂ := LinearEquiv.ext fun v ↦ by
    change (g₁ * g₂) v = g₁ (g₂ v)
    rfl

private lemma compactSpace_orbitRel_quotient_of_finiteIndex_subgroup
    {G : Type*} [Group G] {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y]
    (Λ₀ Λ : Subgroup G) [(Λ₀.subgroupOf Λ).FiniteIndex]
    [CompactSpace (MulAction.orbitRel.Quotient Λ Y)] :
    CompactSpace (MulAction.orbitRel.Quotient Λ₀ Y) := by
  let qΛ : Y → MulAction.orbitRel.Quotient Λ Y := Quotient.mk (MulAction.orbitRel Λ Y)
  have hq_open : IsOpenMap qΛ := by
    intro U hU
    rw [isOpen_coinduced]
    have hpre : (qΛ ⁻¹' (qΛ '' U) : Set Y) = ⋃ g : Λ, (fun y ↦ g • y) '' U := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨u, hu, hqu⟩
        have horb : u ∈ MulAction.orbit Λ y := MulAction.orbitRel_apply.mp (Quotient.exact hqu)
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp horb
        exact ⟨g⁻¹, g • y, hu, by simp only [inv_smul_smul]⟩
      · rintro ⟨g, u, hu, rfl⟩
        exact ⟨u, hu, Quotient.sound
          (MulAction.orbitRel_apply.mpr ⟨g⁻¹, by simp only [inv_smul_smul]⟩)⟩
    change IsOpen (qΛ ⁻¹' (qΛ '' U))
    rw [hpre]
    exact isOpen_iUnion fun g ↦ hU.smul g
  have hK_cov : ∀ y : Y, ∃ K : Set Y, IsCompact K ∧ y ∈ interior K := fun y ↦
    let ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds y
    ⟨K, hKc, mem_interior_iff_mem_nhds.mpr hKn⟩
  choose Ky hKy_cpt hKy_int using hK_cov
  have hcover : (univ : Set (MulAction.orbitRel.Quotient Λ Y)) ⊆
      ⋃ y : Y, qΛ '' interior (Ky y) := by
    intro z _
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z
    exact mem_iUnion.mpr ⟨y, mem_image_of_mem qΛ (hKy_int y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ qΛ '' interior (Ky y))
    (fun y ↦ hq_open _ isOpen_interior) hcover
  let K : Set Y := ⋃ y ∈ s, Ky y
  have hK_cpt : IsCompact K := s.isCompact_biUnion fun y _ ↦ hKy_cpt y
  have hK_cov : ∀ y : Y, ∃ γ : Λ, ∃ x ∈ K, γ • x = y := fun y ↦ by
    have hy' := hs (mem_univ (qΛ y))
    simp only [mem_iUnion, exists_prop] at hy'
    obtain ⟨y₀, hy₀s, x, hx, hqx⟩ := hy'
    have horb : x ∈ MulAction.orbit Λ y := MulAction.orbitRel_apply.mp (Quotient.exact hqx)
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp horb
    refine ⟨γ⁻¹, x, mem_biUnion hy₀s (interior_subset hx), ?_⟩
    rw [← hγ, inv_smul_smul]
  let H : Subgroup Λ := Λ₀.subgroupOf Λ
  have : Finite (Λ ⧸ H) := inferInstance
  let _ : Fintype (Λ ⧸ H) := Fintype.ofFinite (Λ ⧸ H)
  let K' : Set Y := ⋃ c : Λ ⧸ H, (fun x : Y ↦ (Quotient.out c : Λ)⁻¹ • x) '' K
  have hK'_cpt : IsCompact K' :=
    isCompact_iUnion fun c ↦ hK_cpt.image (continuous_const_smul (Quotient.out c : Λ)⁻¹)
  let q₀ : Y → MulAction.orbitRel.Quotient Λ₀ Y := Quotient.mk (MulAction.orbitRel Λ₀ Y)
  have hq₀_surj : univ ⊆ q₀ '' K' := by
    intro z _
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z
    obtain ⟨γ, x, hxK, rfl⟩ := hK_cov y
    let c : Λ ⧸ H := QuotientGroup.mk γ⁻¹
    have hout : QuotientGroup.mk (Quotient.out c) = c := QuotientGroup.out_eq' c
    have hmemH : (Quotient.out c)⁻¹ * γ⁻¹ ∈ H := QuotientGroup.eq.mp hout
    let h : H := ⟨(Quotient.out c)⁻¹ * γ⁻¹, hmemH⟩
    have hγ_eq : γ = (h⁻¹ : Λ) * (Quotient.out c)⁻¹ := by
      have h1 : γ⁻¹ = (Quotient.out c) * (h : Λ) := by
        dsimp [h]
        group
      calc γ = (γ⁻¹)⁻¹ := (inv_inv γ).symm
        _ = ((Quotient.out c) * (h : Λ))⁻¹ := congrArg Inv.inv h1
        _ = (h⁻¹ : Λ) * (Quotient.out c)⁻¹ := mul_inv_rev _ _
    let h₀ : Λ₀ := ⟨(h⁻¹ : Λ).1, Subgroup.mem_subgroupOf.mp h⁻¹.2⟩
    refine ⟨(Quotient.out c)⁻¹ • x, mem_iUnion.mpr ⟨c, mem_image_of_mem _ hxK⟩, ?_⟩
    refine Quotient.sound (MulAction.orbitRel_apply.mpr ⟨h₀⁻¹, ?_⟩)
    change (h₀⁻¹ : Λ₀) • (γ • x) = (Quotient.out c : Λ)⁻¹ • x
    rw [Subgroup.smul_def, Subgroup.smul_def, Subgroup.smul_def, ← mul_smul]
    have hact : ((h₀⁻¹ : Λ₀) : G) * (γ : G) = ((Quotient.out c : Λ)⁻¹ : G) := by
      change (h₀.1)⁻¹ * γ.1 = (Quotient.out c).1⁻¹
      have hinv : (h₀.1)⁻¹ = (h : Λ).1 := by
        simp [h₀]
      rw [hinv, hγ_eq]
      change (h : Λ).1 * ((h⁻¹ : Λ).1 * (Quotient.out c)⁻¹.1) = (Quotient.out c)⁻¹.1
      rw [← mul_assoc]
      simp
    rw [hact]
    rfl
  have himg_cpt : IsCompact (q₀ '' K') := hK'_cpt.image continuous_quotient_mk'
  have huniv_cpt : IsCompact (univ : Set (MulAction.orbitRel.Quotient Λ₀ Y)) :=
    (eq_univ_of_univ_subset hq₀_surj).symm ▸ himg_cpt
  exact @CompactSpace.mk (MulAction.orbitRel.Quotient Λ₀ Y) _ huniv_cpt

end Helpers

/-! ### Four Geometric Regimes for `H^4(BΓ; ℝ) = 0` -/

/-- **Classifying-space cohomology vanishing for compact 4-geometries**: if `G.IsCompact`
(`S⁴`, `ℂP²`, `S² × S²`) and `Γ ≤ Isom(G.Space)` acts properly discontinuously on `G.Space`,
then `Γ` is finite and hence `H^4(BΓ; ℝ) = 0`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_of_isCompact
    {G : FourDimGeometry} (hG : G.IsCompact)
    (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  have : CompactSpace G.Space := FourDimGeometry.compactSpace_space_of_isCompact hG
  have hfin : Finite Γ := by
    have hset := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := Γ) (isCompact_univ : IsCompact (univ : Set G.Space))
      (isCompact_univ : IsCompact (univ : Set G.Space))
    have huniv : {γ : Γ | ((fun x : G.Space ↦ γ • x) '' univ ∩ univ).Nonempty} = univ := by
      ext γ
      obtain ⟨x₀⟩ := (inferInstance : Nonempty G.Space)
      simp only [mem_ofPred_eq, image_univ, inter_univ, mem_univ, iff_true]
      exact ⟨γ • x₀, ⟨x₀, rfl⟩⟩
    rw [huniv] at hset
    exact finite_univ_iff.mp hset
  exact subsingleton_classifyingSpace_singularCohomology_of_finite Γ

/-- **Classifying-space cohomology vanishing for `S³ × ℝ`**: for any properly discontinuous
subgroup `Γ ≤ Isom(S³ × ℝ)`, `H^4(BΓ; ℝ) = 0`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_s3ProdR
    {G : FourDimGeometry} (hG : G = .s3ProdR)
    (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  subst hG
  let S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S3 := TauCeti.connectedSpace_sphere 3
  have : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : Nonempty S3 := NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hS : ∀ (x : S3) (v : TangentSpace (𝓡 3) x),
      (leviCivitaConnection (𝓡 3) S3).ricciTensor x v v = ((3 : ℝ) - 1) * ‖v‖ ^ 2 :=
    fun x v ↦ PaperLib.Manifold.ricciTensor_sphere_self x v
  have hR : ∀ (y : ℝ) (w : TangentSpace 𝓘(ℝ, ℝ) y),
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor y w w = 0 * ‖w‖ ^ 2 :=
    fun y w ↦ by rw [PaperLib.Manifold.ricciTensor_euclidean_self, zero_mul]
  have hc : ((3 : ℝ) - 1) ≠ 0 := by norm_num
  let φ : Γ →* TauCeti.Isom 𝓘(ℝ, ℝ) ℝ :=
    (PaperLib.Manifold.isomProdSndHom hS hR hc).comp Γ.subtype
  let Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, ℝ) ℝ) := φ.range
  let proj : Γ →* Λ := φ.rangeRestrict
  have hproj : Function.Surjective proj := φ.rangeRestrict_surjective
  have hker : Finite proj.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact PaperLib.Manifold.finite_ker_isomProdSndHom_comp_subtype hS hR hc Γ
  have hpdΛ : ProperlyDiscontinuousSMul Λ ℝ :=
    PaperLib.Manifold.properlyDiscontinuousSMul_range_isomProdSndHom_comp_subtype hS hR hc Γ
  rcases PaperLib.Euclidean.bieberbach_oneDim_dichotomy Λ with hfinΛ | ⟨H, _, hHfi, ⟨e⟩⟩
  · have : Finite Λ := hfinΛ
    have : Finite Γ := finite_of_surjective_of_finite_ker proj hproj
    exact subsingleton_classifyingSpace_singularCohomology_of_finite Γ
  · exact subsingleton_classifyingSpace_singularCohomology_of_transfer proj hproj H e
      (subsingleton_classifyingSpace_singularCohomology_int (m := 4) (by decide))

/-- **Classifying-space cohomology vanishing for `S² × ℝ²`**: for any properly discontinuous
cocompact subgroup `Γ ≤ Isom(S² × ℝ²)`, `H^4(BΓ; ℝ) = 0`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_s2ProdR2
    {G : FourDimGeometry} (hG : G = .s2ProdR2)
    (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G.Space)] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  subst hG
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let E2 := EuclideanSpace ℝ (Fin 2)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S2 := TauCeti.connectedSpace_sphere 2
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : Nonempty S2 := NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hS : ∀ (x : S2) (v : TangentSpace (𝓡 2) x),
      (leviCivitaConnection (𝓡 2) S2).ricciTensor x v v = ((2 : ℝ) - 1) * ‖v‖ ^ 2 :=
    fun x v ↦ PaperLib.Manifold.ricciTensor_sphere_self x v
  have hE : ∀ (y : E2) (w : TangentSpace 𝓘(ℝ, E2) y),
      (leviCivitaConnection 𝓘(ℝ, E2) E2).ricciTensor y w w = 0 * ‖w‖ ^ 2 :=
    fun y w ↦ by rw [PaperLib.Manifold.ricciTensor_euclidean_self, zero_mul]
  have hc : ((2 : ℝ) - 1) ≠ 0 := by norm_num
  let φ : Γ →* TauCeti.Isom 𝓘(ℝ, E2) E2 :=
    (PaperLib.Manifold.isomProdSndHom hS hE hc).comp Γ.subtype
  let Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, E2) E2) := φ.range
  let proj : Γ →* Λ := φ.rangeRestrict
  have hproj : Function.Surjective proj := φ.rangeRestrict_surjective
  have hker : Finite proj.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact PaperLib.Manifold.finite_ker_isomProdSndHom_comp_subtype hS hE hc Γ
  have hpdΛ : ProperlyDiscontinuousSMul Λ E2 :=
    PaperLib.Manifold.properlyDiscontinuousSMul_range_isomProdSndHom_comp_subtype hS hE hc Γ
  have hcompΛ : CompactSpace (MulAction.orbitRel.Quotient Λ E2) :=
    PaperLib.Manifold.compactSpace_orbitRel_quotient_range_isomProdSndHom_comp_subtype hS hE hc Γ
  obtain ⟨H, _, hHfi, ⟨e⟩⟩ := PaperLib.Euclidean.bieberbach_twoDim_cocompact Λ
  exact subsingleton_classifyingSpace_singularCohomology_of_transfer proj hproj H e
    (subsingleton_classifyingSpace_singularCohomology_int_prod_int (m := 4) (by decide))

/-- **Classifying-space cohomology vanishing for `S² × ℍ²`**: for any properly discontinuous
cocompact subgroup `Γ ≤ Isom(S² × ℍ²)`, `H^4(BΓ; ℝ) = 0`. Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_s2ProdH2
    {G : FourDimGeometry} (hG : G = .s2ProdH2)
    (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G.Space)] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  subst hG
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let H2 := TauCeti.UpperHalfSpace ℝ
  let V := WithLp 2 (ℝ × ℝ)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S2 := TauCeti.connectedSpace_sphere 2
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : Nonempty S2 := NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hS : ∀ (x : S2) (v : TangentSpace (𝓡 2) x),
      (leviCivitaConnection (𝓡 2) S2).ricciTensor x v v = ((2 : ℝ) - 1) * ‖v‖ ^ 2 :=
    fun x v ↦ PaperLib.Manifold.ricciTensor_sphere_self x v
  have hH : ∀ (y : H2) (w : TangentSpace 𝓘(ℝ, V) y),
      (leviCivitaConnection 𝓘(ℝ, V) H2).ricciTensor y w w = (-1 : ℝ) * ‖w‖ ^ 2 :=
    fun y w ↦ PaperLib.Manifold.ricciTensor_upperHalfPlane_self y w
  have hc : ((2 : ℝ) - 1) ≠ (-1 : ℝ) := by norm_num
  let φ : Γ →* TauCeti.Isom 𝓘(ℝ, V) H2 :=
    (PaperLib.Manifold.isomProdSndHom hS hH hc).comp Γ.subtype
  let Λ : Subgroup (TauCeti.Isom 𝓘(ℝ, V) H2) := φ.range
  let proj : Γ →* Λ := φ.rangeRestrict
  have hproj : Function.Surjective proj := φ.rangeRestrict_surjective
  have hker : Finite proj.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact PaperLib.Manifold.finite_ker_isomProdSndHom_comp_subtype hS hH hc Γ
  have hpdΛ : ProperlyDiscontinuousSMul Λ H2 :=
    PaperLib.Manifold.properlyDiscontinuousSMul_range_isomProdSndHom_comp_subtype hS hH hc Γ
  have hcompΛ : CompactSpace (MulAction.orbitRel.Quotient Λ H2) :=
    PaperLib.Manifold.compactSpace_orbitRel_quotient_range_isomProdSndHom_comp_subtype hS hH hc Γ
  have : LocallyCompactSpace H2 := ChartedSpace.locallyCompactSpace V H2
  have hfgΛ : Group.FG Λ :=
    PaperLib.GroupTheory.Geometric.fg_of_properlyDiscontinuousSMul_of_compactSpace_quotient
      (Λ := Λ) (Y := H2)
  let emb : TauCeti.Isom 𝓘(ℝ, V) H2 →* ((ℝ × V) ≃ₗ[ℝ] (ℝ × V)) :=
    (lorentzToLinearEquivHom V).comp TauCeti.upperHalfSpaceIsomMulEquivLorentz.toMonoidHom
  have hemb_inj : Function.Injective emb :=
    (lorentzToLinearEquivHom_injective V).comp
      TauCeti.upperHalfSpaceIsomMulEquivLorentz.injective
  let Λ' : Subgroup ((ℝ × V) ≃ₗ[ℝ] (ℝ × V)) := Λ.map emb
  let eΛ : Λ ≃* Λ' := Subgroup.equivMapOfInjective Λ emb hemb_inj
  have hfgΛ' : Group.FG Λ' := Group.fg_of_surjective (f := eΛ.toMonoidHom) eΛ.surjective
  obtain ⟨H', _, hH'fi, hH'tors, _⟩ :=
    PaperLib.GroupTheory.Geometric.selberg_torsionFree_subgroup_linearEquiv Λ' hfgΛ'
  let H : Subgroup Λ := H'.comap eΛ.toMonoidHom
  have hHfi : H.FiniteIndex := by
    have hfinQ' : Finite (Λ' ⧸ H') := inferInstance
    let fQ : Λ ⧸ H → Λ' ⧸ H' := Quotient.lift (fun g ↦ QuotientGroup.mk (eΛ g)) fun a b hab ↦
      QuotientGroup.eq.mpr (by
        have h' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
        simpa only [H, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv] using h')
    have hinjQ : Function.Injective fQ := fun q₁ q₂ hq ↦
      Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦ QuotientGroup.eq.mpr (by
        have h' := QuotientGroup.eq.mp h
        simpa only [H, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv] using h')) hq
    have hfinQ : Finite (Λ ⧸ H) := Finite.of_injective fQ hinjQ
    exact ⟨Nat.card_pos.ne'⟩
  let eH : H ≃* H' :=
    { toFun := fun x ↦ ⟨eΛ x.1, x.2⟩
      invFun := fun y ↦ ⟨eΛ.symm y.1, show eΛ (eΛ.symm y.1) ∈ H' by simp⟩
      left_inv := fun x ↦ Subtype.ext (eΛ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eΛ.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eΛ _ _) }
  let Λ₀ : Subgroup (TauCeti.Isom 𝓘(ℝ, V) H2) := H.map Λ.subtype
  have hΛ₀_le : Λ₀ ≤ Λ := Subgroup.map_subtype_le H
  have hΛ₀_fi : (Λ₀.subgroupOf Λ).FiniteIndex := by
    have hsub : Λ₀.subgroupOf Λ = H := by
      ext x
      simp [Λ₀, Subgroup.mem_subgroupOf]
    rw [hsub]
    exact hHfi
  let eHΛ₀ : H ≃* Λ₀ := Subgroup.equivMapOfInjective H Λ.subtype Subtype.val_injective
  have hΛ₀_tors : IsMulTorsionFree Λ₀ := by
    let e : Λ₀ ≃* H' := eHΛ₀.symm.trans eH
    refine ⟨fun n hn a b hcomm hab ↦ e.injective ?_⟩
    have hcomm' : Commute (e a) (e b) := hcomm.map e.toMonoidHom
    have hab' : (e a) ^ n = (e b) ^ n := by rw [← map_pow, ← map_pow, hab]
    exact @IsMulTorsionFree.eq_of_pow_eq_pow_of_commute H' _ hH'tors n hn _ _ hcomm' hab'
  have hpdΛ₀ : ProperlyDiscontinuousSMul Λ₀ H2 := by
    refine ⟨fun {K L} hK hL ↦ ?_⟩
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Λ) hK hL
    let incl : Λ₀ → Λ := fun γ ↦ ⟨γ.1, hΛ₀_le γ.2⟩
    have hincl : Function.Injective incl := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : Λ ↦ z.1) h)
    refine (hfin.preimage (hincl.injOn)).subset ?_
    intro γ hγ
    exact hγ
  have hcompΛ₀ : CompactSpace (MulAction.orbitRel.Quotient Λ₀ H2) :=
    compactSpace_orbitRel_quotient_of_finiteIndex_subgroup Λ₀ Λ
  have hBGΛ₀ := subsingleton_classifyingSpace_singularCohomology_upperHalfSpace_quotient
    Λ₀ hΛ₀_tors (m := 4) (by decide)
  exact subsingleton_classifyingSpace_singularCohomology_of_transfer proj hproj H eHΛ₀ hBGΛ₀

/-- **Classifying-space cohomology vanishing for non-aspherical 4-geometries**: if `G` is a
non-aspherical four-dimensional geometry (`¬ G.IsAspherical`) and `Γ ≤ Isom(G.Space)` acts
properly discontinuously with compact orbit quotient `Γ \ G.Space`, then `H^4(BΓ; ℝ) = 0`.
Proved under standard Lean axioms. -/
theorem subsingleton_classifyingSpace_singularCohomology_of_not_isAspherical
    {G : FourDimGeometry} (hNA : ¬ G.IsAspherical)
    (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G.Space)] :
    Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) := by
  rw [FourDimGeometry.isAspherical_def, not_not] at hNA
  rcases hNA with hG | hG | hG | hG | hG | hG
  · exact subsingleton_classifyingSpace_singularCohomology_of_isCompact
      (hG ▸ FourDimGeometry.isCompact_s4) Γ
  · exact subsingleton_classifyingSpace_singularCohomology_of_isCompact
      (hG ▸ FourDimGeometry.isCompact_cp2) Γ
  · exact subsingleton_classifyingSpace_singularCohomology_of_isCompact
      (hG ▸ FourDimGeometry.isCompact_s2ProdS2) Γ
  · exact subsingleton_classifyingSpace_singularCohomology_s2ProdR2 hG Γ
  · exact subsingleton_classifyingSpace_singularCohomology_s3ProdR hG Γ
  · exact subsingleton_classifyingSpace_singularCohomology_s2ProdH2 hG Γ

/-! ### Main Degree-Zero Theorem and Non-Vacuity Witness -/

/-- **Non-domination from non-aspherical four-geometries to aspherical four-manifolds**: no closed
connected oriented four-manifold `M` modeled on a non-aspherical four-dimensional geometry `G`
(`S⁴`, `ℂP²`, `S² × S²`, `S² × ℝ²`, `S³ × ℝ`, or `S² × ℍ²`) admits a continuous map of nonzero
topological degree into a closed connected oriented four-manifold `N` with `π_k(N, y) = 0` for all
`k ≥ 2`. Proved unconditionally under standard Lean axioms. -/
theorem degree_eq_zero_of_hasGeometricStructure4D_nonAspherical
    {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    (oM : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (oN : TauCeti.HomologicalOrientation N (EuclideanSpace ℝ (Fin 4)) 4)
    {G : FourDimGeometry} (hM : HasGeometricStructure4D M G) (hNA : ¬ G.IsAspherical)
    (hN : ∀ k : ℕ, 2 ≤ k → ∀ y : N, Subsingleton (HomotopyGroup (Fin k) N y))
    (f : C(M, N)) :
    oM.degree oN finrank_euclideanSpace_fin f = 0 := by
  have _ : Nonempty M := inferInstance
  obtain ⟨Γ, hpd, hcancel, ⟨e⟩⟩ := (hasGeometricStructure4D_def M G).mp hM
  have : ProperlyDiscontinuousSMul Γ G.Space := hpd
  have : IsCancelSMul Γ G.Space := hcancel
  have : CompactSpace (MulAction.orbitRel.Quotient Γ G.Space) := e.compactSpace
  let p : G.Space → M := e.symm ∘ Quotient.mk (MulAction.orbitRel Γ G.Space)
  have hqm : Topology.IsQuotientMap p :=
    e.symm.isQuotientMap.comp isQuotientMap_quotient_mk'
  have hfib : ∀ x y : G.Space, p x = p y ↔ MulAction.orbitRel Γ G.Space x y := fun x y ↦ by
    simp only [p, Function.comp_apply, e.symm.injective.eq_iff]
    exact Quotient.eq
  have hp : IsQuotientCoveringMap p Γ :=
    hqm.isQuotientCoveringMap_of_properlyDiscontinuousSMul (fun {x y} ↦ hfib x y)
  have hBG : Subsingleton ((TopCat.of (TauCeti.classifyingSpace Γ)).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4) :=
    subsingleton_classifyingSpace_singularCohomology_of_not_isAspherical hNA Γ
  exact degree_eq_zero_of_subsingleton_classifyingSpace
    hp hN oM oN finrank_euclideanSpace_fin finrank_euclideanSpace_fin f hBG

section NonVacuity

private def e1111CLM :
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.fst.fst 0, p.fst.snd 0, p.snd.fst 0, p.snd.snd 0]
  invFun v :=
    ((WithLp.toLp 2 (fun _ ↦ v 0), WithLp.toLp 2 (fun _ ↦ v 1)),
     (WithLp.toLp 2 (fun _ ↦ v 2), WithLp.toLp 2 (fun _ ↦ v 3)))
  left_inv p := by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      · ext i; fin_cases i; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_fst)
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_fst)
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_snd)
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_snd))
  continuous_invFun :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ 0)).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ 1))).prodMk
    (((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ 2)).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ 3)))

private lemma charted_orientation_of_cle
    {E₀ M : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (I₀ : ModelWithCorners ℝ E₀ E₀) (hI₀ : ∀ x : E₀, I₀ x = x) [TopologicalSpace M]
    [ChartedSpace E₀ M] [IsManifold I₀ ∞ M] {n : ℕ}
    (e : E₀ ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (o : TauCeti.Manifold.Orientation I₀ M (Fin (n + 1))) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M,
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (n + 1))) _ _ (EuclideanSpace ℝ (Fin (n + 1))) _
        (𝓡 (n + 1)) ∞ M _ cs ∧
      Nonempty (@TauCeti.Manifold.Orientation (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) _ _ _ (𝓡 (n + 1)) _ M _ cs (Fin (n + 1)) _) := by
  let csE : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) E₀ :=
    e.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let csM : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M :=
    @ChartedSpace.comp (EuclideanSpace ℝ (Fin (n + 1))) _ E₀ _ M _ csE inferInstance
  have hr : Set.range (I₀ : E₀ → E₀) = Set.univ := Set.eq_univ_of_forall fun y ↦ ⟨y, hI₀ y⟩
  have hI₀s : ∀ y : E₀, I₀.symm y = y := fun y ↦ by
    rw [← hI₀ (I₀.symm y)]; exact I₀.right_inv (hr ▸ Set.mem_univ y)
  have he1 : (e ∘ I₀.symm : E₀ → _) = e := funext fun y ↦ congrArg e (hI₀s y)
  have he2 : (I₀ ∘ e.symm : _ → E₀) = e.symm := funext fun y ↦ hI₀ (e.symm y)
  let eDiff : Diffeomorph I₀ (𝓡 (n + 1)) E₀ (EuclideanSpace ℝ (Fin (n + 1))) ∞ :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := fun x ↦ by
        rw [contMDiffAt_iff]; refine ⟨e.continuous.continuousAt, ?_⟩
        change ContDiffWithinAt ℝ ∞ (e ∘ I₀.symm) (Set.range I₀) (I₀ x)
        rw [hr, contDiffWithinAt_univ, he1]; exact e.toContinuousLinearEquiv.contDiff.contDiffAt
      contMDiff_invFun := fun x ↦ by
        rw [contMDiffAt_iff]; refine ⟨e.symm.continuous.continuousAt, ?_⟩
        change ContDiffWithinAt ℝ ∞ (I₀ ∘ e.symm) (Set.range (𝓡 (n + 1))) x
        rw [show Set.range (𝓡 (n + 1) : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) = Set.univ from by simp, contDiffWithinAt_univ, he2]
        exact e.symm.toContinuousLinearEquiv.contDiff.contDiffAt }
  have hMan : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (n + 1))) _ _
      (EuclideanSpace ℝ (Fin (n + 1))) _ (𝓡 (n + 1)) ∞ M _ csM :=
    @Diffeomorph.isManifold_chartedSpaceComp ℝ _ E₀ _ _ E₀ _ I₀
      (EuclideanSpace ℝ (Fin (n + 1))) _ _ (EuclideanSpace ℝ (Fin (n + 1))) _
      (𝓡 (n + 1)) ∞ eDiff M _ inferInstance inferInstance
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M := csM
  have hid_eq : ∀ y : M, writtenInExtChartAt (𝓡 (n + 1)) I₀ y id =ᶠ[𝓝 (extChartAt (𝓡 (n + 1)) y y)]
      e.symm := fun y ↦ by
    let c := @chartAt (EuclideanSpace ℝ (Fin (n + 1))) _ M _ csM y
    let f := @chartAt E₀ _ M _ inferInstance y
    filter_upwards [c.open_target.mem_nhds (c.map_source (@mem_chart_source _ _ _ _ csM y))]
      with v hv
    have hfv : e.symm v ∈ f.target := by
      have htr : c = f.trans e.toHomeomorph.toOpenPartialHomeomorph := rfl
      rw [htr, OpenPartialHomeomorph.trans_target] at hv; exact hv.2
    change I₀ (f (f.symm (e.symm v))) = e.symm v; rw [f.right_inv hfv, hI₀]
  have hid_cont : ContMDiff (𝓡 (n + 1)) I₀ 1 (id : M → M) := fun y ↦ by
    rw [contMDiffAt_iff]; refine ⟨continuous_id.continuousAt, ?_⟩
    rw [show Set.range (𝓡 (n + 1) : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) = Set.univ from by simp, contDiffWithinAt_univ]
    exact (e.symm.toContinuousLinearEquiv.contDiff.contDiffAt.of_le
      le_top).congr_of_eventuallyEq (hid_eq y)
  have hid_inv : ∀ y : M, (mfderiv (𝓡 (n + 1)) I₀ (id : M → M) y).IsInvertible := fun y ↦ by
    have hmd : MDifferentiableAt (𝓡 (n + 1)) I₀ id y := (hid_cont y).mdifferentiableAt (by simp)
    rw [hmd.mfderiv, show Set.range (𝓡 (n + 1) : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) = Set.univ from by simp,
      fderivWithin_univ, (hid_eq y).fderiv_eq, e.symm.hasFDerivAt.fderiv]
    exact ⟨((tangentSpaceCastModel (𝓡 (n + 1)) y).trans e.symm).trans
      (tangentSpaceCastModel I₀ y).symm, by ext v; simp⟩
  have _ : IsManifold (𝓡 (n + 1)) 1 M := hMan.of_le (by simp)
  have _ : IsManifold I₀ 1 M := (inferInstance : IsManifold I₀ ∞ M).of_le (by simp)
  exact ⟨csM, hMan, ⟨o.pullback hid_cont hid_inv (by simp)⟩⟩

/-- Non-vacuity witness for `degree_eq_zero_of_hasGeometricStructure4D_nonAspherical`: every
continuous map from `S⁴` to the `4`-torus `(Circle × Circle) × (Circle × Circle)` has topological
degree `0`. -/
example :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
      (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N) (_ : ConnectedSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N)
      (oM : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
      (oN : TauCeti.HomologicalOrientation N (EuclideanSpace ℝ (Fin 4)) 4),
      ∀ f : C(M, N), oM.degree oN finrank_euclideanSpace_fin f = 0 := by
  let M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  let N := (Circle × Circle) × (Circle × Circle)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : ConnectedSpace M := TauCeti.connectedSpace_sphere 4
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let oM : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4 :=
    ((EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.orientation.sphereOrientation
      (n := 4)).toHomologicalOrientation finrank_euclideanSpace_fin
  let I₀ := ((𝓡 1).prod (𝓡 1)).prod ((𝓡 1).prod (𝓡 1))
  let csBase := @prodChartedSpace
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) _ (Circle × Circle) _
    (@prodChartedSpace (EuclideanSpace ℝ (Fin 1)) _ Circle _ inferInstance
      (EuclideanSpace ℝ (Fin 1)) _ Circle _ inferInstance)
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) _ (Circle × Circle) _
    (@prodChartedSpace (EuclideanSpace ℝ (Fin 1)) _ Circle _ inferInstance
      (EuclideanSpace ℝ (Fin 1)) _ Circle _ inferInstance)
  have hManBase : @IsManifold ℝ _ _ _ _ _ _ I₀ ∞ N _ csBase :=
    let : ChartedSpace _ N := csBase
    IsManifold.prod (Circle × Circle) (Circle × Circle)
  let oC : TauCeti.Manifold.Orientation (𝓡 1) Circle (Fin 1) :=
    Complex.basisOneI.orientation.sphereOrientation
  let oN0 : @TauCeti.Manifold.Orientation _ _ _ _ _ I₀ _ N _ csBase (Fin 4) _ :=
    let : ChartedSpace _ N := csBase
    ((oC.prod oC).prod (oC.prod oC)).reindex (finCongr (by decide))
  obtain ⟨csN, _, ⟨oN4⟩⟩ := @charted_orientation_of_cle _ N _ _ _ I₀ (fun _ ↦ rfl) _
    csBase hManBase 3 e1111CLM oN0
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N := csN
  let oN : TauCeti.HomologicalOrientation N (EuclideanSpace ℝ (Fin 4)) 4 :=
    oN4.toHomologicalOrientation finrank_euclideanSpace_fin
  have hN : ∀ k : ℕ, 2 ≤ k → ∀ y : N, Subsingleton (HomotopyGroup (Fin k) N y) := by
    intro k hk y
    have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have hc : ∀ z : Circle, Subsingleton (HomotopyGroup (Fin k) Circle z) := fun z ↦
      Circle.subsingleton_homotopyGroup (N := Fin k) z
    have h12 := (HomotopyGroup.prodEquiv (N := Fin k) y.fst.fst y.fst.snd).subsingleton
    have h34 := (HomotopyGroup.prodEquiv (N := Fin k) y.snd.fst y.snd.snd).subsingleton
    exact (HomotopyGroup.prodEquiv (N := Fin k) y.fst y.snd).subsingleton
  exact ⟨M, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, csN, oM, oN, fun f ↦
      degree_eq_zero_of_hasGeometricStructure4D_nonAspherical oM oN
        (hasGeometricStructure4D_space .s4) (by simp [FourDimGeometry.isAspherical_def]) hN f⟩

end NonVacuity

end FourManifold

end PaperLib.LowDimTopology

end
