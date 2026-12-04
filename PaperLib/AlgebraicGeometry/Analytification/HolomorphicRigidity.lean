module

public import PaperLib.AlgebraicGeometry.Analytification.Affine
public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import Mathlib.Analysis.Complex.AbsMax

/-!
# Affine Comparison Compatibility and Compact Holomorphic Rigidity

This module establishes compatibility between the topological analytification of affine space and
the locally ringed space analytification comparison morphism on $\mathbb{C}^n$, followed by compact
holomorphic rigidity on connected compact boundaryless complex manifolds.

First, for any commutative ring $K$ and index type $n$, we construct the coordinate bijection
`(Spec (.of (MvPolynomial n K))).Analytification K ≃ (n → K)` and, over a $T_1$ topological field
$K$ with continuous ring operations and continuous nonzero inversion, the canonical homeomorphism
`(Spec (.of (MvPolynomial n K))).Analytification K ≃ₜ (n → K)`, showing that it intertwines
`AffineSpace.analytificationHomeomorph` along `AffineSpace.SpecIso`. Over $\mathbb{C}$, we prove
that the underlying map `(complexAffineSpaceComparison n).base` sends every $z \in \mathbb{C}^n$ to
the maximal ideal $\ker(\mathrm{ev}_z)$ and agrees with `Scheme.Analytification.toScheme` under
both `Spec.mvPolynomialAnalytificationHomeomorph` and `AffineSpace.SpecIso`.

Second, for a connected compact boundaryless complex manifold $M$ modelled on a complex normed
space $E$, we prove via the maximum modulus principle in holomorphic charts that every holomorphic
map $f : M \to \mathbb{C}$ is constant. When $E$ is finite-dimensional, every global section of
`holomorphicLocallyRingedSpace E M` is constant, so the constant-section morphism
`holomorphicConstSectionHom E M : CommRingCat.of ℂ ⟶ Γ(holomorphicLocallyRingedSpace E M, ⊤)` is
bijective and an isomorphism in `CommRingCat`, packaged explicitly as
`holomorphicGlobalSectionsRingEquiv`.

## Main declarations

- `AlgebraicGeometry.AffineSpace.instIsOverSpecIsoHom`,
  `AlgebraicGeometry.AffineSpace.instIsOverSpecIsoInv`: `AffineSpace.SpecIso` is an isomorphism
  over `Spec K`.
- `AlgebraicGeometry.Spec.mvPolynomialAnalytificationEquiv`: canonical bijection
  `(Spec (.of (MvPolynomial n K))).Analytification K ≃ (n → K)`.
- `AlgebraicGeometry.Spec.mvPolynomialAnalytificationHomeomorph`: canonical homeomorphism
  `(Spec (.of (MvPolynomial n K))).Analytification K ≃ₜ (n → K)`.
- `AlgebraicGeometry.Spec.mvPolynomialAnalytificationHomeomorph_eq_specIso`: compatibility of
  `Spec.mvPolynomialAnalytificationHomeomorph` with `AffineSpace.SpecIso` and
  `AffineSpace.analytificationHomeomorph`.
- `AlgebraicGeometry.Spec.asIdeal_toScheme_analytificationEquivAlgHom_symm`: over a field `K`,
  `toScheme` sends `Spec.analytificationEquivAlgHom.symm φ` to `RingHom.ker φ.toRingHom`.
- `AlgebraicGeometry.complexAffineSpaceComparison_base_asIdeal`: `(complexAffineSpaceComparison n)`
  sends `z : Fin n → ℂ` to the prime point with ideal `RingHom.ker (MvPolynomial.eval z)`.
- `AlgebraicGeometry.complexAffineSpaceComparison_base_eq_toScheme`,
  `AlgebraicGeometry.complexAffineSpaceComparison_base_eq_specIso_toScheme`,
  `AlgebraicGeometry.specIso_inv_complexAffineSpaceComparison_base_eq_toScheme`: compatibility of
  `(complexAffineSpaceComparison n).base` with `Scheme.Analytification.toScheme`.
- `AlgebraicGeometry.eq_const_of_mdifferentiable_of_compactSpace`: every holomorphic map
  `f : M → ℂ` on a connected compact boundaryless complex manifold is constant.
- `AlgebraicGeometry.exists_holomorphicConstSectionHom_eq`: every global holomorphic section on a
  connected compact boundaryless complex manifold is constant.
- `AlgebraicGeometry.bijective_holomorphicConstSectionHom`,
  `AlgebraicGeometry.instIsIsoHolomorphicConstSectionHom`: `holomorphicConstSectionHom E M` is
  bijective and an isomorphism in `CommRingCat`.
- `AlgebraicGeometry.holomorphicGlobalSectionsRingEquiv`: explicit ring isomorphism
  `ℂ ≃+* (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤)`.
- `AlgebraicGeometry.projectiveLine_rigidity_witness`,
  `AlgebraicGeometry.noncompact_holomorphic_nonconstant_witness`,
  `AlgebraicGeometry.disconnected_compact_holomorphic_nonconstant_witness`: non-vacuity and
  sharpness witnesses for compact holomorphic rigidity.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology
open scoped ContDiff Manifold

namespace AlgebraicGeometry

/-! ### 1. Compatibility of topological and ringed-space analytification on affine space -/

section PolynomialAnalytification

universe u

namespace AffineSpace

/-- The canonical isomorphism `𝔸(n; Spec K) ≅ Spec (MvPolynomial n K)` is a morphism over
`Spec K` in the forward direction. -/
instance instIsOverSpecIsoHom {K : Type u} [CommRing K] (n : Type u) :
    Scheme.Hom.IsOver (AffineSpace.SpecIso n (.of K)).hom (Spec (.of K)) where
  comp_over := by
    rw [← Iso.eq_inv_comp, AffineSpace.SpecIso_inv_over, specOverSpec_over]
    rfl

/-- The canonical isomorphism `𝔸(n; Spec K) ≅ Spec (MvPolynomial n K)` is a morphism over
`Spec K` in the inverse direction. -/
instance instIsOverSpecIsoInv {K : Type u} [CommRing K] (n : Type u) :
    Scheme.Hom.IsOver (AffineSpace.SpecIso n (.of K)).inv (Spec (.of K)) where
  comp_over := by
    rw [AffineSpace.SpecIso_inv_over, specOverSpec_over]
    rfl

end AffineSpace

namespace Spec

/-- Over any commutative ring `K`, the `K`-points of `Spec (MvPolynomial n K)` over `Spec K` are
canonically in bijection with coordinate tuples `n → K` via evaluation at the variables
`MvPolynomial.X i`. -/
noncomputable def mvPolynomialAnalytificationEquiv (K : Type u) [CommRing K] (n : Type u) :
    (Spec (.of (MvPolynomial n K))).Analytification K ≃ (n → K) where
  toFun p i := p.evalTop ((Scheme.ΓSpecIso (.of (MvPolynomial n K))).inv (MvPolynomial.X i))
  invFun v := Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)
  left_inv p := by
    apply Spec.analytificationEquivAlgHom.injective
    rw [Equiv.apply_symm_apply]
    ext i
    rw [MvPolynomial.aeval_X, Spec.analytificationEquivAlgHom_apply]
  right_inv v := by
    ext i
    dsimp only
    rw [← Spec.analytificationEquivAlgHom_apply, Equiv.apply_symm_apply, MvPolynomial.aeval_X]

/-- The `i`-th coordinate of `mvPolynomialAnalytificationEquiv K n p` is the global section
evaluation of `p` at the variable `MvPolynomial.X i`. -/
@[simp, grind =]
theorem mvPolynomialAnalytificationEquiv_apply {K : Type u} [CommRing K] {n : Type u}
    (p : (Spec (.of (MvPolynomial n K))).Analytification K) (i : n) :
    mvPolynomialAnalytificationEquiv K n p i =
      p.evalTop ((Scheme.ΓSpecIso (.of (MvPolynomial n K))).inv (MvPolynomial.X i)) := (rfl)

/-- The inverse of `mvPolynomialAnalytificationEquiv K n` sends a coordinate tuple `v : n → K` to
the `K`-point associated to `MvPolynomial.aeval v`. -/
@[simp, grind =]
theorem mvPolynomialAnalytificationEquiv_symm_apply {K : Type u} [CommRing K] {n : Type u}
    (v : n → K) :
    (mvPolynomialAnalytificationEquiv K n).symm v =
      Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v) := (rfl)

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification of `Spec (MvPolynomial n K)` over `Spec K` is canonically
homeomorphic to `n → K` with the product topology. -/
noncomputable def mvPolynomialAnalytificationHomeomorph (K : Type u) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : Type u) :
    (Spec (.of (MvPolynomial n K))).Analytification K ≃ₜ (n → K) where
  toEquiv := mvPolynomialAnalytificationEquiv K n
  continuous_toFun :=
    continuous_pi fun i ↦ Scheme.Analytification.continuous_evalTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial n K))).inv (MvPolynomial.X i))
  continuous_invFun := by
    change Continuous fun v : n → K ↦ (mvPolynomialAnalytificationEquiv K n).symm v
    rw [Spec.isEmbedding_analytificationEquivAlgHom.continuous_iff, continuous_pi_iff]
    intro P
    change Continuous fun v : n → K ↦
      Spec.analytificationEquivAlgHom ((mvPolynomialAnalytificationEquiv K n).symm v) P
    simp only [mvPolynomialAnalytificationEquiv_symm_apply, Equiv.apply_symm_apply,
      MvPolynomial.aeval_eq_eval]
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval_C]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (continuous_apply i)

/-- The underlying bijection of `mvPolynomialAnalytificationHomeomorph` is
`mvPolynomialAnalytificationEquiv`. -/
theorem mvPolynomialAnalytificationHomeomorph_toEquiv {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u} :
    (mvPolynomialAnalytificationHomeomorph K n).toEquiv =
      mvPolynomialAnalytificationEquiv K n := (rfl)

/-- The `i`-th coordinate of `mvPolynomialAnalytificationHomeomorph K n p` is the global section
evaluation of `p` at the variable `MvPolynomial.X i`. -/
@[simp, grind =]
theorem mvPolynomialAnalytificationHomeomorph_apply {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u}
    (p : (Spec (.of (MvPolynomial n K))).Analytification K) (i : n) :
    mvPolynomialAnalytificationHomeomorph K n p i =
      p.evalTop ((Scheme.ΓSpecIso (.of (MvPolynomial n K))).inv (MvPolynomial.X i)) := (rfl)

/-- The inverse of `mvPolynomialAnalytificationHomeomorph K n` sends a coordinate tuple `v : n → K`
to the `K`-point associated to `MvPolynomial.aeval v`. -/
@[simp, grind =]
theorem mvPolynomialAnalytificationHomeomorph_symm_apply {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u}
    (v : n → K) :
    (mvPolynomialAnalytificationHomeomorph K n).symm v =
      Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v) := (rfl)

/-- The coordinate homeomorphism `mvPolynomialAnalytificationHomeomorph K n` agrees with the
composition of the inverse analytification homeomorphism induced by `AffineSpace.SpecIso` and
`AffineSpace.analytificationHomeomorph K n`. -/
theorem mvPolynomialAnalytificationHomeomorph_eq_specIso {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : Type u) :
    mvPolynomialAnalytificationHomeomorph K n =
      (Scheme.Iso.analytificationHomeomorph (AffineSpace.SpecIso n (.of K))).symm.trans
        (AffineSpace.analytificationHomeomorph K n) := by
  ext p i
  rw [mvPolynomialAnalytificationHomeomorph_apply, Homeomorph.trans_apply,
    Scheme.Iso.analytificationHomeomorph_symm_apply, AffineSpace.analytificationHomeomorph_apply,
    Scheme.Hom.evalTop_analytificationMap, AffineSpace.SpecIso_inv_appTop_coord]

/-- Over a field `K`, the Zariski comparison map `toScheme` sends the `K`-point of `Spec A`
associated to a `K`-algebra homomorphism `φ : A →ₐ[K] K` to the prime ideal
`RingHom.ker φ.toRingHom`. -/
@[simp, grind =]
theorem asIdeal_toScheme_analytificationEquivAlgHom_symm {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] (φ : A →ₐ[K] K) :
    ((Spec.analytificationEquivAlgHom.symm φ).toScheme).asIdeal =
      RingHom.ker φ.toRingHom := by
  rw [Scheme.Analytification.toScheme_def, Spec.analytificationEquivAlgHom_symm_hom]
  ext a
  change a ∈ (PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint K)).asIdeal ↔
    a ∈ RingHom.ker φ.toRingHom
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
  change φ a ∈ IsLocalRing.maximalIdeal K ↔ φ a = 0
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

/-- Over a field `K`, the comparison map `toScheme` sends the `K`-point of `Spec (MvPolynomial n K)`
associated to `v : n → K` to the prime ideal `RingHom.ker (MvPolynomial.eval v)`. -/
theorem asIdeal_toScheme_mvPolynomialAnalytificationEquiv_symm {K : Type u} [Field K]
    {n : Type u} (v : n → K) :
    (((mvPolynomialAnalytificationEquiv K n).symm v).toScheme).asIdeal =
      RingHom.ker (MvPolynomial.eval v) := by
  rw [mvPolynomialAnalytificationEquiv_symm_apply,
    asIdeal_toScheme_analytificationEquivAlgHom_symm]
  ext P
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_eq_eval]

/-- Over a `T₁` topological field `K`, `toScheme` sends
`(mvPolynomialAnalytificationHomeomorph K n).symm v` to the prime ideal
`RingHom.ker (MvPolynomial.eval v)`. -/
theorem asIdeal_toScheme_mvPolynomialAnalytificationHomeomorph_symm {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u}
    (v : n → K) :
    (((mvPolynomialAnalytificationHomeomorph K n).symm v).toScheme).asIdeal =
      RingHom.ker (MvPolynomial.eval v) :=
  asIdeal_toScheme_mvPolynomialAnalytificationEquiv_symm v

end Spec

end PolynomialAnalytification

section ComplexAffineCompatibility

/-- The underlying map `(complexAffineSpaceComparison n).base` sends `z : Fin n → ℂ` to the
maximal ideal `RingHom.ker (MvPolynomial.eval z)` of polynomials vanishing at `z`. -/
@[grind =]
theorem complexAffineSpaceComparison_base_asIdeal (n : ℕ) (z : Fin n → ℂ) :
    ((complexAffineSpaceComparison n).base z).asIdeal = RingHom.ker (MvPolynomial.eval z) := by
  ext P
  rw [mem_asIdeal_complexAffineSpaceComparison_base, RingHom.mem_ker]

/-- Compatibility of ringed-space and topological analytification on `Spec ℂ[X₁, …, Xₙ]`: for
every `z : Fin n → ℂ`, `(complexAffineSpaceComparison n).base z` coincides with the Zariski
comparison point `((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm z).toScheme`. -/
theorem complexAffineSpaceComparison_base_eq_toScheme (n : ℕ) (z : Fin n → ℂ) :
    (complexAffineSpaceComparison n).base z =
      ((Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm z).toScheme := by
  apply PrimeSpectrum.ext
  rw [complexAffineSpaceComparison_base_asIdeal,
    Spec.asIdeal_toScheme_mvPolynomialAnalytificationHomeomorph_symm]

/-- Under the canonical scheme isomorphism `AffineSpace.SpecIso (Fin n) (.of ℂ)` and coordinate
homeomorphism `AffineSpace.analytificationHomeomorph ℂ (Fin n)`, the underlying map
`(complexAffineSpaceComparison n).base` coincides with `Scheme.Analytification.toScheme` on
`𝔸(Fin n; Spec ℂ)`. -/
theorem complexAffineSpaceComparison_base_eq_specIso_toScheme (n : ℕ) (z : Fin n → ℂ) :
    (complexAffineSpaceComparison n).base z =
      (AffineSpace.SpecIso (Fin n) (.of ℂ)).hom
        (((AffineSpace.analytificationHomeomorph ℂ (Fin n)).symm z).toScheme) := by
  rw [complexAffineSpaceComparison_base_eq_toScheme,
    Spec.mvPolynomialAnalytificationHomeomorph_eq_specIso]
  change (((AffineSpace.SpecIso (Fin n) (.of ℂ)).hom.analytificationMap
    ((AffineSpace.analytificationHomeomorph ℂ (Fin n)).symm z)).toScheme) = _
  rw [Scheme.Analytification.toScheme_analytificationMap]

/-- Transporting `(complexAffineSpaceComparison n).base z` across
`(AffineSpace.SpecIso (Fin n) (.of ℂ)).inv` recovers the topological comparison map
`Scheme.Analytification.toScheme` on `𝔸(Fin n; Spec ℂ)`. -/
theorem specIso_inv_complexAffineSpaceComparison_base_eq_toScheme (n : ℕ) (z : Fin n → ℂ) :
    (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv ((complexAffineSpaceComparison n).base z) =
      ((AffineSpace.analytificationHomeomorph ℂ (Fin n)).symm z).toScheme := by
  rw [complexAffineSpaceComparison_base_eq_specIso_toScheme, ← Scheme.Hom.comp_apply,
    Iso.hom_inv_id]
  rfl

end ComplexAffineCompatibility

/-! ### 2. Compact holomorphic rigidity -/

section CompactHolomorphicMaps

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  [CompactSpace M] [ConnectedSpace M]

/-- Every holomorphic map `f : M → ℂ` on a connected compact boundaryless complex manifold is
constant. -/
theorem eq_const_of_mdifferentiable_of_compactSpace {f : M → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f) (x y : M) : f x = f y := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.norm.continuousOn
  let S : Set M := { z : M | f z = f x₀ }
  have hS_nonempty : S.Nonempty := ⟨x₀, rfl⟩
  have hS_closed : IsClosed S := isClosed_eq hf.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (chartAt E p).open_target
      (chartAt E p p) (mem_chart_target E p)
    have hball_open : IsOpen (Metric.ball (chartAt E p p) r) := Metric.isOpen_ball
    have hdiff : DifferentiableOn ℂ (f ∘ (chartAt E p).symm) (Metric.ball (chartAt E p p) r) := by
      intro w hw
      have hw_tgt : w ∈ (chartAt E p).target := hr_sub hw
      have hw_src : (chartAt E p).symm w ∈ (chartAt E p).source := (chartAt E p).map_target hw_tgt
      have hfp := (mdifferentiableAt_iff_of_mem_source (y := (0 : ℂ)) hw_src
        (Set.mem_univ (f ((chartAt E p).symm w)))).mp (hf ((chartAt E p).symm w))
      obtain ⟨f', hf'⟩ := hfp.2
      have hda : DifferentiableAt ℂ (f ∘ (chartAt E p).symm) w := by
        simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
          Set.range_id, differentiableWithinAt_univ, Function.id_comp, Function.comp_id,
          (chartAt E p).right_inv hw_tgt] using hf'.differentiableWithinAt
      exact hda.differentiableWithinAt
    have hmax : IsMaxOn (norm ∘ (f ∘ (chartAt E p).symm))
        (Metric.ball (chartAt E p p) r) (chartAt E p p) := by
      intro w _
      change ‖f ((chartAt E p).symm w)‖ ≤ ‖f ((chartAt E p).symm (chartAt E p p))‖
      rw [(chartAt E p).left_inv (mem_chart_source E p), hp]
      exact hx₀ (Set.mem_univ _)
    have heq : Set.EqOn (f ∘ (chartAt E p).symm)
        (Function.const E (f ((chartAt E p).symm (chartAt E p p))))
        (Metric.ball (chartAt E p p) r) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (chartAt E p p) r).isPreconnected
        hball_open hdiff (Metric.mem_ball_self hr_pos) hmax
    have hnhds : (chartAt E p).source ∩ chartAt E p ⁻¹' Metric.ball (chartAt E p p) r ∈ 𝓝 p :=
      Filter.inter_mem ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
        (((chartAt E p).continuousAt (mem_chart_source E p)).preimage_mem_nhds
          (hball_open.mem_nhds (Metric.mem_ball_self hr_pos)))
    filter_upwards [hnhds] with q ⟨hq_src, hq_ball⟩
    have hq_eq := heq hq_ball
    dsimp only [Function.comp_apply, Function.const_apply] at hq_eq
    rw [(chartAt E p).left_inv hq_src, (chartAt E p).left_inv (mem_chart_source E p), hp] at hq_eq
    exact hq_eq
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_nonempty
  have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
  have hy : y ∈ S := hS_univ ▸ Set.mem_univ y
  exact hx.trans hy.symm

end CompactHolomorphicMaps

section CompactGlobalSections

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  [CompactSpace M] [ConnectedSpace M]

/-- Every global holomorphic section on a connected compact boundaryless complex manifold takes the
same value at any two points. -/
theorem holomorphicSection_top_apply_eq
    (s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤))
    (x y : (⊤ : Opens M)) : s x = s y := by
  have hs : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) s :=
    mdifferentiable_section_holomorphicLocallyRingedSpace ⊤ s
  have hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : M ↦ s ⟨z, trivial⟩) := fun z ↦
    ((contMDiffAt_subtype_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) (n := 1) (U := (⊤ : Opens M))
      (f := fun z : M ↦ s ⟨z, trivial⟩) (x := ⟨z, trivial⟩)).mp
      (hs.contMDiff ⟨z, trivial⟩)).mdifferentiableAt one_ne_zero
  exact eq_const_of_mdifferentiable_of_compactSpace hf x.1 y.1

/-- Every global section of `holomorphicLocallyRingedSpace E M` on a connected compact boundaryless
complex manifold lies in the image of `holomorphicConstSectionHom E M`. -/
theorem exists_holomorphicConstSectionHom_eq
    (s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤)) :
    ∃ c : ℂ, holomorphicConstSectionHom E M c = s := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  refine ⟨s ⟨x₀, trivial⟩, ?_⟩
  apply (holomorphicSectionEquiv ⊤).injective
  apply Subtype.ext
  funext x
  rw [holomorphicSectionEquiv_apply_coe, holomorphicSectionEquiv_apply_coe,
    holomorphicConstSectionHom_apply]
  exact (holomorphicSection_top_apply_eq s x ⟨x₀, trivial⟩).symm

/-- On a connected compact boundaryless complex manifold, the constant-section ring morphism
`holomorphicConstSectionHom E M` is bijective. -/
theorem bijective_holomorphicConstSectionHom :
    Function.Bijective (holomorphicConstSectionHom E M) := by
  refine ⟨?_, exists_holomorphicConstSectionHom_eq⟩
  intro c₁ c₂ h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hx := congrArg (fun s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) ↦
    s ⟨x₀, trivial⟩) h
  dsimp only at hx
  rwa [holomorphicConstSectionHom_apply, holomorphicConstSectionHom_apply] at hx

/-- On a connected compact boundaryless complex manifold, `holomorphicConstSectionHom E M` is an
isomorphism in `CommRingCat`. -/
instance instIsIsoHolomorphicConstSectionHom : IsIso (holomorphicConstSectionHom E M) :=
  (ConcreteCategory.isIso_iff_bijective (holomorphicConstSectionHom E M)).mpr
    bijective_holomorphicConstSectionHom

variable (E M) in
/-- Explicit ring isomorphism identifying `ℂ` with the global holomorphic sections
`Γ(holomorphicLocallyRingedSpace E M, ⊤)` on a connected compact boundaryless complex manifold. -/
noncomputable def holomorphicGlobalSectionsRingEquiv :
    ℂ ≃+* (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) :=
  RingEquiv.ofBijective (holomorphicConstSectionHom E M).hom bijective_holomorphicConstSectionHom

/-- Definitional unfolding of `holomorphicGlobalSectionsRingEquiv E M` via
`RingEquiv.ofBijective`. -/
theorem holomorphicGlobalSectionsRingEquiv_def :
    holomorphicGlobalSectionsRingEquiv E M =
      RingEquiv.ofBijective (holomorphicConstSectionHom E M).hom
        bijective_holomorphicConstSectionHom := (rfl)

/-- Applying `holomorphicGlobalSectionsRingEquiv E M` to `c : ℂ` yields the constant global
section `holomorphicConstSectionHom E M c`. -/
@[simp, grind =]
theorem holomorphicGlobalSectionsRingEquiv_apply (c : ℂ) :
    holomorphicGlobalSectionsRingEquiv E M c = holomorphicConstSectionHom E M c := (rfl)

/-- Evaluating any global holomorphic section `s` at any point `x` recovers its preimage under
`holomorphicGlobalSectionsRingEquiv E M`. -/
theorem holomorphicGlobalSectionsRingEquiv_symm_eq
    (s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤)) (x : (⊤ : Opens M)) :
    (holomorphicGlobalSectionsRingEquiv E M).symm s = s x := by
  have h := (holomorphicGlobalSectionsRingEquiv E M).apply_symm_apply s
  rw [holomorphicGlobalSectionsRingEquiv_apply] at h
  have hx := congrArg (fun t : (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) ↦ t x) h
  dsimp only at hx
  rwa [holomorphicConstSectionHom_apply] at hx

/-- The inverse of `holomorphicGlobalSectionsRingEquiv E M` recovers `c` from the constant global
section `holomorphicConstSectionHom E M c`. -/
@[simp, grind =]
theorem holomorphicGlobalSectionsRingEquiv_symm_const (c : ℂ) :
    (holomorphicGlobalSectionsRingEquiv E M).symm (holomorphicConstSectionHom E M c) = c := by
  rw [← holomorphicGlobalSectionsRingEquiv_apply, RingEquiv.symm_apply_apply]

end CompactGlobalSections

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped LinearAlgebra.Projectivization

/-- Non-vacuity witness for compact holomorphic rigidity: the complex projective line
`ℙ ℂ (Fin 2 → ℂ)` is nontrivial, compact, and connected, and its constant-section morphism
`holomorphicConstSectionHom (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))` is bijective. -/
theorem projectiveLine_rigidity_witness :
    Nontrivial (ℙ ℂ (Fin 2 → ℂ)) ∧
      CompactSpace (ℙ ℂ (Fin 2 → ℂ)) ∧
      ConnectedSpace (ℙ ℂ (Fin 2 → ℂ)) ∧
      Function.Bijective
        (holomorphicConstSectionHom (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) := by
  refine ⟨?_, inferInstance, inferInstance, bijective_holomorphicConstSectionHom⟩
  refine ⟨Projectivization.mk ℂ ![1, 0] (by simp), Projectivization.mk ℂ ![0, 1] (by simp), ?_⟩
  intro h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have h0 := congrFun hu 0
  simp at h0

/-- Sharpness witness showing compactness cannot be dropped from compact holomorphic rigidity:
`ℂ` is nontrivial, connected, and noncompact, and admits a nonconstant holomorphic map `ℂ → ℂ`. -/
theorem noncompact_holomorphic_nonconstant_witness :
    Nontrivial ℂ ∧
      ConnectedSpace ℂ ∧
      ¬ CompactSpace ℂ ∧
      ∃ f : ℂ → ℂ, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ) f ∧ ∃ x y : ℂ, f x ≠ f y :=
  ⟨inferInstance, inferInstance, not_compactSpace_iff.mpr inferInstance,
    id, mdifferentiable_id, 0, 1, zero_ne_one⟩

/-- Sharpness witness showing connectedness cannot be dropped from compact holomorphic rigidity:
the disjoint union of two copies of `ℙ ℂ (Fin 2 → ℂ)` is nontrivial, compact, and disconnected,
and admits a nonconstant holomorphic map to `ℂ`. -/
theorem disconnected_compact_holomorphic_nonconstant_witness :
    Nontrivial (ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ)) ∧
      CompactSpace (ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ)) ∧
      ¬ ConnectedSpace (ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ)) ∧
      ∃ f : ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ) → ℂ,
        MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) f ∧
        ∃ x y : ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ), f x ≠ f y := by
  let p₀ : ℙ ℂ (Fin 2 → ℂ) := Projectivization.mk ℂ ![1, 0] (by simp)
  let f : ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ) → ℂ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hf_diff : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) f := by
    rintro (x | x)
    · exact (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_range_inl.mem_nhds ⟨x, rfl⟩) fun _ ⟨_, h⟩ ↦ h ▸ rfl)
    · exact (mdifferentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_range_inr.mem_nhds ⟨x, rfl⟩) fun _ ⟨_, h⟩ ↦ h ▸ rfl)
  refine ⟨⟨Sum.inl p₀, Sum.inr p₀, Sum.inl_ne_inr⟩, inferInstance, ?_,
    f, hf_diff, Sum.inl p₀, Sum.inr p₀, zero_ne_one⟩
  intro hconn
  have hclopen : IsClopen (Set.range (Sum.inl : ℙ ℂ (Fin 2 → ℂ) →
      ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ))) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have huniv := hclopen.eq_univ ⟨Sum.inl p₀, p₀, rfl⟩
  have hmem : Sum.inr p₀ ∈ Set.range (Sum.inl : ℙ ℂ (Fin 2 → ℂ) →
      ℙ ℂ (Fin 2 → ℂ) ⊕ ℙ ℂ (Fin 2 → ℂ)) := huniv ▸ Set.mem_univ _
  obtain ⟨q, hq⟩ := hmem
  exact Sum.inl_ne_inr hq

end Witnesses

end AlgebraicGeometry
