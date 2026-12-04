module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import PaperLib.AlgebraicGeometry.Toric.CoxRing
public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import PaperLib.AlgebraicGeometry.Tropical.ConeComplex
public import PaperLib.AlgebraicGeometry.Tropical.ExtendedFan
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.Toric.IdealSubdivision

/-!
# Toric Resolutions, Tropical Fan Functoriality, and Balanced Tropical Curve Moduli Cones

Building on `TauCeti.Geometry.Toric.Algebraic.Fan`, `PaperLib.AlgebraicGeometry.Toric`,
`PaperLib.AlgebraicGeometry.Tropical`, and `TauCeti.DualGraph`, this module establishes:

1. **Toric resolutions, ray embeddings, and Cox/divisor functoriality (`PaperLib.Toric.Fan`)**:
   - `IsToricResolution Ψ Φ`: regular fan subdivisions `Ψ` of a finite fan `Φ`, reflexivity on
     regular fans, transitivity under refinement, completeness preservation, induced birational
     toric morphism `IsToricResolution.toricResolutionMap`, smoothness over `Spec ℂ`, and dense
     torus compatibility `IsSubdivision.denseTorusι_comp_algebraicMap`.
   - **Ray preservation under arbitrary subdivisions**: every 1-dimensional cone of `Φ` remains a
     1-dimensional cone of any subdivision `Ψ` (`IsSubdivision.ray_toCone_mem_cones`), inducing a
     canonical injection `IsSubdivision.rayEmbedding : Φ.Ray ↪ Ψ.Ray` preserving primitive lattice
     generators, `Nat.card Φ.Ray ≤ Nat.card Ψ.Ray`, pushforward of torus-invariant Weil divisors
     `IsSubdivision.pushforwardWeilDivisor`, and an injective `R`-algebra homomorphism of Cox
     homogeneous coordinate rings `IsSubdivision.coxRingAlgHom : Φ.CoxRing R →ₐ[R] Ψ.CoxRing R`.
   - **Extended tropicalization compatibility and surjectivity**: compatibility of
     `h.toFanHom.extendedTropMap` with dense tropical torus embeddings `torusι`, and surjectivity of
     `h.toFanHom.extendedTropMap : Ψ.ExtendedTrop → Φ.ExtendedTrop` for complete nonempty fans.
   - **Concrete $A_1$ quadric resolution witness**: `singularQuadricFan` is non-regular while its
     star subdivision `singularQuadricResolutionFan` at `(1, 0)` is a genuine `IsToricResolution`
     smooth over `Spec ℂ`.
2. **Balanced tropical curves, harmonic parameterizations, and `3g - 3 + n` moduli cones
   (`PaperLib.DualGraph`)**:
   - Outgoing edge/leg slopes `tropEdgeSlope`, `tropLegSlope`, `tropNetSlope`, global divergence
     identity `sum_tropNetSlope`, tropical balancing `IsTropBalanced`, and global conservation law
     `IsTropBalanced.sum_legSlope_eq_zero`.
   - Piecewise-linear harmonic parameterizations `IsTropHarmonicMap`, zero-length edge collapse,
     loop slope annihilation, and connectedness rigidity `IsTropHarmonicMap.eq_of_eq_at_vertex`.
   - Trivalent rational combinatorial types `IsTrivalentRational`, universal stable excess identity
     `three_mul_arithmeticGenus_sub_three_add_card_sub_card_edge`, and exact characterization of
     top-dimensional `(3g - 3 + n)`-edge stable graphs
     `IsStable.card_edge_eq_iff_isTrivalentRational`.
   - Metric orthant moduli cones `tropCurveCone`, compactified cones `tropExtendedCurveCone`, and
     closed boundary face embeddings `tropSubgraphFaceMap` along edge contractions, witnessed on
     the planar 3-legged tropical line and the `M_{0,4}^trop` trivalent tree vs. 4-valent rose.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Toric.Fan.IsToricResolution`, `PaperLib.Toric.Fan.IsToricResolution.toricResolutionMap`,
  `PaperLib.Toric.Fan.IsSubdivision.rayEmbedding`,
  `PaperLib.Toric.Fan.IsSubdivision.pushforwardWeilDivisor`,
  `PaperLib.Toric.Fan.IsSubdivision.coxRingAlgHom`: toric resolutions, induced birational
  morphisms, ray embeddings, invariant Weil divisor pushforward, and Cox-ring homomorphisms.
- `PaperLib.Toric.singularQuadricFan`, `PaperLib.Toric.singularQuadricResolutionFan`: $A_1$
  quadric cone fan and its star-subdivision resolution.
- `PaperLib.DualGraph.tropEdgeSlope`, `PaperLib.DualGraph.tropLegSlope`,
  `PaperLib.DualGraph.tropNetSlope`, `PaperLib.DualGraph.IsTropBalanced`,
  `PaperLib.DualGraph.IsTropHarmonicMap`: tropical slope divergence, Mikhalkin balancing, and
  piecewise-linear harmonic maps on dual graphs.
- `PaperLib.DualGraph.IsTrivalentRational`, `PaperLib.DualGraph.tropCurveCone`,
  `PaperLib.DualGraph.tropExtendedCurveCone`, `PaperLib.DualGraph.tropCurveInterior`,
  `PaperLib.DualGraph.tropCurveToExtended`, `PaperLib.DualGraph.tropSubgraphFaceMap`: trivalent
  rational dual graphs, metric orthant moduli cones, and contraction face maps.
- `PaperLib.AlgebraicGeometry.Tropical.tropLineDualGraph`,
  `PaperLib.AlgebraicGeometry.Tropical.tropLineSlope`,
  `PaperLib.AlgebraicGeometry.Tropical.tropFourTreeGraph`,
  `PaperLib.AlgebraicGeometry.Tropical.tropFourRoseGraph`: planar tropical line and `M_{0,4}^trop`
  tree/rose dual graph witnesses.

## Main results

- `PaperLib.Toric.Fan.IsRegular.isToricResolution_refl`,
  `PaperLib.Toric.Fan.IsToricResolution.trans`,
  `PaperLib.Toric.Fan.IsToricResolution.isComplete_iff`,
  `PaperLib.Toric.Fan.isToricResolution_starSubdivisionAlong`,
  `PaperLib.Toric.Fan.IsSubdivision.denseTorusι_comp_algebraicMap`,
  `PaperLib.Toric.Fan.IsToricResolution.denseTorusι_comp_toricResolutionMap`,
  `PaperLib.Toric.Fan.IsToricResolution.smooth_algebraicRealizationStructureMap`: reflexivity,
  transitivity, completeness, star-subdivision resolutions, dense-torus compatibility, and
  smoothness over `Spec ℂ`.
- `PaperLib.Toric.Fan.IsSubdivision.ray_toCone_mem_cones`,
  `PaperLib.Toric.Fan.IsSubdivision.rayGenerator_rayEmbedding`,
  `PaperLib.Toric.Fan.IsSubdivision.card_ray_le`,
  `PaperLib.Toric.Fan.IsSubdivision.pushforwardWeilDivisor_injective`,
  `PaperLib.Toric.Fan.IsSubdivision.coxRingAlgHom_injective`,
  `PaperLib.Toric.Fan.IsSubdivision.extendedTropMap_torusι`,
  `PaperLib.Toric.Fan.IsSubdivision.surjective_extendedTropMap_of_isComplete`: ray preservation,
  Weil/Cox injectivity, and extended tropicalization compatibility and surjectivity.
- `PaperLib.Toric.not_isRegular_singularQuadricFan`,
  `PaperLib.Toric.isToricResolution_singularQuadricResolutionFan`,
  `PaperLib.Toric.smooth_singularQuadricResolutionFan`: concrete $A_1$ quadric resolution witness.
- `PaperLib.DualGraph.sum_tropEdgeSlope_eq_zero`, `PaperLib.DualGraph.sum_tropNetSlope`,
  `PaperLib.DualGraph.IsTropBalanced.sum_legSlope_eq_zero`,
  `PaperLib.DualGraph.IsTropHarmonicMap.eq_of_eq_at_vertex`: global tropical balancing
  conservation and connectedness rigidity of harmonic maps.
- `PaperLib.DualGraph.three_mul_arithmeticGenus_sub_three_add_card_sub_card_edge`,
  `PaperLib.DualGraph.IsStable.card_edge_eq_iff_isTrivalentRational`,
  `PaperLib.DualGraph.denseRange_tropCurveToExtended`,
  `PaperLib.DualGraph.isClosedEmbedding_tropSubgraphFaceMap`: universal `(3g - 3 + n)` excess
  identity, top-dimensional stratum characterization, and closed face embeddings.
- `PaperLib.AlgebraicGeometry.Tropical.isTropBalanced_tropLineDualGraph`,
  `PaperLib.AlgebraicGeometry.Tropical.isTrivalentRational_tropFourTreeGraph`,
  `PaperLib.AlgebraicGeometry.Tropical.isStable_and_not_trivalent_tropFourRoseGraph`: concrete
  tropical line and `M_{0,4}^trop` sharpness witnesses.

## References

* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  124, American Mathematical Society, Providence, RI, 2011, doi:10.1090/gsm/124.
* T. Oda, *Convex Bodies and Algebraic Geometry*, Ergebnisse der Mathematik und ihrer Grenzgebiete
  (3) 15, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-72547-0.
* O. Amini and L. Caporaso, *Riemann–Roch theory for weighted graphs and tropical curves*, Adv.
  Math. (2013), doi:10.1016/j.aim.2013.03.003.
* F. Cools, J. Draisma, S. Payne, and E. Robeva, *A tropical proof of the Brill–Noether Theorem*,
  Adv. Math. (2012), doi:10.1016/j.aim.2012.02.019.
-/

public section

open AlgebraicGeometry CategoryTheory Set Topology TauCeti TauCeti.Toric
open scoped ENNReal NNReal

namespace PaperLib

/-! ### 1. Toric Resolutions, Ray Monotonicity, Cox Embeddings, and Extended Tropicalization -/

namespace Toric

namespace Fan

section ToricResolutionCore

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A finite fan `Ψ` is a *toric resolution* of `Φ` if `Ψ` subdivides `Φ` and `Ψ` is regular
(every cone of `Ψ` is generated by a subset of a `ℤ`-basis of `N`). -/
def IsToricResolution (Ψ Φ : Fan i) : Prop :=
  Ψ.IsSubdivision Φ ∧ Ψ.IsRegular

/-- Definitional unfolding of `Fan.IsToricResolution`. -/
theorem isToricResolution_def (Ψ Φ : Fan i) :
    IsToricResolution Ψ Φ ↔ Ψ.IsSubdivision Φ ∧ Ψ.IsRegular := Iff.rfl

/-- Equivalence characterization of `Fan.IsToricResolution`. -/
@[grind =]
theorem isToricResolution_iff {Ψ Φ : Fan i} :
    IsToricResolution Ψ Φ ↔ Ψ.IsSubdivision Φ ∧ Ψ.IsRegular := Iff.rfl

/-- Every regular fan is a toric resolution of itself. -/
theorem IsRegular.isToricResolution_refl {Φ : Fan i} (hΦ : Φ.IsRegular) :
    IsToricResolution Φ Φ :=
  (isToricResolution_iff).mpr ⟨TauCeti.Toric.Fan.IsSubdivision.refl Φ, hΦ⟩

/-- A subdivision refinement of a toric resolution that remains regular is a toric resolution of
the base fan. -/
theorem IsToricResolution.trans {Ω Ψ Φ : Fan i} (hΩΨ : IsToricResolution Ω Ψ)
    (hΨΦ : Ψ.IsSubdivision Φ) : IsToricResolution Ω Φ := by
  rw [isToricResolution_iff] at hΩΨ ⊢
  exact ⟨hΩΨ.1.trans hΨΦ, hΩΨ.2⟩

/-- A toric resolution is complete if and only if the base fan is complete. -/
theorem IsToricResolution.isComplete_iff {Ψ Φ : Fan i} (h : IsToricResolution Ψ Φ) :
    Ψ.IsComplete ↔ Φ.IsComplete :=
  ((isToricResolution_iff.mp h).1).isComplete_iff

/-- Star subdivision of a regular fan `Φ` along any nonzero cone `σ ∈ Φ.cones` yields a toric
resolution of `Φ`. -/
theorem isToricResolution_starSubdivisionAlong (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    IsToricResolution (Φ.starSubdivisionAlong hΦ hσ) Φ :=
  (isToricResolution_iff).mpr
    ⟨Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0, Φ.isRegular_starSubdivisionAlong hΦ hσ⟩

end ToricResolutionCore

section ToricResolutionSchemes

universe u

/-- On dense tori, the toric morphism induced by any fan subdivision restricts to the identity on
the shared dense torus scheme. -/
theorem IsSubdivision.denseTorusι_comp_algebraicMap {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i}
    (h : Ψ.IsSubdivision Φ) (hΨ₀ : Nonempty Ψ.cones) (hΦ₀ : Nonempty Φ.cones) :
    Ψ.denseTorusι hΨ₀ ≫ h.toFanHom.algebraicMap = Φ.denseTorusι hΦ₀ := by
  rw [h.toFanHom.denseTorusι_comp_algebraicMap hΨ₀, Φ.denseTorusι_eq _ hΦ₀]
  have hid : ∀ (f : N →+ N) (g : V →ₗ[ℝ] V) (hfg : ∀ n, g (i n) = i (f n))
      (hm : Set.MapsTo g ((⊥ : PointedCone ℝ V) : Set V) ((⊥ : PointedCone ℝ V) : Set V)),
      f = AddMonoidHom.id N → g = LinearMap.id →
      affineToricSchemeMap (σ := ⊥) (τ := ⊥) Ψ.lattice Φ.lattice f g hfg hm =
        𝟙 Ψ.denseTorus := by
    rintro _ _ hfg hm rfl rfl
    exact affineToricSchemeMap_id Ψ.lattice ⊥
  rw [hid _ _ _ _ h.toFanHom_latticeMap h.toFanHom_realMap, Category.id_comp]

/-- Canonical birational toric morphism `X_Ψ ⟶ X_Φ` induced by a toric resolution `Ψ` of `Φ`. -/
noncomputable def IsToricResolution.toricResolutionMap {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i}
    (h : IsToricResolution Ψ Φ) : Ψ.algebraicRealization ⟶ Φ.algebraicRealization :=
  (isToricResolution_iff.mp h).1.toFanHom.algebraicMap

/-- Definitional unfolding of `IsToricResolution.toricResolutionMap`. -/
theorem IsToricResolution.toricResolutionMap_def {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i}
    (h : IsToricResolution Ψ Φ) :
    h.toricResolutionMap = (isToricResolution_iff.mp h).1.toFanHom.algebraicMap := by rfl

/-- Dense-torus birational compatibility for `IsToricResolution.toricResolutionMap`. -/
@[reassoc (attr := simp)]
theorem IsToricResolution.denseTorusι_comp_toricResolutionMap {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i}
    (h : IsToricResolution Ψ Φ) (hΨ₀ : Nonempty Ψ.cones) (hΦ₀ : Nonempty Φ.cones) :
    Ψ.denseTorusι hΨ₀ ≫ h.toricResolutionMap = Φ.denseTorusι hΦ₀ := by
  rw [IsToricResolution.toricResolutionMap_def]
  exact IsSubdivision.denseTorusι_comp_algebraicMap (isToricResolution_iff.mp h).1 hΨ₀ hΦ₀

/-- For any toric resolution `Ψ` of `Φ` on a `Type`-level lattice `N`, the resolved toric scheme
`Ψ.algebraicRealization` is smooth over `Spec ℂ`. -/
theorem IsToricResolution.smooth_algebraicRealizationStructureMap {N : Type} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i}
    (h : IsToricResolution Ψ Φ) :
    AlgebraicGeometry.Smooth Ψ.algebraicRealizationStructureMap :=
  (isToricResolution_iff.mp h).2.smooth_algebraicRealizationStructureMap

end ToricResolutionSchemes

section SubdivisionRaysAndCox

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Ω Ψ Φ : Fan i}

/-- **Ray Preservation under Fan Subdivisions**: every 1-dimensional cone of `Φ` remains a cone of
any subdividing fan `Ψ`. -/
theorem IsSubdivision.ray_toCone_mem_cones (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    ρ.toCone.1 ∈ Ψ.cones := by
  let r : ToricRay ρ.toCone.1 := ρ.toToricRay Φ ρ.toCone le_rfl
  obtain ⟨x, hx, hx0⟩ := r.exists_mem_ne_zero
  have hx' : x ∈ ρ.toCone.1 := by
    change x ∈ r.toPointedCone at hx
    rwa [TauCeti.Toric.Fan.Ray.toPointedCone_toToricRay] at hx
  obtain ⟨σ, hσ, hσle, hxσ⟩ := h.exists_mem_cone ρ.toCone.2 hx'
  have hhull : ρ.toCone.1 = PointedCone.hull ℝ {x} := by
    rw [← TauCeti.Toric.Fan.Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl]
    exact r.eq_hull_singleton
      (by simpa only [r, TauCeti.Toric.Fan.Ray.toPointedCone_toToricRay] using
        (Φ.isToricCone ρ.toCone.2).salient)
      hx hx0
  have hle : ρ.toCone.1 ≤ σ := by
    rw [hhull]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hxσ)
  exact le_antisymm hσle hle ▸ hσ

/-- Canonical injection `Φ.Ray ↪ Ψ.Ray` sending each ray of `Φ` to the ray of `Ψ` with the same
underlying 1-dimensional cone. -/
def IsSubdivision.rayEmbedding (h : Ψ.IsSubdivision Φ) : Φ.Ray ↪ Ψ.Ray where
  toFun ρ := ⟨⟨ρ.toCone.1, IsSubdivision.ray_toCone_mem_cones h ρ⟩, ρ.2⟩
  inj' _ _ heq := Subtype.ext (Subtype.ext (congrArg (fun r : Ψ.Ray ↦ r.toCone.1) heq))

/-- Pointwise evaluation of `IsSubdivision.rayEmbedding`. -/
theorem IsSubdivision.rayEmbedding_apply (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    IsSubdivision.rayEmbedding h ρ =
      ⟨⟨ρ.toCone.1, IsSubdivision.ray_toCone_mem_cones h ρ⟩, ρ.2⟩ := by rfl

/-- `IsSubdivision.rayEmbedding h` preserves the underlying 1-dimensional pointed cone. -/
@[simp, grind =]
theorem IsSubdivision.toCone_rayEmbedding (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    (IsSubdivision.rayEmbedding h ρ).toCone.1 = ρ.toCone.1 := by rfl

/-- `IsSubdivision.rayEmbedding h` preserves primitive lattice ray generators. -/
@[simp, grind =]
theorem IsSubdivision.rayGenerator_rayEmbedding (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    Ψ.rayGenerator (IsSubdivision.rayEmbedding h ρ) = Φ.rayGenerator ρ :=
  TauCeti.Toric.Fan.rayGenerator_eq_of_toCone_eq rfl

/-- Functoriality of `IsSubdivision.rayEmbedding` on the reflexive subdivision. -/
@[simp]
theorem IsSubdivision.rayEmbedding_refl (Φ : Fan i) :
    IsSubdivision.rayEmbedding (TauCeti.Toric.Fan.IsSubdivision.refl Φ) =
      Function.Embedding.refl Φ.Ray := by rfl

/-- Functoriality of `IsSubdivision.rayEmbedding` under composition of subdivisions. -/
theorem IsSubdivision.rayEmbedding_trans (hΩΨ : Ω.IsSubdivision Ψ) (hΨΦ : Ψ.IsSubdivision Φ) :
    IsSubdivision.rayEmbedding (hΩΨ.trans hΨΦ) =
      (IsSubdivision.rayEmbedding hΨΦ).trans (IsSubdivision.rayEmbedding hΩΨ) := by rfl

/-- Subdividing a finite fan never decreases the number of rays. -/
theorem IsSubdivision.card_ray_le (h : Ψ.IsSubdivision Φ) :
    Nat.card Φ.Ray ≤ Nat.card Ψ.Ray :=
  Nat.card_le_card_of_injective (IsSubdivision.rayEmbedding h)
    (IsSubdivision.rayEmbedding h).injective

/-- Injective group homomorphism pushing torus-invariant Weil divisors `Φ.Ray →₀ ℤ` forward to
`Ψ.Ray →₀ ℤ` along `IsSubdivision.rayEmbedding h` (extending by `0` on exceptional rays). -/
noncomputable def IsSubdivision.pushforwardWeilDivisor (h : Ψ.IsSubdivision Φ) :
    (Φ.Ray →₀ ℤ) →+ (Ψ.Ray →₀ ℤ) :=
  Finsupp.embDomain.addMonoidHom (IsSubdivision.rayEmbedding h)

/-- Definitional unfolding of `IsSubdivision.pushforwardWeilDivisor`. -/
theorem IsSubdivision.pushforwardWeilDivisor_def (h : Ψ.IsSubdivision Φ) :
    IsSubdivision.pushforwardWeilDivisor h =
      Finsupp.embDomain.addMonoidHom (IsSubdivision.rayEmbedding h) := by rfl

/-- Pointwise evaluation of `IsSubdivision.pushforwardWeilDivisor`. -/
theorem IsSubdivision.pushforwardWeilDivisor_apply (h : Ψ.IsSubdivision Φ) (D : Φ.Ray →₀ ℤ) :
    IsSubdivision.pushforwardWeilDivisor h D =
      Finsupp.embDomain (IsSubdivision.rayEmbedding h) D := by rfl

/-- `IsSubdivision.pushforwardWeilDivisor h` maps the prime invariant divisor `Φ.primeDivisor ρ` to
`Ψ.primeDivisor (IsSubdivision.rayEmbedding h ρ)`. -/
@[simp, grind =]
theorem IsSubdivision.pushforwardWeilDivisor_primeDivisor (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    IsSubdivision.pushforwardWeilDivisor h (Φ.primeDivisor ρ) =
      Ψ.primeDivisor (IsSubdivision.rayEmbedding h ρ) := by
  rw [IsSubdivision.pushforwardWeilDivisor_def, Φ.primeDivisor_def, Ψ.primeDivisor_def]
  simp

/-- `IsSubdivision.pushforwardWeilDivisor h` is injective. -/
theorem IsSubdivision.pushforwardWeilDivisor_injective (h : Ψ.IsSubdivision Φ) :
    Function.Injective (IsSubdivision.pushforwardWeilDivisor h) :=
  Finsupp.embDomain_injective (IsSubdivision.rayEmbedding h)

/-- Canonical `R`-algebra homomorphism `Φ.CoxRing R →ₐ[R] Ψ.CoxRing R` induced on Cox homogeneous
coordinate rings by renaming ray variables along `IsSubdivision.rayEmbedding h`. -/
noncomputable def IsSubdivision.coxRingAlgHom (R : Type*) [CommSemiring R]
    (h : Ψ.IsSubdivision Φ) : Φ.CoxRing R →ₐ[R] Ψ.CoxRing R :=
  MvPolynomial.rename (IsSubdivision.rayEmbedding h)

/-- Definitional unfolding of `IsSubdivision.coxRingAlgHom`. -/
theorem IsSubdivision.coxRingAlgHom_def (R : Type*) [CommSemiring R]
    (h : Ψ.IsSubdivision Φ) :
    IsSubdivision.coxRingAlgHom R h = MvPolynomial.rename (IsSubdivision.rayEmbedding h) := by rfl

/-- Pointwise evaluation of `IsSubdivision.coxRingAlgHom`. -/
theorem IsSubdivision.coxRingAlgHom_apply (R : Type*) [CommSemiring R]
    (h : Ψ.IsSubdivision Φ) (p : Φ.CoxRing R) :
    IsSubdivision.coxRingAlgHom R h p = MvPolynomial.rename (IsSubdivision.rayEmbedding h) p := by
  rfl

/-- Action of `IsSubdivision.coxRingAlgHom R h` on a Cox coordinate generator `MvPolynomial.X ρ`. -/
@[simp, grind =]
theorem IsSubdivision.coxRingAlgHom_X (R : Type*) [CommSemiring R]
    (h : Ψ.IsSubdivision Φ) (ρ : Φ.Ray) :
    IsSubdivision.coxRingAlgHom R h (MvPolynomial.X ρ) =
      MvPolynomial.X (IsSubdivision.rayEmbedding h ρ) :=
  MvPolynomial.rename_X (IsSubdivision.rayEmbedding h) ρ

/-- `IsSubdivision.coxRingAlgHom R h` is injective for every commutative semiring `R`. -/
theorem IsSubdivision.coxRingAlgHom_injective (R : Type*) [CommSemiring R]
    (h : Ψ.IsSubdivision Φ) : Function.Injective (IsSubdivision.coxRingAlgHom R h) :=
  MvPolynomial.rename_injective (IsSubdivision.rayEmbedding h)
    (IsSubdivision.rayEmbedding h).injective

end SubdivisionRaysAndCox

section SubdivisionExtendedTrop

/-- On the dense tropical torus `V`, `h.toFanHom.extendedTropMap` commutes with `torusι`. -/
@[simp, grind =]
theorem IsSubdivision.extendedTropMap_torusι {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Ψ Φ : Fan i} (h : Ψ.IsSubdivision Φ)
    (hΨ : Nonempty Ψ.cones) (hΦ : Nonempty Φ.cones) (v : V) :
    h.toFanHom.extendedTropMap (Ψ.torusι hΨ v) = Φ.torusι hΦ v := by
  have hmaps : Set.MapsTo h.toFanHom.realMap ((⊥ : PointedCone ℝ V) : Set V)
      ((⊥ : PointedCone ℝ V) : Set V) := by
    rw [h.toFanHom_realMap]
    exact fun _ hx ↦ hx
  rw [Ψ.torusι_eq_chartι hΨ ⟨⊥, Ψ.bot_mem (Classical.choice hΨ).2⟩ v,
    Φ.torusι_eq_chartι hΦ ⟨⊥, Φ.bot_mem (Classical.choice hΦ).2⟩ v,
    h.toFanHom.extendedTropMap_chartι_of_mapsTo ⟨⊥, Ψ.bot_mem (Classical.choice hΨ).2⟩
      ⟨⊥, Φ.bot_mem (Classical.choice hΦ).2⟩ hmaps]
  congr 1
  refine AffineExtendedTrop.ext fun m ↦ ?_
  simp only [AffineExtendedTrop.comap_apply, ofVector_apply]
  have hm_eq : (dualSemigroupMap Ψ.lattice Φ.lattice h.toFanHom.latticeMap h.toFanHom.realMap
      h.toFanHom.map_lattice hmaps m : N →+ ℤ) = m.1 := by
    ext n
    rw [dualSemigroupMap_apply, h.toFanHom_latticeMap, AddMonoidHom.id_apply]
  rw [hm_eq]

/-- **Surjectivity of Extended Tropicalization under Complete Subdivisions**: if `Φ` is a complete
nonempty fan in a Hausdorff topological real vector space `V` and `Ψ` subdivides `Φ`, then
`h.toFanHom.extendedTropMap : Ψ.ExtendedTrop → Φ.ExtendedTrop` is surjective. -/
theorem IsSubdivision.surjective_extendedTropMap_of_isComplete {N V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {i : N →+ V} {Ψ Φ : Fan i} (h : Ψ.IsSubdivision Φ)
    (hΦ_ne : Nonempty Φ.cones) (hΦ_comp : Φ.IsComplete) :
    Function.Surjective h.toFanHom.extendedTropMap := by
  let σ₀ := Classical.choice hΦ_ne
  obtain ⟨τ₀, hτ₀, -, -⟩ := h.exists_mem_cone σ₀.2 (zero_mem σ₀.1)
  have hΨ_ne : Nonempty Ψ.cones := ⟨⟨τ₀, hτ₀⟩⟩
  have hΨ_comp : CompactSpace Ψ.ExtendedTrop :=
    (Ψ.compactSpace_extendedTrop_iff_isComplete hΨ_ne).mpr (h.isComplete_iff.mpr hΦ_comp)
  have hclosed : IsClosed (Set.range h.toFanHom.extendedTropMap) :=
    (isCompact_range h.toFanHom.extendedTropMap.continuous).isClosed
  have hsub : Set.range (Φ.torusι hΦ_ne) ⊆ Set.range h.toFanHom.extendedTropMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Ψ.torusι hΨ_ne v, IsSubdivision.extendedTropMap_torusι h hΨ_ne hΦ_ne v⟩
  have huniv : Set.range h.toFanHom.extendedTropMap = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (Φ.denseRange_torusι hΦ_ne).closure_eq]
    exact closure_minimal hsub hclosed
  exact Set.range_eq_univ.mp huniv

end SubdivisionExtendedTrop

end Fan

section SingularQuadricResolutionWitness

/-- The fan of faces of the singular $A_1$ surface quadric cone `cone{(2, -1), (0, 1)}` in `ℝ²`. -/
noncomputable def singularQuadricFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  TauCeti.Toric.Fan.ofCone (isIntegralLattice_intCast 2) isToricCone_singularQuadricCone

/-- Support membership characterization of `singularQuadricFan`:
`x ∈ singularQuadricFan.support ↔ 0 ≤ x 0 ∧ 0 ≤ x 0 + 2 * x 1`. -/
@[grind =]
theorem mem_singularQuadricFan_support (x : Fin 2 → ℝ) :
    x ∈ singularQuadricFan.support ↔ 0 ≤ x 0 ∧ 0 ≤ x 0 + 2 * x 1 := by
  change x ∈ (TauCeti.Toric.Fan.ofCone (isIntegralLattice_intCast 2)
    isToricCone_singularQuadricCone).support ↔ _
  rw [TauCeti.Toric.Fan.support_ofCone, SetLike.mem_coe, mem_singularQuadricCone_iff]

/-- Star-subdivision fan resolving `singularQuadricFan` along the primitive lattice ray `(1, 0)`. -/
noncomputable def singularQuadricResolutionFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)) :=
  TauCeti.Toric.Fan.starSubdivisionAt singularQuadricFan (Pi.single 0 1 : Fin 2 → ℤ)

/-- `singularQuadricFan` is non-regular (its maximal cone is the $A_1$ quadric cone). -/
theorem not_isRegular_singularQuadricFan : ¬ singularQuadricFan.IsRegular := fun hreg ↦
  not_isRegularCone_singularQuadricCone <|
    (TauCeti.Toric.Fan.isRegular_iff.mp hreg) singularQuadricCone
      ((TauCeti.Toric.Fan.mem_ofCone_cones (isIntegralLattice_intCast 2)
        isToricCone_singularQuadricCone).mpr
        (PointedCone.IsFaceOf.refl singularQuadricCone))

/-- `singularQuadricResolutionFan` is a genuine toric resolution of `singularQuadricFan`. -/
theorem isToricResolution_singularQuadricResolutionFan :
    Fan.IsToricResolution singularQuadricResolutionFan singularQuadricFan := by
  rw [Fan.isToricResolution_iff]
  refine ⟨TauCeti.Toric.Fan.starSubdivisionAt_isSubdivision singularQuadricFan ?_,
    isRegular_starSubdivisionAt_singularQuadricCone⟩
  intro h0
  have h1 := congrFun h0 0
  simp at h1

/-- `singularQuadricResolutionFan` has the same support as `singularQuadricFan`. -/
theorem singularQuadricResolutionFan_support_eq :
    singularQuadricResolutionFan.support = singularQuadricFan.support :=
  (Fan.isToricResolution_iff.mp isToricResolution_singularQuadricResolutionFan).1.support_eq

/-- Support membership characterization of `singularQuadricResolutionFan`. -/
@[grind =]
theorem mem_singularQuadricResolutionFan_support (x : Fin 2 → ℝ) :
    x ∈ singularQuadricResolutionFan.support ↔ 0 ≤ x 0 ∧ 0 ≤ x 0 + 2 * x 1 := by
  rw [singularQuadricResolutionFan_support_eq, mem_singularQuadricFan_support]

/-- The algebraic scheme realization of `singularQuadricResolutionFan` is smooth over `Spec ℂ`. -/
theorem smooth_singularQuadricResolutionFan :
    AlgebraicGeometry.Smooth singularQuadricResolutionFan.algebraicRealizationStructureMap :=
  Fan.IsToricResolution.smooth_algebraicRealizationStructureMap
    isToricResolution_singularQuadricResolutionFan

end SingularQuadricResolutionWitness

end Toric

/-! ### 2. Balanced Tropical Curves, Harmonic Maps, and `3g - 3 + n` Moduli Cones -/

namespace DualGraph

section TropicalBalancingAndHarmonic

variable {ι : Type*} (G : DualGraph ι)

/-- Net outgoing slope contribution `(if e(0) = v then w e else 0) - (if e(1) = v then w e else 0)`
of an edge `e` at a vertex `v` for edge slopes `w : G.Edge → N`. Self-loops contribute `0`. -/
def tropEdgeSlope {N : Type*} [AddCommGroup N] (w : G.Edge → N) (v : G.Vertex) (e : G.Edge) : N :=
  (if G.endpoint e 0 = v then w e else 0) - (if G.endpoint e 1 = v then w e else 0)

/-- Definitional unfolding of `tropEdgeSlope`. -/
theorem tropEdgeSlope_def {N : Type*} [AddCommGroup N] (w : G.Edge → N)
    (v : G.Vertex) (e : G.Edge) :
    tropEdgeSlope G w v e =
      (if G.endpoint e 0 = v then w e else 0) -
        (if G.endpoint e 1 = v then w e else 0) := by rfl

/-- Any self-loop edge `e` (`G.endpoint e 0 = G.endpoint e 1`) contributes `0` to `tropEdgeSlope`
at every vertex. -/
@[simp, grind =]
theorem tropEdgeSlope_of_loop {N : Type*} [AddCommGroup N] (w : G.Edge → N)
    (v : G.Vertex) {e : G.Edge} (hloop : G.endpoint e 0 = G.endpoint e 1) :
    tropEdgeSlope G w v e = 0 := by
  simp [tropEdgeSlope, hloop]

/-- For every edge `e`, the sum of `tropEdgeSlope G w v e` over all vertices `v` vanishes. -/
@[simp]
theorem sum_tropEdgeSlope_eq_zero {N : Type*} [AddCommGroup N] (w : G.Edge → N) (e : G.Edge) :
    ∑ v : G.Vertex, tropEdgeSlope G w v e = 0 := by
  simp [tropEdgeSlope, Finset.sum_sub_distrib]

/-- Total outgoing leg slope at vertex `v` from markings `i : ι` with leg directions `d : ι → N`. -/
def tropLegSlope [Fintype ι] {N : Type*} [AddCommGroup N] (d : ι → N) (v : G.Vertex) : N :=
  ∑ i : ι, if G.marking i = v then d i else 0

/-- Definitional unfolding of `tropLegSlope`. -/
theorem tropLegSlope_def [Fintype ι] {N : Type*} [AddCommGroup N] (d : ι → N) (v : G.Vertex) :
    tropLegSlope G d v = ∑ i : ι, if G.marking i = v then d i else 0 := by rfl

/-- Summing `tropLegSlope G d v` over all vertices recovers the total leg slope `∑ i, d i`. -/
@[simp]
theorem sum_tropLegSlope [Fintype ι] {N : Type*} [AddCommGroup N] (d : ι → N) :
    ∑ v : G.Vertex, tropLegSlope G d v = ∑ i : ι, d i := by
  simp only [tropLegSlope]
  rw [Finset.sum_comm]
  simp

/-- Net outgoing tropical slope `(∑ e, tropEdgeSlope G w v e) + tropLegSlope G d v` at
vertex `v`. -/
def tropNetSlope [Fintype ι] {N : Type*} [AddCommGroup N]
    (w : G.Edge → N) (d : ι → N) (v : G.Vertex) : N :=
  (∑ e : G.Edge, tropEdgeSlope G w v e) + tropLegSlope G d v

/-- Definitional unfolding of `tropNetSlope`. -/
theorem tropNetSlope_def [Fintype ι] {N : Type*} [AddCommGroup N]
    (w : G.Edge → N) (d : ι → N) (v : G.Vertex) :
    tropNetSlope G w d v =
      (∑ e : G.Edge, tropEdgeSlope G w v e) + tropLegSlope G d v := by rfl

/-- **Global Tropical Divergence Identity**: summing net outgoing slopes over all vertices cancels
all compact-edge contributions and equals the sum of unbounded leg slopes `∑ i, d i`. -/
theorem sum_tropNetSlope [Fintype ι] {N : Type*} [AddCommGroup N]
    (w : G.Edge → N) (d : ι → N) :
    ∑ v : G.Vertex, tropNetSlope G w d v = ∑ i : ι, d i := by
  simp only [tropNetSlope, Finset.sum_add_distrib, sum_tropLegSlope]
  have hedge : ∑ v : G.Vertex, ∑ e : G.Edge, tropEdgeSlope G w v e = 0 := by
    rw [Finset.sum_comm]
    simp [sum_tropEdgeSlope_eq_zero]
  rw [hedge, zero_add]

/-- Mikhalkin's *tropical balancing condition*: the net outgoing slope vanishes at every vertex. -/
def IsTropBalanced [Fintype ι] {N : Type*} [AddCommGroup N]
    (w : G.Edge → N) (d : ι → N) : Prop :=
  ∀ v : G.Vertex, tropNetSlope G w d v = 0

/-- Equivalence characterization of `IsTropBalanced`. -/
@[grind =]
theorem isTropBalanced_iff [Fintype ι] {N : Type*} [AddCommGroup N]
    {w : G.Edge → N} {d : ι → N} :
    IsTropBalanced G w d ↔ ∀ v : G.Vertex, tropNetSlope G w d v = 0 := Iff.rfl

/-- **Global Tropical Balancing Conservation Law**: if `(G, w, d)` is tropically balanced, then the
sum of all unbounded leg directions vanishes (`∑ i, d i = 0`). -/
theorem IsTropBalanced.sum_legSlope_eq_zero [Fintype ι] {N : Type*} [AddCommGroup N]
    {w : G.Edge → N} {d : ι → N} (h : IsTropBalanced G w d) :
    ∑ i : ι, d i = 0 := by
  rw [← sum_tropNetSlope G w d]
  exact Finset.sum_eq_zero fun v _ ↦ h v

/-- On a 1-vertex dual graph (`[Subsingleton G.Vertex]`), `(G, w, d)` is tropically balanced if and
only if `∑ i, d i = 0` (every edge is a loop and contributes `0`). -/
theorem isTropBalanced_of_subsingleton_vertex [Fintype ι] [Subsingleton G.Vertex]
    {N : Type*} [AddCommGroup N] (w : G.Edge → N) {d : ι → N} (hd : ∑ i : ι, d i = 0) :
    IsTropBalanced G w d := fun v ↦ by
  have hloops : ∀ e : G.Edge, tropEdgeSlope G w v e = 0 := fun e ↦
    tropEdgeSlope_of_loop G w v (Subsingleton.elim _ _)
  have hleg : tropLegSlope G d v = ∑ i : ι, d i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Subsingleton.elim (G.marking i) v]
  simp [tropNetSlope, hloops, hleg, hd]

/-- Piecewise-linear harmonic slope compatibility `Φ(e(1)) - Φ(e(0)) = ℓ(e) • w(e)` for a vertex
map `Φ : G.Vertex → V` with metric edge lengths `ℓ : G.Edge → R` and slopes `w : G.Edge → V`. -/
def IsTropHarmonicMap {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (ℓ : G.Edge → R) (w : G.Edge → V) (Φ : G.Vertex → V) : Prop :=
  ∀ e : G.Edge, Φ (G.endpoint e 1) - Φ (G.endpoint e 0) = ℓ e • w e

/-- Equivalence characterization of `IsTropHarmonicMap`. -/
@[grind =]
theorem isTropHarmonicMap_iff {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    {ℓ : G.Edge → R} {w : G.Edge → V} {Φ : G.Vertex → V} :
    IsTropHarmonicMap G ℓ w Φ ↔
      ∀ e : G.Edge, Φ (G.endpoint e 1) - Φ (G.endpoint e 0) = ℓ e • w e := Iff.rfl

/-- Constant translation `v ↦ c + Φ v` preserves `IsTropHarmonicMap`. -/
theorem IsTropHarmonicMap.const_add {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    {ℓ : G.Edge → R} {w : G.Edge → V} {Φ : G.Vertex → V}
    (h : IsTropHarmonicMap G ℓ w Φ) (c : V) :
    IsTropHarmonicMap G ℓ w (fun v ↦ c + Φ v) := fun e ↦ by
  rw [add_sub_add_left_eq_sub]
  exact h e

/-- Zero-length edge contraction: if `ℓ e = 0`, any harmonic map identifies the endpoints of `e`. -/
theorem IsTropHarmonicMap.endpoint_eq_of_len_eq_zero {R V : Type*} [Semiring R] [AddCommGroup V]
    [Module R V] {ℓ : G.Edge → R} {w : G.Edge → V} {Φ : G.Vertex → V}
    (h : IsTropHarmonicMap G ℓ w Φ) {e : G.Edge} (hℓ : ℓ e = 0) :
    Φ (G.endpoint e 1) = Φ (G.endpoint e 0) :=
  sub_eq_zero.mp (by rw [h e, hℓ, zero_smul])

/-- Loop constraint: on any self-loop `e`, any harmonic map forces `ℓ e • w e = 0`. -/
theorem IsTropHarmonicMap.smul_eq_zero_of_loop {R V : Type*} [Semiring R] [AddCommGroup V]
    [Module R V] {ℓ : G.Edge → R} {w : G.Edge → V} {Φ : G.Vertex → V}
    (h : IsTropHarmonicMap G ℓ w Φ) {e : G.Edge} (hloop : G.endpoint e 0 = G.endpoint e 1) :
    ℓ e • w e = 0 := by
  rw [← h e, hloop, sub_self]

/-- **Connectedness Rigidity of Tropical Harmonic Maps**: two `(ℓ, w)`-harmonic vertex maps on the
connected graph `G` that agree at a single vertex `v₀` are globally equal. -/
theorem IsTropHarmonicMap.eq_of_eq_at_vertex {R V : Type*} [Semiring R] [AddCommGroup V]
    [Module R V] {ℓ : G.Edge → R} {w : G.Edge → V} {Φ₁ Φ₂ : G.Vertex → V}
    (h₁ : IsTropHarmonicMap G ℓ w Φ₁) (h₂ : IsTropHarmonicMap G ℓ w Φ₂)
    (v₀ : G.Vertex) (hv₀ : Φ₁ v₀ = Φ₂ v₀) : Φ₁ = Φ₂ := by
  funext v
  induction G.reflTransGen_adj v₀ v with
  | refl => exact hv₀
  | @tail b c _ hbc ih =>
    obtain ⟨e, ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩⟩ := G.adj_iff.mp hbc
    · have heq : Φ₁ c - Φ₁ b = Φ₂ c - Φ₂ b := by
        rw [← he₀, ← he₁, h₁ e, h₂ e]
      rw [ih] at heq
      exact sub_left_inj.mp heq
    · have heq : Φ₁ b - Φ₁ c = Φ₂ b - Φ₂ c := by
        rw [← he₀, ← he₁, h₁ e, h₂ e]
      rw [ih] at heq
      exact sub_right_inj.mp heq

end TropicalBalancingAndHarmonic

section TrivalentRationalAndModuliCones

variable {ι : Type*} (G : DualGraph ι)

/-- A dual graph `G` is *trivalent rational* (maximally degenerate) if every vertex component has
normalization genus `0` and carries exactly `3` special points (`valence v + numMarkings v = 3`). -/
def IsTrivalentRational [Fintype ι] : Prop :=
  ∀ v : G.Vertex, G.genus v = 0 ∧ G.valence v + G.numMarkings v = 3

/-- Definitional characterization of `IsTrivalentRational`. -/
@[grind =]
theorem isTrivalentRational_iff [Fintype ι] :
    IsTrivalentRational G ↔
      ∀ v : G.Vertex, G.genus v = 0 ∧ G.valence v + G.numMarkings v = 3 :=
  Iff.rfl

/-- `G` is trivalent rational iff every vertex has genus `0` and log-canonical degree `1`. -/
theorem isTrivalentRational_iff_genus_and_logCanonicalDegree [Fintype ι] :
    IsTrivalentRational G ↔ ∀ v : G.Vertex, G.genus v = 0 ∧ G.logCanonicalDegree v = 1 := by
  refine forall_congr' fun v ↦ ⟨fun ⟨hg, _hv⟩ ↦ ⟨hg, ?_⟩, fun ⟨hg, hdeg⟩ ↦ ⟨hg, ?_⟩⟩ <;>
    · rw [G.logCanonicalDegree_def v] at *
      omega

/-- Every trivalent rational dual graph is Deligne–Mumford stable (`0 < logCanonicalDegree v`). -/
theorem IsTrivalentRational.isStable [Fintype ι] {G : DualGraph ι} (h : IsTrivalentRational G) :
    G.IsStable :=
  G.isStable_iff.mpr fun v ↦ by
    have hdeg := ((isTrivalentRational_iff_genus_and_logCanonicalDegree G).mp h v).2
    omega

/-- For a trivalent rational dual graph, all arithmetic genus is carried by the graph cycles
(`G.arithmeticGenus = G.firstBetti`). -/
theorem IsTrivalentRational.arithmeticGenus_eq_firstBetti [Fintype ι] {G : DualGraph ι}
    (h : IsTrivalentRational G) :
    G.arithmeticGenus = G.firstBetti := by
  rw [TauCeti.DualGraph.arithmeticGenus_def, Finset.sum_eq_zero fun v _ ↦ (h v).1, zero_add]

/-- **Universal Stable Excess Identity**: for any finite-marked dual graph `G`, the difference
`(3g - 3 + n) - #Edge` equals `∑ v, ((logCanonicalDegree v - 1) + genus v)`. -/
theorem three_mul_arithmeticGenus_sub_three_add_card_sub_card_edge [Fintype ι] :
    (3 * (G.arithmeticGenus : ℤ) - 3 + Fintype.card ι) - Fintype.card G.Edge =
      ∑ v : G.Vertex, ((G.logCanonicalDegree v - 1) + (G.genus v : ℤ)) := by
  have hlog := G.sum_logCanonicalDegree
  have hgen : (G.arithmeticGenus + Fintype.card G.Vertex : ℤ) =
      ∑ v : G.Vertex, (G.genus v : ℤ) + Fintype.card G.Edge + 1 := by
    exact_mod_cast G.arithmeticGenus_add_card_vertex
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  linarith

/-- Every trivalent rational dual graph of arithmetic genus `g` with `n` markings has exactly
`3g - 3 + n` edges. -/
theorem IsTrivalentRational.card_edge_eq [Fintype ι] {G : DualGraph ι}
    (h : IsTrivalentRational G) :
    (Fintype.card G.Edge : ℤ) = 3 * G.arithmeticGenus - 3 + Fintype.card ι := by
  have hex := three_mul_arithmeticGenus_sub_three_add_card_sub_card_edge G
  have hsum : ∑ v : G.Vertex, ((G.logCanonicalDegree v - 1) + (G.genus v : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    obtain ⟨hg, hdeg⟩ := (isTrivalentRational_iff_genus_and_logCanonicalDegree G).mp h v
    simp [hg, hdeg]
  linarith

/-- **Top-Dimensional `3g - 3 + n` Tropical Stratum Theorem**: a stable dual graph `G` has the
maximal possible number of edges `3g - 3 + n` if and only if `G` is trivalent rational. -/
theorem IsStable.card_edge_eq_iff_isTrivalentRational [Fintype ι] {G : DualGraph ι}
    (hG : G.IsStable) :
    (Fintype.card G.Edge : ℤ) = 3 * G.arithmeticGenus - 3 + Fintype.card ι ↔
      IsTrivalentRational G := by
  refine ⟨fun heq ↦ (isTrivalentRational_iff_genus_and_logCanonicalDegree G).mpr fun v ↦ ?_,
    fun h ↦ h.card_edge_eq⟩
  have hex := three_mul_arithmeticGenus_sub_three_add_card_sub_card_edge G
  have hsum0 : ∑ w : G.Vertex, ((G.logCanonicalDegree w - 1) + (G.genus w : ℤ)) = 0 := by
    linarith
  have hnonneg : ∀ w ∈ (Finset.univ : Finset G.Vertex),
      0 ≤ (G.logCanonicalDegree w - 1) + (G.genus w : ℤ) := fun w _ ↦ by
    have hw := G.isStable_iff.mp hG w
    have hg : (0 : ℤ) ≤ G.genus w := Int.natCast_nonneg _
    omega
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v (Finset.mem_univ v)
  have hv_deg := G.isStable_iff.mp hG v
  have _hv_gen : (0 : ℤ) ≤ G.genus v := Int.natCast_nonneg _
  omega

/-- Metric edge-length orthant cone `ℝ≥0^G.Edge` parameterizing tropical curves of type `G` (prior
to `Aut(G)`-folding). -/
abbrev tropCurveCone : Type _ := _root_.AlgebraicGeometry.Tropical.Orthant G.Edge

/-- Extended metric edge-length orthant `ℝ≥0∞^G.Edge` compactifying `tropCurveCone G`. -/
abbrev tropExtendedCurveCone : Type _ :=
  _root_.AlgebraicGeometry.Tropical.ExtendedOrthant G.Edge

/-- Open positive interior `{ℓ : G.Edge → ℝ≥0 | ∀ e, 0 < ℓ e}` of `tropCurveCone G`. -/
abbrev tropCurveInterior : Set (tropCurveCone G) :=
  _root_.AlgebraicGeometry.Tropical.OrthantInterior G.Edge

/-- `tropCurveInterior G` is open in `tropCurveCone G`. -/
theorem isOpen_tropCurveInterior : IsOpen (tropCurveInterior G) :=
  _root_.AlgebraicGeometry.Tropical.isOpen_coneInterior

/-- Continuous inclusion `tropCurveCone G → tropExtendedCurveCone G`. -/
def tropCurveToExtended : C(tropCurveCone G, tropExtendedCurveCone G) :=
  _root_.AlgebraicGeometry.Tropical.orthantToExtended G.Edge

/-- Definitional unfolding of `tropCurveToExtended`. -/
theorem tropCurveToExtended_def :
    tropCurveToExtended G = _root_.AlgebraicGeometry.Tropical.orthantToExtended G.Edge := by rfl

/-- Coordinate evaluation of `tropCurveToExtended`. -/
@[simp, grind =]
theorem tropCurveToExtended_apply (ℓ : tropCurveCone G) (e : G.Edge) :
    tropCurveToExtended G ℓ e = (ℓ e : ℝ≥0∞) := by rfl

/-- `tropCurveToExtended G` is an open topological embedding. -/
theorem isOpenEmbedding_tropCurveToExtended : IsOpenEmbedding (tropCurveToExtended G) :=
  _root_.AlgebraicGeometry.Tropical.isOpenEmbedding_orthantToExtended

/-- `tropCurveToExtended G` has dense range in the compactified cone `tropExtendedCurveCone G`. -/
theorem denseRange_tropCurveToExtended : DenseRange (tropCurveToExtended G) :=
  _root_.AlgebraicGeometry.Tropical.denseRange_orthantToExtended G.Edge

/-- Closed boundary face map `C(Orthant S, tropCurveCone G)` extending edge lengths on `S ⊆ G.Edge`
by `0` on contracted edges `e ∉ S`. -/
noncomputable def tropSubgraphFaceMap (S : Set G.Edge) :
    C(_root_.AlgebraicGeometry.Tropical.Orthant S, tropCurveCone G) :=
  _root_.AlgebraicGeometry.Tropical.coneFaceMap
    (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ G.Edge)

/-- Definitional unfolding of `tropSubgraphFaceMap`. -/
theorem tropSubgraphFaceMap_def (S : Set G.Edge) :
    tropSubgraphFaceMap G S =
      _root_.AlgebraicGeometry.Tropical.coneFaceMap
        (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ G.Edge) := by rfl

/-- Evaluation of `tropSubgraphFaceMap` on an uncontracted edge `e ∈ S`. -/
@[simp, grind =]
theorem tropSubgraphFaceMap_apply_coe (S : Set G.Edge)
    (ℓ : _root_.AlgebraicGeometry.Tropical.Orthant S) (e : S) :
    tropSubgraphFaceMap G S ℓ e.1 = ℓ e := by
  rw [tropSubgraphFaceMap_def]
  exact _root_.AlgebraicGeometry.Tropical.coneFaceMap_apply_self
    (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ G.Edge) ℓ e

/-- Evaluation of `tropSubgraphFaceMap` on a contracted edge `e ∉ S`. -/
@[simp, grind =]
theorem tropSubgraphFaceMap_apply_of_notMem (S : Set G.Edge)
    (ℓ : _root_.AlgebraicGeometry.Tropical.Orthant S) {e : G.Edge} (he : e ∉ S) :
    tropSubgraphFaceMap G S ℓ e = 0 := by
  rw [tropSubgraphFaceMap_def]
  exact _root_.AlgebraicGeometry.Tropical.coneFaceMap_apply_of_notMem _ ℓ
    (by simpa using he)

/-- `tropSubgraphFaceMap G S` is a closed topological embedding into `tropCurveCone G`. -/
theorem isClosedEmbedding_tropSubgraphFaceMap (S : Set G.Edge) :
    IsClosedEmbedding (tropSubgraphFaceMap G S) :=
  _root_.AlgebraicGeometry.Tropical.isClosedEmbedding_coneFaceMap
    (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ G.Edge)

/-- An edge-length assignment `ℓ : tropCurveCone G` lies in the image of `tropSubgraphFaceMap G S`
iff every contracted edge outside `S` has length `0`. -/
theorem mem_range_tropSubgraphFaceMap_iff (S : Set G.Edge) {ℓ : tropCurveCone G} :
    ℓ ∈ Set.range (tropSubgraphFaceMap G S) ↔ ∀ e : G.Edge, e ∉ S → ℓ e = 0 := by
  rw [tropSubgraphFaceMap_def, _root_.AlgebraicGeometry.Tropical.mem_range_coneFaceMap_iff]
  simp

end TrivalentRationalAndModuliCones

end DualGraph

/-! ### 3. Concrete Witnesses: Planar Tropical Line and `M_{0,4}^trop` Tree vs. Rose -/

namespace AlgebraicGeometry.Tropical

section ConcreteTropicalCurveWitnesses

/-- Combinatorial dual graph of the 3-marked genus-zero tropical line (`1` vertex, `0` compact
edges, `3` unbounded rays). -/
@[expose] def tropLineDualGraph : DualGraph (Fin 3) where
  Vertex := Fin 1
  Edge := Fin 0
  endpoint e := Fin.elim0 e
  genus _ := 0
  marking _ := 0
  connected v w := by
    rw [Subsingleton.elim v w]

/-- Standard planar tropical line leg directions `(1, 0)`, `(0, 1)`, `(-1, -1)` in `ℤ²`. -/
@[expose] def tropLineSlope : Fin 3 → (Fin 2 → ℤ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![-1, -1]

/-- The planar 3-legged tropical line is both trivalent rational and tropically balanced in `ℤ²`. -/
theorem isTropBalanced_tropLineDualGraph :
    DualGraph.IsTrivalentRational tropLineDualGraph ∧
      DualGraph.IsTropBalanced tropLineDualGraph Fin.elim0 tropLineSlope := by
  have _ : Subsingleton tropLineDualGraph.Vertex := by
    dsimp [tropLineDualGraph]
    infer_instance
  refine ⟨fun v ↦ ⟨rfl, ?_⟩,
    DualGraph.isTropBalanced_of_subsingleton_vertex tropLineDualGraph Fin.elim0 ?_⟩
  · have hval : tropLineDualGraph.valence v = 0 :=
      tropLineDualGraph.valence_eq_zero_iff.mpr fun e ↦ Fin.elim0 e
    have hmark : tropLineDualGraph.numMarkings v = 3 := by
      rw [tropLineDualGraph.numMarkings_def]
      have hv : ∀ i : Fin 3, tropLineDualGraph.marking i = v := fun i ↦ Subsingleton.elim _ _
      simp [hv]
    omega
  · ext j
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply, tropLineSlope]
    fin_cases j <;> decide

/-- Combinatorial dual graph of a top-dimensional 4-marked genus-zero trivalent binary tree in
`M_{0,4}^trop` (`2` vertices joined by `1` internal bridge edge, with `2` markings per vertex). -/
@[expose] def tropFourTreeGraph : DualGraph (Fin 4) where
  Vertex := Fin 2
  Edge := Fin 1
  endpoint _ i := i
  genus _ := 0
  marking k := if k.1 < 2 then 0 else 1
  connected v w := by
    fin_cases v <;> fin_cases w
    · exact .refl
    · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl

/-- `tropFourTreeGraph` is trivalent rational, stable, of arithmetic genus `0`, and attains the
maximal `3g - 3 + n = 1` edge bound. -/
theorem isTrivalentRational_tropFourTreeGraph :
    DualGraph.IsTrivalentRational tropFourTreeGraph ∧
      tropFourTreeGraph.IsStable ∧
      tropFourTreeGraph.arithmeticGenus = 0 ∧
      Fintype.card tropFourTreeGraph.Edge = 1 := by
  have htriv : DualGraph.IsTrivalentRational tropFourTreeGraph := fun v ↦ by
    refine ⟨rfl, ?_⟩
    rw [tropFourTreeGraph.valence_eq_sum, tropFourTreeGraph.numMarkings_def]
    dsimp [tropFourTreeGraph] at v ⊢
    fin_cases v <;> decide
  have hgen : tropFourTreeGraph.arithmeticGenus = 0 := by
    rw [tropFourTreeGraph.arithmeticGenus_def, tropFourTreeGraph.firstBetti_def]
    simp [tropFourTreeGraph]
  exact ⟨htriv, htriv.isStable, hgen, by simp [tropFourTreeGraph]⟩

/-- Combinatorial dual graph of the codimension-1 4-marked genus-zero rose (`1` vertex, `0` edges,
`4` markings), obtained by contracting the internal edge of `tropFourTreeGraph`. -/
@[expose] def tropFourRoseGraph : DualGraph (Fin 4) where
  Vertex := Fin 1
  Edge := Fin 0
  endpoint e := Fin.elim0 e
  genus _ := 0
  marking _ := 0
  connected v w := by
    rw [Subsingleton.elim v w]

/-- Sharpness witness for `IsStable.card_edge_eq_iff_isTrivalentRational`: `tropFourRoseGraph` is
Deligne–Mumford stable of genus `0` with `4` markings, is *not* trivalent rational, and has strictly
fewer than `3g - 3 + n = 1` edges (`#Edge = 0 < 1`). -/
theorem isStable_and_not_trivalent_tropFourRoseGraph :
    tropFourRoseGraph.IsStable ∧
      ¬ DualGraph.IsTrivalentRational tropFourRoseGraph ∧
      (Fintype.card tropFourRoseGraph.Edge : ℤ) <
        3 * tropFourRoseGraph.arithmeticGenus - 3 + Fintype.card (Fin 4) := by
  have _ : Subsingleton tropFourRoseGraph.Vertex := by
    dsimp [tropFourRoseGraph]
    infer_instance
  have hval : ∀ v : tropFourRoseGraph.Vertex, tropFourRoseGraph.valence v = 0 := fun v ↦
    tropFourRoseGraph.valence_eq_zero_iff.mpr fun e ↦ Fin.elim0 e
  have hmark : ∀ v : tropFourRoseGraph.Vertex, tropFourRoseGraph.numMarkings v = 4 := fun v ↦ by
    rw [tropFourRoseGraph.numMarkings_def]
    have hv : ∀ i : Fin 4, tropFourRoseGraph.marking i = v := fun _ ↦ Subsingleton.elim _ _
    simp [hv]
  have hst : tropFourRoseGraph.IsStable :=
    tropFourRoseGraph.isStable_iff.mpr fun v ↦ by
      rw [tropFourRoseGraph.logCanonicalDegree_def, hval v, hmark v]
      change (0 : ℤ) < 2 * ((0 : ℕ) : ℤ) - 2 + (0 : ℕ) + (4 : ℕ)
      omega
  have hnot : ¬ DualGraph.IsTrivalentRational tropFourRoseGraph := fun h ↦ by
    obtain ⟨v₀⟩ := tropFourRoseGraph.vertexNonempty
    have hv := (h v₀).2
    rw [hval v₀, hmark v₀] at hv
    omega
  refine ⟨hst, hnot, ?_⟩
  exact lt_of_le_of_ne hst.card_edge_le
    (mt (DualGraph.IsStable.card_edge_eq_iff_isTrivalentRational hst).mp hnot)

end ConcreteTropicalCurveWitnesses

end AlgebraicGeometry.Tropical

end PaperLib
