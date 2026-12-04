module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.CollarExteriorDecomp
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.HexagonCollarWalks
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.SchottkyDouble
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.Hyperbolic.WeilPetersson.ModuliVolume
import PaperLib.Geometry.Hyperbolic.WeilPetersson.NonsimpleGeodesicBound
import PaperLib.Geometry.Hyperbolic.WeilPetersson.PuncturedTorusGeodesics
import PaperLib.Geometry.Hyperbolic.WeilPetersson.ShortGeodesicCounting

/-! # Short-Geodesic Collars, Schottky Doubles, Convex-Core Hulls, and Collar Pants Gluing

Develops standard-axiom base cases, sharpness witnesses, and uniqueness bounds for filling closed
geodesics, geodesic convex-core subsurfaces, and maximal boundary half-collar pair-of-pants
deformations on closed and bordered hyperbolic surfaces, together with standard-axiom proofs of
Buser's nonsimple length bound, short-geodesic disjointness, and non-short counting bound, and
the remaining atomic published pillars of Buser, Casson–Bleiler, Farb–Margalit, Osserman,
Mirzakhani–Petri, Parlier, and Papadopoulos–Théret with their `@[megatheorem_corollary]`
projections. Right-angled hexagon and doubled-octagon boundary walk geometry lives in
`PaperLib.Geometry.Hyperbolic.WeilPetersson.HexagonCollarWalks`, and exterior-glued
collar framings live in `PaperLib.Geometry.Hyperbolic.WeilPetersson.CollarExteriorDecomp`.

## Main definitions

* `PaperLib.WeilPetersson.octagonCuffTransitionWord`,
  `PaperLib.WeilPetersson.octagonSeamChainWord`,
  `PaperLib.WeilPetersson.IsOctagonChainWord`,
  `PaperLib.WeilPetersson.IsGluedOctagonDecomposition`: cyclic cuff-glued doubled-octagon walk
  decomposition and exact `π₁` homotopy word coupling on a once-holed torus.
* `PaperLib.WeilPetersson.SelfTangentCollarPants`,
  `PaperLib.WeilPetersson.InterBoundaryCollarPants`: embedded maximal half-collar pair-of-pants
  data with cuff-shrinking deformations and tight collar decomposition predicate
  `PaperLib.WeilPetersson.IsTightCollarOctagonDecomp`.

## Main results

* Standard-axiom short-geodesic, filling-curve, convex-core, and collar-sharpness theorems:
  `PaperLib.WeilPetersson.buser_nonsimple_length_lower_bound`,
  `PaperLib.WeilPetersson.buser_short_geodesics_disjoint`,
  `PaperLib.WeilPetersson.buser_nonShortIterateCount_bound`,
  `PaperLib.WeilPetersson.four_arsinh_one_le_of_isNonsimple`,
  `PaperLib.WeilPetersson.isSimple_of_geodesicLength_le_two_arsinh_one`,
  `PaperLib.WeilPetersson.disjoint_unorientedGeodesicImage_of_le_two_arsinh_one`,
  `PaperLib.WeilPetersson.nonShortIterateCount_le`,
  `PaperLib.WeilPetersson.totalBoundaryLength_le_two_mul_curveLength_of_eq_zero`,
  `PaperLib.WeilPetersson.not_exists_filling_inducedGeodesic_of_isSimple`,
  `PaperLib.WeilPetersson.exists_inducedGeodesic_wholeSurface`,
  `PaperLib.WeilPetersson.geodesicSubsurface_minimal_unique_and_bounds`,
  `PaperLib.WeilPetersson.isGluedOctagonDecomposition_open`,
  `PaperLib.WeilPetersson.not_isGluedOctagonDecomposition_seamClosed`,
  `PaperLib.WeilPetersson.not_isGluedOctagonDecomposition_doubleOpen_fillingWord`,
  `PaperLib.WeilPetersson.exists_isGluedOctagonDecomposition_fillingWord`,
  `PaperLib.WeilPetersson.parlier_onceHoledTorus_collar_deformation_sharpness`,
  `PaperLib.WeilPetersson.parlier_onceHoledTorus_collar_area_iff`,
  `PaperLib.WeilPetersson.parlier_onceHoledTorus_basepoint_coherence`,
  `PaperLib.WeilPetersson.puncturedModularTorus_collar_area_and_octagon_walks`,
  `PaperLib.WeilPetersson.isEmpty_interBoundaryCollarPants_one`,
  `PaperLib.WeilPetersson.isEmpty_collarPants_of_euler_nonpos`,
  `PaperLib.WeilPetersson.collarPants_cuff_pinning`,
  `PaperLib.WeilPetersson.collarPants_basepoint_and_exterior_rigidity`,
  `PaperLib.WeilPetersson.isTightCollarDecomp_open_and_extLength`.
* `@[megatheorem_corollary]` short-geodesic and once-holed torus projections:
  `PaperLib.WeilPetersson.buser_short_geodesics_ncard_le`,
  `PaperLib.WeilPetersson.ncard_shortUnorientedPrimitive_le`,
  `PaperLib.WeilPetersson.parlier_onceHoledTorus_collar_deformation`.
* Atomic published Schottky-double, filling-curve, convex-core, and Parlier pants-gluing
  pillars (through `\label{thm:wp-cd-parlier-general}`).

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992 (2010 reprint), DOI `10.1007/978-0-8176-4992-0`.
* A. J. Casson and S. A. Bleiler, *Automorphisms of Surfaces after Nielsen and Thurston*, LMSST
  **9**, Cambridge Univ. Press, 1988, DOI `10.1017/cbo9780511623912`; B. Farb and D. Margalit,
  *A Primer on Mapping Class Groups*, PMS **49**, Princeton Univ. Press, 2012,
  DOI `10.1515/9781400839049`; R. Osserman, *Bull. Amer. Math. Soc.* **84** (1978), 1182–1238,
  DOI `10.1090/S0002-9904-1978-14553-4`.
* M. Mirzakhani and B. Petri, *Comment. Math. Helv.* **94** (2019), 869–889,
  DOI `10.4171/cmh/477`.
* H. Parlier, *Ann. Acad. Sci. Fenn. Math.* **30** (2005), 227–236; A. Papadopoulos and G. Théret,
  *Proc. Amer. Math. Soc.* **138** (2010), 1775–1784, DOI `10.1090/S0002-9939-09-10195-8`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology UpperHalfPlane WeilPetersson
open scoped MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

/-! ### 1. Short-Geodesic Collar Bounds and Schottky Doubles -/

/-- **Buser's Collar Length Lower Bound for Non-Simple Closed Geodesics**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorem 4.2.2, DOI `10.1007/978-0-8176-4992-0`):

Every non-simple primitive closed geodesic `γ` on `X : ModuliSpace g` has length
`4 arsinh 1 ≤ geodesicLength γ`. -/
theorem buser_nonsimple_length_lower_bound (g : ℕ) (X : ModuliSpace g)
    (γ : PrimitiveGeodesic X) (h : IsNonsimple γ) :
    4 * Real.arsinh 1 ≤ geodesicLength γ :=
  nonsimple_geodesicLength_ge_four_arsinh_one g X γ h

/-- **Buser's Collar Disjointness Theorem for Short Closed Geodesics**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorem 4.1.1 and Corollary 4.1.2, DOI `10.1007/978-0-8176-4992-0`):

Distinct unoriented primitive closed geodesics of length `≤ 2 arsinh 1` on `X : ModuliSpace g`
are pairwise disjoint. -/
theorem buser_short_geodesics_disjoint (g : ℕ) (X : ModuliSpace g)
    (γ₁ γ₂ : UnorientedPrimitiveGeodesic X) (hne : γ₁ ≠ γ₂)
    (h₁ : unorientedPrimitiveLength γ₁ ≤ 2 * Real.arsinh 1)
    (h₂ : unorientedPrimitiveLength γ₂ ≤ 2 * Real.arsinh 1) :
    Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂) :=
  short_unorientedGeodesicImage_disjoint g X γ₁ γ₂ hne h₁ h₂

/-- **Buser's `3g - 3` Multiplicity Bound for Short Closed Geodesics**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorem 4.1.6, DOI `10.1007/978-0-8176-4992-0`):

Every closed hyperbolic surface `X : ModuliSpace g` has at most `3g - 3` unoriented primitive
closed geodesics of length `≤ 2 arsinh 1`. Proved as a corollary of
`farb_margalit_multicurve_change_of_coordinates` together with the standard-axiom collar
simplicity and disjointness theorems and Euler-characteristic counting on connected multicurve
cut specifications. -/
@[megatheorem_corollary]
theorem buser_short_geodesics_ncard_le (g : ℕ) (X : ModuliSpace g) :
    Set.ncard {γ : UnorientedPrimitiveGeodesic X |
      unorientedPrimitiveLength γ ≤ 2 * Real.arsinh 1} ≤ 3 * g - 3 := by
  let S_short : Set (UnorientedPrimitiveGeodesic X) :=
    {γ : UnorientedPrimitiveGeodesic X | unorientedPrimitiveLength γ ≤ 2 * Real.arsinh 1}
  change S_short.ncard ≤ 3 * g - 3
  rcases Nat.eq_zero_or_pos S_short.ncard with hr0 | hrpos
  · omega
  · have hfin_sub : Finite S_short :=
      (finite_unorientedPrimitive_length_le X (2 * Real.arsinh 1)).to_subtype
    let e : Fin S_short.ncard ≃ S_short := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
    let c : Fin S_short.ncard → UnorientedPrimitiveGeodesic X := fun i ↦ (e i).1
    have hc_inj : Injective c := Subtype.val_injective.comp e.injective
    have hc_simp : ∀ i, IsSimpleUnoriented (c i) := fun i ↦ by
      have hlen : unorientedPrimitiveLength (c i) ≤ 2 * Real.arsinh 1 := (e i).2
      have hpos : 0 < Real.arsinh 1 := Real.sinh_pos_iff.mp (by rw [Real.sinh_arsinh]; norm_num)
      induction hci : c i using Quotient.inductionOn with
      | h γ =>
        change IsSimple γ; by_contra hns
        have hlen' : geodesicLength γ ≤ 2 * Real.arsinh 1 := by rwa [hci] at hlen
        linarith [buser_nonsimple_length_lower_bound g X γ hns]
    have hc_disj : ∀ i j, i ≠ j →
        Disjoint (unorientedGeodesicImage (c i)) (unorientedGeodesicImage (c j)) := fun i j hij ↦
      buser_short_geodesics_disjoint g X (c i) (c j) (hc_inj.ne hij) (e i).2 (e j).2
    obtain ⟨S, hS, -⟩ :=
      (farb_margalit_multicurve_change_of_coordinates g S_short.ncard
        (isClosedFuchsianGroup_two_le (moduliIsClosed X)) hrpos).2 X c hc_inj hc_simp hc_disj
    exact le_three_mul_sub_three_of_isConnectedMulticurveCutSpec hS

/-- **Buser's Non-Short Closed Geodesic Counting Bound**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Lemma 6.6.4, DOI `10.1007/978-0-8176-4992-0`):

On every closed hyperbolic surface `X : ModuliSpace g`, for every `0 < L`,
`nonShortIterateCount X L ≤ (g - 1) exp (L + 6)`. -/
theorem buser_nonShortIterateCount_bound (g : ℕ) (X : ModuliSpace g) (L : ℝ) (hL : 0 < L) :
    (nonShortIterateCount X L : ℝ) ≤ ((g : ℝ) - 1) * Real.exp (L + 6) :=
  nonShortIterateCount_le_exp_add_six g X L hL

/-- **Schottky Double Isometric Sheet Inclusion for Compact Bordered Hyperbolic Surfaces**
(P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, Boston, 1992, §1.6 and §3.1, DOI `10.1007/978-0-8176-4992-0`):

Every compact bordered hyperbolic surface `Y : BorderedTeichmullerSpace g n L` (`n ≥ 1`,
`2g - 2 + n ≥ 1`, `L i > 0`) admits an isometric Schottky double
`PaperLib.WeilPetersson.SchottkyDouble Y`, consisting of a closed hyperbolic surface
`X₂ : ModuliSpace (2g + n - 1)`, two complementary disjoint open geodesic subsurfaces
`sheet₁, sheet₂ : GeodesicSubsurface X₂` sharing `n` distinct simple boundary geodesics of lengths
`L i`, an orientation-reversing isometric reflection involution fixing the shared boundary
pointwise and swapping the sheets, an isometric sheet embedding of the convex core of `Y` onto
`closure sheet₁.carrier`, and induced injective closed-geodesic sheet maps preserving length,
simplicity, and primitivity. Registered as a `megatheorem` because constructing the amalgamated
Fuchsian group and hyperbolic pasting isometry along geodesic boundary components requires
`> 5,000` LOC of absent Maskit combination and hyperbolic surface-gluing theory. -/
megatheorem buser_schottky_double (g n : ℕ) (hn : 1 ≤ n)
    (heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) (L : Fin n → ℝ) (hL : ∀ i, 0 < L i)
    (Y : BorderedTeichmullerSpace g n L) :
    Nonempty (SchottkyDouble Y)

/-! ### 2. Filling-Curve Cutting and Minimal Geodesic Convex-Core Hulls -/

/-- **Boundary-Length and Area Bounds for Filling Closed Geodesics**
(A. J. Casson and S. A. Bleiler, *Automorphisms of Surfaces after Nielsen and Thurston*, LMSST
**9**, Cambridge University Press, 1988, Lecture 3, DOI `10.1017/cbo9780511623912`; B. Farb and
D. Margalit, *A Primer on Mapping Class Groups*, PMS **49**, Princeton University Press, 2012,
§§1.2–1.3, DOI `10.1515/9781400839049`; P. Buser, *Geometry and Spectra of Compact Riemann
Surfaces*, Progress in Mathematics **106**, Birkhäuser, 1992 (2010 reprint), Theorem 1.6.6,
DOI `10.1007/978-0-8176-4992-0`; R. Osserman, *Bull. Amer. Math. Soc.* **84** (1978), 1182–1238,
DOI `10.1090/S0002-9904-1978-14553-4`):

Cutting `Y : BorderedTeichmullerSpace g n L` along a filling closed geodesic `η` splits `Y \ |η|`
into open hyperbolic polygons and `n` peripheral annuli or cusps whose `|η|`-boundary lengths sum
to `≤ 2 ℓ_Y(η)`. Geodesic length-minimality and the hyperbolic isoperimetric inequality yield
`totalBoundaryLength L ≤ 2 * curveLength Y η` and `borderedArea g n ≤ 2 * curveLength Y η`.
Proving this from `MarkedBorderedSurface` requires `> 5,000` LOC of 2-manifold cutting and
hyperbolic isoperimetric theory. -/
megatheorem casson_bleiler_filling_curve_cutting (g n : ℕ) (L : Fin n → ℝ)
    (Y : BorderedTeichmullerSpace g n L) (η : EssentialCurve g n) (hη : IsFillingCurve g n η) :
    totalBoundaryLength L ≤ 2 * curveLength Y η ∧
    borderedArea g n ≤ 2 * curveLength Y η

/-- Base case under standard Lean axioms: when every boundary component is a cusp (or `n = 0`),
`totalBoundaryLength L ≤ 2 * curveLength Y η` holds unconditionally for every essential curve. -/
theorem totalBoundaryLength_le_two_mul_curveLength_of_eq_zero {g n : ℕ} {L : Fin n → ℝ}
    (hL : ∀ j, L j = 0) (Y : BorderedTeichmullerSpace g n L) (η : EssentialCurve g n) :
    totalBoundaryLength L ≤ 2 * curveLength Y η := by
  have h0 : totalBoundaryLength L = 0 := by change ∑ j : Fin n, L j = 0; simp [hL]
  linarith [curveLength_pos Y η]

-- Local standard-Lean-axiom sharpness refutation and filling-word realization checks.
example : (∃ (Y : BorderedTeichmullerSpace 1 1 ![0]) (η : EssentialCurve 1 1),
      IsSimpleEssentialCurve 1 1 η ∧ ¬ IsFillingCurve 1 1 η ∧
      2 * Real.cosh (curveLength Y η / 2) = 3 ∧ 2 * curveLength Y η < borderedArea 1 1 ∧
      ¬ (totalBoundaryLength (![0] : Fin 1 → ℝ) ≤ 2 * curveLength Y η ∧
        borderedArea 1 1 ≤ 2 * curveLength Y η)) ∧
    (∃ (Y : BorderedTeichmullerSpace 1 1 ![0]) (η : EssentialCurve 1 1),
      2 * Real.cosh (curveLength Y η / 2) = 18 ∧
      totalBoundaryLength (![0] : Fin 1 → ℝ) ≤ 2 * curveLength Y η ∧
      borderedArea 1 1 ≤ 2 * curveLength Y η) := by
  obtain ⟨S, x, h18, hbd, harea, -, -⟩ :=
    puncturedModularTorus_fillingWord_length_ge_area
  exact ⟨puncturedModularTorus_generator_length_lt_area,
    ⟨Quotient.mk _ S, Quotient.mk _ x, h18, hbd, harea⟩⟩

/-- **Minimal Geodesic Convex-Core Subsurface Hull of Non-Simple Closed Geodesics**
(M. Mirzakhani and B. Petri, *Comment. Math. Helv.* **94** (2019), no. 4, 869–889, Proposition 4.3,
DOI `10.4171/cmh/477`; P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in
Mathematics **106**, Birkhäuser, 1992, Theorems 1.6.6 and 2.2.2, DOI `10.1007/978-0-8176-4992-0`):

Tightening a regular neighborhood of a non-simple primitive closed geodesic `δ` on `X` yields the
unique minimal embedded geodesic subsurface `Y` containing `unorientedGeodesicImage δ` such that
every isometric core embedding `(S, σ)` satisfies `totalBoundaryLength L ≤ 2 * ℓ(δ)` and
`borderedArea g₀ k ≤ 2 * ℓ(δ) + totalBoundaryLength L`, realizing `δ` by a filling curve.
Registered as a `megatheorem` because constructing the geodesic tightening of regular neighborhoods
and proving filling-curve realization and Gauss–Bonnet area bounds requires `> 5,000` LOC of
absent hyperbolic subsurface topology and Nielsen convex-core theory. -/
megatheorem buser_nonsimple_convex_core (g : ℕ) (X : ModuliSpace g)
    (δ : UnorientedPrimitiveGeodesic X) (hns : ¬ IsSimpleUnoriented δ) :
    ∃ Y : GeodesicSubsurface X,
      unorientedGeodesicImage δ ⊆ Y.carrier ∧
      (∀ Z : GeodesicSubsurface X,
        unorientedGeodesicImage δ ⊆ Z.carrier → Y.carrier ⊆ Z.carrier) ∧
      ∀ (g₀ k : ℕ) (L : Fin k → ℝ) (S : MarkedBorderedSurface g₀ k L) (σ : PSL(2, ℝ)),
        IsIsometricCoreEmbedding X Y.carrier S σ →
          totalBoundaryLength L ≤ 2 * unorientedPrimitiveLength δ ∧
          borderedArea g₀ k ≤ 2 * unorientedPrimitiveLength δ + totalBoundaryLength L ∧
          ∃ (x : {z : TauCeti.SurfaceGroup.Orientable g₀ k // IsEssentialElement z})
            (a : {γ : moduliGroup X // IsPrimitiveIn γ}) (γ : moduliGroup X),
            IsFillingCurve g₀ k (Quotient.mk (unorientedConjSetoid g₀ k) x) ∧
            Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ a) = δ ∧
            (σ * (S.marking x.1).1 * σ⁻¹ = γ.1 * a.1.1 * γ.1⁻¹ ∨
             σ * (S.marking x.1).1 * σ⁻¹ = γ.1 * a.1.1⁻¹ * γ.1⁻¹)

/-- Sharpness under standard Lean axioms: no simple unoriented primitive closed geodesic `δ` on `X`
is isometrically realized by a filling curve on any embedded geodesic subsurface `Y`. -/
theorem not_exists_filling_inducedGeodesic_of_isSimple {g : ℕ} (X : ModuliSpace g)
    (δ : UnorientedPrimitiveGeodesic X) (hsimp : IsSimpleUnoriented δ) :
    ¬ ∃ (Y : GeodesicSubsurface X) (η : EssentialCurve Y.subGenus Y.numBoundary),
        IsFillingCurve Y.subGenus Y.numBoundary η ∧
        Y.IsInducedGeodesic (Quotient.out Y.completion) η δ := by
  rintro ⟨Y, η, hfill, hind⟩
  rcases hind.isSimpleEssentialCurve hsimp with ⟨L₀, S₀, hdisj⟩
  have hnot := hfill L₀ S₀ η ⟨L₀, S₀, hdisj⟩
  induction η using Quotient.inductionOn with | h _ => exact hnot hdisj

/-- Base-case realization under standard Lean axioms: `Set.univ` realizes a primitive geodesic `δ`
with exact length equality and `subsurfaceBoundaryLength Y ≤ 2 * unorientedPrimitiveLength δ`. -/
theorem exists_inducedGeodesic_wholeSurface {g : ℕ} (X : ModuliSpace g) :
    ∃ (Y : GeodesicSubsurface X) (δ : UnorientedPrimitiveGeodesic X)
      (η : EssentialCurve Y.subGenus Y.numBoundary),
      Y.carrier = Set.univ ∧ unorientedGeodesicImage δ ⊆ Y.carrier ∧
      Y.IsInducedGeodesic (Quotient.out Y.completion) η δ ∧
      curveLength (Quotient.out Y.completion) η = unorientedPrimitiveLength δ ∧
      0 < unorientedPrimitiveLength δ ∧
      subsurfaceBoundaryLength Y ≤ 2 * unorientedPrimitiveLength δ := by
  obtain ⟨δ⟩ := exists_unorientedPrimitiveGeodesic X
  obtain ⟨_, η, hind⟩ := (wholeSurfaceSubsurface X).exists_inducedGeodesic_of_carrier_eq_univ rfl δ
  exact ⟨wholeSurfaceSubsurface X, δ, η, rfl, Set.subset_univ _, hind, hind.curveLength_eq,
    unorientedPrimitiveLength_pos δ, by
      rw [(wholeSurfaceSubsurface_invariants X).2.2.2]; linarith [unorientedPrimitiveLength_pos δ]⟩

/-- Minimality uniqueness and convex-core bound consequences under standard Lean axioms. -/
theorem geodesicSubsurface_minimal_unique_and_bounds {g : ℕ} {X : ModuliSpace g}
    (δ : UnorientedPrimitiveGeodesic X) (Y : GeodesicSubsurface X) (L : ℝ) :
    (∀ Y₁ Y₂ : GeodesicSubsurface X,
      unorientedGeodesicImage δ ⊆ Y₁.carrier → unorientedGeodesicImage δ ⊆ Y₂.carrier →
      (∀ Z : GeodesicSubsurface X, unorientedGeodesicImage δ ⊆ Z.carrier → Y₁.carrier ⊆ Z.carrier) →
      (∀ Z : GeodesicSubsurface X, unorientedGeodesicImage δ ⊆ Z.carrier → Y₂.carrier ⊆ Z.carrier) →
      Y₁ = Y₂) ∧
    2 * Real.pi ≤ subsurfaceArea Y ∧ 0 ≤ subsurfaceBoundaryLength Y ∧
    (subsurfaceBoundaryLength Y ≤ 2 * L → subsurfaceArea Y ≤ 2 * L + subsurfaceBoundaryLength Y →
      subsurfaceArea Y ≤ 4 * L ∧ Real.pi / 2 ≤ L ∧ Y ∈ SubT X L) ∧
    (Y.numBoundary = 0 → subsurfaceBoundaryLength Y = 0 ∧ 4 * Real.pi ≤ subsurfaceArea Y ∧
      (subsurfaceArea Y ≤ 2 * L + subsurfaceBoundaryLength Y → 2 * Real.pi ≤ L)) := by
  have heR : (1 : ℝ) ≤ 2 * Y.subGenus - 2 + Y.numBoundary := by exact_mod_cast Y.euler_pos
  have harea : 2 * Real.pi ≤ subsurfaceArea Y := by
    change 2 * Real.pi ≤ 2 * Real.pi * _; nlinarith [Real.pi_pos]
  refine ⟨fun Y₁ Y₂ h₁ h₂ m₁ m₂ ↦ GeodesicSubsurface.ext (Subset.antisymm (m₁ Y₂ h₂) (m₂ Y₁ h₁)),
    harea, (subsurfaceBoundaryLength_eq_totalBoundaryLength Y).symm ▸ Finset.sum_nonneg
      fun i _ ↦ (Y.boundaryLengths_pos i).le,
    fun hbl ha ↦ ⟨by linarith, by linarith, hbl, by linarith⟩, fun hk ↦ ?_⟩
  have hbl0 : subsurfaceBoundaryLength Y = 0 := (subsurfaceBoundaryLength_eq_totalBoundaryLength
    Y).trans <| Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 hk)).elim
  have harea4 : 4 * Real.pi ≤ subsurfaceArea Y := by
    have hg2 : (2 : ℝ) ≤ Y.subGenus := by have := Y.euler_pos; exact_mod_cast (by omega : 2 ≤ _)
    change 4 * Real.pi ≤ 2 * Real.pi * _; rw [hk, Nat.cast_zero, add_zero]; nlinarith [Real.pi_pos]
  exact ⟨hbl0, harea4, fun ha ↦ by linarith⟩

-- Concrete genus-2 intended-domain witness instantiating `exists_inducedGeodesic_wholeSurface`.
example : let X₂ := standardModuliPoint (g := 2) (by decide)
    ∃ (Y : GeodesicSubsurface X₂) (δ : UnorientedPrimitiveGeodesic X₂) (η : EssentialCurve _ _),
      Y.carrier = Set.univ ∧ unorientedGeodesicImage δ ⊆ Y.carrier ∧
      Y.IsInducedGeodesic (Quotient.out Y.completion) η δ ∧
      curveLength (Quotient.out Y.completion) η = unorientedPrimitiveLength δ ∧
      0 < unorientedPrimitiveLength δ ∧
      subsurfaceBoundaryLength Y ≤ 2 * unorientedPrimitiveLength δ :=
  exists_inducedGeodesic_wholeSurface _

/-! ### 3. Parlier Maximal-Collar Pants Deformations -/

/-- Gluing transition across the cut curve `γ` of half-length `a` with Fenchel–Nielsen twist `τ`:
`p_end` and `p_start` lie on opposite cuff sides (`cuffA` and `cuffC`) with coordinates matching
modulo `2 * a` up to twist `τ` (`v - u - τ = 2 * a * k` for `k : ℤ`), contributing the handle
crossing word `a_γ ^ (-k) * b_γ` (`cuffA → cuffC`) or `b_γ⁻¹ * a_γ ^ k` (`cuffC → cuffA`). -/
@[expose] def octagonCuffTransitionWord (a τ : ℝ)
    (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1)
    (p_end p_start : OctagonBoundaryPoint) (w : TauCeti.SurfaceGroup.Orientable 1 1) : Prop :=
  (∃ u v : ℝ, ∃ k : ℤ,
    p_end = .cuffA u ∧ p_start = .cuffC v ∧
    v - u - τ = (k : ℝ) * (2 * a) ∧
    w = a_γ ^ (-k) * b_γ) ∨
  (∃ v u : ℝ, ∃ k : ℤ,
    p_end = .cuffC v ∧ p_start = .cuffA u ∧
    v - u - τ = (k : ℝ) * (2 * a) ∧
    w = b_γ⁻¹ * a_γ ^ k)

/-- Element of `TauCeti.SurfaceGroup.Orientable 1 1` accumulated from interior seam crossings
(`seamGamma` and `seamAlpha`) along a chain of doubled-octagon chords in the handle basis
`(a_γ, b_γ)`. -/
@[expose] def octagonSeamChainWord (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1) :
    List OctagonArcChord → TauCeti.SurfaceGroup.Orientable 1 1
  | [] | [_] => 1
  | c₁ :: c₂ :: rest =>
    let step := match c₁.snd with
      | .seamGamma true _ => a_γ
      | .seamGamma false _ => a_γ⁻¹
      | .seamAlpha true _ => b_γ⁻¹ * a_γ * b_γ
      | .seamAlpha false _ => b_γ⁻¹ * a_γ⁻¹ * b_γ
      | .cuffA _ | .cuffB _ _ | .cuffC _ => 1
    step * octagonSeamChainWord a_γ b_γ (c₂ :: rest)

/-- Cyclic gluing and `π₁` concatenation relation for a nonempty chain of essential octagon walks
ending with a cuff transition back to `targetStart` with twist `τ` and handle basis `(a_γ, b_γ)`. -/
@[expose] def IsOctagonChainWord {a b c : ℝ} (a' τ : ℝ)
    (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1)
    (targetStart : OctagonBoundaryPoint) :
    List (EssentialOctagonWalk a b c) → TauCeti.SurfaceGroup.Orientable 1 1 → Prop
  | [], _ => False
  | [W], w =>
    ∃ (hW : W.chords ≠ []) (w_tr : TauCeti.SurfaceGroup.Orientable 1 1),
      octagonCuffTransitionWord a' τ a_γ b_γ (W.chords.getLast hW).snd targetStart w_tr ∧
      w = octagonSeamChainWord a_γ b_γ W.chords * w_tr
  | W₁ :: W₂ :: rest, w =>
    ∃ (h₁ : W₁.chords ≠ []) (h₂ : W₂.chords ≠ [])
      (w_tr w_rest : TauCeti.SurfaceGroup.Orientable 1 1),
      octagonCuffTransitionWord a' τ a_γ b_γ
        (W₁.chords.getLast h₁).snd (W₂.chords.head h₂).fst w_tr ∧
      IsOctagonChainWord a' τ a_γ b_γ targetStart (W₂ :: rest) w_rest ∧
      w = octagonSeamChainWord a_γ b_γ W₁.chords * w_tr * w_rest

/-- `arcs : List (EssentialOctagonWalk a b₀ a)` is a cyclic cuff-glued doubled-octagon
decomposition of `η : EssentialCurve 1 1` with respect to handle basis `(a_γ, b_γ)` and
Fenchel–Nielsen twist `τ` if `arcs` is nonempty, every walk in `arcs` is open (`¬ W.IsSeamClosed`),
consecutive endpoints cyclically glue across `cuffA ↔ cuffC` with twist `τ`, and the concatenated
homotopy word represents `η` in `EssentialCurve 1 1`. -/
@[expose] def IsGluedOctagonDecomposition {b₀ : ℝ} (a τ : ℝ)
    (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1)
    (arcs : List (EssentialOctagonWalk a b₀ a)) (η : EssentialCurve 1 1) : Prop :=
  ∃ (h_ne : arcs ≠ []) (h₀ : (arcs.head h_ne).chords ≠ [])
    (w : TauCeti.SurfaceGroup.Orientable 1 1) (hw : IsEssentialElement w),
    (∀ W ∈ arcs, ¬ W.IsSeamClosed) ∧
    IsOctagonChainWord a τ a_γ b_γ ((arcs.head h_ne).chords.head h₀).fst arcs w ∧
    Quotient.mk (unorientedConjSetoid 1 1) ⟨w, hw⟩ = η

@[simp] theorem octagonSeamChainWord_nil (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1) :
    octagonSeamChainWord a_γ b_γ [] = 1 := rfl

@[simp] theorem octagonSeamChainWord_singleton (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1)
    (c : OctagonArcChord) : octagonSeamChainWord a_γ b_γ [c] = 1 := rfl

@[simp] theorem not_isOctagonChainWord_nil {a b c : ℝ} (a' τ : ℝ)
    (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1) (targetStart : OctagonBoundaryPoint)
    (w : TauCeti.SurfaceGroup.Orientable 1 1) :
    ¬ IsOctagonChainWord a' τ a_γ b_γ targetStart ([] : List (EssentialOctagonWalk a b c)) w :=
  id

@[simp] theorem not_isGluedOctagonDecomposition_nil {b₀ : ℝ} (a τ : ℝ)
    (a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1) (η : EssentialCurve 1 1) :
    ¬ IsGluedOctagonDecomposition (b₀ := b₀) a τ a_γ b_γ [] η :=
  fun ⟨h_ne, _⟩ ↦ h_ne rfl

/-- Hypothesis-sharpness witnesses under standard Lean axioms for
`parlier_onceHoledTorus_collar_deformation`: (1) when `x 0 = 0`, `¬ ∃ b' > 0, b' ≤ x 0 / 2` and
the punctured modular torus admits a non-filling simple geodesic violating `2 * ℓ(η) ≥ 2π`;
(2) for any `0 < a, b₀`, `0 < 2 * b₀ * sinh (pantsCollarWidth a b₀ a)`. -/
theorem parlier_onceHoledTorus_collar_deformation_sharpness :
    (∃ (Y : BorderedTeichmullerSpace 1 1 ![0]) (η : EssentialCurve 1 1),
      IsSimpleEssentialCurve 1 1 η ∧ ¬ IsFillingCurve 1 1 η ∧
      2 * curveLength Y η < borderedArea 1 1 ∧
      ¬ ∃ b' : ℝ, 0 < b' ∧ b' ≤ (![0] : Fin 1 → ℝ) 0 / 2) ∧
    ∀ {a b₀ : ℝ}, 0 < a → 0 < b₀ → 0 < 2 * b₀ * Real.sinh (pantsCollarWidth a b₀ a) := by
  obtain ⟨Y, η, hsimp, hnf, -, hlt, -⟩ :=
    puncturedModularTorus_generator_length_lt_area
  exact ⟨⟨Y, η, hsimp, hnf, hlt, fun ⟨_, _, hle⟩ ↦ by norm_num at hle; linarith⟩,
    fun {a b₀} ha hb₀ ↦
      mul_pos (by linarith) (Real.sinh_pos_iff.mpr (cosh_pantsCollarWidth a ha hb₀).1)⟩

/-- Exact hyperbolic collar-width identity and Gauss–Bonnet area characterization for a once-holed
torus under standard Lean axioms: for all `0 < a` and `0 < b₀`,
`sinh (pantsCollarWidth a b₀ a) * sinh (b₀ / 2) = cosh a`, and the maximal-collar area inequality
`2 * b₀ * sinh (pantsCollarWidth a b₀ a) ≤ borderedArea 1 1` holds if and only if
`b₀ * cosh a ≤ π * sinh (b₀ / 2)`. In particular, whenever `cosh a ≤ π / 2`, the strict area bound
`2 * b₀ * sinh (pantsCollarWidth a b₀ a) < borderedArea 1 1` holds for all `b₀ > 0`. -/
theorem parlier_onceHoledTorus_collar_area_iff {a b₀ : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) :
    Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2) = Real.cosh a ∧
      (2 * b₀ * Real.sinh (pantsCollarWidth a b₀ a) ≤ borderedArea 1 1 ↔
        b₀ * Real.cosh a ≤ Real.pi * Real.sinh (b₀ / 2)) ∧
      (Real.cosh a ≤ Real.pi / 2 →
        2 * b₀ * Real.sinh (pantsCollarWidth a b₀ a) < borderedArea 1 1) := by
  have hw := cosh_pantsCollarWidth a ha hb₀
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b₀ := Real.sinh_pos_iff.mpr hb₀
  have hsb2 : 0 < Real.sinh (b₀ / 2) := Real.sinh_pos_iff.mpr (half_pos hb₀)
  have hsw : 0 < Real.sinh (pantsCollarWidth a b₀ a) := Real.sinh_pos_iff.mpr hw.1
  have hcγ : Real.cosh (pantsGamma a b₀ a) * (Real.sinh a * Real.sinh b₀) =
      Real.cosh a * Real.cosh b₀ + Real.cosh a :=
    ((div_eq_iff (mul_ne_zero hsa.ne' hsb.ne')).mp (cosh_pantsGamma a ha hb₀).symm).symm
  have hsq : (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh b₀) ^ 2 =
      Real.cosh a ^ 2 * (2 * Real.cosh b₀ + 2) := by
    have h1 : (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh b₀) ^ 2 =
        (Real.cosh (pantsCollarWidth a b₀ a) * Real.sinh b₀) ^ 2 - Real.sinh b₀ ^ 2 := by
      rw [mul_pow, Real.sinh_sq]; ring
    have h2 : Real.cosh (pantsCollarWidth a b₀ a) * Real.sinh b₀ =
        Real.sinh a * Real.sinh (pantsGamma a b₀ a) * Real.sinh b₀ := by rw [hw.2]
    have h3 : (Real.sinh a * Real.sinh (pantsGamma a b₀ a) * Real.sinh b₀) ^ 2 =
        (Real.cosh (pantsGamma a b₀ a) * (Real.sinh a * Real.sinh b₀)) ^ 2 -
          Real.sinh a ^ 2 * Real.sinh b₀ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sinh_sq (pantsGamma a b₀ a)]; ring
    rw [h1, h2, h3, hcγ]
    linear_combination Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq b₀ +
      Real.sinh b₀ ^ 2 * Real.cosh_sq_sub_sinh_sq a
  have hcb_eq : 2 * Real.cosh b₀ + 2 = 4 * Real.cosh (b₀ / 2) ^ 2 := by
    have hdb : Real.cosh b₀ = Real.cosh (2 * (b₀ / 2)) := by ring_nf
    rw [hdb, Real.cosh_two_mul]
    linear_combination -2 * Real.cosh_sq_sub_sinh_sq (b₀ / 2)
  have hsb_eq : Real.sinh b₀ = 2 * Real.sinh (b₀ / 2) * Real.cosh (b₀ / 2) := by
    have hdb : Real.sinh b₀ = Real.sinh (2 * (b₀ / 2)) := by ring_nf
    rw [hdb, Real.sinh_two_mul]
  have hprod_sq : (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2) *
      (2 * Real.cosh (b₀ / 2))) ^ 2 =
      (Real.cosh a * (2 * Real.cosh (b₀ / 2))) ^ 2 := by
    calc (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2) *
          (2 * Real.cosh (b₀ / 2))) ^ 2
        = (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh b₀) ^ 2 := by
          rw [hsb_eq]; ring_nf
      _ = Real.cosh a ^ 2 * (2 * Real.cosh b₀ + 2) := hsq
      _ = (Real.cosh a * (2 * Real.cosh (b₀ / 2))) ^ 2 := by rw [hcb_eq]; ring
  have hfac_pos : 0 < 2 * Real.cosh (b₀ / 2) := by positivity
  have hmul : Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2) = Real.cosh a := by
    have hsq_eq := sq_eq_sq₀ (by positivity) (by positivity) |>.mp hprod_sq
    exact mul_right_cancel₀ hfac_pos.ne' hsq_eq
  have harea : borderedArea 1 1 = 2 * Real.pi := by
    change 2 * Real.pi * (2 * ((1 : ℕ) : ℝ) - 2 + ((1 : ℕ) : ℝ)) = _; norm_num
  have hiff : 2 * b₀ * Real.sinh (pantsCollarWidth a b₀ a) ≤ borderedArea 1 1 ↔
      b₀ * Real.cosh a ≤ Real.pi * Real.sinh (b₀ / 2) := by
    rw [harea, ← hmul]
    have hmul_div :
        2 * b₀ * Real.sinh (pantsCollarWidth a b₀ a) ≤ 2 * Real.pi ↔
          b₀ * (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2)) ≤
            Real.pi * Real.sinh (b₀ / 2) := by
      constructor <;> intro h
      · have : b₀ * Real.sinh (pantsCollarWidth a b₀ a) ≤ Real.pi := by linarith
        nlinarith [hsb2]
      · have : b₀ * Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2) ≤
            Real.pi * Real.sinh (b₀ / 2) := by linarith
        have : b₀ * Real.sinh (pantsCollarWidth a b₀ a) ≤ Real.pi :=
          le_of_mul_le_mul_right this hsb2
        linarith
    exact hmul_div
  refine ⟨hmul, hiff, fun hca ↦ ?_⟩
  have hlt_sinh : b₀ / 2 < Real.sinh (b₀ / 2) := Real.self_lt_sinh_iff.mpr (half_pos hb₀)
  have hlt1 : b₀ * Real.cosh a < Real.pi * Real.sinh (b₀ / 2) := by
    have : b₀ * Real.cosh a ≤ Real.pi * (b₀ / 2) := by nlinarith [hb₀, Real.pi_pos]
    nlinarith [Real.pi_pos, hlt_sinh]
  rw [harea]
  have hlt2 : b₀ * Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2) <
      Real.pi * Real.sinh (b₀ / 2) := by
    calc b₀ * Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2)
        = b₀ * (Real.sinh (pantsCollarWidth a b₀ a) * Real.sinh (b₀ / 2)) := by ring
      _ = b₀ * Real.cosh a := by rw [hmul]
      _ < Real.pi * Real.sinh (b₀ / 2) := hlt1
  have hlt3 : b₀ * Real.sinh (pantsCollarWidth a b₀ a) < Real.pi :=
    lt_of_mul_lt_mul_right hlt2 hsb2.le
  linarith

private def abelianizeA_oneOne : TauCeti.SurfaceGroup.Orientable 1 1 →* Multiplicative ℤ :=
  TauCeti.SurfaceGroup.Orientable.lift ![Multiplicative.ofAdd (1 : ℤ)] ![1] ![1] (by
    rw [TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_succ, List.ofFn_zero,
      List.ofFn_succ, List.ofFn_zero]
    simp [mul_comm])

private lemma abelianizeA_oneOne_a :
    abelianizeA_oneOne (TauCeti.SurfaceGroup.Orientable.a 1 1 0) = Multiplicative.ofAdd (1 : ℤ) :=
  TauCeti.SurfaceGroup.Orientable.lift_a _ _ _ _ 0

private lemma abelianizeA_oneOne_b :
    abelianizeA_oneOne (TauCeti.SurfaceGroup.Orientable.b 1 1 0) = 1 :=
  TauCeti.SurfaceGroup.Orientable.lift_b _ _ _ _ 0

private lemma abelianizeA_oneOne_peripheral :
    abelianizeA_oneOne (TauCeti.SurfaceGroup.Orientable.peripheral 1 1 0) = 1 :=
  TauCeti.SurfaceGroup.Orientable.lift_peripheral _ _ _ _ 0

private lemma isEssentialElement_of_abelianizeA_ne_one
    {w : TauCeti.SurfaceGroup.Orientable 1 1} (hw : abelianizeA_oneOne w ≠ 1) :
    IsEssentialElement w := by
  refine ⟨fun h1 ↦ hw (h1 ▸ map_one _), fun ⟨i, k, h, hh⟩ ↦ hw ?_⟩
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have h0 := congrArg abelianizeA_oneOne hh
  simp only [map_mul, map_zpow, map_inv, abelianizeA_oneOne_peripheral, one_zpow, mul_one,
    mul_inv_cancel] at h0
  exact h0

private lemma orientable_a_essential_and_primitive :
    ∃ γp : EssentialCurve 1 1, IsPrimitiveEssentialCurve 1 1 γp := by
  let a₀ : TauCeti.SurfaceGroup.Orientable 1 1 := TauCeti.SurfaceGroup.Orientable.a 1 1 0
  have ha_ess : IsEssentialElement a₀ := isEssentialElement_of_abelianizeA_ne_one (by
    rw [abelianizeA_oneOne_a]; decide)
  refine ⟨Quotient.mk (unorientedConjSetoid 1 1) ⟨a₀, ha_ess⟩, fun z m hm heq ↦ ?_⟩
  have h0 := congrArg abelianizeA_oneOne heq
  rw [abelianizeA_oneOne_a, map_pow] at h0
  set k : ℤ := Multiplicative.toAdd (abelianizeA_oneOne z)
  have h0' : (1 : ℤ) = m • k := by
    simpa [k, toAdd_pow, toAdd_ofAdd] using congrArg Multiplicative.toAdd h0
  have hnat : (1 : ℤ).natAbs = (m • k).natAbs := congrArg Int.natAbs h0'
  rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hnat
  have hle : m ≤ m * k.natAbs := by
    rcases Nat.eq_zero_or_pos k.natAbs with hk0 | hkpos
    · simp [hk0] at hnat
    · exact Nat.le_mul_of_pos_right m hkpos
  omega

/-- Basepoint and curve-pinning coherence under standard Lean axioms for any `HEq`-anchored
once-holed torus deformation family: `Function.update x 0 (2 * (x 0 / 2)) = x`, `deform b₀ _ ≍ Y`
implies `curveLength (deform b₀ _) η = curveLength Y η` for every essential curve `η`, and
`2 * a = curveLength Y γ` implies `0 < a` and `curveLength (deform b₀ _) γ = 2 * a`. -/
theorem parlier_onceHoledTorus_basepoint_coherence {x : Fin 1 → ℝ} (hx : 0 < x 0)
    (Y : BorderedTeichmullerSpace 1 1 x)
    (deform : ∀ b' : ℝ, 0 < b' → BorderedTeichmullerSpace 1 1 (Function.update x 0 (2 * b')))
    {γ : EssentialCurve 1 1} {a : ℝ} (hbase : HEq (deform (x 0 / 2) (half_pos hx)) Y)
    (hlen : 2 * a = curveLength Y γ) :
    Function.update x 0 (2 * (x 0 / 2)) = x ∧ 0 < a ∧
      curveLength (deform (x 0 / 2) (half_pos hx)) γ = 2 * a ∧
      ∀ η : EssentialCurve 1 1,
        curveLength (deform (x 0 / 2) (half_pos hx)) η = curveLength Y η := by
  have hupd : Function.update x 0 (2 * (x 0 / 2)) = x := by
    funext i; fin_cases i; simp; ring
  have hcl : ∀ η : EssentialCurve 1 1,
      curveLength (deform (x 0 / 2) (half_pos hx)) η = curveLength Y η := by
    intro η
    have hheq : HEq (curveLength (deform (x 0 / 2) (half_pos hx)) η) (curveLength Y η) := by
      let x' := Function.update x 0 (2 * (x 0 / 2))
      change HEq (curveLength (L := x') (deform (x 0 / 2) (half_pos hx)) η)
        (curveLength (L := x) Y η)
      have : ∀ (L : Fin 1 → ℝ) (Z : BorderedTeichmullerSpace 1 1 L),
          L = x → HEq Z Y → HEq (curveLength (L := L) Z η) (curveLength (L := x) Y η) := by
        intro L Z hL hZ; subst hL; rw [eq_of_heq hZ]
      exact this _ _ hupd hbase
    exact eq_of_heq hheq
  exact ⟨hupd, by linarith [curveLength_pos Y γ], (hcl γ).trans hlen.symm, hcl⟩

/-- Concrete once-holed torus collar-area and zero-exterior-length doubled-octagon walk realization
under standard Lean axioms: there exists a primitive essential curve `γp : EssentialCurve 1 1`,
and on the cusped modular torus `Y₀ : BorderedTeichmullerSpace 1 1 ![0]` the simple handle curve
`γ` has half-length `a₀ := curveLength Y₀ γ / 2` (`0 < a₀`, `2 * cosh a₀ = 3`) satisfying
`2 * b₀ * sinh (pantsCollarWidth a₀ b₀ a₀) < borderedArea 1 1` for every `b₀ > 0`, while
`O(a₀, b₀, a₀)` admits both a seam-closed singleton walk `[W]` and a two-walk open decomposition
`[W₁, W₂]` of strictly positive total length remaining valid and seam-monotone for all
`0 < b' ≤ b₀`. -/
theorem puncturedModularTorus_collar_area_and_octagon_walks :
    (∃ γp : EssentialCurve 1 1, IsPrimitiveEssentialCurve 1 1 γp) ∧
    (∃ (Y₀ : BorderedTeichmullerSpace 1 1 ![0]) (γ : EssentialCurve 1 1),
      IsSimpleEssentialCurve 1 1 γ ∧
      let a₀ := curveLength Y₀ γ / 2
      0 < a₀ ∧ 2 * Real.cosh a₀ = 3 ∧
      ∀ b₀ : ℝ, 0 < b₀ →
        2 * b₀ * Real.sinh (pantsCollarWidth a₀ b₀ a₀) < borderedArea 1 1 ∧
        (∃ arcs : List (EssentialOctagonWalk a₀ b₀ a₀),
          (match arcs with | [] => False | [W] => W.IsSeamClosed | _ :: _ :: _ => True) ∧
          arcs.length = 1 ∧ 0 < (arcs.map (EssentialOctagonWalk.length a₀ b₀ a₀)).sum ∧
          ∀ b' : ℝ, 0 < b' → b' ≤ b₀ →
            pantsAlpha a₀ b₀ a₀ ≤ pantsAlpha a₀ b' a₀ ∧
            pantsGamma a₀ b₀ a₀ ≤ pantsGamma a₀ b' a₀ ∧
            ∀ W ∈ arcs, ∀ ch ∈ W.chords, ch.Valid a₀ b' a₀) ∧
        (∃ arcs : List (EssentialOctagonWalk a₀ b₀ a₀),
          (match arcs with | [] => False | [W] => W.IsSeamClosed | _ :: _ :: _ => True) ∧
          arcs.length = 2 ∧ 0 < (arcs.map (EssentialOctagonWalk.length a₀ b₀ a₀)).sum ∧
          ∀ b' : ℝ, 0 < b' → b' ≤ b₀ →
            pantsAlpha a₀ b₀ a₀ ≤ pantsAlpha a₀ b' a₀ ∧
            pantsGamma a₀ b₀ a₀ ≤ pantsGamma a₀ b' a₀ ∧
            ∀ W ∈ arcs, ∀ ch ∈ W.chords, ch.Valid a₀ b' a₀)) := by
  refine ⟨orientable_a_essential_and_primitive, ?_⟩
  obtain ⟨Y₀, γ, hsimp, -, hcosh3, -, -⟩ := puncturedModularTorus_generator_length_lt_area
  have ha₀ : 0 < curveLength Y₀ γ / 2 := half_pos (curveLength_pos Y₀ γ)
  have h3pi : (3 : ℝ) < Real.pi := by
    have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.sin_pi_div_six] at h
    linarith
  have hca : Real.cosh (curveLength Y₀ γ / 2) ≤ Real.pi / 2 := by linarith
  refine ⟨Y₀, γ, hsimp, ha₀, hcosh3, fun b₀ hb₀ ↦ ?_⟩
  obtain ⟨⟨W₀, -, hW₀_pos, hW₀_mono⟩, ⟨Wc, hWc_cl, hWc_pos, hWc_mono⟩⟩ :=
    exists_essentialOctagonWalk_open_and_seamClosed ha₀ hb₀
  refine ⟨(parlier_onceHoledTorus_collar_area_iff ha₀ hb₀).2.2 hca,
    ⟨[Wc], hWc_cl, rfl, by simpa using hWc_pos, fun b' hb' hle ↦
      ⟨(hWc_mono b' hb' hle).1, (hWc_mono b' hb' hle).2.1, fun W hW ↦ by
        obtain rfl := List.mem_singleton.mp hW
        exact (hWc_mono b' hb' hle).2.2⟩⟩,
    ⟨[W₀, W₀], trivial, rfl, by simpa using add_pos hW₀_pos hW₀_pos, fun b' hb' hle ↦
      ⟨(hW₀_mono b' hb' hle).1, (hW₀_mono b' hb' hle).2.1, fun W hW ↦ by
        rcases List.mem_cons.mp hW with rfl | hW
        · exact (hW₀_mono b' hb' hle).2.2
        · obtain rfl := List.mem_singleton.mp hW
          exact (hW₀_mono b' hb' hle).2.2⟩⟩⟩

-- Unnamed local check instantiating `parlier_onceHoledTorus_collar_area_iff` and
-- `puncturedModularTorus_collar_area_and_octagon_walks` at boundary cuff length `x 0 = 2`.
example : ∃ (γp : EssentialCurve 1 1) (Y₀ : BorderedTeichmullerSpace 1 1 ![0])
      (γ : EssentialCurve 1 1),
    IsPrimitiveEssentialCurve 1 1 γp ∧ IsSimpleEssentialCurve 1 1 γ ∧
      let a₀ := curveLength Y₀ γ / 2
      Real.sinh (pantsCollarWidth a₀ 1 a₀) * Real.sinh (1 / 2) = Real.cosh a₀ ∧
      2 * (1 : ℝ) * Real.sinh (pantsCollarWidth a₀ 1 a₀) < borderedArea 1 1 ∧
      ∃ arcs : List (EssentialOctagonWalk a₀ 1 a₀),
        arcs.length = 2 ∧ 0 < (arcs.map (EssentialOctagonWalk.length a₀ 1 a₀)).sum := by
  obtain ⟨⟨γp, hprim⟩, Y₀, γ, hsimp, ha₀, -, hwalks⟩ :=
    puncturedModularTorus_collar_area_and_octagon_walks
  obtain ⟨hlt, -, ⟨arcs, -, hlen2, hpos, -⟩⟩ := hwalks 1 zero_lt_one
  exact ⟨γp, Y₀, γ, hprim, hsimp, (parlier_onceHoledTorus_collar_area_iff ha₀ zero_lt_one).1,
    hlt, arcs, hlen2, hpos⟩

private lemma octagonCuffTransitionWord_sideTag {a τ : ℝ}
    {a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1}
    {p_end p_start : OctagonBoundaryPoint} {w : TauCeti.SurfaceGroup.Orientable 1 1}
    (h : octagonCuffTransitionWord a τ a_γ b_γ p_end p_start w) :
    p_end.sideTag < 2 ∧ p_start.sideTag < 2 := by
  rcases h with ⟨u, v, k, rfl, rfl, -⟩ | ⟨v, u, k, rfl, rfl, -⟩ <;> simp

private lemma isOctagonChainWord_sideTags {a b c a' τ : ℝ}
    {a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1} {targetStart : OctagonBoundaryPoint} :
    ∀ {arcs : List (EssentialOctagonWalk a b c)} {w : TauCeti.SurfaceGroup.Orientable 1 1},
      IsOctagonChainWord a' τ a_γ b_γ targetStart arcs w →
      targetStart.sideTag < 2 ∧
      (∀ W ∈ arcs, ∃ hW : W.chords ≠ [], (W.chords.getLast hW).snd.sideTag < 2) ∧
      (∀ W ∈ arcs.tail, ∃ hW : W.chords ≠ [], (W.chords.head hW).fst.sideTag < 2)
  | [], _, h => False.elim h
  | [W], _, ⟨hW, _, htr, _⟩ => by
    have ⟨h_end, h_tgt⟩ := octagonCuffTransitionWord_sideTag htr
    exact ⟨h_tgt, fun W' hmem ↦ by
      obtain rfl := List.mem_singleton.mp hmem
      exact ⟨hW, h_end⟩, fun W' hmem ↦ by simp at hmem⟩
  | W₁ :: W₂ :: rest, _, ⟨h₁, h₂, _, _, htr, hrest, _⟩ => by
    have ⟨h_end, h_start⟩ := octagonCuffTransitionWord_sideTag htr
    have ⟨h_tgt, h_lasts, h_heads⟩ := isOctagonChainWord_sideTags hrest
    refine ⟨h_tgt, fun W hmem ↦ ?_, fun W hmem ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨h₁, h_end⟩
      · exact h_lasts W hmem'
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨h₂, h_start⟩
      · exact h_heads W hmem'

/-- Every walk in a cyclic cuff-glued octagon decomposition `IsGluedOctagonDecomposition` is
nonempty, starts and ends on the cut cuff sides `cuffA` or `cuffC` (`sideTag < 2`), and is open
(`¬ W.IsSeamClosed`). -/
theorem isGluedOctagonDecomposition_open {b₀ a τ : ℝ}
    {a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1}
    {arcs : List (EssentialOctagonWalk a b₀ a)} {η : EssentialCurve 1 1}
    (h : IsGluedOctagonDecomposition a τ a_γ b_γ arcs η) :
    arcs ≠ [] ∧ ∀ W ∈ arcs, ∃ hW : W.chords ≠ [],
      (W.chords.head hW).fst.sideTag < 2 ∧ (W.chords.getLast hW).snd.sideTag < 2 ∧
      ¬ W.IsSeamClosed := by
  obtain ⟨h_ne, h₀, w, _, _, hchain, _⟩ := h
  have ⟨h_tgt, h_lasts, h_heads⟩ := isOctagonChainWord_sideTags hchain
  refine ⟨h_ne, fun W hmem ↦ ?_⟩
  obtain ⟨hW, h_end⟩ := h_lasts W hmem
  have h_fst : (W.chords.head hW).fst.sideTag < 2 := by
    cases arcs with
    | nil => exact absurd rfl h_ne
    | cons W₀ rest =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact h_tgt
      · obtain ⟨_, h_fst'⟩ := h_heads W htail
        exact h_fst'
  have hnot : ¬ W.IsSeamClosed := fun ⟨_, hseam, _⟩ ↦
    OctagonBoundaryPoint.not_isSeam_of_sideTag_lt_two h_end hseam
  exact ⟨hW, h_fst, h_end, hnot⟩

/-- Sharpness under standard Lean axioms: a seam-closed walk `W.IsSeamClosed` can never belong to
a cyclic cuff-glued octagon decomposition `IsGluedOctagonDecomposition`. -/
theorem not_isGluedOctagonDecomposition_seamClosed {b₀ a τ : ℝ}
    {a_γ b_γ : TauCeti.SurfaceGroup.Orientable 1 1}
    {arcs : List (EssentialOctagonWalk a b₀ a)} {η : EssentialCurve 1 1}
    {W : EssentialOctagonWalk a b₀ a} (hW : W ∈ arcs) (hcl : W.IsSeamClosed) :
    ¬ IsGluedOctagonDecomposition a τ a_γ b_γ arcs η := fun h ↦ by
  obtain ⟨_, hopen⟩ := isGluedOctagonDecomposition_open h
  obtain ⟨_, _, _, hnot⟩ := hopen W hW
  exact hnot hcl

private lemma fillingWord_abelianizeA :
    Multiplicative.toAdd (abelianizeA_oneOne
      (TauCeti.SurfaceGroup.Orientable.a 1 1 0 ^ 2 *
        TauCeti.SurfaceGroup.Orientable.b 1 1 0 *
        (TauCeti.SurfaceGroup.Orientable.a 1 1 0)⁻¹ *
        TauCeti.SurfaceGroup.Orientable.b 1 1 0)) = (1 : ℤ) := by
  simp only [map_mul, map_pow, map_inv, abelianizeA_oneOne_a, abelianizeA_oneOne_b, mul_one,
    toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd]
  ring

/-- Sharpness under standard Lean axioms: for any `a > 0` and any twist `τ : ℝ`, a dummy
2-walk repetition `[W, W]` of a single chord `cuffA 0 → cuffC 0` fails
`IsGluedOctagonDecomposition` for the filling word `a₀² b₀ a₀⁻¹ b₀`. -/
theorem not_isGluedOctagonDecomposition_doubleOpen_fillingWord {a b₀ τ : ℝ} (ha : 0 < a)
    (W : EssentialOctagonWalk a b₀ a)
    (hW : W.chords = [⟨.cuffA 0, .cuffC 0, by decide⟩]) :
    let a₀ := TauCeti.SurfaceGroup.Orientable.a 1 1 0
    let b₀g := TauCeti.SurfaceGroup.Orientable.b 1 1 0
    let w_fill := a₀ ^ 2 * b₀g * a₀⁻¹ * b₀g
    ∀ hw_ess : IsEssentialElement w_fill,
      ¬ IsGluedOctagonDecomposition a τ a₀ b₀g [W, W]
        (Quotient.mk (unorientedConjSetoid 1 1) ⟨w_fill, hw_ess⟩) := by
  intro a₀ b₀g w_fill hw_ess hdec
  obtain ⟨h_ne, h₀, w, hw, -, hchain, hmk⟩ := hdec
  rcases hchain with ⟨h₁, h₂, w_tr₁, w_rest, htr₁, ⟨h₂', w_tr₂, htr₂, hw_rest⟩, hw_eq⟩
  have hseam : octagonSeamChainWord a₀ b₀g W.chords = 1 := by simp [hW]
  have hlast : (W.chords.getLast h₁).snd = .cuffC 0 := by simp [hW]
  have hhead : (W.chords.head h₂).fst = .cuffA 0 := by simp [hW]
  have hlast' : (W.chords.getLast h₂').snd = .cuffC 0 := by simp [hW]
  have hhead₀ : ((List.head [W, W] (List.cons_ne_nil _ _)).chords.head h₀).fst = .cuffA 0 := by
    simp [hW]
  rw [hlast, hhead] at htr₁
  rw [hlast', hhead₀] at htr₂
  rcases htr₁ with ⟨_, _, _, hfalse, -⟩ | ⟨v₁, u₁, k₁, hv₁, hu₁, hk₁, hw₁⟩
  · cases hfalse
  rcases htr₂ with ⟨_, _, _, hfalse, -⟩ | ⟨v₂, u₂, k₂, hv₂, hu₂, hk₂, hw₂⟩
  · cases hfalse
  cases hv₁; cases hu₁; cases hv₂; cases hu₂
  have hk_eq : k₁ = k₂ := by
    have hmul_eq : (k₁ : ℝ) * (2 * a) = (k₂ : ℝ) * (2 * a) := hk₁.symm.trans hk₂
    exact_mod_cast mul_right_cancel₀ (by linarith : 2 * a ≠ 0) hmul_eq
  subst hk_eq
  rw [hw_rest, hseam, one_mul, one_mul, hw₁, hw₂] at hw_eq
  have hab_w : Multiplicative.toAdd (abelianizeA_oneOne w) = 2 * k₁ := by
    rw [hw_eq]
    dsimp only [a₀, b₀g]
    simp only [map_mul, map_inv, map_zpow, abelianizeA_oneOne_b, abelianizeA_oneOne_a,
      inv_one, one_mul, toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    ring
  obtain ⟨h, hh | hh⟩ := Quotient.exact hmk
  · have h0 := congrArg (fun u ↦ Multiplicative.toAdd (abelianizeA_oneOne u)) hh
    dsimp only [w_fill] at h0
    rw [fillingWord_abelianizeA] at h0
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hab_w] at h0
    omega
  · have h0 := congrArg (fun u ↦ Multiplicative.toAdd (abelianizeA_oneOne u)) hh
    dsimp only [w_fill] at h0
    rw [fillingWord_abelianizeA] at h0
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hab_w] at h0
    omega

/-- Concrete non-vacuity realization under standard Lean axioms: on `O(a₀, b₀, a₀)` (`0 < a₀, b₀`),
the filling curve `w_fill = a₀² b₀ a₀⁻¹ b₀` admits a 2-walk open `IsGluedOctagonDecomposition` at
twist `τ = 0` of strictly positive total length remaining valid and seam-monotone for all
`0 < b' ≤ b₀`. -/
theorem exists_isGluedOctagonDecomposition_fillingWord {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) :
    let a := TauCeti.SurfaceGroup.Orientable.a 1 1 0
    let b := TauCeti.SurfaceGroup.Orientable.b 1 1 0
    let w_fill := a ^ 2 * b * a⁻¹ * b
    ∃ (hw_ess : IsEssentialElement w_fill) (arcs : List (EssentialOctagonWalk a₀ b₀ a₀)),
      arcs.length = 2 ∧
      IsGluedOctagonDecomposition a₀ 0 a b arcs
        (Quotient.mk (unorientedConjSetoid 1 1) ⟨w_fill, hw_ess⟩) ∧
      0 < (arcs.map (EssentialOctagonWalk.length a₀ b₀ a₀)).sum ∧
      ∀ b' : ℝ, 0 < b' → b' ≤ b₀ →
        ∀ W ∈ arcs, ∀ ch ∈ W.chords, ch.Valid a₀ b' a₀ := by
  intro a b w_fill
  have hw_ess : IsEssentialElement w_fill := isEssentialElement_of_abelianizeA_ne_one fun h1 ↦ by
    have h0 := congrArg Multiplicative.toAdd h1
    dsimp only [w_fill] at h0
    rw [fillingWord_abelianizeA] at h0
    simp at h0
  let c₁ : OctagonArcChord := ⟨.cuffC 0, .seamGamma true 0, by decide⟩
  let c₂ : OctagonArcChord := ⟨.seamGamma false 0, .seamGamma true 0, by decide⟩
  let c₃ : OctagonArcChord := ⟨.seamGamma false 0, .cuffA 0, by decide⟩
  let d₁ : OctagonArcChord := ⟨.cuffC 0, .seamGamma false 0, by decide⟩
  let d₂ : OctagonArcChord := ⟨.seamGamma true 0, .cuffA 0, by decide⟩
  have hpos_fc : ∀ {t₁ u₁ t₂ u₂ : ℝ}, (t₁ ≠ t₂ ∨ u₁ ≠ u₂) →
      0 < dist (UpperHalfPlane.fermiCoord t₁ u₁) (UpperHalfPlane.fermiCoord t₂ u₂) := by
    intro t₁ u₁ t₂ u₂ hne
    refine dist_pos.mpr fun heq ↦ ?_
    have h' := congrArg UpperHalfPlane.fermiCoordInv heq
    simp only [UpperHalfPlane.fermiCoordInv_fermiCoord, Prod.mk.injEq] at h'
    rcases hne with ht | hu <;> [exact ht h'.1; exact hu h'.2]
  have hc_v : ∀ {b'}, 0 < b' → ∀ ch ∈ [c₁, c₂, c₃], ch.Valid a₀ b' a₀ := fun {b'} hb' ch hch ↦ by
    have hβ := (pantsBeta_pos b' ha ha).ne'
    rcases List.mem_cons.mp hch with rfl | hch
    · exact ⟨by simp [c₁, ha.le], by simp [c₁, (pantsGamma_pos a₀ ha hb').le], by
        simpa only [OctagonArcChord.length_def, c₁, octagonPointToUHP_cuffC,
          octagonPointToUHP_seamGamma, pantsOrthoRay_zero, ↓reduceIte] using hpos_fc (Or.inl hβ)⟩
    · rcases List.mem_cons.mp hch with rfl | hch
      · exact ⟨by simp [c₂, (pantsGamma_pos a₀ ha hb').le],
          by simp [c₂, (pantsGamma_pos a₀ ha hb').le], by
          simpa only [OctagonArcChord.length_def, c₂, octagonPointToUHP_seamGamma,
            pantsOrthoRay_zero, Bool.false_eq_true, ↓reduceIte] using
            hpos_fc (Or.inr (by linarith))⟩
      · obtain rfl := List.mem_singleton.mp hch
        exact ⟨by simp [c₃, (pantsGamma_pos a₀ ha hb').le], by simp [c₃, ha.le], by
          simpa only [OctagonArcChord.length_def, c₃, octagonPointToUHP_seamGamma,
            octagonPointToUHP_cuffA, pantsOrthoRay_zero, Bool.false_eq_true, ↓reduceIte] using
            hpos_fc (Or.inr (by linarith))⟩
  have hd_v : ∀ {b'}, 0 < b' → ∀ ch ∈ [d₁, d₂], ch.Valid a₀ b' a₀ := fun {b'} hb' ch hch ↦ by
    have hβ := (pantsBeta_pos b' ha ha).ne'
    rcases List.mem_cons.mp hch with rfl | hch
    · exact ⟨by simp [d₁, ha.le], by simp [d₁, (pantsGamma_pos a₀ ha hb').le], by
        simpa only [OctagonArcChord.length_def, d₁, octagonPointToUHP_cuffC,
          octagonPointToUHP_seamGamma, pantsOrthoRay_zero, Bool.false_eq_true, ↓reduceIte] using
          hpos_fc (Or.inl hβ)⟩
    · obtain rfl := List.mem_singleton.mp hch
      exact ⟨by simp [d₂, (pantsGamma_pos a₀ ha hb').le], by simp [d₂, ha.le], by
        simpa only [OctagonArcChord.length_def, d₂, octagonPointToUHP_seamGamma,
          octagonPointToUHP_cuffA, pantsOrthoRay_zero, ↓reduceIte] using hpos_fc (Or.inr ha.ne')⟩
  let W₁ : EssentialOctagonWalk a₀ b₀ a₀ :=
    ⟨[c₁, c₂, c₃], ⟨by decide, rfl, by decide, rfl, trivial⟩, hc_v hb,
      ⟨c₁, by simp, Or.inr (by decide)⟩,
      ⟨c₁, by simp, Or.inl (by decide)⟩,
      Or.inl ⟨List.cons_ne_nil _ _, by simp [c₁], by simp [c₃]⟩⟩
  let W₂ : EssentialOctagonWalk a₀ b₀ a₀ :=
    ⟨[d₁, d₂], ⟨by decide, rfl, trivial⟩, hd_v hb,
      ⟨d₁, by simp, Or.inr (by decide)⟩,
      ⟨d₁, by simp, Or.inl (by decide)⟩,
      Or.inl ⟨List.cons_ne_nil _ _, by simp [d₁], by simp [d₂]⟩⟩
  have hdec : IsGluedOctagonDecomposition a₀ 0 a b [W₁, W₂]
      (Quotient.mk (unorientedConjSetoid 1 1) ⟨w_fill, hw_ess⟩) := by
    refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, w_fill, hw_ess, fun W hW ↦ ?_, ?_, rfl⟩
    · rcases List.mem_cons.mp hW with rfl | hW
      · rintro ⟨hW', hseam, _⟩; exact absurd hseam (by simp [W₁, c₃])
      · obtain rfl := List.mem_singleton.mp hW
        rintro ⟨hW', hseam, _⟩; exact absurd hseam (by simp [W₂, d₂])
    · refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, b, a⁻¹ * b, ?_, ?_, ?_⟩
      · left; exact ⟨0, 0, 0, rfl, rfl, by norm_num, by simp⟩
      · refine ⟨List.cons_ne_nil _ _, b, ?_, ?_⟩
        · left; exact ⟨0, 0, 0, rfl, rfl, by norm_num, by simp⟩
        · simp [octagonSeamChainWord, W₂, d₁]
      · simp [octagonSeamChainWord, W₁, c₁, c₂, w_fill, sq, mul_assoc]
  have hsum_pos : 0 < ([W₁, W₂].map (EssentialOctagonWalk.length a₀ b₀ a₀)).sum := by
    simpa using add_pos W₁.length_pos W₂.length_pos
  refine ⟨hw_ess, [W₁, W₂], rfl, hdec, hsum_pos, fun b' hb' _ W hW ↦ ?_⟩
  rcases List.mem_cons.mp hW with rfl | hW
  · exact hc_v hb'
  · obtain rfl := List.mem_singleton.mp hW
    exact hd_v hb'

/-- Regime-tight decomposition predicate for Case 1 (`SelfTangentCollarPants`):
* `(0, 3)`: `L_ext = 0` and `arcs = [W]` with `W.IsSeamClosed` representing `η` in `π₁(P)`;
* `(1, 1)`: `L_ext = 0` and `IsGluedOctagonDecomposition a τ₁₁ (ψ a₀) (ψ b₀) arcs η`;
* `(g, n) ∉ {(0, 3), (1, 1)}`: every walk in `arcs` is open (`¬ W.IsSeamClosed`) on interior
  cuffs, paired cyclically with exterior arcs `steps` of total fixed length
  `L_ext = ∑ ext.length`, matching coordinates mod `(2a, τ_A)` / `(2c, τ_C)` and representing
  `η` in `π₁(Orientable g n)`. -/
@[expose] def IsTightCollarOctagonDecomp :
    (g n : ℕ) → {m : ℕ} → {a b₀ c : ℝ} →
    (pieces : Fin m → CollarExteriorPiece g n) →
    (ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n) →
    (posOrient : Bool) → (τ₁₁ : ℝ) → (ψ₁₁ : pureBorderedAutSubgroup 1 1) →
    (attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))) →
    (attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c))) →
    ℝ → List (EssentialOctagonWalk a b₀ c) → EssentialCurve g n → Prop
  | 0, 3, _, _, _, _, _, ιP, posOrient, _, _, _, _, L_ext, arcs, η =>
    L_ext = 0 ∧ ∃ W, arcs = [W] ∧ W.IsSeamClosed ∧
      ∃ hw_ess : IsEssentialElement
          (ιP (octagonPantsClosedWord posOrient (.peripheral 0 3 0) (.peripheral 0 3 2)
            W.chords)),
        Quotient.mk (unorientedConjSetoid 0 3) ⟨_, hw_ess⟩ = η
  | 1, 1, _, a, _, c, _, _, _, τ₁₁, ψ₁₁, _, _, L_ext, arcs, η =>
    L_ext = 0 ∧ ∃ hc : c = a,
      IsGluedOctagonDecomposition a τ₁₁
        (ψ₁₁.1 (TauCeti.SurfaceGroup.Orientable.a 1 1 0))
        (ψ₁₁.1 (TauCeti.SurfaceGroup.Orientable.b 1 1 0)) (hc ▸ arcs) η
  | _, _, _, _, _, _, pieces, ιP, posOrient, _, _, attA, attC, L_ext, arcs, η =>
    ∃ (h_ne : arcs ≠ []) (h₀ : (arcs.head h_ne).chords ≠ [])
      (steps : List ((q : Fin _) × ExteriorGeodesicArc (pieces q)))
      (w : TauCeti.SurfaceGroup.Orientable _ _) (hw : IsEssentialElement w),
      L_ext = (steps.map (·.2.length)).sum ∧
      IsOctagonExtChainWord pieces ιP posOrient attA attC ((arcs.head h_ne).chords.head h₀).fst
        arcs steps w ∧
      Quotient.mk (unorientedConjSetoid _ _) ⟨w, hw⟩ = η

/-- Embedded self-tangent maximal boundary half-collar pair-of-pants datum `P(2a, x i₀, 2c) ⊆ Y`
with pinned interior/boundary cuffs, `HEq`-anchored cuff-shrinking deformation `deform`, rigid
exterior complement pieces, fixed Fenchel–Nielsen gluing twists, and tight doubled-octagon walk
decompositions. -/
structure SelfTangentCollarPants {g n : ℕ} {x : Fin n → ℝ}
    (Y : BorderedTeichmullerSpace g n x) (i₀ : Fin n) where
  /-- Half-length of the first interior/non-`i₀` boundary cuff of `P`. -/
  a : ℝ
  /-- Half-length of the second interior/non-`i₀` boundary cuff of `P`. -/
  c : ℝ
  /-- Topological identity of cuff `0` (`a`): either a boundary component `.inl j` or an interior
  simple primitive essential curve `.inr γ`. -/
  cuffA : Fin n ⊕ EssentialCurve g n
  /-- Topological identity of cuff `2` (`c`). -/
  cuffC : Fin n ⊕ EssentialCurve g n
  /-- Cuff-shrinking deformation replacing `x i₀` by `2 * b'` (`0 < b'`). -/
  deform : ∀ b' : ℝ, 0 < b' → BorderedTeichmullerSpace g n (Function.update x i₀ (2 * b'))
  a_pos : 0 < a
  c_pos : 0 < c
  b₀_pos : 0 < x i₀
  cuffA_ne_bdy : cuffA ≠ .inl i₀
  cuffC_ne_bdy : cuffC ≠ .inl i₀
  cuff_top :
    (g = 0 → n = 3 →
      ∃ jA jC : Fin n, jA ≠ i₀ ∧ jC ≠ i₀ ∧ jA ≠ jC ∧ cuffA = .inl jA ∧ cuffC = .inl jC) ∧
    (g = 1 → n = 1 → a = c ∧ ∃ γ : EssentialCurve g n, cuffA = .inr γ ∧ cuffC = .inr γ) ∧
    (¬ (g = 0 ∧ n = 3) → ¬ (g = 1 ∧ n = 1) →
      cuffA ≠ cuffC ∧ (∃ γ : EssentialCurve g n, cuffA = .inr γ ∨ cuffC = .inr γ) ∧
      ∀ γA γC : EssentialCurve g n,
        cuffA = .inr γA → cuffC = .inr γC → AreDisjointEssentialCurves g n γA γC)
  base_anchor : HEq (deform (x i₀ / 2) (half_pos b₀_pos)) Y
  /-- Fundamental-group inclusion `π₁(P) →* π₁(Y)` of the embedded collar pair of pants. -/
  inclP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n
  /-- Orientation handedness of `P` in `ℍ`. -/
  posOrient : Bool
  /-- Fenchel–Nielsen twist parameter on `(1, 1)`. -/
  twist11 : ℝ
  /-- Handle-basis pure mapping class automorphism on `(1, 1)`. -/
  handleAut11 : pureBorderedAutSubgroup 1 1
  /-- Number of connected components in `Y \ int(P)` (`0` for `(0, 3)` and `(1, 1)`, `1` or `2`
  otherwise). -/
  numExt : ℕ
  /-- Fixed marked exterior complement subsurfaces. -/
  extPieces : Fin numExt → CollarExteriorPiece g n
  /-- Exterior gluing attachment along cuff `0` when `cuffA` is interior. -/
  attA : Option (InteriorCuffAttachment extPieces inclP 0 (2 * a))
  /-- Exterior gluing attachment along cuff `2` when `cuffC` is interior. -/
  attC : Option (InteriorCuffAttachment extPieces inclP 2 (2 * c))
  ext_top :
    (g = 0 → n = 3 → numExt = 0) ∧
    (g = 1 → n = 1 → numExt = 0 ∧
      match g, n, x, i₀, cuffA, deform with
      | 1, 1, _, _, cuffA', deform' =>
        let a₀ := TauCeti.SurfaceGroup.Orientable.a 1 1 0
        let b₀g := TauCeti.SurfaceGroup.Orientable.b 1 1 0
        ∃ (ha_ess : IsEssentialElement (handleAut11.1 a₀))
          (hb_ess : IsEssentialElement (handleAut11.1 b₀g))
          (hab_ess : IsEssentialElement ((handleAut11.1 a₀)⁻¹ * handleAut11.1 b₀g)),
          cuffA' = .inr (Quotient.mk (unorientedConjSetoid 1 1) ⟨handleAut11.1 a₀, ha_ess⟩) ∧
          ∀ b' (hb' : 0 < b'),
            Real.cosh (curveLength (deform' b' hb')
              (Quotient.mk (unorientedConjSetoid 1 1) ⟨handleAut11.1 b₀g, hb_ess⟩) / 2) =
              Real.cosh (pantsBeta a b' a / 2) * Real.cosh (twist11 / 2) ∧
            Real.cosh (curveLength (deform' b' hb')
              (Quotient.mk (unorientedConjSetoid 1 1)
                ⟨(handleAut11.1 a₀)⁻¹ * handleAut11.1 b₀g, hab_ess⟩) / 2) =
              Real.cosh (pantsBeta a b' a / 2) * Real.cosh ((twist11 + 2 * a) / 2)
      | _, _, _, _, _, _ => True) ∧
    (¬ (g = 0 ∧ n = 3) → ¬ (g = 1 ∧ n = 1) →
      1 ≤ numExt ∧ numExt ≤ 2 ∧
      attA.isSome = cuffA.isRight ∧ attC.isSome = cuffC.isRight ∧
      (∀ a₀ a₂, attA = some a₀ → attC = some a₂ →
        a₀.pieceIdx ≠ a₂.pieceIdx ∨ ¬ HEq a₀.pieceBdy a₂.pieceBdy) ∧
      1 + ∑ q : Fin numExt,
        (2 * (extPieces q).subGenus + (extPieces q).numBoundary - 2) = 2 * g + n - 2)
  pants_rigidity :
    ∃ (rep₀ : MarkedBorderedSurface g n x) (P₀ : MarkedBorderedSurface 0 3 ![2 * a, x i₀, 2 * c])
      (σ₀ : PSL(2, ℝ)),
      Quotient.mk (borderedTeichmullerSetoid g n x) rep₀ = Y ∧
      IsSubsurfaceCoreEmbedding rep₀ P₀ inclP σ₀ ∧
      ∀ b' (hb' : 0 < b'),
        ∃ (rep : MarkedBorderedSurface g n (Function.update x i₀ (2 * b')))
          (P : MarkedBorderedSurface 0 3 ![2 * a, 2 * b', 2 * c])
          (σP : PSL(2, ℝ)) (σQ : Fin numExt → PSL(2, ℝ)),
          Quotient.mk (borderedTeichmullerSetoid g n (Function.update x i₀ (2 * b'))) rep =
            deform b' hb' ∧
          IsSubsurfaceCoreEmbedding rep P inclP σP ∧
          IsCanonicalPantsFrame a b' c P posOrient ∧
          IsCollarCuffMatch rep inclP 0 (2 * a) cuffA ∧
          IsCollarCuffMatch rep inclP 1 (2 * b') (.inl i₀) ∧
          IsCollarCuffMatch rep inclP 2 (2 * c) cuffC ∧
          (∀ ξ : EssentialCurve g n,
            Disjoint (borderedCurveImage rep₀ ξ)
              (QuotientSurface.mk rep₀.group '' (σ₀ • interior P₀.core)) →
            curveLength (deform b' hb') ξ = curveLength Y ξ) ∧
          (¬ (g = 0 ∧ n = 3) → ¬ (g = 1 ∧ n = 1) →
            (∀ q, IsSubsurfaceCoreEmbedding rep (extPieces q).surface (extPieces q).incl (σQ q) ∧
              Disjoint (QuotientSurface.mk rep.group '' (σP • interior P.core))
                (QuotientSurface.mk rep.group '' (σQ q • interior (extPieces q).surface.core))) ∧
            (∀ q₁ q₂, q₁ ≠ q₂ →
              Disjoint
                (QuotientSurface.mk rep.group '' (σQ q₁ • interior (extPieces q₁).surface.core))
                (QuotientSurface.mk rep.group '' (σQ q₂ • interior (extPieces q₂).surface.core))) ∧
            (∀ a₀, attA = some a₀ →
              ((rep.marking a₀.bridge : PSL(2, ℝ)) • (σQ a₀.pieceIdx •
                TauCeti.UpperHalfPlane.geodesicLine
                  ((extPieces a₀.pieceIdx).boundaryShift a₀.pieceBdy) (-a₀.twist))) =
                σP • UpperHalfPlane.I) ∧
            (∀ a₂, attC = some a₂ →
              ((rep.marking a₂.bridge : PSL(2, ℝ)) • (σQ a₂.pieceIdx •
                TauCeti.UpperHalfPlane.geodesicLine
                  ((extPieces a₂.pieceIdx).boundaryShift a₂.pieceBdy) (-a₂.twist))) =
                σP • UpperHalfPlane.fermiCoord (pantsBeta a b' c) 0))
  collar_area_le : 2 * (x i₀ / 2) * Real.sinh (pantsCollarWidth a (x i₀ / 2) c) ≤ borderedArea g n
  filling_decomp : ∀ η : EssentialCurve g n, IsFillingCurve g n η →
    (∀ b' (hb' : 0 < b'), b' ≤ x i₀ / 2 → curveLength (deform b' hb') η ≤ curveLength Y η) ∧
    ∃ (L_ext : ℝ) (arcs : List (EssentialOctagonWalk a (x i₀ / 2) c)),
      0 ≤ L_ext ∧ arcs ≠ [] ∧
      IsTightCollarOctagonDecomp g n extPieces inclP posOrient twist11 handleAut11 attA attC
        L_ext arcs η ∧
      curveLength Y η =
        L_ext + (arcs.map (EssentialOctagonWalk.length a (x i₀ / 2) c)).sum ∧
      ∀ b' (hb' : 0 < b'), b' ≤ x i₀ / 2 →
        pantsAlpha a (x i₀ / 2) c ≤ pantsAlpha a b' c →
        pantsGamma a (x i₀ / 2) c ≤ pantsGamma a b' c →
        curveLength (deform b' hb') η ≤
          L_ext + (arcs.map (EssentialOctagonWalk.length a b' c)).sum

/-- Embedded inter-boundary maximal half-collar pair-of-pants datum `P(2a, x i₀, x i₁) ⊆ Y`
(`i₁ ≠ i₀`) with pinned third cuff `cuffA`, `HEq`-anchored simultaneous cuff-shrinking deformation
`deform`, rigid exterior complement, fixed Fenchel–Nielsen twist, and tight single-hexagon walk
decompositions. -/
structure InterBoundaryCollarPants {g n : ℕ} {x : Fin n → ℝ}
    (Y : BorderedTeichmullerSpace g n x) (i₀ : Fin n) where
  /-- Index of the second boundary component met by the maximal half-collar of `i₀`. -/
  i₁ : Fin n
  /-- Half-length of the third cuff of `P`. -/
  a : ℝ
  /-- Topological identity of cuff `0` (`a`): `.inl i₂` when `(g, n) = (0, 3)`, or `.inr γ`
  otherwise. -/
  cuffA : Fin n ⊕ EssentialCurve g n
  /-- Simultaneous cuff-shrinking deformation replacing `(x i₀, x i₁)` by `(2 * b', 2 * c')`. -/
  deform : ∀ b' c' : ℝ, 0 < b' → 0 < c' →
    BorderedTeichmullerSpace g n (Function.update (Function.update x i₀ (2 * b')) i₁ (2 * c'))
  ne_cuff : i₁ ≠ i₀
  a_pos : 0 < a
  b₀_pos : 0 < x i₀
  c₀_pos : 0 < x i₁
  cuffA_ne_bdy₀ : cuffA ≠ .inl i₀
  cuffA_ne_bdy₁ : cuffA ≠ .inl i₁
  cuff_top :
    (g = 0 → n = 3 → ∃ i₂ : Fin n, i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ cuffA = .inl i₂) ∧
    (¬ (g = 0 ∧ n = 3) → ∃ γ : EssentialCurve g n, cuffA = .inr γ)
  base_anchor : HEq (deform (x i₀ / 2) (x i₁ / 2) (half_pos b₀_pos) (half_pos c₀_pos)) Y
  /-- Fundamental-group inclusion `π₁(P) →* π₁(Y)` of the embedded collar pair of pants. -/
  inclP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n
  /-- Orientation handedness of `P` in `ℍ`. -/
  posOrient : Bool
  /-- Number of connected components in `Y \ int(P)` (`0` when `(g, n) = (0, 3)`, `1` otherwise). -/
  numExt : ℕ
  /-- Fixed marked exterior complement subsurface(s). -/
  extPieces : Fin numExt → CollarExteriorPiece g n
  /-- Exterior gluing attachment along cuff `0` when `(g, n) ≠ (0, 3)`. -/
  attA : Option (InteriorCuffAttachment extPieces inclP 0 (2 * a))
  ext_top :
    (g = 0 → n = 3 → numExt = 0) ∧
    (¬ (g = 0 ∧ n = 3) →
      numExt = 1 ∧ attA.isSome = true ∧
      1 + ∑ q : Fin numExt,
        (2 * (extPieces q).subGenus + (extPieces q).numBoundary - 2) = 2 * g + n - 2)
  pants_rigidity :
    ∃ (rep₀ : MarkedBorderedSurface g n x)
      (P₀ : MarkedBorderedSurface 0 3 ![2 * a, x i₀, x i₁]) (σ₀ : PSL(2, ℝ)),
      Quotient.mk (borderedTeichmullerSetoid g n x) rep₀ = Y ∧
      IsSubsurfaceCoreEmbedding rep₀ P₀ inclP σ₀ ∧
      ∀ b' c' (hb' : 0 < b') (hc' : 0 < c'),
        ∃ (rep : MarkedBorderedSurface g n
            (Function.update (Function.update x i₀ (2 * b')) i₁ (2 * c')))
          (P : MarkedBorderedSurface 0 3 ![2 * a, 2 * b', 2 * c'])
          (σP : PSL(2, ℝ)) (σQ : Fin numExt → PSL(2, ℝ)),
          Quotient.mk (borderedTeichmullerSetoid g n
            (Function.update (Function.update x i₀ (2 * b')) i₁ (2 * c'))) rep =
            deform b' c' hb' hc' ∧
          IsSubsurfaceCoreEmbedding rep P inclP σP ∧
          IsCanonicalPantsFrame a b' c' P posOrient ∧
          IsCollarCuffMatch rep inclP 0 (2 * a) cuffA ∧
          IsCollarCuffMatch rep inclP 1 (2 * b') (.inl i₀) ∧
          IsCollarCuffMatch rep inclP 2 (2 * c') (.inl i₁) ∧
          (∀ ξ : EssentialCurve g n,
            Disjoint (borderedCurveImage rep₀ ξ)
              (QuotientSurface.mk rep₀.group '' (σ₀ • interior P₀.core)) →
            curveLength (deform b' c' hb' hc') ξ = curveLength Y ξ) ∧
          (¬ (g = 0 ∧ n = 3) →
            (∀ q, IsSubsurfaceCoreEmbedding rep (extPieces q).surface (extPieces q).incl (σQ q) ∧
              Disjoint (QuotientSurface.mk rep.group '' (σP • interior P.core))
                (QuotientSurface.mk rep.group '' (σQ q • interior (extPieces q).surface.core))) ∧
            (∀ q₁ q₂, q₁ ≠ q₂ →
              Disjoint
                (QuotientSurface.mk rep.group '' (σQ q₁ • interior (extPieces q₁).surface.core))
                (QuotientSurface.mk rep.group '' (σQ q₂ • interior (extPieces q₂).surface.core))) ∧
            ∀ a₀, attA = some a₀ →
              ((rep.marking a₀.bridge : PSL(2, ℝ)) • (σQ a₀.pieceIdx •
                TauCeti.UpperHalfPlane.geodesicLine
                  ((extPieces a₀.pieceIdx).boundaryShift a₀.pieceBdy) (-a₀.twist))) =
                σP • UpperHalfPlane.I)
  collar_area_le :
    2 * (x i₀ / 2) * Real.sinh (pantsAlpha a (x i₀ / 2) (x i₁ / 2)) ≤ borderedArea g n
  filling_decomp : ∀ η : EssentialCurve g n, IsFillingCurve g n η →
    (∀ b' c' (hb' : 0 < b') (hc' : 0 < c'), b' ≤ x i₀ / 2 → c' ≤ x i₁ / 2 →
      curveLength (deform b' c' hb' hc') η ≤ curveLength Y η) ∧
    ∃ (L_ext : ℝ) (arcs : List (EssentialHexagonWalk a (x i₀ / 2) (x i₁ / 2))),
      0 ≤ L_ext ∧ arcs ≠ [] ∧
      IsTightCollarHexagonDecomp g n extPieces inclP posOrient attA L_ext arcs η ∧
      curveLength Y η =
        L_ext + (arcs.map (EssentialHexagonWalk.length a (x i₀ / 2) (x i₁ / 2))).sum ∧
      ∀ b' c' (hb' : 0 < b') (hc' : 0 < c'), b' ≤ x i₀ / 2 → c' ≤ x i₁ / 2 →
        pantsAlpha a (x i₀ / 2) (x i₁ / 2) ≤ pantsAlpha a b' c' →
        pantsBeta a (x i₀ / 2) (x i₁ / 2) ≤ pantsBeta a b' c' →
        pantsGamma a (x i₀ / 2) (x i₁ / 2) ≤ pantsGamma a b' c' →
        curveLength (deform b' c' hb' hc') η ≤
          L_ext + (arcs.map (EssentialHexagonWalk.length a b' c')).sum

/-- At `n = 1` (including `(1, 1)`), inter-boundary tangency is impossible, so
`parlier_boundary_collar_pants_gluing` forces Case 1 (`SelfTangentCollarPants`). -/
theorem isEmpty_interBoundaryCollarPants_one {g : ℕ} {x : Fin 1 → ℝ}
    (Y : BorderedTeichmullerSpace g 1 x) (i₀ : Fin 1) :
    IsEmpty (InterBoundaryCollarPants Y i₀) :=
  ⟨fun h ↦ h.ne_cuff (Subsingleton.elim h.i₁ i₀)⟩

/-- Sharpness of `1 ≤ 2g - 2 + n`: when `2g - 2 + n ≤ 0` and all cuff lengths are positive,
neither `SelfTangentCollarPants` nor `InterBoundaryCollarPants` can be inhabited. -/
theorem isEmpty_collarPants_of_euler_nonpos {g n : ℕ} (heuler : 2 * (g : ℤ) - 2 + (n : ℤ) ≤ 0)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (Y : BorderedTeichmullerSpace g n x) (i₀ : Fin n) :
    IsEmpty (SelfTangentCollarPants Y i₀) ∧ IsEmpty (InterBoundaryCollarPants Y i₀) := by
  have harea : borderedArea g n ≤ 0 := by
    have heR : 2 * (g : ℝ) - 2 + (n : ℝ) ≤ 0 := by exact_mod_cast heuler
    change 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)) ≤ 0; nlinarith [Real.pi_pos]
  refine ⟨⟨fun h ↦ ?_⟩, ⟨fun h ↦ ?_⟩⟩
  · linarith [h.collar_area_le, mul_pos (show 0 < 2 * (x i₀ / 2) by linarith [hx i₀])
      (Real.sinh_pos_iff.mpr (cosh_pantsCollarWidth h.c h.a_pos (half_pos (hx i₀))).1)]
  · linarith [h.collar_area_le, mul_pos (show 0 < 2 * (x i₀ / 2) by linarith [hx i₀])
      (Real.sinh_pos_iff.mpr (pantsAlpha_pos h.a (half_pos (hx i₀)) (half_pos (hx h.i₁))))]

private lemma borderedCurveLength_heq {g n : ℕ} {x L : Fin n → ℝ}
    {Y : BorderedTeichmullerSpace g n x} {Z : BorderedTeichmullerSpace g n L}
    (η : EssentialCurve g n) (hL : L = x) (hZ : HEq Z Y) :
    curveLength Z η = curveLength Y η := by
  subst hL; rw [eq_of_heq hZ]

private lemma update_half_eq {n : ℕ} (x : Fin n → ℝ) (i₀ : Fin n) :
    Function.update x i₀ (2 * (x i₀ / 2)) = x := by
  ext k; by_cases hk : k = i₀ <;> simp [hk]; ring

private lemma update_two_half_eq {n : ℕ} (x : Fin n → ℝ) {i₀ i₁ : Fin n} (hne : i₁ ≠ i₀) :
    Function.update (Function.update x i₀ (2 * (x i₀ / 2))) i₁ (2 * (x i₁ / 2)) = x := by
  ext k
  by_cases hk₁ : k = i₁
  · subst hk₁; simp; ring
  · by_cases hk₀ : k = i₀
    · subst hk₀; rw [Function.update_of_ne hne.symm]; simp; ring
    · simp [hk₁, hk₀]

/-- Cuff-pinning sharpness under standard Lean axioms for `SelfTangentCollarPants` and
`InterBoundaryCollarPants`:
1. In Case 1 on `(0, 3)`, `a` and `c` are pinned to `x jA / 2` and `x jC / 2`; on `(1, 1)`,
   `a = c` and `2a = curveLength Y γ`; in general every interior cuff `.inr γ` pins
   `curveLength (deform b' hb') γ` identically across all `b' > 0`.
2. In Case 2 on `(0, 3)`, `a` is pinned to `x i₂ / 2` for the third cuff `i₂ ∉ {i₀, i₁}`. -/
theorem collarPants_cuff_pinning {g n : ℕ} {x : Fin n → ℝ}
    {Y : BorderedTeichmullerSpace g n x} {i₀ : Fin n} :
    (∀ S : SelfTangentCollarPants Y i₀,
      (g = 0 → n = 3 → ∃ jA jC : Fin n,
        jA ≠ i₀ ∧ jC ≠ i₀ ∧ jA ≠ jC ∧ 2 * S.a = x jA ∧ 2 * S.c = x jC) ∧
      (g = 1 → n = 1 → S.a = S.c ∧ ∃ γ : EssentialCurve g n,
        S.cuffA = .inr γ ∧ S.cuffC = .inr γ ∧
        2 * S.a = curveLength Y γ ∧
        ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γ = 2 * S.a) ∧
      (∀ γA : EssentialCurve g n, S.cuffA = .inr γA →
        2 * S.a = curveLength Y γA ∧
        ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γA = 2 * S.a) ∧
      (∀ γC : EssentialCurve g n, S.cuffC = .inr γC →
        2 * S.c = curveLength Y γC ∧
        ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γC = 2 * S.c)) ∧
    (∀ T : InterBoundaryCollarPants Y i₀,
      (g = 0 → n = 3 → ∃ i₂ : Fin n, i₂ ≠ i₀ ∧ i₂ ≠ T.i₁ ∧ T.a = x i₂ / 2) ∧
      (∀ γA : EssentialCurve g n, T.cuffA = .inr γA →
        2 * T.a = curveLength Y γA ∧
        ∀ b' c' (hb' : 0 < b') (hc' : 0 < c'),
          curveLength (T.deform b' c' hb' hc') γA = 2 * T.a)) := by
  refine ⟨fun S ↦ ?_, fun T ↦ ?_⟩
  · rcases S.pants_rigidity with ⟨_, _, _, _, h0⟩
    have hrig := h0.2
    have hcA : ∀ γA, S.cuffA = .inr γA → 2 * S.a = curveLength Y γA ∧
        ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γA = 2 * S.a := fun γA hγ ↦ by
      have hl : ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γA = 2 * S.a := fun b' hb' ↦ by
        rcases hrig b' hb' with ⟨rep, _, _, _, hr⟩
        have hmA := hr.2.2.2.1
        rw [hγ] at hmA; rw [← hr.1]; exact hmA.2.2.1.symm
      exact ⟨(hl _ (half_pos S.b₀_pos)).symm.trans
        (borderedCurveLength_heq γA (update_half_eq x i₀) S.base_anchor), hl⟩
    have hcC : ∀ γC, S.cuffC = .inr γC → 2 * S.c = curveLength Y γC ∧
        ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γC = 2 * S.c := fun γC hγ ↦ by
      have hl : ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') γC = 2 * S.c := fun b' hb' ↦ by
        rcases hrig b' hb' with ⟨rep, _, _, _, hr⟩
        have hmC := hr.2.2.2.2.2.1
        rw [hγ] at hmC; rw [← hr.1]; exact hmC.2.2.1.symm
      exact ⟨(hl _ (half_pos S.b₀_pos)).symm.trans
        (borderedCurveLength_heq γC (update_half_eq x i₀) S.base_anchor), hl⟩
    refine ⟨fun hg hn ↦ ?_, fun hg hn ↦ ?_, hcA, hcC⟩
    · obtain ⟨jA, jC, hjA, hjC, hne, hcA', hcC'⟩ := S.cuff_top.1 hg hn
      rcases hrig (x i₀ / 2) (half_pos S.b₀_pos) with ⟨_, _, _, _, hr⟩
      have hmA := hr.2.2.2.1; have hmC := hr.2.2.2.2.2.1
      rw [hcA'] at hmA; rw [hcC'] at hmC
      exact ⟨jA, jC, hjA, hjC, hne, hmA.2.1.trans (Function.update_of_ne hjA _ _),
        hmC.2.1.trans (Function.update_of_ne hjC _ _)⟩
    · obtain ⟨hac, γ, hcA', hcC'⟩ := S.cuff_top.2.1 hg hn
      exact ⟨hac, γ, hcA', hcC', hcA γ hcA'⟩
  · rcases T.pants_rigidity with ⟨_, _, _, _, h0⟩
    have hrig := h0.2
    have hcA : ∀ γA, T.cuffA = .inr γA → 2 * T.a = curveLength Y γA ∧
        ∀ b' c' (hb' : 0 < b') (hc' : 0 < c'),
          curveLength (T.deform b' c' hb' hc') γA = 2 * T.a := fun γA hγ ↦ by
      have hl : ∀ b' c' (hb' : 0 < b') (hc' : 0 < c'),
          curveLength (T.deform b' c' hb' hc') γA = 2 * T.a := fun b' c' hb' hc' ↦ by
        rcases hrig b' c' hb' hc' with ⟨rep, _, _, _, hr⟩
        have hmA := hr.2.2.2.1
        rw [hγ] at hmA; rw [← hr.1]; exact hmA.2.2.1.symm
      exact ⟨(hl _ _ (half_pos T.b₀_pos) (half_pos T.c₀_pos)).symm.trans
        (borderedCurveLength_heq γA (update_two_half_eq x T.ne_cuff) T.base_anchor), hl⟩
    refine ⟨fun hg hn ↦ ?_, hcA⟩
    obtain ⟨i₂, hi₂₀, hi₂₁, hcA'⟩ := T.cuff_top.1 hg hn
    rcases hrig (x i₀ / 2) (x T.i₁ / 2) (half_pos T.b₀_pos) (half_pos T.c₀_pos) with
      ⟨_, _, _, _, hr⟩
    have hmA := hr.2.2.2.1
    rw [hcA'] at hmA
    have hu : Function.update (Function.update x i₀ (2 * (x i₀ / 2))) T.i₁
        (2 * (x T.i₁ / 2)) i₂ = x i₂ := by
      rw [Function.update_of_ne hi₂₁, Function.update_of_ne hi₂₀]
    exact ⟨i₂, hi₂₀, hi₂₁, by linarith [hmA.2.1, hu]⟩

/-- Basepoint anchoring and exterior curve rigidity under standard Lean axioms: evaluating `deform`
at the initial cuff half-length(s) recovers `curveLength Y η` on all curves, and every essential
curve disjoint from the embedded pants interior has constant length under deformation. -/
theorem collarPants_basepoint_and_exterior_rigidity {g n : ℕ} {x : Fin n → ℝ}
    {Y : BorderedTeichmullerSpace g n x} {i₀ : Fin n} :
    (∀ S : SelfTangentCollarPants Y i₀,
      (∀ η : EssentialCurve g n,
        curveLength (S.deform (x i₀ / 2) (half_pos S.b₀_pos)) η = curveLength Y η) ∧
      ∃ (rep₀ : MarkedBorderedSurface g n x)
        (P₀ : MarkedBorderedSurface 0 3 ![2 * S.a, x i₀, 2 * S.c]) (σ₀ : PSL(2, ℝ)),
        Quotient.mk (borderedTeichmullerSetoid g n x) rep₀ = Y ∧
        ∀ ξ : EssentialCurve g n,
          Disjoint (borderedCurveImage rep₀ ξ)
            (QuotientSurface.mk rep₀.group '' (σ₀ • interior P₀.core)) →
          ∀ b' (hb' : 0 < b'), curveLength (S.deform b' hb') ξ = curveLength Y ξ) ∧
    (∀ T : InterBoundaryCollarPants Y i₀,
      (∀ η : EssentialCurve g n,
        curveLength (T.deform (x i₀ / 2) (x T.i₁ / 2) (half_pos T.b₀_pos)
          (half_pos T.c₀_pos)) η = curveLength Y η) ∧
      ∃ (rep₀ : MarkedBorderedSurface g n x)
        (P₀ : MarkedBorderedSurface 0 3 ![2 * T.a, x i₀, x T.i₁]) (σ₀ : PSL(2, ℝ)),
        Quotient.mk (borderedTeichmullerSetoid g n x) rep₀ = Y ∧
        ∀ ξ : EssentialCurve g n,
          Disjoint (borderedCurveImage rep₀ ξ)
            (QuotientSurface.mk rep₀.group '' (σ₀ • interior P₀.core)) →
          ∀ b' c' (hb' : 0 < b') (hc' : 0 < c'),
            curveLength (T.deform b' c' hb' hc') ξ = curveLength Y ξ) := by
  refine ⟨fun S ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨rep₀, P₀, σ₀, hrep₀, -, hrig⟩ := S.pants_rigidity
    exact ⟨fun η ↦ borderedCurveLength_heq η (update_half_eq x i₀) S.base_anchor,
      rep₀, P₀, σ₀, hrep₀, fun ξ hdisj b' hb' ↦
        (hrig b' hb').choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 ξ hdisj⟩
  · obtain ⟨rep₀, P₀, σ₀, hrep₀, -, hrig⟩ := T.pants_rigidity
    exact ⟨fun η ↦ borderedCurveLength_heq η (update_two_half_eq x T.ne_cuff) T.base_anchor,
      rep₀, P₀, σ₀, hrep₀, fun ξ hdisj b' c' hb' hc' ↦
        (hrig b' c' hb' hc').choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 ξ hdisj⟩

private lemma isTightCollarOctagonDecomp_of_ne {g n m : ℕ} {a b₀ c : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool} {τ₁₁ : ℝ} {ψ₁₁ : pureBorderedAutSubgroup 1 1}
    {attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))}
    {attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c))}
    {L_ext : ℝ} {arcs : List (EssentialOctagonWalk a b₀ c)} {η : EssentialCurve g n}
    (hne03 : ¬ (g = 0 ∧ n = 3)) (hne11 : ¬ (g = 1 ∧ n = 1))
    (hdec : IsTightCollarOctagonDecomp g n pieces ιP posOrient τ₁₁ ψ₁₁ attA attC L_ext arcs η) :
    ∃ (h_ne : arcs ≠ []) (h₀ : (arcs.head h_ne).chords ≠ [])
      (steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q)))
      (w : TauCeti.SurfaceGroup.Orientable g n) (_ : IsEssentialElement w),
      L_ext = (steps.map (·.2.length)).sum ∧
      IsOctagonExtChainWord pieces ιP posOrient attA attC ((arcs.head h_ne).chords.head h₀).fst
        arcs steps w := by
  rcases g with _ | _ | g' <;> rcases n with _ | _ | _ | _ | n'
  · obtain ⟨h1, h2, st, w, hw, hl, hch, -⟩ := hdec; exact ⟨h1, h2, st, w, hw, hl, hch⟩
  · obtain ⟨h1, h2, st, w, hw, hl, hch, -⟩ := hdec; exact ⟨h1, h2, st, w, hw, hl, hch⟩
  · obtain ⟨h1, h2, st, w, hw, hl, hch, -⟩ := hdec; exact ⟨h1, h2, st, w, hw, hl, hch⟩
  · exact (hne03 ⟨rfl, rfl⟩).elim
  · obtain ⟨h1, h2, st, w, hw, hl, hch, -⟩ := hdec; exact ⟨h1, h2, st, w, hw, hl, hch⟩
  · obtain ⟨h1, h2, st, w, hw, hl, hch, -⟩ := hdec; exact ⟨h1, h2, st, w, hw, hl, hch⟩
  · exact (hne11 ⟨rfl, rfl⟩).elim
  all_goals exact
    let ⟨h1, h2, st, w, hw, hl, hch, _⟩ := hdec; ⟨h1, h2, st, w, hw, hl, hch⟩

/-- Sharpness under standard Lean axioms for `L_ext` and walk openness:
1. Whenever `(g, n) = (0, 3)` or `(1, 1)`, `L_ext = 0` (any positive exterior slack fails).
2. Whenever `(g, n) ≠ (0, 3)`, no seam-closed `EssentialOctagonWalk` (`W.IsSeamClosed`) and no
   seam-closed even-length `EssentialHexagonWalk` (`(head).fst.sideTag ≠ 0`) can belong to `arcs`.
3. Whenever `(g, n) ∉ {(0, 3), (1, 1)}`, `0 < L_ext` and `L_ext` equals the exact sum of the fixed
   exterior geodesic arc lengths. -/
theorem isTightCollarDecomp_open_and_extLength {g n m : ℕ} {a b₀ c : ℝ}
    {pieces : Fin m → CollarExteriorPiece g n}
    {ιP : TauCeti.SurfaceGroup.Orientable 0 3 →* TauCeti.SurfaceGroup.Orientable g n}
    {posOrient : Bool} {τ₁₁ : ℝ} {ψ₁₁ : pureBorderedAutSubgroup 1 1}
    {attA : Option (InteriorCuffAttachment pieces ιP 0 (2 * a))}
    {attC : Option (InteriorCuffAttachment pieces ιP 2 (2 * c))} :
    (∀ {L_ext : ℝ} {arcs : List (EssentialOctagonWalk a b₀ c)} {η : EssentialCurve g n},
      IsTightCollarOctagonDecomp g n pieces ιP posOrient τ₁₁ ψ₁₁ attA attC L_ext arcs η →
      ((g = 0 ∧ n = 3) ∨ (g = 1 ∧ n = 1) → L_ext = 0) ∧
      (¬ (g = 0 ∧ n = 3) → ∀ W ∈ arcs, ¬ W.IsSeamClosed) ∧
      (¬ (g = 0 ∧ n = 3) → ¬ (g = 1 ∧ n = 1) →
        0 < L_ext ∧ ∃ steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q)),
          steps ≠ [] ∧ L_ext = (steps.map (·.2.length)).sum)) ∧
    (∀ {L_ext : ℝ} {arcs : List (EssentialHexagonWalk a b₀ c)} {η : EssentialCurve g n},
      IsTightCollarHexagonDecomp g n pieces ιP posOrient attA L_ext arcs η →
      (g = 0 → n = 3 → L_ext = 0) ∧
      (¬ (g = 0 ∧ n = 3) →
        (∀ W ∈ arcs, ∃ h : W.chords ≠ [],
          (W.chords.head h).fst.sideTag = 0 ∧ (W.chords.getLast h).snd.sideTag = 0) ∧
        0 < L_ext ∧ ∃ steps : List ((q : Fin m) × ExteriorGeodesicArc (pieces q)),
          steps ≠ [] ∧ L_ext = (steps.map (·.2.length)).sum)) := by
  refine ⟨fun hdec ↦ ⟨?_, fun hne03 W hW ↦ ?_, fun hne03 hne11 ↦ ?_⟩,
    fun hdec ↦ ⟨?_, fun hne03 ↦ ?_⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hdec.1
  · by_cases h11 : g = 1 ∧ n = 1
    · rcases h11 with ⟨rfl, rfl⟩
      obtain ⟨-, hc, hgl⟩ := hdec; subst hc
      exact (isGluedOctagonDecomposition_open hgl).2 W hW |>.2.2.2
    · obtain ⟨_, _, _, _, _, _, hch⟩ := isTightCollarOctagonDecomp_of_ne hne03 h11 hdec
      exact isOctagonExtChainWord_open hch W hW
  · obtain ⟨h_ne, _, steps, _, _, hL, hch⟩ := isTightCollarOctagonDecomp_of_ne hne03 hne11 hdec
    obtain ⟨hst_ne, hpos⟩ := isOctagonExtChainWord_steps_pos h_ne hch
    exact ⟨hL ▸ hpos, steps, hst_ne, hL⟩
  · rintro rfl rfl; exact hdec.1
  · obtain ⟨_, h_ne, _, _, _, steps, _, _, _, _, hL, hch⟩ :=
      isTightCollarHexagonDecomp_of_ne hne03 hdec
    obtain ⟨hst_ne, hpos⟩ := isHexagonExtChainWord_steps_pos h_ne hch
    exact ⟨isHexagonExtChainWord_open hch, hL ▸ hpos, steps, hst_ne, hL⟩

/-- **Parlier–Buser Maximal Boundary Half-Collar Dichotomy and Seam-Glued Pants Deformation**
(H. Parlier, *Ann. Acad. Sci. Fenn. Math.* **30** (2005), 227–236, Theorem 1.1 and Lemma 3.1;
P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
Birkhäuser, 1992, Theorems 1.6.6, 3.1.7, 4.1.1, and §6.2–6.3, DOI `10.1007/978-0-8176-4992-0`;
A. Papadopoulos and G. Théret, *Shortening all the simple closed geodesics on surfaces with
boundary*, *Proc. Amer. Math. Soc.* **138** (2010), 1775–1784, Theorem 1.1,
DOI `10.1090/S0002-9939-09-10195-8`):

Expanding a metric half-collar from a longest boundary component `i₀` (`b₀ = x i₀ / 2`) of
`Y : BorderedTeichmullerSpace g n x` until first tangency yields an embedded geodesic pair of pants
`P ⊆ Y` with pinned cuffs, `HEq`-anchored cuff-shrinking deformation, rigid exterior complement, and
tight coordinate-matched homotopy-word walk decompositions, either by self-tangency (Case 1,
`SelfTangentCollarPants Y i₀`) or by tangency with another cuff `i₁ ≠ i₀` when `2 ≤ n` (Case 2,
`InterBoundaryCollarPants Y i₀`). Registered as a `megatheorem` because full Fenchel–Nielsen
bordered-surface collar expansion and strip-deformation geometry requires `> 5,000` LOC of absent
hyperbolic-surface infrastructure. -/
megatheorem parlier_boundary_collar_pants_gluing (g n : ℕ) (hn : 1 ≤ n)
    (heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (Y : BorderedTeichmullerSpace g n x) (i₀ : Fin n) (hmax : ∀ i, x i ≤ x i₀) :
    Nonempty (SelfTangentCollarPants Y i₀) ∨ (2 ≤ n ∧ Nonempty (InterBoundaryCollarPants Y i₀))

/-- **Parlier–Buser Maximal Boundary Half-Collar Deformation on a Once-Holed Torus**
(H. Parlier, *Ann. Acad. Sci. Fenn. Math.* **30** (2005), 227–236, Theorem 1.1 and Lemma 3.1;
P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, 1992, §6.2–6.3,
DOI `10.1007/978-0-8176-4992-0`; A. Papadopoulos and G. Théret, *Proc. Amer. Math. Soc.* **138**
(2010), 1775–1784, Theorem 1.1, DOI `10.1090/S0002-9939-09-10195-8`):

Expanding the metric half-collar around the boundary of `Y : BorderedTeichmullerSpace 1 1 x` until
self-tangency cuts `Y` along a primitive simple non-separating essential geodesic `γ` of pinned
length `2a = curveLength Y γ` into a single pair of pants `P(2a, x 0, 2a)`, deduced as the
`(g, n) = (1, 1)` specialization of `parlier_boundary_collar_pants_gluing`. -/
@[megatheorem_corollary]
theorem parlier_onceHoledTorus_collar_deformation (x : Fin 1 → ℝ) (hx : 0 < x 0)
    (Y : BorderedTeichmullerSpace 1 1 x) :
    let b₀ := x 0 / 2
    ∃ (γ : EssentialCurve 1 1) (a τ : ℝ) (ψ : pureBorderedAutSubgroup 1 1)
      (deform : ∀ b' : ℝ, 0 < b' →
        BorderedTeichmullerSpace 1 1 (Function.update x 0 (2 * b'))),
      IsSimpleEssentialCurve 1 1 γ ∧
      IsPrimitiveEssentialCurve 1 1 γ ∧
      (∃ ha_ess : IsEssentialElement (ψ.1 (TauCeti.SurfaceGroup.Orientable.a 1 1 0)),
        Quotient.mk (unorientedConjSetoid 1 1)
          ⟨ψ.1 (TauCeti.SurfaceGroup.Orientable.a 1 1 0), ha_ess⟩ = γ) ∧
      2 * a = curveLength Y γ ∧
      HEq (deform b₀ (half_pos hx)) Y ∧
      (∀ b' (hb' : 0 < b'), curveLength (deform b' hb') γ = 2 * a) ∧
      2 * b₀ * Real.sinh (pantsCollarWidth a b₀ a) ≤ borderedArea 1 1 ∧
      ∀ η : EssentialCurve 1 1, IsFillingCurve 1 1 η →
        (∀ b' (hb' : 0 < b'), b' ≤ b₀ → curveLength (deform b' hb') η ≤ curveLength Y η) ∧
        ∃ arcs : List (EssentialOctagonWalk a b₀ a),
          IsGluedOctagonDecomposition a τ
            (ψ.1 (TauCeti.SurfaceGroup.Orientable.a 1 1 0))
            (ψ.1 (TauCeti.SurfaceGroup.Orientable.b 1 1 0)) arcs η ∧
          curveLength Y η = (arcs.map (EssentialOctagonWalk.length a b₀ a)).sum ∧
          ∀ b' (hb' : 0 < b'), b' ≤ b₀ →
            pantsAlpha a b₀ a ≤ pantsAlpha a b' a →
            pantsGamma a b₀ a ≤ pantsGamma a b' a →
            curveLength (deform b' hb') η ≤
              (arcs.map (EssentialOctagonWalk.length a b' a)).sum := by
  intro b₀
  rcases parlier_boundary_collar_pants_gluing 1 1 le_rfl (by omega) x
      (fun i ↦ by simpa [Subsingleton.elim i 0] using hx) Y 0
      (fun i ↦ by simp [Subsingleton.elim i 0]) with hS | ⟨h2, -⟩
  · obtain ⟨S⟩ := hS
    obtain ⟨hac, γ, hcA, -, h2a, hlen_def⟩ :=
      ((collarPants_cuff_pinning (Y := Y) (i₀ := 0)).1 S).2.1 rfl rfl
    obtain ⟨-, ha_ess, -, -, hcA_eq, -⟩ := S.ext_top.2.1 rfl rfl
    have hsimp_prim : IsSimpleEssentialCurve 1 1 γ ∧ IsPrimitiveEssentialCurve 1 1 γ := by
      rcases S.pants_rigidity with ⟨_, _, _, _, _, hrig⟩
      rcases hrig (x 0 / 2) (half_pos hx) with ⟨_, _, _, _, _, _, _, hmA, _⟩
      rw [hcA] at hmA; exact ⟨hmA.1, hmA.2.1⟩
    refine ⟨γ, S.a, S.twist11, S.handleAut11, S.deform, hsimp_prim.1, hsimp_prim.2,
      ⟨ha_ess, Sum.inr.inj (hcA_eq.symm.trans hcA)⟩, h2a, S.base_anchor, hlen_def,
      by have hca := S.collar_area_le; rw [← hac] at hca; exact hca, fun η hη ↦ ?_⟩
    obtain ⟨hmono, L_ext, arcs, -, -, ⟨hL0, hc, hglued⟩, hlenY, hdef_le⟩ := S.filling_decomp η hη
    have htrans : ∀ {c : ℝ} (hc' : c = S.a) (arcs' : List (EssentialOctagonWalk S.a b₀ c)),
        curveLength Y η = 0 + (arcs'.map (EssentialOctagonWalk.length S.a b₀ c)).sum →
        (∀ b' (hb' : 0 < b'), b' ≤ b₀ → pantsAlpha S.a b₀ c ≤ pantsAlpha S.a b' c →
          pantsGamma S.a b₀ c ≤ pantsGamma S.a b' c →
          curveLength (S.deform b' hb') η ≤
            0 + (arcs'.map (EssentialOctagonWalk.length S.a b' c)).sum) →
        curveLength Y η = ((hc' ▸ arcs').map (EssentialOctagonWalk.length S.a b₀ S.a)).sum ∧
        ∀ b' (hb' : 0 < b'), b' ≤ b₀ → pantsAlpha S.a b₀ S.a ≤ pantsAlpha S.a b' S.a →
          pantsGamma S.a b₀ S.a ≤ pantsGamma S.a b' S.a →
          curveLength (S.deform b' hb') η ≤
            ((hc' ▸ arcs').map (EssentialOctagonWalk.length S.a b' S.a)).sum := by
      rintro c rfl arcs' h1 h2
      exact ⟨by simpa using h1, fun b' hb' hle ha hg ↦ by simpa using h2 b' hb' hle ha hg⟩
    rw [hL0] at hlenY hdef_le
    obtain ⟨hlenY', hdef_le'⟩ := htrans hc arcs hlenY hdef_le
    exact ⟨hmono, _, hglued, hlenY', hdef_le'⟩
  · omega

/-! ### 4. Ergonomic Short-Geodesic Projections -/

/-- Every non-simple primitive closed geodesic on `X : ModuliSpace g` has length `≥ 4 arsinh 1`. -/
theorem four_arsinh_one_le_of_isNonsimple {g : ℕ} {X : ModuliSpace g}
    {γ : PrimitiveGeodesic X} (h : IsNonsimple γ) : 4 * Real.arsinh 1 ≤ geodesicLength γ :=
  buser_nonsimple_length_lower_bound g X γ h

/-- Every primitive closed geodesic on `X : ModuliSpace g` of length `≤ 2 arsinh 1` is simple. -/
theorem isSimple_of_geodesicLength_le_two_arsinh_one {g : ℕ}
    {X : ModuliSpace g} {γ : PrimitiveGeodesic X} (h : geodesicLength γ ≤ 2 * Real.arsinh 1) :
    IsSimple γ := by
  by_contra hns
  have hpos : 0 < Real.arsinh 1 := Real.sinh_pos_iff.mp (by rw [Real.sinh_arsinh]; norm_num)
  linarith [four_arsinh_one_le_of_isNonsimple (show IsNonsimple γ from hns)]

/-- Distinct unoriented primitive closed geodesics of length `≤ 2 arsinh 1` are disjoint. -/
theorem disjoint_unorientedGeodesicImage_of_le_two_arsinh_one {g : ℕ}
    {X : ModuliSpace g} {γ₁ γ₂ : UnorientedPrimitiveGeodesic X} (hne : γ₁ ≠ γ₂)
    (h₁ : unorientedPrimitiveLength γ₁ ≤ 2 * Real.arsinh 1)
    (h₂ : unorientedPrimitiveLength γ₂ ≤ 2 * Real.arsinh 1) :
    Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂) :=
  buser_short_geodesics_disjoint g X γ₁ γ₂ hne h₁ h₂

/-- At most `3g - 3` unoriented primitive closed geodesics on `X` have length `≤ 2 arsinh 1`. -/
@[megatheorem_corollary] theorem ncard_shortUnorientedPrimitive_le {g : ℕ} (X : ModuliSpace g) :
    Set.ncard {γ : UnorientedPrimitiveGeodesic X |
      unorientedPrimitiveLength γ ≤ 2 * Real.arsinh 1} ≤ 3 * g - 3 :=
  buser_short_geodesics_ncard_le g X

/-- Buser's upper bound `nonShortIterateCount X L ≤ (g - 1) exp (L + 6)` for `0 < L`. -/
theorem nonShortIterateCount_le {g : ℕ} (X : ModuliSpace g) {L : ℝ}
    (hL : 0 < L) : (nonShortIterateCount X L : ℝ) ≤ ((g : ℝ) - 1) * Real.exp (L + 6) :=
  buser_nonShortIterateCount_bound g X L hL

end PaperLib.WeilPetersson
