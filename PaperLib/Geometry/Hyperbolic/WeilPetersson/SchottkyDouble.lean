module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import PaperLib.Geometry.Hyperbolic.WeilPetersson.PuncturedModularTorus

/-! # Schottky Double of Compact Bordered Hyperbolic Surfaces

Defines the closed geodesic image of an essential curve on a marked bordered hyperbolic surface
and the canonical isometric Schottky double structure `PaperLib.WeilPetersson.SchottkyDouble Y`
for `Y : WeilPetersson.BorderedTeichmullerSpace g n L`. Establishes all intrinsic geometric
consequences of the Schottky double decomposition (sheetwise geodesic-image disjointness,
range disjointness, preservation of disjointness and geometric intersection counts, impossibility
of sheet-scrambling) together with hypothesis-sharpness theorems under standard Lean axioms.

## Main definitions

* `PaperLib.WeilPetersson.borderedCurveImage`: closed geodesic image of an essential curve
  `η : WeilPetersson.EssentialCurve g n` in `WeilPetersson.QuotientSurface S.group`.
* `PaperLib.WeilPetersson.SchottkyDouble`: isometric Schottky double `X₂ = Y ∪_∂ Ȳ` of
  `Y : WeilPetersson.BorderedTeichmullerSpace g n L`, packaging the closed double surface `X₂`,
  two complementary open geodesic subsurfaces `sheet₁, sheet₂`, the `n` shared boundary geodesics
  of lengths `L i`, the orientation-reversing isometric reflection involution `reflection`, the
  isometric sheet embedding `sheetEmbedding`, and the induced closed-geodesic sheet maps
  `curveMap₁, curveMap₂`.

## Main results

* `PaperLib.WeilPetersson.SchottkyDouble.disjoint_unorientedGeodesicImage`: closed geodesics
  coming from the two complementary sheets have disjoint images in `X₂`.
* `PaperLib.WeilPetersson.SchottkyDouble.disjoint_range_curveMap`: `curveMap₁` and `curveMap₂`
  have disjoint ranges.
* `PaperLib.WeilPetersson.SchottkyDouble.disjoint_curveMap₁_of_areDisjoint`,
  `PaperLib.WeilPetersson.SchottkyDouble.disjoint_curveMap₂_of_areDisjoint`: topologically
  disjoint essential curves map to disjoint closed geodesics on each sheet.
* `PaperLib.WeilPetersson.SchottkyDouble.hasGeometricIntersectionCount_iff_curveMap₁`,
  `PaperLib.WeilPetersson.SchottkyDouble.hasGeometricIntersectionCount_iff_curveMap₂`: exact
  preservation of geometric intersection counts on each sheet.
* `PaperLib.WeilPetersson.isEmpty_schottkyDouble_zero_boundary`,
  `PaperLib.WeilPetersson.isEmpty_schottkyDouble_of_le_zero`,
  `PaperLib.WeilPetersson.isEmpty_schottkyDouble_of_not_euler_pos`: sharpness of the hypotheses
  `1 ≤ n`, `∀ i, 0 < L i`, and `1 ≤ 2g - 2 + n` under standard Lean axioms.
* `PaperLib.WeilPetersson.borderedArea_schottkyDouble`: Gauss–Bonnet area doubling identity
  `borderedArea (2 * g + n - 1) 0 = 2 * borderedArea g n`.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
  Birkhäuser, Boston, 1992, §1.6 and §3.1 (DOI: `10.1007/978-0-8176-4992-0`,
  ISBN: `978-0-8176-4991-3`).
-/

public section

noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup Metric MulAction Set
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane WeilPetersson
open TauCeti (HomologicalOrientation)
open scoped MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

/-- Closed geodesic image of an essential curve `η : EssentialCurve g n` on a marked bordered
surface `S : MarkedBorderedSurface g n L`. -/
def borderedCurveImage {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface g n L)
    (η : EssentialCurve g n) : Set (QuotientSurface S.group) :=
  Quotient.liftOn η
    (fun x ↦ QuotientSurface.mk S.group '' pslAxis (S.marking x.1 : PSL(2, ℝ)))
    fun x y ⟨h, hh⟩ ↦ by
      have hax : pslAxis (S.marking y.1 : PSL(2, ℝ)) =
          (S.marking h : PSL(2, ℝ)) • pslAxis (S.marking x.1 : PSL(2, ℝ)) := by
        rcases hh with e | e <;> simp [e]
      rw [hax]
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(S.marking h : PSL(2, ℝ)) • z, Set.smul_mem_smul_set hz,
          Quotient.sound (s := MulAction.orbitRel S.group ℍ) ⟨S.marking h, rfl⟩⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz,
          Quotient.sound (s := MulAction.orbitRel S.group ℍ)
            ⟨(S.marking h)⁻¹, by simp [Subgroup.smul_def]⟩⟩

/-- Evaluation of `borderedCurveImage` on a quotient representative. -/
theorem borderedCurveImage_mk {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface g n L)
    (x : {z : Orientable g n // IsEssentialElement z}) :
    borderedCurveImage S (Quotient.mk (unorientedConjSetoid g n) x) =
      QuotientSurface.mk S.group '' pslAxis (S.marking x.1 : PSL(2, ℝ)) := by
  rfl

/-- Every discrete Fuchsian quotient surface `QuotientSurface Γ` is Hausdorff (`T2Space`),
witnessed by open metric balls of `instMetricSpaceQuotientSurface Γ`. -/
theorem t2Space_quotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    T2Space (QuotientSurface Γ) :=
  ⟨fun {x y} hne ↦
    have hp := half_pos (dist_pos.mpr hne)
    ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
      mem_ball_self hp, mem_ball_self hp,
      disjoint_left.mpr fun z hzx hzy ↦ by
        rw [mem_ball] at hzx hzy
        linarith [dist_triangle x z y, dist_comm x z]⟩⟩

/-- Isometric Schottky double `X₂ = Y ∪_∂ Ȳ` of a compact bordered hyperbolic surface
`Y : BorderedTeichmullerSpace g n L`, packaging the closed double surface `surface`, a marked
representative `rep` of `Y`, two complementary open geodesic subsurfaces `sheet₁` and `sheet₂`
sharing an indexed boundary multicurve `boundary` of lengths `L i`, an orientation-reversing
isometric reflection involution `reflection`, an isometric sheet embedding `sheetEmbedding`, and
the induced closed-geodesic sheet maps `curveMap₁` and `curveMap₂`. -/
structure SchottkyDouble {g n : ℕ} {L : Fin n → ℝ}
    (Y : BorderedTeichmullerSpace g n L) : Type where
  /-- Closed hyperbolic double surface `X₂ ∈ ℳ_{2g + n - 1}`. -/
  surface : ModuliSpace (2 * g + n - 1)
  /-- Marked bordered Fuchsian representative of `Y ∈ 𝒯_{g, n}(L)`. -/
  rep : MarkedBorderedSurface g n L
  /-- `rep` represents `Y` in `BorderedTeichmullerSpace g n L`. -/
  mk_rep : Quotient.mk (borderedTeichmullerSetoid g n L) rep = Y
  /-- First open geodesic sheet `U₁ ⊆ X₂`. -/
  sheet₁ : GeodesicSubsurface surface
  /-- Complementary mirror open geodesic sheet `U₂ ⊆ X₂`. -/
  sheet₂ : GeodesicSubsurface surface
  /-- Indexed family of `n` shared boundary simple closed geodesics in `X₂`. -/
  boundary : Fin n → UnorientedPrimitiveGeodesic surface
  /-- Orientation-reversing isometric reflection involution `τ : X₂ ≃ᵢ X₂`. -/
  reflection :
    let _ := (moduliIsClosed surface).discrete
    QuotientSurface (moduliGroup surface) ≃ᵢ QuotientSurface (moduliGroup surface)
  /-- Isometric sheet embedding of `rep.core / rep.group` onto `closure sheet₁.carrier`. -/
  sheetEmbedding : QuotientSurface rep.group → QuotientSurface (moduliGroup surface)
  /-- Induced closed-geodesic map on the first sheet `sheet₁`. -/
  curveMap₁ : EssentialCurve g n → UnorientedClosedGeodesic surface
  /-- Induced closed-geodesic map on the mirror sheet `sheet₂`. -/
  curveMap₂ : EssentialCurve g n → UnorientedClosedGeodesic surface
  /-- The two open sheets are disjoint. -/
  disjoint_sheets : Disjoint sheet₁.carrier sheet₂.carrier
  /-- The two sheets share the exact same boundary multicurve. -/
  boundaryMulticurve_eq : sheet₁.boundaryMulticurve = sheet₂.boundaryMulticurve
  /-- The `n` boundary geodesics are pairwise distinct. -/
  boundary_injective : Function.Injective boundary
  /-- The range of `boundary` is the shared boundary multicurve. -/
  range_boundary :
    Set.range boundary =
      (sheet₁.boundaryMulticurve : Set (UnorientedPrimitiveGeodesic surface))
  /-- Each boundary geodesic `boundary i` has length `L i`. -/
  boundary_length : ∀ i : Fin n, unorientedPrimitiveLength (boundary i) = L i
  /-- The two open sheets together with their shared boundary cover `surface`. -/
  sheets_union_boundary :
    sheet₁.carrier ∪ sheet₂.carrier ∪ (⋃ i : Fin n, unorientedGeodesicImage (boundary i)) =
      Set.univ
  /-- `reflection` is an involution (`τ ∘ τ = id`). -/
  reflection_involutive : ∀ x, reflection (reflection x) = x
  /-- `reflection` swaps `sheet₁` onto `sheet₂`. -/
  reflection_sheet₁ : reflection '' sheet₁.carrier = sheet₂.carrier
  /-- `reflection` fixes the shared boundary multicurve pointwise and nothing else. -/
  reflection_fixed_iff :
    ∀ x, reflection x = x ↔ x ∈ ⋃ i : Fin n, unorientedGeodesicImage (boundary i)
  /-- `reflection` reverses homological orientation on `surface`. -/
  reflection_reverses_orientation :
    let _ := (moduliIsClosed surface).discrete
    let _ := (moduliIsClosed surface).cancelSMul
    let _ := t2Space_quotientSurface (moduliGroup surface)
    ∀ o : HomologicalOrientation (QuotientSurface (moduliGroup surface)) ℂ 2,
      o.comap (show IsOpenEmbedding (reflection : QuotientSurface (moduliGroup surface) → _) from
        reflection.toHomeomorph.isOpenEmbedding) = -o
  /-- `sheetEmbedding` is an isometry on the convex-core quotient `rep.core / rep.group`. -/
  sheetEmbedding_isometryOn :
    let _ := rep.discrete
    let _ := (moduliIsClosed surface).discrete
    ∀ y₁ ∈ QuotientSurface.mk rep.group '' rep.core,
      ∀ y₂ ∈ QuotientSurface.mk rep.group '' rep.core,
        dist (sheetEmbedding y₁) (sheetEmbedding y₂) = dist y₁ y₂
  /-- `sheetEmbedding` maps the interior of the convex core onto `sheet₁.carrier`. -/
  sheetEmbedding_interior :
    sheetEmbedding '' (QuotientSurface.mk rep.group '' interior rep.core) = sheet₁.carrier
  /-- `sheetEmbedding` maps the closed convex core onto `closure sheet₁.carrier`. -/
  sheetEmbedding_core :
    sheetEmbedding '' (QuotientSurface.mk rep.group '' rep.core) = closure sheet₁.carrier
  /-- `sheetEmbedding` maps each `i`-th peripheral axis onto `boundary i`. -/
  sheetEmbedding_peripheral :
    ∀ i : Fin n,
      sheetEmbedding '' (QuotientSurface.mk rep.group ''
        pslAxis (rep.marking (.peripheral g n i) : PSL(2, ℝ))) =
        unorientedGeodesicImage (boundary i)
  /-- Every essential closed geodesic lies inside the open convex core of `rep`. -/
  borderedCurveImage_subset_interior :
    ∀ η : EssentialCurve g n,
      borderedCurveImage rep η ⊆ QuotientSurface.mk rep.group '' interior rep.core
  /-- `curveMap₁` is injective. -/
  curveMap₁_injective : Function.Injective curveMap₁
  /-- `curveMap₂` is injective. -/
  curveMap₂_injective : Function.Injective curveMap₂
  /-- The image of `(curveMap₁ η).primitive` is `sheetEmbedding '' borderedCurveImage rep η`. -/
  curveMap₁_image :
    ∀ η : EssentialCurve g n,
      unorientedGeodesicImage (curveMap₁ η).primitive =
        sheetEmbedding '' borderedCurveImage rep η
  /-- The image of `(curveMap₂ η).primitive` is the `reflection`-mirror of `curveMap₁ η`. -/
  curveMap₂_image :
    ∀ η : EssentialCurve g n,
      unorientedGeodesicImage (curveMap₂ η).primitive =
        reflection '' unorientedGeodesicImage (curveMap₁ η).primitive
  /-- `curveMap₁` preserves closed geodesic length. -/
  curveMap₁_length : ∀ η : EssentialCurve g n, (curveMap₁ η).length = curveLength Y η
  /-- `curveMap₂` preserves closed geodesic length. -/
  curveMap₂_length : ∀ η : EssentialCurve g n, (curveMap₂ η).length = curveLength Y η
  /-- `curveMap₁` preserves and reflects simplicity of essential curves. -/
  curveMap₁_isSimple_iff :
    ∀ η : EssentialCurve g n,
      IsSimpleEssentialCurve g n η ↔ IsSimpleUnoriented (curveMap₁ η).primitive
  /-- `curveMap₂` preserves and reflects simplicity of essential curves. -/
  curveMap₂_isSimple_iff :
    ∀ η : EssentialCurve g n,
      IsSimpleEssentialCurve g n η ↔ IsSimpleUnoriented (curveMap₂ η).primitive
  /-- `curveMap₁` preserves and reflects primitivity (`multiplicity = 1`). -/
  curveMap₁_isPrimitive_iff :
    ∀ η : EssentialCurve g n,
      IsPrimitiveEssentialCurve g n η ↔ (curveMap₁ η).multiplicity = 1
  /-- `curveMap₂` preserves and reflects primitivity (`multiplicity = 1`). -/
  curveMap₂_isPrimitive_iff :
    ∀ η : EssentialCurve g n,
      IsPrimitiveEssentialCurve g n η ↔ (curveMap₂ η).multiplicity = 1

namespace SchottkyDouble

section Geometry

variable {g n : ℕ} {L : Fin n → ℝ} {Y : BorderedTeichmullerSpace g n L}
  (D : SchottkyDouble Y)

/-- Every closed geodesic image coming from `curveMap₁` lies inside `sheet₁.carrier`. -/
theorem curveMap₁_image_subset_sheet₁ (η : EssentialCurve g n) :
    unorientedGeodesicImage (D.curveMap₁ η).primitive ⊆ D.sheet₁.carrier := by
  rw [D.curveMap₁_image η, ← D.sheetEmbedding_interior]
  exact Set.image_mono (D.borderedCurveImage_subset_interior η)

/-- Every closed geodesic image coming from `curveMap₂` lies inside `sheet₂.carrier`. -/
theorem curveMap₂_image_subset_sheet₂ (η : EssentialCurve g n) :
    unorientedGeodesicImage (D.curveMap₂ η).primitive ⊆ D.sheet₂.carrier := by
  rw [D.curveMap₂_image η, ← D.reflection_sheet₁]
  exact Set.image_mono (D.curveMap₁_image_subset_sheet₁ η)

/-- Closed geodesics from the two complementary sheets have pairwise disjoint images in `X₂`. -/
theorem disjoint_unorientedGeodesicImage (η₁ η₂ : EssentialCurve g n) :
    Disjoint (unorientedGeodesicImage (D.curveMap₁ η₁).primitive)
      (unorientedGeodesicImage (D.curveMap₂ η₂).primitive) :=
  D.disjoint_sheets.mono (D.curveMap₁_image_subset_sheet₁ η₁)
    (D.curveMap₂_image_subset_sheet₂ η₂)

private lemma unorientedGeodesicImage_nonempty {g' : ℕ} {X : ModuliSpace g'}
    (γ : UnorientedPrimitiveGeodesic X) : (unorientedGeodesicImage γ).Nonempty := by
  induction γ using Quotient.inductionOn with | h p =>
  induction p using Quotient.inductionOn with | h a =>
  obtain ⟨σ, s, hs, heq⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a.2.1
  exact (isPreconnected_and_nonempty_quotient_pslAxis (moduliGroup X) hs heq).2

/-- The induced closed-geodesic maps `curveMap₁` and `curveMap₂` have disjoint ranges. -/
theorem disjoint_range_curveMap :
    Disjoint (Set.range D.curveMap₁) (Set.range D.curveMap₂) := by
  rw [Set.disjoint_left]
  rintro c ⟨η₁, rfl⟩ ⟨η₂, h₂⟩
  have hdisj := D.disjoint_unorientedGeodesicImage η₁ η₂
  have hprim : (D.curveMap₂ η₂).primitive = (D.curveMap₁ η₁).primitive :=
    congrArg UnorientedClosedGeodesic.primitive h₂
  rw [hprim] at hdisj
  obtain ⟨x, hx⟩ := unorientedGeodesicImage_nonempty (D.curveMap₁ η₁).primitive
  exact Set.disjoint_left.mp hdisj hx hx

/-- `curveMap₁` and `curveMap₂` cannot be scrambled on any essential curve: no image geodesic
of `curveMap₁` meets `sheet₂.carrier`. -/
theorem disjoint_curveMap₁_image_sheet₂ (η : EssentialCurve g n) :
    Disjoint (unorientedGeodesicImage (D.curveMap₁ η).primitive) D.sheet₂.carrier :=
  D.disjoint_sheets.mono_left (D.curveMap₁_image_subset_sheet₁ η)

/-- `sheetEmbedding` is injective on the closed convex core quotient `rep.core / rep.group`. -/
theorem sheetEmbedding_injOn_core :
    Set.InjOn D.sheetEmbedding (QuotientSurface.mk D.rep.group '' D.rep.core) := by
  let _ := D.rep.discrete
  let _ := (moduliIsClosed D.surface).discrete
  intro y₁ hy₁ y₂ hy₂ heq
  have hdist : dist y₁ y₂ = 0 := by
    rw [← D.sheetEmbedding_isometryOn y₁ hy₁ y₂ hy₂, heq, dist_self]
  exact dist_eq_zero.mp hdist

private lemma borderedCurveImage_subset_core (η : EssentialCurve g n) :
    borderedCurveImage D.rep η ⊆ QuotientSurface.mk D.rep.group '' D.rep.core :=
  (D.borderedCurveImage_subset_interior η).trans (Set.image_mono interior_subset)

/-- Topologically disjoint essential curves on `Y` map to disjoint closed geodesics on `sheet₁`. -/
theorem disjoint_curveMap₁_of_areDisjoint {η₁ η₂ : EssentialCurve g n}
    (h : AreDisjointEssentialCurves g n η₁ η₂) :
    Disjoint (unorientedGeodesicImage (D.curveMap₁ η₁).primitive)
      (unorientedGeodesicImage (D.curveMap₁ η₂).primitive) := by
  rw [D.curveMap₁_image η₁, D.curveMap₁_image η₂]
  have hdisj_rep : Disjoint (borderedCurveImage D.rep η₁) (borderedCurveImage D.rep η₂) := by
    induction η₁ using Quotient.inductionOn with | h x₁ =>
    induction η₂ using Quotient.inductionOn with | h x₂ =>
    rw [borderedCurveImage_mk, borderedCurveImage_mk, Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hq⟩
    obtain ⟨δ, hδ⟩ := Quotient.exact hq
    have hmem : z₂ ∈ (δ : PSL(2, ℝ)) • pslAxis (D.rep.marking x₁.1 : PSL(2, ℝ)) :=
      ⟨z₁, hz₁, hδ⟩
    exact Set.disjoint_left.mp (h L D.rep δ) hmem hz₂
  rw [Set.disjoint_left]
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
  have hy : y₁ = y₂ :=
    D.sheetEmbedding_injOn_core (D.borderedCurveImage_subset_core η₁ hy₁)
      (D.borderedCurveImage_subset_core η₂ hy₂) heq.symm
  exact Set.disjoint_left.mp hdisj_rep hy₁ (hy ▸ hy₂)

/-- Topologically disjoint essential curves on `Y` map to disjoint closed geodesics on `sheet₂`. -/
theorem disjoint_curveMap₂_of_areDisjoint {η₁ η₂ : EssentialCurve g n}
    (h : AreDisjointEssentialCurves g n η₁ η₂) :
    Disjoint (unorientedGeodesicImage (D.curveMap₂ η₁).primitive)
      (unorientedGeodesicImage (D.curveMap₂ η₂).primitive) := by
  rw [D.curveMap₂_image η₁, D.curveMap₂_image η₂]
  let _ := (moduliIsClosed D.surface).discrete
  exact Set.disjoint_image_of_injective D.reflection.injective
    (D.disjoint_curveMap₁_of_areDisjoint h)

/-- `curveMap₁` preserves exact geometric intersection counts of essential curves on `Y`. -/
theorem hasGeometricIntersectionCount_iff_curveMap₁ (η₁ η₂ : EssentialCurve g n) (k : ℕ) :
    HasGeometricIntersectionCount Y η₁ η₂ k ↔
      (unorientedGeodesicImage (D.curveMap₁ η₁).primitive ∩
          unorientedGeodesicImage (D.curveMap₁ η₂).primitive).Finite ∧
        Set.ncard (unorientedGeodesicImage (D.curveMap₁ η₁).primitive ∩
          unorientedGeodesicImage (D.curveMap₁ η₂).primitive) = k := by
  have hinter :
      unorientedGeodesicImage (D.curveMap₁ η₁).primitive ∩
          unorientedGeodesicImage (D.curveMap₁ η₂).primitive =
        D.sheetEmbedding '' (borderedCurveImage D.rep η₁ ∩ borderedCurveImage D.rep η₂) := by
    rw [D.curveMap₁_image η₁, D.curveMap₁_image η₂,
      Set.InjOn.image_inter D.sheetEmbedding_injOn_core
        (D.borderedCurveImage_subset_core η₁) (D.borderedCurveImage_subset_core η₂)]
  have hinj_inter :
      Set.InjOn D.sheetEmbedding (borderedCurveImage D.rep η₁ ∩ borderedCurveImage D.rep η₂) :=
    D.sheetEmbedding_injOn_core.mono
      (Set.inter_subset_left.trans (D.borderedCurveImage_subset_core η₁))
  have hY : HasGeometricIntersectionCount Y η₁ η₂ k ↔
      HasGeometricIntersectionCount (Quotient.mk (borderedTeichmullerSetoid g n L) D.rep)
        η₁ η₂ k := by
    rw [D.mk_rep]
  rw [hY, hinter, Set.finite_image_iff hinj_inter]
  induction η₁ using Quotient.inductionOn with | h x₁ =>
  induction η₂ using Quotient.inductionOn with | h x₂ =>
  rw [borderedCurveImage_mk, borderedCurveImage_mk] at hinj_inter ⊢
  constructor
  · rintro ⟨hfin, hcard⟩
    exact ⟨hfin, ((Set.ncard_image_iff hfin).mpr hinj_inter).trans hcard⟩
  · rintro ⟨hfin, hcard⟩
    exact ⟨hfin, ((Set.ncard_image_iff hfin).mpr hinj_inter).symm.trans hcard⟩

/-- `curveMap₂` preserves exact geometric intersection counts of essential curves on `Y`. -/
theorem hasGeometricIntersectionCount_iff_curveMap₂ (η₁ η₂ : EssentialCurve g n) (k : ℕ) :
    HasGeometricIntersectionCount Y η₁ η₂ k ↔
      (unorientedGeodesicImage (D.curveMap₂ η₁).primitive ∩
          unorientedGeodesicImage (D.curveMap₂ η₂).primitive).Finite ∧
        Set.ncard (unorientedGeodesicImage (D.curveMap₂ η₁).primitive ∩
          unorientedGeodesicImage (D.curveMap₂ η₂).primitive) = k := by
  let _ := (moduliIsClosed D.surface).discrete
  rw [D.hasGeometricIntersectionCount_iff_curveMap₁ η₁ η₂ k,
    D.curveMap₂_image η₁, D.curveMap₂_image η₂,
    ← Set.image_inter D.reflection.injective,
    Set.finite_image_iff D.reflection.injective.injOn,
    Set.ncard_image_of_injective _ D.reflection.injective]

end Geometry

end SchottkyDouble

/-- Gauss–Bonnet area doubling identity for the Schottky double: whenever `1 ≤ 2g - 2 + n`,
`borderedArea (2 * g + n - 1) 0 = 2 * borderedArea g n`. -/
theorem borderedArea_schottkyDouble {g n : ℕ} (heuler : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) :
    borderedArea (2 * g + n - 1) 0 = 2 * borderedArea g n := by
  have hge : 1 ≤ 2 * g + n := by omega
  change 2 * Real.pi * (2 * ((2 * g + n - 1 : ℕ) : ℝ) - 2 + ((0 : ℕ) : ℝ)) =
    2 * (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ)))
  rw [Nat.cast_sub hge]
  push_cast
  ring

/-- Sharpness of `1 ≤ n`: a closed surface (`n = 0`) admits no `SchottkyDouble`, because two
disjoint nonempty open sheets with empty shared boundary would disconnect the connected double. -/
theorem isEmpty_schottkyDouble_zero_boundary {g : ℕ} (Y : BorderedTeichmullerSpace g 0 0) :
    IsEmpty (SchottkyDouble Y) := by
  refine ⟨fun D ↦ ?_⟩
  have hcov : (Set.univ : Set (QuotientSurface (moduliGroup D.surface))) ⊆
      D.sheet₁.carrier ∪ D.sheet₂.carrier := by
    have h := D.sheets_union_boundary
    simp only [Set.iUnion_of_empty, Set.union_empty] at h
    exact h.symm.subset
  have hconn := isPreconnected_univ (α := QuotientSurface (moduliGroup D.surface))
  have hmeet := hconn D.sheet₁.carrier D.sheet₂.carrier D.sheet₁.isSubsurface.1
    D.sheet₂.isSubsurface.1 hcov
    (by simpa using D.sheet₁.isSubsurface.2.1)
    (by simpa using D.sheet₂.isSubsurface.2.1)
  obtain ⟨x, -, hx₁, hx₂⟩ := hmeet
  exact Set.disjoint_left.mp D.disjoint_sheets hx₁ hx₂

/-- Sharpness of `∀ i, 0 < L i`: any bordered/cusped surface with a non-positive boundary length
`L i ≤ 0` admits no `SchottkyDouble`, because every closed geodesic on `X₂` has strictly positive
length. -/
theorem isEmpty_schottkyDouble_of_le_zero {g n : ℕ} {L : Fin n → ℝ}
    (Y : BorderedTeichmullerSpace g n L) {i : Fin n} (hi : L i ≤ 0) :
    IsEmpty (SchottkyDouble Y) := by
  refine ⟨fun D ↦ ?_⟩
  have hpos := unorientedPrimitiveLength_pos (D.boundary i)
  linarith [D.boundary_length i]

/-- Sharpness of `1 ≤ 2g - 2 + n`: when `2g - 2 + n < 1`, the target moduli space
`ModuliSpace (2 * g + n - 1)` is empty and no `SchottkyDouble` exists. -/
theorem isEmpty_schottkyDouble_of_not_euler_pos {g n : ℕ}
    (h : ¬ (1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ))) {L : Fin n → ℝ}
    (Y : BorderedTeichmullerSpace g n L) :
    IsEmpty (SchottkyDouble Y) := by
  refine ⟨fun D ↦ ?_⟩
  have hg := isClosedFuchsianGroup_two_le (moduliIsClosed D.surface)
  omega

-- Sharpness witness for `1 ≤ n`: on a genuine genus-`2` closed surface (`g = 2, n = 0`),
-- `1 ≤ 2g - 2 + n` and `∀ i : Fin 0, 0 < L i` both hold, yet `IsEmpty (SchottkyDouble Y)`.
example : ∃ Y : BorderedTeichmullerSpace 2 0 0,
    1 ≤ 2 * (2 : ℤ) - 2 + (0 : ℤ) ∧
      (∀ i : Fin 0, 0 < (0 : Fin 0 → ℝ) i) ∧
      IsEmpty (SchottkyDouble Y) :=
  ⟨closedToBorderedTeichmuller (standardTeichmullerPoint (g := 2) (by decide)),
    by decide, fun i ↦ i.elim0,
    isEmpty_schottkyDouble_zero_boundary _⟩

-- Sharpness witness for `∀ i, 0 < L i`: on `puncturedModularTorus` (`g = 1, n = 1, L = ![0]`),
-- `1 ≤ n` and `1 ≤ 2g - 2 + n` both hold, yet `IsEmpty (SchottkyDouble Y)`.
example : ∃ Y : BorderedTeichmullerSpace 1 1 ![0],
    1 ≤ 1 ∧ 1 ≤ 2 * (1 : ℤ) - 2 + (1 : ℤ) ∧ IsEmpty (SchottkyDouble Y) :=
  ⟨Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus,
    le_rfl, by decide,
    isEmpty_schottkyDouble_of_le_zero _ (i := 0) (by simp)⟩

end PaperLib.WeilPetersson
