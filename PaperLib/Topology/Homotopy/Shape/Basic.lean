module

public import PaperLib.AlgebraicTopology.Homotopy.ClassicalHomotopyCat
public import PaperLib.Topology.Circle.Bruschlinsky
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import TauCeti.CategoryTheory.Pro.Basic

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Mardešić's Shape Category of Topological Spaces and Pro-ANR Resolutions

This module develops Mardešić's shape category $\mathbf{Sh}$ of arbitrary topological spaces
(Mardešić 1973; Mardešić–Segal 1982) and Morita's pro-homotopy ANR-expansion bridge to
`TauCeti.Pro`, proved under standard Lean axioms on top of
`TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable`, `TopCat.HomotopyCat`, and
`ContinuousMap.Homotopic.Quotient`.

For an arbitrary topological space $X$, continuous maps into metrizable absolute neighborhood
retracts $P \in \mathrm{ANR}(\mathfrak{M})$ probe the global homotopy invariants of $X$ while
filtering out local connectedness pathologies. Assigning to each $P \in \mathrm{ANR}(\mathfrak{M})$
the set $[X, P]$ of free homotopy classes defines a covariant functor
`PaperLib.TopCat.anrHomotopyFunctor X : PaperLib.TopCat.ANRHomotopyCat ⥤ Type u`, and a shape
morphism $X \to Y$ in `PaperLib.TopCat.ShapeCat` is a contravariant natural transformation
`anrHomotopyFunctor Y ⟶ anrHomotopyFunctor X`.

## Main declarations

- `PaperLib.TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable.t2Space`,
  `PaperLib.TopologicalSpace.isAbsoluteRetractForMetrizable_punit`,
  `PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_punit`,
  `PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_real`,
  `PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_unitInterval`,
  `PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_circle`,
  `PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_unitAddCircle`: Hausdorff
  separation and canonical metrizable ANR witnesses on `PUnit`, `ℝ`, `unitInterval`, `Circle`, and
  `UnitAddCircle`.
- `PaperLib.TopCat.HomotopyCat.homEquivQuotient`,
  `PaperLib.TopCat.HomotopyCat.isoOfHomotopyEquiv`,
  `PaperLib.TopCat.HomotopyCat.homotopyEquivOfIso`,
  `PaperLib.TopCat.HomotopyCat.nonempty_iso_iff_nonempty_homotopyEquiv`: functorial
  identification of morphisms and isomorphisms in `TopCat.HomotopyCat` with
  `ContinuousMap.Homotopic.Quotient` and `ContinuousMap.HomotopyEquiv`.
- `PaperLib.TopCat.ANRHomotopyCat`, `PaperLib.TopCat.ANRHomotopyCat.of`,
  `PaperLib.TopCat.ANRHomotopyCat.inclusion`, `PaperLib.TopCat.anrHomotopyFunctor`: the full
  homotopy subcategory of metrizable ANRs and the covariant homotopy-probe functor
  $P \mapsto \mathrm{Hom}_{\mathrm{Ho}(\mathbf{Top})}(X, P) \simeq [X, P]$.
- `PaperLib.TopCat.ShapeCat`, `PaperLib.TopCat.ShapeCat.Hom`,
  `PaperLib.TopCat.ShapeCat.quotientApp`, `PaperLib.TopCat.ShapeCat.fromHomotopyCat`,
  `PaperLib.TopCat.ShapeCat.functor`, `PaperLib.TopCat.ShapeCat.isoOfHomotopyEquiv`,
  `PaperLib.TopCat.ShapeCat.isoOfHomeomorph`: Mardešić's shape category, componentwise action on
  $[Y, P] \to [X, P]$, shape functor $\mathbf{Top} \to \mathbf{Sh}$, and homotopy invariance.
- `PaperLib.TopCat.ShapeCat.isIso_iff_forall_bijective_quotientApp`,
  `PaperLib.TopCat.ShapeCat.isIso_functor_map_iff`,
  `PaperLib.TopCat.ShapeCat.isIso_functor_map_iff_bijective_compLeft`: Mardešić's shape equivalence
  characterization via bijectivity on $[-, P]$ for all $P \in \mathrm{ANR}(\mathfrak{M})$.
- `PaperLib.TopCat.ShapeCat.homToANREquiv`, `PaperLib.TopCat.ShapeCat.fromANRHomotopyCat`,
  `PaperLib.TopCat.ShapeCat.fullyFaithfulOnANR`,
  `PaperLib.TopCat.ShapeCat.nonempty_iso_iff_nonempty_homotopyEquiv_of_anr`,
  `PaperLib.TopCat.ShapeCat.isEmpty_circle_iso_punit`: Mardešić's Yoneda theorem identifying shape
  morphisms into metrizable ANRs with free homotopy classes, full faithfulness on metrizable ANRs,
  and shape non-equivalence between `Circle` and `PUnit`.
- `PaperLib.TopCat.ShapeCat.IsANRExpansion`, `PaperLib.TopCat.ShapeCat.isANRExpansion_const`,
  `PaperLib.TopCat.ShapeCat.isANRExpansion_punit`,
  `PaperLib.TopCat.ShapeCat.IsANRExpansion.precomp_iff_isIso_functor_map`,
  `PaperLib.TopCat.ShapeCat.IsANRExpansion.natIsoIndInclusion`,
  `PaperLib.TopCat.ShapeCat.IsANRExpansion.anrHomotopyFunctorIso`,
  `PaperLib.TopCat.ShapeCat.IsANRExpansion.homEquivPro`,
  `PaperLib.TopCat.ShapeCat.IsANRExpansion.isoEquivPro`: Morita's conditions (E1)–(E2) for
  cofiltered ANR-expansions and the natural equivalence between shape morphisms $X \to Y$ and
  pro-homotopy morphisms in `TauCeti.Pro PaperLib.TopCat.ANRHomotopyCat`.

## References

- Karol Borsuk, *Concerning homotopy properties of compacta*, Fund. Math. **62** (1968),
  223–254.
- Sibe Mardešić, *Shapes for topological spaces*, General Topology and its Applications **3**
  (1973), 265–282.
- Kiiti Morita, *On shapes of topological spaces*, Fund. Math. **86** (1975), 251–259.
- Sibe Mardešić and Jack Segal, *Shape Theory: The Inverse System Approach*, North-Holland,
  Amsterdam, 1982.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped ContinuousMap

universe u v

/-! ### 1. Metric ANR Separation and Canonical Witnesses -/

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace

/-- Every absolute neighborhood retract for metrizable spaces is Hausdorff ($T_2$). -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.t2Space {P : Type u} [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) : T2Space P :=
  have : MetrizableSpace P := hP.metrizableSpace
  inferInstance

/-- The one-point space `PUnit` in any universe is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_punit :
    IsAbsoluteRetractForMetrizable PUnit.{u + 1} :=
  ⟨inferInstance, fun Z _ _ _ _ ↦
    ⟨ContinuousMap.const Z PUnit.unit, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- The one-point space `PUnit` in any universe is an absolute neighborhood retract for metrizable
spaces. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_punit :
    IsAbsoluteNeighborhoodRetractForMetrizable PUnit.{u + 1} :=
  isAbsoluteNeighborhoodRetractForMetrizable_of_discrete PUnit.{u + 1}

/-- The real line `ℝ` is an absolute neighborhood retract for metrizable spaces. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_real :
    IsAbsoluteNeighborhoodRetractForMetrizable ℝ :=
  (isAbsoluteRetractForMetrizable_of_normedSpace ℝ).isAbsoluteNeighborhoodRetractForMetrizable

/-- The compact unit interval `unitInterval` ($[0, 1]$) is an absolute neighborhood retract for
metrizable spaces. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_unitInterval :
    IsAbsoluteNeighborhoodRetractForMetrizable unitInterval :=
  isAbsoluteRetractForMetrizable_unitInterval.isAbsoluteNeighborhoodRetractForMetrizable

/-- The complex unit circle `Circle` is an absolute neighborhood retract for metrizable spaces,
realized as a radial retract of the open punctured plane $\mathbb{C} \setminus \{0\}$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_circle :
    IsAbsoluteNeighborhoodRetractForMetrizable Circle := by
  have hanr_compl : IsAbsoluteNeighborhoodRetractForMetrizable ↥({(0 : ℂ)}ᶜ : Set ℂ) :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.isAbsoluteNeighborhoodRetractForMetrizable
      (isAbsoluteRetractForMetrizable_of_normedSpace ℂ).isAbsoluteNeighborhoodRetractForMetrizable
  have hmem_sphere : ∀ z : ↥({(0 : ℂ)}ᶜ : Set ℂ), z.1 / ‖z.1‖ ∈ Submonoid.unitSphere ℂ :=
    fun z ↦ by
      change z.1 / ‖z.1‖ ∈ Metric.sphere (0 : ℂ) 1
      have hz : z.1 ≠ 0 := z.2
      rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
  have hcont_div : Continuous (fun z : ↥({(0 : ℂ)}ᶜ : Set ℂ) ↦ z.1 / (‖z.1‖ : ℂ)) :=
    continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
      fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)
  let rC : C(↥({(0 : ℂ)}ᶜ : Set ℂ), Circle) :=
    ⟨fun z ↦ ⟨z.1 / ‖z.1‖, hmem_sphere z⟩, hcont_div.subtype_mk hmem_sphere⟩
  let iC : C(Circle, ↥({(0 : ℂ)}ᶜ : Set ℂ)) :=
    ⟨fun z ↦ ⟨z.1, z.coe_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩
  refine hanr_compl.of_retract ⟨iC, rC, ContinuousMap.ext fun z ↦ Subtype.ext ?_⟩
  change (z : ℂ) / ‖(z : ℂ)‖ = z
  rw [z.norm_coe, Complex.ofReal_one, div_one]

/-- The additive unit circle `UnitAddCircle` ($\mathbb{R} / \mathbb{Z}$) is an absolute
neighborhood retract for metrizable spaces. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_unitAddCircle :
    IsAbsoluteNeighborhoodRetractForMetrizable UnitAddCircle :=
  isAbsoluteNeighborhoodRetractForMetrizable_circle.of_homeomorph
    (AddCircle.homeomorphCircle one_ne_zero).symm

end PaperLib.TopologicalSpace

/-! ### 2. Bridge Between `TopCat.HomotopyCat` and `ContinuousMap.Homotopic.Quotient` -/

namespace PaperLib.TopCat.HomotopyCat

open _root_.TopCat _root_.TopCat.HomotopyCat

/-- The underlying bundled topological space of an object in `TopCat.HomotopyCat`. -/
@[expose, implicit_reducible]
def as (X : _root_.TopCat.HomotopyCat.{u}) : _root_.TopCat.{u} :=
  CategoryTheory.Quotient.as X

@[simp, grind =]
theorem quotient_obj_as (X : _root_.TopCat.{u}) : (quotient.obj X).as = X := rfl

/-- Canonical bijection between morphisms `X ⟶ Y` in the classical homotopy category
`TopCat.HomotopyCat` and the free homotopy quotient `ContinuousMap.Homotopic.Quotient X Y`. -/
def homEquivQuotient (X Y : _root_.TopCat.{u}) :
    (quotient.obj X ⟶ quotient.obj Y) ≃ ContinuousMap.Homotopic.Quotient X Y where
  toFun α := ContinuousMap.Homotopic.Quotient.mk (quotient.preimage α).hom
  invFun q := quotient.map
    (_root_.TopCat.ofHom (Function.surjInv ContinuousMap.Homotopic.Quotient.mk_surjective q))
  left_inv α := by
    induction α using hom_induction with | h f =>
    have hmk := Function.surjInv_eq ContinuousMap.Homotopic.Quotient.mk_surjective
      (ContinuousMap.Homotopic.Quotient.mk (quotient.preimage (quotient.map f)).hom)
    have hhom : (Function.surjInv ContinuousMap.Homotopic.Quotient.mk_surjective
        (ContinuousMap.Homotopic.Quotient.mk (quotient.preimage (quotient.map f)).hom)).Homotopic
        (quotient.preimage (quotient.map f)).hom :=
      ContinuousMap.Homotopic.Quotient.exact hmk
    exact ((quotient_map_eq_iff _ (quotient.preimage (quotient.map f))).mpr hhom).trans
      (quotient.map_preimage (quotient.map f))
  right_inv q := by
    induction q with | h f =>
    let g : C(X, Y) :=
      Function.surjInv ContinuousMap.Homotopic.Quotient.mk_surjective
        (ContinuousMap.Homotopic.Quotient.mk f)
    have hg : ContinuousMap.Homotopic.Quotient.mk g = ContinuousMap.Homotopic.Quotient.mk f :=
      Function.surjInv_eq ContinuousMap.Homotopic.Quotient.mk_surjective _
    have hpre : (quotient.preimage (quotient.map (_root_.TopCat.ofHom g))).hom.Homotopic g :=
      (quotient_map_eq_iff _ (_root_.TopCat.ofHom g)).mp (quotient.map_preimage _)
    exact (ContinuousMap.Homotopic.Quotient.sound hpre).trans hg

/-- `homEquivQuotient` maps `quotient.map f` to the homotopy class `.mk f.hom`. -/
@[simp, grind =]
theorem homEquivQuotient_quotient_map {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
    homEquivQuotient X Y (quotient.map f) = ContinuousMap.Homotopic.Quotient.mk f.hom :=
  ContinuousMap.Homotopic.Quotient.sound
    ((quotient_map_eq_iff _ f).mp (quotient.map_preimage (quotient.map f)))

/-- The inverse of `homEquivQuotient` maps `.mk f` to `quotient.map (_root_.TopCat.ofHom f)`. -/
@[simp, grind =]
theorem homEquivQuotient_symm_mk {X Y : _root_.TopCat.{u}} (f : C(X, Y)) :
    (homEquivQuotient X Y).symm (.mk f) = quotient.map (_root_.TopCat.ofHom f) := by
  apply (homEquivQuotient X Y).injective
  rw [Equiv.apply_symm_apply, homEquivQuotient_quotient_map]
  rfl

/-- `homEquivQuotient` maps the identity morphism on `quotient.obj X` to `.mk (.id X)`. -/
@[simp, grind =]
theorem homEquivQuotient_id (X : _root_.TopCat.{u}) :
    homEquivQuotient X X (𝟙 (quotient.obj X)) = ContinuousMap.Homotopic.Quotient.mk (.id X) := by
  rw [← quotient.map_id, homEquivQuotient_quotient_map]
  rfl

/-- Precomposition in `HomotopyCat` corresponds under `homEquivQuotient` to
`ContinuousMap.Homotopic.Quotient.compLeft`. -/
@[simp, grind =]
theorem homEquivQuotient_comp_left {X' X Y : _root_.TopCat.{u}} (f : X' ⟶ X)
    (α : quotient.obj X ⟶ quotient.obj Y) :
    homEquivQuotient X' Y (quotient.map f ≫ α) =
      ContinuousMap.Homotopic.Quotient.compLeft f.hom (homEquivQuotient X Y α) := by
  induction α using hom_induction with | h g =>
  rw [← quotient.map_comp, homEquivQuotient_quotient_map, homEquivQuotient_quotient_map]
  rfl

/-- Postcomposition in `HomotopyCat` corresponds under `homEquivQuotient` to
`ContinuousMap.Homotopic.Quotient.compRight`. -/
@[simp, grind =]
theorem homEquivQuotient_comp_right {X Y Y' : _root_.TopCat.{u}}
    (α : quotient.obj X ⟶ quotient.obj Y) (g : Y ⟶ Y') :
    homEquivQuotient X Y' (α ≫ quotient.map g) =
      ContinuousMap.Homotopic.Quotient.compRight g.hom (homEquivQuotient X Y α) := by
  induction α using hom_induction with | h f =>
  rw [← quotient.map_comp, homEquivQuotient_quotient_map, homEquivQuotient_quotient_map]
  rfl

/-- A homotopy equivalence `X ≃ₕ Y` induces an isomorphism in `TopCat.HomotopyCat`. -/
def isoOfHomotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    quotient.obj (_root_.TopCat.of X) ≅ quotient.obj (_root_.TopCat.of Y) where
  hom := quotient.map (_root_.TopCat.ofHom e.toFun)
  inv := quotient.map (_root_.TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← quotient.map_comp, ← quotient.map_id, quotient_map_eq_iff]
    exact e.left_inv
  inv_hom_id := by
    rw [← quotient.map_comp, ← quotient.map_id, quotient_map_eq_iff]
    exact e.right_inv

@[simp, grind =]
theorem isoOfHomotopyEquiv_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    (isoOfHomotopyEquiv e).hom = quotient.map (_root_.TopCat.ofHom e.toFun) := by rfl

@[simp, grind =]
theorem isoOfHomotopyEquiv_inv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    (isoOfHomotopyEquiv e).inv = quotient.map (_root_.TopCat.ofHom e.invFun) := by rfl

/-- An isomorphism in `TopCat.HomotopyCat` yields a homotopy equivalence between the underlying
spaces. -/
def homotopyEquivOfIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : quotient.obj (_root_.TopCat.of X) ≅ quotient.obj (_root_.TopCat.of Y)) :
    X ≃ₕ Y where
  toFun := (quotient.preimage e.hom).hom
  invFun := (quotient.preimage e.inv).hom
  left_inv := by
    change _root_.TopCat.Hom.hom (quotient.preimage e.hom ≫ quotient.preimage e.inv) |>.Homotopic
      (_root_.TopCat.Hom.hom (𝟙 (_root_.TopCat.of X)))
    rw [← quotient_map_eq_iff, quotient.map_comp, quotient.map_preimage,
      quotient.map_preimage, e.hom_inv_id, quotient.map_id]
  right_inv := by
    change _root_.TopCat.Hom.hom (quotient.preimage e.inv ≫ quotient.preimage e.hom) |>.Homotopic
      (_root_.TopCat.Hom.hom (𝟙 (_root_.TopCat.of Y)))
    rw [← quotient_map_eq_iff, quotient.map_comp, quotient.map_preimage,
      quotient.map_preimage, e.inv_hom_id, quotient.map_id]

/-- Two spaces are isomorphic in `TopCat.HomotopyCat` if and only if they are homotopy
equivalent. -/
theorem nonempty_iso_iff_nonempty_homotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] :
    Nonempty (quotient.obj (_root_.TopCat.of X) ≅ quotient.obj (_root_.TopCat.of Y)) ↔
      Nonempty (X ≃ₕ Y) :=
  ⟨fun ⟨e⟩ ↦ ⟨homotopyEquivOfIso e⟩, fun ⟨e⟩ ↦ ⟨isoOfHomotopyEquiv e⟩⟩

end PaperLib.TopCat.HomotopyCat

/-! ### 3. Metric ANR Homotopy Category and Mardešić's Shape Category -/

namespace PaperLib.TopCat

open _root_.TopologicalSpace

/-- The full subcategory of `TopCat.HomotopyCat` spanned by spaces whose underlying topological
space is an absolute neighborhood retract for metrizable spaces ($\mathrm{ANR}(\mathfrak{M})$). -/
abbrev ANRHomotopyCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : _root_.TopCat.HomotopyCat.{u} ↦
      IsAbsoluteNeighborhoodRetractForMetrizable (HomotopyCat.as X))

namespace ANRHomotopyCat

/-- Package a bundled topological space satisfying `IsAbsoluteNeighborhoodRetractForMetrizable`
as an object of `ANRHomotopyCat`. -/
@[expose, implicit_reducible]
def of (P : _root_.TopCat.{u})
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    ANRHomotopyCat.{u} :=
  ⟨_root_.TopCat.HomotopyCat.quotient.obj P, hP⟩

@[simp, grind =]
theorem of_obj (P : _root_.TopCat.{u})
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    (of P hP).obj = _root_.TopCat.HomotopyCat.quotient.obj P := rfl

@[grind =]
theorem of_as (P : _root_.TopCat.{u})
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    HomotopyCat.as (of P hP).obj = P := rfl

theorem of_obj_as (A : ANRHomotopyCat.{u}) : of (HomotopyCat.as A.obj) A.property = A := by
  rcases A with ⟨Q, hQ⟩
  induction Q using _root_.TopCat.HomotopyCat.obj_induction with | h X =>
  rfl

instance : Inhabited ANRHomotopyCat.{u} :=
  ⟨of (_root_.TopCat.of PUnit.{u + 1})
    PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_punit⟩

/-- The canonical full and faithful inclusion functor `ANRHomotopyCat ⥤ TopCat.HomotopyCat`. -/
@[expose, implicit_reducible]
def inclusion : ANRHomotopyCat.{u} ⥤ _root_.TopCat.HomotopyCat.{u} :=
  ObjectProperty.ι _

instance : inclusion.{u}.Full :=
  inferInstanceAs (ObjectProperty.ι _).Full

instance : inclusion.{u}.Faithful :=
  inferInstanceAs (ObjectProperty.ι _).Faithful

/-- Witness that `ANRHomotopyCat.inclusion` is fully faithful. -/
def fullyFaithfulInclusion : inclusion.{u}.FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

@[simp, grind =]
theorem inclusion_obj (P : ANRHomotopyCat.{u}) : inclusion.obj P = P.obj := rfl

@[simp, grind =]
theorem inclusion_map {P Q : ANRHomotopyCat.{u}} (f : P ⟶ Q) :
    inclusion.map f = f.hom := rfl

end ANRHomotopyCat

/-- The covariant homotopy-probe functor $P \mapsto \mathrm{Hom}_{\mathrm{Ho}(\mathbf{Top})}(X, P)$
from `ANRHomotopyCat` to `Type u` associated to a topological space $X$. -/
@[expose, implicit_reducible]
def anrHomotopyFunctor (X : _root_.TopCat.{u}) : ANRHomotopyCat.{u} ⥤ Type u :=
  ANRHomotopyCat.inclusion ⋙ coyoneda.obj (op (_root_.TopCat.HomotopyCat.quotient.obj X))

theorem anrHomotopyFunctor_def (X : _root_.TopCat.{u}) :
    anrHomotopyFunctor X =
      ANRHomotopyCat.inclusion ⋙ coyoneda.obj (op (_root_.TopCat.HomotopyCat.quotient.obj X)) :=
  rfl

@[simp, grind =]
theorem anrHomotopyFunctor_obj (X : _root_.TopCat.{u}) (P : ANRHomotopyCat.{u}) :
    (anrHomotopyFunctor X).obj P = (_root_.TopCat.HomotopyCat.quotient.obj X ⟶ P.obj) := rfl

@[grind =]
theorem anrHomotopyFunctor_map_apply (X : _root_.TopCat.{u}) {P Q : ANRHomotopyCat.{u}}
    (f : P ⟶ Q) (g : _root_.TopCat.HomotopyCat.quotient.obj X ⟶ P.obj) :
    (anrHomotopyFunctor X).map f g = g ≫ f.hom := rfl

/-- Identification of the value `(anrHomotopyFunctor X).obj (ANRHomotopyCat.of P hP)` with the
free homotopy set `ContinuousMap.Homotopic.Quotient X P`. -/
def anrHomotopyFunctorObjEquiv (X : _root_.TopCat.{u}) (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    (anrHomotopyFunctor X).obj (ANRHomotopyCat.of (_root_.TopCat.of P) hP) ≃
      ContinuousMap.Homotopic.Quotient X P :=
  HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)

@[grind =]
theorem anrHomotopyFunctorObjEquiv_quotient_map (X : _root_.TopCat.{u}) (P : Type u)
    [TopologicalSpace P] (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (f : X ⟶ _root_.TopCat.of P) :
    anrHomotopyFunctorObjEquiv X P hP (_root_.TopCat.HomotopyCat.quotient.map f) =
      ContinuousMap.Homotopic.Quotient.mk f.hom :=
  HomotopyCat.homEquivQuotient_quotient_map f

@[grind =]
theorem anrHomotopyFunctorObjEquiv_symm_mk (X : _root_.TopCat.{u}) (P : Type u)
    [TopologicalSpace P] (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) (f : C(X, P)) :
    (anrHomotopyFunctorObjEquiv X P hP).symm (.mk f) =
      _root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom f) :=
  HomotopyCat.homEquivQuotient_symm_mk (X := X) (Y := _root_.TopCat.of P) f

/-- Mardešić's shape category $\mathbf{Sh}$ of topological spaces in `Type u` (Mardešić 1973;
Mardešić–Segal 1982). Objects are topological spaces, while morphisms $X \to Y$ are natural
transformations `anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as`. -/
structure ShapeCat : Type (u + 1) where
  /-- View a bundled topological space as an object of `ShapeCat`. -/
  of ::
  /-- The underlying bundled topological space. -/
  as : _root_.TopCat.{u}

namespace ShapeCat

instance : Inhabited ShapeCat.{u} :=
  ⟨of (_root_.TopCat.of PUnit.{u + 1})⟩

@[simp, grind =]
theorem of_as (X : ShapeCat.{u}) : of X.as = X := rfl

/-- A morphism $X \to Y$ in Mardešić's shape category `PaperLib.TopCat.ShapeCat`, given by a
contravariant natural transformation `anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as`. -/
@[ext]
structure Hom (X Y : ShapeCat.{u}) : Type (u + 1) where
  /-- Construct a shape morphism from a natural transformation on `anrHomotopyFunctor`. -/
  mk ::
  /-- Underlying natural transformation `anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as`. -/
  toNatTrans : anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as

instance : Category.{u + 1} ShapeCat.{u} where
  Hom := Hom
  id X := ⟨𝟙 (anrHomotopyFunctor X.as)⟩
  comp α β := ⟨β.toNatTrans ≫ α.toNatTrans⟩
  id_comp _ := Hom.ext (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm

/-- Extensionality of morphisms in `ShapeCat` via their underlying natural transformations. -/
@[ext]
theorem hom_ext {X Y : ShapeCat.{u}} {α β : X ⟶ Y} (h : α.toNatTrans = β.toNatTrans) : α = β :=
  Hom.ext h

/-- Pointwise extensionality of morphisms in `ShapeCat` across all objects of `ANRHomotopyCat`. -/
theorem hom_ext_app {X Y : ShapeCat.{u}} {α β : X ⟶ Y}
    (h : ∀ (P : ANRHomotopyCat.{u}) (g : (anrHomotopyFunctor Y.as).obj P),
      α.toNatTrans.app P g = β.toNatTrans.app P g) : α = β :=
  Hom.ext <| NatTrans.ext <| funext fun P ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext (h P)

@[simp, grind =]
theorem id_toNatTrans (X : ShapeCat.{u}) :
    (𝟙 X : X ⟶ X).toNatTrans = 𝟙 (anrHomotopyFunctor X.as) := rfl

@[simp, grind =]
theorem comp_toNatTrans {X Y Z : ShapeCat.{u}} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).toNatTrans = β.toNatTrans ≫ α.toNatTrans := rfl

/-- Bijection between morphisms $X \to Y$ in `ShapeCat` and natural transformations
`anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as`. -/
def homEquivNatTrans (X Y : ShapeCat.{u}) :
    (X ⟶ Y) ≃ (anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as) where
  toFun := Hom.toNatTrans
  invFun := Hom.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem homEquivNatTrans_apply {X Y : ShapeCat.{u}} (α : X ⟶ Y) :
    homEquivNatTrans X Y α = α.toNatTrans := by rfl

@[simp, grind =]
theorem homEquivNatTrans_symm_apply {X Y : ShapeCat.{u}}
    (τ : anrHomotopyFunctor Y.as ⟶ anrHomotopyFunctor X.as) :
    ((homEquivNatTrans X Y).symm τ).toNatTrans = τ := by rfl

/-- Action of a shape morphism $\alpha : X \to Y$ on free homotopy classes $[Y, P] \to [X, P]$
for a metrizable ANR $P$. -/
def quotientApp {X Y : _root_.TopCat.{u}} (α : of X ⟶ of Y)
    (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    ContinuousMap.Homotopic.Quotient Y P → ContinuousMap.Homotopic.Quotient X P :=
  fun q ↦ HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)
    (α.toNatTrans.app (ANRHomotopyCat.of (_root_.TopCat.of P) hP)
      ((HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm q))

theorem quotientApp_def {X Y : _root_.TopCat.{u}} (α : of X ⟶ of Y)
    (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (q : ContinuousMap.Homotopic.Quotient Y P) :
    quotientApp α P hP q =
      HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)
        (α.toNatTrans.app (ANRHomotopyCat.of (_root_.TopCat.of P) hP)
          ((HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm q)) := by rfl

/-- The identity shape morphism acts as the identity on $[X, P]$. -/
@[simp, grind =]
theorem quotientApp_id (X : _root_.TopCat.{u}) (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    quotientApp (𝟙 (of X)) P hP = id := by
  ext q
  exact (HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)).apply_symm_apply q

/-- Composition of shape morphisms acts contravariantly on $[-, P]$. -/
@[simp, grind =]
theorem quotientApp_comp {X Y Z : _root_.TopCat.{u}} (α : of X ⟶ of Y) (β : of Y ⟶ of Z)
    (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    quotientApp (α ≫ β) P hP = quotientApp α P hP ∘ quotientApp β P hP := by
  ext q
  let A : ANRHomotopyCat.{u} := ANRHomotopyCat.of (_root_.TopCat.of P) hP
  let bq : (anrHomotopyFunctor Y).obj A :=
    β.toNatTrans.app A ((HomotopyCat.homEquivQuotient Z (_root_.TopCat.of P)).symm q)
  have hsymm : (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm
      (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P) bq) = bq :=
    (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm_apply_apply bq
  exact congrArg
    (fun u ↦ HomotopyCat.homEquivQuotient X (_root_.TopCat.of P) (α.toNatTrans.app A u))
    hsymm.symm

@[simp, grind =]
theorem quotientApp_comp_apply {X Y Z : _root_.TopCat.{u}} (α : of X ⟶ of Y) (β : of Y ⟶ of Z)
    (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (q : ContinuousMap.Homotopic.Quotient Z P) :
    quotientApp (α ≫ β) P hP q = quotientApp α P hP (quotientApp β P hP q) :=
  congrFun (quotientApp_comp α β P hP) q

/-- Naturality of `quotientApp` with respect to continuous maps $\varphi : C(P, Q)$ between
metrizable ANRs. -/
theorem quotientApp_naturality {X Y : _root_.TopCat.{u}} (α : of X ⟶ of Y)
    {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (hQ : IsAbsoluteNeighborhoodRetractForMetrizable Q)
    (φ : C(P, Q)) (q : ContinuousMap.Homotopic.Quotient Y P) :
    quotientApp α Q hQ (ContinuousMap.Homotopic.Quotient.compRight φ q) =
      ContinuousMap.Homotopic.Quotient.compRight φ (quotientApp α P hP q) := by
  induction q with | h g =>
  let A : ANRHomotopyCat.{u} := ANRHomotopyCat.of (_root_.TopCat.of P) hP
  let B : ANRHomotopyCat.{u} := ANRHomotopyCat.of (_root_.TopCat.of Q) hQ
  let φ_anr : A ⟶ B :=
    ObjectProperty.homMk (_root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom φ))
  let g₀ : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶
      _root_.TopCat.HomotopyCat.quotient.obj (_root_.TopCat.of P) :=
    (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm (.mk g)
  let ag₀ : _root_.TopCat.HomotopyCat.quotient.obj X ⟶
      _root_.TopCat.HomotopyCat.quotient.obj (_root_.TopCat.of P) :=
    α.toNatTrans.app A g₀
  have hnat : (α.toNatTrans.app B
        (g₀ ≫ _root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom φ)) :
        _root_.TopCat.HomotopyCat.quotient.obj X ⟶
          _root_.TopCat.HomotopyCat.quotient.obj (_root_.TopCat.of Q)) =
      ag₀ ≫ _root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom φ) :=
    types_congr_hom (α.toNatTrans.naturality φ_anr) g₀
  have hmap : HomotopyCat.homEquivQuotient X (_root_.TopCat.of Q)
        (α.toNatTrans.app B
          (g₀ ≫ _root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom φ))) =
      ContinuousMap.Homotopic.Quotient.compRight φ
        (HomotopyCat.homEquivQuotient X (_root_.TopCat.of P) ag₀) :=
    (congrArg (HomotopyCat.homEquivQuotient X (_root_.TopCat.of Q)) hnat).trans
      (HomotopyCat.homEquivQuotient_comp_right ag₀ (_root_.TopCat.ofHom φ))
  have hcomp : (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of Q)).symm (.mk (φ.comp g)) =
      g₀ ≫ _root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom φ) := by
    change (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of Q)).symm (.mk (φ.comp g)) =
      (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm (.mk g) ≫
        _root_.TopCat.HomotopyCat.quotient.map (_root_.TopCat.ofHom φ)
    rw [HomotopyCat.homEquivQuotient_symm_mk (X := Y) (Y := _root_.TopCat.of Q),
      HomotopyCat.homEquivQuotient_symm_mk (X := Y) (Y := _root_.TopCat.of P),
      ← _root_.TopCat.HomotopyCat.quotient.map_comp]
    rfl
  exact (congrArg (fun u ↦ HomotopyCat.homEquivQuotient X (_root_.TopCat.of Q)
    (α.toNatTrans.app B u)) hcomp).trans hmap

/-- Two shape morphisms $\alpha, \beta : X \to Y$ are equal if they induce the same map
$[Y, P] \to [X, P]$ for every metrizable ANR $P$. -/
theorem hom_ext_quotientApp {X Y : _root_.TopCat.{u}} {α β : of X ⟶ of Y}
    (h : ∀ {P : Type u} [TopologicalSpace P]
      (hP : IsAbsoluteNeighborhoodRetractForMetrizable P),
      quotientApp α P hP = quotientApp β P hP) :
    α = β := by
  refine hom_ext_app fun A g ↦ ?_
  rcases A with ⟨Q, hQ⟩
  induction Q using _root_.TopCat.HomotopyCat.obj_induction with | h Z =>
  let A₀ : ANRHomotopyCat.{u} := ⟨_root_.TopCat.HomotopyCat.quotient.obj Z, hQ⟩
  let g_hom : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶
      _root_.TopCat.HomotopyCat.quotient.obj Z := g
  have hsymm : (HomotopyCat.homEquivQuotient Y Z).symm
      (HomotopyCat.homEquivQuotient Y Z g_hom) = g_hom :=
    (HomotopyCat.homEquivQuotient Y Z).symm_apply_apply g_hom
  have hZ_eq := congrFun (h hQ) (HomotopyCat.homEquivQuotient Y Z g_hom)
  have h1 : quotientApp α Z hQ (HomotopyCat.homEquivQuotient Y Z g_hom) =
      HomotopyCat.homEquivQuotient X Z (α.toNatTrans.app A₀ g_hom) :=
    congrArg (fun u ↦ HomotopyCat.homEquivQuotient X Z (α.toNatTrans.app A₀ u)) hsymm
  have h2 : quotientApp β Z hQ (HomotopyCat.homEquivQuotient Y Z g_hom) =
      HomotopyCat.homEquivQuotient X Z (β.toNatTrans.app A₀ g_hom) :=
    congrArg (fun u ↦ HomotopyCat.homEquivQuotient X Z (β.toNatTrans.app A₀ u)) hsymm
  exact (HomotopyCat.homEquivQuotient X Z).injective (h1.symm.trans (hZ_eq.trans h2))

/-- Canonical functor from the classical homotopy category `TopCat.HomotopyCat` to Mardešić's shape
category `ShapeCat`, acting by precomposition on homotopy classes into metrizable ANRs. -/
@[expose, implicit_reducible]
def fromHomotopyCat : _root_.TopCat.HomotopyCat.{u} ⥤ ShapeCat.{u} where
  obj A := of (HomotopyCat.as A)
  map f := ⟨Functor.whiskerLeft ANRHomotopyCat.inclusion (coyoneda.map f.op)⟩
  map_id _ := hom_ext_app fun _ g ↦ Category.id_comp g
  map_comp f₁ f₂ := hom_ext_app fun _ g ↦ Category.assoc f₁ f₂ g

@[simp, grind =]
theorem fromHomotopyCat_obj (A : _root_.TopCat.HomotopyCat.{u}) :
    fromHomotopyCat.obj A = of (HomotopyCat.as A) := rfl

@[grind =]
theorem fromHomotopyCat_map_toNatTrans_app {X Y : _root_.TopCat.{u}}
    (f : _root_.TopCat.HomotopyCat.quotient.obj X ⟶ _root_.TopCat.HomotopyCat.quotient.obj Y)
    (P : ANRHomotopyCat.{u}) (g : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶ P.obj) :
    (fromHomotopyCat.map f).toNatTrans.app P g = f ≫ g := rfl

/-- Mardešić's canonical shape functor $\mathcal{S} : \mathbf{Top} \to \mathbf{Sh}$. -/
@[expose, implicit_reducible]
def functor : _root_.TopCat.{u} ⥤ ShapeCat.{u} :=
  _root_.TopCat.HomotopyCat.quotient ⋙ fromHomotopyCat

theorem functor_def : functor.{u} = _root_.TopCat.HomotopyCat.quotient ⋙ fromHomotopyCat := rfl

@[simp, grind =]
theorem functor_obj (X : _root_.TopCat.{u}) : functor.obj X = of X := rfl

@[grind =]
theorem functor_map_toNatTrans_app {X Y : _root_.TopCat.{u}} (f : X ⟶ Y)
    (P : ANRHomotopyCat.{u}) (g : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶ P.obj) :
    (functor.map f).toNatTrans.app P g = _root_.TopCat.HomotopyCat.quotient.map f ≫ g := rfl

/-- On any continuous morphism $f : X \to Y$, the shape morphism `ShapeCat.functor.map f` acts on
$[Y, P]$ by precomposition `ContinuousMap.Homotopic.Quotient.compLeft f.hom`. -/
@[simp, grind =]
theorem quotientApp_functor_map {X Y : _root_.TopCat.{u}} (f : X ⟶ Y)
    (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    quotientApp (functor.map f) P hP = ContinuousMap.Homotopic.Quotient.compLeft f.hom := by
  ext q
  exact (HomotopyCat.homEquivQuotient_comp_left f
    ((HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm q)).trans
    (congrArg (ContinuousMap.Homotopic.Quotient.compLeft f.hom)
      ((HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).apply_symm_apply q))

/-- Freely homotopic continuous maps induce equal morphisms in `ShapeCat`. -/
theorem functor_map_eq_of_homotopic {X Y : _root_.TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) :
    functor.map f = functor.map g :=
  congrArg fromHomotopyCat.map ((_root_.TopCat.HomotopyCat.quotient_map_eq_iff f g).mpr h)

/-- A homotopy equivalence $X \simeq_h Y$ induces a canonical shape isomorphism in `ShapeCat`. -/
def isoOfHomotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : of (_root_.TopCat.of X) ≅ of (_root_.TopCat.of Y) :=
  fromHomotopyCat.mapIso (HomotopyCat.isoOfHomotopyEquiv e)

@[simp, grind =]
theorem isoOfHomotopyEquiv_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    (isoOfHomotopyEquiv e).hom = functor.map (_root_.TopCat.ofHom e.toFun) := by rfl

@[simp, grind =]
theorem isoOfHomotopyEquiv_inv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    (isoOfHomotopyEquiv e).inv = functor.map (_root_.TopCat.ofHom e.invFun) := by rfl

/-- A homeomorphism $X \simeq_t Y$ induces a canonical shape isomorphism in `ShapeCat`. -/
def isoOfHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : of (_root_.TopCat.of X) ≅ of (_root_.TopCat.of Y) :=
  functor.mapIso (_root_.TopCat.isoOfHomeo e)

@[simp, grind =]
theorem isoOfHomeomorph_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    (isoOfHomeomorph e).hom = functor.map (_root_.TopCat.ofHom e) := by rfl

@[simp, grind =]
theorem isoOfHomeomorph_inv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    (isoOfHomeomorph e).inv = functor.map (_root_.TopCat.ofHom e.symm) := by rfl

/-! ### 4. Mardešić's Fundamental Theorems of Shape -/

/-- A morphism in `ShapeCat` is an isomorphism if and only if its underlying natural transformation
is an isomorphism in `ANRHomotopyCat ⥤ Type u`. -/
theorem isIso_iff_isIso_toNatTrans {X Y : ShapeCat.{u}} (α : X ⟶ Y) :
    IsIso α ↔ IsIso α.toNatTrans := by
  refine ⟨fun ⟨⟨β, hαβ, hβα⟩⟩ ↦ ⟨⟨β.toNatTrans,
    congrArg Hom.toNatTrans hβα, congrArg Hom.toNatTrans hαβ⟩⟩,
    fun ⟨⟨τ, h1, h2⟩⟩ ↦ ⟨⟨⟨τ⟩, Hom.ext h2, Hom.ext h1⟩⟩⟩

/-- **Mardešić's shape equivalence criterion for shape morphisms**: a shape morphism
$\alpha : X \to Y$ is an isomorphism in `ShapeCat` if and only if its induced map
`quotientApp α P hP : [Y, P] → [X, P]` is bijective for every metrizable ANR $P$. -/
theorem isIso_iff_forall_bijective_quotientApp {X Y : _root_.TopCat.{u}} (α : of X ⟶ of Y) :
    IsIso α ↔ ∀ (P : Type u) [TopologicalSpace P]
      (hP : IsAbsoluteNeighborhoodRetractForMetrizable P),
      Function.Bijective (quotientApp α P hP) := by
  rw [isIso_iff_isIso_toNatTrans, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h P _ hP ↦ ?_, fun h A ↦ ?_⟩
  · have hbij :
        Function.Bijective (α.toNatTrans.app (ANRHomotopyCat.of (_root_.TopCat.of P) hP)) :=
      (isIso_iff_bijective _).mp (h (ANRHomotopyCat.of (_root_.TopCat.of P) hP))
    exact (HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)).bijective.comp
      (hbij.comp (HomotopyCat.homEquivQuotient Y (_root_.TopCat.of P)).symm.bijective)
  · rcases A with ⟨Q, hQ⟩
    induction Q using _root_.TopCat.HomotopyCat.obj_induction with | h Z =>
    rw [isIso_iff_bijective]
    let A₀ : ANRHomotopyCat.{u} := ⟨_root_.TopCat.HomotopyCat.quotient.obj Z, hQ⟩
    have hbij := h Z hQ
    have heq : ⇑(α.toNatTrans.app A₀) =
        ⇑(HomotopyCat.homEquivQuotient X Z).symm ∘
          quotientApp α Z hQ ∘
          ⇑(HomotopyCat.homEquivQuotient Y Z) := by
      ext g
      let g_hom : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶
          _root_.TopCat.HomotopyCat.quotient.obj Z := g
      have hsymmY : (HomotopyCat.homEquivQuotient Y Z).symm
          (HomotopyCat.homEquivQuotient Y Z g_hom) = g_hom :=
        (HomotopyCat.homEquivQuotient Y Z).symm_apply_apply g_hom
      have hsymmX : (HomotopyCat.homEquivQuotient X Z).symm
          (HomotopyCat.homEquivQuotient X Z (α.toNatTrans.app A₀ g_hom)) =
          α.toNatTrans.app A₀ g_hom :=
        (HomotopyCat.homEquivQuotient X Z).symm_apply_apply (α.toNatTrans.app A₀ g_hom)
      exact hsymmX.symm.trans (congrArg
        (fun u ↦ (HomotopyCat.homEquivQuotient X Z).symm
          (HomotopyCat.homEquivQuotient X Z (α.toNatTrans.app A₀ u))) hsymmY.symm)
    rw [heq]
    exact (HomotopyCat.homEquivQuotient X Z).symm.bijective.comp
      (hbij.comp (HomotopyCat.homEquivQuotient Y Z).bijective)

/-- Characterization of shape isomorphisms `ShapeCat.functor.map f` via bijectivity of
precomposition on `TopCat.HomotopyCat` morphisms into every object of `ANRHomotopyCat`. -/
theorem isIso_functor_map_iff_bijective_homotopyCat {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
    IsIso (functor.map f) ↔
      ∀ P : ANRHomotopyCat.{u},
        Function.Bijective (fun g : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶ P.obj ↦
          _root_.TopCat.HomotopyCat.quotient.map f ≫ g) := by
  rw [isIso_iff_isIso_toNatTrans, NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun P ↦ (isIso_iff_bijective _).trans ?_
  have heq : ⇑((functor.map f).toNatTrans.app P) =
      fun g : _root_.TopCat.HomotopyCat.quotient.obj Y ⟶ P.obj ↦
        _root_.TopCat.HomotopyCat.quotient.map f ≫ g :=
    funext (functor_map_toNatTrans_app f P)
  rw [heq]
  exact Iff.rfl

/-- **Mardešić's shape equivalence criterion** for a morphism $f : X \to Y$ in `TopCat`:
`ShapeCat.functor.map f` is an isomorphism if and only if precomposition
`compLeft f.hom : [Y, P] → [X, P]` is bijective for every metrizable ANR $P$. -/
theorem isIso_functor_map_iff {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
    IsIso (functor.map f) ↔
      ∀ (P : Type u) [TopologicalSpace P],
        IsAbsoluteNeighborhoodRetractForMetrizable P →
        Function.Bijective (ContinuousMap.Homotopic.Quotient.compLeft (Y := P) f.hom) := by
  rw [isIso_iff_forall_bijective_quotientApp]
  refine forall_congr' fun P ↦ forall_congr' fun _ ↦ forall_congr' fun hP ↦ ?_
  rw [quotientApp_functor_map]
  exact Iff.rfl

/-- **Mardešić's shape equivalence criterion** for a continuous map $f : C(X, Y)$: $f$ induces a
shape isomorphism if and only if precomposition `[Y, P] → [X, P]` is bijective for every
metrizable ANR $P$. -/
theorem isIso_functor_map_iff_bijective_compLeft {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    IsIso (functor.map (_root_.TopCat.ofHom f)) ↔
      ∀ (P : Type u) [TopologicalSpace P],
        IsAbsoluteNeighborhoodRetractForMetrizable P →
        Function.Bijective (ContinuousMap.Homotopic.Quotient.compLeft (Y := P) f) :=
  isIso_functor_map_iff (_root_.TopCat.ofHom f)

/-- **Mardešić's Yoneda theorem on metrizable ANRs** (Mardešić 1973; Mardešić–Segal 1982): for any
topological space $X$ and any metrizable ANR $P$, shape morphisms $X \to P$ are in canonical
bijection with free homotopy classes $[X, P]$, sending $\alpha$ to
`quotientApp α P hP [.id P]` and $[f]$ to `ShapeCat.functor.map f`. -/
def homToANREquiv (X : _root_.TopCat.{u}) (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    (of X ⟶ of (_root_.TopCat.of P)) ≃ ContinuousMap.Homotopic.Quotient X P where
  toFun α := quotientApp α P hP (.mk (.id P))
  invFun q := fromHomotopyCat.map ((HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)).symm q)
  left_inv α := by
    dsimp only
    obtain ⟨f, hf⟩ :=
      ContinuousMap.Homotopic.Quotient.mk_surjective (quotientApp α P hP (.mk (.id P)))
    rw [← hf, HomotopyCat.homEquivQuotient_symm_mk (X := X) (Y := _root_.TopCat.of P)]
    change functor.map (_root_.TopCat.ofHom f) = α
    refine hom_ext_quotientApp fun {Q} _ hQ ↦ ?_
    ext q
    induction q with | h φ =>
    let φ' : C(P, Q) := φ
    have hleft : quotientApp (functor.map (_root_.TopCat.ofHom f)) Q hQ (.mk φ) =
        ContinuousMap.Homotopic.Quotient.compRight φ' (.mk f) := by
      rw [quotientApp_functor_map]
      rfl
    have hid : (ContinuousMap.Homotopic.Quotient.mk φ :
          ContinuousMap.Homotopic.Quotient (_root_.TopCat.of P) Q) =
        ContinuousMap.Homotopic.Quotient.compRight φ' (.mk (.id P)) := rfl
    exact hleft.trans ((congrArg (ContinuousMap.Homotopic.Quotient.compRight φ') hf).trans
      ((quotientApp_naturality α hP hQ φ' (.mk (.id P))).symm.trans
        (congrArg (quotientApp α Q hQ) hid.symm)))
  right_inv q := by
    dsimp only
    induction q with | h f =>
    rw [HomotopyCat.homEquivQuotient_symm_mk (X := X) (Y := _root_.TopCat.of P)]
    change quotientApp (functor.map (_root_.TopCat.ofHom f)) P hP (.mk (.id P)) = .mk f
    rw [quotientApp_functor_map]
    rfl

@[simp, grind =]
theorem homToANREquiv_apply (X : _root_.TopCat.{u}) (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (α : of X ⟶ of (_root_.TopCat.of P)) :
    homToANREquiv X P hP α = quotientApp α P hP (.mk (.id P)) := by rfl

@[simp, grind =]
theorem homToANREquiv_symm_mk (X : _root_.TopCat.{u}) (P : Type u) [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) (f : C(X, P)) :
    (homToANREquiv X P hP).symm (.mk f) = functor.map (_root_.TopCat.ofHom f) := by
  change fromHomotopyCat.map
    ((HomotopyCat.homEquivQuotient X (_root_.TopCat.of P)).symm (.mk f)) = _
  rw [HomotopyCat.homEquivQuotient_symm_mk (X := X) (Y := _root_.TopCat.of P)]
  rfl

@[simp, grind =]
theorem homToANREquiv_functor_map {X : _root_.TopCat.{u}} {P : Type u} [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (f : X ⟶ _root_.TopCat.of P) :
    homToANREquiv X P hP (functor.map f) = ContinuousMap.Homotopic.Quotient.mk f.hom := by
  change quotientApp (functor.map f) P hP (.mk (.id P)) = _
  rw [quotientApp_functor_map]
  rfl

@[grind =]
theorem homToANREquiv_fromHomotopyCat_map {X : _root_.TopCat.{u}} {P : Type u} [TopologicalSpace P]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (g : _root_.TopCat.HomotopyCat.quotient.obj X ⟶
      _root_.TopCat.HomotopyCat.quotient.obj (_root_.TopCat.of P)) :
    homToANREquiv X P hP (fromHomotopyCat.map g) =
      HomotopyCat.homEquivQuotient X (_root_.TopCat.of P) g := by
  induction g using _root_.TopCat.HomotopyCat.hom_induction with | h f =>
  rw [HomotopyCat.homEquivQuotient_quotient_map]
  exact homToANREquiv_functor_map hP f

/-- Canonical embedding of the homotopy category of metrizable ANRs into Mardešić's shape
category. -/
@[expose, implicit_reducible]
def fromANRHomotopyCat : ANRHomotopyCat.{u} ⥤ ShapeCat.{u} :=
  ANRHomotopyCat.inclusion ⋙ fromHomotopyCat

@[simp, grind =]
theorem fromANRHomotopyCat_obj (P : ANRHomotopyCat.{u}) :
    fromANRHomotopyCat.obj P = of (HomotopyCat.as P.obj) := rfl

@[simp, grind =]
theorem fromANRHomotopyCat_map {P Q : ANRHomotopyCat.{u}} (f : P ⟶ Q) :
    fromANRHomotopyCat.map f = fromHomotopyCat.map f.hom := rfl

/-- **Full faithfulness of Mardešić's shape functor on metrizable ANRs**: the canonical functor
`ANRHomotopyCat ⥤ ShapeCat` is fully faithful. -/
def fullyFaithfulOnANR : fromANRHomotopyCat.{u}.FullyFaithful where
  preimage {A B} α := ObjectProperty.homMk
    (α.toNatTrans.app B (𝟙 (_root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as B.obj))) :
      _root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as A.obj) ⟶ B.obj)
  map_preimage {A B} α := by
    refine hom_ext_app fun P h ↦ ?_
    have hnat : α.toNatTrans.app P
          ((𝟙 (_root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as B.obj)) :
            _root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as B.obj) ⟶ B.obj) ≫ h) =
        (α.toNatTrans.app B
          (𝟙 (_root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as B.obj))) :
          _root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as A.obj) ⟶ B.obj) ≫ h :=
      types_congr_hom (α.toNatTrans.naturality (ObjectProperty.homMk h : B ⟶ P))
        (𝟙 (_root_.TopCat.HomotopyCat.quotient.obj (HomotopyCat.as B.obj)))
    exact hnat.symm.trans (congrArg (α.toNatTrans.app P) (Category.id_comp h))
  preimage_map {_ B} f :=
    InducedCategory.hom_ext (Category.comp_id f.hom)

instance : fromANRHomotopyCat.{u}.Full :=
  fullyFaithfulOnANR.full

instance : fromANRHomotopyCat.{u}.Faithful :=
  fullyFaithfulOnANR.faithful

/-- **Shape classification of metrizable ANRs**: two metrizable ANRs $P$ and $Q$ are isomorphic in
Mardešić's shape category if and only if they are homotopy equivalent ($P \simeq_h Q$). -/
theorem nonempty_iso_iff_nonempty_homotopyEquiv_of_anr {P Q : Type u}
    [TopologicalSpace P] [TopologicalSpace Q]
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P)
    (hQ : IsAbsoluteNeighborhoodRetractForMetrizable Q) :
    Nonempty (of (_root_.TopCat.of P) ≅ of (_root_.TopCat.of Q)) ↔ Nonempty (P ≃ₕ Q) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨isoOfHomotopyEquiv e⟩⟩
  let eANR :
      ANRHomotopyCat.of (_root_.TopCat.of P) hP ≅ ANRHomotopyCat.of (_root_.TopCat.of Q) hQ :=
    fullyFaithfulOnANR.preimageIso e
  exact HomotopyCat.nonempty_iso_iff_nonempty_homotopyEquiv.mp
    ⟨ANRHomotopyCat.inclusion.mapIso eANR⟩

/-- **Domain-authentic non-vacuity witness**: `Circle` and `PUnit` are not isomorphic in
Mardešić's shape category `ShapeCat`. -/
theorem isEmpty_circle_iso_punit :
    IsEmpty (of (_root_.TopCat.of Circle) ≅ of (_root_.TopCat.of PUnit.{1})) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨h⟩ := (nonempty_iso_iff_nonempty_homotopyEquiv_of_anr
    PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_circle
    PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_punit).mp ⟨e⟩
  exact Circle.not_contractibleSpace h.contractibleSpace

/-- Endomorphisms of `Circle` in `ShapeCat` are nontrivial (infinitely many distinct shape
morphisms indexed by Brouwer–Hopf degree). -/
instance instNontrivialHomCircle :
    Nontrivial (of (_root_.TopCat.of Circle) ⟶ of (_root_.TopCat.of Circle)) :=
  have : Nontrivial (ContinuousMap.Homotopic.Quotient (_root_.TopCat.of Circle) Circle) :=
    ContinuousMap.Homotopic.Quotient.instNontrivialCircle
  (homToANREquiv (_root_.TopCat.of Circle) Circle
    PaperLib.TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_circle).nontrivial

/-! ### 5. Morita's Pro-ANR Expansion Bridge to `TauCeti.Pro` -/

/-- **Morita's ANR-expansion predicate** (Morita 1975; Mardešić–Segal 1982): a diagram
`F : I ⥤ ANRHomotopyCat` over a small cofiltered category `I` equipped with homotopy morphisms
`p : ∀ i : I, TopCat.HomotopyCat.quotient.obj X ⟶ (F.obj i).obj` is an ANR-expansion of $X$ if
the stage morphisms commute with the bonding maps and satisfy Morita's universal factorization
property (E1) and homotopy-equalizer property (E2) with respect to every metrizable ANR $P$. -/
@[expose]
def IsANRExpansion (X : _root_.TopCat.{u}) {I : Type u} [SmallCategory I]
    (F : I ⥤ ANRHomotopyCat.{u})
    (p : ∀ i : I, _root_.TopCat.HomotopyCat.quotient.obj X ⟶ (F.obj i).obj) : Prop :=
  IsCofiltered I ∧
    (∀ {i j : I} (a : i ⟶ j), p i ≫ (F.map a).hom = p j) ∧
    (∀ (P : ANRHomotopyCat.{u}) (g : _root_.TopCat.HomotopyCat.quotient.obj X ⟶ P.obj),
      ∃ (i : I) (h : F.obj i ⟶ P), p i ≫ h.hom = g) ∧
    (∀ (P : ANRHomotopyCat.{u}) (i : I) (h₁ h₂ : F.obj i ⟶ P),
      p i ≫ h₁.hom = p i ≫ h₂.hom →
        ∃ (j : I) (a : j ⟶ i), F.map a ≫ h₁ = F.map a ≫ h₂)

theorem isANRExpansion_def (X : _root_.TopCat.{u}) {I : Type u} [SmallCategory I]
    (F : I ⥤ ANRHomotopyCat.{u})
    (p : ∀ i : I, _root_.TopCat.HomotopyCat.quotient.obj X ⟶ (F.obj i).obj) :
    IsANRExpansion X F p =
      (IsCofiltered I ∧
        (∀ {i j : I} (a : i ⟶ j), p i ≫ (F.map a).hom = p j) ∧
        (∀ (P : ANRHomotopyCat.{u}) (g : _root_.TopCat.HomotopyCat.quotient.obj X ⟶ P.obj),
          ∃ (i : I) (h : F.obj i ⟶ P), p i ≫ h.hom = g) ∧
        (∀ (P : ANRHomotopyCat.{u}) (i : I) (h₁ h₂ : F.obj i ⟶ P),
          p i ≫ h₁.hom = p i ≫ h₂.hom →
            ∃ (j : I) (a : j ⟶ i), F.map a ≫ h₁ = F.map a ≫ h₂)) :=
  rfl

@[grind =]
theorem isANRExpansion_iff (X : _root_.TopCat.{u}) {I : Type u} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ ANRHomotopyCat.{u})
    (p : ∀ i : I, _root_.TopCat.HomotopyCat.quotient.obj X ⟶ (F.obj i).obj) :
    IsANRExpansion X F p ↔
      (∀ {i j : I} (a : i ⟶ j), p i ≫ (F.map a).hom = p j) ∧
        (∀ (P : ANRHomotopyCat.{u}) (g : _root_.TopCat.HomotopyCat.quotient.obj X ⟶ P.obj),
          ∃ (i : I) (h : F.obj i ⟶ P), p i ≫ h.hom = g) ∧
        (∀ (P : ANRHomotopyCat.{u}) (i : I) (h₁ h₂ : F.obj i ⟶ P),
          p i ≫ h₁.hom = p i ≫ h₂.hom →
            ∃ (j : I) (a : j ⟶ i), F.map a ≫ h₁ = F.map a ≫ h₂) :=
  and_iff_right inferInstance

/-- Every metrizable ANR $P$ admits the constant ANR-expansion over any small cofiltered index
category $I$. -/
theorem isANRExpansion_const (I : Type u) [SmallCategory I] [IsCofiltered I]
    (P : _root_.TopCat.{u}) (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    IsANRExpansion P ((Functor.const I).obj (ANRHomotopyCat.of P hP))
      (fun _ ↦ 𝟙 (_root_.TopCat.HomotopyCat.quotient.obj P)) := by
  refine ⟨inferInstance, fun _ ↦ Category.comp_id _, fun Q g ↦ ?_, fun Q i h₁ h₂ heq ↦ ?_⟩
  · obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
    exact ⟨i₀, ObjectProperty.homMk g, Category.id_comp g⟩
  · have h12 : (h₁.hom : _root_.TopCat.HomotopyCat.quotient.obj P ⟶ Q.obj) = h₂.hom :=
      (Category.id_comp _).symm.trans (heq.trans (Category.id_comp _))
    exact ⟨i, 𝟙 i, (Category.id_comp h₁).trans
      ((InducedCategory.hom_ext h12).trans (Category.id_comp h₂).symm)⟩

/-- Specialization of `isANRExpansion_const` to the one-object category `Discrete PUnit`. -/
theorem isANRExpansion_punit (P : _root_.TopCat.{u})
    (hP : IsAbsoluteNeighborhoodRetractForMetrizable P) :
    IsANRExpansion P ((Functor.const (Discrete PUnit.{u + 1})).obj (ANRHomotopyCat.of P hP))
      (fun _ ↦ 𝟙 (_root_.TopCat.HomotopyCat.quotient.obj P)) :=
  isANRExpansion_const (Discrete PUnit.{u + 1}) P hP

/-- Double-opposite whiskering equivalence between natural transformations on `ANRHomotopyCat` and
natural transformations after precomposing with `unopUnop ANRHomotopyCat`. -/
def natTransUnopUnopEquiv (A B : ANRHomotopyCat.{u} ⥤ Type u) :
    (A ⟶ B) ≃ (unopUnop ANRHomotopyCat.{u} ⋙ A ⟶ unopUnop ANRHomotopyCat.{u} ⋙ B) where
  toFun τ := Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u}) τ
  invFun σ := Functor.whiskerLeft (opOp ANRHomotopyCat.{u}) σ
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem natTransUnopUnopEquiv_apply {A B : ANRHomotopyCat.{u} ⥤ Type u} (τ : A ⟶ B) :
    natTransUnopUnopEquiv A B τ = Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u}) τ := by rfl

namespace IsANRExpansion

section Projections

variable {X : _root_.TopCat.{u}} {I : Type u} [SmallCategory I] {F : I ⥤ ANRHomotopyCat.{u}}
  {p : ∀ i : I, _root_.TopCat.HomotopyCat.quotient.obj X ⟶ (F.obj i).obj}

/-- The index category of an ANR-expansion is cofiltered. -/
theorem isCofiltered (hX : IsANRExpansion X F p) : IsCofiltered I :=
  hX.1

/-- Stage projections of an ANR-expansion commute with diagram transition maps. -/
@[reassoc]
theorem w (hX : IsANRExpansion X F p) {i j : I} (a : i ⟶ j) :
    p i ≫ (F.map a).hom = p j :=
  hX.2.1 a

/-- Morita's universal factorization condition (E1) for an ANR-expansion. -/
theorem exists_factorization (hX : IsANRExpansion X F p) (P : ANRHomotopyCat.{u})
    (g : _root_.TopCat.HomotopyCat.quotient.obj X ⟶ P.obj) :
    ∃ (i : I) (h : F.obj i ⟶ P), p i ≫ h.hom = g :=
  hX.2.2.1 P g

/-- Morita's homotopy-equalizer condition (E2) for an ANR-expansion. -/
theorem exists_equalizer (hX : IsANRExpansion X F p) {P : ANRHomotopyCat.{u}} {i : I}
    {h₁ h₂ : F.obj i ⟶ P} (heq : p i ≫ h₁.hom = p i ≫ h₂.hom) :
    ∃ (j : I) (a : j ⟶ i), F.map a ≫ h₁ = F.map a ≫ h₂ :=
  hX.2.2.2 P i h₁ h₂ heq

end Projections

variable {X Y Z : _root_.TopCat.{u}}
  {I : Type u} [SmallCategory I] [IsCofiltered I] {F : I ⥤ ANRHomotopyCat.{u}}
  {p : ∀ i : I, _root_.TopCat.HomotopyCat.quotient.obj X ⟶ (F.obj i).obj}
  {J : Type u} [SmallCategory J] [IsCofiltered J] {G : J ⥤ ANRHomotopyCat.{u}}
  {q : ∀ j : J, _root_.TopCat.HomotopyCat.quotient.obj Y ⟶ (G.obj j).obj}
  {K : Type u} [SmallCategory K] [IsCofiltered K] {H : K ⥤ ANRHomotopyCat.{u}}
  {r : ∀ k : K, _root_.TopCat.HomotopyCat.quotient.obj Z ⟶ (H.obj k).obj}

/-- **Morita's shape equivalence recognition via ANR-expansions**: given an ANR-expansion $(G, q)$
of $Y$ and a morphism $f : X \to Y$ in `TopCat`, the pulled-back family $i \mapsto [f] \circ q_i$
is an ANR-expansion of $X$ if and only if `ShapeCat.functor.map f` is a shape isomorphism. -/
theorem precomp_iff_isIso_functor_map (hY : IsANRExpansion Y G q) (f : X ⟶ Y) :
    IsANRExpansion X G (fun j ↦ _root_.TopCat.HomotopyCat.quotient.map f ≫ q j) ↔
      IsIso (functor.map f) := by
  rw [isIso_functor_map_iff_bijective_homotopyCat]
  refine ⟨fun hX P ↦ ⟨fun g₁ g₂ hg ↦ ?_, fun g ↦ ?_⟩, fun hbij ↦ ?_⟩
  · dsimp only at hg
    obtain ⟨j₁, h₁, rfl⟩ := hY.exists_factorization P g₁
    obtain ⟨j₂, h₂, rfl⟩ := hY.exists_factorization P g₂
    let k : J := IsCofiltered.min j₁ j₂
    let a₁ : k ⟶ j₁ := IsCofiltered.minToLeft j₁ j₂
    let a₂ : k ⟶ j₂ := IsCofiltered.minToRight j₁ j₂
    have hk₁ : q j₁ ≫ h₁.hom = q k ≫ (G.map a₁ ≫ h₁).hom := by
      rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, hY.w a₁]
    have hk₂ : q j₂ ≫ h₂.hom = q k ≫ (G.map a₂ ≫ h₂).hom := by
      rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, hY.w a₂]
    have heq : (_root_.TopCat.HomotopyCat.quotient.map f ≫ q k) ≫ (G.map a₁ ≫ h₁).hom =
        (_root_.TopCat.HomotopyCat.quotient.map f ≫ q k) ≫ (G.map a₂ ≫ h₂).hom := by
      rw [Category.assoc, Category.assoc, ← hk₁, ← hk₂]
      exact hg
    obtain ⟨m, b, hb⟩ := hX.exists_equalizer heq
    rw [hk₁, hk₂, ← hY.w b, Category.assoc, Category.assoc]
    exact congrArg (fun u : G.obj m ⟶ P ↦ q m ≫ u.hom) hb
  · obtain ⟨j, h, rfl⟩ := hX.exists_factorization P g
    exact ⟨q j ≫ h.hom, (Category.assoc _ _ _).symm⟩
  · refine ⟨inferInstance, fun a ↦ (Category.assoc _ _ _).trans (congrArg _ (hY.w a)),
      fun P g ↦ ?_, fun P j h₁ h₂ heq ↦ ?_⟩
    · obtain ⟨g', hg'⟩ := (hbij P).2 g
      dsimp only at hg' ⊢
      obtain ⟨j, h, rfl⟩ := hY.exists_factorization P g'
      exact ⟨j, h, (Category.assoc _ _ _).trans hg'⟩
    · dsimp only at heq
      refine hY.exists_equalizer ((hbij P).1 ?_)
      dsimp only
      rw [← Category.assoc, ← Category.assoc]
      exact heq

/-- Filtered colimit cocone in `(ANRHomotopyCat.{u})ᵒᵖᵒᵖ ⥤ Type u` exhibiting
`unopUnop _ ⋙ anrHomotopyFunctor X` as the colimit of `F.op ⋙ yoneda`. -/
def cocone (hX : IsANRExpansion X F p) :
    Cocone (F.op ⋙ yoneda) where
  pt := unopUnop ANRHomotopyCat.{u} ⋙ anrHomotopyFunctor X
  ι :=
    { app j :=
        { app Q := TypeCat.ofHom fun φ ↦ p j.unop ≫ φ.unop.hom
          naturality _ _ ψ := by
            ext φ
            exact (Category.assoc (p j.unop) φ.unop.hom ψ.unop.unop.hom).symm }
      naturality j₁ j₂ a := by
        ext Q φ
        change p j₂.unop ≫ ((F.map a.unop).hom ≫ φ.unop.hom) = p j₁.unop ≫ φ.unop.hom
        rw [← Category.assoc, hX.w a.unop] }

/-- Morita's conditions (E1) and (E2) imply via `Types.FilteredColimit.isColimitOf'` that
`IsANRExpansion.cocone hX` is a colimit cocone in `(ANRHomotopyCat.{u})ᵒᵖᵒᵖ ⥤ Type u`. -/
def isColimitCocone (hX : IsANRExpansion X F p) :
    IsColimit hX.cocone := by
  refine evaluationJointlyReflectsColimits _ fun Q ↦
    Types.FilteredColimit.isColimitOf' _ _ (fun g ↦ ?_) (fun j φ₁ φ₂ hφ ↦ ?_)
  · obtain ⟨i, h, hh⟩ := hX.exists_factorization Q.unop.unop g
    exact ⟨op i, h.op, hh.symm⟩
  · obtain ⟨k, a, ha⟩ := hX.exists_equalizer (P := Q.unop.unop) (i := j.unop) hφ
    exact ⟨op k, a.op, Quiver.Hom.unop_inj ha⟩

/-- Natural isomorphism identifying `unopUnop _ ⋙ anrHomotopyFunctor X` with the presheaf
`(Ind.inclusion (ANRHomotopyCat.{u})ᵒᵖ).obj (TauCeti.Pro.mk F).unop` attached to the pro-object
`TauCeti.Pro.mk F`. -/
def natIsoIndInclusion (hX : IsANRExpansion X F p) :
    unopUnop ANRHomotopyCat.{u} ⋙ anrHomotopyFunctor X ≅
      (Ind.inclusion (ANRHomotopyCat.{u})ᵒᵖ).obj (TauCeti.Pro.mk F).unop :=
  IsColimit.coconePointUniqueUpToIso hX.isColimitCocone (colimit.isColimit (F.op ⋙ yoneda)) ≪≫
    (Ind.limCompInclusion.app F.op).symm

/-- Natural isomorphism identifying `anrHomotopyFunctor X` with
`opOp _ ⋙ (Ind.inclusion (ANRHomotopyCat.{u})ᵒᵖ).obj (TauCeti.Pro.mk F).unop` on
`ANRHomotopyCat`. -/
def anrHomotopyFunctorIso (hX : IsANRExpansion X F p) :
    anrHomotopyFunctor X ≅
      opOp ANRHomotopyCat.{u} ⋙
        (Ind.inclusion (ANRHomotopyCat.{u})ᵒᵖ).obj (TauCeti.Pro.mk F).unop :=
  Functor.isoWhiskerLeft (opOp ANRHomotopyCat.{u}) hX.natIsoIndInclusion

/-- **Morita–Mardešić–Segal pro-ANR representation of shape morphisms**: given ANR-expansions
$(F, p)$ of $X$ and $(G, q)$ of $Y$, morphisms $X \to Y$ in Mardešić's shape category `ShapeCat`
are in canonical bijection with morphisms `TauCeti.Pro.mk F ⟶ TauCeti.Pro.mk G` in
`TauCeti.Pro ANRHomotopyCat`. -/
def homEquivPro (hX : IsANRExpansion X F p) (hY : IsANRExpansion Y G q) :
    (of X ⟶ of Y) ≃ (TauCeti.Pro.mk F ⟶ TauCeti.Pro.mk G) :=
  (homEquivNatTrans (of X) (of Y)).trans <|
    (natTransUnopUnopEquiv (anrHomotopyFunctor Y) (anrHomotopyFunctor X)).trans <|
      (Iso.homCongr hY.natIsoIndInclusion hX.natIsoIndInclusion).trans <|
        Ind.inclusion.fullyFaithful.homEquiv.symm.trans
          (CategoryTheory.opEquiv (TauCeti.Pro.mk F) (TauCeti.Pro.mk G)).symm

theorem homEquivPro_apply (hX : IsANRExpansion X F p) (hY : IsANRExpansion Y G q)
    (α : of X ⟶ of Y) :
    hX.homEquivPro hY α =
      (Ind.inclusion.fullyFaithful.preimage
        (hY.natIsoIndInclusion.inv ≫
          Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u}) α.toNatTrans ≫
          hX.natIsoIndInclusion.hom)).op := by
  rfl

/-- `IsANRExpansion.homEquivPro` carries the identity shape morphism on $X$ to the identity
pro-morphism on `TauCeti.Pro.mk F`. -/
@[simp, grind =]
theorem homEquivPro_id (hX : IsANRExpansion X F p) :
    hX.homEquivPro hX (𝟙 (of X)) = 𝟙 (TauCeti.Pro.mk F) := by
  have hw : Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u})
        (𝟙 (of X) : of X ⟶ of X).toNatTrans =
      𝟙 (unopUnop ANRHomotopyCat.{u} ⋙ anrHomotopyFunctor X) := rfl
  rw [homEquivPro_apply, hw, Category.id_comp, Iso.inv_hom_id,
    Functor.FullyFaithful.preimage_id, op_id]

/-- `IsANRExpansion.homEquivPro` preserves composition of morphisms, matching categorical
composition in `ShapeCat` with categorical composition in `TauCeti.Pro ANRHomotopyCat`. -/
theorem homEquivPro_comp (hX : IsANRExpansion X F p) (hY : IsANRExpansion Y G q)
    (hZ : IsANRExpansion Z H r) (α : of X ⟶ of Y) (β : of Y ⟶ of Z) :
    hX.homEquivPro hZ (α ≫ β) = hX.homEquivPro hY α ≫ hY.homEquivPro hZ β := by
  have hw : Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u}) (α ≫ β).toNatTrans =
      Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u}) β.toNatTrans ≫
        Functor.whiskerLeft (unopUnop ANRHomotopyCat.{u}) α.toNatTrans :=
    Functor.whiskerLeft_comp (unopUnop ANRHomotopyCat.{u}) β.toNatTrans α.toNatTrans
  rw [homEquivPro_apply, homEquivPro_apply, homEquivPro_apply, hw,
    ← op_comp, ← Functor.FullyFaithful.preimage_comp]
  congr 2
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **Pro-ANR shape isomorphism equivalence**: given ANR-expansions $(F, p)$ of $X$ and $(G, q)$ of
$Y$, shape isomorphisms $X \cong Y$ in `ShapeCat` are in canonical bijection with pro-isomorphisms
`TauCeti.Pro.mk F ≅ TauCeti.Pro.mk G` in `TauCeti.Pro ANRHomotopyCat`. -/
def isoEquivPro (hX : IsANRExpansion X F p) (hY : IsANRExpansion Y G q) :
    (of X ≅ of Y) ≃ (TauCeti.Pro.mk F ≅ TauCeti.Pro.mk G) where
  toFun e :=
    { hom := hX.homEquivPro hY e.hom
      inv := hY.homEquivPro hX e.inv
      hom_inv_id := by rw [← hX.homEquivPro_comp hY hX, e.hom_inv_id, homEquivPro_id]
      inv_hom_id := by rw [← hY.homEquivPro_comp hX hY, e.inv_hom_id, homEquivPro_id] }
  invFun e :=
    { hom := (hX.homEquivPro hY).symm e.hom
      inv := (hY.homEquivPro hX).symm e.inv
      hom_inv_id := (hX.homEquivPro hX).injective <| by
        rw [hX.homEquivPro_comp hY hX, homEquivPro_id, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, e.hom_inv_id]
      inv_hom_id := (hY.homEquivPro hY).injective <| by
        rw [hY.homEquivPro_comp hX hY, homEquivPro_id, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, e.inv_hom_id] }
  left_inv e := Iso.ext ((hX.homEquivPro hY).symm_apply_apply e.hom)
  right_inv e := Iso.ext ((hX.homEquivPro hY).apply_symm_apply e.hom)

@[simp, grind =]
theorem isoEquivPro_hom (hX : IsANRExpansion X F p) (hY : IsANRExpansion Y G q)
    (e : of X ≅ of Y) :
    (hX.isoEquivPro hY e).hom = hX.homEquivPro hY e.hom := by rfl

@[simp, grind =]
theorem isoEquivPro_inv (hX : IsANRExpansion X F p) (hY : IsANRExpansion Y G q)
    (e : of X ≅ of Y) :
    (hX.isoEquivPro hY e).inv = hY.homEquivPro hX e.inv := by rfl

end IsANRExpansion

end ShapeCat

end PaperLib.TopCat

end
