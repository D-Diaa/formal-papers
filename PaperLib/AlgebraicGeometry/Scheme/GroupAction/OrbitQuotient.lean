module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.FixedPoint
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.CategoryTheory.Sites.KernelPair
import TauCeti.Topology.KrullDimension.Basic

/-!
# Orbit Schemes as Universal Homogeneous Quotients and the Orbit–Stabilizer Dimension Formula

Over an algebraically closed field $k$, let $G$ be a finite-type group scheme over
$\mathrm{Spec}\,k$ acting on a finite-type $k$-scheme $X$, and let $x \colon \mathrm{Spec}\,k \to X$
be a $k$-rational point with locally closed orbit scheme $\mathcal{O}_x$, equivariant projection
$p_x \colon G \to \mathcal{O}_x$, base point $x_0 = p_x \circ \eta_G$, and scheme-theoretic
stabilizer $G_x \subseteq G$.

1. **Universal Categorical and Fppf Quotient Structure**:
   When $G$ is reduced, `toOrbit G x` is an effective epimorphism in `Scheme`, exhibits
   `orbitScheme G x` as the coequalizer of `(fst G (stabilizer G x)).left` and
   `(stabilizer.rightMul G x).left`, induces `orbitHomEquiv`, and represents the fppf homogeneous
   quotient sheaf $G / G_x$ via `isColimitFppfYonedaToOrbitCofork`.
2. **Equivariant Homogeneous-Space Universal Property and Fppf Descent**:
   For any $G$-scheme $Y$ over $\mathrm{Spec}\,k$ (without quasi-compactness or finite-type
   hypotheses), $G$-equivariant $k$-morphisms `orbitOver G x ⟶ Y` correspond bijectively via
   `equivariantOrbitHomEquiv` and `orbitDesc` to rational points $y$ stabilized by
   `stabilizer.incl G x`, yielding a unique $G$-equivariant isomorphism `orbitOverIsoOfStabilizerEq`
   when $Y$ is finite-type with matching stabilizer functors. Any base-change-stable morphism
   property descending along `@Surjective ⊓ @Flat ⊓ @QuasiCompact` satisfies
   `P (toOrbit G x) ↔ P (stabilizer G x).hom` (`Etale`, `Unramified`, `IsFinite`, `IsIso`).
3. **Homogeneous Local Equidimensionality, Orbit–Stabilizer Dimension, and Boundary Jump**:
   Every closed point of a finite-type group scheme $H$ or orbit scheme $\mathcal{O}_x$ over $k$
   has specialization coheight equal to its finite Krull dimension. When $G$ is reduced,
   $\dim G = \dim \mathcal{O}_x + \dim G_x = \dim \mathcal{O}_x^{\mathrm{top}} + \dim G_x =
   \dim \overline{\mathcal{O}}_x^{\mathrm{top}} + \dim G_x$, with zero-dimension characterizations
   and strict boundary jump $\dim G_x < \dim G_y$ for $y \in \partial \mathcal{O}_x^{\mathrm{top}}$.
4. **Multiplicative-Group Witnesses**:
   Explicit positive and negative witnesses on $\mathbb{G}_{m, k} = \mathrm{Spec}\,k[\mathbb{Z}]$
   (`multiplicativeGroupSchemeOver k`) under left multiplication and the trivial action.

## Main definitions

* `PaperLib.SchemeAction.orbitBasePoint`, `PaperLib.SchemeAction.isColimitToOrbitCofork`,
  `PaperLib.SchemeAction.orbitHomEquiv`,
  `PaperLib.SchemeAction.isColimitFppfYonedaToOrbitCofork`: base point and categorical/fppf
  quotient structures.
* `PaperLib.SchemeAction.orbitDesc`, `PaperLib.SchemeAction.equivariantOrbitHomEquiv`,
  `PaperLib.SchemeAction.orbitOverIsoOfStabilizerEq`: equivariant homogeneous-space universal
  descent and canonical isomorphism.
* `PaperLib.SchemeAction.multiplicativeGroupSchemeOver`: multiplicative group scheme
  $\mathbb{G}_{m, k} = \mathrm{Spec}\,k[\mathbb{Z}]$.

## Main results

* `PaperLib.SchemeAction.effectiveEpi_toOrbit`,
  `PaperLib.SchemeAction.existsUnique_toOrbit_comp`: effective epimorphism and unique quotient
  factorization.
* `PaperLib.SchemeAction.morphismProperty_toOrbit_iff`, `PaperLib.SchemeAction.etale_toOrbit_iff`,
  `PaperLib.SchemeAction.unramified_toOrbit_iff`, `PaperLib.SchemeAction.isFinite_toOrbit_iff`,
  `PaperLib.SchemeAction.isIso_toOrbit_iff`: fppf descent dictionary between `toOrbit` and
  `stabilizer`.
* `PaperLib.SchemeAction.coheight_eta_eq_topologicalKrullDim`,
  `PaperLib.SchemeAction.coheight_eq_topologicalKrullDim_of_mem_closedPoints`,
  `PaperLib.SchemeAction.coheight_orbitScheme_eq_topologicalKrullDim_of_mem_closedPoints`,
  `PaperLib.SchemeAction.topologicalKrullDim_eq_orbitScheme_add_stabilizer`,
  `PaperLib.SchemeAction.topologicalKrullDim_eq_orbit_add_stabilizer`,
  `PaperLib.SchemeAction.topologicalKrullDim_eq_orbitClosure_add_stabilizer`,
  `PaperLib.SchemeAction.topologicalKrullDim_stabilizer_lt_of_mem_orbitBoundary`:
  equidimensionality, orbit–stabilizer dimension formula, and strict boundary jump.
* `PaperLib.SchemeAction.topologicalKrullDim_multiplicativeGroupSchemeOver`,
  `PaperLib.SchemeAction.isIso_toOrbit_multiplicativeGroupSchemeOver_regular`,
  `PaperLib.SchemeAction.not_isFinite_toOrbit_multiplicativeGroupSchemeOver_trivial`,
  `PaperLib.SchemeAction.not_etale_toOrbit_multiplicativeGroupSchemeOver_trivial`:
  $\mathbb{G}_{m, k}$ orbit and dimension witnesses.

## References

* A. Borel, *Linear Algebraic Groups*, Springer, 1991, DOI `10.1007/978-1-4612-0941-6`.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017,
  DOI `10.1017/9781316711736`.
* M. Rosenlicht, "Some Basic Theorems on Algebraic Groups", *Amer. J. Math.* **78** (1956),
  401–443, DOI `10.2307/2372523`.
* T. A. Springer, *Linear Algebraic Groups*, Birkhäuser, 1998,
  DOI `10.1007/978-0-8176-4840-4`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  AlgebraicGeometry Order Topology Opposite

namespace PaperLib

namespace SchemeAction

open TauCeti TauCeti.SchemeAction

universe u

/-! ### 1. Base Point on the Orbit Scheme and Categorical / Fppf Quotient Universal Properties -/

section BasePointAndQuotient

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- The canonical rational base point `η[G] ≫ orbitProjection G x` on `orbitOver G x`. -/
def orbitBasePoint : 𝟙_ (Over (Spec (.of k))) ⟶ orbitOver G x := η[G] ≫ orbitProjection G x

/-- Definitional unfolding of `orbitBasePoint` as `η[G] ≫ orbitProjection G x`. -/
theorem orbitBasePoint_def : orbitBasePoint G x = η[G] ≫ orbitProjection G x := (rfl)

/-- Composing the orbit base point with the ambient orbit inclusion recovers `x`. -/
@[reassoc (attr := simp)]
theorem orbitBasePoint_inclusion : orbitBasePoint G x ≫ orbitInclusion G x = x := by
  simp [orbitBasePoint, orbitProjection_inclusion, MonObj.one_eq_one]

/-- The underlying scheme morphism of `orbitBasePoint G x` is `η[G].left ≫ toOrbit G x`. -/
@[simp, grind =]
theorem orbitBasePoint_left : (orbitBasePoint G x).left = η[G].left ≫ toOrbit G x := by
  rw [orbitBasePoint_def, Over.comp_left, orbitProjection_left]

/-- Under the restricted `G`-action on `orbitOver G x`, the orbit morphism of `orbitBasePoint G x`
coincides with `orbitProjection G x`. -/
@[simp, grind =]
theorem orbitMap_orbitBasePoint : orbitMap G (orbitBasePoint G x) = orbitProjection G x := by
  apply (cancel_mono (orbitInclusion G x)).mp
  rw [orbitMap_comp, orbitBasePoint_inclusion, orbitProjection_inclusion]

/-- On every `k`-scheme `T`, the stabilizer subgroup of `orbitBasePoint G x` inside `T ⟶ G` equals
the stabilizer subgroup of `x`. -/
@[simp, grind =]
theorem stabilizerPoints_orbitBasePoint (T : Over (Spec (.of k))) :
    stabilizerPoints G (orbitBasePoint G x) T = stabilizerPoints G x T := by
  ext g
  simp only [mem_stabilizerPoints_iff, orbitMap_orbitBasePoint]
  rw [← cancel_mono (orbitInclusion G x), Category.assoc, orbitProjection_inclusion,
    Category.assoc, orbitBasePoint_inclusion]

private theorem isPullback_whiskerLeft_orbitProjection :
    IsPullback (pullback.snd G.hom G.hom) (G ◁ orbitProjection G x).left
      (toOrbit G x) (pullback.snd G.hom (orbitToBase G x)) := by
  have hf : (G ◁ orbitProjection G x).left ≫ pullback.fst G.hom (orbitToBase G x) =
      pullback.fst G.hom G.hom := Over.whiskerLeft_left_fst (orbitProjection G x)
  have h : IsPullback (pullback.snd G.hom G.hom)
      ((G ◁ orbitProjection G x).left ≫ pullback.fst G.hom (orbitToBase G x))
      (toOrbit G x ≫ orbitToBase G x) G.hom := by
    rw [hf, toOrbit_toBase]; exact (IsPullback.of_hasPullback G.hom G.hom).flip
  exact h.of_bot (by
    simpa only [orbitOver, Over.mk_hom, orbitProjection_left] using
      (Over.whiskerLeft_left_snd (R := G) (orbitProjection G x)).symm)
    (IsPullback.of_hasPullback G.hom (orbitToBase G x)).flip

variable [IsReduced G.left]

/-- For a reduced finite-type group scheme `G` over an algebraically closed field, `toOrbit G x` is
an effective epimorphism in `Scheme`. -/
scoped instance effectiveEpi_toOrbit : EffectiveEpi (toOrbit G x) := inferInstance

/-- For a reduced finite-type group scheme `G` over an algebraically closed field, `toOrbit G x` is
an epimorphism in `Scheme`. -/
scoped instance epi_toOrbit : Epi (toOrbit G x) := inferInstance

/-- For a reduced finite-type group scheme `G` over an algebraically closed field,
`orbitProjection G x` is an epimorphism in `Over (Spec (.of k))`. -/
scoped instance epi_orbitProjection : Epi (orbitProjection G x) := by
  have : Epi (orbitProjection G x).left := by rw [orbitProjection_left]; infer_instance
  exact Over.epi_of_epi_left _

private instance : Epi (G ◁ orbitProjection G x) := by
  have hpb := isPullback_whiskerLeft_orbitProjection G x
  have : Surjective (G ◁ orbitProjection G x).left :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : Flat (G ◁ orbitProjection G x).left :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : QuasiCompact (G ◁ orbitProjection G x).left :=
    MorphismProperty.of_isPullback hpb inferInstance
  exact Over.epi_of_epi_left _

/-- When `G` is reduced, `toOrbit G x` exhibits `orbitScheme G x` as the categorical coequalizer in
`Scheme` of `(fst G (stabilizer G x)).left` and `(stabilizer.rightMul G x).left`. -/
def isColimitToOrbitCofork :
    IsColimit (Cofork.ofπ (toOrbit G x) (isPullback_toOrbit_rightMul G x).w) :=
  (EffectiveEpi.getStruct (toOrbit G x)).isColimitCoforkOfIsPullback
    (isPullback_toOrbit_rightMul G x)

/-- Universal property of `orbitScheme G x` for right-stabilizer-invariant morphisms into any
scheme `Z`, induced by precomposition with `toOrbit G x`. -/
def orbitHomEquiv (Z : Scheme.{u}) :
    (orbitScheme G x ⟶ Z) ≃
      {f : G.left ⟶ Z //
        (stabilizer.rightMul G x).left ≫ f = pullback.fst G.hom (stabilizer G x).hom ≫ f} where
  toFun h := ⟨toOrbit G x ≫ h, by
    rw [← Over.fst_left, ← Category.assoc, ← Category.assoc,
      (isPullback_toOrbit_rightMul G x).w.symm]⟩
  invFun f := (isColimitToOrbitCofork G x).desc
    (Cofork.ofπ f.1 (by rw [Over.fst_left]; exact f.2.symm))
  left_inv h := by
    rw [← cancel_epi (toOrbit G x)]
    exact (isColimitToOrbitCofork G x).fac (Cofork.ofπ (toOrbit G x ≫ h) _) WalkingParallelPair.one
  right_inv f := Subtype.ext <|
    (isColimitToOrbitCofork G x).fac (Cofork.ofπ f.1 _) WalkingParallelPair.one

/-- Evaluating `orbitHomEquiv G x Z` on `h` precomposes with `toOrbit G x`. -/
@[simp, grind =]
theorem orbitHomEquiv_apply (Z : Scheme.{u}) (h : orbitScheme G x ⟶ Z) :
    (orbitHomEquiv G x Z h : G.left ⟶ Z) = toOrbit G x ≫ h := (rfl)

/-- Precomposing `(orbitHomEquiv G x Z).symm f` with `toOrbit G x` recovers `f.1`. -/
@[reassoc (attr := simp)]
theorem toOrbit_orbitHomEquiv_symm (Z : Scheme.{u})
    (f : {f : G.left ⟶ Z //
      (stabilizer.rightMul G x).left ≫ f = pullback.fst G.hom (stabilizer G x).hom ≫ f}) :
    toOrbit G x ≫ (orbitHomEquiv G x Z).symm f = f.1 :=
  (isColimitToOrbitCofork G x).fac (Cofork.ofπ f.1 _) WalkingParallelPair.one

/-- Explicit unique factorization of any right-stabilizer-invariant scheme morphism `f : G.left ⟶ Z`
through `toOrbit G x : G.left ⟶ orbitScheme G x`. -/
theorem existsUnique_toOrbit_comp {Z : Scheme.{u}} (f : G.left ⟶ Z)
    (hf : (stabilizer.rightMul G x).left ≫ f = (fst G (stabilizer G x)).left ≫ f) :
    ∃! h : orbitScheme G x ⟶ Z, toOrbit G x ≫ h = f := by
  have hf' : (stabilizer.rightMul G x).left ≫ f = pullback.fst G.hom (stabilizer G x).hom ≫ f := by
    rwa [← Over.fst_left]
  exact ⟨(orbitHomEquiv G x Z).symm ⟨f, hf'⟩, toOrbit_orbitHomEquiv_symm G x Z ⟨f, hf'⟩,
    fun _ hh ↦ by rw [← cancel_epi (toOrbit G x), hh, toOrbit_orbitHomEquiv_symm]⟩

/-- Under the Yoneda embedding into `Sheaf Scheme.fppfTopology (Type u)`, `toOrbit G x` exhibits
`orbitScheme G x` as the coequalizer of `(fst G (stabilizer G x)).left` and
`(stabilizer.rightMul G x).left`, representing the fppf homogeneous quotient sheaf of `G` by
`stabilizer G x`. -/
def isColimitFppfYonedaToOrbitCofork :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map (toOrbit G x))
      (by simp only [← Functor.map_comp, (isPullback_toOrbit_rightMul G x).w]) :
      Cofork (Scheme.fppfTopology.yoneda.map (fst G (stabilizer G x)).left)
        (Scheme.fppfTopology.yoneda.map (stabilizer.rightMul G x).left)) :=
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology (isPullback_toOrbit_rightMul G x)
    (Precoverage.generate_mem_toGrothendieck
      (Scheme.Hom.singleton_mem_fppfPrecoverage (toOrbit G x)))

end BasePointAndQuotient

/-! ### 2. Equivariant Homogeneous-Space Universal Property and Fppf Descent Dictionary -/

section EquivariantPre

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X Y : Over (Spec (.of k))}
  [GrpObj G] [ModObj G X] [ModObj G Y]

/-- If `stabilizer.incl G x` stabilizes a rational point `y` of `Y`, then `orbitMap G y` is
invariant under right multiplication by `stabilizer G x`. -/
theorem rightMul_orbitMap_of_stabilizer_incl_mem
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    stabilizer.rightMul G x ≫ orbitMap G y = fst G (stabilizer G x) ≫ orbitMap G y := by
  rw [comp_orbitMap, stabilizer.rightMul_def, SemigroupAction.mul_smul]
  have h := comp_mem_stabilizerPoints G y (snd G (stabilizer G x)) hy
  rw [MulAction.mem_stabilizer_iff] at h
  rw [h, ← comp_orbitMap]

variable [IsAlgClosed k] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- Any `G`-equivariant morphism `φ : orbitOver G x ⟶ Y` sending `orbitBasePoint G x` to `y`
satisfies `orbitProjection G x ≫ φ = orbitMap G y`. -/
theorem orbitProjection_comp_eq_orbitMap {φ : orbitOver G x ⟶ Y} [IsModHom G φ]
    {y : 𝟙_ (Over (Spec (.of k))) ⟶ Y} (hφ : orbitBasePoint G x ≫ φ = y) :
    orbitProjection G x ≫ φ = orbitMap G y := by
  rw [← orbitMap_orbitBasePoint, orbitMap_comp, hφ]

/-- If a `G`-equivariant morphism `φ : orbitOver G x ⟶ Y` sends `orbitBasePoint G x` to `y`, then
`stabilizer.incl G x` stabilizes `y`. -/
theorem stabilizer_incl_mem_of_isModHom {φ : orbitOver G x ⟶ Y} [IsModHom G φ]
    {y : 𝟙_ (Over (Spec (.of k))) ⟶ Y} (hφ : orbitBasePoint G x ≫ φ = y) :
    stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x) := by
  rw [mem_stabilizerPoints_iff, ← orbitProjection_comp_eq_orbitMap G x hφ, ← Category.assoc]
  have h1 : stabilizer.incl G x ∈ stabilizerPoints G (orbitBasePoint G x) (stabilizer G x) :=
    (stabilizerPoints_orbitBasePoint G x _).symm ▸ stabilizer.incl_mem G x
  rw [mem_stabilizerPoints_iff, orbitMap_orbitBasePoint] at h1
  rw [h1, Category.assoc, hφ]

end EquivariantPre

section EquivariantAndDescent

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [IsReduced G.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

section ArbitraryTarget

variable {Y : Over (Spec (.of k))} [ModObj G Y]

/-- Equivariant descent of `orbitMap G y : G ⟶ Y` across `orbitProjection G x : G ⟶ orbitOver G x`
into an arbitrary `G`-scheme `Y` over `Spec k` whenever `stabilizer.incl G x` stabilizes `y`. -/
def orbitDesc (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    orbitOver G x ⟶ Y :=
  Over.homMk ((orbitHomEquiv G x Y.left).symm ⟨(orbitMap G y).left, by
    simpa only [Over.comp_left, Over.fst_left] using
      congrArg Over.Hom.left (rightMul_orbitMap_of_stabilizer_incl_mem G x y hy)⟩)
    (by
      rw [← cancel_epi (toOrbit G x), toOrbit_orbitHomEquiv_symm_assoc, Over.w]
      exact (toOrbit_toBase G x).symm)

/-- Definitional unfolding of `orbitDesc` via `orbitHomEquiv.symm` on `(orbitMap G y).left`. -/
theorem orbitDesc_def (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    orbitDesc G x y hy = Over.homMk ((orbitHomEquiv G x Y.left).symm ⟨(orbitMap G y).left, by
      simpa only [Over.comp_left, Over.fst_left] using
        congrArg Over.Hom.left (rightMul_orbitMap_of_stabilizer_incl_mem G x y hy)⟩)
      (by
        rw [← cancel_epi (toOrbit G x), toOrbit_orbitHomEquiv_symm_assoc, Over.w]
        exact (toOrbit_toBase G x).symm) := (rfl)

/-- Precomposing `orbitDesc G x y hy` with `orbitProjection G x` recovers `orbitMap G y`. -/
@[reassoc (attr := simp)]
theorem orbitProjection_orbitDesc (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    orbitProjection G x ≫ orbitDesc G x y hy = orbitMap G y := by
  ext1; rw [Over.comp_left, orbitProjection_left]; exact toOrbit_orbitHomEquiv_symm G x Y.left _

/-- Evaluating `orbitDesc G x y hy` on `orbitBasePoint G x` yields `y`. -/
@[reassoc (attr := simp)]
theorem orbitBasePoint_orbitDesc (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    orbitBasePoint G x ≫ orbitDesc G x y hy = y := by
  rw [orbitBasePoint_def, Category.assoc, orbitProjection_orbitDesc, comp_orbitMap,
    MonObj.one_eq_one, _root_.one_smul, toUnit_unit, Category.id_comp]

/-- The descended morphism `orbitDesc G x y hy : orbitOver G x ⟶ Y` is automatically
`G`-equivariant. -/
instance isModHom_orbitDesc (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    IsModHom G (orbitDesc G x y hy) where
  smul_hom := by
    rw [← cancel_epi (G ◁ orbitProjection G x)]
    calc
      G ◁ orbitProjection G x ≫ γ[G, orbitOver G x] ≫ orbitDesc G x y hy
        = μ[G] ≫ orbitProjection G x ≫ orbitDesc G x y hy := by
          rw [← Category.assoc, ← mul_orbitProjection G x, Category.assoc]
      _ = μ[G] ≫ orbitMap G y := by rw [orbitProjection_orbitDesc]
      _ = G ◁ orbitMap G y ≫ γ[G, Y] := mul_orbitMap G y
      _ = G ◁ orbitProjection G x ≫ (G ◁ orbitDesc G x y hy) ≫ γ[G, Y] := by
          rw [← orbitProjection_orbitDesc G x y hy, MonoidalCategory.whiskerLeft_comp_assoc]

/-- If `stabilizer.incl G x` stabilizes `y`, there exists a unique `k`-morphism
`φ : orbitOver G x ⟶ Y` satisfying `orbitProjection G x ≫ φ = orbitMap G y`. -/
theorem existsUnique_orbitProjection_comp_eq_orbitMap (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    ∃! φ : orbitOver G x ⟶ Y, orbitProjection G x ≫ φ = orbitMap G y :=
  ⟨orbitDesc G x y hy, orbitProjection_orbitDesc G x y hy, fun _ hφ ↦ by
    rw [← cancel_epi (orbitProjection G x), hφ, orbitProjection_orbitDesc]⟩

/-- If `stabilizer.incl G x` stabilizes `y`, there exists a unique `G`-equivariant `k`-morphism
`φ : orbitOver G x ⟶ Y` sending `orbitBasePoint G x` to `y`. -/
theorem existsUnique_isModHom_orbitBasePoint_comp (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hy : stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)) :
    ∃! φ : orbitOver G x ⟶ Y, IsModHom G φ ∧ orbitBasePoint G x ≫ φ = y :=
  ⟨orbitDesc G x y hy, ⟨inferInstance, orbitBasePoint_orbitDesc G x y hy⟩, fun _ ⟨_, hφ⟩ ↦ by
    rw [← cancel_epi (orbitProjection G x), orbitProjection_orbitDesc,
      orbitProjection_comp_eq_orbitMap G x hφ]⟩

/-- Canonical bijection between `G`-equivariant `k`-morphisms `orbitOver G x ⟶ Y` into an arbitrary
`G`-scheme `Y` and rational points `y : 𝟙_ (Over (Spec (.of k))) ⟶ Y` stabilized by
`stabilizer.incl G x`. -/
def equivariantOrbitHomEquiv :
    {φ : orbitOver G x ⟶ Y // IsModHom G φ} ≃
      {y : 𝟙_ (Over (Spec (.of k))) ⟶ Y //
        stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)} where
  toFun φ := ⟨orbitBasePoint G x ≫ φ.1, let _ := φ.2; stabilizer_incl_mem_of_isModHom G x rfl⟩
  invFun y := ⟨orbitDesc G x y.1 y.2, inferInstance⟩
  left_inv φ := by
    let _ := φ.2; ext1
    rw [← cancel_epi (orbitProjection G x), orbitProjection_orbitDesc,
      orbitProjection_comp_eq_orbitMap G x rfl]
  right_inv y := Subtype.ext (orbitBasePoint_orbitDesc G x y.1 y.2)

/-- Evaluating `equivariantOrbitHomEquiv G x` on `φ` evaluates `φ` at `orbitBasePoint G x`. -/
@[simp, grind =]
theorem equivariantOrbitHomEquiv_apply (φ : {φ : orbitOver G x ⟶ Y // IsModHom G φ}) :
    (equivariantOrbitHomEquiv G x φ : 𝟙_ (Over (Spec (.of k))) ⟶ Y) =
      orbitBasePoint G x ≫ φ.1 := (rfl)

/-- Inverse map of `equivariantOrbitHomEquiv G x` sends a stabilizer-compatible point `y` to
`orbitDesc G x y.1 y.2`. -/
@[simp, grind =]
theorem equivariantOrbitHomEquiv_symm_apply
    (y : {y : 𝟙_ (Over (Spec (.of k))) ⟶ Y //
      stabilizer.incl G x ∈ stabilizerPoints G y (stabilizer G x)}) :
    ((equivariantOrbitHomEquiv G x).symm y : orbitOver G x ⟶ Y) =
      orbitDesc G x y.1 y.2 := (rfl)

end ArbitraryTarget

section FiniteTypeTarget

variable {Y : Over (Spec (.of k))} [ModObj G Y]
  [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]

/-- When `G` is reduced and two rational points `x` and `y` of finite-type `G`-schemes over `k` have
identical stabilizer subgroups on all `k`-schemes `T`, their orbit schemes `orbitOver G x` and
`orbitOver G y` are canonically `G`-equivariantly isomorphic over `k`. -/
def orbitOverIsoOfStabilizerEq (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T) :
    orbitOver G x ≅ orbitOver G y where
  hom := orbitDesc G x (orbitBasePoint G y) (by
    rw [stabilizerPoints_orbitBasePoint, ← hstab]; exact stabilizer.incl_mem G x)
  inv := orbitDesc G y (orbitBasePoint G x) (by
    rw [stabilizerPoints_orbitBasePoint, hstab]; exact stabilizer.incl_mem G y)
  hom_inv_id := by
    rw [← cancel_epi (orbitProjection G x)]
    simp only [Category.comp_id, orbitProjection_orbitDesc_assoc, orbitMap_orbitBasePoint,
      orbitProjection_orbitDesc]
  inv_hom_id := by
    rw [← cancel_epi (orbitProjection G y)]
    simp only [Category.comp_id, orbitProjection_orbitDesc_assoc, orbitMap_orbitBasePoint,
      orbitProjection_orbitDesc]

/-- The forward morphism of `orbitOverIsoOfStabilizerEq` is `G`-equivariant. -/
instance isModHom_orbitOverIsoOfStabilizerEq_hom (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T) :
    IsModHom G (orbitOverIsoOfStabilizerEq G x y hstab).hom := by
  dsimp [orbitOverIsoOfStabilizerEq]; infer_instance

/-- Forward morphism of `orbitOverIsoOfStabilizerEq` intertwines `orbitProjection G x` with
`orbitProjection G y`. -/
@[reassoc (attr := simp)]
theorem orbitProjection_orbitOverIsoOfStabilizerEq_hom (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T) :
    orbitProjection G x ≫ (orbitOverIsoOfStabilizerEq G x y hstab).hom = orbitProjection G y := by
  simp [orbitOverIsoOfStabilizerEq]

/-- Inverse morphism of `orbitOverIsoOfStabilizerEq` intertwines `orbitProjection G y` with
`orbitProjection G x`. -/
@[reassoc (attr := simp)]
theorem orbitProjection_orbitOverIsoOfStabilizerEq_inv (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T) :
    orbitProjection G y ≫ (orbitOverIsoOfStabilizerEq G x y hstab).inv = orbitProjection G x := by
  simp [orbitOverIsoOfStabilizerEq]

/-- Forward morphism of `orbitOverIsoOfStabilizerEq` carries `orbitBasePoint G x` to
`orbitBasePoint G y`. -/
@[reassoc (attr := simp)]
theorem orbitBasePoint_orbitOverIsoOfStabilizerEq_hom (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T) :
    orbitBasePoint G x ≫ (orbitOverIsoOfStabilizerEq G x y hstab).hom = orbitBasePoint G y := by
  simp [orbitOverIsoOfStabilizerEq]

/-- Inverse morphism of `orbitOverIsoOfStabilizerEq` carries `orbitBasePoint G y` to
`orbitBasePoint G x`. -/
@[reassoc (attr := simp)]
theorem orbitBasePoint_orbitOverIsoOfStabilizerEq_inv (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T) :
    orbitBasePoint G y ≫ (orbitOverIsoOfStabilizerEq G x y hstab).inv = orbitBasePoint G x := by
  simp [orbitOverIsoOfStabilizerEq]

/-- Uniqueness of `orbitOverIsoOfStabilizerEq` as a `k`-isomorphism intertwining the orbit
projections from `G`. -/
theorem orbitOverIsoOfStabilizerEq_unique (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T)
    (e : orbitOver G x ≅ orbitOver G y)
    (he : orbitProjection G x ≫ e.hom = orbitProjection G y) :
    e = orbitOverIsoOfStabilizerEq G x y hstab := by
  ext1; rw [← cancel_epi (orbitProjection G x), he, orbitProjection_orbitOverIsoOfStabilizerEq_hom]

/-- Uniqueness of `orbitOverIsoOfStabilizerEq` as a `G`-equivariant `k`-isomorphism carrying
`orbitBasePoint G x` to `orbitBasePoint G y`. -/
theorem orbitOverIsoOfStabilizerEq_unique_of_isModHom (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hstab : ∀ T : Over (Spec (.of k)), stabilizerPoints G x T = stabilizerPoints G y T)
    (e : orbitOver G x ≅ orbitOver G y) [IsModHom G e.hom]
    (he : orbitBasePoint G x ≫ e.hom = orbitBasePoint G y) :
    e = orbitOverIsoOfStabilizerEq G x y hstab :=
  orbitOverIsoOfStabilizerEq_unique G x y hstab e <| by
    rw [orbitProjection_comp_eq_orbitMap G x he, orbitMap_orbitBasePoint]

end FiniteTypeTarget

/-- Fppf descent dictionary between `toOrbit G x` and `(stabilizer G x).hom`: for any morphism
property `P` of schemes stable under base change and descending along surjective, flat,
quasi-compact morphisms, `P (toOrbit G x)` holds if and only if `P (stabilizer G x).hom` holds. -/
theorem morphismProperty_toOrbit_iff (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P (toOrbit G x) ↔ P (stabilizer G x).hom := by
  refine ⟨fun h ↦ MorphismProperty.of_isPullback (isPullback_toOrbit_stabilizer G x) h,
    fun hs ↦ ?_⟩
  have hp : P (fst G (stabilizer G x)).left := by
    rw [Over.fst_left]
    exact MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback G.hom (stabilizer G x).hom).flip hs
  exact MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_toOrbit_rightMul G x) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp

/-- When `G` is reduced, `toOrbit G x` is étale if and only if `(stabilizer G x).hom` is étale. -/
theorem etale_toOrbit_iff : Etale (toOrbit G x) ↔ Etale (stabilizer G x).hom :=
  morphismProperty_toOrbit_iff G x @Etale

/-- When `G` is reduced, `toOrbit G x` is unramified if and only if `(stabilizer G x).hom` is
unramified. -/
theorem unramified_toOrbit_iff :
    TauCeti.AlgebraicGeometry.Unramified (toOrbit G x) ↔
      TauCeti.AlgebraicGeometry.Unramified (stabilizer G x).hom :=
  morphismProperty_toOrbit_iff G x @TauCeti.AlgebraicGeometry.Unramified

/-- When `G` is reduced, `toOrbit G x` is finite if and only if `(stabilizer G x).hom` is finite. -/
theorem isFinite_toOrbit_iff : IsFinite (toOrbit G x) ↔ IsFinite (stabilizer G x).hom :=
  morphismProperty_toOrbit_iff G x @IsFinite

/-- When `G` is reduced, `toOrbit G x` is an isomorphism if and only if `(stabilizer G x).hom` is an
isomorphism. -/
theorem isIso_toOrbit_iff : IsIso (toOrbit G x) ↔ IsIso (stabilizer G x).hom :=
  morphismProperty_toOrbit_iff G x (MorphismProperty.isomorphisms Scheme.{u})

end EquivariantAndDescent

/-! ### 3. Homogeneous Local Equidimensionality, Orbit–Stabilizer Dimension, and Boundary Jump -/

section GroupEquidimensionality

variable {k : Type u} [Field k] [IsAlgClosed k]
  (H : Over (Spec (.of k))) [GrpObj H] [LocallyOfFiniteType H.hom]

private theorem coheight_eq_coheight_eta_of_mem_closedPoints {q : H.left}
    (hq : q ∈ closedPoints H.left) :
    coheight q = coheight (η[H].left (IsLocalRing.closedPoint k)) := by
  have hqc : IsClosed {q} := mem_closedPoints_iff.mp hq
  let g : 𝟙_ (Over (Spec (.of k))) ⟶ H :=
    Over.homMk (pointOfClosedPoint H.hom q hqc) (pointOfClosedPoint_comp H.hom q hqc)
  have hcomp : η[H].left ≫ (leftTranslation g).hom.left = g.left := by
    rw [← Over.comp_left, comp_leftTranslation_hom, MonObj.one_eq_one, _root_.mul_one,
      toUnit_unit, Category.id_comp]
  have hg : (leftTranslation g).hom.left (η[H].left (IsLocalRing.closedPoint k)) = q :=
    (congrFun (congrArg (fun f : Spec (.of k) ⟶ H.left ↦ ⇑f) hcomp)
      (IsLocalRing.closedPoint k)).trans
      (pointOfClosedPoint_apply H.hom q hqc (IsLocalRing.closedPoint k))
  have : IsOpenImmersion (leftTranslation g).hom.left := by
    have : IsIso (leftTranslation g).hom.left := inferInstance; infer_instance
  rw [← hg, coheight_eq_of_isOpenImmersion (leftTranslation g).hom.left]

variable [CompactSpace H.left]

/-- For any finite-type group scheme `H` over an algebraically closed field `k` (without reducedness
or connectedness assumptions), the specialization coheight of the identity point equals the global
Krull dimension of `H`. -/
theorem coheight_eta_eq_topologicalKrullDim :
    (coheight (η[H].left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) =
      topologicalKrullDim H.left := by
  have : JacobsonSpace H.left := LocallyOfFiniteType.jacobsonSpace H.hom
  refine le_antisymm (TauCeti.coheight_le_topologicalKrullDim _) ?_
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨q, hq, hqc⟩ := (isClosed_closure (s := {y})).exists_closed_singleton
    ⟨y, subset_closure (Set.mem_singleton y)⟩
  rw [← coheight_eq_coheight_eta_of_mem_closedPoints H hqc]
  exact WithBot.coe_le_coe.mpr (coheight_anti (specializes_iff_mem_closure.mpr hq))

/-- Homogeneous local equidimensionality of group schemes: every closed point `q` of a finite-type
group scheme `H` over an algebraically closed field `k` has specialization coheight equal to
`topologicalKrullDim H.left`. -/
theorem coheight_eq_topologicalKrullDim_of_mem_closedPoints {q : H.left}
    (hq : q ∈ closedPoints H.left) :
    (coheight q : WithBot ℕ∞) = topologicalKrullDim H.left := by
  rw [coheight_eq_coheight_eta_of_mem_closedPoints H hq, coheight_eta_eq_topologicalKrullDim]

private theorem exists_natCast_of_ne_bot_ne_top {d : WithBot ℕ∞} (hbot : d ≠ ⊥) (htop : d ≠ ⊤) :
    ∃ n : ℕ, d = n := by
  rcases d with _ | (_ | n)
  · exact absurd rfl hbot
  · exact absurd rfl htop
  · exact ⟨n, rfl⟩

/-- Every finite-type group scheme `H` over an algebraically closed field `k` has a finite
nonnegative integer Krull dimension `d : ℕ` (neither `⊥` nor `⊤`). -/
theorem exists_topologicalKrullDim_eq_natCast :
    ∃ d : ℕ, topologicalKrullDim H.left = d :=
  exists_natCast_of_ne_bot_ne_top
    (coheight_eta_eq_topologicalKrullDim H ▸ WithBot.coe_ne_bot)
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType H.hom)

end GroupEquidimensionality

section OrbitStabilizerDimension

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- Homogeneous local equidimensionality of orbit schemes: every closed point `z` of
`orbitScheme G x` (without reducedness assumptions on `G`) has specialization coheight equal to
`topologicalKrullDim (orbitScheme G x)`. -/
theorem coheight_orbitScheme_eq_topologicalKrullDim_of_mem_closedPoints {z : orbitScheme G x}
    (hz : z ∈ closedPoints (orbitScheme G x)) :
    (coheight z : WithBot ℕ∞) = topologicalKrullDim (orbitScheme G x) := by
  have : JacobsonSpace (orbitScheme G x) := LocallyOfFiniteType.jacobsonSpace (orbitToBase G x)
  refine le_antisymm (TauCeti.coheight_le_topologicalKrullDim z) ?_
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨w, hw, hwc⟩ := (isClosed_closure (s := {y})).exists_closed_singleton
    ⟨y, subset_closure (Set.mem_singleton y)⟩
  obtain ⟨g, hg⟩ := exists_orbitTranslation_eq G x hz hwc
  have h1 : coheight y ≤ coheight w := coheight_anti (specializes_iff_mem_closure.mpr hw)
  have h2 : coheight w = coheight z := by
    rw [← hg]; exact coheight_eq_of_isOpenImmersion (orbitTranslation G x g).hom
  exact WithBot.coe_le_coe.mpr (h1.trans_eq h2)

private theorem coheight_orbitBasePoint_eq_topologicalKrullDim :
    (coheight ((orbitBasePoint G x).left (IsLocalRing.closedPoint k)) : WithBot ℕ∞) =
      topologicalKrullDim (orbitScheme G x) :=
  coheight_orbitScheme_eq_topologicalKrullDim_of_mem_closedPoints G x
    (((pointEquivClosedPoint (orbitToBase G x))
      ⟨(orbitBasePoint G x).left, Over.w (orbitBasePoint G x)⟩).property)

/-- The Krull dimension of `orbitScheme G x` agrees with the Krull dimension of `orbit G x`. -/
theorem topologicalKrullDim_orbitScheme :
    topologicalKrullDim (orbitScheme G x) = topologicalKrullDim (orbit G x) := by
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion (orbitι G x),
    range_orbitι]

/-- Every orbit scheme `orbitScheme G x` over an algebraically closed field has a finite nonnegative
integer Krull dimension `d : ℕ` (neither `⊥` nor `⊤`). -/
theorem exists_topologicalKrullDim_orbitScheme_eq_natCast :
    ∃ d : ℕ, topologicalKrullDim (orbitScheme G x) = d :=
  exists_natCast_of_ne_bot_ne_top
    (coheight_orbitBasePoint_eq_topologicalKrullDim G x ▸ WithBot.coe_ne_bot)
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType (orbitToBase G x))

local instance instIsClosedImmersionSection : IsClosedImmersion x.left := by
  have : Subsingleton (Spec (.of k)) := inferInstance
  exact TauCeti.isClosedImmersion_section x

/-- The scheme-theoretic stabilizer of a `k`-rational point under a quasi-compact group scheme over
`k` is quasi-compact. -/
scoped instance compactSpace_stabilizer : CompactSpace (stabilizer G x).left :=
  (stabilizer.incl G x).left.isClosedEmbedding.compactSpace

private theorem preimage_toOrbit_eta :
    toOrbit G x ⁻¹' {toOrbit G x (η[G].left (IsLocalRing.closedPoint k))} =
      Set.range (stabilizer.incl G x).left := by
  ext g
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hbase : (η[G] ≫ orbitProjection G x).left (IsLocalRing.closedPoint k) =
      toOrbit G x (η[G].left (IsLocalRing.closedPoint k)) :=
    (congrFun (congrArg (fun f : Spec (.of k) ⟶ orbitScheme G x ↦ ⇑f)
      (by rw [Over.comp_left, orbitProjection_left])) (IsLocalRing.closedPoint k)).trans
      (Scheme.Hom.comp_apply _ _ _)
  constructor
  · intro hg
    obtain ⟨w, hw₁, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := toOrbit G x) (g := (η[G] ≫ orbitProjection G x).left)
      g (IsLocalRing.closedPoint k) (hg.trans hbase.symm)
    exact ⟨(isPullback_toOrbit_stabilizer G x).isoPullback.inv w,
      (congrFun (congrArg
        (fun f : pullback (toOrbit G x) (η[G] ≫ orbitProjection G x).left ⟶ G.left ↦ ⇑f)
        (isPullback_toOrbit_stabilizer G x).isoPullback_inv_fst) w).trans hw₁⟩
  · rintro ⟨s, rfl⟩
    have hw_apply := congrFun (congrArg (fun f : (stabilizer G x).left ⟶ orbitScheme G x ↦ ⇑f)
      (isPullback_toOrbit_stabilizer G x).w) s
    have hs : (stabilizer G x).hom s = IsLocalRing.closedPoint k :=
      Subsingleton.elim (α := Spec (.of k)) _ _
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hs, hbase] at hw_apply

private theorem coheight_preimage_toOrbit_eta :
    (coheight (⟨η[G].left (IsLocalRing.closedPoint k), rfl⟩ :
      toOrbit G x ⁻¹' {toOrbit G x (η[G].left (IsLocalRing.closedPoint k))}) : WithBot ℕ∞) =
      topologicalKrullDim (stabilizer G x).left := by
  let s : Set G.left := toOrbit G x ⁻¹' {toOrbit G x (η[G].left (IsLocalRing.closedPoint k))}
  let e : (stabilizer G x).left ≃ₜ s :=
    (stabilizer.incl G x).left.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (preimage_toOrbit_eta G x).symm)
  let oi : (stabilizer G x).left ≃o s :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change (e a : G.left) ≤ (e b : G.left) ↔ a ≤ b
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact (IsInducing.subtypeVal.specializes_iff (x := e b) (y := e a)).trans
          (e.isInducing.specializes_iff (x := b) (y := a)) }
  have hcomp : η[stabilizer G x].left ≫ (stabilizer.incl G x).left = η[G].left := by
    rw [← Over.comp_left, IsMonHom.one_hom]
  have he : oi (η[stabilizer G x].left (IsLocalRing.closedPoint k)) =
      ⟨η[G].left (IsLocalRing.closedPoint k), rfl⟩ :=
    Subtype.ext <| congrFun (congrArg (fun f : Spec (.of k) ⟶ G.left ↦ ⇑f) hcomp)
      (IsLocalRing.closedPoint k)
  rw [← coheight_eta_eq_topologicalKrullDim (stabilizer G x), ← coheight_orderIso oi, he]

variable [IsReduced G.left]

/-- Orbit–stabilizer dimension formula on `orbitScheme G x`: for a reduced finite-type group scheme
`G` acting on a finite-type scheme `X` over an algebraically closed field `k`, the Krull dimension
of `G` equals `topologicalKrullDim (orbitScheme G x) + topologicalKrullDim (stabilizer G x).left`.
-/
theorem topologicalKrullDim_eq_orbitScheme_add_stabilizer :
    topologicalKrullDim G.left =
      topologicalKrullDim (orbitScheme G x) + topologicalKrullDim (stabilizer G x).left := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsLocallyNoetherian (orbitScheme G x) :=
    LocallyOfFiniteType.isLocallyNoetherian (orbitToBase G x)
  have hgen := (toOrbit G x).coheight_eq_coheight_add_coheight_preimage
    (Flat.generalizingMap (toOrbit G x)) (η[G].left (IsLocalRing.closedPoint k))
  have hO := coheight_orbitBasePoint_eq_topologicalKrullDim G x
  have hb : (orbitBasePoint G x).left (IsLocalRing.closedPoint k) =
      toOrbit G x (η[G].left (IsLocalRing.closedPoint k)) :=
    (congrFun (congrArg (fun f : Spec (.of k) ⟶ orbitScheme G x ↦ ⇑f)
      (orbitBasePoint_left G x)) (IsLocalRing.closedPoint k)).trans (Scheme.Hom.comp_apply _ _ _)
  rw [hb] at hO
  rw [← coheight_eta_eq_topologicalKrullDim G, hgen, WithBot.coe_add, hO,
    coheight_preimage_toOrbit_eta G x]

/-- Orbit–stabilizer dimension formula for the topological orbit `orbit G x`. -/
theorem topologicalKrullDim_eq_orbit_add_stabilizer :
    topologicalKrullDim G.left =
      topologicalKrullDim (orbit G x) + topologicalKrullDim (stabilizer G x).left := by
  rw [← topologicalKrullDim_orbitScheme G x,
    topologicalKrullDim_eq_orbitScheme_add_stabilizer G x]

/-- Orbit–stabilizer dimension formula for the orbit closure `orbitClosure G x`. -/
theorem topologicalKrullDim_eq_orbitClosure_add_stabilizer :
    topologicalKrullDim G.left =
      topologicalKrullDim (orbitClosure G x) + topologicalKrullDim (stabilizer G x).left := by
  rw [topologicalKrullDim_orbitClosure G x,
    topologicalKrullDim_eq_orbit_add_stabilizer G x]

private theorem orbit_and_stabilizer_eq_zero_iff :
    (topologicalKrullDim (orbit G x) = 0 ↔
        topologicalKrullDim (stabilizer G x).left = topologicalKrullDim G.left) ∧
      (topologicalKrullDim (stabilizer G x).left = 0 ↔
        topologicalKrullDim (orbit G x) = topologicalKrullDim G.left) := by
  obtain ⟨dG, hdG⟩ := exists_topologicalKrullDim_eq_natCast G
  obtain ⟨dO, hdO⟩ := exists_topologicalKrullDim_orbitScheme_eq_natCast G x
  obtain ⟨dS, hdS⟩ := exists_topologicalKrullDim_eq_natCast (stabilizer G x)
  have hsum := topologicalKrullDim_eq_orbitScheme_add_stabilizer G x
  rw [← topologicalKrullDim_orbitScheme G x, hdO, hdS, hdG]
  rw [hdG, hdO, hdS] at hsum
  norm_cast at hsum ⊢; omega

/-- For a reduced finite-type group scheme `G` over an algebraically closed field, the orbit of `x`
has Krull dimension zero if and only if its scheme-theoretic stabilizer has the full Krull dimension
of `G`. -/
theorem topologicalKrullDim_orbit_eq_zero_iff :
    topologicalKrullDim (orbit G x) = 0 ↔
      topologicalKrullDim (stabilizer G x).left = topologicalKrullDim G.left :=
  (orbit_and_stabilizer_eq_zero_iff G x).1

/-- For a reduced finite-type group scheme `G` over an algebraically closed field, the
scheme-theoretic stabilizer of `x` has Krull dimension zero if and only if the orbit of `x` has the
full Krull dimension of `G`. -/
theorem topologicalKrullDim_stabilizer_eq_zero_iff :
    topologicalKrullDim (stabilizer G x).left = 0 ↔
      topologicalKrullDim (orbit G x) = topologicalKrullDim G.left :=
  (orbit_and_stabilizer_eq_zero_iff G x).2

/-- Strict stabilizer dimension jump on orbit boundaries: for every `k`-rational point `y` of `X`
whose underlying point lies in `orbitBoundary G x`, the Krull dimension of `stabilizer G y` is
strictly greater than the Krull dimension of `stabilizer G x`. -/
theorem topologicalKrullDim_stabilizer_lt_of_mem_orbitBoundary
    {x y : 𝟙_ (Over (Spec (.of k))) ⟶ X} {a : (𝟙_ (Over (Spec (.of k)))).left}
    (hy : y.left a ∈ orbitBoundary G x) :
    topologicalKrullDim (stabilizer G x).left < topologicalKrullDim (stabilizer G y).left := by
  have horb := topologicalKrullDim_orbit_lt_of_mem_orbitBoundary G hy
  obtain ⟨dOx, hdOx⟩ := exists_topologicalKrullDim_orbitScheme_eq_natCast G x
  obtain ⟨dOy, hdOy⟩ := exists_topologicalKrullDim_orbitScheme_eq_natCast G y
  obtain ⟨dSx, hdSx⟩ := exists_topologicalKrullDim_eq_natCast (stabilizer G x)
  obtain ⟨dSy, hdSy⟩ := exists_topologicalKrullDim_eq_natCast (stabilizer G y)
  have heq := (topologicalKrullDim_eq_orbit_add_stabilizer G x).symm.trans
    (topologicalKrullDim_eq_orbit_add_stabilizer G y)
  rw [← topologicalKrullDim_orbitScheme G x, ← topologicalKrullDim_orbitScheme G y,
    hdOx, hdOy] at horb heq
  rw [hdSx, hdSy] at heq ⊢
  norm_cast at horb heq ⊢; omega

end OrbitStabilizerDimension

/-! ### 4. Multiplicative-Group Orbit and Dimension Witnesses -/

section MultiplicativeGroupWitnesses

/-- The multiplicative group scheme $\mathbb{G}_{m, k} = \mathrm{Spec}\,k[\mathbb{Z}]$ over a field
`k`, modeled on `MonoidAlgebra k (Multiplicative ℤ)` as a group object in `Over (Spec (.of k))`. -/
abbrev multiplicativeGroupSchemeOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of (MonoidAlgebra k (Multiplicative ℤ)))).asOver (Spec (.of k))

/-- Group-object structure on `multiplicativeGroupSchemeOver k` inherited from the commutative Hopf
algebra `MonoidAlgebra k (Multiplicative ℤ)`. -/
instance instGrpObjMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    GrpObj (multiplicativeGroupSchemeOver k) := inferInstance

/-- The underlying scheme of `multiplicativeGroupSchemeOver k` is quasi-compact. -/
instance instCompactSpaceMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    CompactSpace (multiplicativeGroupSchemeOver k).left :=
  inferInstanceAs (CompactSpace (Spec (.of (MonoidAlgebra k (Multiplicative ℤ)))))

/-- The underlying scheme of `multiplicativeGroupSchemeOver k` is reduced. -/
instance instIsReducedMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    IsReduced (multiplicativeGroupSchemeOver k).left :=
  inferInstanceAs (IsReduced (Spec (.of (MonoidAlgebra k (Multiplicative ℤ)))))

private theorem groupFG_multiplicative_int : Group.FG (Multiplicative ℤ) :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ ℤ))

/-- The structural morphism of `multiplicativeGroupSchemeOver k` over `Spec k` is locally of finite
type. -/
instance instLocallyOfFiniteTypeMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    LocallyOfFiniteType (multiplicativeGroupSchemeOver k).hom := by
  have := groupFG_multiplicative_int
  have : Algebra.FiniteType k (MonoidAlgebra k (Multiplicative ℤ)) := inferInstance
  change LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap k (MonoidAlgebra k (Multiplicative ℤ)))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The underlying scheme of `multiplicativeGroupSchemeOver k` has at least two distinct points and
is therefore nontrivial. -/
instance instNontrivialMultiplicativeGroupSchemeOver (k : Type u) [Field k] :
    Nontrivial (multiplicativeGroupSchemeOver k).left := by
  change Nontrivial (PrimeSpectrum (MonoidAlgebra k (Multiplicative ℤ)))
  let e : LaurentPolynomial k ≃ₐ[k] MonoidAlgebra k (Multiplicative ℤ) :=
    AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ
  have hnotfield : ¬ IsField (MonoidAlgebra k (Multiplicative ℤ)) := fun h ↦ by
    obtain ⟨q, hq⟩ := (e.toMulEquiv.isField h).mul_inv_cancel
      (LaurentPolynomial.T_sub_T_ne_zero (R := k) (m := 1) (n := 0) (by decide))
    have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ)) hq
    simp [LaurentPolynomial.eval₂_T] at hev
  rw [← not_subsingleton_iff_nontrivial]
  exact fun hsub ↦
    let _ : Subsingleton (PrimeSpectrum (MonoidAlgebra k (Multiplicative ℤ))) := hsub
    hnotfield ((PrimeSpectrum.t1Space_iff_isField
      (R := MonoidAlgebra k (Multiplicative ℤ))).mp inferInstance)

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field `k`, `multiplicativeGroupSchemeOver k` has Krull dimension
`1`. -/
theorem topologicalKrullDim_multiplicativeGroupSchemeOver :
    topologicalKrullDim (multiplicativeGroupSchemeOver k).left = 1 := by
  change topologicalKrullDim (PrimeSpectrum (MonoidAlgebra k (Multiplicative ℤ))) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  let e : LaurentPolynomial k ≃ₐ[k] MonoidAlgebra k (Multiplicative ℤ) :=
    AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ
  have := groupFG_multiplicative_int
  have : Algebra.FiniteType k (LaurentPolynomial k) :=
    Algebra.FiniteType.equiv
      (inferInstanceAs (Algebra.FiniteType k (MonoidAlgebra k (Multiplicative ℤ)))) e.symm
  have hsmooth : Algebra.Smooth k (LaurentPolynomial k) :=
    (TauCeti.smoothCommHopfAlgProperty_iff _).mp
      (TauCeti.smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced k
        (CommHopfAlgCat.of k (LaurentPolynomial k)))
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    ← (TauCeti.HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim
      (k := k) (H := LaurentPolynomial k)).mp hsmooth,
    (TauCeti.MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).finrank_eq,
    Module.finrank_self]
  rfl

section RegularWitness

attribute [local instance] ModObj.regular

/-- Under left multiplication of `multiplicativeGroupSchemeOver k` on itself at `η`, `toOrbit` is an
isomorphism of schemes. -/
theorem isIso_toOrbit_multiplicativeGroupSchemeOver_regular :
    IsIso (toOrbit (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) := by
  let G := multiplicativeGroupSchemeOver k
  have horb : (orbitMap G η[G]).left = 𝟙 G.left := by
    have h1 : orbitMap G η[G] = 𝟙 G := by
      rw [← Category.id_comp (orbitMap G η[G]), comp_orbitMap]
      change (𝟙 G) * (toUnit G ≫ η[G]) = 𝟙 G
      rw [MonObj.one_eq_one, MonObj.comp_one, _root_.mul_one]
    rw [h1, Over.id_left]
  have : IsIso (orbitι G η[G]) :=
    ⟨toOrbit G η[G], (cancel_mono (orbitι G η[G])).mp
      (by rw [Category.assoc, toOrbit_ι, horb, Category.id_comp, Category.comp_id]),
      by rw [toOrbit_ι, horb]⟩
  have : IsIso (toOrbit G η[G] ≫ orbitι G η[G]) := by rw [toOrbit_ι, horb]; infer_instance
  exact IsIso.of_isIso_comp_right (toOrbit G η[G]) (orbitι G η[G])

/-- Under left multiplication of `multiplicativeGroupSchemeOver k` on itself at `η`, `toOrbit` is
finite. -/
theorem isFinite_toOrbit_multiplicativeGroupSchemeOver_regular :
    IsFinite (toOrbit (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) := by
  have := isIso_toOrbit_multiplicativeGroupSchemeOver_regular (k := k); infer_instance

/-- Under left multiplication of `multiplicativeGroupSchemeOver k` on itself at `η`, `toOrbit` is
étale. -/
theorem etale_toOrbit_multiplicativeGroupSchemeOver_regular :
    Etale (toOrbit (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) := by
  have := isIso_toOrbit_multiplicativeGroupSchemeOver_regular (k := k); infer_instance

/-- Under left multiplication of `multiplicativeGroupSchemeOver k` on itself at `η`, the orbit
scheme has Krull dimension `1`. -/
theorem topologicalKrullDim_orbitScheme_multiplicativeGroupSchemeOver_regular :
    topologicalKrullDim
      (orbitScheme (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) = 1 := by
  let G := multiplicativeGroupSchemeOver k
  have := isIso_toOrbit_multiplicativeGroupSchemeOver_regular (k := k)
  rw [← (Scheme.homeoOfIso (asIso (toOrbit G η[G]))).isHomeomorph.topologicalKrullDim_eq]
  exact topologicalKrullDim_multiplicativeGroupSchemeOver (k := k)

/-- Under left multiplication of `multiplicativeGroupSchemeOver k` on itself at `η`, the
scheme-theoretic stabilizer has Krull dimension `0`. -/
theorem topologicalKrullDim_stabilizer_multiplicativeGroupSchemeOver_regular :
    topologicalKrullDim
      (stabilizer (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]).left =
        0 := by
  rw [topologicalKrullDim_stabilizer_eq_zero_iff, ← topologicalKrullDim_orbitScheme,
    topologicalKrullDim_orbitScheme_multiplicativeGroupSchemeOver_regular,
    topologicalKrullDim_multiplicativeGroupSchemeOver]

end RegularWitness

section TrivialWitness

attribute [local instance] ModObj.trivialAction

/-- Under the trivial action of `multiplicativeGroupSchemeOver k` on itself at `η`, the orbit
scheme has Krull dimension `0`. -/
theorem topologicalKrullDim_orbitScheme_multiplicativeGroupSchemeOver_trivial :
    topologicalKrullDim
      (orbitScheme (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) = 0 := by
  rw [topologicalKrullDim_orbitScheme]
  exact topologicalKrullDim_orbit_of_isFixedPoint (multiplicativeGroupSchemeOver k)
    (isFixedPoint_trivialAction (multiplicativeGroupSchemeOver k)
      η[multiplicativeGroupSchemeOver k])

/-- Under the trivial action of `multiplicativeGroupSchemeOver k` on itself at `η`, the
scheme-theoretic stabilizer has Krull dimension `1`. -/
theorem topologicalKrullDim_stabilizer_multiplicativeGroupSchemeOver_trivial :
    topologicalKrullDim
      (stabilizer (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]).left =
        1 := by
  rw [(topologicalKrullDim_orbit_eq_zero_iff (multiplicativeGroupSchemeOver k)
    η[multiplicativeGroupSchemeOver k]).mp
      (topologicalKrullDim_orbit_of_isFixedPoint (multiplicativeGroupSchemeOver k)
        (isFixedPoint_trivialAction (multiplicativeGroupSchemeOver k)
          η[multiplicativeGroupSchemeOver k])),
    topologicalKrullDim_multiplicativeGroupSchemeOver]

private theorem not_locallyQuasiFinite_stabilizer_trivial :
    ¬ LocallyQuasiFinite
      (stabilizer (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]).hom := by
  let G := multiplicativeGroupSchemeOver k
  have : IsIso (stabilizer.incl G η[G]) :=
    (isFixedPoint_trivialAction G η[G]).isIso_stabilizer_incl
  have : IsIso (stabilizer.incl G η[G]).left := inferInstance
  have hhom : G.hom = inv (stabilizer.incl G η[G]).left ≫ (stabilizer G η[G]).hom := by
    rw [IsIso.eq_inv_comp]; exact Over.w (stabilizer.incl G η[G])
  intro hqf
  have : LocallyQuasiFinite G.hom := by rw [hhom]; infer_instance
  have hle := G.hom.topologicalKrullDim_le
  rw [topologicalKrullDim_multiplicativeGroupSchemeOver (k := k)] at hle
  have hspec : topologicalKrullDim (Spec (.of k)) = 0 := by
    change topologicalKrullDim (PrimeSpectrum k) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rw [hspec] at hle
  exact absurd hle (by decide)

/-- Under the trivial action of `multiplicativeGroupSchemeOver k` on itself at `η`, `toOrbit` is
not a finite morphism. -/
theorem not_isFinite_toOrbit_multiplicativeGroupSchemeOver_trivial :
    ¬ IsFinite
      (toOrbit (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) := by
  rw [isFinite_toOrbit_iff]
  exact fun _ ↦ not_locallyQuasiFinite_stabilizer_trivial (k := k) inferInstance

/-- Under the trivial action of `multiplicativeGroupSchemeOver k` on itself at `η`, `toOrbit` is
not an étale morphism. -/
theorem not_etale_toOrbit_multiplicativeGroupSchemeOver_trivial :
    ¬ Etale
      (toOrbit (multiplicativeGroupSchemeOver k) η[multiplicativeGroupSchemeOver k]) := by
  rw [etale_toOrbit_iff]
  exact fun _ ↦ not_locallyQuasiFinite_stabilizer_trivial (k := k) inferInstance

end TrivialWitness

end MultiplicativeGroupWitnesses

end SchemeAction

end PaperLib

end
