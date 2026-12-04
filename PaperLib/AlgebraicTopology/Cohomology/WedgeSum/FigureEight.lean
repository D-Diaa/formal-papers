/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.Cohomology.WedgeSum.Product
import TauCeti.Topology.Circle.Punctured
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Integral Cohomology of the Figure-Eight (`S¹ ∨ S¹`) versus the Two-Torus (`S¹ × S¹`)

This module contrasts the integral singular cohomology rings and Lusternik–Schnirelmann cup lengths
of the figure-eight `S¹ ∨ S¹` (`TauCeti.WedgeSum figureEightBasepoint`) and the two-torus
`S¹ × S¹`:

- Both spaces have isomorphic first integral cohomology modules:
  `H¹(S¹ ∨ S¹; ℤ) ≃ₗ[ℤ] ℤ × ℤ ≃ₗ[ℤ] H¹(S¹ × S¹; ℤ)`.
- On the figure-eight `S¹ ∨ S¹`, integral singular cohomology vanishes in all degrees `n ≥ 2`, so
  every cup product of positive-degree classes vanishes and `lsCupLength (S¹ ∨ S¹) ℤ = 1`.
- On the two-torus `S¹ × S¹`, the pullbacks of the circle generator along the two projections cup
  to a nonzero class in `H²(S¹ × S¹; ℤ)`, giving `2 ≤ lsCupLength (S¹ × S¹) ℤ`.
- Consequently, `S¹ ∨ S¹` and `S¹ × S¹` are not homotopy equivalent.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Cohomology.WedgeSum.figureEightBasepoint`: basepoints `(1, 0) ∈ S¹ ⊆ ℝ²` on two copies
  of the unit circle, whose wedge sum `TauCeti.WedgeSum figureEightBasepoint` models `S¹ ∨ S¹`.
- `PaperLib.Cohomology.WedgeSum.figureEightNbhd`: punctured-circle open neighborhoods
  `S¹ ∖ {-figureEightBasepoint b}` of the basepoints on the two summands.
- `PaperLib.Cohomology.WedgeSum.singularCohomologyOneFigureEightEquiv`,
  `PaperLib.Cohomology.WedgeSum.singularCohomologyOneTorusEquiv`,
  `PaperLib.Cohomology.WedgeSum.singularCohomologyOneFigureEightTorusEquiv`: `ℤ`-linear
  isomorphisms `H¹(S¹ ∨ S¹; ℤ) ≃ₗ[ℤ] ℤ × ℤ ≃ₗ[ℤ] H¹(S¹ × S¹; ℤ)`.

## Main results

- `PaperLib.Cohomology.WedgeSum.nonempty_homotopyRel_figureEightNbhd`: each punctured-circle
  neighborhood `figureEightNbhd b` strong deformation retracts onto `{figureEightBasepoint b}`.
- `PaperLib.Cohomology.WedgeSum.isZero_singularCohomology_figureEight_of_two_le`,
  `PaperLib.Cohomology.WedgeSum.singularCup_figureEight_eq_zero`,
  `PaperLib.Cohomology.WedgeSum.lsCupLength_figureEight_int`: vanishing of higher cohomology and
  positive-degree cup products on `S¹ ∨ S¹`, and `lsCupLength (S¹ ∨ S¹) ℤ = 1`.
- `PaperLib.Cohomology.WedgeSum.two_le_lsCupLength_torus_int`,
  `PaperLib.Cohomology.WedgeSum.exists_singularCup_torus_ne_zero`,
  `PaperLib.Cohomology.WedgeSum.isEmpty_homotopyEquiv_figureEight_torus`: nonzero degree-`1` cup
  product and cup length `≥ 2` on `S¹ × S¹`, obstructing any homotopy equivalence with `S¹ ∨ S¹`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 3, §§3.1–3.2, ISBN 0-521-79540-0, Zbl 1044.55001.
* O. Cornea, G. Lupton, J. Oprea, and D. Tanré, *Lusternik–Schnirelmann Category* (2003),
  Mathematical Surveys and Monographs 103, American Mathematical Society, Providence, RI,
  Chapter 1, ISBN 0-8218-3404-5.

## Tags

singular cohomology, cup product, Lusternik-Schnirelmann cup length, wedge sum, figure-eight,
two-torus
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Topology

namespace PaperLib.Cohomology.WedgeSum

open TauCeti
open TauCeti.WedgeSum (singularCohomologySuccPiEquiv lsCupLength_eq_iSup)

section FigureEightWitnesses

attribute [local instance high] ModuleCat.instLinear

/-! ### Basepoints and well-pointed neighborhoods on `S¹ ∨ S¹` -/

/-- Basepoints `(1, 0) ∈ S¹ ⊆ ℝ²` on two copies (`Bool`) of the unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, whose wedge sum
`TauCeti.WedgeSum figureEightBasepoint` is the figure-eight `S¹ ∨ S¹`. -/
def figureEightBasepoint : Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  fun _ ↦ TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (1 : Circle)

/-- Under `TauCeti.EuclideanSpace.sphereHomeomorphCircle`, each figure-eight basepoint corresponds
to `1 : Circle`. -/
@[simp]
theorem sphereHomeomorphCircle_figureEightBasepoint (b : Bool) :
    TauCeti.EuclideanSpace.sphereHomeomorphCircle (figureEightBasepoint b) = 1 :=
  TauCeti.EuclideanSpace.sphereHomeomorphCircle.apply_symm_apply 1

/-- Every basepoint singleton `{figureEightBasepoint b}` is closed in `S¹`. -/
theorem isClosed_singleton_figureEightBasepoint (b : Bool) :
    IsClosed ({figureEightBasepoint b} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  isClosed_singleton

/-- Punctured-circle open neighborhoods `S¹ ∖ {-figureEightBasepoint b}` of the basepoints of the
two summands of `S¹ ∨ S¹`. -/
def figureEightNbhd (b : Bool) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {y | y ≠ -figureEightBasepoint b}

/-- A point of `S¹` lies in `figureEightNbhd b` if and only if it is not antipodal to
`figureEightBasepoint b`. -/
@[simp]
theorem mem_figureEightNbhd_iff (b : Bool) {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} :
    y ∈ figureEightNbhd b ↔ y ≠ -figureEightBasepoint b :=
  Iff.rfl

/-- Each punctured-circle neighborhood `figureEightNbhd b` is open in `S¹`. -/
theorem isOpen_figureEightNbhd (b : Bool) : IsOpen (figureEightNbhd b) :=
  isOpen_ne

/-- Each basepoint `figureEightBasepoint b` belongs to `figureEightNbhd b`. -/
theorem figureEightBasepoint_mem_figureEightNbhd (b : Bool) :
    figureEightBasepoint b ∈ figureEightNbhd b :=
  ne_neg_of_mem_unit_sphere ℝ (figureEightBasepoint b)

/-- Homeomorphism identifying the punctured circle `figureEightNbhd b` with `Circle ∖ {-1}`,
sending `figureEightBasepoint b` to `1`. -/
private def figureEightNbhdHomeomorph (b : Bool) :
    figureEightNbhd b ≃ₜ {z : Circle | z ≠ -1} :=
  let e := TauCeti.EuclideanSpace.sphereHomeomorphCircle
  have heneg : e (-figureEightBasepoint b) = -1 := by
    rw [TauCeti.EuclideanSpace.sphereHomeomorphCircle_neg,
      sphereHomeomorphCircle_figureEightBasepoint]
  { toFun := fun y ↦ ⟨e y.val, fun h ↦ y.property (e.injective (h.trans heneg.symm))⟩
    invFun := fun z ↦ ⟨e.symm z.val, fun h ↦
      z.property ((e.apply_symm_apply z.val).symm.trans ((congrArg e h).trans heneg))⟩
    left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.val)
    right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Each punctured-circle neighborhood `figureEightNbhd b` strong deformation retracts onto
`{figureEightBasepoint b}` via `TauCeti.circleChordHomotopy`. -/
theorem nonempty_homotopyRel_figureEightNbhd (b : Bool) :
    Nonempty ((ContinuousMap.id (figureEightNbhd b)).HomotopyRel
      (.const (figureEightNbhd b) ⟨figureEightBasepoint b,
        figureEightBasepoint_mem_figureEightNbhd b⟩)
      {⟨figureEightBasepoint b, figureEightBasepoint_mem_figureEightNbhd b⟩}) := by
  let basePt : figureEightNbhd b :=
    ⟨figureEightBasepoint b, figureEightBasepoint_mem_figureEightNbhd b⟩
  let φ := figureEightNbhdHomeomorph b
  have hφ_base : φ basePt = ⟨1, (Circle.neg_ne_self 1).symm⟩ :=
    Subtype.ext (sphereHomeomorphCircle_figureEightBasepoint b)
  have hφ_symm_one : φ.symm ⟨1, (Circle.neg_ne_self 1).symm⟩ = basePt :=
    φ.injective ((φ.apply_symm_apply _).trans hφ_base.symm)
  exact ⟨{
    toFun := fun p ↦ φ.symm (circleChordHomotopy (p.1, φ p.2))
    continuous_toFun := φ.symm.continuous.comp
      (circleChordHomotopy.continuous.comp
        (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
    map_zero_left := fun y ↦ by
      change φ.symm (circleChordHomotopy (0, φ y)) = y
      rw [circleChordHomotopy.apply_zero]
      exact φ.symm_apply_apply y
    map_one_left := fun y ↦ by
      change φ.symm (circleChordHomotopy (1, φ y)) = basePt
      rw [circleChordHomotopy.apply_one]
      exact hφ_symm_one
    prop' := fun t y hy ↦ by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change φ.symm (circleChordHomotopy (t, φ basePt)) = basePt
      rw [hφ_base, circleChordHomotopy.eq_fst t (Set.mem_singleton _)]
      exact hφ_symm_one }⟩

/-! ### First integral cohomology of `S¹ ∨ S¹` and `S¹ × S¹` -/

private def sphereOneHomeomorphTopCatSphere :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ TopCat.sphere.{0} 1 :=
  Homeomorph.ulift.symm

private def torusHomeomorphTopCatSphereProd :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
    (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1) :=
  sphereOneHomeomorphTopCatSphere.prodCongr sphereOneHomeomorphTopCatSphere

private def sphereOneCohomologyOneEquiv :
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 ≃ₗ[ℤ] ℤ :=
  (sphereOneHomeomorphTopCatSphere.symm.toHomotopyEquiv.reducedSingularCohomologyIso
    (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1).toLinearEquiv.trans
    (singularCohomologyTopCatSphereEquiv ℤ (𝟙_ (ModuleCat.{0} ℤ)) 0)

private def boolProdLinearEquiv : (Bool → ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun f := (f false, f true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p b := bif b then p.2 else p.1
  left_inv f := funext fun b ↦ by cases b <;> rfl
  right_inv _ := rfl

/-- **First integral cohomology of the figure-eight `S¹ ∨ S¹`**: `H¹(S¹ ∨ S¹; ℤ) ≃ₗ[ℤ] ℤ × ℤ`. -/
def singularCohomologyOneFigureEightEquiv :
    (TopCat.of (WedgeSum figureEightBasepoint)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 ≃ₗ[ℤ] (ℤ × ℤ) :=
  (singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
    figureEightBasepoint isClosed_singleton_figureEightBasepoint
    isOpen_figureEightNbhd figureEightBasepoint_mem_figureEightNbhd
    nonempty_homotopyRel_figureEightNbhd 0).trans
    ((LinearEquiv.piCongrRight fun _ : Bool ↦ sphereOneCohomologyOneEquiv).trans
      boolProdLinearEquiv)

/-- **First integral cohomology of the two-torus `S¹ × S¹`**: `H¹(S¹ × S¹; ℤ) ≃ₗ[ℤ] ℤ × ℤ`. -/
def singularCohomologyOneTorusEquiv :
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 ≃ₗ[ℤ] (ℤ × ℤ) :=
  let iso1 :=
    torusHomeomorphTopCatSphereProd.symm.toHomotopyEquiv.reducedSingularCohomologyIso
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1
  let eqvProd :=
    (TopCat.singularCohomologySphereProdEquiv (k := ℤ) (TopCat.sphere.{0} 1) 0 0 1 rfl).symm
  let eqv0 : (TopCat.sphere.{0} 1).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 0 ≃ₗ[ℤ] ℤ :=
    (asIso ((TopCat.sphere.{0} 1).singularCohomology₀η
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)))).symm.toLinearEquiv.trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ (𝟙_ (ModuleCat.{0} ℤ))))
  let eqv1 : (TopCat.sphere.{0} 1).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 ≃ₗ[ℤ] ℤ :=
    singularCohomologyTopCatSphereEquiv ℤ (𝟙_ (ModuleCat.{0} ℤ)) 0
  iso1.toLinearEquiv.trans (eqvProd.trans (eqv1.prodCongr eqv0))

/-- **`ℤ`-linear isomorphism `H¹(S¹ ∨ S¹; ℤ) ≃ₗ[ℤ] H¹(S¹ × S¹; ℤ)`**: the figure-eight and the
two-torus have isomorphic first integral cohomology modules. -/
def singularCohomologyOneFigureEightTorusEquiv :
    (TopCat.of (WedgeSum figureEightBasepoint)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 ≃ₗ[ℤ]
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
  singularCohomologyOneFigureEightEquiv.trans singularCohomologyOneTorusEquiv.symm

/-! ### Higher cohomology vanishing, cup length, and homotopy non-equivalence -/

/-- Integral singular cohomology of the figure-eight `S¹ ∨ S¹` vanishes in all degrees `n ≥ 2`. -/
theorem isZero_singularCohomology_figureEight_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    IsZero ((TopCat.of (WedgeSum figureEightBasepoint)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let eqv := singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ))
    figureEightBasepoint isClosed_singleton_figureEightBasepoint
    isOpen_figureEightNbhd figureEightBasepoint_mem_figureEightNbhd
    nonempty_homotopyRel_figureEightNbhd (m + 1)
  have hS1 : Subsingleton
      ((TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (m + 2)) := by
    have hz : IsZero ((TopCat.sphere.{0} 1).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (m + 2)) :=
      isZero_singularCohomology_topCatSphere_of_ne ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 (m + 1) (by omega)
    have hz' : IsZero
        ((TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).reducedSingularCohomology
          (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (m + 2)) :=
      hz.of_iso (sphereOneHomeomorphTopCatSphere.symm.toHomotopyEquiv.reducedSingularCohomologyIso
        _ ℤ _ (m + 2))
    exact ModuleCat.subsingleton_of_isZero hz'
  have : Subsingleton ((TopCat.of (WedgeSum figureEightBasepoint)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (m + 2)) :=
    eqv.toEquiv.subsingleton_congr.mpr inferInstance
  exact ModuleCat.isZero_of_subsingleton _

/-- **Every cup product of positive-degree integral cohomology classes on the figure-eight
`S¹ ∨ S¹` vanishes.** -/
theorem singularCup_figureEight_eq_zero {p q n : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (α : (TopCat.of (WedgeSum figureEightBasepoint)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (β : (TopCat.of (WedgeSum figureEightBasepoint)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q) :
    (TopCat.of (WedgeSum figureEightBasepoint)).singularCup ℤ (λ_ _).inv (λ_ _).hom
      p q n h α β = 0 :=
  have hn : 2 ≤ n := by omega
  @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_figureEight_of_two_le hn)) _ _

/-- **The integral Lusternik–Schnirelmann cup length of the figure-eight `S¹ ∨ S¹` is `1`.** -/
@[simp]
theorem lsCupLength_figureEight_int :
    lsCupLength (WedgeSum figureEightBasepoint) ℤ = 1 := by
  rw [lsCupLength_eq_iSup figureEightBasepoint isClosed_singleton_figureEightBasepoint
    isOpen_figureEightNbhd figureEightBasepoint_mem_figureEightNbhd
    nonempty_homotopyRel_figureEightNbhd]
  have hS1 : lsCupLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℤ = 1 :=
    lsCupLength_sphere (by simp) ℤ
  simp [hS1]

/-- **The two-torus `S¹ × S¹` has integral Lusternik–Schnirelmann cup length `≥ 2`.** -/
theorem two_le_lsCupLength_torus_int :
    (2 : ℕ∞) ≤ lsCupLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℤ := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let e : (Fin 2 → S1) ≃ₜ (S1 × S1) := Homeomorph.finTwoArrow
  rw [← e.toHomotopyEquiv.lsCupLength_eq]
  exact natCast_le_lsCupLength_pi_sphere (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))
    (fun _ ↦ by simp) ℤ

/-- **Nonzero cup product of two degree-`1` classes on the two-torus `S¹ × S¹`**: unlike `S¹ ∨ S¹`,
`S¹ × S¹` admits classes `α, β ∈ H¹(S¹ × S¹; ℤ)` whose cup product `α ⌣ β ∈ H²(S¹ × S¹; ℤ)` is
nonzero. -/
theorem exists_singularCup_torus_ne_zero :
    ∃ α β : (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1,
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).singularCup
        ℤ (λ_ _).inv (λ_ _).hom 1 1 2 rfl α β ≠ 0 := by
  -- Step 1: Pick the generator `θ ∈ H¹(S¹; ℤ)` corresponding to `1 ∈ ℤ` and verify `θ ≠ 0`.
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : TopCat.of (S1 × S1) ⟶ TopCat.sphere.{0} 1 ⊗ TopCat.sphere.{0} 1 :=
    TopCat.ofHom
      (torusHomeomorphTopCatSphereProd : C(S1 × S1, TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1))
  let θ : (TopCat.sphere.{0} 1).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1 :=
    (singularCohomologyTopCatSphereEquiv ℤ (𝟙_ (ModuleCat.{0} ℤ)) 0).symm (1 : ℤ)
  have hθ : θ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (singularCohomologyTopCatSphereEquiv ℤ (𝟙_ (ModuleCat.{0} ℤ)) 0) h0
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero (α := ℤ) h1
  -- Step 2: Pull `θ` back along both projections; the sphere-product isomorphism yields
  -- `α₀ ⌣ β₀ ≠ 0`.
  let α₀ := TopCat.singularCohomologyMap
    (CartesianMonoidalCategory.fst (TopCat.sphere.{0} 1) (TopCat.sphere.{0} 1)) 1 θ
  let β₀ := TopCat.singularCohomologyMap
    (CartesianMonoidalCategory.snd (TopCat.sphere.{0} 1) (TopCat.sphere.{0} 1)) 1 θ
  have hcup₀ : (TopCat.sphere.{0} 1 ⊗ TopCat.sphere.{0} 1).singularCup
      ℤ (λ_ _).inv (λ_ _).hom 1 1 2 rfl α₀ β₀ ≠ 0 := by
    have heq : TopCat.singularCohomologySphereProdEquiv (k := ℤ)
        (TopCat.sphere.{0} 1) 0 1 2 rfl (0, θ) =
        (TopCat.sphere.{0} 1 ⊗ TopCat.sphere.{0} 1).singularCup
          ℤ (λ_ _).inv (λ_ _).hom 1 1 2 rfl α₀ β₀ :=
      (TopCat.singularCohomologySphereProdEquiv_apply (k := ℤ)
        (TopCat.sphere.{0} 1) 0 1 2 rfl 0 θ).trans
        ((congrArg (· + _) (map_zero _)).trans (zero_add _))
    rw [← heq]
    intro h0
    have hpair := (TopCat.singularCohomologySphereProdEquiv (k := ℤ)
      (TopCat.sphere.{0} 1) 0 1 2 rfl).injective (h0.trans (map_zero _).symm)
    exact hθ (congrArg Prod.snd hpair)
  -- Step 3: Transport `α₀, β₀` to the Euclidean two-torus via naturality of the cup product.
  refine ⟨TopCat.singularCohomologyMap f 1 α₀, TopCat.singularCohomologyMap f 1 β₀, ?_⟩
  rw [TopCat.singularCup_naturality]
  have hf_iso : IsIso (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ)) f 2) :=
    torusHomeomorphTopCatSphereProd.toHomotopyEquiv.isIso_singularCohomologyMap _ ℤ _ 2
  have hf_inj : Function.Injective (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ)) f 2) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  exact fun h0 ↦ hcup₀ (hf_inj (h0.trans (map_zero _).symm))

/-- **The figure-eight `S¹ ∨ S¹` and the two-torus `S¹ × S¹` are not homotopy equivalent**, despite
having isomorphic first integral cohomology `H¹(-; ℤ) ≃ₗ[ℤ] ℤ × ℤ`, because their integral cup
lengths (`1` vs. `≥ 2`) disagree. -/
theorem isEmpty_homotopyEquiv_figureEight_torus :
    IsEmpty (ContinuousMap.HomotopyEquiv (WedgeSum figureEightBasepoint)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨fun e ↦ by
    have h := two_le_lsCupLength_torus_int
    rw [← e.lsCupLength_eq, lsCupLength_figureEight_int] at h
    exact absurd h (by decide)⟩

end FigureEightWitnesses

end PaperLib.Cohomology.WedgeSum
