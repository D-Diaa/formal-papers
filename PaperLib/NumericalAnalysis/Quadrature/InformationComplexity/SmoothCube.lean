module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Smooth Functions with Uniformly Bounded Derivatives on the Unit Cube

This module develops the geometry and Lebesgue integration theory of the $d$-dimensional unit cube
$[0, 1]^d = \mathrm{Set.Icc}\,(0 : \mathrm{Fin}\,d \to \mathbb{R})\,1$, within-set multi-index
partial derivatives `PaperLib.Quadrature.partialDerivWithin`, the normed space
`PaperLib.Quadrature.ContDiffBoundedCube d` of $C^\infty$ functions on $[0, 1]^d$ whose multi-index
partial derivatives of all orders are uniformly bounded with norm
$\|f\|_d = \sup_{\alpha \in \mathbb{N}_0^d,\, x \in [0, 1]^d} |D^\alpha f(x)|$, and the
continuous linear Lebesgue integration functional
`PaperLib.Quadrature.cubeIntegralCLM d : PaperLib.Quadrature.ContDiffBoundedCube d →L[ℝ] ℝ` of
operator norm $1$. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Quadrature.partialDerivWithin`: within-set multi-index partial derivative
  $D^\alpha f|_s(x)$ evaluated on canonical coordinate basis tuples.
* `PaperLib.Quadrature.ContDiffBoundedCube.cubeExtend`: zero-extension of a function on $[0, 1]^d$
  to `Fin d → ℝ`.
* `PaperLib.Quadrature.ContDiffBoundedCube`: the normed real vector space
  $C^\infty_{\mathrm{bdd}}([0, 1]^d)$ equipped with the uniform all-derivatives supremum norm
  $\|f\|_d$.
* `PaperLib.Quadrature.ContDiffBoundedCube.partialDeriv`: multi-index partial derivative of an
  element of `PaperLib.Quadrature.ContDiffBoundedCube d`.
* `PaperLib.Quadrature.ContDiffBoundedCube.ofContDiffOn`,
  `PaperLib.Quadrature.ContDiffBoundedCube.ofContDiff`,
  `PaperLib.Quadrature.ContDiffBoundedCube.const`: constructors for bounded-$C^\infty$ functions on
  $[0, 1]^d$.
* `PaperLib.Quadrature.cubeIntegralCLM`: continuous linear Lebesgue integration functional
  $I_d(f) = \int_{[0, 1]^d} f(t)\,dt$ on `PaperLib.Quadrature.ContDiffBoundedCube d`.

## Main results

* Unit-cube geometry and measure: `PaperLib.Quadrature.mem_unitCubeIcc_iff`,
  `PaperLib.Quadrature.unitCubeIcc_eq_pi`, `PaperLib.Quadrature.isCompact_unitCubeIcc`,
  `PaperLib.Quadrature.convex_unitCubeIcc`, `PaperLib.Quadrature.nonempty_unitCubeIcc`,
  `PaperLib.Quadrature.uniqueDiffOn_unitCubeIcc`, `PaperLib.Quadrature.volume_unitCubeIcc`,
  `PaperLib.Quadrature.volume_real_unitCubeIcc`,
  `PaperLib.Quadrature.setIntegral_unitCubeIcc_coord`.
* Within-set multi-index partial derivatives and coordinate projections:
  `PaperLib.Quadrature.partialDerivWithin_congr`,
  `PaperLib.Quadrature.partialDerivWithin_eq_partialDerivVec`,
  `PaperLib.Quadrature.partialDerivVec_comp_coord_of_eq_single`,
  `PaperLib.Quadrature.partialDerivVec_comp_coord_of_ne`,
  `PaperLib.Quadrature.partialDerivWithin_unitCubeIcc_comp_coord_of_eq_single`,
  `PaperLib.Quadrature.partialDerivWithin_unitCubeIcc_comp_coord_of_ne`.
* Norm characterization, Lipschitz estimate, and unbounded-derivative separation:
  `PaperLib.Quadrature.ContDiffBoundedCube.abs_partialDeriv_le_norm`,
  `PaperLib.Quadrature.ContDiffBoundedCube.abs_apply_le_norm`,
  `PaperLib.Quadrature.ContDiffBoundedCube.norm_le_iff`,
  `PaperLib.Quadrature.ContDiffBoundedCube.mem_closedBall_zero_iff`,
  `PaperLib.Quadrature.ContDiffBoundedCube.mem_closedBall_zero_one_iff`,
  `PaperLib.Quadrature.ContDiffBoundedCube.norm_const`,
  `PaperLib.Quadrature.ContDiffBoundedCube.const_one_mem_closedBall`,
  `PaperLib.Quadrature.ContDiffBoundedCube.abs_sub_apply_le`,
  `PaperLib.Quadrature.contDiff_exp_two_mul_coord`,
  `PaperLib.Quadrature.not_exists_bound_partialDerivWithin_exp_two_mul_coord`.
* Continuous linear Lebesgue integration functional:
  `PaperLib.Quadrature.cubeIntegralCLM_ofContDiff`, `PaperLib.Quadrature.cubeIntegralCLM_const`,
  `PaperLib.Quadrature.abs_cubeIntegralCLM_le_norm`, `PaperLib.Quadrature.norm_cubeIntegralCLM`.

## References

* Erich Novak, *Deterministic and Stochastic Error Bounds in Numerical Analysis*, Lecture Notes in
  Mathematics, vol. 1349, Springer, 1988, `doi:10.1007/bfb0079792`.
* Erich Novak and Henryk Woźniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics, vol. 6, EMS Press, 2008, `doi:10.4171/026`.
* Erich Novak and Henryk Woźniakowski, *Tractability of Multivariate Problems, Volume II: Standard
  Information for Functionals*, EMS Tracts in Mathematics, vol. 12, EMS Press, 2010,
  `doi:10.4171/084`.

## Tags

unit cube, multi-index partial derivative, smooth functions, normed space, Lebesgue integration,
quadrature, information-based complexity
-/

public section

namespace PaperLib.Quadrature

open scoped BigOperators ContDiff
open MeasureTheory Set

/-! ### Section 1: Unit-Cube Geometry and Measure -/

section UnitCubeGeometry

/-- Coordinatewise characterization of membership in the $d$-dimensional unit cube
$[0, 1]^d = \mathrm{Set.Icc}\,(0 : \mathrm{Fin}\,d \to \mathbb{R})\,1$. -/
theorem mem_unitCubeIcc_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ Set.Icc (0 : Fin d → ℝ) 1 ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨h0, h1⟩ i
    exact ⟨h0 i, h1 i⟩
  · intro h
    exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

/-- Identification of the $d$-dimensional order interval $\mathrm{Set.Icc}\,(0 : \mathrm{Fin}\,d \to
\mathbb{R})\,1$ with the Cartesian product $\prod_{i : \mathrm{Fin}\,d} [0, 1]$. -/
theorem unitCubeIcc_eq_pi (d : ℕ) :
    Set.Icc (0 : Fin d → ℝ) 1 = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitCubeIcc_iff, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- The $d$-dimensional unit cube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCubeIcc (d : ℕ) : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [unitCubeIcc_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The $d$-dimensional unit cube $[0, 1]^d$ is convex over $\mathbb{R}$. -/
theorem convex_unitCubeIcc (d : ℕ) : Convex ℝ (Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [unitCubeIcc_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- The $d$-dimensional unit cube $[0, 1]^d$ is nonempty, witnessed by $0$. -/
theorem nonempty_unitCubeIcc (d : ℕ) : (Set.Icc (0 : Fin d → ℝ) 1).Nonempty :=
  ⟨0, mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Canonical `Nonempty` instance on the subtype $\mathrm{Set.Icc}\,(0 : \mathrm{Fin}\,d \to
\mathbb{R})\,1$, witnessed by $0$. -/
local instance instNonemptyUnitCubeIcc (d : ℕ) : Nonempty (Set.Icc (0 : Fin d → ℝ) 1) :=
  ⟨⟨0, mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

/-- The $d$-dimensional unit cube $[0, 1]^d$ has unique differentiability over $\mathbb{R}$ at
every point. -/
theorem uniqueDiffOn_unitCubeIcc (d : ℕ) : UniqueDiffOn ℝ (Set.Icc (0 : Fin d → ℝ) 1) := by
  rw [unitCubeIcc_eq_pi]
  exact UniqueDiffOn.pi fun _ _ ↦ uniqueDiffOn_Icc zero_lt_one

/-- The Lebesgue volume of the $d$-dimensional unit cube $[0, 1]^d$ equals $1$. -/
@[simp]
theorem volume_unitCubeIcc (d : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) (Set.Icc 0 1) = 1 := by
  rw [unitCubeIcc_eq_pi, MeasureTheory.volume_pi_pi]
  simp

/-- The real-valued Lebesgue volume of the $d$-dimensional unit cube $[0, 1]^d$ equals $1$. -/
@[simp]
theorem volume_real_unitCubeIcc (d : ℕ) :
    MeasureTheory.volume.real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
  simp [MeasureTheory.Measure.real, volume_unitCubeIcc]

/-- **Coordinate-projection Fubini identity on $[0, 1]^d$.** Integrating $t \mapsto h(t_i)$ over
$[0, 1]^d$ for a function $h$ continuous on $[0, 1]$ yields the $1$-dimensional interval integral
$\int_0^1 h(x)\,dx$. -/
theorem setIntegral_unitCubeIcc_coord {d : ℕ} (i : Fin d) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    ∫ t in Set.Icc (0 : Fin d → ℝ) 1, h (t i) = ∫ x in (0 : ℝ)..1, h x := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hpi : (volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi (fun _ : Fin d ↦ μ) := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict (Set.Icc 0 1) = _
    rw [unitCubeIcc_eq_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving (fun t : Fin d → ℝ ↦ t i) (Measure.pi fun _ : Fin d ↦ μ) μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ μ) i
  have haesm : AEStronglyMeasurable h μ :=
    (hh.integrableOn_compact isCompact_Icc).aestronglyMeasurable
  rw [hpi, ← integral_map (continuous_apply i).aemeasurable (by rwa [hmp.map_eq]), hmp.map_eq]
  change ∫ x in Set.Icc (0 : ℝ) 1, h x = ∫ x in (0 : ℝ)..1, h x
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

end UnitCubeGeometry

/-! ### Section 2: Within-Set Multi-Index Partial Derivatives -/

section PartialDerivWithin

/-- Within-set coordinate multi-index partial derivative $D^\alpha f|_s(x)$ of
`f : (Fin d → ℝ) → ℝ` within `s : Set (Fin d → ℝ)` at `x`, defined by evaluating
`iteratedFDerivWithin ℝ α.degree f s x` on the canonical coordinate basis tuple of `α`. -/
noncomputable def partialDerivWithin {d : ℕ} (α : MultiIndex d)
    (f : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ α.degree f s x fun k ↦ Pi.single (α.coordFun k) 1

/-- Definitional unfolding of `PaperLib.Quadrature.partialDerivWithin`. -/
theorem partialDerivWithin_def {d : ℕ} (α : MultiIndex d)
    (f : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    partialDerivWithin α f s x =
      iteratedFDerivWithin ℝ α.degree f s x fun k ↦ Pi.single (α.coordFun k) 1 := by rfl

/-- Evaluating `PaperLib.Quadrature.partialDerivWithin` at the zero multi-index
$0 \in \mathbb{N}_0^d$ returns $f(x)$. -/
@[simp, grind =]
theorem partialDerivWithin_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (s : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    partialDerivWithin (0 : MultiIndex d) f s x = f x := by
  have hcast : ∀ (m : ℕ), m = 0 → ∀ (v : Fin m → Fin d → ℝ),
      iteratedFDerivWithin ℝ m f s x v = f x := by
    rintro _ rfl v
    exact iteratedFDerivWithin_zero_apply v
  rw [partialDerivWithin_def]
  exact hcast (0 : MultiIndex d).degree MultiIndex.degree_zero _

/-- Evaluating `PaperLib.Quadrature.partialDerivWithin` on the zero function gives $0$. -/
@[simp, grind =]
theorem partialDerivWithin_zero_fun {d : ℕ} (α : MultiIndex d)
    (s : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    partialDerivWithin α (0 : (Fin d → ℝ) → ℝ) s x = 0 := by
  simp [partialDerivWithin_def]

/-- Congruence of `PaperLib.Quadrature.partialDerivWithin` for two functions agreeing on `s` at
`x ∈ s`. -/
theorem partialDerivWithin_congr {d : ℕ} {α : MultiIndex d} {f g : (Fin d → ℝ) → ℝ}
    {s : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hfg : Set.EqOn f g s) (hx : x ∈ s) :
    partialDerivWithin α f s x = partialDerivWithin α g s x := by
  rw [partialDerivWithin_def, partialDerivWithin_def, iteratedFDerivWithin_congr hfg hx]

/-- On a set `s` of unique differentiability, if `f` is $C^{|\alpha|}$ at `x ∈ s`, then
`PaperLib.Quadrature.partialDerivWithin α f s x` agrees with `partialDerivVec ℝ α f x`. -/
theorem partialDerivWithin_eq_partialDerivVec {d : ℕ} {α : MultiIndex d}
    {f : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffAt ℝ α.degree f x) (hx : x ∈ s) :
    partialDerivWithin α f s x = partialDerivVec ℝ α f x := by
  rw [partialDerivWithin_def, partialDerivVec_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hf hx]

/-- `PaperLib.Quadrature.partialDerivWithin` of a constant function `(fun _ ↦ c)` equals `c` when
`α = 0` and `0` when `α ≠ 0`. -/
@[simp]
theorem partialDerivWithin_const {d : ℕ} (α : MultiIndex d) (c : ℝ)
    (s : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    partialDerivWithin α (fun _ : Fin d → ℝ ↦ c) s x = if α = 0 then c else 0 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · have hdeg : α.degree ≠ 0 := mt MultiIndex.degree_eq_zero_iff.mp hα
    simp [partialDerivWithin_def, hα, iteratedFDerivWithin_const_of_ne hdeg]

/-- Additivity of `PaperLib.Quadrature.partialDerivWithin` on a set of unique differentiability. -/
theorem partialDerivWithin_add {d : ℕ} {α : MultiIndex d} {f g : (Fin d → ℝ) → ℝ}
    {s : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffWithinAt ℝ α.degree f s x)
    (hg : ContDiffWithinAt ℝ α.degree g s x) (hx : x ∈ s) :
    partialDerivWithin α (f + g) s x =
      partialDerivWithin α f s x + partialDerivWithin α g s x := by
  simp only [partialDerivWithin_def, iteratedFDerivWithin_add_apply hf hg hs hx, add_apply]

/-- Negation commutes with `PaperLib.Quadrature.partialDerivWithin` on a set of unique
differentiability. -/
theorem partialDerivWithin_neg {d : ℕ} {α : MultiIndex d} (f : (Fin d → ℝ) → ℝ)
    {s : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    partialDerivWithin α (-f) s x = -partialDerivWithin α f s x := by
  simp only [partialDerivWithin_def, iteratedFDerivWithin_neg_apply hs hx, neg_apply]

/-- Subtraction commutes with `PaperLib.Quadrature.partialDerivWithin` on a set of unique
differentiability. -/
theorem partialDerivWithin_sub {d : ℕ} {α : MultiIndex d} {f g : (Fin d → ℝ) → ℝ}
    {s : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffWithinAt ℝ α.degree f s x)
    (hg : ContDiffWithinAt ℝ α.degree g s x) (hx : x ∈ s) :
    partialDerivWithin α (f - g) s x =
      partialDerivWithin α f s x - partialDerivWithin α g s x := by
  simp only [partialDerivWithin_def, iteratedFDerivWithin_sub_apply hf hg hs hx, sub_apply]

/-- Scalar multiplication commutes with `PaperLib.Quadrature.partialDerivWithin` on a set of unique
differentiability. -/
theorem partialDerivWithin_smul {d : ℕ} {α : MultiIndex d} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    {s : Set (Fin d → ℝ)} {x : Fin d → ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffWithinAt ℝ α.degree f s x) (hx : x ∈ s) :
    partialDerivWithin α (c • f) s x = c * partialDerivWithin α f s x := by
  simp only [partialDerivWithin_def, iteratedFDerivWithin_const_smul_apply hf hs hx,
    smul_apply, smul_eq_mul]

/-- Additivity of `PaperLib.Quadrature.partialDerivWithin` on $[0, 1]^d$ for $C^\infty$
functions. -/
theorem partialDerivWithin_unitCubeIcc_add {d : ℕ} (α : MultiIndex d) {f g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 1)) (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1))
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    partialDerivWithin α (f + g) (Set.Icc 0 1) x =
      partialDerivWithin α f (Set.Icc 0 1) x + partialDerivWithin α g (Set.Icc 0 1) x :=
  partialDerivWithin_add (uniqueDiffOn_unitCubeIcc d)
    ((hf x hx).of_le (WithTop.coe_le_coe.mpr le_top))
    ((hg x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hx

/-- Negation commutes with `PaperLib.Quadrature.partialDerivWithin` on $[0, 1]^d$. -/
theorem partialDerivWithin_unitCubeIcc_neg {d : ℕ} (α : MultiIndex d) (f : (Fin d → ℝ) → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    partialDerivWithin α (-f) (Set.Icc 0 1) x = -partialDerivWithin α f (Set.Icc 0 1) x :=
  partialDerivWithin_neg f (uniqueDiffOn_unitCubeIcc d) hx

/-- Subtraction commutes with `PaperLib.Quadrature.partialDerivWithin` on $[0, 1]^d$ for
$C^\infty$ functions. -/
theorem partialDerivWithin_unitCubeIcc_sub {d : ℕ} (α : MultiIndex d) {f g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 1)) (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1))
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    partialDerivWithin α (f - g) (Set.Icc 0 1) x =
      partialDerivWithin α f (Set.Icc 0 1) x - partialDerivWithin α g (Set.Icc 0 1) x :=
  partialDerivWithin_sub (uniqueDiffOn_unitCubeIcc d)
    ((hf x hx).of_le (WithTop.coe_le_coe.mpr le_top))
    ((hg x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hx

/-- Scalar multiplication commutes with `PaperLib.Quadrature.partialDerivWithin` on $[0, 1]^d$ for
$C^\infty$ functions. -/
theorem partialDerivWithin_unitCubeIcc_smul {d : ℕ} (α : MultiIndex d) (c : ℝ)
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 1)) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    partialDerivWithin α (c • f) (Set.Icc 0 1) x =
      c * partialDerivWithin α f (Set.Icc 0 1) x :=
  partialDerivWithin_smul c (uniqueDiffOn_unitCubeIcc d)
    ((hf x hx).of_le (WithTop.coe_le_coe.mpr le_top)) hx

private lemma coordFun_eq_of_eq_zero_off {d : ℕ} {α : MultiIndex d} {i : Fin d}
    (hα : ∀ j ≠ i, α j = 0) (k : Fin α.degree) : α.coordFun k = i := by
  by_contra hne
  have hpos : 0 < Fintype.card {k' : Fin α.degree // α.coordFun k' = α.coordFun k} :=
    Fintype.card_pos_iff.mpr ⟨⟨k, rfl⟩⟩
  rw [MultiIndex.card_coordFun_eq, hα (α.coordFun k) hne] at hpos
  exact lt_irrefl 0 hpos

/-- For $h \in C^\infty(\mathbb{R})$ and a multi-index $\alpha$ supported on coordinate $i$
($\alpha_j = 0$ for all $j \neq i$), $\partial^\alpha (y \mapsto h(y_i))(x) = h^{(\alpha_i)}(x_i)$.
-/
theorem partialDerivVec_comp_coord_of_eq_single {d : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (i : Fin d) (α : MultiIndex d) (hα : ∀ j ≠ i, α j = 0) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ h (y i)) x = iteratedDeriv (α i) h (x i) := by
  have hα_eq : α = Pi.single i (α i) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hα j hji]
  have hdeg : α.degree = α i := by
    conv_lhs => rw [hα_eq]
    exact MultiIndex.degree_single i (α i)
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hcomp := p.iteratedFDeriv_comp_right hh x
    (i := α.degree) (WithTop.coe_le_coe.mpr le_top)
  rw [partialDerivVec_def]
  change iteratedFDeriv ℝ α.degree (h ∘ p) x (fun k ↦ Pi.single (α.coordFun k) 1) = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hones : (fun k : Fin α.degree ↦ p (Pi.single (α.coordFun k) 1)) = fun _ ↦ (1 : ℝ) := by
    funext k
    simp [p, coordFun_eq_of_eq_zero_off hα k]
  rw [hones]
  have hcast : ∀ (m : ℕ), m = α i →
      iteratedFDeriv ℝ m h (p x) (fun _ : Fin m ↦ (1 : ℝ)) = iteratedDeriv (α i) h (x i) := by
    rintro _ rfl
    exact iteratedDeriv_eq_iteratedFDeriv.symm
  exact hcast α.degree hdeg

/-- For $h \in C^\infty(\mathbb{R})$ and a multi-index $\alpha$ with $\alpha_j \neq 0$ for some
$j \neq i$, the partial derivative $\partial^\alpha (y \mapsto h(y_i))(x)$ vanishes. -/
theorem partialDerivVec_comp_coord_of_ne {d : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (i : Fin d) (α : MultiIndex d) (hα : ∃ j ≠ i, α j ≠ 0) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ h (y i)) x = 0 := by
  rcases hα with ⟨j, hji, hαj⟩
  have hcard : Fintype.card {k : Fin α.degree // α.coordFun k = j} ≠ 0 := by
    rwa [MultiIndex.card_coordFun_eq]
  obtain ⟨⟨k₀, hk₀⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hcomp := p.iteratedFDeriv_comp_right hh x
    (i := α.degree) (WithTop.coe_le_coe.mpr le_top)
  rw [partialDerivVec_def]
  change iteratedFDeriv ℝ α.degree (h ∘ p) x (fun k ↦ Pi.single (α.coordFun k) 1) = 0
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ k₀ ?_
  simp [p, hk₀, hji.symm]

/-- Within $[0, 1]^d$, for $h \in C^\infty(\mathbb{R})$ and $\alpha$ supported on coordinate $i$,
$D^\alpha (y \mapsto h(y_i))|_{[0, 1]^d}(x) = h^{(\alpha_i)}(x_i)$. -/
theorem partialDerivWithin_unitCubeIcc_comp_coord_of_eq_single {d : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (i : Fin d) (α : MultiIndex d) (hα : ∀ j ≠ i, α j = 0)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    partialDerivWithin α (fun y : Fin d → ℝ ↦ h (y i)) (Set.Icc 0 1) x =
      iteratedDeriv (α i) h (x i) := by
  have hcd : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦ h (y i)) :=
    hh.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  rw [partialDerivWithin_eq_partialDerivVec (uniqueDiffOn_unitCubeIcc d)
    (hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
  exact partialDerivVec_comp_coord_of_eq_single hh i α hα x

/-- Within $[0, 1]^d$, for $h \in C^\infty(\mathbb{R})$ and $\alpha$ with $\alpha_j \neq 0$ for
some $j \neq i$, $D^\alpha (y \mapsto h(y_i))|_{[0, 1]^d}(x) = 0$. -/
theorem partialDerivWithin_unitCubeIcc_comp_coord_of_ne {d : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (i : Fin d) (α : MultiIndex d) (hα : ∃ j ≠ i, α j ≠ 0)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    partialDerivWithin α (fun y : Fin d → ℝ ↦ h (y i)) (Set.Icc 0 1) x = 0 := by
  have hcd : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦ h (y i)) :=
    hh.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  rw [partialDerivWithin_eq_partialDerivVec (uniqueDiffOn_unitCubeIcc d)
    (hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
  exact partialDerivVec_comp_coord_of_ne hh i α hα x

end PartialDerivWithin

/-! ### Section 3: The Normed Space `PaperLib.Quadrature.ContDiffBoundedCube d` -/

/-- Zero-extension of a function `f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ` from the unit cube $[0, 1]^d$
to the ambient coordinate space `Fin d → ℝ`. -/
noncomputable def ContDiffBoundedCube.cubeExtend {d : ℕ}
    (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) (x : Fin d → ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 then f ⟨x, hx⟩ else 0

/-- The space $F_d = C^\infty([0, 1]^d)$ of real-valued $C^\infty$ functions on the unit cube
$[0, 1]^d$ whose multi-index partial derivatives of all orders are uniformly bounded on $[0, 1]^d$,
equipped with the supremum norm $\|f\|_d = \sup_{\alpha, x \in [0, 1]^d} |D^\alpha f(x)|$. -/
structure ContDiffBoundedCube (d : ℕ) where
  /-- Underlying function on the unit cube $[0, 1]^d$. -/
  toFun : Set.Icc (0 : Fin d → ℝ) 1 → ℝ
  /-- Smoothness of the zero-extended function within $[0, 1]^d$. -/
  contDiffOn' : ContDiffOn ℝ ∞ (ContDiffBoundedCube.cubeExtend toFun) (Set.Icc (0 : Fin d → ℝ) 1)
  /-- Uniform bound across all multi-indices $\alpha \in \mathbb{N}_0^d$ and points
  $x \in [0, 1]^d$. -/
  exists_bound' : ∃ C : ℝ, ∀ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1),
    |partialDerivWithin α (ContDiffBoundedCube.cubeExtend toFun) (Set.Icc (0 : Fin d → ℝ) 1) x.1| ≤
      C

namespace ContDiffBoundedCube

section BasicAPI

variable {d : ℕ}

/-- Definitional unfolding of `PaperLib.Quadrature.ContDiffBoundedCube.cubeExtend`. -/
theorem cubeExtend_def (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) (x : Fin d → ℝ) :
    cubeExtend f x = if hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 then f ⟨x, hx⟩ else 0 := by rfl

@[simp, grind =] theorem cubeExtend_of_mem (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) : cubeExtend f x = f ⟨x, hx⟩ := by
  simp [cubeExtend, hx]

@[grind =] theorem cubeExtend_coe (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : cubeExtend f x.1 = f x := by
  simp [cubeExtend, x.2]

@[simp, grind =] theorem cubeExtend_of_notMem (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) {x : Fin d → ℝ}
    (hx : x ∉ Set.Icc (0 : Fin d → ℝ) 1) : cubeExtend f x = 0 := by
  simp [cubeExtend, hx]

@[simp] theorem cubeExtend_zero : cubeExtend (0 : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) = 0 := by
  ext x; by_cases hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 <;> simp [hx]

@[simp] theorem cubeExtend_add (f g : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) :
    cubeExtend (f + g) = cubeExtend f + cubeExtend g := by
  ext x; by_cases hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 <;> simp [hx]

@[simp] theorem cubeExtend_neg (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) :
    cubeExtend (-f) = -cubeExtend f := by
  ext x; by_cases hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 <;> simp [hx]

@[simp] theorem cubeExtend_sub (f g : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) :
    cubeExtend (f - g) = cubeExtend f - cubeExtend g := by
  ext x; by_cases hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 <;> simp [hx]

@[simp] theorem cubeExtend_smul (c : ℝ) (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) :
    cubeExtend (c • f) = c • cubeExtend f := by
  ext x; by_cases hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1 <;> simp [hx]

/-- Restricting an ambient function `F : (Fin d → ℝ) → ℝ` to $[0, 1]^d$ and applying
`PaperLib.Quadrature.ContDiffBoundedCube.cubeExtend` agrees with `F` on $[0, 1]^d$. -/
theorem eqOn_cubeExtend_domRestrict (F : (Fin d → ℝ) → ℝ) :
    Set.EqOn (cubeExtend ((Set.Icc (0 : Fin d → ℝ) 1).domRestrict F)) F
      (Set.Icc (0 : Fin d → ℝ) 1) :=
  fun _ hx ↦ cubeExtend_of_mem _ hx

/-- Function-coercion instance from `PaperLib.Quadrature.ContDiffBoundedCube d` to
`Set.Icc (0 : Fin d → ℝ) 1 → ℝ`. -/
instance instFunLike : FunLike (ContDiffBoundedCube d) (Set.Icc (0 : Fin d → ℝ) 1) ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : ContDiffBoundedCube d) : f.toFun = ⇑f := rfl

@[ext] theorem ext {f g : ContDiffBoundedCube d} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- For `f : PaperLib.Quadrature.ContDiffBoundedCube d`, `cubeExtend f` is $C^\infty$ within
$[0, 1]^d$. -/
theorem contDiffOn_cubeExtend (f : ContDiffBoundedCube d) :
    ContDiffOn ℝ ∞ (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) := f.contDiffOn'

/-- For `f : PaperLib.Quadrature.ContDiffBoundedCube d`, `cubeExtend f` is continuous on
$[0, 1]^d$. -/
theorem continuousOn_cubeExtend (f : ContDiffBoundedCube d) :
    ContinuousOn (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) := f.contDiffOn_cubeExtend.continuousOn

/-- Every `f : PaperLib.Quadrature.ContDiffBoundedCube d` is continuous on the subtype
$[0, 1]^d$. -/
@[continuity, fun_prop]
theorem continuous_coe (f : ContDiffBoundedCube d) :
    Continuous (f : Set.Icc (0 : Fin d → ℝ) 1 → ℝ) := by
  have h := continuousOn_iff_continuous_domRestrict.mp f.continuousOn_cubeExtend
  have heq : (Set.Icc (0 : Fin d → ℝ) 1).domRestrict (cubeExtend f) = ⇑f :=
    funext fun x ↦ cubeExtend_coe f x
  rwa [heq] at h

/-- Multi-index partial derivative $D^\alpha f(x)$ of
`f : PaperLib.Quadrature.ContDiffBoundedCube d` at $x \in [0, 1]^d$. -/
noncomputable def partialDeriv (f : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : ℝ :=
  partialDerivWithin α (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) x.1

/-- Definitional unfolding of `PaperLib.Quadrature.ContDiffBoundedCube.partialDeriv`. -/
theorem partialDeriv_def (f : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) :
    f.partialDeriv α x =
      partialDerivWithin α (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) x.1 := by rfl

/-- Evaluating `PaperLib.Quadrature.ContDiffBoundedCube.partialDeriv` at $\alpha = 0$ recovers
$f(x)$. -/
@[simp, grind =] theorem partialDeriv_zero (f : ContDiffBoundedCube d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : f.partialDeriv 0 x = f x := by
  rw [partialDeriv_def, partialDerivWithin_zero, cubeExtend_coe]

private lemma exists_bound_partialDeriv (f : ContDiffBoundedCube d) :
    ∃ C : ℝ, ∀ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1), |f.partialDeriv α x| ≤ C :=
  f.exists_bound'

end BasicAPI

section AlgebraicStructure

variable {d : ℕ}

/-- The zero element of `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
instance instZero : Zero (ContDiffBoundedCube d) where
  zero := { toFun := 0
            contDiffOn' := by rw [cubeExtend_zero]; exact contDiffOn_const
            exists_bound' := ⟨0, fun α x ↦ by simp [cubeExtend_zero]⟩ }

@[simp, grind =] theorem zero_apply (x : Set.Icc (0 : Fin d → ℝ) 1) :
    (0 : ContDiffBoundedCube d) x = 0 := rfl

@[simp] theorem coe_zero : ⇑(0 : ContDiffBoundedCube d) = 0 := rfl

@[simp, grind =] theorem partialDeriv_zero_fun (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (0 : ContDiffBoundedCube d).partialDeriv α x = 0 := by
  rw [partialDeriv_def, coe_zero, cubeExtend_zero, partialDerivWithin_zero_fun]

/-- Pointwise addition on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instAdd : Add (ContDiffBoundedCube d) where
  add f g :=
    { toFun := ⇑f + ⇑g
      contDiffOn' := by
        rw [cubeExtend_add]; exact f.contDiffOn_cubeExtend.add g.contDiffOn_cubeExtend
      exists_bound' := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound_partialDeriv
        obtain ⟨Cg, hCg⟩ := g.exists_bound_partialDeriv
        refine ⟨Cf + Cg, fun α x ↦ ?_⟩
        rw [cubeExtend_add,
          partialDerivWithin_unitCubeIcc_add α f.contDiffOn_cubeExtend g.contDiffOn_cubeExtend x.2,
          ← partialDeriv_def, ← partialDeriv_def]
        exact (abs_add_le _ _).trans (add_le_add (hCf α x) (hCg α x)) }

@[simp, grind =] theorem add_apply (f g : ContDiffBoundedCube d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (f + g) x = f x + g x := rfl

@[simp] theorem coe_add (f g : ContDiffBoundedCube d) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp, grind =] theorem partialDeriv_add (f g : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) :
    (f + g).partialDeriv α x = f.partialDeriv α x + g.partialDeriv α x := by
  rw [partialDeriv_def, coe_add, cubeExtend_add,
    partialDerivWithin_unitCubeIcc_add α f.contDiffOn_cubeExtend g.contDiffOn_cubeExtend x.2,
    ← partialDeriv_def, ← partialDeriv_def]

/-- Pointwise negation on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instNeg : Neg (ContDiffBoundedCube d) where
  neg f :=
    { toFun := -⇑f
      contDiffOn' := by rw [cubeExtend_neg]; exact f.contDiffOn_cubeExtend.neg
      exists_bound' := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound_partialDeriv
        refine ⟨Cf, fun α x ↦ ?_⟩
        rw [cubeExtend_neg, partialDerivWithin_unitCubeIcc_neg α _ x.2, ← partialDeriv_def, abs_neg]
        exact hCf α x }

@[simp, grind =] theorem neg_apply (f : ContDiffBoundedCube d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (-f) x = -f x := rfl

@[simp] theorem coe_neg (f : ContDiffBoundedCube d) : ⇑(-f) = -⇑f := rfl

@[simp, grind =] theorem partialDeriv_neg (f : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (-f).partialDeriv α x = -f.partialDeriv α x := by
  rw [partialDeriv_def, coe_neg, cubeExtend_neg,
    partialDerivWithin_unitCubeIcc_neg α _ x.2, ← partialDeriv_def]

/-- Pointwise subtraction on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instSub : Sub (ContDiffBoundedCube d) where
  sub f g :=
    { toFun := ⇑f - ⇑g
      contDiffOn' := by
        rw [cubeExtend_sub]; exact f.contDiffOn_cubeExtend.sub g.contDiffOn_cubeExtend
      exists_bound' := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound_partialDeriv
        obtain ⟨Cg, hCg⟩ := g.exists_bound_partialDeriv
        refine ⟨Cf + Cg, fun α x ↦ ?_⟩
        rw [cubeExtend_sub,
          partialDerivWithin_unitCubeIcc_sub α f.contDiffOn_cubeExtend g.contDiffOn_cubeExtend x.2,
          ← partialDeriv_def, ← partialDeriv_def]
        exact (abs_sub _ _).trans (add_le_add (hCf α x) (hCg α x)) }

@[simp, grind =] theorem sub_apply (f g : ContDiffBoundedCube d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (f - g) x = f x - g x := rfl

@[simp] theorem coe_sub (f g : ContDiffBoundedCube d) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp, grind =] theorem partialDeriv_sub (f g : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) :
    (f - g).partialDeriv α x = f.partialDeriv α x - g.partialDeriv α x := by
  rw [partialDeriv_def, coe_sub, cubeExtend_sub,
    partialDerivWithin_unitCubeIcc_sub α f.contDiffOn_cubeExtend g.contDiffOn_cubeExtend x.2,
    ← partialDeriv_def, ← partialDeriv_def]

/-- Pointwise real scalar multiplication on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instSMul : SMul ℝ (ContDiffBoundedCube d) where
  smul c f :=
    { toFun := c • ⇑f
      contDiffOn' := by rw [cubeExtend_smul]; exact f.contDiffOn_cubeExtend.const_smul c
      exists_bound' := by
        obtain ⟨Cf, hCf⟩ := f.exists_bound_partialDeriv
        refine ⟨|c| * max Cf 0, fun α x ↦ ?_⟩
        rw [cubeExtend_smul, partialDerivWithin_unitCubeIcc_smul α c f.contDiffOn_cubeExtend x.2,
          ← partialDeriv_def, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hCf α x).trans (le_max_left Cf 0)) (abs_nonneg c) }

@[simp, grind =] theorem smul_apply (c : ℝ) (f : ContDiffBoundedCube d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (c • f) x = c * f x := rfl

@[simp] theorem coe_smul (c : ℝ) (f : ContDiffBoundedCube d) : ⇑(c • f) = c • ⇑f := rfl

@[simp, grind =] theorem partialDeriv_smul (c : ℝ) (f : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : (c • f).partialDeriv α x = c * f.partialDeriv α x := by
  rw [partialDeriv_def, coe_smul, cubeExtend_smul,
    partialDerivWithin_unitCubeIcc_smul α c f.contDiffOn_cubeExtend x.2, ← partialDeriv_def]

/-- Additive commutative group structure on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ContDiffBoundedCube d) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul n f := (n : ℝ) • f
  nsmul_zero f := ext fun x ↦ by change ((0 : ℕ) : ℝ) * f x = 0; simp
  nsmul_succ n f := ext fun x ↦ by
    change ((n + 1 : ℕ) : ℝ) * f x = (n : ℝ) * f x + f x; push_cast; ring
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  zsmul n f := (n : ℝ) • f
  zsmul_zero' f := ext fun x ↦ by change ((0 : ℤ) : ℝ) * f x = 0; simp
  zsmul_succ' n f := ext fun x ↦ by
    change ((Int.ofNat (n + 1) : ℤ) : ℝ) * f x = ((Int.ofNat n : ℤ) : ℝ) * f x + f x
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n f := ext fun x ↦ by
    change (Int.negSucc n : ℝ) * f x = -(((n + 1 : ℕ) : ℝ) * f x)
    rw [Int.cast_negSucc]; push_cast; ring
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)

/-- Real vector space structure on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instModule : Module ℝ (ContDiffBoundedCube d) where
  one_smul f := ext fun x ↦ one_mul (f x)
  mul_smul a b f := ext fun x ↦ mul_assoc a b (f x)
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add a f g := ext fun x ↦ mul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_mul a b (f x)
  zero_smul f := ext fun x ↦ zero_mul (f x)

end AlgebraicStructure

section NormedStructure

variable {d : ℕ}

/-- The set $\{|D^\alpha f(x)| \mid \alpha \in \mathbb{N}_0^d,\, x \in [0, 1]^d\}$ is bounded
above in $\mathbb{R}$. -/
theorem bddAbove_abs_partialDeriv_set (f : ContDiffBoundedCube d) :
    BddAbove { r : ℝ | ∃ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1),
      r = |f.partialDeriv α x| } := by
  obtain ⟨C, hC⟩ := f.exists_bound_partialDeriv
  exact ⟨C, fun _ ⟨α, x, hr⟩ ↦ hr ▸ hC α x⟩

/-- The set $\{|D^\alpha f(x)| \mid \alpha \in \mathbb{N}_0^d,\, x \in [0, 1]^d\}$ is nonempty. -/
theorem nonempty_abs_partialDeriv_set (f : ContDiffBoundedCube d) :
    { r : ℝ | ∃ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1),
      r = |f.partialDeriv α x| }.Nonempty := by
  let x₀ : Set.Icc (0 : Fin d → ℝ) 1 := ⟨0, mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  exact ⟨|f.partialDeriv 0 x₀|, 0, x₀, rfl⟩

/-- Uniform all-derivative supremum norm
$\|f\|_d = \sup \{|D^\alpha f(x)| \mid \alpha \in \mathbb{N}_0^d,\, x \in [0, 1]^d\}$ on
`PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable instance instNorm : Norm (ContDiffBoundedCube d) where
  norm f := sSup { r : ℝ | ∃ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1),
    r = |f.partialDeriv α x| }

/-- Definitional unfolding of the norm on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
theorem norm_def (f : ContDiffBoundedCube d) :
    ‖f‖ = sSup { r : ℝ | ∃ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1),
      r = |f.partialDeriv α x| } := rfl

/-- Every partial derivative $|D^\alpha f(x)|$ on $[0, 1]^d$ is bounded by $\|f\|_d$. -/
theorem abs_partialDeriv_le_norm (f : ContDiffBoundedCube d) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) :
    |f.partialDeriv α x| ≤ ‖f‖ :=
  le_csSup (bddAbove_abs_partialDeriv_set f) ⟨α, x, rfl⟩

/-- Every point evaluation $|f(x)|$ on $[0, 1]^d$ is bounded by $\|f\|_d$. -/
theorem abs_apply_le_norm (f : ContDiffBoundedCube d) (x : Set.Icc (0 : Fin d → ℝ) 1) :
    |f x| ≤ ‖f‖ := by
  simpa only [partialDeriv_zero] using f.abs_partialDeriv_le_norm 0 x

/-- Supremum characterization of upper bounds on $\|f\|_d$. -/
theorem norm_le_iff {f : ContDiffBoundedCube d} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1), |f.partialDeriv α x| ≤ C := by
  rw [norm_def, csSup_le_iff (bddAbove_abs_partialDeriv_set f) (nonempty_abs_partialDeriv_set f)]
  exact ⟨fun h α x ↦ h _ ⟨α, x, rfl⟩, fun h _ ⟨α, x, hr⟩ ↦ hr ▸ h α x⟩

private lemma norm_nonneg' (f : ContDiffBoundedCube d) : 0 ≤ ‖f‖ := by
  let x₀ : Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨0, mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  exact (abs_nonneg (f x₀)).trans (f.abs_apply_le_norm x₀)

private lemma norm_zero' : ‖(0 : ContDiffBoundedCube d)‖ = 0 :=
  le_antisymm (norm_le_iff.mpr fun α x ↦ by simp) (norm_nonneg' 0)

private lemma norm_neg' (f : ContDiffBoundedCube d) : ‖-f‖ = ‖f‖ :=
  le_antisymm
    (norm_le_iff.mpr fun α x ↦ by
      rw [partialDeriv_neg, abs_neg]
      exact f.abs_partialDeriv_le_norm α x)
    (norm_le_iff.mpr fun α x ↦ by
      simpa [partialDeriv_neg] using (-f).abs_partialDeriv_le_norm α x)

private lemma norm_add_le' (f g : ContDiffBoundedCube d) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  norm_le_iff.mpr fun α x ↦ by
    rw [partialDeriv_add]
    exact (abs_add_le _ _).trans
      (add_le_add (f.abs_partialDeriv_le_norm α x) (g.abs_partialDeriv_le_norm α x))

/-- `PaperLib.Quadrature.ContDiffBoundedCube d` is a normed additive commutative group. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ContDiffBoundedCube d) where
  dist f g := ‖f - g‖
  dist_self f := by rw [sub_self, norm_zero']
  dist_comm f g := by rw [← neg_sub, norm_neg']
  dist_triangle f g h := by
    rw [show f - h = (f - g) + (g - h) by abel]
    exact norm_add_le' (f - g) (g - h)
  edist_dist f g := by simp only [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg' (f - g))]
  eq_of_dist_eq_zero {f g} h := by
    refine sub_eq_zero.mp (ext fun x ↦ ?_)
    exact abs_nonpos_iff.mp (((f - g).abs_apply_le_norm x).trans h.le)
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    rw [show -f + g = -(f - g) by abel, norm_neg']

/-- `PaperLib.Quadrature.ContDiffBoundedCube d` is a normed real vector space. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ContDiffBoundedCube d) where
  norm_smul_le c f := norm_le_iff.mpr fun α x ↦ by
    rw [partialDeriv_smul, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (f.abs_partialDeriv_le_norm α x) (abs_nonneg c)

/-- Characterization of the closed ball of radius $R$ centered at $0$ in
`PaperLib.Quadrature.ContDiffBoundedCube d` in terms of uniform bounds on all multi-index partial
derivatives. -/
theorem mem_closedBall_zero_iff {f : ContDiffBoundedCube d} {R : ℝ} :
    f ∈ Metric.closedBall (0 : ContDiffBoundedCube d) R ↔
      ∀ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1), |f.partialDeriv α x| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_le_iff]

/-- Characterization of the closed unit ball $B_d = \{f \in F_d \mid \|f\|_d \le 1\}$ in
`PaperLib.Quadrature.ContDiffBoundedCube d`. -/
@[grind =]
theorem mem_closedBall_zero_one_iff {f : ContDiffBoundedCube d} :
    f ∈ Metric.closedBall (0 : ContDiffBoundedCube d) 1 ↔
      ∀ (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1), |f.partialDeriv α x| ≤ 1 :=
  mem_closedBall_zero_iff

end NormedStructure

section ConstructorsAndMVT

variable {d : ℕ}

/-- Construct an element of `PaperLib.Quadrature.ContDiffBoundedCube d` from an ambient function
`F : (Fin d → ℝ) → ℝ` that is $C^\infty$ within $[0, 1]^d$ with uniformly bounded
`PaperLib.Quadrature.partialDerivWithin` on $[0, 1]^d$. -/
noncomputable def ofContDiffOn (F : (Fin d → ℝ) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Set.Icc (0 : Fin d → ℝ) 1))
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d), ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |partialDerivWithin α F (Set.Icc (0 : Fin d → ℝ) 1) x| ≤ C) :
    ContDiffBoundedCube d where
  toFun := (Set.Icc (0 : Fin d → ℝ) 1).domRestrict F
  contDiffOn' := hF.congr (eqOn_cubeExtend_domRestrict F)
  exists_bound' :=
    let ⟨C, hC⟩ := hbdd
    ⟨C, fun α x ↦ by
      rw [partialDerivWithin_congr (eqOn_cubeExtend_domRestrict F) x.2]; exact hC α x.1 x.2⟩

@[simp, grind =] theorem ofContDiffOn_apply (F : (Fin d → ℝ) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Set.Icc (0 : Fin d → ℝ) 1))
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d), ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |partialDerivWithin α F (Set.Icc (0 : Fin d → ℝ) 1) x| ≤ C)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : ofContDiffOn F hF hbdd x = F x.1 := by rfl

@[simp, grind =] theorem partialDeriv_ofContDiffOn (F : (Fin d → ℝ) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Set.Icc (0 : Fin d → ℝ) 1))
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d), ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |partialDerivWithin α F (Set.Icc (0 : Fin d → ℝ) 1) x| ≤ C)
    (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1) :
    (ofContDiffOn F hF hbdd).partialDeriv α x =
      partialDerivWithin α F (Set.Icc (0 : Fin d → ℝ) 1) x.1 :=
  partialDerivWithin_congr (eqOn_cubeExtend_domRestrict F) x.2

/-- Construct an element of `PaperLib.Quadrature.ContDiffBoundedCube d` from a globally $C^\infty$
function `F : (Fin d → ℝ) → ℝ` whose multi-index derivatives `partialDerivVec ℝ α F` are uniformly
bounded on $[0, 1]^d$. -/
noncomputable def ofContDiff (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d), ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |partialDerivVec ℝ α F x| ≤ C) : ContDiffBoundedCube d :=
  ofContDiffOn F hF.contDiffOn <|
    let ⟨C, hC⟩ := hbdd
    ⟨C, fun α x hx ↦ by
      rw [partialDerivWithin_eq_partialDerivVec (uniqueDiffOn_unitCubeIcc d)
        (hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
      exact hC α x hx⟩

@[simp, grind =] theorem ofContDiff_apply (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d), ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |partialDerivVec ℝ α F x| ≤ C)
    (x : Set.Icc (0 : Fin d → ℝ) 1) : ofContDiff F hF hbdd x = F x.1 := by rfl

@[simp, grind =] theorem partialDeriv_ofContDiff (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d), ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |partialDerivVec ℝ α F x| ≤ C)
    (α : MultiIndex d) (x : Set.Icc (0 : Fin d → ℝ) 1) :
    (ofContDiff F hF hbdd).partialDeriv α x = partialDerivVec ℝ α F x.1 := by
  rw [ofContDiff, partialDeriv_ofContDiffOn,
    partialDerivWithin_eq_partialDerivVec (uniqueDiffOn_unitCubeIcc d)
      (hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) x.2]

/-- Constant function $x \mapsto c$ as an element of
`PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable def const (d : ℕ) (c : ℝ) : ContDiffBoundedCube d :=
  ofContDiffOn (fun _ : Fin d → ℝ ↦ c) contDiffOn_const
    ⟨|c|, fun α _ _ ↦ by
      rw [partialDerivWithin_const]; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg c⟩

@[simp, grind =] theorem const_apply (d : ℕ) (c : ℝ) (x : Set.Icc (0 : Fin d → ℝ) 1) :
    const d c x = c := by rfl

@[simp, grind =] theorem partialDeriv_const (d : ℕ) (c : ℝ) (α : MultiIndex d)
    (x : Set.Icc (0 : Fin d → ℝ) 1) :
    (const d c).partialDeriv α x = if α = 0 then c else 0 := by
  rw [const, partialDeriv_ofContDiffOn, partialDerivWithin_const]

/-- The norm of the constant function `PaperLib.Quadrature.ContDiffBoundedCube.const d c` in
`PaperLib.Quadrature.ContDiffBoundedCube d` equals $|c|$. -/
@[simp, grind =] theorem norm_const (d : ℕ) (c : ℝ) : ‖const d c‖ = |c| := by
  refine le_antisymm (norm_le_iff.mpr fun α x ↦ ?_) ?_
  · rw [partialDeriv_const]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg c
  · let x₀ : Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨0, mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    simpa [const_apply] using (const d c).abs_apply_le_norm x₀

/-- The constant function $1$ lies in the closed unit ball of
`PaperLib.Quadrature.ContDiffBoundedCube d`. -/
theorem const_one_mem_closedBall (d : ℕ) :
    const d 1 ∈ Metric.closedBall (0 : ContDiffBoundedCube d) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_const]; norm_num

/-- First-order directional derivative identification: for $f \in F_d$ and $z \in [0, 1]^d$,
evaluating `fderivWithin ℝ (cubeExtend f) (Set.Icc 0 1) z` at $e_i$ equals
`f.partialDeriv (Pi.single i 1) ⟨z, hz⟩`. -/
private lemma partialDeriv_single_eq_fderivWithin (f : ContDiffBoundedCube d) (i : Fin d)
    {z : Fin d → ℝ} (hz : z ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    f.partialDeriv (Pi.single i 1) ⟨z, hz⟩ =
      fderivWithin ℝ (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) z (Pi.single i 1) := by
  let α : MultiIndex d := Pi.single i 1
  have hdeg : α.degree = 1 := MultiIndex.degree_single i 1
  have hcoord : ∀ k : Fin α.degree, α.coordFun k = i :=
    coordFun_eq_of_eq_zero_off (fun j hji ↦ Pi.single_eq_of_ne hji 1)
  have hcast : ∀ (m : ℕ), m = 1 → ∀ (w : Fin m → Fin d → ℝ),
      (∀ k, w k = Pi.single i 1) →
      iteratedFDerivWithin ℝ m (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) z w =
        fderivWithin ℝ (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) z (Pi.single i 1) := by
    rintro _ rfl w hw
    rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_unitCubeIcc d z hz), hw 0]
  rw [partialDeriv_def, partialDerivWithin_def]
  exact hcast α.degree hdeg _ fun k ↦ by rw [hcoord k]

/-- **Convex Mean Value Theorem Lipschitz estimate on $[0, 1]^d$.** For every
`f : PaperLib.Quadrature.ContDiffBoundedCube d` and $x, y \in [0, 1]^d$,
$|f(x) - f(y)| \le d \cdot \|f\|_d \cdot \|x - y\|_\infty$. -/
theorem abs_sub_apply_le (f : ContDiffBoundedCube d)
    (x y : Set.Icc (0 : Fin d → ℝ) 1) :
    |f x - f y| ≤ (d : ℝ) * ‖f‖ * ‖x.1 - y.1‖ := by
  let s : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1
  have hdiff : DifferentiableOn ℝ (cubeExtend f) s :=
    (f.contDiffOn_cubeExtend.of_le (WithTop.coe_le_coe.mpr le_top)).differentiableOn_one
  have hbound : ∀ z ∈ s, ‖fderivWithin ℝ (cubeExtend f) s z‖ ≤ (d : ℝ) * ‖f‖ := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg f)) fun v ↦ ?_
    have hv_sum : v = ∑ i : Fin d, v i • Pi.single (M := fun _ : Fin d ↦ ℝ) i 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    let L := fderivWithin ℝ (cubeExtend f) s z
    have hLv : L v = ∑ i : Fin d, v i * L (Pi.single i 1) := by
      conv_lhs => rw [hv_sum]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hLv]
    calc |∑ i : Fin d, v i * L (Pi.single i 1)|
        ≤ ∑ i : Fin d, |v i * L (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |v i| * |L (Pi.single i 1)| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ _i : Fin d, ‖v‖ * ‖f‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg v)
          · simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
          · rw [← partialDeriv_single_eq_fderivWithin f i hz]
            exact f.abs_partialDeriv_le_norm (Pi.single i 1) ⟨z, hz⟩
      _ = (d : ℝ) * ‖f‖ * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmvt := (convex_unitCubeIcc d).norm_image_sub_le_of_norm_fderivWithin_le
    hdiff hbound y.2 x.2
  simpa only [cubeExtend_coe, Real.norm_eq_abs] using hmvt

/-- Every `f : PaperLib.Quadrature.ContDiffBoundedCube d` has `cubeExtend f` Lebesgue integrable on
$[0, 1]^d$. -/
theorem integrableOn_cubeExtend (f : ContDiffBoundedCube d) :
    IntegrableOn (cubeExtend f) (Set.Icc (0 : Fin d → ℝ) 1) volume :=
  f.continuousOn_cubeExtend.integrableOn_compact (isCompact_unitCubeIcc d)

end ConstructorsAndMVT

end ContDiffBoundedCube

section UnboundedDerivativeWitness

private lemma iteratedDeriv_exp_two_mul :
    ∀ (n : ℕ) (t : ℝ),
      iteratedDeriv n (fun u : ℝ ↦ Real.exp (2 * u)) t = (2 : ℝ) ^ n * Real.exp (2 * t)
  | 0, t => by simp
  | n + 1, t => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun u : ℝ ↦ Real.exp (2 * u)) =
        fun u : ℝ ↦ (2 : ℝ) ^ n * Real.exp (2 * u) :=
      funext (iteratedDeriv_exp_two_mul n)
    rw [heq]
    have hderiv : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) ^ n * Real.exp (2 * u))
        ((2 : ℝ) ^ n * (Real.exp (2 * t) * 2)) t := by
      have hinner : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact (hinner.exp).const_mul ((2 : ℝ) ^ n)
    rw [hderiv.deriv]
    ring

/-- Smoothness witness: the function $x \mapsto e^{2 x_0}$ on $\mathbb{R}^1$ is globally $C^\infty$,
yet does not belong to `PaperLib.Quadrature.ContDiffBoundedCube 1` because its partial derivatives
grow as $2^n$. -/
theorem contDiff_exp_two_mul_coord :
    ContDiff ℝ ∞ (fun x : Fin 1 → ℝ ↦ Real.exp (2 * x 0)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))

/-- Separation witness showing that $C^\infty([0, 1])$ is strictly larger than
`PaperLib.Quadrature.ContDiffBoundedCube 1`: the smooth function $y \mapsto e^{2 y_0}$ has no
uniform bound across all multi-index partial derivatives on $[0, 1]^1$. -/
theorem not_exists_bound_partialDerivWithin_exp_two_mul_coord :
    ¬ ∃ C : ℝ, ∀ α : MultiIndex 1, ∀ x ∈ Set.Icc (0 : Fin 1 → ℝ) 1,
      |partialDerivWithin α (fun y : Fin 1 → ℝ ↦ Real.exp (2 * y 0)) (Set.Icc 0 1) x| ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hx0 : (0 : Fin 1 → ℝ) ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
    mem_unitCubeIcc_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hval : partialDerivWithin (Pi.single 0 n) (fun y : Fin 1 → ℝ ↦ Real.exp (2 * y 0))
      (Set.Icc 0 1) 0 = (2 : ℝ) ^ n := by
    have hh : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (2 * u)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    rw [partialDerivWithin_unitCubeIcc_comp_coord_of_eq_single hh 0 (Pi.single 0 n)
      (fun j hj ↦ absurd (Subsingleton.elim j 0) hj) hx0]
    simp [iteratedDeriv_exp_two_mul]
  have hle := hC (Pi.single 0 n) 0 hx0
  rw [hval, abs_of_nonneg (by positivity)] at hle
  have hlt_pow : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast n.lt_two_pow_self
  linarith

end UnboundedDerivativeWitness

/-! ### Section 4: Continuous Linear Lebesgue Integration Functional -/

section CubeIntegralCLM

private lemma abs_setIntegral_cubeExtend_le (d : ℕ) (f : ContDiffBoundedCube d) :
    |∫ t in Set.Icc (0 : Fin d → ℝ) 1, ContDiffBoundedCube.cubeExtend f t| ≤ ‖f‖ := by
  have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := ContDiffBoundedCube.cubeExtend f) (s := Set.Icc (0 : Fin d → ℝ) 1) (C := ‖f‖)
    (isCompact_unitCubeIcc d).measure_lt_top fun t ht ↦ by
      rw [Real.norm_eq_abs, ContDiffBoundedCube.cubeExtend_of_mem _ ht]
      exact f.abs_apply_le_norm ⟨t, ht⟩
  simpa [Real.norm_eq_abs, volume_real_unitCubeIcc] using hbound

/-- Continuous linear Lebesgue integration functional
$I_d(f) = \int_{[0, 1]^d} f(t)\,dt$ on `PaperLib.Quadrature.ContDiffBoundedCube d`. -/
noncomputable def cubeIntegralCLM (d : ℕ) : ContDiffBoundedCube d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in Set.Icc (0 : Fin d → ℝ) 1, ContDiffBoundedCube.cubeExtend f t
      map_add' := fun f g ↦ by
        rw [ContDiffBoundedCube.coe_add, ContDiffBoundedCube.cubeExtend_add]
        exact MeasureTheory.integral_add f.integrableOn_cubeExtend g.integrableOn_cubeExtend
      map_smul' := fun c f ↦ by
        rw [ContDiffBoundedCube.coe_smul, ContDiffBoundedCube.cubeExtend_smul]
        simp only [Pi.smul_apply, MeasureTheory.integral_smul, RingHom.id_apply] }
    1 fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul] using
        abs_setIntegral_cubeExtend_le d f

/-- Evaluation of `PaperLib.Quadrature.cubeIntegralCLM d` as a set integral over $[0, 1]^d$. -/
theorem cubeIntegralCLM_apply (d : ℕ) (f : ContDiffBoundedCube d) :
    cubeIntegralCLM d f =
      ∫ t in Set.Icc (0 : Fin d → ℝ) 1, ContDiffBoundedCube.cubeExtend f t := by rfl

/-- Evaluating `PaperLib.Quadrature.cubeIntegralCLM d` on
`PaperLib.Quadrature.ContDiffBoundedCube.ofContDiff F hF hbdd` agrees with the set integral
$\int_{[0, 1]^d} F(t)\,dt$. -/
@[simp, grind =]
theorem cubeIntegralCLM_ofContDiff {d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (hbdd : ∃ C : ℝ, ∀ (α : MultiIndex d) (x : Fin d → ℝ),
      x ∈ Set.Icc (0 : Fin d → ℝ) 1 → |partialDerivVec ℝ α F x| ≤ C) :
    cubeIntegralCLM d (ContDiffBoundedCube.ofContDiff F hF hbdd) =
      ∫ t in Set.Icc (0 : Fin d → ℝ) 1, F t := by
  rw [cubeIntegralCLM_apply]
  exact MeasureTheory.setIntegral_congr_fun (isCompact_unitCubeIcc d).measurableSet
    fun t ht ↦ ContDiffBoundedCube.cubeExtend_of_mem _ ht

/-- Integrating the constant function `PaperLib.Quadrature.ContDiffBoundedCube.const d c` over
$[0, 1]^d$ yields $c$. -/
@[simp, grind =]
theorem cubeIntegralCLM_const (d : ℕ) (c : ℝ) :
    cubeIntegralCLM d (ContDiffBoundedCube.const d c) = c := by
  rw [cubeIntegralCLM_apply]
  have hcongr : ∫ t in Set.Icc (0 : Fin d → ℝ) 1,
      ContDiffBoundedCube.cubeExtend (ContDiffBoundedCube.const d c) t =
      ∫ _t in Set.Icc (0 : Fin d → ℝ) 1, c :=
    MeasureTheory.setIntegral_congr_fun (isCompact_unitCubeIcc d).measurableSet
      fun t ht ↦ ContDiffBoundedCube.cubeExtend_of_mem _ ht
  rw [hcongr, MeasureTheory.setIntegral_const, volume_real_unitCubeIcc, one_smul]

/-- Pointwise bound $|I_d(f)| \le \|f\|_d$ on the unit-cube Lebesgue integral. -/
theorem abs_cubeIntegralCLM_le_norm {d : ℕ} (f : ContDiffBoundedCube d) :
    |cubeIntegralCLM d f| ≤ ‖f‖ :=
  abs_setIntegral_cubeExtend_le d f

/-- The operator norm of the unit-cube Lebesgue integration functional
`PaperLib.Quadrature.cubeIntegralCLM d` equals $1$ in every dimension $d \ge 0$. -/
@[simp]
theorem norm_cubeIntegralCLM (d : ℕ) : ‖cubeIntegralCLM d‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa only [Real.norm_eq_abs, one_mul] using abs_cubeIntegralCLM_le_norm f
  · have hle := (cubeIntegralCLM d).le_opNorm (ContDiffBoundedCube.const d 1)
    simpa [cubeIntegralCLM_const, ContDiffBoundedCube.norm_const] using hle

end CubeIntegralCLM

end PaperLib.Quadrature
