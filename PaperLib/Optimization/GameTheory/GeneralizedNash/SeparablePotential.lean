module

public import PaperLib.Optimization.GameTheory.GeneralizedNash.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Separable Generalized Potential Games and Variational GNEs

Variational inequality theory of separable generalized potential games with coupled feasible sets
$Z \subseteq \mathrm{PiLp}\ 2\ E$ over $\ell^2$ direct sums of real inner product strategy spaces,
built directly on `PaperLib.GameTheory.IsRosenGenNashEquilibrium` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Separable potential and exact deviation identity**: `PaperLib.GameTheory.separablePotential`
   (`∑ i, J₀ i (z i)`) satisfies the exact potential identity `J₀ i y - J₀ i (z i) =
   separablePotential J₀ (playerUpdate z i y) - separablePotential J₀ z`, showing that every
   constrained minimizer of `separablePotential J₀` on `Z` is a Rosen generalized Nash equilibrium
   (`PaperLib.GameTheory.isRosenGenNashEquilibrium_of_isMinOn_separablePotential`) without requiring
   convexity or differentiability.
2. **Gradient, convexity, and strong monotonicity**: `PaperLib.GameTheory.separableGrad J₀` is the
   Riesz gradient of `separablePotential J₀` (`hasGradientAt_separablePotential`,
   `gradient_separablePotential`), preserves convexity (`convexOn_separablePotential`) and strong
   convexity (`strongConvexOn_separablePotential`, `exists_pos_strongConvexOn_separablePotential`),
   and induces strong monotonicity (`isStronglyMonotoneOperatorOn_separableGrad`).
3. **Variational GNE equivalence and unique existence**: on a convex set `Z`, solutions to
   `VI(Z, separableGrad J₀)` (`GameTheory.IsVariationalInequalitySol`) coincide with constrained
   minimizers of `separablePotential J₀` (`isVariationalInequalitySol_separableGrad_iff_isMinOn`),
   hence every vGNE is a Rosen GNE
   (`PaperLib.GameTheory.IsVariationalInequalitySol.isRosenGenNashEquilibrium_of_convexOn`), with
   unique vGNE and potential-minimizer existence in finite dimensions under `C¹` regularity and
   coordinatewise strong convexity (`existsUnique_isVariationalInequalitySol_separableGrad`,
   `existsUnique_isMinOn_separablePotential`).
4. **Coupled-constraint separation witness**: on
   $Z = \{z \in \mathbb{R}^2 : z_0, z_1 \in [0, 2],\ z_0 + z_1 \le 3\}$ with quadratic costs
   $J_i(x) = (x - 2)^2$, `(3 / 2, 3 / 2)` is the unique vGNE and potential minimizer, whereas
   `(1, 2)` is a Rosen GNE that fails both `VI(Z, separableGrad)` and potential optimality.

## Main definitions

- `PaperLib.GameTheory.separablePotential`: exact potential `∑ i, J₀ i (z i)` for separable
  coordinate costs `J₀`.
- `PaperLib.GameTheory.separableGrad`: coordinatewise Riesz gradient operator on `PiLp 2 E`.
- `PaperLib.GameTheory.coupledConstraintSet`, `PaperLib.GameTheory.coupledQuadCost`: coupled
  two-player feasible set and quadratic cost witness separating Rosen GNEs from vGNEs.

## Main results

- `PaperLib.GameTheory.separable_potential_deviation_eq`,
  `PaperLib.GameTheory.isRosenGenNashEquilibrium_of_isMinOn_separablePotential`: exact deviation
  identity and potential-minimizer-to-Rosen-GNE implication.
- `PaperLib.GameTheory.convexOn_separablePotential`,
  `PaperLib.GameTheory.strongConvexOn_separablePotential`,
  `PaperLib.GameTheory.exists_pos_strongConvexOn_separablePotential`,
  `PaperLib.GameTheory.contDiff_separablePotential`: convexity, strong convexity, and smoothness
  permanence.
- `PaperLib.GameTheory.continuous_separableGrad`,
  `PaperLib.GameTheory.hasGradientAt_separablePotential`,
  `PaperLib.GameTheory.gradient_separablePotential`,
  `PaperLib.GameTheory.isStronglyMonotoneOperatorOn_separableGrad`: gradient identification and
  strong monotonicity.
- `PaperLib.GameTheory.isVariationalInequalitySol_separableGrad_iff_isMinOn`,
  `PaperLib.GameTheory.IsVariationalInequalitySol.isRosenGenNashEquilibrium_of_convexOn`,
  `PaperLib.GameTheory.existsUnique_isVariationalInequalitySol_separableGrad`,
  `PaperLib.GameTheory.existsUnique_isMinOn_separablePotential`: vGNE-minimizer equivalence, vGNE
  implies Rosen GNE, and unique finite-dimensional existence.
- `PaperLib.GameTheory.isVariationalInequalitySol_coupledConstraintSet_iff`,
  `PaperLib.GameTheory.existsUnique_isVariationalInequalitySol_coupledConstraintSet`,
  `PaperLib.GameTheory.isMinOn_coupledConstraintSet_separablePotential`,
  `PaperLib.GameTheory.isRosenGenNashEquilibrium_coupledConstraintSet_vgne`,
  `PaperLib.GameTheory.isRosenGenNashEquilibrium_coupledConstraintSet_one_two`,
  `PaperLib.GameTheory.not_isVariationalInequalitySol_coupledConstraintSet_one_two`,
  `PaperLib.GameTheory.not_isMinOn_coupledConstraintSet_one_two`,
  `PaperLib.GameTheory.not_isRosenGenNashEquilibrium_coupledConstraintSet_zero`: explicit separation
  between Rosen GNEs, variational GNEs, and potential minimizers.

## References

- J. B. Rosen, *Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*,
  Econometrica 33 (1965), 520–534, doi:10.2307/1911749.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, doi:10.1007/b97544.
- F. Facchinei and C. Kanzow, *Generalized Nash equilibrium problems*,
  4OR 5 (2007), 173–210, doi:10.1007/s10288-007-0054-4.
- F. Facchinei and C. Kanzow, *Generalized Nash Equilibrium Problems*,
  Annals of Operations Research 175 (2009), 177–211, doi:10.1007/s10479-009-0653-x.
-/

public section

namespace PaperLib.GameTheory

open _root_.GameTheory

/-! ### Separable Generalized Potential Games and Variational GNEs -/

section SeparablePotentialBase

variable {ι : Type*} {E : ι → Type*} [Fintype ι]

/-- Exact potential `∑ i, J₀ i (z i)` for a separable generalized Nash game with coordinate cost
functions `J₀ : ∀ i, E i → ℝ`. -/
def separablePotential (J₀ : ∀ i, E i → ℝ) (z : PiLp 2 E) : ℝ :=
  ∑ i, J₀ i (z i)

/-- Definitional equality for `PaperLib.GameTheory.separablePotential`. -/
theorem separablePotential_def (J₀ : ∀ i, E i → ℝ) (z : PiLp 2 E) :
    separablePotential J₀ z = ∑ i, J₀ i (z i) := by rfl

/-- Evaluation of `PaperLib.GameTheory.separablePotential`. -/
@[grind =]
theorem separablePotential_apply {J₀ : ∀ i, E i → ℝ} {z : PiLp 2 E} :
    separablePotential J₀ z = ∑ i, J₀ i (z i) := by rfl

/-- Unilateral cost difference equals the change in `PaperLib.GameTheory.separablePotential`. -/
theorem separable_potential_deviation_eq [DecidableEq ι] (J₀ : ∀ i, E i → ℝ) (z : PiLp 2 E)
    (i : ι) (y : E i) :
    J₀ i y - J₀ i (z i) =
      separablePotential J₀ (playerUpdate z i y) - separablePotential J₀ z := by
  have hsum_upd :
      ∑ j, J₀ j (playerUpdate z i y j) = J₀ i y + ∑ j ∈ Finset.univ.erase i, J₀ j (z j) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ J₀ j (playerUpdate z i y j))
      (Finset.mem_univ i), playerUpdate_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [playerUpdate_of_ne _ (Finset.ne_of_mem_erase hj)]
  have hsum_z : ∑ j, J₀ j (z j) = J₀ i (z i) + ∑ j ∈ Finset.univ.erase i, J₀ j (z j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ J₀ j (z j)) (Finset.mem_univ i)).symm
  simp only [separablePotential_apply, hsum_upd, hsum_z]
  ring

/-- Any constrained minimizer of `separablePotential J₀` on `Z` is a Rosen generalized Nash
equilibrium for `fun i w ↦ J₀ i (w i)` (without requiring convexity or smoothness). -/
theorem isRosenGenNashEquilibrium_of_isMinOn_separablePotential [DecidableEq ι]
    {Z : Set (PiLp 2 E)} {J₀ : ∀ i, E i → ℝ} {z : PiLp 2 E} (hz : z ∈ Z)
    (hmin : IsMinOn (separablePotential J₀) Z z) :
    IsRosenGenNashEquilibrium Z (fun i w ↦ J₀ i (w i)) z := by
  rw [isRosenGenNashEquilibrium_iff]
  refine ⟨hz, fun i y hy ↦ ?_⟩
  have hpot : separablePotential J₀ z ≤ separablePotential J₀ (playerUpdate z i y) :=
    hmin (mem_rosenSlice_iff.mp hy)
  have hdev := separable_potential_deviation_eq J₀ z i y
  rw [playerUpdate_self]
  linarith

end SeparablePotentialBase

section SeparablePotentialModule

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, AddCommGroup (E i)]
  [∀ i, Module ℝ (E i)]

/-- On any convex set `Z`, a sum of convex coordinate cost functions is convex on `Z`. -/
theorem convexOn_separablePotential {Z : Set (PiLp 2 E)} {J₀ : ∀ i, E i → ℝ} (hZ : Convex ℝ Z)
    (hJ : ∀ i, ConvexOn ℝ Set.univ (J₀ i)) : ConvexOn ℝ Z (separablePotential J₀) := by
  refine ⟨hZ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change ∑ i, J₀ i (a • x i + b • y i) ≤
    a • (∑ i, J₀ i (x i)) + b • (∑ i, J₀ i (y i))
  simp only [smul_eq_mul]
  calc ∑ i, J₀ i (a • x i + b • y i)
      ≤ ∑ i, (a * J₀ i (x i) + b * J₀ i (y i)) :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa only [smul_eq_mul] using (hJ i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i))
            ha hb hab
    _ = a * ∑ i, J₀ i (x i) + b * ∑ i, J₀ i (y i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end SeparablePotentialModule

section SeparablePotentialConvex

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

/-- If every coordinate cost `J₀ i` is `μ i`-strongly convex on `Set.univ` with uniform lower
bound `μ_min ≤ μ i`, then `separablePotential J₀` is `μ_min`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_separablePotential {μ : ι → ℝ} {μ_min : ℝ} {J₀ : ∀ i, E i → ℝ}
    (hJ : ∀ i, StrongConvexOn Set.univ (μ i) (J₀ i)) (hμ : ∀ i, μ_min ≤ μ i) :
    StrongConvexOn Set.univ μ_min (separablePotential J₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [separablePotential_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ i, J₀ i (a • x i + b • y i) ≤
      a * J₀ i (x i) + b * J₀ i (y i) - a * b * (μ_min / 2 * ‖x i - y i‖ ^ 2) := fun i ↦ by
    have hsc := (hJ i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
    simp only [smul_eq_mul] at hsc
    have hle : a * b * (μ_min / 2 * ‖x i - y i‖ ^ 2) ≤
        a * b * (μ i / 2 * ‖x i - y i‖ ^ 2) := by
      gcongr
      exact hμ i
    linarith
  calc ∑ i, J₀ i (a • x i + b • y i)
      ≤ ∑ i, (a * J₀ i (x i) + b * J₀ i (y i) - a * b * (μ_min / 2 * ‖x i - y i‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = a * ∑ i, J₀ i (x i) + b * ∑ i, J₀ i (y i) -
          a * b * (μ_min / 2 * ‖x - y‖ ^ 2) := by
        have hcoef : ∀ i, a * b * (μ_min / 2 * ‖x i - y i‖ ^ 2) =
            (a * b * (μ_min / 2)) * ‖x i - y i‖ ^ 2 := fun _ ↦ by ring
        simp_rw [hcoef]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
        simp only [PiLp.sub_apply]
        ring

/-- Existence of a positive strong convexity modulus for `separablePotential J₀` when each
coordinate cost `J₀ i` is strongly convex with some positive modulus (valid even if `ι` is
empty). -/
theorem exists_pos_strongConvexOn_separablePotential {J₀ : ∀ i, E i → ℝ}
    (hstrong : ∀ i, ∃ μ > 0, StrongConvexOn Set.univ μ (J₀ i)) :
    ∃ μ_min > 0, StrongConvexOn Set.univ μ_min (separablePotential J₀) := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, one_pos, strongConvexOn_separablePotential (μ := fun _ ↦ 1) ?_ fun _ ↦ le_rfl⟩
    intro i
    exact (IsEmpty.false i).elim
  · let μ : ι → ℝ := fun i ↦ (hstrong i).choose
    have hμ_pos : ∀ i, 0 < μ i := fun i ↦ (hstrong i).choose_spec.1
    have hμ_sc : ∀ i, StrongConvexOn Set.univ (μ i) (J₀ i) := fun i ↦
      (hstrong i).choose_spec.2
    refine ⟨Finset.univ.inf' Finset.univ_nonempty μ, ?_,
      strongConvexOn_separablePotential hμ_sc fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)⟩
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ_pos i

/-- Smoothness (`ContDiff ℝ n`) of `separablePotential J₀` on `PiLp 2 E` from coordinatewise
`ContDiff ℝ n`. -/
theorem contDiff_separablePotential {n : WithTop ℕ∞} {J₀ : ∀ i, E i → ℝ}
    (hJ : ∀ i, ContDiff ℝ n (J₀ i)) : ContDiff ℝ n (separablePotential J₀) := by
  change ContDiff ℝ n (fun z : PiLp 2 E ↦ ∑ i, J₀ i (z i))
  exact ContDiff.sum fun i _ ↦ (hJ i).comp (contDiff_piLp_apply 2)

end SeparablePotentialConvex

section SeparableGradient

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Coordinatewise Riesz gradient operator `z ↦ WithLp.toLp 2 (fun i ↦ gradient (J₀ i) (z i))`
associated with separable coordinate costs `J₀`. -/
noncomputable def separableGrad (J₀ : ∀ i, E i → ℝ) (z : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦ gradient (J₀ i) (z i))

/-- Definitional equality for `PaperLib.GameTheory.separableGrad`. -/
theorem separableGrad_def (J₀ : ∀ i, E i → ℝ) (z : PiLp 2 E) :
    separableGrad J₀ z = WithLp.toLp 2 (fun i ↦ gradient (J₀ i) (z i)) := by rfl

/-- Coordinatewise evaluation of `PaperLib.GameTheory.separableGrad`. -/
@[simp, grind =]
theorem separableGrad_apply (J₀ : ∀ i, E i → ℝ) (z : PiLp 2 E) (i : ι) :
    separableGrad J₀ z i = gradient (J₀ i) (z i) := by rfl

/-- Continuity of `PaperLib.GameTheory.separableGrad J₀` when every coordinate cost `J₀ i` is
`C¹`. -/
theorem continuous_separableGrad {J₀ : ∀ i, E i → ℝ} (hJ : ∀ i, ContDiff ℝ 1 (J₀ i)) :
    Continuous (separableGrad J₀) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun i ↦ ?_)
  exact ((hJ i).continuous_gradient one_ne_zero).comp (PiLp.continuous_apply 2 E i)

section SeparableGradientFintype

variable [Fintype ι]

/-- At any profile `z` where each `J₀ i` is differentiable at `z i`, `separableGrad J₀ z` is the
Riesz gradient of `separablePotential J₀` at `z`. -/
theorem hasGradientAt_separablePotential {J₀ : ∀ i, E i → ℝ} {z : PiLp 2 E}
    (hdiff : ∀ i, DifferentiableAt ℝ (J₀ i) (z i)) :
    HasGradientAt (separablePotential J₀) (separableGrad J₀ z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i, HasFDerivAt (fun w : PiLp 2 E ↦ J₀ i (w i))
      ((InnerProductSpace.toDual ℝ (E i) (gradient (J₀ i) (z i))).comp
        (PiLp.proj 2 E i)) z :=
    fun i ↦ (hdiff i).hasGradientAt.hasFDerivAt.comp z (PiLp.hasFDerivAt_apply 2 z i)
  have hsum : HasFDerivAt (separablePotential J₀)
      (∑ i, (InnerProductSpace.toDual ℝ (E i) (gradient (J₀ i) (z i))).comp
        (PiLp.proj 2 E i)) z := by
    have hs : HasFDerivAt (∑ i ∈ (Finset.univ : Finset ι), fun w : PiLp 2 E ↦ J₀ i (w i))
        (∑ i ∈ (Finset.univ : Finset ι),
          (InnerProductSpace.toDual ℝ (E i) (gradient (J₀ i) (z i))).comp
            (PiLp.proj 2 E i)) z :=
      HasFDerivAt.sum fun i _ ↦ hterm i
    have hfun : (∑ i ∈ (Finset.univ : Finset ι), fun w : PiLp 2 E ↦ J₀ i (w i)) =
        separablePotential J₀ := by
      ext w
      simp only [Finset.sum_apply, separablePotential_apply]
    rwa [hfun] at hs
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.proj_apply, PiLp.inner_apply, separableGrad_apply]

/-- Under coordinatewise differentiability at `z`, `gradient (separablePotential J₀) z` equals
`separableGrad J₀ z`. -/
theorem gradient_separablePotential {J₀ : ∀ i, E i → ℝ} {z : PiLp 2 E}
    (hdiff : ∀ i, DifferentiableAt ℝ (J₀ i) (z i)) :
    gradient (separablePotential J₀) z = separableGrad J₀ z :=
  (hasGradientAt_separablePotential hdiff).gradient

/-- Strong convexity of the coordinate costs `J₀ i` with lower bound `μ_min` implies `μ_min`-strong
monotonicity of `separableGrad J₀` on any subset `Z`. -/
theorem isStronglyMonotoneOperatorOn_separableGrad {Z : Set (PiLp 2 E)} {μ : ι → ℝ} {μ_min : ℝ}
    {J₀ : ∀ i, E i → ℝ} (hstrong : ∀ i, StrongConvexOn Set.univ (μ i) (J₀ i))
    (hμ : ∀ i, μ_min ≤ μ i) (hdiff : ∀ i, Differentiable ℝ (J₀ i)) :
    IsStronglyMonotoneOperatorOn Z μ_min (separableGrad J₀) := by
  have huniv : IsStronglyMonotoneOperatorOn Set.univ μ_min (separableGrad J₀) :=
    isStronglyMonotoneOperatorOn_grad_of_strongConvexOn
      (strongConvexOn_separablePotential hstrong hμ)
      fun w _ ↦ hasGradientAt_separablePotential fun i ↦ hdiff i (w i)
  exact fun x _ y _ ↦ huniv x trivial y trivial

/-- Variational characterization of constrained potential minimizers: on a convex set `Z`, for
convex differentiable coordinate costs `J₀`, solving `VI(Z, separableGrad J₀)` is equivalent to
minimizing `separablePotential J₀` on `Z`. -/
theorem isVariationalInequalitySol_separableGrad_iff_isMinOn {Z : Set (PiLp 2 E)}
    {J₀ : ∀ i, E i → ℝ} {z : PiLp 2 E} (hZ : Convex ℝ Z) (hJ : ∀ i, ConvexOn ℝ Set.univ (J₀ i))
    (hdiff : ∀ i, Differentiable ℝ (J₀ i)) :
    IsVariationalInequalitySol Z (separableGrad J₀) z ↔
      z ∈ Z ∧ IsMinOn (separablePotential J₀) Z z :=
  (mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn
    (convexOn_separablePotential hZ hJ)
    fun w _ ↦ hasGradientAt_separablePotential fun i ↦ hdiff i (w i)).symm

/-- Every variational GNE (`IsVariationalInequalitySol Z (separableGrad J₀) z`) of a convex
differentiable separable game on a convex coupled set `Z` is a Rosen generalized Nash
equilibrium. -/
theorem IsVariationalInequalitySol.isRosenGenNashEquilibrium_of_convexOn [DecidableEq ι]
    {Z : Set (PiLp 2 E)} {J₀ : ∀ i, E i → ℝ} {z : PiLp 2 E} (hZ : Convex ℝ Z)
    (hJ : ∀ i, ConvexOn ℝ Set.univ (J₀ i)) (hdiff : ∀ i, Differentiable ℝ (J₀ i))
    (hvi : IsVariationalInequalitySol Z (separableGrad J₀) z) :
    IsRosenGenNashEquilibrium Z (fun i w ↦ J₀ i (w i)) z := by
  obtain ⟨hz, hmin⟩ := (isVariationalInequalitySol_separableGrad_iff_isMinOn hZ hJ hdiff).mp hvi
  exact isRosenGenNashEquilibrium_of_isMinOn_separablePotential hz hmin

end SeparableGradientFintype

end SeparableGradient

section FiniteDimensionalSeparableGNE

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Existence and uniqueness of variational GNE (`VI(Z, separableGrad J₀)`) on a nonempty compact
convex coupled feasible set `Z` in finite-dimensional inner product strategy spaces for `C¹`
coordinatewise strongly convex costs. -/
theorem existsUnique_isVariationalInequalitySol_separableGrad {Z : Set (PiLp 2 E)}
    {J₀ : ∀ i, E i → ℝ} (hne : Z.Nonempty) (hcomp : IsCompact Z) (hconv : Convex ℝ Z)
    (hcont : ∀ i, ContDiff ℝ 1 (J₀ i)) (hstrong : ∀ i, ∃ μ > 0, StrongConvexOn Set.univ μ (J₀ i)) :
    ∃! z, IsVariationalInequalitySol Z (separableGrad J₀) z := by
  obtain ⟨z, hz⟩ := exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv
    (continuous_separableGrad hcont).continuousOn
  obtain ⟨μ, hμ_pos, hsc⟩ := exists_pos_strongConvexOn_separablePotential hstrong
  have hdiff : ∀ i, Differentiable ℝ (J₀ i) := fun i ↦ (hcont i).differentiable one_ne_zero
  have hmono : IsStronglyMonotoneOperatorOn Z μ (separableGrad J₀) := by
    have huniv : IsStronglyMonotoneOperatorOn Set.univ μ (separableGrad J₀) :=
      isStronglyMonotoneOperatorOn_grad_of_strongConvexOn hsc
        fun w _ ↦ hasGradientAt_separablePotential fun i ↦ hdiff i (w i)
    exact fun x _ y _ ↦ huniv x trivial y trivial
  exact ⟨z, hz, fun w hw ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      (hmono.isStrictlyMonotoneOperatorOn hμ_pos) hw hz⟩

/-- Under the same hypotheses as `existsUnique_isVariationalInequalitySol_separableGrad`,
`separablePotential J₀` attains a unique constrained minimizer on `Z`. -/
theorem existsUnique_isMinOn_separablePotential {Z : Set (PiLp 2 E)} {J₀ : ∀ i, E i → ℝ}
    (hne : Z.Nonempty) (hcomp : IsCompact Z) (hconv : Convex ℝ Z)
    (hcont : ∀ i, ContDiff ℝ 1 (J₀ i)) (hstrong : ∀ i, ∃ μ > 0, StrongConvexOn Set.univ μ (J₀ i)) :
    ∃! z, z ∈ Z ∧ IsMinOn (separablePotential J₀) Z z := by
  obtain ⟨z, hz, huniq⟩ :=
    existsUnique_isVariationalInequalitySol_separableGrad hne hcomp hconv hcont hstrong
  have hdiff : ∀ i, Differentiable ℝ (J₀ i) := fun i ↦ (hcont i).differentiable one_ne_zero
  have hJ : ∀ i, ConvexOn ℝ Set.univ (J₀ i) := fun i ↦ by
    obtain ⟨μ, hμ, hsc⟩ := hstrong i
    exact strongConvexOn_zero.mp (hsc.mono hμ.le)
  have hiff : ∀ w, (w ∈ Z ∧ IsMinOn (separablePotential J₀) Z w) ↔
      IsVariationalInequalitySol Z (separableGrad J₀) w := fun w ↦
    (isVariationalInequalitySol_separableGrad_iff_isMinOn hconv hJ hdiff).symm
  exact ⟨z, (hiff z).mpr hz, fun w hw ↦ huniq w ((hiff w).mp hw)⟩

end FiniteDimensionalSeparableGNE

/-! ### Coupled-Constraint Two-Player Separation Witness -/

section CoupledConstraintWitness

/-- Coupled feasible set `{z | z 0 ∈ [0, 2] ∧ z 1 ∈ [0, 2] ∧ z 0 + z 1 ≤ 3}` in `ℝ²`. -/
def coupledConstraintSet : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  {z | z 0 ∈ Set.Icc (0 : ℝ) 2 ∧ z 1 ∈ Set.Icc (0 : ℝ) 2 ∧ z 0 + z 1 ≤ 3}

/-- Definitional equality for `PaperLib.GameTheory.coupledConstraintSet`. -/
theorem coupledConstraintSet_def :
    coupledConstraintSet =
      {z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) |
        z 0 ∈ Set.Icc (0 : ℝ) 2 ∧ z 1 ∈ Set.Icc (0 : ℝ) 2 ∧ z 0 + z 1 ≤ 3} := by rfl

/-- Membership characterization for `PaperLib.GameTheory.coupledConstraintSet`. -/
@[grind =]
theorem mem_coupledConstraintSet_iff {z : PiLp 2 (fun _ : Fin 2 ↦ ℝ)} :
    z ∈ coupledConstraintSet ↔
      z 0 ∈ Set.Icc (0 : ℝ) 2 ∧ z 1 ∈ Set.Icc (0 : ℝ) 2 ∧ z 0 + z 1 ≤ 3 :=
  Iff.rfl

/-- `PaperLib.GameTheory.coupledConstraintSet` is nonempty (`WithLp.toLp 2 ![3 / 2, 3 / 2]` lies
in it). -/
theorem nonempty_coupledConstraintSet : coupledConstraintSet.Nonempty := by
  refine ⟨WithLp.toLp 2 ![3 / 2, 3 / 2], ?_⟩
  simp only [mem_coupledConstraintSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
  norm_num

/-- `PaperLib.GameTheory.coupledConstraintSet` is convex over `ℝ`. -/
theorem convex_coupledConstraintSet : Convex ℝ coupledConstraintSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_coupledConstraintSet_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hx hy ⊢
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- `PaperLib.GameTheory.coupledConstraintSet` is compact in `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem isCompact_coupledConstraintSet : IsCompact coupledConstraintSet := by
  have heq : coupledConstraintSet =
      piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) ∩
        {z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) | z 0 + z 1 ≤ 3} := by
    ext z
    simp only [Set.mem_inter_iff, mem_coupledConstraintSet_iff, mem_piLpStrategySet_iff,
      Fin.forall_fin_two, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  have hcomp_box : IsCompact (piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2)) :=
    isCompact_piLpStrategySet fun _ ↦ isCompact_Icc
  have hclosed_sum : IsClosed {z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) | z 0 + z 1 ≤ 3} :=
    isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
  exact hcomp_box.inter_right hclosed_sum

/-- Identical quadratic coordinate cost `(x - 2) ^ 2` for both players. -/
def coupledQuadCost (_ : Fin 2) (x : ℝ) : ℝ := (x - 2) ^ 2

/-- Definitional equality for `PaperLib.GameTheory.coupledQuadCost`. -/
theorem coupledQuadCost_def (i : Fin 2) (x : ℝ) : coupledQuadCost i x = (x - 2) ^ 2 := by rfl

/-- Evaluation of `PaperLib.GameTheory.coupledQuadCost`. -/
@[grind =]
theorem coupledQuadCost_apply (i : Fin 2) (x : ℝ) : coupledQuadCost i x = (x - 2) ^ 2 := by rfl

/-- Each `coupledQuadCost i` is `C¹` on `ℝ`. -/
theorem contDiff_coupledQuadCost (i : Fin 2) : ContDiff ℝ 1 (coupledQuadCost i) := by
  change ContDiff ℝ 1 (fun x : ℝ ↦ (x - 2) ^ 2)
  exact (contDiff_id.sub contDiff_const).pow 2

/-- Riesz gradient of `coupledQuadCost i` at `x` is `2 * (x - 2)`. -/
theorem hasGradientAt_coupledQuadCost (i : Fin 2) (x : ℝ) :
    HasGradientAt (coupledQuadCost i) (2 * (x - 2)) x := by
  have hd : HasDerivAt (coupledQuadCost i) (2 * (x - 2)) x := by
    have hp : HasDerivAt (fun y : ℝ ↦ (y - 2) ^ 2) (2 * (x - 2) ^ 1 * 1) x :=
      ((hasDerivAt_id' x).sub_const 2).fun_pow 2
    rw [show (2 * (x - 2) ^ 1 * 1 : ℝ) = 2 * (x - 2) by ring] at hp
    exact hp
  exact hd.hasGradientAt'

/-- Evaluation of `gradient (coupledQuadCost i) x`. -/
@[simp]
theorem gradient_coupledQuadCost (i : Fin 2) (x : ℝ) :
    gradient (coupledQuadCost i) x = 2 * (x - 2) :=
  (hasGradientAt_coupledQuadCost i x).gradient

/-- Each `coupledQuadCost i` is `2`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_coupledQuadCost (i : Fin 2) :
    StrongConvexOn Set.univ 2 (coupledQuadCost i) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [coupledQuadCost_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  have hid : (a * x + (1 - a) * y - 2) ^ 2 =
      a * (x - 2) ^ 2 + (1 - a) * (y - 2) ^ 2 - a * (1 - a) * (2 / 2 * (x - y) ^ 2) := by
    ring
  linarith [hid]

/-- Exact characterization of variational GNEs of `(coupledConstraintSet, coupledQuadCost)`:
`WithLp.toLp 2 ![3 / 2, 3 / 2]` is the unique solution of `VI(coupledConstraintSet, separableGrad
coupledQuadCost)`. -/
theorem isVariationalInequalitySol_coupledConstraintSet_iff
    {z : PiLp 2 (fun _ : Fin 2 ↦ ℝ)} :
    IsVariationalInequalitySol coupledConstraintSet (separableGrad coupledQuadCost) z ↔
      z = WithLp.toLp 2 ![3 / 2, 3 / 2] := by
  let zStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![3 / 2, 3 / 2]
  have hzStar : IsVariationalInequalitySol coupledConstraintSet (separableGrad coupledQuadCost)
      zStar := by
    rw [isVariationalInequalitySol_iff]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · simp only [zStar, mem_coupledConstraintSet_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_Icc]
      norm_num
    · rw [mem_coupledConstraintSet_iff] at hw
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [zStar, PiLp.sub_apply, separableGrad_apply, gradient_coupledQuadCost,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      linarith [hw.2.2]
  obtain ⟨z0, -, huniq⟩ := existsUnique_isVariationalInequalitySol_separableGrad
    nonempty_coupledConstraintSet isCompact_coupledConstraintSet convex_coupledConstraintSet
    contDiff_coupledQuadCost fun i ↦ ⟨2, zero_lt_two, strongConvexOn_coupledQuadCost i⟩
  exact ⟨fun hz ↦ (huniq z hz).trans (huniq zStar hzStar).symm, fun h ↦ h ▸ hzStar⟩

/-- Existence and uniqueness of the variational GNE for `(coupledConstraintSet, coupledQuadCost)`.
-/
theorem existsUnique_isVariationalInequalitySol_coupledConstraintSet :
    ∃! z, IsVariationalInequalitySol coupledConstraintSet (separableGrad coupledQuadCost) z :=
  ⟨WithLp.toLp 2 ![3 / 2, 3 / 2], isVariationalInequalitySol_coupledConstraintSet_iff.mpr rfl,
    fun _ hz ↦ isVariationalInequalitySol_coupledConstraintSet_iff.mp hz⟩

/-- `WithLp.toLp 2 ![3 / 2, 3 / 2]` minimizes `separablePotential coupledQuadCost` on
`coupledConstraintSet`. -/
theorem isMinOn_coupledConstraintSet_separablePotential :
    IsMinOn (separablePotential coupledQuadCost) coupledConstraintSet
      (WithLp.toLp 2 ![3 / 2, 3 / 2]) := by
  have hJ : ∀ i, ConvexOn ℝ Set.univ (coupledQuadCost i) := fun i ↦
    strongConvexOn_zero.mp ((strongConvexOn_coupledQuadCost i).mono zero_le_two)
  have hdiff : ∀ i, Differentiable ℝ (coupledQuadCost i) := fun i x ↦
    (hasGradientAt_coupledQuadCost i x).differentiableAt
  exact ((isVariationalInequalitySol_separableGrad_iff_isMinOn convex_coupledConstraintSet hJ
    hdiff).mp (isVariationalInequalitySol_coupledConstraintSet_iff.mpr rfl)).2

/-- `WithLp.toLp 2 ![3 / 2, 3 / 2]` is a Rosen generalized Nash equilibrium on
`coupledConstraintSet`. -/
theorem isRosenGenNashEquilibrium_coupledConstraintSet_vgne :
    IsRosenGenNashEquilibrium coupledConstraintSet
      (fun i w ↦ coupledQuadCost i (w i)) (WithLp.toLp 2 ![3 / 2, 3 / 2]) :=
  IsVariationalInequalitySol.isRosenGenNashEquilibrium_of_convexOn convex_coupledConstraintSet
    (fun i ↦ strongConvexOn_zero.mp ((strongConvexOn_coupledQuadCost i).mono zero_le_two))
    (fun i x ↦ (hasGradientAt_coupledQuadCost i x).differentiableAt)
    (isVariationalInequalitySol_coupledConstraintSet_iff.mpr rfl)

/-- Positive separation witness: `WithLp.toLp 2 ![1, 2]` is a Rosen generalized Nash equilibrium on
`coupledConstraintSet` for `coupledQuadCost`. -/
theorem isRosenGenNashEquilibrium_coupledConstraintSet_one_two :
    IsRosenGenNashEquilibrium coupledConstraintSet
      (fun i w ↦ coupledQuadCost i (w i)) (WithLp.toLp 2 ![1, 2]) := by
  rw [isRosenGenNashEquilibrium_iff]
  refine ⟨?_, Fin.forall_fin_two.mpr ⟨fun y hy ↦ ?_, fun y _ ↦ ?_⟩⟩
  · simp only [mem_coupledConstraintSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    norm_num
  · rw [mem_rosenSlice_iff, mem_coupledConstraintSet_iff] at hy
    have hsum : y + 2 ≤ 3 := by
      simpa [playerUpdate_self, playerUpdate_of_ne _ (by decide : (1 : Fin 2) ≠ 0)] using hy.2.2
    simp only [coupledQuadCost_apply, playerUpdate_self, Matrix.cons_val_zero]
    nlinarith
  · simp only [coupledQuadCost_apply, playerUpdate_self, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    nlinarith [sq_nonneg (y - 2)]

/-- Negative separation witness: `WithLp.toLp 2 ![1, 2]` is NOT a variational GNE (does not solve
`VI(coupledConstraintSet, separableGrad coupledQuadCost)`), genuinely separating Rosen GNE from
vGNE under coupling. -/
theorem not_isVariationalInequalitySol_coupledConstraintSet_one_two :
    ¬ IsVariationalInequalitySol coupledConstraintSet (separableGrad coupledQuadCost)
      (WithLp.toLp 2 ![1, 2]) := by
  intro hvi
  have heq := isVariationalInequalitySol_coupledConstraintSet_iff.mp hvi
  have h0 : (WithLp.toLp 2 ![1, 2] : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 0 =
      (WithLp.toLp 2 ![3 / 2, 3 / 2] : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 0 :=
    congrArg (fun v ↦ v 0) heq
  norm_num at h0

/-- Negative witness: `WithLp.toLp 2 ![1, 2]` does not minimize `separablePotential coupledQuadCost`
on `coupledConstraintSet`. -/
theorem not_isMinOn_coupledConstraintSet_one_two :
    ¬ IsMinOn (separablePotential coupledQuadCost) coupledConstraintSet
      (WithLp.toLp 2 ![1, 2]) := by
  intro hmin
  have hz : (WithLp.toLp 2 ![3 / 2, 3 / 2] : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∈
      coupledConstraintSet := by
    simp only [mem_coupledConstraintSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    norm_num
  have hlt := hmin hz
  simp only [separablePotential_apply, Fin.sum_univ_two, coupledQuadCost_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
  norm_num at hlt

/-- Negative witness: `0 ∈ coupledConstraintSet` is not a Rosen generalized Nash equilibrium. -/
theorem not_isRosenGenNashEquilibrium_coupledConstraintSet_zero :
    ¬ IsRosenGenNashEquilibrium coupledConstraintSet
      (fun i w ↦ coupledQuadCost i (w i)) 0 := by
  intro hgne
  have hy_mem : playerUpdate (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 0 2 ∈ coupledConstraintSet := by
    simp only [mem_coupledConstraintSet_iff, playerUpdate_self,
      playerUpdate_of_ne _ (by decide : (1 : Fin 2) ≠ 0), PiLp.zero_apply, Set.mem_Icc]
    norm_num
  have hle := hgne.le (mem_rosenSlice_iff.mpr hy_mem)
  simp only [coupledQuadCost_apply, PiLp.zero_apply, playerUpdate_self] at hle
  norm_num at hle

end CoupledConstraintWitness

end PaperLib.GameTheory

end
