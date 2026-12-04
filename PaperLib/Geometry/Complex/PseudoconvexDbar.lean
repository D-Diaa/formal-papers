module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Kugelsatz
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain
public import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.SharpExtension
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Pseudoconvex Domains, Weighted $\bar{\partial}$ Estimates, $L^2$ Extension, and $A^p$/$H^p$ Spaces

This module develops boundary complex tangent spaces, defining-function gauge invariance of the
restricted Levi form, Levi pseudoconvex and strictly pseudoconvex domains, Hartogs shell boundary
concavity, multivariate $L^p$ Bergman Banach spaces $A^p(\Omega, \mu)$ for $1 \le p \le \infty$,
exhaustion Hardy spaces $H^p(\Omega)$, Euclidean-space Hörmander weighted $L^2$
$\bar{\partial}$-estimates, and the sharp Ohsawa–Takegoshi–Błocki $L^2$ holomorphic extension
theorem with planar Suita-type Bergman kernel lower bounds.

## Main declarations

* `PaperLib.Complex.boundaryComplexTangent`,
  `PaperLib.Complex.leviForm_mul_eq_on_boundaryComplexTangent`,
  `PaperLib.Complex.IsLeviPseudoconvexAt`, `PaperLib.Complex.IsLeviPseudoconvexDomain`,
  `PaperLib.Complex.IsStrictlyPseudoconvexAt`, `PaperLib.Complex.IsStrictlyPseudoconvexDomain`:
  complex tangent hyperplanes $T_p^{\mathbb{C}}(\partial\Omega)$, gauge invariance of the
  restricted Levi form under multiplication by $C^2$ factors, and boundary Levi / strict
  pseudoconvexity.
* `PaperLib.Complex.isStrictlyPseudoconvexDomain_ball`,
  `PaperLib.Complex.not_isLeviPseudoconvexAt_sphericalShell_inner`,
  `PaperLib.Complex.isPseudoconvex_iff_isDomainOfHolomorphy_euclideanSpace`,
  `PaperLib.Complex.exists_differentiableOn_eqOn_sdiff_euclideanSpace`:
  strict pseudoconvexity of Hilbert balls, failure of inner-boundary Levi pseudoconvexity on
  higher-dimensional spherical shells ($n \ge 2$), Oka–Cartan–Norguet equivalence, and Hartogs
  Kugelsatz removable-convex-compact extension on `EuclideanSpace ℂ (Fin n)`.
* `PaperLib.Complex.bergmanLpSpace`, `PaperLib.Complex.BergmanLpSpace.isClosed`,
  `PaperLib.Complex.BergmanLpSpace.completeSpace`, `PaperLib.Complex.bergmanLpEvalCLM`,
  `PaperLib.Complex.MemExhaustionHardy`:
  Banach Bergman spaces $A^p(\Omega, \mu)$ across $1 \le p \le \infty$, continuous point
  evaluation, and exhaustion Hardy spaces $H^p(\Omega)$.
* `PaperLib.Complex.exists_hormander_l2_dbar_euclideanSpace`,
  `PaperLib.Complex.exists_l2_extension_ball_prod`,
  `PaperLib.Complex.not_exists_l2_extension_unbounded_plane`,
  `PaperLib.Complex.ohsawa_takegoshi_l2_extension`,
  `PaperLib.Complex.exists_l2_extension_hyperplane_shift`,
  `PaperLib.Complex.exists_planar_holomorphic_l2_point_eval`,
  `PaperLib.Complex.inv_pi_mul_sq_le_re_bergmanKernel_self`:
  Euclidean Hörmander $L^2$ $\bar{\partial}$-existence, product-ball $L^2$ extension and unbounded
  sharpness counterexample, the sharp Ohsawa–Takegoshi–Błocki $L^2$ extension theorem, and
  shifted-hyperplane, weighted planar point-evaluation, and Błocki–Suita Bergman kernel lower
  bounds.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Boundary Complex Tangent Space, Levi Pseudoconvexity & Hartogs Shell Geometry -/

section BoundaryLevi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **boundary complex tangent space** $T_p^{\mathbb{C}}(\{r = 0\})$ of a real-valued defining
function `r : E → ℝ` at `p : E`, consisting of all vectors `v : E` such that both `v` and `I • v`
lie in `ker (fderiv ℝ r p)`. -/
def boundaryComplexTangent (r : E → ℝ) (p : E) : Submodule ℂ E where
  carrier := {v : E | fderiv ℝ r p v = 0 ∧ fderiv ℝ r p (I • v) = 0}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv ↦
    ⟨by rw [map_add, hu.1, hv.1, add_zero], by rw [smul_add, map_add, hu.2, hv.2, add_zero]⟩
  smul_mem' := fun c {v} hv ↦ by
    have hc : c • v = c.re • v + c.im • (I • v) := by
      calc c • v = ((c.re : ℂ) + (c.im : ℂ) * I) • v := by rw [Complex.re_add_im]
        _ = (c.re : ℂ) • v + (c.im : ℂ) • (I • v) := by rw [add_smul, mul_smul]
        _ = c.re • v + c.im • (I • v) := by rw [Complex.coe_smul, Complex.coe_smul]
    have hIc : I • (c • v) = (-c.im) • v + c.re • (I • v) := by
      have hmul : I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
        apply Complex.ext <;> simp
      calc I • (c • v) = (I * c) • v := (mul_smul I c v).symm
        _ = (((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I) • v := by rw [hmul]
        _ = ((-c.im : ℝ) : ℂ) • v + (c.re : ℂ) • (I • v) := by rw [add_smul, mul_smul]
        _ = (-c.im) • v + c.re • (I • v) := by rw [Complex.coe_smul, Complex.coe_smul]
    exact ⟨by rw [hc, map_add, map_smul, map_smul, hv.1, hv.2]; ring,
      by rw [hIc, map_add, map_smul, map_smul, hv.1, hv.2]; ring⟩

/-- Explicit carrier description of `PaperLib.Complex.boundaryComplexTangent`. -/
theorem boundaryComplexTangent_def (r : E → ℝ) (p : E) :
    (boundaryComplexTangent r p : Set E) =
      {v : E | fderiv ℝ r p v = 0 ∧ fderiv ℝ r p (I • v) = 0} := by rfl

@[simp, grind =]
theorem mem_boundaryComplexTangent_iff {r : E → ℝ} {p v : E} :
    v ∈ boundaryComplexTangent r p ↔ fderiv ℝ r p v = 0 ∧ fderiv ℝ r p (I • v) = 0 := by rfl

/-- Every vector in `boundaryComplexTangent r p` lies in `ker (fderiv ℝ r p)`. -/
theorem boundaryComplexTangent_le_ker_fderiv (r : E → ℝ) (p : E) :
    (boundaryComplexTangent r p : Set E) ⊆ LinearMap.ker (fderiv ℝ r p).toLinearMap :=
  fun _ hv ↦ hv.1

/-- The complexified $(1, 0)$-differential `StrongDual.extendRCLike (fderiv ℝ r p)` vanishes on
`boundaryComplexTangent r p`. -/
theorem extendRCLike_fderiv_eq_zero_of_mem_boundaryComplexTangent {r : E → ℝ} {p v : E}
    (hv : v ∈ boundaryComplexTangent r p) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r p) v = 0 := by
  rw [StrongDual.extendRCLike_apply]
  simp [hv.1, hv.2]

/-- **Gauge invariance of the restricted Levi form**: if `r, h : E → ℝ` are $C^2$ at `p` with
`r p = 0`, then on `boundaryComplexTangent r p` the Levi form of `h * r` equals `h p` times the
Levi form of `r`. -/
theorem leviForm_mul_eq_on_boundaryComplexTangent {h r : E → ℝ} {p v w : E}
    (hh : ContDiffAt ℝ 2 h p) (hr : ContDiffAt ℝ 2 r p) (hrp : r p = 0)
    (hv : v ∈ boundaryComplexTangent r p) (hw : w ∈ boundaryComplexTangent r p) :
    TauCeti.leviForm (h * r) p v w = (h p : ℂ) * TauCeti.leviForm r p v w := by
  rw [TauCeti.leviForm_mul_apply hh hr v w, hrp,
    extendRCLike_fderiv_eq_zero_of_mem_boundaryComplexTangent hv,
    extendRCLike_fderiv_eq_zero_of_mem_boundaryComplexTangent hw]
  simp

/-- A subset `Ω ⊆ E` is **Levi pseudoconvex at `p`** if it admits a local $C^2$ defining function
`r` at `p` whose Levi form is positive semidefinite on `boundaryComplexTangent r p`. -/
def IsLeviPseudoconvexAt (Ω : Set E) (p : E) : Prop :=
  ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
    ∀ v ∈ boundaryComplexTangent r p, 0 ≤ (TauCeti.leviForm r p v v).re

/-- Explicit unfolding of `PaperLib.Complex.IsLeviPseudoconvexAt`. -/
theorem isLeviPseudoconvexAt_def (Ω : Set E) (p : E) :
    IsLeviPseudoconvexAt Ω p = ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
      ∀ v ∈ boundaryComplexTangent r p, 0 ≤ (TauCeti.leviForm r p v v).re := by rfl

@[grind =]
theorem isLeviPseudoconvexAt_iff {Ω : Set E} {p : E} :
    IsLeviPseudoconvexAt Ω p ↔ ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
      ∀ v ∈ boundaryComplexTangent r p, 0 ≤ (TauCeti.leviForm r p v v).re := by rfl

/-- An open set `Ω ⊆ E` is a **$C^2$-smoothly bounded Levi pseudoconvex domain** if it is open and
Levi pseudoconvex at every boundary point `p ∈ frontier Ω`. -/
def IsLeviPseudoconvexDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∀ p ∈ frontier Ω, IsLeviPseudoconvexAt Ω p

/-- Explicit unfolding of `PaperLib.Complex.IsLeviPseudoconvexDomain`. -/
theorem isLeviPseudoconvexDomain_def (Ω : Set E) :
    IsLeviPseudoconvexDomain Ω = (IsOpen Ω ∧ ∀ p ∈ frontier Ω, IsLeviPseudoconvexAt Ω p) := by rfl

@[grind =]
theorem isLeviPseudoconvexDomain_iff {Ω : Set E} :
    IsLeviPseudoconvexDomain Ω ↔ IsOpen Ω ∧ ∀ p ∈ frontier Ω, IsLeviPseudoconvexAt Ω p := by rfl

/-- A subset `Ω ⊆ E` is **strictly Levi pseudoconvex at `p`** if it admits a local $C^2$ defining
function `r` at `p` whose Levi form is strictly positive on nonzero vectors in
`boundaryComplexTangent r p`. -/
def IsStrictlyPseudoconvexAt (Ω : Set E) (p : E) : Prop :=
  ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
    ∀ v ∈ boundaryComplexTangent r p, v ≠ 0 → 0 < (TauCeti.leviForm r p v v).re

/-- Explicit unfolding of `PaperLib.Complex.IsStrictlyPseudoconvexAt`. -/
theorem isStrictlyPseudoconvexAt_def (Ω : Set E) (p : E) :
    IsStrictlyPseudoconvexAt Ω p = ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
      ∀ v ∈ boundaryComplexTangent r p, v ≠ 0 → 0 < (TauCeti.leviForm r p v v).re := by rfl

@[grind =]
theorem isStrictlyPseudoconvexAt_iff {Ω : Set E} {p : E} :
    IsStrictlyPseudoconvexAt Ω p ↔ ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
      ∀ v ∈ boundaryComplexTangent r p, v ≠ 0 → 0 < (TauCeti.leviForm r p v v).re := by rfl

/-- A subset `Ω ⊆ E` is a **bounded strictly pseudoconvex domain** if it is open, nonempty,
bounded, and strictly Levi pseudoconvex at every boundary point `p ∈ frontier Ω`. -/
def IsStrictlyPseudoconvexDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ frontier Ω, IsStrictlyPseudoconvexAt Ω p

/-- Explicit unfolding of `PaperLib.Complex.IsStrictlyPseudoconvexDomain`. -/
theorem isStrictlyPseudoconvexDomain_def (Ω : Set E) :
    IsStrictlyPseudoconvexDomain Ω = (IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      ∀ p ∈ frontier Ω, IsStrictlyPseudoconvexAt Ω p) := by rfl

@[grind =]
theorem isStrictlyPseudoconvexDomain_iff {Ω : Set E} :
    IsStrictlyPseudoconvexDomain Ω ↔ IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      ∀ p ∈ frontier Ω, IsStrictlyPseudoconvexAt Ω p := by rfl

/-- Strict Levi pseudoconvexity at `p` implies Levi pseudoconvexity at `p`. -/
theorem IsStrictlyPseudoconvexAt.isLeviPseudoconvexAt {Ω : Set E} {p : E}
    (h : IsStrictlyPseudoconvexAt Ω p) : IsLeviPseudoconvexAt Ω p := by
  obtain ⟨U, r, hdef, hpos⟩ := h
  refine ⟨U, r, hdef, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact (hpos v hv hv0).le

/-- Every bounded strictly pseudoconvex domain is a Levi pseudoconvex domain. -/
theorem IsStrictlyPseudoconvexDomain.isLeviPseudoconvexDomain {Ω : Set E}
    (h : IsStrictlyPseudoconvexDomain Ω) : IsLeviPseudoconvexDomain Ω :=
  ⟨h.1, fun p hp ↦ (h.2.2.2 p hp).isLeviPseudoconvexAt⟩

/-- Any local defining function that is ambiently strictly plurisubharmonic at `p` certifies
`IsStrictlyPseudoconvexAt Ω p`. -/
theorem isStrictlyPseudoconvexAt_of_isDefiningFunctionAt {Ω U : Set E} {p : E} {r : E → ℝ}
    (hdef : IsDefiningFunctionAt Ω p U r) (hpsh : TauCeti.IsStrictlyPlurisubharmonicAt r p) :
    IsStrictlyPseudoconvexAt Ω p :=
  ⟨U, r, hdef, fun v _ hv0 ↦ TauCeti.isStrictlyPlurisubharmonicAt_iff.mp hpsh v hv0⟩

end BoundaryLevi

section HilbertBallAndShell

/-- Underlying real inner product space induced by a complex inner product space. -/
local instance instRealInnerProductSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] : InnerProductSpace ℝ F :=
  InnerProductSpace.rclikeToReal ℂ F

/-- Every open ball `Metric.ball c R` (`0 < R`) in a complex inner product space is a
bounded strictly pseudoconvex domain. -/
theorem isStrictlyPseudoconvexDomain_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (c : E) {R : ℝ} (hR : 0 < R) :
    IsStrictlyPseudoconvexDomain (Metric.ball c R) := by
  refine ⟨isOpen_ball, Metric.nonempty_ball.mpr hR, isBounded_ball, fun p hp ↦ ?_⟩
  have hfront : frontier (Metric.ball c R) = Metric.sphere c R := frontier_ball c hR.ne'
  have hp_norm : ‖p - c‖ = R := by simpa [hfront, mem_sphere_iff_norm] using hp
  let r : E → ℝ := fun z ↦ ‖z - c‖ ^ 2 - R ^ 2
  have hr_smooth : ContDiff ℝ (⊤ : ℕ∞) r :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hfderiv_p : ∀ v : E, fderiv ℝ r p v = 2 * inner ℝ (p - c) v := by
    intro v
    have hd1 := ((hasFDerivAt_id p (𝕜 := ℝ)).sub_const c).norm_sq
    have hd2 := hd1.sub_const (R ^ 2)
    change HasFDerivAt r _ p at hd2
    rw [hd2.fderiv]; simp [two_smul, inner_sub_left]; ring
  have hdef : IsDefiningFunctionAt (Metric.ball c R) p Set.univ r := by
    refine ⟨isOpen_univ, hp, mem_univ p,
      hr_smooth.contDiffOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)), ?_, ?_, ?_⟩
    · ext z
      simp only [inter_univ, mem_ball, dist_eq_norm, Set.mem_ofPred_eq, mem_univ, true_and, r,
        sub_lt_zero]
      exact (sq_lt_sq₀ (norm_nonneg _) hR.le).symm
    · ext z
      rw [hfront]
      simp only [inter_univ, mem_sphere_iff_norm, Set.mem_ofPred_eq, mem_univ, true_and, r,
        sub_eq_zero]
      exact (sq_eq_sq₀ (norm_nonneg _) hR.le).symm
    · intro h0
      have hself : fderiv ℝ r p (p - c) = 2 * ‖p - c‖ ^ 2 := by
        rw [hfderiv_p, real_inner_self_eq_norm_sq]
      rw [h0, zero_apply, hp_norm] at hself
      nlinarith
  refine isStrictlyPseudoconvexAt_of_isDefiningFunctionAt hdef ?_
  rw [TauCeti.isStrictlyPlurisubharmonicAt_iff]
  intro v hv0
  have hre_sub : (TauCeti.leviForm (fun z : E ↦ ‖z - c‖ ^ 2) p v v).re = ‖v‖ ^ 2 := by
    let negSq : E → ℝ := fun w ↦ -‖w‖ ^ 2
    have hc1 : ContDiffAt ℝ 2 (-negSq) (p - c) := by
      have heq_ns : -negSq = fun w : E ↦ ‖w‖ ^ 2 := by ext w; simp [negSq]
      rw [heq_ns]
      exact ((contDiff_norm_sq ℝ (E := E)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
    have hc2 : ContDiffAt ℂ 2 (fun z : E ↦ z - c) p := (contDiff_id.sub contDiff_const).contDiffAt
    have hcomp := TauCeti.leviForm_comp_apply (f := -negSq)
      (g := fun z : E ↦ z - c) hc1 hc2 v v
    have hfd : fderiv ℂ (fun z : E ↦ z - c) p = ContinuousLinearMap.id ℂ E :=
      ((hasFDerivAt_id p (𝕜 := ℂ)).sub_const c).fderiv
    have heq_fn : (fun z : E ↦ ‖z - c‖ ^ 2) = (-negSq) ∘ (fun z : E ↦ z - c) := by
      ext z; simp [negSq]
    rw [heq_fn, hcomp, hfd, ContinuousLinearMap.id_apply, TauCeti.leviForm_neg,
      LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re]
    simpa [negSq] using re_leviForm_neg_norm_sq (p - c) v
  have hr_eq : r = (fun z : E ↦ ‖z - c‖ ^ 2) + fun _ ↦ -R ^ 2 := by
    ext z; simp [r, sub_eq_add_neg]
  have hc_sq : ContDiffAt ℝ 2 (fun z : E ↦ ‖z - c‖ ^ 2) p :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
  have hconst0 : TauCeti.leviForm (fun _ : E ↦ -R ^ 2) p = 0 := by
    simpa using TauCeti.leviForm_re_eq_zero (V := E) (x := p)
      (g := fun _ : E ↦ ((-R ^ 2 : ℝ) : ℂ)) contDiffAt_const
  rw [hr_eq, TauCeti.leviForm_add hc_sq contDiffAt_const, LinearMap.add_apply,
    LinearMap.add_apply, hconst0, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, hre_sub]
  exact pow_pos (norm_pos_iff.mpr hv0) 2

/-- **Failure of inner-boundary Levi pseudoconvexity on higher-dimensional spherical shells**:
for `2 ≤ Module.finrank ℂ E` and `0 < r < R`, the spherical shell
`Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r` is not Levi pseudoconvex at any inner
boundary point `p ∈ Metric.sphere (0 : E) r`. -/
theorem not_isLeviPseudoconvexAt_sphericalShell_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (hdim : 2 ≤ Module.finrank ℂ E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {p : E} (hp : p ∈ Metric.sphere (0 : E) r) :
    ¬ IsLeviPseudoconvexAt (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r) p := by
  rintro ⟨U, ρ, hdef, hlevi⟩
  have hp_norm : ‖p‖ = r := by simpa [mem_sphere_iff_norm] using hp
  have hp_ne : p ≠ 0 := by intro hp0; rw [hp0, norm_zero] at hp_norm; linarith
  let S : Submodule ℂ E := Submodule.span ℂ ({p} : Set E)
  have hfinS : Module.finrank ℂ S = 1 := finrank_span_singleton hp_ne
  have hlt_top : Sᗮ ≠ ⊥ := by
    intro hbot
    have htop : S = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
    have hfinE : Module.finrank ℂ E = Module.finrank ℂ S := by rw [htop, finrank_top]
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt_top
  have hvp_c : inner ℂ p v = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem
  have hvp_r : inner ℝ p v = 0 := by rw [real_inner_eq_re_inner, hvp_c]; simp
  have hvp_i : inner ℝ p (I • v) = 0 := by
    rw [real_inner_eq_re_inner, inner_smul_right, hvp_c]; simp
  have hU_nhds : U ∈ 𝓝 p := hdef.isOpen.mem_nhds hdef.mem_nhd
  have h_tan_zero : ∀ w : E, inner ℝ p w = 0 → fderiv ℝ ρ p w = 0 := by
    intro w hpw
    by_contra hne
    have hw_ne : w ≠ 0 := by intro hw0; simp [hw0] at hne
    let u : E := (r / ‖w‖) • w
    have hpu : inner ℝ p u = 0 := by rw [real_inner_smul_right, hpw, mul_zero]
    have hu_norm : ‖u‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (norm_pos_iff.mpr hw_ne)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
    let γ : ℝ → E := fun t ↦ Real.cos t • p + Real.sin t • u
    have hγ_sphere : ∀ t : ℝ, ‖γ t‖ = r := by
      intro t
      have hsq : ‖γ t‖ ^ 2 = r ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hp_norm, hu_norm, real_inner_smul_left,
          real_inner_smul_right, hpu]
        calc Real.cos t ^ 2 * r ^ 2 + 2 * (Real.cos t * (Real.sin t * 0)) +
              Real.sin t ^ 2 * r ^ 2
            = (Real.cos t ^ 2 + Real.sin t ^ 2) * r ^ 2 := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
    have hγ_front :
        ∀ t : ℝ, γ t ∈ frontier (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r) := by
      intro t
      have hnot_int : γ t ∉ interior (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r) :=
        fun hint ↦ (interior_subset hint).2 (by simp [mem_closedBall, hγ_sphere t])
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hnot_int⟩
      let δ := min (ε / (2 * r)) ((R - r) / (2 * r))
      have hδ : 0 < δ :=
        lt_min (div_pos hε (by positivity)) (div_pos (sub_pos.mpr hrR) (by positivity))
      refine ⟨(1 + δ) • γ t, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          hγ_sphere t]
        have hle : δ * r ≤ (R - r) / 2 := by
          calc δ * r ≤ ((R - r) / (2 * r)) * r :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
            _ = (R - r) / 2 := by field_simp
        linarith
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), hγ_sphere t, not_le]
        nlinarith
      · rw [dist_eq_norm, show γ t - (1 + δ) • γ t = (-δ) • γ t by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ, hγ_sphere t]
        have hle : δ * r ≤ ε / 2 := by
          calc δ * r ≤ (ε / (2 * r)) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
            _ = ε / 2 := by field_simp
        linarith [half_lt_self hε]
    have hγ_cont : Continuous γ :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hγ_zero : (ρ ∘ γ) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (by simpa [γ] using hU_nhds)] with t ht
      exact (hdef.mem_frontier_iff ht).mp (hγ_front t)
    have hγ_deriv : HasDerivAt γ u 0 := by
      convert ((Real.hasDerivAt_cos 0).smul_const p).add
        ((Real.hasDerivAt_sin 0).smul_const u) using 1
      simp
    have h0p : γ 0 = p := by simp [γ]
    have hcomp : HasDerivAt (ρ ∘ γ) (fderiv ℝ ρ p u) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (h0p.symm ▸ hdef.differentiableAt.hasFDerivAt) hγ_deriv
    have hfu : fderiv ℝ ρ p u = 0 :=
      hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hγ_zero)
    rw [map_smul, smul_eq_mul, mul_eq_zero] at hfu
    exact hfu.elim (div_pos hr (norm_pos_iff.mpr hw_ne)).ne' hne
  have hv_tan : v ∈ boundaryComplexTangent ρ p :=
    ⟨h_tan_zero v hvp_r, h_tan_zero (I • v) hvp_i⟩
  have hfp_ne : fderiv ℝ ρ p p ≠ 0 := by
    intro hfp0
    apply hdef.fderiv_ne_zero
    ext x
    let c : ℝ := inner ℝ p x / r ^ 2
    have horth : inner ℝ p (x - c • p) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp_norm]
      dsimp [c]; field_simp [hr.ne']; ring
    have hx_eq : x = (x - c • p) + c • p := by abel
    rw [hx_eq, map_add, h_tan_zero _ horth, map_smul, hfp0]
    simp
  have hfp_le : fderiv ℝ ρ p p ≤ 0 := by
    let ray : ℝ → E := fun t ↦ (1 + t) • p
    have hray_cont : Continuous ray := (continuous_const.add continuous_id).smul continuous_const
    have h0mem : ray 0 ∈ U ∩ Metric.ball 0 R := by
      simpa [ray] using ⟨hdef.mem_nhd, by simp [hp_norm, hrR]⟩
    have hray_mem : ∀ᶠ t in 𝓝 (0 : ℝ), ray t ∈ U ∩ Metric.ball 0 R :=
      hray_cont.continuousAt.preimage_mem_nhds ((hdef.isOpen.inter isOpen_ball).mem_nhds h0mem)
    have hmax_ici : IsLocalMaxOn (ρ ∘ ray) (Set.Ici 0) 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hray_mem] with t ht hmem
      have h0eq : (ρ ∘ ray) 0 = 0 := by simp [ray, hdef.apply_eq_zero]
      rw [h0eq, Function.comp_apply]
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
      · simp [ray, hdef.apply_eq_zero]
      · have hshell : ray t ∈ Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r := by
          refine ⟨hmem.2, ?_⟩
          rw [mem_closedBall, dist_zero_right]
          dsimp [ray]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hp_norm, not_le]
          nlinarith
        exact ((hdef.mem_inter_iff hmem.1).mp hshell).le
    have hray_d : HasDerivAt ray p 0 := by
      simpa [ray] using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const p
    have h0r : ray 0 = p := by simp [ray]
    have hcomp_d : HasDerivAt (ρ ∘ ray) (fderiv ℝ ρ p p) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (h0r.symm ▸ hdef.differentiableAt.hasFDerivAt) hray_d
    exact hmax_ici.hasDerivWithinAt_Ici_nonpos hcomp_d.hasDerivWithinAt
  have hfp_lt : fderiv ℝ ρ p p < 0 := lt_of_le_of_ne hfp_le hfp_ne
  have hρ_c2 : ContDiffAt ℝ 2 ρ p := hdef.contDiffOn.contDiffAt hU_nhds
  have hhess_neg : ∀ w : E, inner ℝ p w = 0 → w ≠ 0 →
      TauCeti.hessianQuadraticForm ρ p w < 0 := by
    intro w hpw hw_ne
    let c : ℝ := ‖w‖ / r
    have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hw_ne) hr
    let η : ℝ → E := fun t ↦ (1 - c ^ 2 * t ^ 2 / 2) • p + t • w
    have hη_le : ∀ᶠ t : ℝ in 𝓝 0, ρ (η t) ≤ ρ (η 0) := by
      have hcont : Continuous η :=
        ((continuous_const.sub ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).smul
          continuous_const).add (continuous_id.smul continuous_const)
      have hmem0 : η 0 ∈ U ∩ Metric.ball 0 R := by
        simpa [η] using ⟨hdef.mem_nhd, by simp [hp_norm, hrR]⟩
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((hdef.isOpen.inter isOpen_ball).mem_nhds hmem0)] with t ht
      have h0eq : ρ (η 0) = 0 := by simpa [η] using hdef.apply_eq_zero
      rw [h0eq]
      by_cases ht0 : t = 0
      · simp [ht0, η, hdef.apply_eq_zero]
      · have hgt : r < ‖η t‖ := by
          have hsq : r ^ 2 < ‖η t‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              mul_pow, mul_pow, sq_abs, sq_abs, hp_norm, real_inner_smul_left,
              real_inner_smul_right, hpw]
            have hcw : ‖w‖ ^ 2 = c ^ 2 * r ^ 2 := by dsimp [c]; field_simp [hr.ne']
            rw [hcw]
            have ht4 : 0 < c ^ 4 * t ^ 4 * r ^ 2 / 4 := by positivity
            linarith
          nlinarith [norm_nonneg (η t)]
        have hshell : η t ∈ Metric.ball (0 : E) R \ Metric.closedBall (0 : E) r :=
          ⟨ht.2, by simpa [mem_closedBall, not_le] using hgt⟩
        exact ((hdef.mem_inter_iff ht.1).mp hshell).le
    have hη_c2 : ContDiff ℝ 2 η :=
      ((contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)).smul
        contDiff_const).add (contDiff_id.smul contDiff_const)
    have hη0_eq : η 0 = p := by simp [η]
    have hcomp_c2 : ContDiffAt ℝ 2 (ρ ∘ η) 0 := (hη0_eq.symm ▸ hρ_c2).comp 0 hη_c2.contDiffAt
    have hnonpos : fderiv ℝ (fderiv ℝ (ρ ∘ η)) 0 1 1 ≤ 0 :=
      TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
        ((hcomp_c2.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)) hη_le 1
    have hchain := TauCeti.fderiv_fderiv_comp_apply (hη0_eq.symm ▸ hρ_c2) hη_c2.contDiffAt 1 1
    have hη_d1 : ∀ t : ℝ, fderiv ℝ η t 1 = (-c ^ 2 * t) • p + w := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ ↦ 1 - c ^ 2 * s ^ 2 / 2) (-c ^ 2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_pow 2 t).const_mul (c ^ 2)).div_const 2) using 1
        ring
      have hd : HasDerivAt η ((-c ^ 2 * t) • p + (1 : ℝ) • w) t :=
        (hp2.smul_const p).add ((hasDerivAt_id t).smul_const w)
      rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul]
    have hη_d1_zero : fderiv ℝ η 0 1 = w := by simp [hη_d1]
    have hη_d2_zero : fderiv ℝ (fderiv ℝ η) 0 1 1 = (-c ^ 2) • p := by
      have hd_flip : HasDerivAt (fun t : ℝ ↦ fderiv ℝ η t 1) ((-c ^ 2) • p) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -c ^ 2 * t) (-c ^ 2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c ^ 2)
        have hd := (hlin.smul_const p).add_const w
        simpa [hη_d1] using hd
      have hflip := (hη_c2.contDiffAt (x := 0)).hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)
      simpa using hflip.hasDerivAt.unique hd_flip
    rw [hchain, hη0_eq, hη_d1_zero, hη_d2_zero, map_smul, smul_eq_mul] at hnonpos
    have hquad : TauCeti.hessianQuadraticForm ρ p w = fderiv ℝ (fderiv ℝ ρ) p w w :=
      TauCeti.hessianQuadraticForm_apply ρ p w
    nlinarith [pow_pos hc_pos 2]
  have h1 := hhess_neg v hvp_r hv_ne
  have h2 := hhess_neg (I • v) hvp_i (smul_ne_zero I_ne_zero hv_ne)
  have hre : (TauCeti.leviForm ρ p v v).re =
      (TauCeti.hessianQuadraticForm ρ p v + TauCeti.hessianQuadraticForm ρ p (I • v)) / 4 := by
    rw [TauCeti.leviForm_apply_self hρ_c2 v]; simp
  linarith [hlevi v hv_tan]

/-- **Oka–Cartan–Norguet equivalence on `EuclideanSpace ℂ (Fin n)`**: an open set
`Ω ⊆ EuclideanSpace ℂ (Fin n)` is pseudoconvex if and only if it is a domain of holomorphy. -/
theorem isPseudoconvex_iff_isDomainOfHolomorphy_euclideanSpace {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    IsPseudoconvex Ω ↔ IsDomainOfHolomorphy Ω := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) := EuclideanSpace.equiv (Fin n) ℂ
  exact (isPseudoconvex_image_continuousLinearEquiv e).symm.trans
    ((isPseudoconvex_iff_isDomainOfHolomorphy (e.toHomeomorph.isOpenMap Ω hΩ)).trans
      (isDomainOfHolomorphy_image_continuousLinearEquiv e))

/-- **Hartogs Kugelsatz on `EuclideanSpace ℂ (Fin n)` ($n \ge 2$)**: every holomorphic function on
`U \ K`, where `K` is closed and convex inside a compact sub-polydisc strictly inside an open
polydisc in `U`, extends holomorphically across `K` to all of `U`. -/
theorem exists_differentiableOn_eqOn_sdiff_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hUo : IsOpen U) (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (c : Fin n → ℂ) (r R : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hrR : ∀ j, r j < R j)
    (hΔU : {z : EuclideanSpace ℂ (Fin n) | ∀ j, z.ofLp j ∈ Metric.ball (c j) (R j)} ⊆ U)
    (hKr : K ⊆ {z : EuclideanSpace ℂ (Fin n) | ∀ j, z.ofLp j ∈ Metric.closedBall (c j) (r j)})
    {f : EuclideanSpace ℂ (Fin n) → F} (hf : DifferentiableOn ℂ f (U \ K)) :
    ∃ g : EuclideanSpace ℂ (Fin n) → F, DifferentiableOn ℂ g U ∧ EqOn g f (U \ K) := by
  let e : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm
  have hUo' : IsOpen (e ⁻¹' U) := hUo.preimage e.continuous
  have hKc' : IsClosed (e ⁻¹' K) := hKc.preimage e.continuous
  have hKconv' : Convex ℝ (e ⁻¹' K) :=
    hKconv.linear_preimage (e.toLinearEquiv.restrictScalars ℝ).toLinearMap
  have hΔU' : (Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) ⊆ e ⁻¹' U := fun w hw ↦
    hΔU fun j ↦ hw j (mem_univ j)
  have hKr' : e ⁻¹' K ⊆ Set.univ.pi fun j ↦ Metric.closedBall (c j) (r j) := fun w hw j _ ↦
    hKr hw j
  have hconn' := isConnected_pi_ball_diff_of_convex (by omega) hr hrR hKr' hKconv'
  have hf' : DifferentiableOn ℂ (f ∘ e) (e ⁻¹' U \ e ⁻¹' K) :=
    hf.comp e.differentiable.differentiableOn (fun _ hw ↦ hw)
  obtain ⟨G, hG_diff, hG_eq, _⟩ :=
    exists_differentiableOn_eqOn_sdiff hn hUo' hr hrR hΔU' hKc' hKr' hconn' hf'
  refine ⟨G ∘ e.symm, hG_diff.comp e.symm.differentiable.differentiableOn
    (fun z hz ↦ by simpa [e] using hz), fun z hz ↦ ?_⟩
  have hz' : e.symm z ∈ e ⁻¹' U \ e ⁻¹' K := by simpa [e] using hz
  simpa [Function.comp_apply] using hG_eq hz'

end HilbertBallAndShell

/-! ### 2. Multivariate $L^p$ Bergman Banach Spaces $A^p(\Omega, \mu)$ & Exhaustion Hardy Spaces -/

section BergmanLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]

/-- Multivariate **$L^p$ Bergman space** $A^p(\Omega, \mu)$ as the `ℂ`-submodule of
`Lp ℂ p (μ.restrict Ω)` consisting of equivalence classes admitting a `ℂ`-differentiable
representative on `Ω`. -/
def bergmanLpSpace (p : ℝ≥0∞) (μ : Measure E) (Ω : Set E) :
    Submodule ℂ (Lp ℂ p (μ.restrict Ω)) where
  carrier := {u | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧ u =ᵐ[μ.restrict Ω] f}
  zero_mem' := ⟨0, differentiableOn_const 0, by simpa using Lp.coeFn_zero ℂ p (μ.restrict Ω)⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Explicit carrier description of `PaperLib.Complex.bergmanLpSpace`. -/
theorem bergmanLpSpace_def (p : ℝ≥0∞) (μ : Measure E) (Ω : Set E) :
    (bergmanLpSpace p μ Ω : Set (Lp ℂ p (μ.restrict Ω))) =
      {u : Lp ℂ p (μ.restrict Ω) | ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧ u =ᵐ[μ.restrict Ω] f} :=
  by rfl

@[grind =]
theorem mem_bergmanLpSpace_iff {p : ℝ≥0∞} {μ : Measure E} {Ω : Set E}
    {u : Lp ℂ p (μ.restrict Ω)} :
    u ∈ bergmanLpSpace p μ Ω ↔ ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧ u =ᵐ[μ.restrict Ω] f :=
  by rfl

/-- At exponent `p = 2`, `bergmanLpSpace 2 μ Ω` coincides with `bergmanSpace μ Ω`. -/
theorem bergmanLpSpace_two_eq (μ : Measure E) (Ω : Set E) :
    bergmanLpSpace 2 μ Ω = bergmanSpace μ Ω := by
  ext u; simp [mem_bergmanLpSpace_iff, mem_bergmanSpace_iff]

namespace BergmanLpSpace

variable {p : ℝ≥0∞} {μ : Measure E} {Ω : Set E}

/-- Canonical holomorphic representative on `Ω` of an element `u : bergmanLpSpace p μ Ω`. -/
def representative (u : bergmanLpSpace p μ Ω) : E → ℂ := u.property.choose

/-- `BergmanLpSpace.representative u` is `ℂ`-differentiable on `Ω`. -/
theorem differentiableOn_representative (u : bergmanLpSpace p μ Ω) :
    DifferentiableOn ℂ (representative u) Ω := u.property.choose_spec.1

/-- `BergmanLpSpace.representative u` agrees with `u` almost everywhere on `Ω`. -/
theorem coeFn_ae_eq_representative (u : bergmanLpSpace p μ Ω) :
    (u : Lp ℂ p (μ.restrict Ω)) =ᵐ[μ.restrict Ω] representative u := u.property.choose_spec.2

/-- Construct an element of `bergmanLpSpace p μ Ω` from a holomorphic `MemLp` function on `Ω`. -/
@[expose] def of (f : E → ℂ) (hf : DifferentiableOn ℂ f Ω) (hm : MemLp f p (μ.restrict Ω)) :
    bergmanLpSpace p μ Ω :=
  ⟨hm.toLp f, mem_bergmanLpSpace_iff.mpr ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- Any holomorphic function a.e. equal to `u` on open `Ω` agrees with `representative u` on `Ω`. -/
theorem eqOn_representative (hΩ : IsOpen Ω)
    [μ.IsAddHaarMeasure] {u : bergmanLpSpace p μ Ω} {f : E → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hu : (u : Lp ℂ p (μ.restrict Ω)) =ᵐ[μ.restrict Ω] f) :
    EqOn (representative u) f Ω :=
  Measure.eqOn_open_of_ae_eq ((coeFn_ae_eq_representative u).symm.trans hu) hΩ
    (differentiableOn_representative u).continuousOn hf.continuousOn

@[simp, grind =]
theorem representative_of (hΩ : IsOpen Ω)
    [μ.IsAddHaarMeasure] (f : E → ℂ) (hf : DifferentiableOn ℂ f Ω)
    (hm : MemLp f p (μ.restrict Ω)) {z : E} (hz : z ∈ Ω) :
    representative (of f hf hm) z = f z :=
  eqOn_representative hΩ hf hm.coeFn_toLp hz

private lemma norm_le_ball_Lp_norm [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [Fact (1 ≤ p)] {u : Lp ℂ p (μ.restrict Ω)} {f : E → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hu : u =ᵐ[μ.restrict Ω] f) {z : E} {r : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ Ω) :
    ‖f z‖ ≤ ((μ.real (ball (0 : E) r))⁻¹ *
      ((μ (ball (0 : E) r)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal) * ‖u‖ := by
  have hp : 1 ≤ p := Fact.out
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hpos : 0 < μ.real (ball z r) := Metric.measureReal_ball_pos μ z hr
  have hl1 : ‖f z‖ ≤ (μ.real (ball (0 : E) r))⁻¹ * ∫ w in ball z r, ‖f w‖ ∂μ := by
    rw [← Measure.addHaar_real_ball_center μ z r]
    calc ‖f z‖ = (μ.real (ball z r))⁻¹ * ‖∫ w in ball z r, f w ∂μ‖ := by
          rw [integral_ball_eq_measureReal_smul μ hf hball, norm_smul, Real.norm_eq_abs,
            abs_of_pos hpos, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (μ.real (ball z r))⁻¹ * ∫ w in ball z r, ‖f w‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hpos.le)
  have hle : μ.restrict (ball z r) ≤ μ.restrict Ω :=
    Measure.restrict_mono_set μ (ball_subset_closedBall.trans hball)
  have hfm : AEStronglyMeasurable f (μ.restrict (ball z r)) :=
    ((Lp.aestronglyMeasurable u).mono_measure hle).congr (hu.filter_mono (ae_mono hle))
  have hp_le : eLpNorm f p (μ.restrict (ball z r)) ≤ eLpNorm u p (μ.restrict Ω) :=
    (eLpNorm_congr_ae (hu.filter_mono (ae_mono hle))).symm.trans_le (eLpNorm_mono_measure _ hle)
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp hfm
  have hpow : ((μ.restrict (ball z r)) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) =
      μ (ball (0 : E) r) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
    simp [Measure.addHaar_ball_center]
  rw [hpow] at hbound
  have hexp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hptop
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hptop hp) (by positivity)
  have hone := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
    (ENNReal.rpow_ne_top_of_nonneg hexp_nn measure_ball_lt_top.ne))
    (hbound.trans (mul_le_mul hp_le le_rfl (by positivity) (by positivity)))
  rw [ENNReal.toReal_mul, ← Lp.norm_def] at hone
  refine hl1.trans ?_
  rw [(integral_norm_eq_lintegral_eNorm hfm).trans
    (congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm hfm).symm), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hone) (by positivity)

/-- Uniform compact-set pointwise bound on `bergmanLpSpace p μ Ω` for `1 ≤ p`. -/
theorem exists_norm_representative_le [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [Fact (1 ≤ p)] (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : bergmanLpSpace p μ Ω, ∀ z ∈ K, ‖representative u z‖ ≤ C * ‖u‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨(μ.real (ball (0 : E) r))⁻¹ *
    ((μ (ball (0 : E) r)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal, by positivity,
    fun u z hz ↦ norm_le_ball_Lp_norm (differentiableOn_representative u)
      (coeFn_ae_eq_representative u) hr ((closedBall_subset_cthickening hz r).trans hrΩ)⟩

private lemma uniformCauchySeqOn_of_cauchySeq [FiniteDimensional ℂ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] (hΩ : IsOpen Ω)
    {v : ℕ → Lp ℂ p (μ.restrict Ω)} {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) Ω) (hv : ∀ n, v n =ᵐ[μ.restrict Ω] f n)
    (hc : CauchySeq v) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    UniformCauchySeqOn f atTop K := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let C := (μ.real (ball (0 : E) r))⁻¹ *
    ((μ (ball (0 : E) r)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (C + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
  have hbound := norm_le_ball_Lp_norm ((hf m).sub (hf n))
    ((Lp.coeFn_sub _ _).trans ((hv m).sub (hv n))) hr
    ((closedBall_subset_cthickening hz r).trans hrΩ)
  rw [Pi.sub_apply, ← dist_eq_norm] at hbound
  calc dist (f m z) (f n z) ≤ C * ‖v m - v n‖ := hbound
    _ ≤ (C + 1) * dist (v m) (v n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- For every `1 ≤ p ≤ ∞`, `bergmanLpSpace p μ Ω` is closed in `Lp ℂ p (μ.restrict Ω)`. -/
theorem isClosed [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)]
    (hΩ : IsOpen Ω) : IsClosed (bergmanLpSpace p μ Ω : Set (Lp ℂ p (μ.restrict Ω))) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hvf using hv
  let g : E → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ Ω, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((uniformCauchySeqOn_of_cauchySeq hΩ hf hvf hlim.cauchySeq isCompact_singleton
      (singleton_subset_iff.mpr hz)).cauchySeq (mem_singleton z)).tendsto_limUnder
  have hg_diff : DifferentiableOn ℂ g Ω := fun z hz ↦ by
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
    have hunif : TendstoUniformlyOn f g atTop (ball z r) :=
      ((uniformCauchySeqOn_of_cauchySeq hΩ hf hvf hlim.cauchySeq (isCompact_closedBall z r)
        hcb).tendstoUniformlyOn_of_tendsto fun y hy ↦ hpoint y (hcb hy)).mono ball_subset_closedBall
    exact ((hunif.differentiableOn (Eventually.of_forall fun n ↦ (hf n).mono
      (ball_subset_closedBall.trans hcb)) isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨g, hg_diff, ?_⟩
  filter_upwards [hns_lim, ae_all_iff.mpr hvf, ae_restrict_mem hΩ.measurableSet] with z hz hzu hzΩ
  exact tendsto_nhds_unique hz
    (((hpoint z hzΩ).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)

/-- For every `1 ≤ p ≤ ∞`, `bergmanLpSpace p μ Ω` is a complete Banach space. -/
theorem completeSpace [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)]
    (hΩ : IsOpen Ω) : CompleteSpace (bergmanLpSpace p μ Ω) :=
  (isClosed hΩ).completeSpace_coe

instance instCompleteSpace [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [Fact (1 ≤ p)] [Fact (IsOpen Ω)] : CompleteSpace (bergmanLpSpace p μ Ω) :=
  completeSpace (Fact.out (p := IsOpen Ω))

end BergmanLpSpace

/-- Continuous `ℂ`-linear point evaluation functional on `bergmanLpSpace p μ Ω` (`1 ≤ p`). -/
def bergmanLpEvalCLM [FiniteDimensional ℂ E] [BorelSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) (z : E) :
    bergmanLpSpace p μ Ω →L[ℂ] ℂ :=
  @dite _ (z ∈ Ω) (Classical.propDecidable _) (fun hz ↦ LinearMap.mkContinuous
    { toFun := fun u ↦ BergmanLpSpace.representative u z
      map_add' := fun u v ↦
        BergmanLpSpace.eqOn_representative hΩ
          ((BergmanLpSpace.differentiableOn_representative u).add
            (BergmanLpSpace.differentiableOn_representative v))
          (by
            rw [Submodule.coe_add]
            exact (Lp.coeFn_add (u : Lp ℂ p (μ.restrict Ω)) v).trans
              ((BergmanLpSpace.coeFn_ae_eq_representative u).add
                (BergmanLpSpace.coeFn_ae_eq_representative v))) hz
      map_smul' := fun c u ↦ by
        simpa using BergmanLpSpace.eqOn_representative hΩ
          ((BergmanLpSpace.differentiableOn_representative u).const_smul c)
          (by
            rw [Submodule.coe_smul]
            exact (Lp.coeFn_smul c (u : Lp ℂ p (μ.restrict Ω))).trans
              ((BergmanLpSpace.coeFn_ae_eq_representative u).const_smul c)) hz }
    (BergmanLpSpace.exists_norm_representative_le (p := p) hΩ isCompact_singleton
      (singleton_subset_iff.mpr hz)).choose
    fun u ↦ (BergmanLpSpace.exists_norm_representative_le (p := p) hΩ
      isCompact_singleton (singleton_subset_iff.mpr hz)).choose_spec.2 u z (mem_singleton z))
    fun _ ↦ 0

/-- Explicit unfolding of `PaperLib.Complex.bergmanLpEvalCLM`. -/
theorem bergmanLpEvalCLM_def [FiniteDimensional ℂ E] [BorelSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) (z : E)
    (u : bergmanLpSpace p μ Ω) :
    bergmanLpEvalCLM p μ hΩ z u =
      @ite _ (z ∈ Ω) (Classical.propDecidable _) (BergmanLpSpace.representative u z) 0 := by
  unfold bergmanLpEvalCLM
  split_ifs <;> rfl

@[simp, grind =]
theorem bergmanLpEvalCLM_apply_of_mem [FiniteDimensional ℂ E] [BorelSpace E] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {z : E}
    (hz : z ∈ Ω) (u : bergmanLpSpace p μ Ω) :
    bergmanLpEvalCLM p μ hΩ z u = BergmanLpSpace.representative u z := by
  rw [bergmanLpEvalCLM_def]; simp [hz]

/-- Canonical **exhaustion Hardy space** membership predicate $f \in H^p(\Omega, \sigma)$ with
respect to an indexed family of boundary/level-set measures `σ : ι → Measure E`. -/
def MemExhaustionHardy {ι : Type*} (p : ℝ) (Ω : Set E) (σ : ι → Measure E) (f : E → ℂ) : Prop :=
  0 < p ∧ DifferentiableOn ℂ f Ω ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι,
    Integrable (fun z ↦ ‖f z‖ ^ p) (σ i) ∧ ∫ z, ‖f z‖ ^ p ∂(σ i) ≤ M

/-- Explicit unfolding of `PaperLib.Complex.MemExhaustionHardy`. -/
theorem memExhaustionHardy_def {ι : Type*} (p : ℝ) (Ω : Set E) (σ : ι → Measure E) (f : E → ℂ) :
    MemExhaustionHardy p Ω σ f = (0 < p ∧ DifferentiableOn ℂ f Ω ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι,
      Integrable (fun z ↦ ‖f z‖ ^ p) (σ i) ∧ ∫ z, ‖f z‖ ^ p ∂(σ i) ≤ M) := by rfl

@[grind =]
theorem memExhaustionHardy_iff {ι : Type*} {p : ℝ} {Ω : Set E} {σ : ι → Measure E} {f : E → ℂ} :
    MemExhaustionHardy p Ω σ f ↔ 0 < p ∧ DifferentiableOn ℂ f Ω ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι,
      Integrable (fun z ↦ ‖f z‖ ^ p) (σ i) ∧ ∫ z, ‖f z‖ ^ p ∂(σ i) ≤ M := by rfl

/-- Every bounded continuous function on `E` that is holomorphic on `Ω` belongs to
`MemExhaustionHardy p Ω σ` for any family of finite measures `σ` of total mass at most `C`. -/
theorem memExhaustionHardy_of_bounded [BorelSpace E] {ι : Type*} {p : ℝ} (hp : 0 < p)
    {Ω : Set E} {σ : ι → Measure E} [∀ i, IsFiniteMeasure (σ i)] {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hσ : ∀ i : ι, (σ i).real univ ≤ C)
    {f : E → ℂ} (hf_cont : Continuous f) (hf_holo : DifferentiableOn ℂ f Ω)
    (hf_bdd : ∀ z : E, ‖f z‖ ≤ B) :
    MemExhaustionHardy p Ω σ f := by
  refine ⟨hp, hf_holo, B ^ p * C, mul_nonneg (Real.rpow_nonneg hB p) hC, fun i ↦ ?_⟩
  have hg_cont : Continuous (fun z : E ↦ ‖f z‖ ^ p) := hf_cont.norm.rpow_const fun _ ↦ Or.inr hp.le
  have hg_bdd : ∀ z : E, ‖‖f z‖ ^ p‖ ≤ B ^ p := fun z ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hf_bdd z) hp.le
  refine ⟨Integrable.of_bound hg_cont.aestronglyMeasurable (B ^ p) (Eventually.of_forall hg_bdd),
    ?_⟩
  calc ∫ z, ‖f z‖ ^ p ∂(σ i)
      ≤ ∫ _, B ^ p ∂(σ i) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (integrable_const _) (Eventually.of_forall fun z ↦
            Real.rpow_le_rpow (norm_nonneg _) (hf_bdd z) hp.le)
    _ = (σ i).real univ * B ^ p := by simp [smul_eq_mul]
    _ ≤ C * B ^ p := mul_le_mul_of_nonneg_right (hσ i) (Real.rpow_nonneg hB p)
    _ = B ^ p * C := mul_comm _ _

end BergmanLp

/-! ### 3. Hörmander $L^2$ $\bar{\partial}$-Estimate & Ohsawa–Takegoshi $L^2$ Extension -/

section HormanderAndOhsawaTakegoshi

/-- **Hörmander weighted $L^2$ $\bar{\partial}$-existence on `EuclideanSpace ℂ (Fin n)`**:
on any pseudoconvex open set `Ω ⊆ EuclideanSpace ℂ (Fin n)` with a $C^2$ weight `φ` whose Levi
form is bounded below by `c(z) * ‖v‖^2` (`c > 0` continuous on `Ω`), every distributionally
`∂̄`-closed `(0, 1)`-family on the coordinate chart `e ⁻¹' Ω ⊆ Fin n → ℂ` with finite weighted
$L^2$ norm admits a distributional `∂̄`-primitive obeying Hörmander's weighted $L^2$ estimate. -/
theorem exists_hormander_l2_dbar_euclideanSpace {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsPseudoconvex Ω)
    {φ c : (Fin n → ℂ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω))
    (hc : ContinuousOn c ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω))
    (hc_pos : ∀ z ∈ (EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω, 0 < c z)
    (hlevi : ∀ z ∈ (EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω, ∀ v : Fin n → ℂ,
      c z * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {f : Fin n → (Fin n → ℂ) → ℂ}
    (hf_closed : IsWeakDelBarClosedOn volume ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω) f)
    (hf_int : IntegrableOn (fun z ↦ (∑ j : Fin n, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z))
      ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω) volume) :
    ∃ u : (Fin n → ℂ) → ℂ,
      HasWeakDelBarOn volume ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω) u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z))
        ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω) volume ∧
      ∫ z in (EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω, ‖u z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        ∫ z in (EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' Ω,
          (∑ j : Fin n, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂volume := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) := EuclideanSpace.equiv (Fin n) ℂ
  have hpre_eq : e.symm ⁻¹' Ω = e '' Ω := by
    ext z
    simp only [mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨e.symm z, h, e.apply_symm_apply z⟩,
      fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx⟩
  have hΩ' : IsPseudoconvex (e.symm ⁻¹' Ω) := by
    rw [hpre_eq]
    exact (isPseudoconvex_image_continuousLinearEquiv e).mpr hΩ
  exact exists_hasWeakDelBarOn_hormander_l2_of_isPseudoconvex hΩ' hφ hc hc_pos hlevi hf_closed
    hf_int

/-- **Product-disc base case of Ohsawa–Takegoshi $L^2$ extension (standard Lean axioms)**:
for `Ω = Metric.ball (0 : ℂ) R ×ˢ Ω'` (`0 < R`) and slice-independent weight `φ(w, z') = ψ(z')`,
the holomorphic pullback `F(w, z') = f(z')` extends `f` from `{0} ×ˢ Ω'` to `Ω` and attains
Błocki's constant `π * R ^ 2` with exact equality. -/
theorem exists_l2_extension_ball_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 < R) {Ω' : Set E}
    {ψ : E → ℝ} {f : E → ℂ} (hf_holo : DifferentiableOn ℂ f Ω')
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-ψ z')) Ω' μ) :
    ∃ F : ℂ × E → ℂ,
      DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R ×ˢ Ω') ∧
      (∀ z' ∈ Ω', F (0, z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-ψ z.2))
        (Metric.ball (0 : ℂ) R ×ˢ Ω') (volume.prod μ) ∧
      ∫ z in Metric.ball (0 : ℂ) R ×ˢ Ω', ‖F z‖ ^ 2 * Real.exp (-ψ z.2) ∂(volume.prod μ) =
        Real.pi * R ^ 2 * ∫ z' in Ω', ‖f z'‖ ^ 2 * Real.exp (-ψ z') ∂μ := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  refine ⟨fun z ↦ f z.2, hf_holo.comp differentiableOn_snd (fun _ hz ↦ hz.2),
    fun _ _ ↦ rfl, ?_, ?_⟩
  · have hball_lt : (volume : Measure ℂ) (Metric.ball (0 : ℂ) R) < ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    have h1 : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (volume.restrict (Metric.ball (0 : ℂ) R)) :=
      integrableOn_const hball_lt.ne
    have hprod := h1.mul_prod (hf_int : Integrable _ (μ.restrict Ω'))
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa [one_mul] using hprod
  · have hprod : ∫ z in Metric.ball (0 : ℂ) R ×ˢ Ω',
        (1 : ℝ) * (‖f z.2‖ ^ 2 * Real.exp (-ψ z.2)) ∂(volume.prod μ) =
        (∫ _ in Metric.ball (0 : ℂ) R, (1 : ℝ) ∂volume) *
          ∫ z' in Ω', ‖f z'‖ ^ 2 * Real.exp (-ψ z') ∂μ :=
      setIntegral_prod_mul (fun _ : ℂ ↦ (1 : ℝ)) (fun z' : E ↦ ‖f z'‖ ^ 2 * Real.exp (-ψ z'))
        (Metric.ball (0 : ℂ) R) Ω'
    have hvol : ∫ _ in Metric.ball (0 : ℂ) R, (1 : ℝ) ∂volume = Real.pi * R ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    simpa [one_mul, hvol] using hprod

/-- **Sharpness of normal-coordinate boundedness in Ohsawa–Takegoshi (standard Lean axioms)**:
on the unbounded pseudoconvex domain `Set.univ : Set ℂ` with zero plurisubharmonic weight, there
is no holomorphic function `F : ℂ → ℂ` satisfying `F 0 = 1` and
`Integrable (fun w ↦ ‖F w‖ ^ 2) volume`. -/
theorem not_exists_l2_extension_unbounded_plane :
    IsPseudoconvex (Set.univ : Set ℂ) ∧
    ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 1 ∧
      Integrable (fun w : ℂ ↦ ‖F w‖ ^ 2) (volume : Measure ℂ) := by
  refine ⟨isPseudoconvex_univ, ?_⟩
  rintro ⟨F, hF_diff, hF0, hF_int⟩
  have hmem : MemLp F 2 ((volume : Measure ℂ).restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact (memLp_two_iff_integrable_sq_norm hF_diff.continuous.aestronglyMeasurable).mpr hF_int
  let R : ℝ := ‖hmem.toLp F‖ + 1
  have hR_pos : 0 < R := by positivity
  have hbound := BergmanLpSpace.norm_le_ball_Lp_norm (E := ℂ) (μ := volume) (Ω := Set.univ)
    (p := 2) hF_diff.differentiableOn hmem.coeFn_toLp (z := (0 : ℂ)) hR_pos
    (subset_univ (closedBall (0 : ℂ) R))
  have hvol_real : volume.real (ball (0 : ℂ) R) = Real.pi * R ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  have hpow_real :
      ((volume (ball (0 : ℂ) R)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        Real.sqrt Real.pi * R := by
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hexp, Complex.volume_ball, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le, ENNReal.coe_toReal,
      NNReal.coe_real_pi, ← Real.sqrt_eq_rpow, show R ^ 2 * Real.pi = Real.pi * R ^ 2 by ring,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR_pos.le]
  rw [hF0, norm_one, hvol_real, hpow_real] at hbound
  have hpi_gt : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
  have hsimp : (Real.pi * R ^ 2)⁻¹ * (Real.sqrt Real.pi * R) * ‖hmem.toLp F‖ =
      ‖hmem.toLp F‖ / (Real.sqrt Real.pi * R) := by
    have hsqrt_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc (Real.pi * R ^ 2)⁻¹ * (Real.sqrt Real.pi * R) * ‖hmem.toLp F‖
        = ((Real.sqrt Real.pi * Real.sqrt Real.pi) * (R * R))⁻¹ *
            (Real.sqrt Real.pi * R) * ‖hmem.toLp F‖ := by rw [hsqrt_sq, sq]
      _ = ‖hmem.toLp F‖ / (Real.sqrt Real.pi * R) := by
          field_simp [hR_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hsimp] at hbound
  have hlt1 : ‖hmem.toLp F‖ / (Real.sqrt Real.pi * R) < 1 := by
    rw [div_lt_one (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hR_pos)]
    have h1 : R < Real.sqrt Real.pi * R := lt_mul_of_one_lt_left hR_pos hpi_gt
    dsimp [R] at h1 ⊢
    linarith [norm_nonneg (hmem.toLp F)]
  linarith

/-- **Ohsawa–Takegoshi–Błocki $L^2$ Extension Theorem**
(T. Ohsawa and K. Takegoshi, *Math. Z.* **195** (1987), 197–204, Theorem 1; sharp constant proved
by Z. Błocki, *Invent. Math.* **193** (2013), 149–158, Theorem 1):
let `E` be a finite-dimensional complex inner product space with additive Haar measure `μ`, let
`Ω ⊆ ℂ × E` be a pseudoconvex open set with `‖z.1‖ < R` (`0 < R`) for all `z ∈ Ω`, and let
`φ : ℂ × E → ℝ` be continuous and plurisubharmonic on `Ω`. For every holomorphic function
`f : E → ℂ` on the slice `Ω' = {z' : E | ((0 : ℂ), z') ∈ Ω}` satisfying
`IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (0, z'))) Ω' μ`, there exists a holomorphic
function `F : ℂ × E → ℂ` on `Ω` extending `f` from `{0} ×ˢ Ω'` with
`∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂(volume.prod μ) ≤
  Real.pi * R ^ 2 * ∫ z' in Ω', ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')) ∂μ`. -/
theorem ohsawa_takegoshi_l2_extension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set (ℂ × E)} (hΩ : IsPseudoconvex Ω) {R : ℝ} (hR : 0 < R)
    (hΩ_slice : ∀ z ∈ Ω, ‖z.1‖ < R)
    {φ : ℂ × E → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : E → ℂ} (hf_holo : DifferentiableOn ℂ f {z' : E | ((0 : ℂ), z') ∈ Ω})
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')))
      {z' : E | ((0 : ℂ), z') ∈ Ω} μ) :
    ∃ F : ℂ × E → ℂ,
      DifferentiableOn ℂ F Ω ∧
      (∀ z' : E, ((0 : ℂ), z') ∈ Ω → F (0, z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω (volume.prod μ) ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂(volume.prod μ) ≤
        Real.pi * R ^ 2 *
          ∫ z' in {z' : E | ((0 : ℂ), z') ∈ Ω}, ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')) ∂μ :=
  PaperLib.SeveralComplexVariables.ohsawa_takegoshi_l2_extension_proof μ hΩ hR hΩ_slice hφ_cont
    hφ_psh hf_holo hf_int

/-- **Shifted-hyperplane Ohsawa–Takegoshi $L^2$ extension** from `{w₀} ×ˢ Ω_{w₀}'` (`w₀ ∈ ℂ`)
under `∀ z ∈ Ω, ‖z.1 - w₀‖ < R`. -/
theorem exists_l2_extension_hyperplane_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set (ℂ × E)} (hΩ : IsPseudoconvex Ω) (w₀ : ℂ) {R : ℝ} (hR : 0 < R)
    (hΩ_slice : ∀ z ∈ Ω, ‖z.1 - w₀‖ < R)
    {φ : ℂ × E → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : E → ℂ} (hf_holo : DifferentiableOn ℂ f {z' : E | (w₀, z') ∈ Ω})
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (w₀, z')))
      {z' : E | (w₀, z') ∈ Ω} μ) :
    ∃ F : ℂ × E → ℂ,
      DifferentiableOn ℂ F Ω ∧
      (∀ z' : E, (w₀, z') ∈ Ω → F (w₀, z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω (volume.prod μ) ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂(volume.prod μ) ≤
        Real.pi * R ^ 2 *
          ∫ z' in {z' : E | (w₀, z') ∈ Ω}, ‖f z'‖ ^ 2 * Real.exp (-φ (w₀, z')) ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let shift : ℂ × E := (w₀, 0)
  let τ : ℂ × E → ℂ × E := fun z ↦ z + shift
  let Ω₀ : Set (ℂ × E) := τ ⁻¹' Ω
  have hτ_cont : Continuous τ := continuous_id.add continuous_const
  obtain ⟨hΩ_open, ψ_exh, hψ_cont, hψ_psh, hψ_cpt⟩ := hΩ
  have hΩ₀_open : IsOpen Ω₀ := hΩ_open.preimage hτ_cont
  have hΩ₀_psc : IsPseudoconvex Ω₀ := by
    refine ⟨hΩ₀_open, ψ_exh ∘ τ, hψ_cont.comp hτ_cont.continuousOn (fun _ hz ↦ hz),
      ?_, fun c ↦ ?_⟩
    · exact hψ_psh.comp_continuousLinearMap_add_const (ContinuousLinearMap.id ℂ (ℂ × E)) shift
    · have himg : {z ∈ Ω₀ | (ψ_exh ∘ τ) z ≤ c} =
          (fun y ↦ y - shift) '' {y ∈ Ω | ψ_exh y ≤ c} := by
        ext z; simp only [Set.mem_ofPred_eq, Function.comp_apply, mem_image]
        refine ⟨fun h ↦ ⟨z + shift, h, by abel⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        simpa [Ω₀, τ, sub_add_cancel] using hy
      rw [himg]
      exact (hψ_cpt c).image (continuous_id.sub continuous_const)
  have hslice₀ : ∀ z ∈ Ω₀, ‖z.1‖ < R := fun z hz ↦ by simpa [shift] using hΩ_slice (z + shift) hz
  have hφ₀_cont : ContinuousOn (φ ∘ τ) Ω₀ :=
    hφ_cont.comp hτ_cont.continuousOn (fun _ hz ↦ hz)
  have hφ₀_psh : IsPlurisubharmonicOn (fun z ↦ ((φ ∘ τ) z : EReal)) Ω₀ :=
    hφ_psh.comp_continuousLinearMap_add_const (ContinuousLinearMap.id ℂ (ℂ × E)) shift
  have hslice_set : {z' : E | ((0 : ℂ), z') ∈ Ω₀} = {z' : E | (w₀, z') ∈ Ω} := by
    ext z'; simp [Ω₀, τ, shift]
  obtain ⟨F₀, hF₀_holo, hF₀_eq, hF₀_int, hF₀_le⟩ :=
    ohsawa_takegoshi_l2_extension μ hΩ₀_psc hR hslice₀ hφ₀_cont hφ₀_psh
      (by simpa [hslice_set] using hf_holo) (by simpa [hslice_set, τ, shift] using hf_int)
  let F : ℂ × E → ℂ := fun y ↦ F₀ (y - shift)
  have hsub_eq : (fun y : ℂ × E ↦ y - shift) = Prod.map (fun x : ℂ ↦ x - w₀) id := by
    ext ⟨w, z'⟩ <;> simp [shift]
  have hmp : MeasurePreserving (fun y : ℂ × E ↦ y - shift) (volume.prod μ) (volume.prod μ) := by
    rw [hsub_eq]
    exact (measurePreserving_sub_right volume w₀).prod (MeasurePreserving.id μ)
  have hmeas_emb : MeasurableEmbedding (fun y : ℂ × E ↦ y - shift) :=
    (Homeomorph.subRight shift).measurableEmbedding
  have hpre_Ω₀ : (fun y : ℂ × E ↦ y - shift) ⁻¹' Ω₀ = Ω := by ext y; simp [Ω₀, τ, sub_add_cancel]
  refine ⟨F, hF₀_holo.comp (differentiable_id.sub (differentiable_const shift)).differentiableOn
    (fun y hy ↦ by simp [Ω₀, τ, sub_add_cancel, hy]), fun z' hz' ↦ ?_, ?_, ?_⟩
  · have hz'₀ : ((0 : ℂ), z') ∈ Ω₀ := by simpa [Ω₀, τ, shift] using hz'
    have hsub : (w₀, z') - shift = ((0 : ℂ), z') := by ext <;> simp [shift]
    simpa [F, hsub] using hF₀_eq z' hz'₀
  · have hint' := (hmp.integrableOn_comp_preimage hmeas_emb).mpr hF₀_int
    rw [hpre_Ω₀] at hint'
    refine hint'.congr_fun (fun y _ ↦ ?_) hΩ_open.measurableSet
    simp [F, Function.comp_apply, τ, sub_add_cancel]
  · have hint_eq := hmp.setIntegral_preimage_emb hmeas_emb
      (fun z : ℂ × E ↦ ‖F₀ z‖ ^ 2 * Real.exp (-(φ ∘ τ) z)) Ω₀
    rw [hpre_Ω₀] at hint_eq
    have hlhs : ∫ y in Ω, ‖F y‖ ^ 2 * Real.exp (-φ y) ∂(volume.prod μ) =
        ∫ z in Ω₀, ‖F₀ z‖ ^ 2 * Real.exp (-(φ ∘ τ) z) ∂(volume.prod μ) := by
      rw [← hint_eq]
      exact setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ by simp [F, τ, sub_add_cancel]
    rw [hlhs]
    simpa [hslice_set, τ, shift] using hF₀_le

/-- **Planar weighted $L^2$ point-evaluation extension**: for every open set `Ω ⊆ ℂ` contained in
`Metric.ball w₀ R` (`0 < R`), every `w₀ ∈ Ω`, and every continuous subharmonic weight `φ : ℂ → ℝ`
on `Ω`, there exists a holomorphic function `g : ℂ → ℂ` on `Ω` with `g w₀ = 1` and
`∫ w in Ω, ‖g w‖ ^ 2 * Real.exp (-φ w) ∂volume ≤ Real.pi * R ^ 2 * Real.exp (-φ w₀)`. -/
theorem exists_planar_holomorphic_l2_point_eval {Ω : Set ℂ} (hΩ : IsOpen Ω) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Ω) {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.ball w₀ R)
    {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : IsPlurisubharmonicOn (fun w ↦ (φ w : EReal)) Ω) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g Ω ∧
      g w₀ = 1 ∧
      IntegrableOn (fun w ↦ ‖g w‖ ^ 2 * Real.exp (-φ w)) Ω volume ∧
      ∫ w in Ω, ‖g w‖ ^ 2 * Real.exp (-φ w) ∂volume ≤ Real.pi * R ^ 2 * Real.exp (-φ w₀) := by
  let E0 := PiLp 2 (fun _ : Fin 0 ↦ ℂ)
  let μ0 : Measure E0 := piLpMeasure (fun _ : Fin 0 ↦ (volume : Measure ℂ))
  have hμ0_eq : μ0 = Measure.dirac 0 := by
    ext s hs
    dsimp only [μ0]
    rw [piLpMeasure_def]
    change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ)).map
      (MeasurableEquiv.toLp 2 (∀ _ : Fin 0, ℂ)) s) = Measure.dirac (0 : E0) s
    rw [(MeasurableEquiv.toLp 2 (∀ _ : Fin 0, ℂ)).map_apply s]
    by_cases h0 : (0 : E0) ∈ s
    · have hs_univ : s = Set.univ := eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x 0]
      subst hs_univ
      simp
    · have hs_empty : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim x 0 ▸ hx)
      subst hs_empty
      simp
  let Ω₂ : Set (ℂ × E0) := Ω ×ˢ (Set.univ : Set E0)
  have hpre_fst : (ContinuousLinearMap.fst ℂ ℂ E0) ⁻¹' Ω = Ω₂ := by ext z; simp [Ω₂]
  obtain ⟨_, ψ₁, hψ₁_cont, hψ₁_psh, hψ₁_cpt⟩ := isPseudoconvex_of_isOpen_complex hΩ
  have hΩ₂_psc : IsPseudoconvex Ω₂ := by
    refine ⟨hΩ.prod isOpen_univ, fun z ↦ ψ₁ z.1,
      hψ₁_cont.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1), ?_, fun c ↦ ?_⟩
    · have hp := hψ₁_psh.comp_continuousLinearMap (ContinuousLinearMap.fst ℂ ℂ E0)
      rwa [hpre_fst] at hp
    · have hset : {z ∈ Ω₂ | ψ₁ z.1 ≤ c} = {w ∈ Ω | ψ₁ w ≤ c} ×ˢ (Set.univ : Set E0) := by
        ext z; simp [Ω₂]
      rw [hset]
      exact (hψ₁_cpt c).prod isCompact_univ
  have hslice : ∀ z ∈ Ω₂, ‖z.1 - w₀‖ < R := fun z hz ↦ by
    simpa [mem_ball, dist_eq_norm] using hΩ_sub hz.1
  let φ₂ : ℂ × E0 → ℝ := fun z ↦ φ z.1
  have hφ₂_cont : ContinuousOn φ₂ Ω₂ := hφ_cont.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hφ₂_psh : IsPlurisubharmonicOn (fun z ↦ (φ₂ z : EReal)) Ω₂ := by
    have hp := hφ_psh.comp_continuousLinearMap (ContinuousLinearMap.fst ℂ ℂ E0)
    rwa [hpre_fst] at hp
  have hslice_univ : {z' : E0 | (w₀, z') ∈ Ω₂} = Set.univ := by ext z'; simp [Ω₂, hw₀]
  obtain ⟨F₂, hF₂_holo, hF₂_eq, hF₂_int, hF₂_le⟩ :=
    exists_l2_extension_hyperplane_shift μ0 hΩ₂_psc w₀ hR hslice hφ₂_cont hφ₂_psh
      (f := fun _ ↦ 1) (differentiableOn_const 1)
      (by simp [hslice_univ, hμ0_eq])
  let ι0 : ℂ ≃ₜ ℂ × E0 := (Homeomorph.prodUnique ℂ E0).symm
  have hι0_apply : ∀ w : ℂ, ι0 w = (w, 0) := fun w ↦ Prod.ext rfl (Subsingleton.elim _ _)
  let g : ℂ → ℂ := fun w ↦ F₂ (w, 0)
  have hg_holo : DifferentiableOn ℂ g Ω :=
    hF₂_holo.comp (differentiable_id.prodMk (differentiable_const (0 : E0))).differentiableOn
      (fun w hw ↦ ⟨hw, mem_univ _⟩)
  have hg_w₀ : g w₀ = 1 := hF₂_eq 0 ⟨hw₀, mem_univ 0⟩
  have hmap_fst : MeasurePreserving ι0 (volume : Measure ℂ) ((volume : Measure ℂ).prod μ0) := by
    refine ⟨ι0.measurable, ?_⟩
    have hfun : (ι0 : ℂ → ℂ × E0) = fun w ↦ (w, (0 : E0)) := funext hι0_apply
    rw [hfun]; simp [hμ0_eq, Measure.prod_dirac]
  have hemb_fst : MeasurableEmbedding ι0 := ι0.measurableEmbedding
  have hpre_Ω₂ : ι0 ⁻¹' Ω₂ = Ω := by ext w; simp [hι0_apply, Ω₂]
  have hg_int : IntegrableOn (fun w : ℂ ↦ ‖g w‖ ^ 2 * Real.exp (-φ w)) Ω volume := by
    have h1 := (hmap_fst.integrableOn_comp_preimage hemb_fst).mpr hF₂_int
    rw [hpre_Ω₂] at h1
    exact h1.congr_fun (fun w _ ↦ by simp [Function.comp_apply, hι0_apply, g, φ₂])
      hΩ.measurableSet
  have hg_le : ∫ w in Ω, ‖g w‖ ^ 2 * Real.exp (-φ w) ∂volume ≤
      Real.pi * R ^ 2 * Real.exp (-φ w₀) := by
    have heq := hmap_fst.setIntegral_preimage_emb hemb_fst
      (fun z : ℂ × E0 ↦ ‖F₂ z‖ ^ 2 * Real.exp (-φ₂ z)) Ω₂
    rw [hpre_Ω₂] at heq
    have hlhs : ∫ w in Ω, ‖g w‖ ^ 2 * Real.exp (-φ w) ∂volume =
        ∫ z in Ω₂, ‖F₂ z‖ ^ 2 * Real.exp (-φ₂ z) ∂((volume : Measure ℂ).prod μ0) := by
      rw [← heq]
      exact setIntegral_congr_fun hΩ.measurableSet fun w _ ↦ by simp [hι0_apply, g, φ₂]
    have hrhs : ∫ z' in {z' : E0 | (w₀, z') ∈ Ω₂},
        Real.exp (-φ₂ (w₀, z')) ∂μ0 = Real.exp (-φ w₀) := by
      rw [hslice_univ]; simp [φ₂, hμ0_eq, Measure.real]
    rw [hlhs]
    simpa [hrhs] using hF₂_le
  exact ⟨g, hg_holo, hg_w₀, hg_int, hg_le⟩

/-- **Błocki's planar Bergman kernel lower bound**: for every open set `Ω ⊆ ℂ` contained in
`Metric.ball w₀ R` (`0 < R`) and every `w₀ ∈ Ω`,
`(Real.pi * R ^ 2)⁻¹ ≤ (bergmanKernel volume Ω w₀ w₀).re`. -/
theorem inv_pi_mul_sq_le_re_bergmanKernel_self {Ω : Set ℂ} (hΩ : IsOpen Ω) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Ω) {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.ball w₀ R) :
    (Real.pi * R ^ 2)⁻¹ ≤ (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re := by
  obtain ⟨g, hg_holo, hg_w₀, hg_int, hg_le⟩ :=
    exists_planar_holomorphic_l2_point_eval hΩ hw₀ hR hΩ_sub
      (φ := fun _ ↦ 0) continuousOn_const (isPlurisubharmonicOn_coe_const 0 Ω)
  simp only [neg_zero, Real.exp_zero, mul_one] at hg_int hg_le
  have hgm : MemLp g 2 ((volume : Measure ℂ).restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm
      (hg_holo.continuousOn.aestronglyMeasurable hΩ.measurableSet)).mpr hg_int
  have hkm : MemLp (fun z ↦ bergmanKernel (volume : Measure ℂ) Ω z w₀) 2
      ((volume : Measure ℂ).restrict Ω) :=
    memLp_bergmanKernel_left hΩ hw₀
  have hrep := integral_bergmanKernel_mul_eq (μ := (volume : Measure ℂ)) hΩ hw₀ hg_holo hgm
  let uk := hkm.toLp (fun z ↦ bergmanKernel (volume : Measure ℂ) Ω z w₀)
  let ug := hgm.toLp g
  have hinner_eq : inner ℂ uk ug = 1 := by
    rw [L2.inner_def]
    have hcongr : ∫ z, inner ℂ (uk z) (ug z) ∂(volume.restrict Ω) =
        ∫ z in Ω, bergmanKernel (volume : Measure ℂ) Ω w₀ z * g z ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hkm.coeFn_toLp, hgm.coeFn_toLp] with z hkz hgz
      rw [hkz, hgz, RCLike.inner_apply, ← bergmanKernel_conj_symm, mul_comm]
    rw [hcongr, hrep, hg_w₀]
  have hcs : (1 : ℝ) ≤ ‖uk‖ ^ 2 * ‖ug‖ ^ 2 := by
    have h1 : (1 : ℝ) = ‖inner ℂ uk ug‖ ^ 2 := by rw [hinner_eq, norm_one, one_pow]
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm uk ug) 2
  have hug_sq : ‖ug‖ ^ 2 = ∫ w in Ω, ‖g w‖ ^ 2 ∂volume := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (hgm.coeFn_toLp.mono fun w hw ↦ by
      dsimp only; rw [hw, ← norm_sq_eq_re_inner (𝕜 := ℂ)])
  have huk_sq : ‖uk‖ ^ 2 = (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re := by
    have h0 : ‖uk‖ ^ 2 = ∫ z in Ω, ‖bergmanKernel (volume : Measure ℂ) Ω z w₀‖ ^ 2 ∂volume := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (hkm.coeFn_toLp.mono fun z hz ↦ by
        dsimp only; rw [hz, ← norm_sq_eq_re_inner (𝕜 := ℂ)])
    have hrep_k := integral_bergmanKernel_mul_eq (μ := (volume : Measure ℂ)) hΩ hw₀
      (differentiableOn_bergmanKernel_left hΩ hw₀) hkm
    have hint_eq : ∫ z in Ω, ‖bergmanKernel (volume : Measure ℂ) Ω z w₀‖ ^ 2 ∂volume =
        (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re := by
      have hc : (∫ z in Ω, bergmanKernel (volume : Measure ℂ) Ω w₀ z *
          bergmanKernel (volume : Measure ℂ) Ω z w₀ ∂volume).re =
          (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re := congrArg Complex.re hrep_k
      rw [← hc]
      have hre_int : (∫ z in Ω, bergmanKernel (volume : Measure ℂ) Ω w₀ z *
          bergmanKernel (volume : Measure ℂ) Ω z w₀ ∂volume).re =
          ∫ z in Ω, (bergmanKernel (volume : Measure ℂ) Ω w₀ z *
            bergmanKernel (volume : Measure ℂ) Ω z w₀).re ∂volume := by
        have hint_prod : IntegrableOn (fun z ↦ bergmanKernel (volume : Measure ℂ) Ω w₀ z *
            bergmanKernel (volume : Measure ℂ) Ω z w₀) Ω volume := by
          refine (Integrable.mono' (g := fun z ↦ ‖bergmanKernel (volume : Measure ℂ) Ω z w₀‖ ^ 2)
            ((memLp_two_iff_integrable_sq_norm hkm.aestronglyMeasurable).mp hkm) ?_ ?_)
          · exact (continuous_star.comp_aestronglyMeasurable hkm.aestronglyMeasurable).congr
              (Eventually.of_forall fun z ↦
                (bergmanKernel_conj_symm (volume : Measure ℂ) Ω z w₀).symm)
              |>.mul hkm.aestronglyMeasurable
          · exact Eventually.of_forall fun z ↦ by
              rw [norm_mul, bergmanKernel_conj_symm (volume : Measure ℂ) Ω z w₀,
                Complex.norm_conj, ← sq]
        exact (Complex.reCLM.integral_comp_comm hint_prod).symm
      rw [hre_int]
      refine setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ ?_
      rw [bergmanKernel_conj_symm (volume : Measure ℂ) Ω z w₀, mul_comm,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact h0.trans hint_eq
  have hprod_le :
      (1 : ℝ) ≤ (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re * (Real.pi * R ^ 2) := by
    calc (1 : ℝ) ≤ ‖uk‖ ^ 2 * ‖ug‖ ^ 2 := hcs
      _ = (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re * ∫ w in Ω, ‖g w‖ ^ 2 ∂volume := by
            rw [huk_sq, hug_sq]
      _ ≤ (bergmanKernel (volume : Measure ℂ) Ω w₀ w₀).re * (Real.pi * R ^ 2) :=
            mul_le_mul_of_nonneg_left hg_le (re_bergmanKernel_self_nonneg volume Ω w₀)
  have hpiR : 0 < Real.pi * R ^ 2 := by positivity
  rwa [inv_eq_one_div, div_le_iff₀ hpiR]

end HormanderAndOhsawaTakegoshi

end PaperLib.Complex
