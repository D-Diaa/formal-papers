module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Data.Matrix.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Coercivity of Convex Sublevel Sets and Row-Stochastic Distributed Gradient Contractions

Finite-dimensional sublevel compactness for convex functions with nonempty bounded global minimizer
sets (Bertsekas, *Nonlinear Programming*, Proposition B.9), row-stochastic squared-norm Jensen
inequalities, one-step strongly convex smooth gradient contraction bounds, and block-maximum
metric contractions for synchronous Decentralized Gradient Descent (`dgdBlockOp`) and
Adapt-Then-Combine Decentralized Gradient Descent (`dgdAtcBlockOp`).

## Main declarations

* `PaperLib.Optimization.isBounded_sublevel_of_isBounded_minSet`,
  `PaperLib.Optimization.isCompact_sublevel_of_isBounded_minSet`,
  `PaperLib.Optimization.exists_isMinOn_univ_of_isCompact_sublevel`: boundedness and compactness of
  every sublevel set `{x | f x ≤ c}` of a continuous convex function on a finite-dimensional real
  normed space from a nonempty bounded minimizer set, and global minimizer existence from a single
  compact sublevel set.
* `PaperLib.Optimization.norm_sum_smul_le_of_nonneg`,
  `PaperLib.Optimization.norm_sum_smul_sq_le_of_sum_eq_one`: triangle and row-stochastic
  squared-norm Jensen inequalities for finite nonnegative convex combinations in real seminormed
  spaces.
* `PaperLib.Optimization.norm_grad_sub_sq_le_mul_inner`,
  `PaperLib.Optimization.norm_sub_smul_grad_sub_sq_le`,
  `PaperLib.Optimization.sq_sub_mul_le_sub_mul_grad_step`,
  `PaperLib.Optimization.sub_mul_grad_step_nonneg`,
  `PaperLib.Optimization.sub_mul_grad_step_lt_one`,
  `PaperLib.Optimization.sub_mul_grad_step_mem_Ico`: Baillon–Haddad gradient cocoercivity, one-step
  squared gradient contraction
  `‖(x - y) - γ • (g x - g y)‖ ^ 2 ≤ (1 - γ * μ * (2 - γ * L)) * ‖x - y‖ ^ 2`, and `[0, 1)` factor
  bounds on nontrivial real inner product spaces.
* `PaperLib.Optimization.dgdBlockOp`, `PaperLib.Optimization.dgdAtcBlockOp`,
  `PaperLib.Optimization.dgdBlockRate`, `PaperLib.Optimization.dgdAtcBlockRate`,
  `PaperLib.Optimization.dgdBlockRate_nonneg`, `PaperLib.Optimization.dgdBlockRate_lt_one`,
  `PaperLib.Optimization.dgdBlockRate_pos_of_exists_diag_lt_one`,
  `PaperLib.Optimization.dgdBlockRate_pos_of_diag_lt_one`,
  `PaperLib.Optimization.dist_dgdBlockOp_le`,
  `PaperLib.Optimization.existsUnique_fixedPoint_dgdBlockOp`,
  `PaperLib.Optimization.dgdAtcBlockRate_nonneg`, `PaperLib.Optimization.dgdAtcBlockRate_lt_one`,
  `PaperLib.Optimization.dist_dgdAtcBlockOp_le`,
  `PaperLib.Optimization.existsUnique_fixedPoint_dgdAtcBlockOp`: block-maximum contractions and
  Banach fixed-point existence/uniqueness on `ι → H` under delay-free step-size bounds.
* `PaperLib.Optimization.not_isBounded_sublevel_exp_neg`,
  `PaperLib.Optimization.not_isBounded_sublevel_max_zero`: sharpness counterexamples for the
  nonemptiness and boundedness hypotheses of Bertsekas Proposition B.9.

## References

* D. P. Bertsekas, *Nonlinear Programming*, 2nd ed., Athena Scientific, Belmont, MA, 1999
  (Proposition B.9).
* A. Auslender and M. Teboulle, *Asymptotic Cones and Functions in Optimization and Variational
  Inequalities*, Springer-Verlag, New York, 2003 (DOI `10.1007/b97594`).
* K. Yuan, Q. Ling, and W. Yin, "On the Convergence of Decentralized Gradient Descent",
  *SIAM J. Optim.* 26(3):1835–1854, 2016 (DOI `10.1137/130943170`).
* J. N. Tsitsiklis, D. P. Bertsekas, and M. Athans, "Distributed asynchronous deterministic and
  stochastic gradient optimization algorithms", *IEEE Trans. Autom. Control*, 1986
  (DOI `10.1109/tac.1986.1104412`).
-/

public section

open Metric Set
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### Sublevel compactness of convex functions from bounded minimizer sets -/

section SublevelCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bertsekas Proposition B.9 (boundedness form):** on a finite-dimensional real normed space,
if a continuous convex function `f : E → ℝ` has a nonempty and bounded set of global minimizers on
`Set.univ`, then every sublevel set `{x : E | f x ≤ c}` is bounded. -/
theorem isBounded_sublevel_of_isBounded_minSet {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (hne : {x : E | IsMinOn f Set.univ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) (c : ℝ) :
    Bornology.IsBounded {x : E | f x ≤ c} := by
  by_cases hsub : Subsingleton E
  · exact (isBounded_closedBall (x := 0) (r := 0)).subset fun y _ ↦ by
      simp [Subsingleton.elim y 0]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
    let r : ℝ := max R 0 + 1
    have hr_pos : 0 < r := by positivity
    have hR_lt_r : R < r := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
    have hS_ne : (sphere x₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr_pos.le
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere x₀ r).exists_isMinOn hS_ne hcont.continuousOn
    have hw₀_gt : f x₀ < f w₀ := by
      by_contra hle
      push Not at hle
      have hw₀_isMin : w₀ ∈ {x : E | IsMinOn f Set.univ x} := fun z hz ↦
        hle.trans (hx₀ hz)
      have hw₀_ball : dist w₀ x₀ ≤ R := mem_closedBall.mp (hR hw₀_isMin)
      have hw₀_sph : dist w₀ x₀ = r := mem_sphere.mp hw₀_mem
      linarith
    let δ : ℝ := f w₀ - f x₀
    have hδ_pos : 0 < δ := sub_pos.mpr hw₀_gt
    let B : ℝ := max r (r * max 0 (c - f x₀) / δ)
    refine (isBounded_closedBall (x := x₀) (r := B)).subset fun y hy ↦ ?_
    rw [mem_ofPred_eq] at hy
    rw [mem_closedBall, dist_eq_norm]
    by_cases hyr : ‖y - x₀‖ ≤ r
    · exact hyr.trans (le_max_left _ _)
    · push Not at hyr
      have hyn_pos : 0 < ‖y - x₀‖ := hr_pos.trans hyr
      let t : ℝ := r / ‖y - x₀‖
      have ht_pos : 0 < t := div_pos hr_pos hyn_pos
      have ht_lt_one : t < 1 := (div_lt_one hyn_pos).mpr hyr
      let w : E := (1 - t) • x₀ + t • y
      have hw_sub : w - x₀ = t • (y - x₀) := by
        dsimp only [w]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hw_mem : w ∈ sphere x₀ r := by
        rw [mem_sphere, dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact div_mul_cancel₀ r hyn_pos.ne'
      have hconv := hf.2 (mem_univ x₀) (mem_univ y) (sub_nonneg.mpr ht_lt_one.le) ht_pos.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      have hw_ge : f w₀ ≤ f w := hw₀_min hw_mem
      have hδ_le : δ ≤ t * max 0 (c - f x₀) := by
        have hstep : δ ≤ t * (c - f x₀) := by
          dsimp only [δ, w] at hw_ge ⊢
          nlinarith
        exact hstep.trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) ht_pos.le)
      have hmul : δ * ‖y - x₀‖ ≤ r * max 0 (c - f x₀) := by
        have h1 := mul_le_mul_of_nonneg_right hδ_le hyn_pos.le
        rwa [show t * max 0 (c - f x₀) * ‖y - x₀‖ = (r / ‖y - x₀‖) * ‖y - x₀‖ * max 0 (c - f x₀)
          by ring, div_mul_cancel₀ r hyn_pos.ne'] at h1
      exact ((le_div_iff₀' hδ_pos).mpr hmul).trans (le_max_right _ _)

/-- **Bertsekas Proposition B.9 (compactness form):** on a finite-dimensional real normed space,
if a continuous convex function `f : E → ℝ` has a nonempty and bounded set of global minimizers on
`Set.univ`, then every sublevel set `{x : E | f x ≤ c}` is compact. -/
theorem isCompact_sublevel_of_isBounded_minSet {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (hne : {x : E | IsMinOn f Set.univ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : E | IsMinOn f Set.univ x}) (c : ℝ) :
    IsCompact {x : E | f x ≤ c} :=
  isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const)
    (isBounded_sublevel_of_isBounded_minSet hf hcont hne hbdd c)

end SublevelCompactness

/-- Weierstrass global minimizer existence from a single compact sublevel set: if `{x | L x ≤ L z₀}`
is compact and `L` is continuous on `{x | L x ≤ L z₀}`, then `L` attains a global minimum on
`Set.univ`. -/
theorem exists_isMinOn_univ_of_isCompact_sublevel {E' : Type*} [TopologicalSpace E'] {L : E' → ℝ}
    {z₀ : E'} (hcomp : IsCompact {x : E' | L x ≤ L z₀})
    (hcont : ContinuousOn L {x : E' | L x ≤ L z₀}) :
    ∃ xStar : E', IsMinOn L Set.univ xStar := by
  let S : Set E' := {x : E' | L x ≤ L z₀}
  have hz₀ : z₀ ∈ S := show L z₀ ≤ L z₀ from le_rfl
  obtain ⟨xStar, hxStarS, hminS⟩ := hcomp.exists_isMinOn ⟨z₀, hz₀⟩ hcont
  refine ⟨xStar, fun y _ ↦ ?_⟩
  by_cases hy : L y ≤ L z₀
  · exact hminS hy
  · push Not at hy
    exact (show L xStar ≤ L z₀ from hxStarS).trans hy.le

/-! ### Row-stochastic norm and squared-norm Jensen inequalities -/

section RowStochasticJensen

variable {ι H : Type*} [Fintype ι] [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Triangle inequality for nonnegative scalar combinations in a real seminormed space:
`‖∑ j, w j • v j‖ ≤ ∑ j, w j * ‖v j‖`. -/
theorem norm_sum_smul_le_of_nonneg {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (v : ι → H) :
    ‖∑ j, w j • v j‖ ≤ ∑ j, w j * ‖v j‖ :=
  (norm_sum_le Finset.univ fun j ↦ w j • v j).trans <|
    Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw j)]

/-- **Row-stochastic squared-norm Jensen inequality:** for nonnegative weights `w : ι → ℝ` with
`∑ j, w j = 1`, `‖∑ j, w j • v j‖ ^ 2 ≤ ∑ j, w j * ‖v j‖ ^ 2`. -/
theorem norm_sum_smul_sq_le_of_sum_eq_one {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (v : ι → H) :
    ‖∑ j, w j • v j‖ ^ 2 ≤ ∑ j, w j * ‖v j‖ ^ 2 := by
  have htri : ‖∑ j, w j • v j‖ ^ 2 ≤ (∑ j, w j * ‖v j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_smul_le_of_nonneg hw v) 2
  let m : ℝ := ∑ j, w j * ‖v j‖
  have hvar_nonneg : 0 ≤ ∑ j, w j * (‖v j‖ - m) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)
  have hvar_eq : ∑ j, w j * (‖v j‖ - m) ^ 2 = (∑ j, w j * ‖v j‖ ^ 2) - m ^ 2 := by
    have hexp : ∀ j, w j * (‖v j‖ - m) ^ 2 =
        w j * ‖v j‖ ^ 2 - 2 * m * (w j * ‖v j‖) + m ^ 2 * w j := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    dsimp only [m]
    ring
  linarith

end RowStochasticJensen

/-! ### One-step strongly convex and smooth gradient contraction -/

section GradStepContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Baillon–Haddad gradient cocoercivity** for convex `L`-smooth functions (valid for all
`L ≥ 0` via `TauCeti.HasLipschitzGrad`): `‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ`. -/
theorem norm_grad_sub_sq_le_mul_inner {L : ℝ} {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : H) :
    ‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hsmooth.lipschitz x y
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    simp [hlip, ← hL0]
  · exact TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos hf hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq x y

/-- **One-step squared gradient contraction** for `μ`-strongly convex (`0 ≤ μ`), `L`-smooth
potentials and step size `0 ≤ γ` satisfying `γ * L ≤ 2`:
`‖(x - y) - γ • (g x - g y)‖ ^ 2 ≤ (1 - γ * μ * (2 - γ * L)) * ‖x - y‖ ^ 2`. -/
theorem norm_sub_smul_grad_sub_sq_le {μ L γ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hγ0 : 0 ≤ γ)
    (hγL : γ * L ≤ 2) (x y : H) :
    ‖(x - y) - γ • (g x - g y)‖ ^ 2 ≤ (1 - γ * μ * (2 - γ * L)) * ‖x - y‖ ^ 2 := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf.mono hμ)
  have hbh := norm_grad_sub_sq_le_mul_inner hf_conv hsmooth x y
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hsmooth.hasFDerivAt x y
  have hexp : ‖(x - y) - γ • (g x - g y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * γ * ⟪g x - g y, x - y⟫_ℝ + γ ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ0, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  have h1 : γ ^ 2 * ‖g x - g y‖ ^ 2 ≤ γ ^ 2 * (L * ⟪g x - g y, x - y⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hbh (sq_nonneg γ)
  have h2 : γ * (2 - γ * L) * (μ * ‖x - y‖ ^ 2) ≤
      γ * (2 - γ * L) * ⟪g x - g y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hmono (mul_nonneg hγ0 (sub_nonneg.mpr hγL))
  linarith

/-- Scalar lower bound for the squared gradient-step factor: whenever `μ ≤ L`, `0 ≤ γ`, and
`γ * L ≤ 2`, `(1 - γ * L) ^ 2 ≤ 1 - γ * μ * (2 - γ * L)`. -/
theorem sq_sub_mul_le_sub_mul_grad_step {μ L γ : ℝ} (hμL : μ ≤ L) (hγ0 : 0 ≤ γ)
    (hγL : γ * L ≤ 2) :
    (1 - γ * L) ^ 2 ≤ 1 - γ * μ * (2 - γ * L) := by
  have hmul : γ * (2 - γ * L) * μ ≤ γ * (2 - γ * L) * L :=
    mul_le_mul_of_nonneg_left hμL (mul_nonneg hγ0 (sub_nonneg.mpr hγL))
  have hsq : (1 - γ * L) ^ 2 = 1 - γ * (2 - γ * L) * L := by ring
  have hrhs : 1 - γ * μ * (2 - γ * L) = 1 - γ * (2 - γ * L) * μ := by ring
  linarith

/-- On any nontrivial real inner product space, `StrongConvexOn Set.univ μ f` and
`TauCeti.HasLipschitzGrad L f g` imply `μ ≤ L`, so `0 ≤ 1 - γ * μ * (2 - γ * L)` whenever
`0 ≤ γ` and `γ * L ≤ 2`. -/
theorem sub_mul_grad_step_nonneg [Nontrivial H] {μ L γ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hγ0 : 0 ≤ γ)
    (hγL : γ * L ≤ 2) :
    0 ≤ 1 - γ * μ * (2 - γ * L) :=
  (sq_nonneg (1 - γ * L)).trans
    (sq_sub_mul_le_sub_mul_grad_step (hf.le_of_hasLipschitzGrad hsmooth) hγ0 hγL)

/-- Whenever `0 < μ`, `0 < γ`, and `γ * L < 2`, the squared gradient-step factor satisfies
`1 - γ * μ * (2 - γ * L) < 1`. -/
theorem sub_mul_grad_step_lt_one {μ L γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγL : γ * L < 2) :
    1 - γ * μ * (2 - γ * L) < 1 :=
  sub_lt_self 1 (mul_pos (mul_pos hγ0 hμ) (sub_pos.mpr hγL))

/-- On any nontrivial real inner product space, if `f` is `μ`-strongly convex (`0 < μ`) and
`L`-smooth (`0 < L`) and the step size satisfies `0 < γ` and `γ < 2 / L` (equivalently
`γ * L < 2`), then the squared contraction factor `1 - γ * μ * (2 - γ * L)` lies in `[0, 1)`. -/
theorem sub_mul_grad_step_mem_Ico [Nontrivial H] {μ L γ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hμ : 0 < μ)
    (hL : 0 < L) (hγ0 : 0 < γ) (hγL : γ < 2 / L) :
    0 ≤ 1 - γ * μ * (2 - γ * L) ∧ 1 - γ * μ * (2 - γ * L) < 1 := by
  have hprod : γ * L < 2 := (lt_div_iff₀ hL).mp hγL
  exact ⟨sub_mul_grad_step_nonneg hf hsmooth hγ0.le hprod.le,
    sub_mul_grad_step_lt_one hμ hγ0 hprod⟩

end GradStepContraction

/-! ### Row-stochastic distributed gradient block contractions -/

section DgdBlockDefs

variable {ι H : Type*} [Fintype ι] [AddCommGroup H] [Module ℝ H]

/-- Synchronous Decentralized Gradient Descent (DGD) block operator on `ι → H`:
`dgdBlockOp W α g x i = ∑ j, W i j • x j - α • g i (x i)`. -/
@[expose] def dgdBlockOp (W : Matrix ι ι ℝ) (α : ℝ) (g : ι → H → H) (x : ι → H) : ι → H :=
  fun i ↦ ∑ j, W i j • x j - α • g i (x i)

/-- Definitional formula for `PaperLib.Optimization.dgdBlockOp`. -/
theorem dgdBlockOp_def (W : Matrix ι ι ℝ) (α : ℝ) (g : ι → H → H) (x : ι → H) :
    dgdBlockOp W α g x = fun i ↦ ∑ j, W i j • x j - α • g i (x i) := rfl

/-- Coordinate evaluation of `PaperLib.Optimization.dgdBlockOp`. -/
@[simp, grind =]
theorem dgdBlockOp_apply (W : Matrix ι ι ℝ) (α : ℝ) (g : ι → H → H) (x : ι → H) (i : ι) :
    dgdBlockOp W α g x i = ∑ j, W i j • x j - α • g i (x i) := rfl

/-- Synchronous Adapt-Then-Combine Decentralized Gradient Descent (DGD-ATC) block operator on
`ι → H`: `dgdAtcBlockOp W α g x i = ∑ j, W i j • (x j - α • g j (x j))`. -/
@[expose] def dgdAtcBlockOp (W : Matrix ι ι ℝ) (α : ℝ) (g : ι → H → H) (x : ι → H) : ι → H :=
  fun i ↦ ∑ j, W i j • (x j - α • g j (x j))

/-- Definitional formula for `PaperLib.Optimization.dgdAtcBlockOp`. -/
theorem dgdAtcBlockOp_def (W : Matrix ι ι ℝ) (α : ℝ) (g : ι → H → H) (x : ι → H) :
    dgdAtcBlockOp W α g x = fun i ↦ ∑ j, W i j • (x j - α • g j (x j)) := rfl

/-- Coordinate evaluation of `PaperLib.Optimization.dgdAtcBlockOp`. -/
@[simp, grind =]
theorem dgdAtcBlockOp_apply (W : Matrix ι ι ℝ) (α : ℝ) (g : ι → H → H) (x : ι → H) (i : ι) :
    dgdAtcBlockOp W α g x i = ∑ j, W i j • (x j - α • g j (x j)) := rfl

end DgdBlockDefs

section DgdBlockRates

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Delay-free block-maximum contraction factor for synchronous and asynchronous DGD:
`√(1 - α * min_i (μ_i * (2 - α * L_i / W_{i,i})))`. -/
@[expose] noncomputable def dgdBlockRate (W : Matrix ι ι ℝ) (L μ : ι → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (1 - α * Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ μ i * (2 - α * L i / W i i)))

/-- Definitional formula for `PaperLib.Optimization.dgdBlockRate`. -/
theorem dgdBlockRate_def (W : Matrix ι ι ℝ) (L μ : ι → ℝ) (α : ℝ) :
    dgdBlockRate W L μ α = Real.sqrt (1 - α * Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i * (2 - α * L i / W i i))) := rfl

/-- Delay-free block-maximum contraction factor for synchronous and asynchronous DGD-ATC:
`√(1 - α * min_i (μ_i * (2 - α * L_i)))`. -/
@[expose] noncomputable def dgdAtcBlockRate (L μ : ι → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (1 - α * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i * (2 - α * L i)))

/-- Definitional formula for `PaperLib.Optimization.dgdAtcBlockRate`. -/
theorem dgdAtcBlockRate_def (L μ : ι → ℝ) (α : ℝ) :
    dgdAtcBlockRate L μ α =
      Real.sqrt (1 - α * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i * (2 - α * L i))) :=
  rfl

/-- `PaperLib.Optimization.dgdBlockRate` is nonnegative for all parameters. -/
theorem dgdBlockRate_nonneg (W : Matrix ι ι ℝ) (L μ : ι → ℝ) (α : ℝ) :
    0 ≤ dgdBlockRate W L μ α :=
  Real.sqrt_nonneg _

/-- `PaperLib.Optimization.dgdAtcBlockRate` is nonnegative for all parameters. -/
theorem dgdAtcBlockRate_nonneg (L μ : ι → ℝ) (α : ℝ) :
    0 ≤ dgdAtcBlockRate L μ α :=
  Real.sqrt_nonneg _

private lemma diag_pos_and_mul_div_le_two {w l α : ℝ} (hl : 0 < l) (hα0 : 0 < α)
    (hα : α ≤ 2 * (w / l)) : 0 < w ∧ α * l / w ≤ 2 := by
  have hdiv_pos : 0 < w / l := by linarith
  have hw_pos : 0 < w := by
    have hmul := mul_pos hdiv_pos hl
    rwa [div_mul_cancel₀ w hl.ne'] at hmul
  have hmul_le : α * l ≤ 2 * w := by
    have h1 := mul_le_mul_of_nonneg_right hα hl.le
    rwa [mul_assoc, div_mul_cancel₀ w hl.ne'] at h1
  exact ⟨hw_pos, (div_le_iff₀ hw_pos).mpr hmul_le⟩

private lemma diag_pos_and_mul_div_lt_two {w l α : ℝ} (hl : 0 < l) (hα0 : 0 < α)
    (hα : α < 2 * (w / l)) : 0 < w ∧ α * l / w < 2 := by
  have hdiv_pos : 0 < w / l := by linarith
  have hw_pos : 0 < w := by
    have hmul := mul_pos hdiv_pos hl
    rwa [div_mul_cancel₀ w hl.ne'] at hmul
  have hmul_lt : α * l < 2 * w := by
    have h1 := mul_lt_mul_of_pos_right hα hl
    rwa [mul_assoc, div_mul_cancel₀ w hl.ne'] at h1
  exact ⟨hw_pos, (div_lt_iff₀ hw_pos).mpr hmul_lt⟩

/-- Under `0 < μ i`, `0 < L i`, `0 < α`, and `α < 2 * (W i i / L i)` for all `i : ι`, the DGD
contraction rate satisfies `dgdBlockRate W L μ α < 1`. -/
theorem dgdBlockRate_lt_one {W : Matrix ι ι ℝ} {L μ : ι → ℝ} {α : ℝ} (hμ : ∀ i, 0 < μ i)
    (hL : ∀ i, 0 < L i) (hα0 : 0 < α) (hα : ∀ i, α < 2 * (W i i / L i)) :
    dgdBlockRate W L μ α < 1 := by
  rw [dgdBlockRate_def]
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i * (2 - α * L i / W i i)) := by
    rw [Finset.lt_inf'_iff]
    intro i _
    obtain ⟨_, hlt2⟩ := diag_pos_and_mul_div_lt_two (hL i) hα0 (hα i)
    exact mul_pos (hμ i) (sub_pos.mpr hlt2)
  have hlt1 : 1 - α * Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i * (2 - α * L i / W i i)) < 1 :=
    sub_lt_self 1 (mul_pos hα0 hinf_pos)
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt1)

/-- Under `0 < μ i`, `0 < L i`, `0 < α`, and `α < 2 / L i` for all `i : ι`, the DGD-ATC
contraction rate satisfies `dgdAtcBlockRate L μ α < 1`. -/
theorem dgdAtcBlockRate_lt_one {L μ : ι → ℝ} {α : ℝ} (hμ : ∀ i, 0 < μ i) (hL : ∀ i, 0 < L i)
    (hα0 : 0 < α) (hα : ∀ i, α < 2 / L i) :
    dgdAtcBlockRate L μ α < 1 := by
  rw [dgdAtcBlockRate_def]
  have hinf_pos :
      0 < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i * (2 - α * L i)) := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have hprod : α * L i < 2 := (lt_div_iff₀ (hL i)).mp (hα i)
    exact mul_pos (hμ i) (sub_pos.mpr hprod)
  have hlt1 : 1 - α * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i * (2 - α * L i)) < 1 :=
    sub_lt_self 1 (mul_pos hα0 hinf_pos)
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt1)

end DgdBlockRates

section DgdBlockContraction

variable {ι H : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a nontrivial real inner product space, if each `f i` is `μ i`-strongly convex and
`L i`-smooth (`0 < L i`), `0 < α`, `α < 2 * (W i i / L i)`, and `W i i < 1`, then
`0 < dgdBlockRate W L μ α`. -/
theorem dgdBlockRate_pos_of_diag_lt_one [Nontrivial H] {W : Matrix ι ι ℝ} {L μ : ι → ℝ} {α : ℝ}
    {f : ι → H → ℝ} {g : ι → H → H} (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) (hL : ∀ i, 0 < L i)
    (hα0 : 0 < α) (hα : ∀ i, α < 2 * (W i i / L i)) (hWlt : ∀ i, W i i < 1) :
    0 < dgdBlockRate W L μ α := by
  rw [dgdBlockRate_def]
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨hw_pos, hlt2⟩ := diag_pos_and_mul_div_lt_two (hL i₀) hα0 (hα i₀)
  let γ : ℝ := α / W i₀ i₀
  have hγ_pos : 0 < γ := div_pos hα0 hw_pos
  have hγL : γ * L i₀ < 2 := by
    dsimp only [γ]
    rwa [div_mul_eq_mul_div]
  have hnonneg : 0 ≤ 1 - γ * μ i₀ * (2 - γ * L i₀) :=
    sub_mul_grad_step_nonneg (hf i₀) (hsmooth i₀) hγ_pos.le hγL.le
  have hterm_le_w : α * (μ i₀ * (2 - α * L i₀ / W i₀ i₀)) ≤ W i₀ i₀ := by
    have hmul := mul_le_mul_of_nonneg_left hnonneg hw_pos.le
    have hid : W i₀ i₀ * (1 - γ * μ i₀ * (2 - γ * L i₀)) =
        W i₀ i₀ - α * (μ i₀ * (2 - α * L i₀ / W i₀ i₀)) := by
      dsimp only [γ]
      have hw_ne : W i₀ i₀ ≠ 0 := hw_pos.ne'
      field_simp
    linarith
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i * (2 - α * L i / W i i)) ≤ μ i₀ * (2 - α * L i₀ / W i₀ i₀) :=
    Finset.inf'_le _ (Finset.mem_univ i₀)
  have hα_inf_lt_one : α * Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i * (2 - α * L i / W i i)) < 1 :=
    (mul_le_mul_of_nonneg_left hinf_le hα0.le).trans_lt (hterm_le_w.trans_lt (hWlt i₀))
  exact Real.sqrt_pos.mpr (sub_pos.mpr hα_inf_lt_one)

/-- **Block-maximum contraction of synchronous DGD:** for any row-stochastic nonnegative matrix
`W`, `μ i`-strongly convex (`0 ≤ μ i`) and `L i`-smooth (`0 < L i`) local potentials `f i` with
gradients `g i`, and step size `0 < α` with `α ≤ 2 * (W i i / L i)`, `dgdBlockOp W α g` is
`dgdBlockRate W L μ α`-Lipschitz with respect to the block-maximum metric on `ι → H` (valid
on every real inner product space `H`, trivial or nontrivial). -/
theorem dist_dgdBlockOp_le {W : Matrix ι ι ℝ} {L μ : ι → ℝ} {α : ℝ} {f : ι → H → ℝ}
    {g : ι → H → H} (hW_nonneg : ∀ i j, 0 ≤ W i j) (hW_sum : ∀ i, ∑ j, W i j = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hL : ∀ i, 0 < L i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) (hα0 : 0 < α)
    (hα : ∀ i, α ≤ 2 * (W i i / L i)) (x y : ι → H) :
    dist (dgdBlockOp W α g x) (dgdBlockOp W α g y) ≤ dgdBlockRate W L μ α * dist x y := by
  classical
  refine (dist_pi_le_iff (mul_nonneg (dgdBlockRate_nonneg W L μ α) dist_nonneg)).mpr fun i ↦ ?_
  by_cases hH : Nontrivial H
  · obtain ⟨hw_pos, hle2⟩ := diag_pos_and_mul_div_le_two (hL i) hα0 (hα i)
    let γ : ℝ := α / W i i
    have hγ0 : 0 ≤ γ := div_nonneg hα0.le hw_pos.le
    have hγL : γ * L i ≤ 2 := by
      dsimp only [γ]
      rwa [div_mul_eq_mul_div]
    let u : ι → H := fun j ↦
      if j = i then (x i - y i) - γ • (g i (x i) - g i (y i)) else x j - y j
    have hdiff_eq : dgdBlockOp W α g x i - dgdBlockOp W α g y i = ∑ j, W i j • u j := by
      have hterm : ∀ j, W i j • u j =
          W i j • (x j - y j) - (if j = i then α • (g i (x i) - g i (y i)) else 0) := by
        intro j
        dsimp only [u, γ]
        split_ifs with hji
        · subst hji
          rw [smul_sub, smul_smul, mul_div_cancel₀ α hw_pos.ne']
        · simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        smul_sub, Finset.sum_sub_distrib]
      rw [dgdBlockOp_apply, dgdBlockOp_apply]
      abel
    rw [dist_eq_norm, hdiff_eq]
    have hjensen := norm_sum_smul_sq_le_of_sum_eq_one (hW_nonneg i) (hW_sum i) u
    have hstep := norm_sub_smul_grad_sub_sq_le (hμ i) (hf i) (hsmooth i) hγ0 hγL (x i) (y i)
    have hfac_nonneg : 0 ≤ 1 - γ * μ i * (2 - γ * L i) :=
      sub_mul_grad_step_nonneg (hf i) (hsmooth i) hγ0 hγL
    have hcoord_le : ∀ j, W i j * ‖u j‖ ^ 2 ≤
        (if j = i then W i i - α * (μ i * (2 - α * L i / W i i)) else W i j) * dist x y ^ 2 := by
      intro j
      have hdist_j : ‖x j - y j‖ ^ 2 ≤ dist x y ^ 2 := by
        rw [← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y j) 2
      dsimp only [u]
      split_ifs with hji
      · subst j
        have h1 : W i i * ‖(x i - y i) - γ • (g i (x i) - g i (y i))‖ ^ 2 ≤
            W i i * ((1 - γ * μ i * (2 - γ * L i)) * dist x y ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hstep.trans (mul_le_mul_of_nonneg_left hdist_j hfac_nonneg)) hw_pos.le
        have hid : W i i * (1 - γ * μ i * (2 - γ * L i)) =
            W i i - α * (μ i * (2 - α * L i / W i i)) := by
          dsimp only [γ]
          have hw_ne : W i i ≠ 0 := hw_pos.ne'
          field_simp
        rwa [← mul_assoc, hid] at h1
      · exact mul_le_mul_of_nonneg_left hdist_j (hW_nonneg i j)
    have hsum_coef : (∑ j, if j = i then W i i - α * (μ i * (2 - α * L i / W i i)) else W i j) =
        1 - α * (μ i * (2 - α * L i / W i i)) := by
      have hsplit : ∀ j, (if j = i then W i i - α * (μ i * (2 - α * L i / W i i)) else W i j) =
          W i j - (if j = i then α * (μ i * (2 - α * L i / W i i)) else 0) := by
        intro j
        split_ifs with hji <;> simp [hji]
      simp_rw [hsplit, Finset.sum_sub_distrib, hW_sum i, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    let mInf : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ μ k * (2 - α * L k / W k k))
    have hmInf_le : mInf ≤ μ i * (2 - α * L i / W i i) := Finset.inf'_le _ (Finset.mem_univ i)
    have h1_sub_i_nonneg : 0 ≤ 1 - α * (μ i * (2 - α * L i / W i i)) := by
      have hwi_le_one : W i i ≤ 1 := by
        rw [← hW_sum i]
        exact Finset.single_le_sum (fun j _ ↦ hW_nonneg i j) (Finset.mem_univ i)
      have hterm_le_wi : α * (μ i * (2 - α * L i / W i i)) ≤ W i i := by
        have hmul := mul_le_mul_of_nonneg_left hfac_nonneg hw_pos.le
        have hid : W i i * (1 - γ * μ i * (2 - γ * L i)) =
            W i i - α * (μ i * (2 - α * L i / W i i)) := by
          dsimp only [γ]
          have hw_ne : W i i ≠ 0 := hw_pos.ne'
          field_simp
        linarith
      linarith
    have hrad_nonneg : 0 ≤ 1 - α * mInf := by
      have hα_le : α * mInf ≤ α * (μ i * (2 - α * L i / W i i)) :=
        mul_le_mul_of_nonneg_left hmInf_le hα0.le
      linarith
    have hsq_bound : ‖∑ j, W i j • u j‖ ^ 2 ≤ (dgdBlockRate W L μ α * dist x y) ^ 2 := by
      calc ‖∑ j, W i j • u j‖ ^ 2
          ≤ ∑ j, W i j * ‖u j‖ ^ 2 := hjensen
        _ ≤ ∑ j, (if j = i then W i i - α * (μ i * (2 - α * L i / W i i)) else W i j) *
              dist x y ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord_le j
        _ = (1 - α * (μ i * (2 - α * L i / W i i))) * dist x y ^ 2 := by
            rw [← Finset.sum_mul, hsum_coef]
        _ ≤ (1 - α * mInf) * dist x y ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hmInf_le hα0.le]
        _ = (dgdBlockRate W L μ α * dist x y) ^ 2 := by
            rw [mul_pow, dgdBlockRate_def, Real.sq_sqrt hrad_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (dgdBlockRate_nonneg W L μ α) dist_nonneg)).mp hsq_bound
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    rw [Subsingleton.elim (dgdBlockOp W α g x i) (dgdBlockOp W α g y i), dist_self]
    exact mul_nonneg (dgdBlockRate_nonneg W L μ α) dist_nonneg

/-- **Existence and uniqueness of the synchronous DGD fixed point** on a complete real inner
product space `H` under `0 < μ i`, `0 < L i`, `0 < α`, and `α < 2 * (W i i / L i)`. -/
theorem existsUnique_fixedPoint_dgdBlockOp [CompleteSpace H] {W : Matrix ι ι ℝ} {L μ : ι → ℝ}
    {α : ℝ} {f : ι → H → ℝ} {g : ι → H → H} (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hW_sum : ∀ i, ∑ j, W i j = 1) (hμ : ∀ i, 0 < μ i) (hL : ∀ i, 0 < L i)
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) (hα0 : 0 < α)
    (hα : ∀ i, α < 2 * (W i i / L i)) :
    ∃! xStar : ι → H, dgdBlockOp W α g xStar = xStar := by
  let K : ℝ≥0 := ⟨dgdBlockRate W L μ α, dgdBlockRate_nonneg W L μ α⟩
  have hK_lt : K < 1 := by
    exact_mod_cast dgdBlockRate_lt_one hμ hL hα0 hα
  have hlip : LipschitzWith K (dgdBlockOp W α g) :=
    LipschitzWith.of_dist_le_mul fun x y ↦
      dist_dgdBlockOp_le hW_nonneg hW_sum (fun i ↦ (hμ i).le) hL hf hsmooth hα0
        (fun i ↦ (hα i).le) x y
  have hc : ContractingWith K (dgdBlockOp W α g) := ⟨hK_lt, hlip⟩
  exact ⟨ContractingWith.fixedPoint (dgdBlockOp W α g) hc, hc.fixedPoint_isFixedPt.eq,
    fun y hy ↦ hc.fixedPoint_unique hy⟩

/-- **Block-maximum contraction of synchronous DGD-ATC:** for any row-stochastic nonnegative matrix
`W`, `μ i`-strongly convex (`0 ≤ μ i`) and `L i`-smooth (`0 < L i`) local potentials `f i` with
gradients `g i`, and step size `0 ≤ α ≤ 2 / L i`, `dgdAtcBlockOp W α g` is
`dgdAtcBlockRate L μ α`-Lipschitz with respect to the block-maximum metric on `ι → H` (valid
on every real inner product space `H`, trivial or nontrivial). -/
theorem dist_dgdAtcBlockOp_le {W : Matrix ι ι ℝ} {L μ : ι → ℝ} {α : ℝ} {f : ι → H → ℝ}
    {g : ι → H → H} (hW_nonneg : ∀ i j, 0 ≤ W i j) (hW_sum : ∀ i, ∑ j, W i j = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hL : ∀ i, 0 < L i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) (hα0 : 0 ≤ α)
    (hα : ∀ i, α ≤ 2 / L i) (x y : ι → H) :
    dist (dgdAtcBlockOp W α g x) (dgdAtcBlockOp W α g y) ≤ dgdAtcBlockRate L μ α * dist x y := by
  refine (dist_pi_le_iff (mul_nonneg (dgdAtcBlockRate_nonneg L μ α) dist_nonneg)).mpr fun i ↦ ?_
  by_cases hH : Nontrivial H
  · let u : ι → H := fun j ↦ (x j - y j) - α • (g j (x j) - g j (y j))
    have hdiff_eq : dgdAtcBlockOp W α g x i - dgdAtcBlockOp W α g y i = ∑ j, W i j • u j := by
      rw [dgdAtcBlockOp_apply, dgdAtcBlockOp_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_sub]
      congr 1
      dsimp only [u]
      rw [smul_sub]
      abel
    rw [dist_eq_norm, hdiff_eq]
    have hjensen := norm_sum_smul_sq_le_of_sum_eq_one (hW_nonneg i) (hW_sum i) u
    let mInf : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ μ k * (2 - α * L k))
    let i₀ : ι := Classical.arbitrary ι
    have hαL₀ : α * L i₀ ≤ 2 := (le_div_iff₀ (hL i₀)).mp (hα i₀)
    have hfac₀ : 0 ≤ 1 - α * μ i₀ * (2 - α * L i₀) :=
      sub_mul_grad_step_nonneg (hf i₀) (hsmooth i₀) hα0 hαL₀
    have hrad_nonneg : 0 ≤ 1 - α * mInf := by
      have hmInf_le₀ : mInf ≤ μ i₀ * (2 - α * L i₀) := Finset.inf'_le _ (Finset.mem_univ i₀)
      have hmul := mul_le_mul_of_nonneg_left hmInf_le₀ hα0
      linarith
    have hterm_le : ∀ j, W i j * ‖u j‖ ^ 2 ≤ W i j * ((1 - α * mInf) * dist x y ^ 2) := by
      intro j
      have hαLj : α * L j ≤ 2 := (le_div_iff₀ (hL j)).mp (hα j)
      have hstep := norm_sub_smul_grad_sub_sq_le (hμ j) (hf j) (hsmooth j) hα0 hαLj (x j) (y j)
      have hfac_j : 0 ≤ 1 - α * μ j * (2 - α * L j) :=
        sub_mul_grad_step_nonneg (hf j) (hsmooth j) hα0 hαLj
      have hdist_j : ‖x j - y j‖ ^ 2 ≤ dist x y ^ 2 := by
        rw [← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y j) 2
      have hmInf_le_j : mInf ≤ μ j * (2 - α * L j) := Finset.inf'_le _ (Finset.mem_univ j)
      have hcoef_le : 1 - α * μ j * (2 - α * L j) ≤ 1 - α * mInf := by
        have hmul := mul_le_mul_of_nonneg_left hmInf_le_j hα0
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (hW_nonneg i j)
      exact hstep.trans ((mul_le_mul_of_nonneg_left hdist_j hfac_j).trans
        (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)))
    have hsq_bound : ‖∑ j, W i j • u j‖ ^ 2 ≤ (dgdAtcBlockRate L μ α * dist x y) ^ 2 := by
      calc ‖∑ j, W i j • u j‖ ^ 2
          ≤ ∑ j, W i j * ‖u j‖ ^ 2 := hjensen
        _ ≤ ∑ j, W i j * ((1 - α * mInf) * dist x y ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (1 - α * mInf) * dist x y ^ 2 := by rw [← Finset.sum_mul, hW_sum i, one_mul]
        _ = (dgdAtcBlockRate L μ α * dist x y) ^ 2 := by
            rw [mul_pow, dgdAtcBlockRate_def, Real.sq_sqrt hrad_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (dgdAtcBlockRate_nonneg L μ α) dist_nonneg)).mp hsq_bound
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    rw [Subsingleton.elim (dgdAtcBlockOp W α g x i) (dgdAtcBlockOp W α g y i), dist_self]
    exact mul_nonneg (dgdAtcBlockRate_nonneg L μ α) dist_nonneg

/-- **Existence and uniqueness of the synchronous DGD-ATC fixed point** on a complete real inner
product space `H` under `0 < μ i`, `0 < L i`, `0 < α`, and `α < 2 / L i`. -/
theorem existsUnique_fixedPoint_dgdAtcBlockOp [CompleteSpace H] {W : Matrix ι ι ℝ} {L μ : ι → ℝ}
    {α : ℝ} {f : ι → H → ℝ} {g : ι → H → H} (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hW_sum : ∀ i, ∑ j, W i j = 1) (hμ : ∀ i, 0 < μ i) (hL : ∀ i, 0 < L i)
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) (hα0 : 0 < α)
    (hα : ∀ i, α < 2 / L i) :
    ∃! xStar : ι → H, dgdAtcBlockOp W α g xStar = xStar := by
  let K : ℝ≥0 := ⟨dgdAtcBlockRate L μ α, dgdAtcBlockRate_nonneg L μ α⟩
  have hK_lt : K < 1 := by
    exact_mod_cast dgdAtcBlockRate_lt_one hμ hL hα0 hα
  have hlip : LipschitzWith K (dgdAtcBlockOp W α g) :=
    LipschitzWith.of_dist_le_mul fun x y ↦
      dist_dgdAtcBlockOp_le hW_nonneg hW_sum (fun i ↦ (hμ i).le) hL hf hsmooth hα0.le
        (fun i ↦ (hα i).le) x y
  have hc : ContractingWith K (dgdAtcBlockOp W α g) := ⟨hK_lt, hlip⟩
  exact ⟨ContractingWith.fixedPoint (dgdAtcBlockOp W α g) hc, hc.fixedPoint_isFixedPt.eq,
    fun y hy ↦ hc.fixedPoint_unique hy⟩

end DgdBlockContraction

/-! ### Sharpness counterexamples and heterogeneous two-agent network witnesses -/

section Witnesses

/-- **Sharpness of nonemptiness in Bertsekas Proposition B.9:** `x ↦ Real.exp (-x)` on `ℝ` is
continuous and convex on `Set.univ` with bounded (empty) global minimizer set, yet its sublevel set
`{x : ℝ | Real.exp (-x) ≤ 1}` is unbounded. -/
theorem not_isBounded_sublevel_exp_neg :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-x)) ∧
      Continuous (fun x : ℝ ↦ Real.exp (-x)) ∧
      {x : ℝ | IsMinOn (fun y : ℝ ↦ Real.exp (-y)) Set.univ x} = ∅ ∧
      ¬ Bornology.IsBounded {x : ℝ | Real.exp (-x) ≤ 1} := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, by fun_prop, ?_, ?_⟩
  · simpa only [smul_eq_mul, neg_add, mul_neg] using
      convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hle : Real.exp (-x) ≤ Real.exp (-(x + 1)) := hx (mem_univ (x + 1))
    have hlt : Real.exp (-(x + 1)) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let y : ℝ := max R 0 + 1
    have hy_pos : 0 < y := by positivity
    have hy_sub : y ∈ {x : ℝ | Real.exp (-x) ≤ 1} := by
      rw [mem_ofPred_eq, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hy_ball : |y| ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hy_sub
    rw [abs_of_pos hy_pos] at hy_ball
    have hR_lt : R < y := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
    linarith

/-- **Sharpness of minimizer boundedness in Bertsekas Proposition B.9:** `x ↦ max 0 x` on `ℝ` is
continuous and convex on `Set.univ` with a nonempty global minimizer set `(-∞, 0]`, yet its
minimizer set and its sublevel set `{x : ℝ | max 0 x ≤ 1}` are both unbounded. -/
theorem not_isBounded_sublevel_max_zero :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (0 : ℝ) x) ∧
      Continuous (fun x : ℝ ↦ max (0 : ℝ) x) ∧
      {x : ℝ | IsMinOn (fun y : ℝ ↦ max (0 : ℝ) y) Set.univ x}.Nonempty ∧
      ¬ Bornology.IsBounded {x : ℝ | IsMinOn (fun y : ℝ ↦ max (0 : ℝ) y) Set.univ x} ∧
      ¬ Bornology.IsBounded {x : ℝ | max (0 : ℝ) x ≤ 1} := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (0 : ℝ) x) :=
    (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_id convex_univ)
  have hmin_neg : ∀ z : ℝ, z ≤ 0 → IsMinOn (fun y : ℝ ↦ max (0 : ℝ) y) Set.univ z := by
    intro z hz y _
    change max (0 : ℝ) z ≤ max (0 : ℝ) y
    rw [max_eq_left hz]
    exact le_max_left 0 y
  refine ⟨hconv, continuous_const.max continuous_id, ⟨0, hmin_neg 0 le_rfl⟩, ?_, ?_⟩
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let y : ℝ := -(max R 0 + 1)
    have hy_neg : y < 0 := neg_lt_zero.mpr (by positivity)
    have hy_ball : |y| ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR (hmin_neg y hy_neg.le)
    rw [abs_of_neg hy_neg] at hy_ball
    have hR_lt : R < -y := by
      dsimp only [y]
      linarith [le_max_left R 0]
    linarith
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let y : ℝ := -(max R 0 + 1)
    have hy_neg : y < 0 := neg_lt_zero.mpr (by positivity)
    have hy_sub : y ∈ {x : ℝ | max (0 : ℝ) x ≤ 1} := by
      rw [mem_ofPred_eq, max_eq_left hy_neg.le]
      norm_num
    have hy_ball : |y| ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hy_sub
    rw [abs_of_neg hy_neg] at hy_ball
    have hR_lt : R < -y := by
      dsimp only [y]
      linarith [le_max_left R 0]
    linarith

private lemma strongConvexOn_one_half_sub_sq (a : ℝ) :
    StrongConvexOn Set.univ 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - a) ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  obtain rfl := eq_sub_of_add_eq huv
  linarith

private lemma hasLipschitzGrad_one_half_sub_sq (a : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - a) ^ 2) (fun x : ℝ ↦ x - a) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
    have h2 := (innerSL ℝ a).hasFDerivAt (x := x)
    have hsub := (h1.sub h2).add_const ((1 / 2 : ℝ) * a ^ 2)
    convert hsub using 1
    · ext z
      simp only [Pi.sub_apply, innerSL_apply_apply, Real.inner_apply, Real.norm_eq_abs, sq_abs]
      ring
    · simp
  · rw [sub_sub_sub_cancel_right, one_mul]

/-- **Concrete two-agent heterogeneous network witness (`Fin 2 → ℝ`):** for the symmetric
row-stochastic matrix `W` (`W_{i,i} = 2 / 3`, `W_{i,j} = 1 / 3` for `i ≠ j` via `Matrix.of`),
heterogeneous `1`-strongly convex `1`-smooth local costs `f_0(x) = x^2 / 2` and
`f_1(x) = (x - 2)^2 / 2`, and delay-free step size `α = 1 / 2`, both `dgdBlockOp` and
`dgdAtcBlockOp` are strict contractions with `0 < dgdBlockRate < 1`, `dgdAtcBlockRate = 1 / 2`,
and distinct non-consensus fixed points `(4 / 7, 10 / 7)` and `(4 / 5, 6 / 5)`. -/
private theorem fin_two_dgd_and_atc_contraction_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)
    let f : Fin 2 → ℝ → ℝ :=
      fun i x ↦ if i = 0 then (1 / 2 : ℝ) * (x - 0) ^ 2 else (1 / 2 : ℝ) * (x - 2) ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x - 0 else x - 2
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    let xStarDgd : Fin 2 → ℝ := fun i ↦ if i = 0 then (4 / 7 : ℝ) else (10 / 7 : ℝ)
    let xStarAtc : Fin 2 → ℝ := fun i ↦ if i = 0 then (4 / 5 : ℝ) else (6 / 5 : ℝ)
    (∀ i j, 0 ≤ W i j) ∧
      (∀ i, ∑ j, W i j = 1) ∧
      (∀ i, StrongConvexOn Set.univ (ones i) (f i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad (ones i) (f i) (g i)) ∧
      0 < dgdBlockRate W ones ones (1 / 2) ∧
      dgdBlockRate W ones ones (1 / 2) < 1 ∧
      dgdAtcBlockRate ones ones (1 / 2) = 1 / 2 ∧
      dgdBlockOp W (1 / 2) g xStarDgd = xStarDgd ∧
      dgdAtcBlockOp W (1 / 2) g xStarAtc = xStarAtc ∧
      xStarDgd ≠ xStarAtc := by
  intro W f g ones xStarDgd xStarAtc
  have hW_nonneg : ∀ i j, 0 ≤ W i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
  have hW_sum : ∀ i, ∑ j, W i j = 1 := by
    intro i
    fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hf : ∀ i, StrongConvexOn Set.univ (ones i) (f i) := by
    intro i
    fin_cases i
    · simpa [f, ones] using strongConvexOn_one_half_sub_sq 0
    · simpa [f, ones] using strongConvexOn_one_half_sub_sq 2
  have hsmooth : ∀ i, TauCeti.HasLipschitzGrad (ones i) (f i) (g i) := by
    intro i
    fin_cases i
    · simpa [f, g, ones] using hasLipschitzGrad_one_half_sub_sq 0
    · simpa [f, g, ones] using hasLipschitzGrad_one_half_sub_sq 2
  have hones_pos : ∀ i : Fin 2, 0 < ones i := fun _ ↦ zero_lt_one
  have hα_dgd : ∀ i : Fin 2, (1 / 2 : ℝ) < 2 * (W i i / ones i) := by
    intro i
    fin_cases i <;> simp [W, ones] <;> norm_num
  have hW_lt_one : ∀ i : Fin 2, W i i < 1 := by
    intro i
    fin_cases i <;> simp [W] <;> norm_num
  refine ⟨hW_nonneg, hW_sum, hf, hsmooth,
    dgdBlockRate_pos_of_diag_lt_one hf hsmooth hones_pos (by norm_num) hα_dgd hW_lt_one,
    dgdBlockRate_lt_one hones_pos hones_pos (by norm_num) hα_dgd, ?_, ?_, ?_, ?_⟩
  · rw [dgdAtcBlockRate_def]
    simp only [ones, Finset.inf'_const]
    rw [show (1 : ℝ) - 1 / 2 * (1 * (2 - 1 / 2 * 1)) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · ext i
    fin_cases i <;> simp [dgdBlockOp_apply, Fin.sum_univ_two, W, g, xStarDgd] <;> norm_num
  · ext i
    fin_cases i <;> simp [dgdAtcBlockOp_apply, Fin.sum_univ_two, W, g, xStarAtc] <;> norm_num
  · intro heq
    have h0 := congr_fun heq 0
    simp only [xStarDgd, xStarAtc, ↓reduceIte] at h0
    norm_num at h0

end Witnesses

end PaperLib.Optimization
