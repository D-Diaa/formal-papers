module

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.Perron.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.Perron.Barrier
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Harmonic Functions, Dirichlet Problem, Interior $C^3$ Estimates, and Harnack Inequality on Cubes

This module develops harmonic analysis on origin-centered open $\ell^\infty$ hypercubes
$Q_r = (-r, r)^d \subset \mathbb{R}^d$ (for $d \ge 1$ and $r > 0$), together with quantitative
interior derivative and third-order Taylor remainder bounds for bounded harmonic functions on
Euclidean balls, a symmetric discrete averaging error bound, and scale-invariant Harnack
inequalities on nested hypercubes.

## Main declarations

* `InnerProductSpace.openCube`: the origin-centered open $\ell^\infty$ hypercube
  $\{x \in \mathbb{R}^d \mid \forall i,\, |x_i| < r\}$, with basic topological and metric API
  (`openCube_eq_openBox`, `mem_openCube_iff`, `isOpen_openCube`, `isBounded_openCube`,
  `convex_openCube`, `isPreconnected_openCube`, `closure_openCube`, `frontier_openCube`,
  `ball_subset_openCube`, `openCube_subset_ball`, `openCube_exterior_sphere`).
* `InnerProductSpace.cubeDirichletSolution`: the Perron solution of the Dirichlet problem on
  `openCube d r`, together with `harmonicOnNhd_cubeDirichletSolution`,
  `continuousOn_cubeDirichletSolution`, `eqOn_frontier_cubeDirichletSolution`,
  `eqOn_closure_openCube_of_harmonicOnNhd`, `cubeDirichletSolution_nonneg`,
  `abs_cubeDirichletSolution_le`, and `exists_unique_cubeDirichlet`.
* `InnerProductSpace.laplacian_eq_zero_of_harmonicAt` and
  `InnerProductSpace.sum_fderiv_fderiv_single_eq_zero_of_harmonicAt`: the trace identity
  $\sum_{i} \partial_i \partial_i u(x) = 0$ for harmonic functions.
* `InnerProductSpace.abs_fderiv_single_le_of_harmonicOnNhd`,
  `InnerProductSpace.norm_fderiv_le_of_harmonicOnNhd`,
  `InnerProductSpace.abs_fderiv_fderiv_single_le_of_harmonicOnNhd`,
  `InnerProductSpace.abs_fderiv_third_single_le_of_harmonicOnNhd`: explicit interior first-,
  second-, and third-order partial derivative estimates for bounded harmonic functions on balls.
* `InnerProductSpace.abs_taylor_sub_le_of_harmonicOnNhd` and
  `InnerProductSpace.abs_integral_sub_le_of_harmonicOnNhd_symmetric`: explicit third-order Taylor
  remainder bound for bounded harmonic functions and its averaging corollary against any
  finite measure supported on a ball with zero first moments and isotropic second moments.
* `InnerProductSpace.exists_harnack_openCube` and
  `InnerProductSpace.exists_harnack_openCube_scale_invariant`:
  uniform and scale-invariant Harnack inequalities on nested open hypercubes.
* `InnerProductSpace.exists_harmonicOnNhd_pos_openCube_finTwo` and
  `InnerProductSpace.exists_not_harmonicOnNhd_openCube_finTwo`: concrete non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

namespace InnerProductSpace

open Bornology Filter Laplacian _root_.MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Open $\ell^\infty$ hypercubes and their exterior-sphere property -/

section OpenCubeGeometry

/-- The origin-centered open $\ell^\infty$ hypercube
$Q_r = \{x \in \mathbb{R}^d \mid \forall i,\, |x_i| < r\}$ in `EuclideanSpace ℝ (Fin d)`. -/
def openCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i| < r}

/-- Definitional expansion of `openCube`. -/
theorem openCube_def (d : ℕ) (r : ℝ) :
    openCube d r = {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| < r} := (rfl)

/-- Membership characterization for `openCube`. -/
@[simp, grind =]
theorem mem_openCube_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openCube d r ↔ ∀ i, |x i| < r := Iff.rfl

/-- `openCube d r` coincides with the symmetric open coordinate box
`TauCeti.PDE.openBox (fun _ ↦ -r) (fun _ ↦ r)`. -/
theorem openCube_eq_openBox (d : ℕ) (r : ℝ) :
    openCube d r = (openBox (fun _ : Fin d ↦ -r) (fun _ ↦ r) : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  simp only [mem_openCube_iff, coe_openBox, Set.mem_ofPred_eq, abs_lt]

/-- `openCube d r` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openCube (d : ℕ) (r : ℝ) : IsOpen (openCube d r) := by
  have heq : openCube d r = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| < r} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

/-- `openCube d r` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_openCube (d : ℕ) (r : ℝ) : IsBounded (openCube d r) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨√(d : ℝ) * max r 0, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin d, (max r 0) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hx i).le.trans (le_max_left _ _)) 2
    _ = (d : ℝ) * (max r 0) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- The origin belongs to `openCube d r` when `0 < r`. -/
theorem zero_mem_openCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ openCube d r := fun i ↦ by
  simpa using hr

/-- `openCube d r` is nonempty when `0 < r`. -/
theorem nonempty_openCube {d : ℕ} {r : ℝ} (hr : 0 < r) : (openCube d r).Nonempty :=
  ⟨0, zero_mem_openCube hr⟩

/-- `openCube d r` is convex. -/
theorem convex_openCube (d : ℕ) (r : ℝ) : Convex ℝ (openCube d r) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i|
      ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simpa using hy i
        · have h1 : a * |x i| < a * r := mul_lt_mul_of_pos_left (hx i) ha'
          have h2 : b * |y i| ≤ b * r := mul_le_mul_of_nonneg_left (hy i).le hb
          linarith
    _ = r := by linear_combination r * hab

/-- `openCube d r` is preconnected. -/
theorem isPreconnected_openCube (d : ℕ) (r : ℝ) : IsPreconnected (openCube d r) :=
  (convex_openCube d r).isPreconnected

/-- Monotonicity of `openCube` in the radius. -/
theorem openCube_subset_openCube {d : ℕ} {r R : ℝ} (h : r ≤ R) :
    openCube d r ⊆ openCube d R := fun _ hx i ↦ lt_of_lt_of_le (hx i) h

/-- The closure of `openCube d r` for `0 < r` is the closed $\ell^\infty$ hypercube
$\{x \mid \forall i,\, |x_i| \le r\}$. -/
theorem closure_openCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    closure (openCube d r) = {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ r} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx i ↦ (hx i).le) ?_
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ r} =
        ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ r} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let θ : ℝ := max (1 / 2) (1 - ε / (2 * (‖x‖ + 1)))
    have hθ_lt : θ < 1 := by
      refine max_lt (by norm_num) ?_
      have hpos : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
      linarith
    have hθ_nonneg : 0 ≤ θ := le_trans (by norm_num) (le_max_left _ _)
    refine ⟨θ • x, fun i ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hθ_nonneg]
      calc θ * |x i| ≤ θ * r := mul_le_mul_of_nonneg_left (hx i) hθ_nonneg
        _ < 1 * r := mul_lt_mul_of_pos_right hθ_lt hr
        _ = r := one_mul r
    · rw [dist_eq_norm, show x - θ • x = (1 - θ) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ_lt.le)]
      have h1 : 1 - θ ≤ ε / (2 * (‖x‖ + 1)) := by
        have := le_max_right (1 / 2 : ℝ) (1 - ε / (2 * (‖x‖ + 1)))
        linarith
      calc (1 - θ) * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
        _ < (ε / (2 * (‖x‖ + 1))) * (2 * (‖x‖ + 1)) := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            linarith [norm_nonneg x]
        _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Membership in `closure (openCube d r)` for `0 < r`. -/
theorem mem_closure_openCube_iff {d : ℕ} {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closure (openCube d r) ↔ ∀ i, |x i| ≤ r := by
  rw [closure_openCube hr]; rfl

/-- The frontier of `openCube d r` for `0 < r` consists of points in the closed cube
with at least one coordinate satisfying `|x i| = r`. -/
theorem frontier_openCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    frontier (openCube d r) =
      {x : EuclideanSpace ℝ (Fin d) | (∀ i, |x i| ≤ r) ∧ ∃ i, |x i| = r} := by
  ext x
  rw [(isOpen_openCube d r).frontier_eq, Set.mem_sdiff, mem_closure_openCube_iff hr,
    mem_openCube_iff]
  constructor
  · rintro ⟨hle, hnot⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨hle, i, le_antisymm (hle i) hi⟩
  · rintro ⟨hle, i, hi⟩
    exact ⟨hle, fun hlt ↦ (hlt i).ne hi⟩

/-- The closure of `openCube d r` lies inside `openCube d R` whenever `0 < r < R`. -/
theorem closure_openCube_subset_openCube {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closure (openCube d r) ⊆ openCube d R := fun _ hx i ↦
  lt_of_le_of_lt ((mem_closure_openCube_iff hr).1 hx i) hrR

/-- The closure of `openCube d r` is compact. -/
theorem isCompact_closure_openCube (d : ℕ) (r : ℝ) : IsCompact (closure (openCube d r)) :=
  (isBounded_openCube d r).isCompact_closure

/-- The Euclidean ball `ball 0 r` is contained in `openCube d r`. -/
theorem ball_subset_openCube (d : ℕ) (r : ℝ) :
    ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ openCube d r := by
  intro x hx i
  rw [mem_ball_zero_iff] at hx
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hx

/-- `openCube d r` is contained in `ball 0 (√d * r)` when `1 ≤ d` and `0 < r`. -/
theorem openCube_subset_ball {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    openCube d r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (√(d : ℝ) * r) := by
  intro x hx
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' (mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)) hr)).2 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.univ_nonempty
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      < ∑ _i : Fin d, r ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_lt_pow_left₀ (hx i) (abs_nonneg _) two_ne_zero
    _ = (d : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Scaling preimage of `openCube d R` under `z ↦ R • z` for `0 < R`. -/
theorem preimage_smul_openCube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    (fun z : EuclideanSpace ℝ (Fin d) ↦ R • z) ⁻¹' openCube d R = openCube d 1 := by
  ext z
  simp only [mem_preimage, mem_openCube_iff, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos hR]
  constructor
  · intro h i
    have hi := h i
    nlinarith
  · intro h i
    have hi := h i
    nlinarith

/-- **Exterior-sphere condition for `openCube d r`.** At every boundary point
`ξ ∈ frontier (openCube d r)` (with `0 < r`), the unit ball centered at the outward normal
offset `y = ξ ± e_i` meets `closure (openCube d r)` solely at `ξ`. -/
theorem openCube_exterior_sphere {d : ℕ} {r : ℝ} (hr : 0 < r)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ frontier (openCube d r)) :
    ∃ y ≠ ξ, ∀ x ∈ closure (openCube d r), x ≠ ξ → dist ξ y < dist x y := by
  rw [frontier_openCube hr] at hξ
  obtain ⟨hξ_le, i, hi⟩ := hξ
  let s : ℝ := if ξ i = r then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; split_ifs <;> norm_num
  have he_norm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i
  have hs_sign : ∀ x : EuclideanSpace ℝ (Fin d), |x i| ≤ r → 0 ≤ s * (ξ i - x i) := by
    intro x hxi
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, h]; linarith [(abs_le.1 hxi).2]
    · have hneg : ξ i = -r := (eq_or_eq_neg_of_abs_eq hi).resolve_left h
      rw [hneg]; linarith [(abs_le.1 hxi).1]
  let y : EuclideanSpace ℝ (Fin d) := ξ + s • EuclideanSpace.single i (1 : ℝ)
  refine ⟨y, ?_, fun x hx hxξ ↦ ?_⟩
  · intro hy
    have h0 : s • EuclideanSpace.single i (1 : ℝ) = 0 := by
      have := congrArg (· - ξ) hy
      simpa [y] using this
    have hcoord : (s • EuclideanSpace.single i (1 : ℝ)) i = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h0
    have hs0 : s = 0 := by simpa [Pi.single_apply] using hcoord
    exact hs_ne hs0
  · have hdist_ξ : dist ξ y = 1 := by
      rw [dist_eq_norm, show ξ - y = (-s) • EuclideanSpace.single i (1 : ℝ) by
        simp [y, neg_smul], norm_smul, Real.norm_eq_abs, abs_neg, he_norm, mul_one]
      dsimp only [s]; split_ifs <;> norm_num
    rw [hdist_ξ, dist_eq_norm]
    have hsub_ne : x - ξ ≠ 0 := sub_ne_zero.2 hxξ
    have hnorm_pos : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hsub_ne)
    have hinner : 0 ≤ ⟪ξ - x, s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [one_mul, PiLp.sub_apply]
      exact hs_sign x ((mem_closure_openCube_iff hr).1 hx i)
    have hsq : (1 : ℝ) ^ 2 < ‖x - y‖ ^ 2 := by
      have hdecomp : x - y = (x - ξ) - s • EuclideanSpace.single i (1 : ℝ) := by
        dsimp only [y]; abel
      rw [hdecomp, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
        sq_abs, hs_sq]
      have hflip : -⟪x - ξ, s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ⟪ξ - x, s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

end OpenCubeGeometry

/-! ### Dirichlet problem on open cubes via Perron's method -/

section CubeDirichlet

/-- The Perron solution of the Dirichlet problem on `openCube d r` with boundary data
`g`. -/
def cubeDirichletSolution (d : ℕ) (r : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  TauCeti.perronSolution (openCube d r) g

/-- Definitional expansion of `cubeDirichletSolution`. -/
theorem cubeDirichletSolution_def (d : ℕ) (r : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeDirichletSolution d r g = TauCeti.perronSolution (openCube d r) g := (rfl)

/-- Pointwise evaluation of `cubeDirichletSolution`. -/
@[simp, grind =]
theorem cubeDirichletSolution_apply (d : ℕ) (r : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cubeDirichletSolution d r g x = TauCeti.perronSolution (openCube d r) g x := (rfl)

private lemma exists_isBarrier_openCube {d : ℕ} {r : ℝ} (hr : 0 < r)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ frontier (openCube d r)) :
    ∃ w, TauCeti.IsBarrier (openCube d r) ξ w := by
  obtain ⟨y, hyξ, hy⟩ := openCube_exterior_sphere hr hξ
  rcases eq_or_ne d 2 with rfl | hd
  · exact ⟨_, TauCeti.isBarrier_log_norm_sub finrank_euclideanSpace_fin hyξ.symm hy⟩
  · exact ⟨_, TauCeti.isBarrier_newtonianKernel_sub hd hyξ.symm hy⟩

private lemma isBounded_image_frontier_openCube {d : ℕ} {r : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r))) :
    IsBounded (g '' frontier (openCube d r)) :=
  (((isCompact_closure_openCube d r).of_isClosed_subset isClosed_frontier
    frontier_subset_closure).image_of_continuousOn hg).isBounded

/-- For continuous boundary data `g` on `frontier (openCube d r)`, `cubeDirichletSolution d r g`
is harmonic on `openCube d r`. -/
theorem harmonicOnNhd_cubeDirichletSolution {d : ℕ} {r : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r))) :
    HarmonicOnNhd (cubeDirichletSolution d r g) (openCube d r) := by
  have hgb := isBounded_image_frontier_openCube hg
  exact TauCeti.harmonicOnNhd_perronSolution (isOpen_openCube d r) (isBounded_openCube d r)
    hgb.bddAbove (TauCeti.perronFamily_nonempty hgb.bddBelow)

/-- For `0 < r` and continuous boundary data `g` on `frontier (openCube d r)`,
`cubeDirichletSolution d r g` is continuous on `closure (openCube d r)`. -/
theorem continuousOn_cubeDirichletSolution {d : ℕ} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r))) :
    ContinuousOn (cubeDirichletSolution d r g) (closure (openCube d r)) :=
  TauCeti.continuousOn_perronSolution (isOpen_openCube d r) (isBounded_openCube d r)
    (fun _ hξ ↦ exists_isBarrier_openCube hr hξ) hg

/-- For `1 ≤ d`, `0 < r`, and continuous boundary data `g` on `frontier (openCube d r)`,
`cubeDirichletSolution d r g` agrees with `g` on `frontier (openCube d r)`. -/
theorem eqOn_frontier_cubeDirichletSolution {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r))) :
    EqOn (cubeDirichletSolution d r g) g (frontier (openCube d r)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hgb := isBounded_image_frontier_openCube hg
  intro ξ hξ
  obtain ⟨w, hw⟩ := exists_isBarrier_openCube hr hξ
  exact TauCeti.perronSolution_eq_of_isBarrier (isOpen_openCube d r) (isBounded_openCube d r)
    hgb hw (hg ξ hξ) (frontier_subset_closure hξ)

/-- **Uniqueness of the Dirichlet problem on `openCube d r`.** If `u` and `v` are harmonic on
`openCube d r`, continuous on `closure (openCube d r)`, and agree on `frontier (openCube d r)`,
then they agree on `closure (openCube d r)`. -/
theorem eqOn_closure_openCube_of_harmonicOnNhd {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u (openCube d r)) (hv : HarmonicOnNhd v (openCube d r))
    (huc : ContinuousOn u (closure (openCube d r)))
    (hvc : ContinuousOn v (closure (openCube d r)))
    (hfr : EqOn u v (frontier (openCube d r))) :
    EqOn u v (closure (openCube d r)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier (isOpen_openCube d r)
    (isBounded_openCube d r) hu.contDiffOn hv.contDiffOn huc hvc (fun x hx ↦ ?_) hfr
  rw [(hu x hx).2.eq_of_nhds, (hv x hx).2.eq_of_nhds]

/-- **Existence and uniqueness of the Dirichlet problem on `openCube d r`.** -/
theorem exists_unique_cubeDirichlet {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r))) :
    (HarmonicOnNhd (cubeDirichletSolution d r g) (openCube d r) ∧
      ContinuousOn (cubeDirichletSolution d r g) (closure (openCube d r)) ∧
      EqOn (cubeDirichletSolution d r g) g (frontier (openCube d r))) ∧
    ∀ v, HarmonicOnNhd v (openCube d r) → ContinuousOn v (closure (openCube d r)) →
      EqOn v g (frontier (openCube d r)) →
      EqOn v (cubeDirichletSolution d r g) (closure (openCube d r)) := by
  have hh := harmonicOnNhd_cubeDirichletSolution hg
  have hc := continuousOn_cubeDirichletSolution hr hg
  have hf := eqOn_frontier_cubeDirichletSolution hd hr hg
  exact ⟨⟨hh, hc, hf⟩, fun v hv hvc hvf ↦
    eqOn_closure_openCube_of_harmonicOnNhd hd hv hh hvc hc (hvf.trans hf.symm)⟩

/-- **Minimum principle for `cubeDirichletSolution`.** If `g ≥ 0` on `frontier (openCube d r)`,
then `cubeDirichletSolution d r g ≥ 0` on `closure (openCube d r)`. -/
theorem cubeDirichletSolution_nonneg {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r)))
    (hnonneg : ∀ x ∈ frontier (openCube d r), 0 ≤ g x) :
    ∀ x ∈ closure (openCube d r), 0 ≤ cubeDirichletSolution d r g x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hgb := isBounded_image_frontier_openCube hg
  have h0 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) ∈
      TauCeti.perronFamily (openCube d r) g :=
    TauCeti.mem_perronFamily.2 ⟨(harmonicOnNhd_const 0).subharmonicOn, continuousOn_const, hnonneg⟩
  intro x hx
  exact TauCeti.le_perronSolution (isOpen_openCube d r) (isBounded_openCube d r) hgb.bddAbove h0 hx

/-- **Maximum principle for `cubeDirichletSolution`.** If `|g| ≤ M` on `frontier (openCube d r)`,
then `|cubeDirichletSolution d r g| ≤ M` on `closure (openCube d r)`. -/
theorem abs_cubeDirichletSolution_le {d : ℕ} (hd : 1 ≤ d) {r M : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier (openCube d r)))
    (hM : ∀ x ∈ frontier (openCube d r), |g x| ≤ M) :
    ∀ x ∈ closure (openCube d r), |cubeDirichletSolution d r g x| ≤ M := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hgb := isBounded_image_frontier_openCube hg
  have hlow : (fun _ : EuclideanSpace ℝ (Fin d) ↦ -M) ∈ TauCeti.perronFamily (openCube d r) g :=
    TauCeti.mem_perronFamily.2
      ⟨(harmonicOnNhd_const (-M)).subharmonicOn, continuousOn_const,
        fun x hx ↦ (abs_le.1 (hM x hx)).1⟩
  intro x hx
  refine abs_le.2 ⟨?_, ?_⟩
  · exact TauCeti.le_perronSolution (isOpen_openCube d r) (isBounded_openCube d r)
      hgb.bddAbove hlow hx
  · exact TauCeti.perronSolution_le (isOpen_openCube d r) (isBounded_openCube d r) ⟨_, hlow⟩
      (fun y hy ↦ (abs_le.1 (hM y hy)).2) hx

end CubeDirichlet

/-! ### Laplacian trace identity and interior $C^3$ derivative estimates -/

section DerivativeEstimates

private lemma fderiv_apply_eq_sum_coords {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {z y : EuclideanSpace ℝ (Fin d)} :
    fderiv ℝ f z y = ∑ i : Fin d, y i * fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ)) := by
  have hy : y = ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma sum_abs_le_sqrt_mul_norm {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |y i| ≤ √(d : ℝ) * ‖y‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |y i|)
  have hnorm : √(∑ i : Fin d, y i ^ 2) = ‖y‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  simpa [hnorm] using hcs

/-- A function harmonic at `x` has vanishing Laplacian at `x`. -/
theorem laplacian_eq_zero_of_harmonicAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℝ} {x : E} (hu : HarmonicAt u x) :
    Δ u x = 0 :=
  hu.2.eq_of_nhds

/-- **Laplacian trace identity in standard coordinates.** For `u : EuclideanSpace ℝ (Fin d) → ℝ`
harmonic at `x`, the sum of pure second partial derivatives vanishes:
`∑ i, fderiv ℝ (fun z ↦ fderiv ℝ u z (e_i)) x (e_i) = 0`. -/
theorem sum_fderiv_fderiv_single_eq_zero_of_harmonicAt {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : HarmonicAt u x) :
    ∑ i : Fin d,
      fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
    (EuclideanSpace.basisFun (Fin d) ℝ) hdiff
  rw [laplacian_eq_zero_of_harmonicAt hu] at hlap
  simpa [EuclideanSpace.basisFun_apply] using hlap.symm

private lemma abs_sub_le_two_mul_one_sub_pow_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x e : EuclideanSpace ℝ (Fin d)} {r R M t : ℝ}
    (he : ‖e‖ = 1) (hr : 0 < r) (hrR : r < R) (ht0 : 0 < t) (htr : t < r) (htRr : t < R - r)
    (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ y ∈ ball x R, |u y| ≤ M) :
    |u (x + t • e) - u x| ≤ 2 * M * (1 - (1 - t / r) ^ d) := by
  have hrt_pos : 0 < r - t := sub_pos.2 htr
  have hsub1 : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have hdist_shift : dist (x + t • e) x = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one]
  have hsub2 : closedBall (x + t • e) r ⊆ ball x R := fun z hz ↦ by
    rw [mem_ball]; linarith [mem_closedBall.1 hz, hdist_shift, dist_triangle z (x + t • e) x]
  have hinner1 : ball x (r - t) ⊆ ball x r := ball_subset_ball (by linarith)
  have hinner2 : ball x (r - t) ⊆ ball (x + t • e) r := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_comm x (x + t • e), hdist_shift, dist_triangle z x (x + t • e)]
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  set ω : ℝ := μ.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos μ 0 one_pos
  have hvol_r : μ.real (ball x r) = r ^ d * ω := by
    rw [μ.addHaar_real_ball_of_pos x hr, finrank_euclideanSpace_fin]
  have hvol_rt : μ.real (ball (x + t • e) r) = r ^ d * ω := by
    rw [μ.addHaar_real_ball_of_pos (x + t • e) hr, finrank_euclideanSpace_fin]
  have hvol_in : μ.real (ball x (r - t)) = (r - t) ^ d * ω := by
    rw [μ.addHaar_real_ball_of_pos x hrt_pos, finrank_euclideanSpace_fin]
  have hint1 : IntegrableOn u (ball x r) μ :=
    ((hu.mono hsub1).continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hint2 : IntegrableOn u (ball (x + t • e) r) μ :=
    ((hu.mono hsub2).continuousOn.integrableOn_compact
      (isCompact_closedBall (x + t • e) r)).mono_set ball_subset_closedBall
  have hmv1 : ∫ z in ball x r, u z ∂μ = (r ^ d * ω) * u x := by
    simpa [hvol_r, smul_eq_mul] using (hu.mono hsub1).setIntegral_ball_eq (μ := μ)
  have hmv2 : ∫ z in ball (x + t • e) r, u z ∂μ = (r ^ d * ω) * u (x + t • e) := by
    simpa [hvol_rt, smul_eq_mul] using (hu.mono hsub2).setIntegral_ball_eq (μ := μ)
  have hsplit1 := integral_inter_add_sdiff (measurableSet_ball (x := x) (ε := r - t)) hint1
  have hsplit2 := integral_inter_add_sdiff (measurableSet_ball (x := x) (ε := r - t)) hint2
  rw [inter_eq_right.2 hinner1] at hsplit1
  rw [inter_eq_right.2 hinner2] at hsplit2
  have hdiff : (r ^ d * ω) * (u (x + t • e) - u x) =
      (∫ z in ball (x + t • e) r \ ball x (r - t), u z ∂μ) -
        ∫ z in ball x r \ ball x (r - t), u z ∂μ := by
    linarith [hmv1, hmv2, hsplit1, hsplit2]
  have hmeas1 : μ.real (ball x r \ ball x (r - t)) = (r ^ d - (r - t) ^ d) * ω := by
    rw [measureReal_sdiff hinner1 measurableSet_ball measure_ball_lt_top.ne, hvol_r, hvol_in]; ring
  have hmeas2 : μ.real (ball (x + t • e) r \ ball x (r - t)) = (r ^ d - (r - t) ^ d) * ω := by
    rw [measureReal_sdiff hinner2 measurableSet_ball measure_ball_lt_top.ne, hvol_rt, hvol_in]; ring
  have hbnd : ∀ (c : EuclideanSpace ℝ (Fin d)), closedBall c r ⊆ ball x R →
      ball x (r - t) ⊆ ball c r → μ.real (ball c r \ ball x (r - t)) = (r ^ d - (r - t) ^ d) * ω →
      |∫ z in ball c r \ ball x (r - t), u z ∂μ| ≤ M * ((r ^ d - (r - t) ^ d) * ω) := by
    intro c hc _ hm
    rw [← Real.norm_eq_abs, ← hm]
    exact norm_setIntegral_le_of_norm_le_const
      (measure_lt_top_of_subset sdiff_subset measure_ball_lt_top.ne) fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact hM z (hc (ball_subset_closedBall hz.1))
  have hmul_le : (r ^ d * ω) * |u (x + t • e) - u x| ≤ 2 * M * ((r ^ d - (r - t) ^ d) * ω) := by
    rw [← abs_of_pos (mul_pos (pow_pos hr d) hω_pos), ← abs_mul, hdiff]
    calc |(∫ z in ball (x + t • e) r \ ball x (r - t), u z ∂μ) -
            ∫ z in ball x r \ ball x (r - t), u z ∂μ|
        ≤ |∫ z in ball (x + t • e) r \ ball x (r - t), u z ∂μ| +
            |∫ z in ball x r \ ball x (r - t), u z ∂μ| := abs_sub _ _
      _ ≤ M * ((r ^ d - (r - t) ^ d) * ω) + M * ((r ^ d - (r - t) ^ d) * ω) :=
            add_le_add (hbnd (x + t • e) hsub2 hinner2 hmeas2) (hbnd x hsub1 hinner1 hmeas1)
      _ = 2 * M * ((r ^ d - (r - t) ^ d) * ω) := by ring
  refine le_of_mul_le_mul_left (hmul_le.trans_eq ?_) (mul_pos (pow_pos hr d) hω_pos)
  have hpow_eq : (r - t) ^ d = r ^ d * (1 - t / r) ^ d := by
    rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
  rw [hpow_eq]; ring

private lemma abs_fderiv_single_le_two_mul_div_radius {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : HarmonicOnNhd u (ball x R))
    (hM : ∀ y ∈ ball x R, |u y| ≤ M) (i : Fin d) :
    |fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))| ≤ (2 * (d : ℝ)) * M / r := by
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i
  have hR : 0 < R := hr.trans hrR
  have hdiff_x : DifferentiableAt ℝ u x :=
    (hu x (mem_ball_self hR)).1.differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (fderiv ℝ u x e) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hdiff_x.hasFDerivAt hline (by simp)
  set δ : ℝ := min (r / 2) (R - r)
  have hδ : 0 < δ := lt_min (half_pos hr) (sub_pos.2 hrR)
  have hsub_compl : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt (mem_Ioi.1 ht)
  have hlhs : Tendsto (fun t : ℝ ↦ |u (x + t • e) - u x| / t) (𝓝[>] 0)
      (𝓝 |fderiv ℝ u x e|) := by
    have hslope : Tendsto (fun t : ℝ ↦ (u (x + t • e) - u x) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ u x e)) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
        (nhdsWithin_mono 0 hsub_compl)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    refine hslope.abs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_div, abs_of_pos ht]
  have hrhs : Tendsto (fun t : ℝ ↦ 2 * M * ((1 - (1 - t / r) ^ d) / t)) (𝓝[>] 0)
      (𝓝 (2 * M * ((d : ℝ) / r))) := by
    have hderiv_phi : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t / r) ^ d) ((d : ℝ) / r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t / r) (-(1 / r)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const r).const_sub (1 : ℝ)
      convert (h1.pow d).const_sub (1 : ℝ) using 1
      simp; ring
    have hslope_phi : Tendsto (fun t : ℝ ↦ (1 - (1 - t / r) ^ d) / t) (𝓝[>] 0)
        (𝓝 ((d : ℝ) / r)) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hderiv_phi).mono_left
        (nhdsWithin_mono 0 hsub_compl)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    exact hslope_phi.const_mul (2 * M)
  have hlim : |fderiv ℝ u x e| ≤ 2 * M * ((d : ℝ) / r) := by
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht_r : t < r := (lt_of_lt_of_le ht.2 (min_le_left _ _)).trans (half_lt_self hr)
    have ht_Rr : t < R - r := lt_of_lt_of_le ht.2 (min_le_right _ _)
    rw [div_le_iff₀ ht.1]
    calc |u (x + t • e) - u x| ≤ 2 * M * (1 - (1 - t / r) ^ d) :=
          abs_sub_le_two_mul_one_sub_pow_of_harmonicOnNhd he_norm hr hrR ht.1 ht_r ht_Rr hu hM
      _ = 2 * M * ((1 - (1 - t / r) ^ d) / t) * t := by field_simp [ht.1.ne']
  exact hlim.trans_eq (by ring)

/-- **Interior first-order partial derivative estimate for bounded harmonic functions.**
If `u : EuclideanSpace ℝ (Fin d) → ℝ` is harmonic on `ball x R` (`0 < R`) and satisfies
`|u y| ≤ M` on `ball x R`, then every coordinate partial derivative at `x` satisfies
`|∂_i u(x)| ≤ 2 d M / R`. -/
theorem abs_fderiv_single_le_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ y ∈ ball x R, |u y| ≤ M) (i : Fin d) :
    |fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))| ≤ (2 * (d : ℝ)) * M / R := by
  have htend : Tendsto (fun r : ℝ ↦ (2 * (d : ℝ)) * M / r) (𝓝[<] R)
      (𝓝 ((2 * (d : ℝ)) * M / R)) :=
    (tendsto_const_nhds.div tendsto_id hR.ne').mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact abs_fderiv_single_le_two_mul_div_radius hr.1 hr.2 hu hM i

/-- **Interior gradient operator-norm bound for bounded harmonic functions.**
If `u : EuclideanSpace ℝ (Fin d) → ℝ` is harmonic on `ball x R` (`0 < R`) and bounded by `M` on
`ball x R`, then `‖fderiv ℝ u x‖ ≤ (2 * d * √d) * M / R`. -/
theorem norm_fderiv_le_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ y ∈ ball x R, |u y| ≤ M) :
    ‖fderiv ℝ u x‖ ≤ (2 * (d : ℝ) * √(d : ℝ)) * M / R := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, fderiv_apply_eq_sum_coords]
  calc |∑ i : Fin d, v i * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))|
      ≤ ∑ i : Fin d, |v i * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |v i| * ((2 * (d : ℝ)) * M / R) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_fderiv_single_le_of_harmonicOnNhd hR hu hM i) (abs_nonneg _)
    _ = (∑ i : Fin d, |v i|) * ((2 * (d : ℝ)) * M / R) := by rw [Finset.sum_mul]
    _ ≤ (√(d : ℝ) * ‖v‖) * ((2 * (d : ℝ)) * M / R) :=
        mul_le_mul_of_nonneg_right (sum_abs_le_sqrt_mul_norm v) (by positivity)
    _ = (2 * (d : ℝ) * √(d : ℝ)) * M / R * ‖v‖ := by ring

/-- **Interior second-order partial derivative estimate for bounded harmonic functions.**
If `u : EuclideanSpace ℝ (Fin d) → ℝ` is harmonic on `ball x R` (`0 < R`) and bounded by `M` on
`ball x R`, then every second coordinate partial derivative at `x` satisfies
`|∂_j ∂_i u(x)| ≤ 16 d^2 M / R^2`. -/
theorem abs_fderiv_fderiv_single_le_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ y ∈ ball x R, |u y| ≤ M)
    (i j : Fin d) :
    |fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single j (1 : ℝ))| ≤
      (16 * (d : ℝ) ^ 2) * M / R ^ 2 := by
  have hhalf : 0 < R / 2 := half_pos hR
  have hsub : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hu_i : HarmonicOnNhd (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ)))
      (ball x (R / 2)) :=
    (hu.mono hsub).fderiv_apply (EuclideanSpace.single i (1 : ℝ))
  have hbnd_i : ∀ y ∈ ball x (R / 2),
      |fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))| ≤ (2 * (d : ℝ)) * M / (R / 2) := by
    intro y hy
    have hby : ball y (R / 2) ⊆ ball x R := by
      intro z hz
      rw [mem_ball] at hy hz ⊢
      linarith [dist_triangle z y x]
    exact abs_fderiv_single_le_of_harmonicOnNhd hhalf (hu.mono hby)
      (fun z hz ↦ hM z (hby hz)) i
  have h2 := abs_fderiv_single_le_of_harmonicOnNhd hhalf hu_i hbnd_i j
  refine h2.trans_eq ?_
  field_simp [hR.ne']
  ring

/-- **Interior third-order partial derivative estimate for bounded harmonic functions.**
If `u : EuclideanSpace ℝ (Fin d) → ℝ` is harmonic on `ball x R` (`0 < R`) and bounded by `M` on
`ball x R`, then every third coordinate partial derivative at `x` satisfies
`|∂_k ∂_j ∂_i u(x)| ≤ (6 * d) ^ 3 * M / R ^ 3`. -/
theorem abs_fderiv_third_single_le_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ y ∈ ball x R, |u y| ≤ M)
    (i j k : Fin d) :
    |fderiv ℝ
        (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) z
          (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single k (1 : ℝ))| ≤
      (6 * (d : ℝ)) ^ 3 * M / R ^ 3 := by
  have hthird : 0 < R / 3 := by linarith
  have hsub1 : ball x (R / 3) ⊆ ball x R := ball_subset_ball (by linarith)
  have hu_ij : HarmonicOnNhd
      (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) z
        (EuclideanSpace.single j (1 : ℝ))) (ball x (R / 3)) :=
    ((hu.mono hsub1).fderiv_apply (EuclideanSpace.single i (1 : ℝ))).fderiv_apply
      (EuclideanSpace.single j (1 : ℝ))
  have hbnd_ij : ∀ z ∈ ball x (R / 3),
      |fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) z
        (EuclideanSpace.single j (1 : ℝ))| ≤ (6 * (d : ℝ)) ^ 2 * M / R ^ 2 := by
    intro z hz
    have hbz : ball z (2 * R / 3) ⊆ ball x R := by
      intro w hw
      rw [mem_ball] at hz hw ⊢
      linarith [dist_triangle w z x]
    have h2 := abs_fderiv_fderiv_single_le_of_harmonicOnNhd (by linarith : 0 < 2 * R / 3)
      (hu.mono hbz) (fun w hw ↦ hM w (hbz hw)) i j
    refine h2.trans_eq ?_
    field_simp [hR.ne']
    ring
  have h3 := abs_fderiv_single_le_of_harmonicOnNhd hthird hu_ij hbnd_ij k
  refine h3.trans_eq ?_
  field_simp [hR.ne']
  ring

end DerivativeEstimates

/-! ### Explicit third-order Taylor remainder and symmetric averaging for harmonic functions -/

section TaylorAndAveraging

private lemma hasDerivAt_comp_add_smul {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • y)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • y)) (fderiv ℝ f (x + t • y) y) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hline

private lemma hasDerivAt_line_of_harmonicAt {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : HarmonicAt u (x + t • y)) :
    HasDerivAt (fun s : ℝ ↦ u (x + s • y))
      (∑ i : Fin d, y i * fderiv ℝ u (x + t • y) (EuclideanSpace.single i (1 : ℝ))) t := by
  have h := hasDerivAt_comp_add_smul (hu.1.differentiableAt (by norm_num))
  rwa [fderiv_apply_eq_sum_coords] at h

private lemma hasDerivAt_deriv_line_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)} {R t : ℝ}
    (hu : HarmonicOnNhd u (ball x R)) (ht : x + t • y ∈ ball x R) :
    HasDerivAt (deriv (fun s : ℝ ↦ u (x + s • y)))
      (∑ i : Fin d, ∑ j : Fin d, y i * y j *
        fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) (x + t • y)
          (EuclideanSpace.single j (1 : ℝ))) t := by
  have hU : ∀ᶠ s in 𝓝 t, x + s • y ∈ ball x R :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (isOpen_ball.mem_nhds ht)
  have heq : deriv (fun s : ℝ ↦ u (x + s • y)) =ᶠ[𝓝 t] fun s ↦
      ∑ i : Fin d, y i * fderiv ℝ u (x + s • y) (EuclideanSpace.single i (1 : ℝ)) := by
    filter_upwards [hU] with s hs
    exact (hasDerivAt_line_of_harmonicAt (hu (x + s • y) hs)).deriv
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin d, y i * fderiv ℝ u (x + s • y) (EuclideanSpace.single i (1 : ℝ)))
      (∑ i : Fin d, y i *
        (∑ j : Fin d, y j *
          fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) (x + t • y)
            (EuclideanSpace.single j (1 : ℝ)))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd_i : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ)))
        (x + t • y) :=
      ((hu (x + t • y) ht).fderiv_apply (EuclideanSpace.single i (1 : ℝ))).1.differentiableAt
        (by norm_num)
    have h := (hasDerivAt_comp_add_smul hd_i).const_mul (y i)
    rwa [fderiv_apply_eq_sum_coords] at h
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_deriv_deriv_line_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)} {R t : ℝ}
    (hu : HarmonicOnNhd u (ball x R)) (ht : x + t • y ∈ ball x R) :
    HasDerivAt (deriv (deriv (fun s : ℝ ↦ u (x + s • y))))
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, y i * y j * y k *
        fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
          (EuclideanSpace.single j (1 : ℝ))) (x + t • y)
          (EuclideanSpace.single k (1 : ℝ))) t := by
  have hU : ∀ᶠ s in 𝓝 t, x + s • y ∈ ball x R :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (isOpen_ball.mem_nhds ht)
  have heq : deriv (deriv (fun s : ℝ ↦ u (x + s • y))) =ᶠ[𝓝 t] fun s ↦
      ∑ i : Fin d, ∑ j : Fin d, y i * y j *
        fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) (x + s • y)
          (EuclideanSpace.single j (1 : ℝ)) := by
    filter_upwards [hU] with s hs
    exact (hasDerivAt_deriv_line_of_harmonicOnNhd hu hs).deriv
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin d, ∑ j : Fin d, y i * y j *
        fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) (x + s • y)
          (EuclideanSpace.single j (1 : ℝ)))
      (∑ i : Fin d, ∑ j : Fin d, y i * y j *
        (∑ k : Fin d, y k *
          fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
            (EuclideanSpace.single j (1 : ℝ))) (x + t • y)
            (EuclideanSpace.single k (1 : ℝ)))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hd_ij : DifferentiableAt ℝ
        (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
          (EuclideanSpace.single j (1 : ℝ))) (x + t • y) :=
      (((hu (x + t • y) ht).fderiv_apply (EuclideanSpace.single i (1 : ℝ))).fderiv_apply
        (EuclideanSpace.single j (1 : ℝ))).1.differentiableAt (by norm_num)
    have h := (hasDerivAt_comp_add_smul hd_ij).const_mul (y i * y j)
    rwa [fderiv_apply_eq_sum_coords] at h
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_triple_abs_mul_const {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (C : ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, |y i| * |y j| * |y k| * C =
      (∑ i : Fin d, |y i|) ^ 3 * C := by
  calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, |y i| * |y j| * |y k| * C
      = (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, |y i| * |y j| * |y k|) * C := by
        simp_rw [← Finset.sum_mul]
    _ = (∑ i : Fin d, ∑ j : Fin d, |y i| * |y j| * (∑ k : Fin d, |y k|)) * C := by
        simp_rw [← Finset.mul_sum]
    _ = (∑ i : Fin d, (∑ j : Fin d, |y i| * |y j|) * (∑ k : Fin d, |y k|)) * C := by
        simp_rw [← Finset.sum_mul]
    _ = (∑ i : Fin d, |y i| * (∑ j : Fin d, |y j|) * (∑ k : Fin d, |y k|)) * C := by
        simp_rw [← Finset.mul_sum]
    _ = ((∑ i : Fin d, |y i|) * (∑ j : Fin d, |y j|) * (∑ k : Fin d, |y k|)) * C := by
        simp_rw [← Finset.sum_mul]
    _ = (∑ i : Fin d, |y i|) ^ 3 * C := by ring

/-- **Explicit third-order Taylor remainder bound for bounded harmonic functions.**
If `u : EuclideanSpace ℝ (Fin d) → ℝ` is harmonic on `ball x R` (`0 < R`) and bounded by `M` on
`ball x R`, then for every displacement `y` with `‖y‖ ≤ R / 2`,
`|u (x + y) - u x - Du(x) y - (1/2) ∑ i j, y i * y j * ∂_j ∂_i u(x)|
  ≤ (12 * d * √d) ^ 3 / 6 * M * (‖y‖ / R) ^ 3`. -/
theorem abs_taylor_sub_le_of_harmonicOnNhd {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ z ∈ ball x R, |u z| ≤ M)
    (hy : ‖y‖ ≤ R / 2) :
    |u (x + y) - u x - fderiv ℝ u x y -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          y i * y j *
            fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single j (1 : ℝ))| ≤
      (12 * (d : ℝ) * √(d : ℝ)) ^ 3 / 6 * M * (‖y‖ / R) ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_ball_self hR))
  let g : ℝ → ℝ := fun t ↦ u (x + t • y)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • y ∈ ball x R := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have : t * ‖y‖ ≤ 1 * (R / 2) := mul_le_mul ht.2 hy (norm_nonneg y) zero_le_one
    linarith
  have hg_smooth : ContDiffOn ℝ ((2 : ℕ) + 1 : ℕ) g (Icc (0 : ℝ) 1) := by
    intro t ht
    have ha : AnalyticAt ℝ u (x + t • y) := (hu (x + t • y) (hseg t ht)).analyticAt
    have hline : ContDiffAt ℝ 3 (fun s : ℝ ↦ x + s • y) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((ha.contDiffAt.of_le le_top).comp t hline).contDiffWithinAt
  have hlag := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1) (n := 2)
    zero_ne_one (by rw [uIcc_of_le zero_le_one]; exact hg_smooth.of_le (by norm_num))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hlag
  rw [uIcc_of_le zero_le_one] at hξ_eq
  rw [uIoo_of_le zero_le_one] at hξ_mem
  have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hξ_mem
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcont_g0 : ContDiffAt ℝ 3 g 0 := by
    have ha : AnalyticAt ℝ u (x + (0 : ℝ) • y) := (hu (x + (0 : ℝ) • y) (hseg 0 h0_mem)).analyticAt
    have hline : ContDiffAt ℝ 3 (fun s : ℝ ↦ x + s • y) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (ha.contDiffAt.of_le le_top).comp 0 hline
  have hiter_eq : ∀ m ≤ 2, iteratedDerivWithin m g (Icc (0 : ℝ) 1) 0 = iteratedDeriv m g 0 := by
    intro m hm
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv huniq
        (hcont_g0.of_le (by exact_mod_cast hm.trans (by decide : 2 ≤ 3))) h0_mem]
  have htay : taylorWithinEval g 2 (Icc (0 : ℝ) 1) 0 1 =
      u x + fderiv ℝ u x y +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          y i * y j *
            fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single j (1 : ℝ)) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hiter_eq 0 (by decide), hiter_eq 1 (by decide),
      hiter_eq 2 (by decide)]
    simp only [iteratedDeriv_zero, iteratedDeriv_succ, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      inv_one, sub_zero, one_pow, mul_one, smul_eq_mul]
    have hg0 : g 0 = u x := by simp [g]
    have hdg0 : deriv g 0 = fderiv ℝ u x y := by
      rw [(hasDerivAt_line_of_harmonicAt (hu (x + (0 : ℝ) • y) (hseg 0 h0_mem))).deriv,
        ← fderiv_apply_eq_sum_coords]
      simp
    have hddg0 : deriv (deriv g) 0 = ∑ i : Fin d, ∑ j : Fin d,
        y i * y j *
          fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) x
            (EuclideanSpace.single j (1 : ℝ)) := by
      simpa using (hasDerivAt_deriv_line_of_harmonicOnNhd hu (hseg 0 h0_mem)).deriv
    rw [hg0, hdg0, hddg0]; norm_num
  have hrem_eq : g 1 - taylorWithinEval g 2 (Icc (0 : ℝ) 1) 0 1 =
      u (x + y) - u x - fderiv ℝ u x y -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          y i * y j *
            fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single j (1 : ℝ)) := by
    rw [htay]; simp only [g, one_smul]; ring
  rw [← hrem_eq, hξ_eq]
  have hiter3 : iteratedDeriv 3 g ξ =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, y i * y j * y k *
        fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
          (EuclideanSpace.single j (1 : ℝ))) (x + ξ • y)
          (EuclideanSpace.single k (1 : ℝ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_deriv_line_of_harmonicOnNhd hu (hseg ξ hξ_Icc)).deriv
  have hbξ : ball (x + ξ • y) (R / 2) ⊆ ball x R := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have h1 : dist (x + ξ • y) x ≤ R / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ_Icc.1]
      exact (mul_le_mul hξ_Icc.2 hy (norm_nonneg y) zero_le_one).trans_eq (one_mul _)
    linarith [dist_triangle z (x + ξ • y) x]
  have h3_bnd : ∀ i j k : Fin d,
      |fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
          (EuclideanSpace.single j (1 : ℝ))) (x + ξ • y)
          (EuclideanSpace.single k (1 : ℝ))| ≤
        (12 * (d : ℝ)) ^ 3 * M / R ^ 3 := by
    intro i j k
    have h := abs_fderiv_third_single_le_of_harmonicOnNhd (half_pos hR) (hu.mono hbξ)
      (fun z hz ↦ hM z (hbξ hz)) i j k
    refine h.trans_eq ?_
    field_simp [hR.ne']
    ring
  have hS : ∑ i : Fin d, |y i| ≤ √(d : ℝ) * ‖y‖ := sum_abs_le_sqrt_mul_norm y
  have hS_nonneg : 0 ≤ ∑ i : Fin d, |y i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hiter3_abs : |iteratedDeriv 3 g ξ| ≤ (12 * (d : ℝ) * √(d : ℝ)) ^ 3 * M * (‖y‖ / R) ^ 3 := by
    rw [hiter3]
    calc |∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, y i * y j * y k *
            fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
              (EuclideanSpace.single j (1 : ℝ))) (x + ξ • y)
              (EuclideanSpace.single k (1 : ℝ))|
        ≤ ∑ i : Fin d, |∑ j : Fin d, ∑ k : Fin d, y i * y j * y k *
            fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) w
              (EuclideanSpace.single j (1 : ℝ))) (x + ξ • y)
              (EuclideanSpace.single k (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            |y i| * |y j| * |y k| * ((12 * (d : ℝ)) ^ 3 * M / R ^ 3) := by
          refine Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (h3_bnd i j k) (by positivity)
      _ = (∑ i : Fin d, |y i|) ^ 3 * ((12 * (d : ℝ)) ^ 3 * M / R ^ 3) :=
          sum_triple_abs_mul_const y _
      _ ≤ (√(d : ℝ) * ‖y‖) ^ 3 * ((12 * (d : ℝ)) ^ 3 * M / R ^ 3) := by gcongr
      _ = (12 * (d : ℝ) * √(d : ℝ)) ^ 3 * M * (‖y‖ / R) ^ 3 := by
          field_simp [hR.ne']
  simp only [sub_zero, one_pow, mul_one, show ((2 + 1).factorial : ℝ) = 6 by norm_num]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  linarith

/-- **Discrete symmetric averaging estimate for bounded harmonic functions.**
Let `u : EuclideanSpace ℝ (Fin d) → ℝ` be harmonic and bounded by `M` on `ball x R` (`0 < R`).
Let `μ` be a finite measure on `EuclideanSpace ℝ (Fin d)` supported on `closedBall 0 rStep` with
`rStep ≤ R / 2`, having zero first moments (`∫ y, y i ∂μ = 0`), uncorrelated distinct coordinates
(`∫ y, y i * y j ∂μ = 0` for `i ≠ j`), and equal second moments (`∫ y, y i ^ 2 ∂μ = σSq`). Then
`|∫ y, (u (x + y) - u x) ∂μ| ≤ μ.real univ * ((12 * d * √d) ^ 3 / 6 * M * (rStep / R) ^ 3)`. -/
theorem abs_integral_sub_le_of_harmonicOnNhd_symmetric {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {R M rStep σSq : ℝ}
    (hR : 0 < R) (hrStep : rStep ≤ R / 2)
    (hu : HarmonicOnNhd u (ball x R)) (hM : ∀ z ∈ ball x R, |u z| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ rStep)
    (hmean : ∀ i : Fin d, ∫ y, y i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then σSq else 0) :
    |∫ y, (u (x + y) - u x) ∂μ| ≤
      μ.real Set.univ * ((12 * (d : ℝ) * √(d : ℝ)) ^ 3 / 6 * M * (rStep / R) ^ 3) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_ball_self hR))
  let H : Fin d → Fin d → ℝ := fun i j ↦
    fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ))
  let lin : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ u x y
  let quad : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, y i * y j * H i j
  let rem : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u (x + y) - u x - lin y - quad y
  have hcoord_le : ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d), |y i| ≤ ‖y‖ := fun y i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hint_coord : ∀ i : Fin d, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) μ := fun i ↦
    Integrable.of_bound (PiLp.continuous_apply 2 _ i).aestronglyMeasurable rStep
      (hsupp.mono fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact (hcoord_le y i).trans hy)
  have hint_prod : ∀ i j : Fin d, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i * y j) μ :=
    fun i j ↦
    Integrable.of_bound
      ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).aestronglyMeasurable
      (rStep * rStep) (hsupp.mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hi : |y i| ≤ rStep := (hcoord_le y i).trans hy
        have hj : |y j| ≤ rStep := (hcoord_le y j).trans hy
        exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg (y i)).trans hi))
  have hlin_eq : lin = fun y ↦
      ∑ i : Fin d, y i * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) :=
    funext fun _ ↦ fderiv_apply_eq_sum_coords
  have hint_lin : Integrable lin μ := by
    rw [hlin_eq]
    exact integrable_finsetSum _ fun i _ ↦ (hint_coord i).mul_const _
  have hI_lin : ∫ y, lin y ∂μ = 0 := by
    rw [hlin_eq, integral_finsetSum _ fun i _ ↦ (hint_coord i).mul_const _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_mul_const, hmean i, zero_mul]
  have hint_quad : Integrable quad μ :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_prod i j).mul_const _).const_mul _
  have hI_quad : ∫ y, quad y ∂μ = 0 := by
    dsimp only [quad]
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hint_prod i j).mul_const _]
    have hsum : ∑ i : Fin d, ∫ y, (∑ j : Fin d, y i * y j * H i j) ∂μ =
        σSq * ∑ i : Fin d, H i i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hint_prod i j).mul_const _]
      have hterm : ∀ j : Fin d, ∫ y, y i * y j * H i j ∂μ =
          if i = j then σSq * H i j else 0 := fun j ↦ by
        rw [integral_mul_const, hcov i j]
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [hsum, sum_fderiv_fderiv_single_eq_zero_of_harmonicAt (hu x (mem_ball_self hR)),
      mul_zero, mul_zero]
  have hint_diff : Integrable (fun y ↦ u (x + y) - u x) μ := by
    have hball_sub : ∀ y, ‖y‖ ≤ rStep → x + y ∈ ball x R := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hmeas : AEStronglyMeasurable (fun y ↦ u (x + y) - u x) μ := by
      classical
      have hcont : ContinuousOn (fun y ↦ u (x + y) - u x)
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) rStep) :=
        (hu.continuousOn.comp (continuousOn_const.add continuousOn_id)
          (fun y hy ↦ hball_sub y (by simpa [mem_closedBall_zero_iff] using hy))).sub
          continuousOn_const
      have hae : (fun y ↦ u (x + y) - u x) =ᵐ[μ]
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) rStep).piecewise
            (fun y ↦ u (x + y) - u x) (fun _ ↦ 0) := by
        filter_upwards [hsupp] with y hy
        rw [Set.piecewise_eq_of_mem _ _ _ (by simpa [mem_closedBall_zero_iff] using hy)]
      have hmeas_pw : Measurable ((closedBall (0 : EuclideanSpace ℝ (Fin d)) rStep).piecewise
          (fun y ↦ u (x + y) - u x) (fun _ ↦ 0)) :=
        hcont.measurable_piecewise continuous_zero.continuousOn measurableSet_closedBall
      exact hmeas_pw.aestronglyMeasurable.congr hae.symm
    refine Integrable.of_bound hmeas (2 * M) (hsupp.mono fun y hy ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hM (x + y) (hball_sub y hy)
    have h2 := hM x (mem_ball_self hR)
    exact (abs_sub _ _).trans (by linarith)
  have hint_rem : Integrable rem μ := (hint_diff.sub hint_lin).sub hint_quad
  have hint_rl : Integrable (fun y ↦ rem y + lin y) μ := hint_rem.add hint_lin
  have hI_eq : ∫ y, (u (x + y) - u x) ∂μ = ∫ y, rem y ∂μ := by
    have hfun : (fun y ↦ u (x + y) - u x) = fun y ↦ (rem y + lin y) + quad y := by
      ext y; dsimp only [rem]; ring
    rw [hfun, integral_add hint_rl hint_quad,
      integral_add hint_rem hint_lin, hI_lin, hI_quad, add_zero, add_zero]
  rw [hI_eq]
  have hrem_ae : ∀ᵐ y ∂μ, ‖rem y‖ ≤
      (12 * (d : ℝ) * √(d : ℝ)) ^ 3 / 6 * M * (rStep / R) ^ 3 := by
    filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs]
    have h1 := abs_taylor_sub_le_of_harmonicOnNhd hR hu hM (hy.trans hrStep)
    have hstep_le : (‖y‖ / R) ^ 3 ≤ (rStep / R) ^ 3 := by gcongr
    have hc_nonneg : 0 ≤ (12 * (d : ℝ) * √(d : ℝ)) ^ 3 / 6 * M := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hstep_le hc_nonneg)
  have hnorm_le := norm_integral_le_of_norm_le_const hrem_ae
  rw [Real.norm_eq_abs] at hnorm_le
  exact hnorm_le.trans_eq (by ring)

end TaylorAndAveraging

/-! ### Uniform and scale-invariant Harnack inequalities on nested open cubes -/

section CubeHarnack

/-- **Uniform Harnack inequality on nested open cubes.**
For every `0 < r < R`, there exists `C > 0` such that every function `u` harmonic and nonnegative
on `openCube d R` satisfies `u x ≤ C * u y` for all `x, y ∈ closure (openCube d r)`. -/
theorem exists_harnack_openCube (d : ℕ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      HarmonicOnNhd u (openCube d R) → (∀ z ∈ openCube d R, 0 ≤ u z) →
      ∀ x ∈ closure (openCube d r), ∀ y ∈ closure (openCube d r), u x ≤ C * u y := by
  obtain ⟨C, -, hC⟩ := (isCompact_closure_openCube d r).harnack_inequality
    (isOpen_openCube d R) (isPreconnected_openCube d R) (closure_openCube_subset_openCube hr hrR)
  refine ⟨max C 1, by positivity, fun u hu h0 x hx y hy ↦ ?_⟩
  have hy_nn : 0 ≤ u y := h0 y (closure_openCube_subset_openCube hr hrR hy)
  exact (hC u hu h0 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hy_nn)

/-- **Scale-invariant Harnack inequality on nested open cubes.**
For every `0 < ρ < 1`, there exists `C > 0` independent of `R > 0` such that for every `R > 0`
and every function `u` harmonic and nonnegative on `openCube d R`,
`u x ≤ C * u y` for all `x, y ∈ closure (openCube d (ρ * R))`. -/
theorem exists_harnack_openCube_scale_invariant (d : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      HarmonicOnNhd u (openCube d R) → (∀ z ∈ openCube d R, 0 ≤ u z) →
      ∀ x ∈ closure (openCube d (ρ * R)), ∀ y ∈ closure (openCube d (ρ * R)),
        u x ≤ C * u y := by
  obtain ⟨C, hCpos, hC⟩ := exists_harnack_openCube d hρ0 hρ1
  refine ⟨C, hCpos, fun {R} hR u hu h0 x hx y hy ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u (R • z)
  have hv_harm : HarmonicOnNhd v (openCube d 1) := by
    rw [← preimage_smul_openCube hR]
    exact (TauCeti.harmonicOnNhd_comp_smul_right_iff R hR.ne').2 hu
  have hv_nn : ∀ z ∈ openCube d 1, 0 ≤ v z := fun z hz ↦ by
    apply h0
    have hz' : z ∈ (fun w : EuclideanSpace ℝ (Fin d) ↦ R • w) ⁻¹' openCube d R := by
      rwa [preimage_smul_openCube hR]
    exact hz'
  have hx' : R⁻¹ • x ∈ closure (openCube d ρ) := by
    rw [mem_closure_openCube_iff hρ0]
    intro i
    have hxi := (mem_closure_openCube_iff (mul_pos hρ0 hR)).1 hx i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR)]
    rw [inv_mul_le_iff₀ hR]
    linarith
  have hy' : R⁻¹ • y ∈ closure (openCube d ρ) := by
    rw [mem_closure_openCube_iff hρ0]
    intro i
    have hyi := (mem_closure_openCube_iff (mul_pos hρ0 hR)).1 hy i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR)]
    rw [inv_mul_le_iff₀ hR]
    linarith
  have hres := hC v hv_harm hv_nn (R⁻¹ • x) hx' (R⁻¹ • y) hy'
  simpa only [v, smul_inv_smul₀ hR.ne'] using hres

end CubeHarnack

/-! ### Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the affine function
`u x = x 0 + 2` is harmonic and strictly positive on `openCube 2 1`. -/
theorem exists_harmonicOnNhd_pos_openCube_finTwo :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u (openCube 2 1) ∧ ∀ x ∈ openCube 2 1, 0 < u x := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  refine ⟨fun x ↦ L x + 2, ?_, fun x hx ↦ ?_⟩
  · intro x _
    refine ⟨L.contDiff.contDiffAt.add contDiffAt_const, ?_⟩
    filter_upwards with z
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ L y + 2)) z := by
      have hf : fderiv ℝ (fun y ↦ L y + 2) = fun _ ↦ L := by
        funext y
        exact (L.hasFDerivAt.add_const (2 : ℝ)).fderiv
      rw [hf]
      exact differentiableAt_const L
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hf : (fun y ↦ fderiv ℝ (fun w ↦ L w + 2) y (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        fun _ ↦ L (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      funext y
      rw [(L.hasFDerivAt.add_const (2 : ℝ)).fderiv]
    rw [hf, fderiv_const_apply]; simp
  · have h0 : |x 0| < 1 := hx 0
    have hL : L x = x 0 := rfl
    dsimp only
    rw [hL]
    linarith [(abs_lt.1 h0).1]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the squared Euclidean norm `v x = ‖x‖ ^ 2`
is not harmonic on `openCube 2 1` (since `Δ v = 4 ≠ 0`). -/
theorem exists_not_harmonicOnNhd_openCube_finTwo :
    ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ HarmonicOnNhd v (openCube 2 1) := by
  refine ⟨fun x ↦ ‖x‖ ^ 2, fun hv ↦ ?_⟩
  have h0 : Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 = 0 :=
    laplacian_eq_zero_of_harmonicAt (hv 0 (zero_mem_openCube one_pos))
  rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin] at h0
  norm_num at h0

end Witnesses

end InnerProductSpace
