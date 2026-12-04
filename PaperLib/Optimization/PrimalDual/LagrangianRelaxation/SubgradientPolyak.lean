module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import PaperLib.Optimization.FirstOrder.PolyakStepsize

/-!
# Lagrangian Dual Subgradient, Surrogate Polyak Steps, and Feasibility-Refutation Level Bounds

Subgradient-ascent and surrogate-subgradient distance-contraction theory for Lagrangian dual
maximization on real inner product spaces. Building directly on the real inner-product displacement
identity `TauCeti.norm_sub_smul_sub_sq` from `PaperLib.Optimization.FirstOrder.PolyakStepsize`,
this module develops:

1. Exact equivalences between one-step Euclidean ball contraction/expansion, linear halfspace
   inequalities, and quadratic-ball contraction factors `√(1 - 2 ν s)` (including closed-ball
   characterization for `ν > 0` and unconditional implication to the linear halfspace for
   `ν ≥ 0`).
2. Polyak's non-summable diminishing-stepsize convergence theorem for dual supergradient ascent,
   together with a `runningMax` API and the canonical harmonic step-size schedule `s₀ / (k + 1)`.
3. Zhao–Luh–Wang surrogate step contraction, contrapositive step-size lower bounds (including the
   unconditional weak and strict non-contraction bounds without assuming `g ≠ 0`), and inductive
   surrogate gap preservation.
4. Windowed contraction, linear-halfspace, and quadratic-contraction feasibility predicates
   (`ContractionFeasible`, `HalfspaceFeasible`, `QuadraticContractionFeasible`), together with the
   feasibility-refutation dual level bound `qStar < sup' levelEstimateEntry`.

Concrete positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` (demonstrating halfspace
infeasibility with universal strict level-bound certification across `0 < γ ≤ 2`, sharpness of the
relaxation thresholds `γ ≤ 2` and `γ ≤ 1`, and strict separation between halfspace and
quadratic-contraction feasibility for every `ν > 0`) are verified as `private` theorems.

## Main definitions

* `PaperLib.Optimization.runningMax`: running maximum `max_{0 ≤ j ≤ k} u j` of a real sequence.
* `PaperLib.Optimization.ContractionFeasible`: windowed non-expansive contraction feasibility on
  `[k₀, k₀ + n)`.
* `PaperLib.Optimization.QuadraticContractionFeasible`: windowed quadratic-factor contraction
  feasibility with modulus `ν`.
* `PaperLib.Optimization.HalfspaceFeasible`: windowed linear halfspace feasibility predicate.
* `PaperLib.Optimization.levelEstimateEntry`: implied dual level estimate
  `γ⁻¹ * s * ‖g‖ ^ 2 + Lval`.

## Main results

* **Halfspace and quadratic-ball equivalences**: `PaperLib.Optimization.norm_sub_add_smul_sq`,
  `PaperLib.Optimization.norm_sub_add_smul_le_iff`,
  `PaperLib.Optimization.norm_sub_add_smul_lt_iff`,
  `PaperLib.Optimization.norm_sub_add_smul_gt_iff`,
  `PaperLib.Optimization.norm_sub_add_smul_le_sqrt_mul_iff`,
  `PaperLib.Optimization.norm_sub_add_smul_le_sqrt_mul_iff_ball`,
  `PaperLib.Optimization.halfspace_of_quadratic_ineq`,
  `PaperLib.Optimization.norm_sub_add_smul_le_of_sqrt_mul`.
* **Non-summable diminishing-stepsize convergence and running maximum**:
  `PaperLib.Optimization.exists_sub_lt_of_nonsummable_stepsize`,
  `PaperLib.Optimization.runningMax_def`, `PaperLib.Optimization.runningMax_zero`,
  `PaperLib.Optimization.runningMax_succ`, `PaperLib.Optimization.le_runningMax`,
  `PaperLib.Optimization.runningMax_mono`, `PaperLib.Optimization.runningMax_le_iff`,
  `PaperLib.Optimization.tendsto_runningMax_of_nonsummable_stepsize`,
  `PaperLib.Optimization.harmonic_stepsize_nonsummable`.
* **Zhao–Luh–Wang surrogate steps and gap preservation**:
  `PaperLib.Optimization.norm_sub_add_smul_sq_le_of_surrogate_support`,
  `PaperLib.Optimization.norm_sub_add_smul_lt_of_surrogate_step`,
  `PaperLib.Optimization.surrogate_step_ge_of_norm_ge`,
  `PaperLib.Optimization.surrogate_polynomial_le_of_norm_ge`,
  `PaperLib.Optimization.surrogate_step_gt_and_level_gt_of_norm_gt`,
  `PaperLib.Optimization.surrogate_gap_preserved`.
* **Feasibility-refutation dual level bounds**:
  `PaperLib.Optimization.contractionFeasible_def`,
  `PaperLib.Optimization.contractionFeasible_iff`,
  `PaperLib.Optimization.contractionFeasible_zero`,
  `PaperLib.Optimization.halfspaceFeasible_def`,
  `PaperLib.Optimization.halfspaceFeasible_iff`,
  `PaperLib.Optimization.halfspaceFeasible_zero`,
  `PaperLib.Optimization.quadraticContractionFeasible_def`,
  `PaperLib.Optimization.quadraticContractionFeasible_iff`,
  `PaperLib.Optimization.quadraticContractionFeasible_zero`,
  `PaperLib.Optimization.contractionFeasible_iff_halfspaceFeasible`,
  `PaperLib.Optimization.contractionFeasible_of_quadraticContractionFeasible`,
  `PaperLib.Optimization.pos_of_not_exists_contractionFeasible`,
  `PaperLib.Optimization.pos_of_not_exists_halfspaceFeasible`,
  `PaperLib.Optimization.levelEstimateEntry_def`,
  `PaperLib.Optimization.levelEstimateEntry_zero_grad`,
  `PaperLib.Optimization.levelEstimateEntry_zero_step`,
  `PaperLib.Optimization.eq_surrogate_stepsize_iff_eq_levelEstimateEntry`,
  `PaperLib.Optimization.exists_surrogate_step_gt_of_not_exists_contractionFeasible`,
  `PaperLib.Optimization.lt_sup'_levelEstimateEntry_of_not_exists_contractionFeasible`,
  `PaperLib.Optimization.lt_sup'_levelEstimateEntry_of_not_exists_halfspaceFeasible`.

## References

* B. T. Polyak, *Minimization of unsmooth functionals*, USSR Computational Mathematics and
  Mathematical Physics 9 (1969), 14–29. DOI: `10.1016/0041-5553(69)90061-5`.
* X. Zhao, P. B. Luh, and J. Wang, *Surrogate Gradient Algorithm for Lagrangian Relaxation*,
  Journal of Optimization Theory and Applications 100 (1999), 699–712.
  DOI: `10.1023/a:1022646725208`.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming*, Wiley, 2005.
  DOI: `10.1002/0471787779`.
* M. A. Bragin, P. B. Luh, J. H. Yan, N. Yu, and G. A. Stern, *Convergence of the Surrogate
  Lagrangian Relaxation Method*, Journal of Optimization Theory and Applications 164 (2014),
  173–201. DOI: `10.1007/s10957-014-0561-3`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017.
  DOI: `10.1137/1.9781611974997`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Linear-halfspace and quadratic-ball contraction equivalences -/

section HalfspaceBall

/-- Quadratic-contraction implies non-expansive contraction whenever `0 ≤ s` and `0 ≤ ν`, even
without the upper bound `2 * ν * s ≤ 1` (since `Real.sqrt (1 - 2 * ν * s) ≤ 1`). -/
theorem norm_sub_add_smul_le_of_sqrt_mul {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    {μ lam g : E} {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν)
    (h : ‖μ - (lam + s • g)‖ ≤ Real.sqrt (1 - 2 * ν * s) * ‖μ - lam‖) :
    ‖μ - (lam + s • g)‖ ≤ ‖μ - lam‖ := by
  have hsqrt : Real.sqrt (1 - 2 * ν * s) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact real inner-product expansion for a dual ascent displacement `lam + s • g` relative to a
reference point `μ`, obtained directly from `TauCeti.norm_sub_smul_sub_sq`. -/
theorem norm_sub_add_smul_sq (μ lam g : E) (s : ℝ) :
    ‖μ - (lam + s • g)‖ ^ 2 = ‖μ - lam‖ ^ 2 - 2 * s * ⟪μ - lam, g⟫_ℝ + s ^ 2 * ‖g‖ ^ 2 := by
  have hsub : μ - (lam + s • g) = μ - s • g - lam := by abel
  rw [hsub, TauCeti.norm_sub_smul_sub_sq, real_inner_comm]

/-- For a positive step size `s > 0`, one-step non-expansion `‖μ - (lam + s • g)‖ ≤ ‖μ - lam‖`
is equivalent to the linear halfspace inequality `s * ‖g‖ ^ 2 ≤ 2 * ⟪μ - lam, g⟫_ℝ`. -/
theorem norm_sub_add_smul_le_iff {μ lam g : E} {s : ℝ} (hs : 0 < s) :
    ‖μ - (lam + s • g)‖ ≤ ‖μ - lam‖ ↔ s * ‖g‖ ^ 2 ≤ 2 * ⟪μ - lam, g⟫_ℝ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_add_smul_sq]
  constructor
  · intro h
    have hmul : s * (s * ‖g‖ ^ 2) ≤ s * (2 * ⟪μ - lam, g⟫_ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hs
  · intro h
    have hmul : s * (s * ‖g‖ ^ 2) ≤ s * (2 * ⟪μ - lam, g⟫_ℝ) :=
      mul_le_mul_of_nonneg_left h hs.le
    linarith

/-- For a positive step size `s > 0`, strict one-step contraction
`‖μ - (lam + s • g)‖ < ‖μ - lam‖` is equivalent to the strict linear halfspace inequality
`s * ‖g‖ ^ 2 < 2 * ⟪μ - lam, g⟫_ℝ`. -/
theorem norm_sub_add_smul_lt_iff {μ lam g : E} {s : ℝ} (hs : 0 < s) :
    ‖μ - (lam + s • g)‖ < ‖μ - lam‖ ↔ s * ‖g‖ ^ 2 < 2 * ⟪μ - lam, g⟫_ℝ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_add_smul_sq]
  constructor
  · intro h
    have hmul : s * (s * ‖g‖ ^ 2) < s * (2 * ⟪μ - lam, g⟫_ℝ) := by linarith
    exact lt_of_mul_lt_mul_left hmul hs.le
  · intro h
    have hmul : s * (s * ‖g‖ ^ 2) < s * (2 * ⟪μ - lam, g⟫_ℝ) :=
      mul_lt_mul_of_pos_left h hs
    linarith

/-- For `s > 0` and `2 * ν * s ≤ 1`, quadratic-factor contraction
`‖μ - (lam + s • g)‖ ≤ Real.sqrt (1 - 2 * ν * s) * ‖μ - lam‖` is equivalent to the quadratic ball
inequality `2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2 ≤ 0`. -/
theorem norm_sub_add_smul_le_sqrt_mul_iff {μ lam g : E} {s ν : ℝ} (hs : 0 < s)
    (hνs : 2 * ν * s ≤ 1) :
    ‖μ - (lam + s • g)‖ ≤ Real.sqrt (1 - 2 * ν * s) * ‖μ - lam‖ ↔
      2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2 ≤ 0 := by
  have hrhs_nonneg : 0 ≤ Real.sqrt (1 - 2 * ν * s) * ‖μ - lam‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nonneg, norm_sub_add_smul_sq, mul_pow,
    Real.sq_sqrt (sub_nonneg.2 hνs)]
  constructor
  · intro h
    have hmul : s * (2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2) ≤ s * 0 := by
      linarith
    exact le_of_mul_le_mul_left hmul hs
  · intro h
    have hmul : s * (2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2) ≤ s * 0 :=
      mul_le_mul_of_nonneg_left h hs.le
    linarith

/-- For a positive step size `s > 0`, strict one-step expansion
`‖μ - lam‖ < ‖μ - (lam + s • g)‖` is equivalent to the strict linear halfspace inequality
`2 * ⟪μ - lam, g⟫_ℝ < s * ‖g‖ ^ 2`. -/
theorem norm_sub_add_smul_gt_iff {μ lam g : E} {s : ℝ} (hs : 0 < s) :
    ‖μ - lam‖ < ‖μ - (lam + s • g)‖ ↔ 2 * ⟪μ - lam, g⟫_ℝ < s * ‖g‖ ^ 2 := by
  rw [← not_le, norm_sub_add_smul_le_iff hs, not_le]

/-- For `s > 0`, `ν > 0`, and `2 * ν * s ≤ 1`, quadratic-factor contraction
`‖μ - (lam + s • g)‖ ≤ Real.sqrt (1 - 2 * ν * s) * ‖μ - lam‖` is equivalent to membership in
the closed ball `‖μ - (lam + (2 * ν)⁻¹ • g)‖ ≤ (Real.sqrt (1 - 2 * ν * s) / (2 * ν)) * ‖g‖`. -/
theorem norm_sub_add_smul_le_sqrt_mul_iff_ball {μ lam g : E} {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν)
    (hνs : 2 * ν * s ≤ 1) :
    ‖μ - (lam + s • g)‖ ≤ Real.sqrt (1 - 2 * ν * s) * ‖μ - lam‖ ↔
      ‖μ - (lam + (2 * ν)⁻¹ • g)‖ ≤ (Real.sqrt (1 - 2 * ν * s) / (2 * ν)) * ‖g‖ := by
  rw [norm_sub_add_smul_le_sqrt_mul_iff hs hνs]
  have h2ν : 0 < 2 * ν := by positivity
  have hrhs_nonneg : 0 ≤ (Real.sqrt (1 - 2 * ν * s) / (2 * ν)) * ‖g‖ :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) h2ν.le) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nonneg, norm_sub_add_smul_sq, mul_pow, div_pow,
    Real.sq_sqrt (sub_nonneg.2 hνs)]
  have heq :
      2 * ν * (‖μ - lam‖ ^ 2 - 2 * (2 * ν)⁻¹ * ⟪μ - lam, g⟫_ℝ + (2 * ν)⁻¹ ^ 2 * ‖g‖ ^ 2) -
        2 * ν * ((1 - 2 * ν * s) / (2 * ν) ^ 2 * ‖g‖ ^ 2) =
        2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2 := by
    field_simp
    ring
  constructor
  · intro h
    have hmul :
        2 * ν * (‖μ - lam‖ ^ 2 - 2 * (2 * ν)⁻¹ * ⟪μ - lam, g⟫_ℝ + (2 * ν)⁻¹ ^ 2 * ‖g‖ ^ 2) ≤
          2 * ν * ((1 - 2 * ν * s) / (2 * ν) ^ 2 * ‖g‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul h2ν
  · intro h
    have hmul :
        2 * ν * (‖μ - lam‖ ^ 2 - 2 * (2 * ν)⁻¹ * ⟪μ - lam, g⟫_ℝ + (2 * ν)⁻¹ ^ 2 * ‖g‖ ^ 2) ≤
          2 * ν * ((1 - 2 * ν * s) / (2 * ν) ^ 2 * ‖g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h h2ν.le
    linarith

/-- For `ν ≥ 0`, the quadratic ball inequality
`2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2 ≤ 0` implies the linear halfspace
inequality `s * ‖g‖ ^ 2 ≤ 2 * ⟪μ - lam, g⟫_ℝ`, without requiring `2 * ν * s ≤ 1`. -/
theorem halfspace_of_quadratic_ineq {μ lam g : E} {s ν : ℝ} (hν : 0 ≤ ν)
    (h : 2 * ν * ‖μ - lam‖ ^ 2 - 2 * ⟪μ - lam, g⟫_ℝ + s * ‖g‖ ^ 2 ≤ 0) :
    s * ‖g‖ ^ 2 ≤ 2 * ⟪μ - lam, g⟫_ℝ := by
  have hquad : 0 ≤ 2 * ν * ‖μ - lam‖ ^ 2 := by positivity
  linarith

end HalfspaceBall

/-! ### Running maximum and Polyak non-summable diminishing-stepsize convergence -/

section RunningMax

/-- Running maximum `max_{0 ≤ j ≤ k} u j` of a real sequence `u : ℕ → ℝ`. -/
def runningMax (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one u

/-- Defining formula for `PaperLib.Optimization.runningMax`. -/
theorem runningMax_def (u : ℕ → ℝ) (k : ℕ) :
    runningMax u k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one u := by
  unfold runningMax; rfl

@[simp, grind =] theorem runningMax_zero (u : ℕ → ℝ) : runningMax u 0 = u 0 := by
  rw [runningMax_def]
  simp

@[simp, grind =] theorem runningMax_succ (u : ℕ → ℝ) (k : ℕ) :
    runningMax u (k + 1) = max (runningMax u k) (u (k + 1)) := by
  apply le_antisymm
  · rw [runningMax_def, Finset.sup'_le_iff]
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with hlt | rfl
    · exact le_max_of_le_left (Finset.le_sup' u (Finset.mem_range.2 hlt))
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [runningMax_def, runningMax_def]
      exact Finset.sup'_le _ _ fun j hj ↦
        Finset.le_sup' u (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj)))
    · rw [runningMax_def]
      exact Finset.le_sup' u (Finset.mem_range.2 (Nat.lt_succ_self (k + 1)))

/-- Any value `u j` with `j ≤ k` is bounded above by `runningMax u k`. -/
theorem le_runningMax (u : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) : u j ≤ runningMax u k := by
  rw [runningMax_def]
  exact Finset.le_sup' u (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))

/-- The running maximum sequence `runningMax u` is monotone non-decreasing. -/
theorem runningMax_mono (u : ℕ → ℝ) : Monotone (runningMax u) := by
  intro a b hab
  rw [runningMax_def]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  exact le_runningMax u ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hab)

/-- Upper-bound characterization of `runningMax u k`: `runningMax u k ≤ a` iff `u j ≤ a` for
every `j ≤ k`. -/
theorem runningMax_le_iff {u : ℕ → ℝ} {k : ℕ} {a : ℝ} :
    runningMax u k ≤ a ↔ ∀ j ≤ k, u j ≤ a := by
  rw [runningMax_def, Finset.sup'_le_iff]
  constructor
  · intro h j hj
    exact h j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · intro h j hj
    exact h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- The harmonic step-size schedule `k ↦ s₀ / (k + 1)` with `s₀ > 0` is strictly positive,
vanishes at infinity, and is non-summable. -/
theorem harmonic_stepsize_nonsummable {s₀ : ℝ} (hs₀ : 0 < s₀) :
    (∀ k : ℕ, 0 < s₀ / ((k : ℝ) + 1)) ∧
      Filter.Tendsto (fun k : ℕ ↦ s₀ / ((k : ℝ) + 1)) Filter.atTop (nhds 0) ∧
      ¬ Summable (fun k : ℕ ↦ s₀ / ((k : ℝ) + 1)) := by
  refine ⟨fun k ↦ div_pos hs₀ (by positivity), ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun k : ℕ ↦ s₀ * (1 / ((k : ℝ) + 1))) Filter.atTop
        (nhds (s₀ * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s₀
    rw [mul_zero] at h1
    refine h1.congr fun k ↦ ?_
    ring
  · intro hsum
    have hmul : Summable (fun k : ℕ ↦ s₀⁻¹ * (s₀ / ((k : ℝ) + 1))) := hsum.mul_left s₀⁻¹
    have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      refine hmul.congr fun k ↦ ?_
      rw [Nat.cast_add, Nat.cast_one]
      have hs₀_ne : s₀ ≠ 0 := hs₀.ne'
      field_simp
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hshift)

end RunningMax

section NonsummableSubgradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Polyak (1967) non-summable diminishing-stepsize subgradient convergence:** if dual ascent
iterates `lam (k + 1) = lam k + s k • g k` satisfy the supergradient inequality
`q lamStar - q (lam k) ≤ ⟪g k, lamStar - lam k⟫_ℝ` with uniformly bounded supergradients
`‖g k‖ ≤ G` and positive, vanishing, non-summable step sizes `s`, then the dual gap
`q lamStar - q (lam k)` becomes arbitrarily small along the sequence. -/
theorem exists_sub_lt_of_nonsummable_stepsize {q : E → ℝ} {lamStar : E} {lam g : ℕ → E}
    {s : ℕ → ℝ} {G : ℝ}
    (hstep : ∀ k, lam (k + 1) = lam k + s k • g k)
    (hsup : ∀ k, q lamStar - q (lam k) ≤ ⟪g k, lamStar - lam k⟫_ℝ)
    (hbd : ∀ k, ‖g k‖ ≤ G)
    (hs_pos : ∀ k, 0 < s k)
    (hs_tendsto : Filter.Tendsto s Filter.atTop (nhds 0))
    (hs_nonsum : ¬ Summable s) :
    ∀ ε > 0, ∃ k : ℕ, q lamStar - q (lam k) < ε := by
  intro ε hε
  by_contra! hge
  have hprod : Filter.Tendsto (fun k ↦ s k * G ^ 2) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hs_tendsto.mul_const (G ^ 2)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (hprod.eventually (Iio_mem_nhds hε))
  have hone : ∀ k ≥ K₀,
      ε * s k ≤ ‖lamStar - lam k‖ ^ 2 - ‖lamStar - lam (k + 1)‖ ^ 2 := fun k hk ↦ by
    have hexp := norm_sub_add_smul_sq lamStar (lam k) (g k) (s k)
    rw [← hstep k, real_inner_comm] at hexp
    have hinner : ε ≤ ⟪g k, lamStar - lam k⟫_ℝ := (hge k).trans (hsup k)
    have hgn : ‖g k‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2
    have hsk : 0 < s k := hs_pos k
    have h1 : 2 * s k * ε ≤ 2 * s k * ⟪g k, lamStar - lam k⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    have h2 : s k ^ 2 * ‖g k‖ ^ 2 ≤ s k ^ 2 * G ^ 2 :=
      mul_le_mul_of_nonneg_left hgn (sq_nonneg _)
    have h3 : s k * (s k * G ^ 2) ≤ s k * ε :=
      mul_le_mul_of_nonneg_left (hK₀ k hk).le hsk.le
    linarith
  have htel : ∀ N : ℕ,
      ε * ∑ j ∈ Finset.range N, s (K₀ + j) ≤
        ‖lamStar - lam K₀‖ ^ 2 - ‖lamStar - lam (K₀ + N)‖ ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hN := hone (K₀ + N) (Nat.le_add_right K₀ N)
      rw [show K₀ + (N + 1) = K₀ + N + 1 by omega]
      linarith
  have hsum_shift : Summable (fun j : ℕ ↦ s (j + K₀)) := by
    refine summable_of_sum_range_le (c := ‖lamStar - lam K₀‖ ^ 2 / ε)
      (fun j ↦ (hs_pos (j + K₀)).le) fun N ↦ ?_
    rw [le_div_iff₀ hε]
    have hN := (htel N).trans (sub_le_self _ (sq_nonneg _))
    have hcomm : ∑ j ∈ Finset.range N, s (j + K₀) = ∑ j ∈ Finset.range N, s (K₀ + j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
    rw [hcomm, mul_comm]
    exact hN
  exact hs_nonsum ((summable_nat_add_iff K₀).1 hsum_shift)

/-- **Best-iterate convergence of Polyak's diminishing-stepsize subgradient ascent:** under the
hypotheses of `exists_sub_lt_of_nonsummable_stepsize` together with optimality
`q (lam k) ≤ q lamStar`, the running maximum `runningMax (fun k ↦ q (lam k))` converges to
`q lamStar`. -/
theorem tendsto_runningMax_of_nonsummable_stepsize {q : E → ℝ} {lamStar : E} {lam g : ℕ → E}
    {s : ℕ → ℝ} {G : ℝ}
    (hstep : ∀ k, lam (k + 1) = lam k + s k • g k)
    (hsup : ∀ k, q lamStar - q (lam k) ≤ ⟪g k, lamStar - lam k⟫_ℝ)
    (hmax : ∀ k, q (lam k) ≤ q lamStar)
    (hbd : ∀ k, ‖g k‖ ≤ G)
    (hs_pos : ∀ k, 0 < s k)
    (hs_tendsto : Filter.Tendsto s Filter.atTop (nhds 0))
    (hs_nonsum : ¬ Summable s) :
    Filter.Tendsto (runningMax (fun k ↦ q (lam k))) Filter.atTop (nhds (q lamStar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ :=
    exists_sub_lt_of_nonsummable_stepsize hstep hsup hbd hs_pos hs_tendsto hs_nonsum ε hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hlow : q (lam k₀) ≤ runningMax (fun j ↦ q (lam j)) k :=
    le_runningMax (fun j ↦ q (lam j)) hk
  have hhigh : runningMax (fun j ↦ q (lam j)) k ≤ q lamStar :=
    runningMax_le_iff.2 fun j _ ↦ hmax j
  rw [abs_of_nonpos (sub_nonpos.2 hhigh)]
  linarith

end NonsummableSubgradient

/-! ### Zhao–Luh–Wang surrogate step contraction and inductive gap preservation -/

section SurrogateStep

/-- **Zhao–Luh–Wang inductive surrogate gap preservation:** if `0 < γ ≤ 1`, `0 < s`, `g ≠ 0`,
`s < γ * (qStar - Lprev) / ‖g‖ ^ 2`, and `Lnext ≤ Lprev + s * ‖g‖ ^ 2`, then the surrogate
Lagrangian value remains strictly below the optimal dual value (`Lnext < qStar`). -/
theorem surrogate_gap_preserved {E : Type*} [NormedAddCommGroup E] {g : E}
    {γ s qStar Lprev Lnext : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hs_pos : 0 < s) (hg : g ≠ 0)
    (hs_lt : s < γ * (qStar - Lprev) / ‖g‖ ^ 2) (hL : Lnext ≤ Lprev + s * ‖g‖ ^ 2) :
    Lnext < qStar := by
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  have hmul : s * ‖g‖ ^ 2 < γ * (qStar - Lprev) := (lt_div_iff₀ hgn).1 hs_lt
  have hpos_prod : 0 < γ * (qStar - Lprev) := (mul_pos hs_pos hgn).trans hmul
  have hgap : 0 < qStar - Lprev := pos_of_mul_pos_right hpos_prod hγ_pos.le
  have hγ_gap : γ * (qStar - Lprev) ≤ qStar - Lprev := by
    nlinarith [hgap]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step squared-distance upper bound under a surrogate support inequality
`qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ` and nonnegative step size `s ≥ 0`. -/
theorem norm_sub_add_smul_sq_le_of_surrogate_support {lamStar lam g : E} {qStar Lval s : ℝ}
    (hsup : qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ) (hs : 0 ≤ s) :
    ‖lamStar - (lam + s • g)‖ ^ 2 ≤
      ‖lamStar - lam‖ ^ 2 + s * (s * ‖g‖ ^ 2 - 2 * (qStar - Lval)) := by
  rw [norm_sub_add_smul_sq, real_inner_comm]
  have hmul : 2 * s * (qStar - Lval) ≤ 2 * s * ⟪g, lamStar - lam⟫_ℝ :=
    mul_le_mul_of_nonneg_left hsup (mul_nonneg zero_le_two hs)
  linarith

/-- **Zhao–Luh–Wang strict surrogate-step contraction:** under the surrogate support inequality
`qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ`, with `0 < γ ≤ 2`, `g ≠ 0`, and
`0 < s < γ * (qStar - Lval) / ‖g‖ ^ 2`, the dual iterate strictly approaches `lamStar`. -/
theorem norm_sub_add_smul_lt_of_surrogate_step {lamStar lam g : E} {qStar Lval s γ : ℝ}
    (hsup : qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ) (hs_pos : 0 < s) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 2) (hg : g ≠ 0) (hs_lt : s < γ * (qStar - Lval) / ‖g‖ ^ 2) :
    ‖lamStar - (lam + s • g)‖ < ‖lamStar - lam‖ := by
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  have hmul : s * ‖g‖ ^ 2 < γ * (qStar - Lval) := (lt_div_iff₀ hgn).1 hs_lt
  have hpos_prod : 0 < γ * (qStar - Lval) := (mul_pos hs_pos hgn).trans hmul
  have hgap : 0 < qStar - Lval := pos_of_mul_pos_right hpos_prod hγ_pos.le
  rw [norm_sub_add_smul_lt_iff hs_pos, real_inner_comm]
  nlinarith [hgap]

/-- Contrapositive step-size lower bound: if a positive surrogate step with `0 < γ ≤ 2` and
`g ≠ 0` fails to strictly contract toward `lamStar`, then `γ * (qStar - Lval) / ‖g‖ ^ 2 ≤ s`. -/
theorem surrogate_step_ge_of_norm_ge {lamStar lam g : E} {qStar Lval s γ : ℝ}
    (hsup : qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ) (hs_pos : 0 < s) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 2) (hg : g ≠ 0) (hnorm : ‖lamStar - lam‖ ≤ ‖lamStar - (lam + s • g)‖) :
    γ * (qStar - Lval) / ‖g‖ ^ 2 ≤ s := by
  by_contra! hlt
  exact hnorm.not_gt (norm_sub_add_smul_lt_of_surrogate_step hsup hs_pos hγ_pos hγ_le hg hlt)

/-- Weak non-contraction contrapositive without assuming `g ≠ 0`: if
`‖lamStar - lam‖ ≤ ‖lamStar - (lam + s • g)‖` for `s > 0` and `0 < γ ≤ 2` under the surrogate
support inequality `qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ`, then
`2 * (qStar - Lval) ≤ s * ‖g‖ ^ 2` and `qStar ≤ γ⁻¹ * s * ‖g‖ ^ 2 + Lval`. -/
theorem surrogate_polynomial_le_of_norm_ge {lamStar lam g : E} {qStar Lval s γ : ℝ}
    (hsup : qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ) (hs_pos : 0 < s) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 2) (hnorm : ‖lamStar - lam‖ ≤ ‖lamStar - (lam + s • g)‖) :
    2 * (qStar - Lval) ≤ s * ‖g‖ ^ 2 ∧ qStar ≤ γ⁻¹ * s * ‖g‖ ^ 2 + Lval := by
  rw [← not_lt, norm_sub_add_smul_lt_iff hs_pos, not_lt, real_inner_comm] at hnorm
  have hpoly : 2 * (qStar - Lval) ≤ s * ‖g‖ ^ 2 := by linarith
  have hinv : (2 : ℝ)⁻¹ ≤ γ⁻¹ := (inv_le_inv₀ two_pos hγ_pos).2 hγ_le
  have hmul : (2 : ℝ)⁻¹ * (s * ‖g‖ ^ 2) ≤ γ⁻¹ * (s * ‖g‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hinv (mul_nonneg hs_pos.le (sq_nonneg _))
  refine ⟨hpoly, ?_⟩
  linarith [show γ⁻¹ * s * ‖g‖ ^ 2 = γ⁻¹ * (s * ‖g‖ ^ 2) by ring]

/-- Strict non-contraction contrapositive without assuming `g ≠ 0`: if
`‖lamStar - lam‖ < ‖lamStar - (lam + s • g)‖` for `s > 0` and `0 < γ ≤ 2` under the surrogate
support inequality `qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ`, then automatically `g ≠ 0`,
`γ * (qStar - Lval) / ‖g‖ ^ 2 < s`, and `qStar < γ⁻¹ * s * ‖g‖ ^ 2 + Lval`. -/
theorem surrogate_step_gt_and_level_gt_of_norm_gt {lamStar lam g : E} {qStar Lval s γ : ℝ}
    (hsup : qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ) (hs_pos : 0 < s) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 2) (hnorm : ‖lamStar - lam‖ < ‖lamStar - (lam + s • g)‖) :
    g ≠ 0 ∧ γ * (qStar - Lval) / ‖g‖ ^ 2 < s ∧ qStar < γ⁻¹ * s * ‖g‖ ^ 2 + Lval := by
  have hg : g ≠ 0 := by
    intro hg0
    rw [hg0, smul_zero, add_zero] at hnorm
    exact lt_irrefl _ hnorm
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  have hnot_le : ¬ ‖lamStar - (lam + s • g)‖ ≤ ‖lamStar - lam‖ := not_le.2 hnorm
  rw [norm_sub_add_smul_le_iff hs_pos, not_le, real_inner_comm] at hnot_le
  have h2gap : 2 * (qStar - Lval) < s * ‖g‖ ^ 2 := by linarith
  have hγgap : γ * (qStar - Lval) < s * ‖g‖ ^ 2 := by
    rcases le_or_gt 0 (qStar - Lval) with hnonneg | hneg
    · nlinarith [h2gap]
    · exact (mul_neg_of_pos_of_neg hγ_pos hneg).trans (mul_pos hs_pos hgn)
  have hs_gt : γ * (qStar - Lval) / ‖g‖ ^ 2 < s := (div_lt_iff₀ hgn).2 hγgap
  have hlevel : qStar < γ⁻¹ * s * ‖g‖ ^ 2 + Lval := by
    have hinv : γ⁻¹ * (γ * (qStar - Lval)) < γ⁻¹ * (s * ‖g‖ ^ 2) :=
      mul_lt_mul_of_pos_left hγgap (inv_pos.2 hγ_pos)
    rw [inv_mul_cancel_left₀ hγ_pos.ne'] at hinv
    linarith
  exact ⟨hg, hs_gt, hlevel⟩

end SurrogateStep

/-! ### Windowed feasibility predicates and feasibility-refutation dual level bounds -/

section FeasibilityLevelBound

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A reference dual point `μ` is contraction-feasible on the index window `[k₀, k₀ + n)` if every
step `i` in the window satisfies `‖μ - lam (i + 1)‖ ≤ ‖μ - lam i‖`. -/
def ContractionFeasible (lam : ℕ → E) (k₀ n : ℕ) (μ : E) : Prop :=
  ∀ i ∈ Finset.Ico k₀ (k₀ + n), ‖μ - lam (i + 1)‖ ≤ ‖μ - lam i‖

/-- Defining identity for `PaperLib.Optimization.ContractionFeasible`. -/
theorem contractionFeasible_def (lam : ℕ → E) (k₀ n : ℕ) (μ : E) :
    ContractionFeasible lam k₀ n μ =
      (∀ i ∈ Finset.Ico k₀ (k₀ + n), ‖μ - lam (i + 1)‖ ≤ ‖μ - lam i‖) := by
  unfold ContractionFeasible; rfl

@[grind =] theorem contractionFeasible_iff (lam : ℕ → E) (k₀ n : ℕ) (μ : E) :
    ContractionFeasible lam k₀ n μ ↔
      ∀ i ∈ Finset.Ico k₀ (k₀ + n), ‖μ - lam (i + 1)‖ ≤ ‖μ - lam i‖ := Iff.rfl

/-- Every point `μ` is trivially contraction-feasible over an empty window (`n = 0`). -/
theorem contractionFeasible_zero (lam : ℕ → E) (k₀ : ℕ) (μ : E) :
    ContractionFeasible lam k₀ 0 μ := by
  simp [contractionFeasible_iff]

/-- A reference dual point `μ` is quadratically contraction-feasible with modulus `ν` on the window
`[k₀, k₀ + n)` if `‖μ - lam (i + 1)‖ ≤ Real.sqrt (1 - 2 * ν * s i) * ‖μ - lam i‖` for every
`i ∈ [k₀, k₀ + n)`. -/
def QuadraticContractionFeasible (lam : ℕ → E) (s : ℕ → ℝ) (ν : ℝ) (k₀ n : ℕ) (μ : E) : Prop :=
  ∀ i ∈ Finset.Ico k₀ (k₀ + n), ‖μ - lam (i + 1)‖ ≤ Real.sqrt (1 - 2 * ν * s i) * ‖μ - lam i‖

/-- Defining identity for `PaperLib.Optimization.QuadraticContractionFeasible`. -/
theorem quadraticContractionFeasible_def (lam : ℕ → E) (s : ℕ → ℝ) (ν : ℝ) (k₀ n : ℕ) (μ : E) :
    QuadraticContractionFeasible lam s ν k₀ n μ =
      (∀ i ∈ Finset.Ico k₀ (k₀ + n),
        ‖μ - lam (i + 1)‖ ≤ Real.sqrt (1 - 2 * ν * s i) * ‖μ - lam i‖) := by
  unfold QuadraticContractionFeasible; rfl

@[grind =] theorem quadraticContractionFeasible_iff (lam : ℕ → E) (s : ℕ → ℝ) (ν : ℝ)
    (k₀ n : ℕ) (μ : E) :
    QuadraticContractionFeasible lam s ν k₀ n μ ↔
      ∀ i ∈ Finset.Ico k₀ (k₀ + n),
        ‖μ - lam (i + 1)‖ ≤ Real.sqrt (1 - 2 * ν * s i) * ‖μ - lam i‖ := Iff.rfl

/-- Every point `μ` is trivially quadratically contraction-feasible over an empty window
(`n = 0`). -/
theorem quadraticContractionFeasible_zero (lam : ℕ → E) (s : ℕ → ℝ) (ν : ℝ) (k₀ : ℕ) (μ : E) :
    QuadraticContractionFeasible lam s ν k₀ 0 μ := by
  simp [quadraticContractionFeasible_iff]

/-- When `ν ≥ 0` and all step sizes in the window are nonnegative, quadratic contraction
feasibility implies non-expansive contraction feasibility. -/
theorem contractionFeasible_of_quadraticContractionFeasible {lam : ℕ → E} {s : ℕ → ℝ} {ν : ℝ}
    {k₀ n : ℕ} {μ : E} (hν : 0 ≤ ν) (hs : ∀ i ∈ Finset.Ico k₀ (k₀ + n), 0 ≤ s i)
    (hq : QuadraticContractionFeasible lam s ν k₀ n μ) :
    ContractionFeasible lam k₀ n μ := by
  intro i hi
  have hsqrt : Real.sqrt (1 - 2 * ν * s i) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [hs i hi])
  exact (hq i hi).trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt)

/-- Infeasibility of contraction over `[k₀, k₀ + n)` implies the window length `n` is positive. -/
theorem pos_of_not_exists_contractionFeasible {lam : ℕ → E} {k₀ n : ℕ}
    (h : ¬ ∃ μ : E, ContractionFeasible lam k₀ n μ) : 0 < n := by
  by_contra! hn
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
  subst hn0
  exact h ⟨0, contractionFeasible_zero lam k₀ 0⟩

/-- Implied dual level estimate `γ⁻¹ * s * ‖g‖ ^ 2 + Lval` obtained by inverting the surrogate
Polyak step-size formula `s = γ * (qBar - Lval) / ‖g‖ ^ 2`. -/
def levelEstimateEntry (γ s : ℝ) (g : E) (Lval : ℝ) : ℝ :=
  γ⁻¹ * s * ‖g‖ ^ 2 + Lval

/-- Defining formula for `PaperLib.Optimization.levelEstimateEntry`. -/
theorem levelEstimateEntry_def (γ s : ℝ) (g : E) (Lval : ℝ) :
    levelEstimateEntry γ s g Lval = γ⁻¹ * s * ‖g‖ ^ 2 + Lval := by
  unfold levelEstimateEntry; rfl

@[simp, grind =] theorem levelEstimateEntry_zero_grad (γ s Lval : ℝ) :
    levelEstimateEntry γ s (0 : E) Lval = Lval := by
  simp [levelEstimateEntry_def]

@[simp, grind =] theorem levelEstimateEntry_zero_step (γ : ℝ) (g : E) (Lval : ℝ) :
    levelEstimateEntry γ 0 g Lval = Lval := by
  simp [levelEstimateEntry_def]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- When `γ ≠ 0` and `g ≠ 0`, a step size `s` equals the relaxed Polyak step size
`γ * (qBar - Lval) / ‖g‖ ^ 2` iff the target level `qBar` equals `levelEstimateEntry γ s g Lval`. -/
theorem eq_surrogate_stepsize_iff_eq_levelEstimateEntry {γ s qBar Lval : ℝ} {g : E}
    (hγ : γ ≠ 0) (hg : g ≠ 0) :
    s = γ * (qBar - Lval) / ‖g‖ ^ 2 ↔ qBar = levelEstimateEntry γ s g Lval := by
  have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
  rw [levelEstimateEntry_def, eq_div_iff hgn]
  constructor
  · intro h
    have hmul : γ⁻¹ * (s * ‖g‖ ^ 2) = γ⁻¹ * (γ * (qBar - Lval)) := congrArg (γ⁻¹ * ·) h
    rw [inv_mul_cancel_left₀ hγ] at hmul
    linarith
  · intro h
    calc s * ‖g‖ ^ 2 = γ * (γ⁻¹ * s * ‖g‖ ^ 2) := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
      _ = γ * (qBar - Lval) := congrArg (γ * ·) (by linarith)

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A reference dual point `μ` is halfspace-feasible on the window `[k₀, k₀ + n)` if it satisfies
every linear halfspace inequality `s i * ‖g i‖ ^ 2 ≤ 2 * ⟪μ - lam i, g i⟫_ℝ` for
`i ∈ [k₀, k₀ + n)`. -/
def HalfspaceFeasible (lam g : ℕ → E) (s : ℕ → ℝ) (k₀ n : ℕ) (μ : E) : Prop :=
  ∀ i ∈ Finset.Ico k₀ (k₀ + n), s i * ‖g i‖ ^ 2 ≤ 2 * ⟪μ - lam i, g i⟫_ℝ

/-- Defining identity for `PaperLib.Optimization.HalfspaceFeasible`. -/
theorem halfspaceFeasible_def (lam g : ℕ → E) (s : ℕ → ℝ) (k₀ n : ℕ) (μ : E) :
    HalfspaceFeasible lam g s k₀ n μ =
      (∀ i ∈ Finset.Ico k₀ (k₀ + n), s i * ‖g i‖ ^ 2 ≤ 2 * ⟪μ - lam i, g i⟫_ℝ) := by
  unfold HalfspaceFeasible; rfl

@[grind =] theorem halfspaceFeasible_iff (lam g : ℕ → E) (s : ℕ → ℝ) (k₀ n : ℕ) (μ : E) :
    HalfspaceFeasible lam g s k₀ n μ ↔
      ∀ i ∈ Finset.Ico k₀ (k₀ + n), s i * ‖g i‖ ^ 2 ≤ 2 * ⟪μ - lam i, g i⟫_ℝ := Iff.rfl

/-- Every point `μ` is trivially halfspace-feasible over an empty window (`n = 0`). -/
theorem halfspaceFeasible_zero (lam g : ℕ → E) (s : ℕ → ℝ) (k₀ : ℕ) (μ : E) :
    HalfspaceFeasible lam g s k₀ 0 μ := by
  simp [halfspaceFeasible_iff]

/-- Infeasibility of the halfspace system over `[k₀, k₀ + n)` implies the window length `n` is
positive. -/
theorem pos_of_not_exists_halfspaceFeasible {lam g : ℕ → E} {s : ℕ → ℝ} {k₀ n : ℕ}
    (h : ¬ ∃ μ : E, HalfspaceFeasible lam g s k₀ n μ) : 0 < n := by
  by_contra! hn
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
  subst hn0
  exact h ⟨0, halfspaceFeasible_zero lam g s k₀ 0⟩

/-- Equivalence of windowed contraction feasibility and windowed linear halfspace feasibility when
every step in `[k₀, k₀ + n)` satisfies `lam (i + 1) = lam i + s i • g i` with `s i > 0`. -/
theorem contractionFeasible_iff_halfspaceFeasible {lam g : ℕ → E} {s : ℕ → ℝ} {k₀ n : ℕ} {μ : E}
    (hstep : ∀ i ∈ Finset.Ico k₀ (k₀ + n), lam (i + 1) = lam i + s i • g i ∧ 0 < s i) :
    ContractionFeasible lam k₀ n μ ↔ HalfspaceFeasible lam g s k₀ n μ := by
  simp only [contractionFeasible_iff, halfspaceFeasible_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [(hstep i hi).1, norm_sub_add_smul_le_iff (hstep i hi).2]

/-- **Feasibility-refutation witness index:** if no dual vector is contraction-feasible across
`[k₀, k₀ + n)` for positive surrogate steps with `0 < γ ≤ 2`, then some step `i` in the window
must have `g i ≠ 0`, oversized step `γ * (qStar - Lval i) / ‖g i‖ ^ 2 < s i`, and strictly valid
upper level estimate `qStar < levelEstimateEntry γ (s i) (g i) (Lval i)`. -/
theorem exists_surrogate_step_gt_of_not_exists_contractionFeasible {lam g : ℕ → E}
    {s Lval : ℕ → ℝ} {k₀ n : ℕ} {lamStar : E} {qStar γ : ℝ}
    (hinfeas : ¬ ∃ μ : E, ContractionFeasible lam k₀ n μ)
    (hstep : ∀ i ∈ Finset.Ico k₀ (k₀ + n), lam (i + 1) = lam i + s i • g i)
    (hs_pos : ∀ i ∈ Finset.Ico k₀ (k₀ + n), 0 < s i)
    (hsup : ∀ i ∈ Finset.Ico k₀ (k₀ + n), qStar - Lval i ≤ ⟪g i, lamStar - lam i⟫_ℝ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2) :
    ∃ i ∈ Finset.Ico k₀ (k₀ + n),
      g i ≠ 0 ∧ γ * (qStar - Lval i) / ‖g i‖ ^ 2 < s i ∧
        qStar < levelEstimateEntry γ (s i) (g i) (Lval i) := by
  have hnot : ¬ ContractionFeasible lam k₀ n lamStar := fun h ↦ hinfeas ⟨lamStar, h⟩
  rw [contractionFeasible_iff] at hnot
  push Not at hnot
  obtain ⟨i, hi, hlt⟩ := hnot
  rw [hstep i hi] at hlt
  obtain ⟨hg, hs_gt, hq⟩ :=
    surrogate_step_gt_and_level_gt_of_norm_gt (hsup i hi) (hs_pos i hi) hγ_pos hγ_le hlt
  exact ⟨i, hi, hg, hs_gt, by rwa [levelEstimateEntry_def]⟩

/-- **Feasibility-refutation dual level bound (contraction form):** refuting contraction
feasibility across `[k₀, k₀ + n)` under positive surrogate steps with `0 < γ ≤ 2` certifies that
`qStar` is strictly bounded above by the maximum `levelEstimateEntry` across the window. -/
theorem lt_sup'_levelEstimateEntry_of_not_exists_contractionFeasible {lam g : ℕ → E}
    {s Lval : ℕ → ℝ} {k₀ n : ℕ} {lamStar : E} {qStar γ : ℝ}
    (hinfeas : ¬ ∃ μ : E, ContractionFeasible lam k₀ n μ)
    (hstep : ∀ i ∈ Finset.Ico k₀ (k₀ + n), lam (i + 1) = lam i + s i • g i)
    (hs_pos : ∀ i ∈ Finset.Ico k₀ (k₀ + n), 0 < s i)
    (hsup : ∀ i ∈ Finset.Ico k₀ (k₀ + n), qStar - Lval i ≤ ⟪g i, lamStar - lam i⟫_ℝ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2) :
    qStar <
      (Finset.Ico k₀ (k₀ + n)).sup'
        (Finset.nonempty_Ico.2
          (Nat.lt_add_of_pos_right (pos_of_not_exists_contractionFeasible hinfeas)))
        (fun i ↦ levelEstimateEntry γ (s i) (g i) (Lval i)) := by
  obtain ⟨i, hi, _, _, hq⟩ :=
    exists_surrogate_step_gt_of_not_exists_contractionFeasible
      hinfeas hstep hs_pos hsup hγ_pos hγ_le
  exact hq.trans_le (Finset.le_sup' (fun j ↦ levelEstimateEntry γ (s j) (g j) (Lval j)) hi)

/-- **Feasibility-refutation dual level bound (linear-halfspace form):** refuting the linear
halfspace system `HalfspaceFeasible` across `[k₀, k₀ + n)` under positive surrogate steps with
`0 < γ ≤ 2` certifies that `qStar` is strictly bounded above by the maximum `levelEstimateEntry`
across the window. -/
theorem lt_sup'_levelEstimateEntry_of_not_exists_halfspaceFeasible {lam g : ℕ → E}
    {s Lval : ℕ → ℝ} {k₀ n : ℕ} {lamStar : E} {qStar γ : ℝ}
    (hinfeas : ¬ ∃ μ : E, HalfspaceFeasible lam g s k₀ n μ)
    (hstep : ∀ i ∈ Finset.Ico k₀ (k₀ + n), lam (i + 1) = lam i + s i • g i)
    (hs_pos : ∀ i ∈ Finset.Ico k₀ (k₀ + n), 0 < s i)
    (hsup : ∀ i ∈ Finset.Ico k₀ (k₀ + n), qStar - Lval i ≤ ⟪g i, lamStar - lam i⟫_ℝ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2) :
    qStar <
      (Finset.Ico k₀ (k₀ + n)).sup'
        (Finset.nonempty_Ico.2
          (Nat.lt_add_of_pos_right (pos_of_not_exists_halfspaceFeasible hinfeas)))
        (fun i ↦ levelEstimateEntry γ (s i) (g i) (Lval i)) := by
  have hcinfeas : ¬ ∃ μ : E, ContractionFeasible lam k₀ n μ := by
    rintro ⟨μ, hμ⟩
    exact hinfeas
      ⟨μ, (contractionFeasible_iff_halfspaceFeasible fun i hi ↦ ⟨hstep i hi, hs_pos i hi⟩).1 hμ⟩
  exact lt_sup'_levelEstimateEntry_of_not_exists_contractionFeasible
    hcinfeas hstep hs_pos hsup hγ_pos hγ_le

end InnerProduct

end FeasibilityLevelBound

/-! ### Concrete positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma fin2_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma fin2_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- **Positive feasibility-refutation witness on `EuclideanSpace ℝ (Fin 2)`:** a concrete two-step
surrogate trajectory over `[0, 2)` whose first step strictly contracts toward `lamStar`, whose
linear halfspace system `HalfspaceFeasible` is infeasible, and for which every `0 < γ ≤ 2` yields
`g 1 ≠ 0`, `γ * (qStar - Lval 1) / ‖g 1‖ ^ 2 < s 1`, and window supremum `4 / γ - 1 > qStar`. -/
private theorem exists_euclidean_fin2_infeasible_level_bound_witness :
    ∃ (lam g : ℕ → EuclideanSpace ℝ (Fin 2)) (s Lval : ℕ → ℝ)
      (lamStar : EuclideanSpace ℝ (Fin 2)) (qStar : ℝ),
      (∀ i ∈ Finset.Ico 0 2, lam (i + 1) = lam i + s i • g i) ∧
      (∀ i ∈ Finset.Ico 0 2, 0 < s i) ∧
      (∀ i ∈ Finset.Ico 0 2, qStar - Lval i ≤ ⟪g i, lamStar - lam i⟫_ℝ) ∧
      ‖lamStar - lam 1‖ < ‖lamStar - lam 0‖ ∧
      (¬ ∃ μ : EuclideanSpace ℝ (Fin 2), HalfspaceFeasible lam g s 0 2 μ) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 2 →
        g 1 ≠ 0 ∧
        γ * (qStar - Lval 1) / ‖g 1‖ ^ 2 < s 1 ∧
        (Finset.Ico 0 2).sup' (by simp)
          (fun i ↦ levelEstimateEntry γ (s i) (g i) (Lval i)) = 4 / γ - 1 ∧
        qStar < 4 / γ - 1 := by
  let lam0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  let lam1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let lam2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]
  let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let g0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let g1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let lam : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then lam0 else if i = 1 then lam1 else lam2
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then g0 else g1
  let s : ℕ → ℝ := fun i ↦ if i = 0 then 3 else 4
  let Lval : ℕ → ℝ := fun i ↦ if i = 0 then -2 else -1
  have hstep : ∀ i ∈ Finset.Ico 0 2, lam (i + 1) = lam i + s i • g i := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by rw [Finset.mem_Ico] at hi; omega
    rcases hi2 with rfl | rfl
    · ext j
      fin_cases j <;> simp [lam, g, s, lam0, lam1, g0]; norm_num
    · ext j
      fin_cases j <;> simp [lam, g, s, lam1, lam2, g1]; norm_num
  have hs_pos : ∀ i ∈ Finset.Ico 0 2, 0 < s i := by
    intro i _
    dsimp only [s]
    split_ifs <;> norm_num
  have hsup : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) - Lval i ≤ ⟪g i, lamStar - lam i⟫_ℝ := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by rw [Finset.mem_Ico] at hi; omega
    rcases hi2 with rfl | rfl <;> rw [fin2_inner_eq]
    · simp [lam, g, Lval, lam0, lamStar, g0]
    · simp [lam, g, Lval, lam1, lamStar, g1]
  have hcontract : ‖lamStar - lam 1‖ < ‖lamStar - lam 0‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), fin2_norm_sq_eq, fin2_norm_sq_eq]
    simp [lam, lam0, lam1, lamStar]
  have hinfeas : ¬ ∃ μ : EuclideanSpace ℝ (Fin 2), HalfspaceFeasible lam g s 0 2 μ := by
    rintro ⟨μ, hμ⟩
    have h0 := hμ 0 (by simp)
    have h1 := hμ 1 (by simp)
    rw [fin2_norm_sq_eq, fin2_inner_eq] at h0 h1
    simp only [lam, g, s, lam0, lam1, g0, g1, ↓reduceIte, one_ne_zero, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    linarith
  have hg0_sq : ‖g 0‖ ^ 2 = 1 := by
    rw [fin2_norm_sq_eq]
    simp [g, g0]
  have hg1_sq : ‖g 1‖ ^ 2 = 1 := by
    rw [fin2_norm_sq_eq]
    simp [g, g1]
  have hg1_ne : g 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hg1_sq
    norm_num at hg1_sq
  refine ⟨lam, g, s, Lval, lamStar, 0, hstep, hs_pos, hsup, hcontract, hinfeas, ?_⟩
  intro γ hγ_pos hγ_le
  refine ⟨hg1_ne, ?_, ?_, ?_⟩
  · rw [hg1_sq]
    simp [Lval, s]
    linarith
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hi2 : i = 0 ∨ i = 1 := by rw [Finset.mem_Ico] at hi; omega
      rcases hi2 with rfl | rfl
      · rw [levelEstimateEntry_def, hg0_sq]
        have hinv : 0 < γ⁻¹ := inv_pos.2 hγ_pos
        simp only [s, Lval, ↓reduceIte, mul_one, div_eq_mul_inv]
        linarith
      · rw [levelEstimateEntry_def, hg1_sq]
        simp only [s, Lval, one_ne_zero, ↓reduceIte, mul_one, div_eq_mul_inv]
        linarith
    · have hle : levelEstimateEntry γ (s 1) (g 1) (Lval 1) ≤
          (Finset.Ico 0 2).sup' (by simp) (fun i ↦ levelEstimateEntry γ (s i) (g i) (Lval i)) :=
        Finset.le_sup' (fun i ↦ levelEstimateEntry γ (s i) (g i) (Lval i)) (by simp)
      rw [levelEstimateEntry_def, hg1_sq] at hle
      simp only [s, Lval, one_ne_zero, ↓reduceIte, mul_one] at hle
      rwa [show γ⁻¹ * 4 + -1 = 4 / γ - 1 by ring] at hle
  · rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ hγ_pos]
    linarith

/-- **Sharpness of `γ ≤ 2` and `γ ≤ 1` on `EuclideanSpace ℝ (Fin 2)`:** a concrete surrogate step
with equality `‖lamStar - (lam + 2 • g)‖ = ‖lamStar - lam‖`, strict distance increase for some
`0 < s < γ * (qStar - Lval) / ‖g‖ ^ 2` for every `γ > 2`, and strict gap violation
`qStar < Lval + s * ‖g‖ ^ 2` for every `γ > 1`. -/
private theorem exists_euclidean_fin2_surrogate_step_gamma_gt_two_witness :
    ∃ (lamStar lam g : EuclideanSpace ℝ (Fin 2)) (qStar Lval : ℝ),
      qStar - Lval ≤ ⟪g, lamStar - lam⟫_ℝ ∧
      g ≠ 0 ∧
      ‖lamStar - (lam + (2 : ℝ) • g)‖ = ‖lamStar - lam‖ ∧
      (∀ γ : ℝ, 2 < γ →
        ∃ s : ℝ, 0 < s ∧ s < γ * (qStar - Lval) / ‖g‖ ^ 2 ∧
          ‖lamStar - lam‖ < ‖lamStar - (lam + s • g)‖) ∧
      (∀ γ : ℝ, 1 < γ →
        ∃ s : ℝ, 0 < s ∧ s < γ * (qStar - Lval) / ‖g‖ ^ 2 ∧
          qStar < Lval + s * ‖g‖ ^ 2) := by
  let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hgn : ‖g‖ ^ 2 = 1 := by
    rw [fin2_norm_sq_eq]
    simp [g]
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hgn
    norm_num at hgn
  have hinner : ⟪lamStar - lam, g⟫_ℝ = 1 := by
    rw [fin2_inner_eq]
    simp [lamStar, lam, g]
  have hsup : (0 : ℝ) - (-1 : ℝ) ≤ ⟪g, lamStar - lam⟫_ℝ := by
    rw [real_inner_comm, hinner]
    norm_num
  have heq2 : ‖lamStar - (lam + (2 : ℝ) • g)‖ = ‖lamStar - lam‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_add_smul_sq, hgn, hinner]
    ring
  refine ⟨lamStar, lam, g, 0, -1, hsup, hg, heq2, ?_, ?_⟩
  · intro γ hγ
    refine ⟨(2 + γ) / 2, by linarith, ?_, ?_⟩
    · rw [hgn]
      linarith
    · rw [norm_sub_add_smul_gt_iff (by linarith), hinner, hgn]
      linarith
  · intro γ hγ
    refine ⟨(1 + γ) / 2, by linarith, ?_, ?_⟩
    · rw [hgn]
      linarith
    · rw [hgn]
      linarith

/-- **Strict separation between linear-halfspace and quadratic-contraction feasibility on
`EuclideanSpace ℝ (Fin 2)`:** for every `ν > 0`, there exists a two-step trajectory over `[0, 2)`
with `0 < s i` and `2 * ν * s i ≤ 1` for which `HalfspaceFeasible` is satisfiable whereas
`QuadraticContractionFeasible` with modulus `ν` has no solution. -/
private theorem exists_euclidean_fin2_halfspace_not_quadratic_witness {ν : ℝ} (hν : 0 < ν) :
    ∃ (lam g : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℕ → ℝ),
      (∀ i ∈ Finset.Ico 0 2,
        lam (i + 1) = lam i + s i • g i ∧ 0 < s i ∧ 2 * ν * s i ≤ 1) ∧
      (∃ μ : EuclideanSpace ℝ (Fin 2), HalfspaceFeasible lam g s 0 2 μ) ∧
      (¬ ∃ μ : EuclideanSpace ℝ (Fin 2), QuadraticContractionFeasible lam s ν 0 2 μ) := by
  let lam0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let lam1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 * ν)⁻¹, 0]
  let lam2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 * ν)⁻¹, ν⁻¹]
  let g0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let g1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
  let lam : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then lam0 else if i = 1 then lam1 else lam2
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then g0 else g1
  let s : ℕ → ℝ := fun _ ↦ (4 * ν)⁻¹
  have hs_pos : 0 < (4 * ν)⁻¹ := by positivity
  have hs_le : 2 * ν * (4 * ν)⁻¹ ≤ 1 := by
    have hcalc : 2 * ν * (4 * ν)⁻¹ = 1 / 2 := by field_simp; norm_num
    linarith
  have hstep : ∀ i ∈ Finset.Ico 0 2,
      lam (i + 1) = lam i + s i • g i ∧ 0 < s i ∧ 2 * ν * s i ≤ 1 := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by rw [Finset.mem_Ico] at hi; omega
    refine ⟨?_, hs_pos, hs_le⟩
    rcases hi2 with rfl | rfl
    · ext j
      fin_cases j <;> simp [lam, g, s, lam0, lam1, g0]
    · ext j
      fin_cases j <;> simp [lam, g, s, lam1, lam2, g1]
  have hhalf_ex : ∃ μ : EuclideanSpace ℝ (Fin 2), HalfspaceFeasible lam g s 0 2 μ := by
    refine ⟨WithLp.toLp 2 ![(2 * ν)⁻¹, (2 * ν)⁻¹], fun i hi ↦ ?_⟩
    have hi2 : i = 0 ∨ i = 1 := by rw [Finset.mem_Ico] at hi; omega
    rw [fin2_norm_sq_eq, fin2_inner_eq]
    rcases hi2 with rfl | rfl
    · simp only [lam, g, s, lam0, g0, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hpos : 0 ≤ (4 * ν)⁻¹ := hs_pos.le
      have hdiff : 2 * ((2 * ν)⁻¹ - 0) * 1 - (4 * ν)⁻¹ * (1 ^ 2 + 0 ^ 2) = 3 * (4 * ν)⁻¹ := by
        field_simp
        ring
      linarith [hpos, hdiff]
    · simp only [lam, g, s, lam1, g1, one_ne_zero, ↓reduceIte, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have heq : (4 * ν)⁻¹ * (0 ^ 2 + 4 ^ 2) = 2 * (((2 * ν)⁻¹ - (4 * ν)⁻¹) * 0 +
          ((2 * ν)⁻¹ - 0) * 4) := by
        field_simp
        ring
      exact heq.le
  have hquad_not :
      ¬ ∃ μ : EuclideanSpace ℝ (Fin 2), QuadraticContractionFeasible lam s ν 0 2 μ := by
    rintro ⟨μ, hq⟩
    have hq0 := hq 0 (by simp)
    rw [(hstep 0 (by simp)).1,
      norm_sub_add_smul_le_sqrt_mul_iff (hstep 0 (by simp)).2.1 (hstep 0 (by simp)).2.2,
      fin2_norm_sq_eq, fin2_norm_sq_eq, fin2_inner_eq] at hq0
    simp only [lam, g, s, lam0, g0, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq0
    have hcs :
        2 * ν * ((μ 0 - 0) ^ 2 + (μ 1 - 0) ^ 2) - 2 * ((μ 0 - 0) * 1 + (μ 1 - 0) * 0) +
          (4 * ν)⁻¹ * (1 ^ 2 + 0 ^ 2) =
          2 * ν * (μ 0 - (2 * ν)⁻¹) ^ 2 + 2 * ν * μ 1 ^ 2 - (4 * ν)⁻¹ := by
      field_simp
      ring
    have hsq_nonneg : 0 ≤ 2 * ν * (μ 0 - (2 * ν)⁻¹) ^ 2 := by positivity
    have hupper : 2 * ν * μ 1 ^ 2 ≤ (4 * ν)⁻¹ := by linarith
    have hcon : ContractionFeasible lam 0 2 μ :=
      contractionFeasible_of_quadraticContractionFeasible hν.le
        (fun i hi ↦ (hstep i hi).2.1.le) hq
    have hhalf : HalfspaceFeasible lam g s 0 2 μ :=
      (contractionFeasible_iff_halfspaceFeasible fun i hi ↦
        ⟨(hstep i hi).1, (hstep i hi).2.1⟩).1 hcon
    have h1 := hhalf 1 (by simp)
    rw [fin2_norm_sq_eq, fin2_inner_eq] at h1
    simp only [lam, g, s, lam1, g1, one_ne_zero, ↓reduceIte, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hlow : (2 * ν)⁻¹ ≤ μ 1 := by
      have hmul : 8 * (2 * ν)⁻¹ = (4 * ν)⁻¹ * (0 ^ 2 + 4 ^ 2) := by field_simp; norm_num
      linarith
    have hlow_sq : ((2 * ν)⁻¹) ^ 2 ≤ μ 1 ^ 2 := by
      nlinarith [show 0 < (2 * ν)⁻¹ by positivity]
    have hlower : 2 * ν * ((2 * ν)⁻¹) ^ 2 ≤ 2 * ν * μ 1 ^ 2 :=
      mul_le_mul_of_nonneg_left hlow_sq (by positivity)
    have hcontra : (4 * ν) * (2 * ν * ((2 * ν)⁻¹) ^ 2) ≤ (4 * ν) * (4 * ν)⁻¹ :=
      mul_le_mul_of_nonneg_left (hlower.trans hupper) (by positivity)
    have hlhs : (4 * ν) * (2 * ν * ((2 * ν)⁻¹) ^ 2) = 2 := by field_simp; norm_num
    have hrhs : (4 * ν) * (4 * ν)⁻¹ = 1 := by field_simp
    linarith
  exact ⟨lam, g, s, hstep, hhalf_ex, hquad_not⟩

end Witnesses

end PaperLib.Optimization

end

end
