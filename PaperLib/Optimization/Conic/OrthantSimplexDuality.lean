module

public import PaperLib.Analysis.Convex.SimplexEnvelope
public import PaperLib.Optimization.Conic.PolarDistance
public import PaperLib.Optimization.NonlinearProgramming.OrthantQuadraticProgram.Basic

/-!
# Orthant Quadratic Program and Self-Normalized Simplex Duality

This module establishes finite-dimensional Lagrangian strong duality and self-normalized simplex
supremum duality for the orthant-constrained positive-definite quadratic program minimizing
`(T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))` over the nonpositive orthant `{t : ι → ℝ | ∀ i, t i ≤ 0}`:

1. **Core definitions and orthant QP reduction**: `Optimization.qlrTestStat` and
   `Optimization.qlrDualObj`, equivalence with the subtype infimum and with
   `PaperLib.OrthantQuadraticProgram.quadForm S⁻¹` evaluated at
   `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer S T`,
   nonnegativity, and zero/positivity characterizations (`qlrTestStat_eq_zero_iff`,
   `qlrTestStat_pos_iff`).
2. **Conic distance equivalence**: for `S = 1`, `qlrTestStat 1 T` equals the squared Euclidean
   distance from `WithLp.toLp 2 T` to `(ProperCone.nonnegOrthant ι).polar` (equivalently, from
   `WithLp.toLp 2 (-T)` to `ProperCone.nonnegOrthant ι`), its square root equals
   `‖(ProperCone.nonnegOrthant ι).proj (WithLp.toLp 2 T)‖`, and
   `qlrTestStat 1 T = ∑ i, (max (T i) 0) ^ 2`.
3. **Lagrangian strong duality**: weak duality via quadratic completion, dual attainment via
   `2 • (S⁻¹ *ᵥ orthantQPMinimizer S T)`, and strong duality
   `Optimization.iInf_quadForm_nonpos_eq_sSup_nonneg`.
4. **Self-normalized simplex supremum duality**: ray maximization over
   `PaperLib.Convex.IsSimplexWeight` weights, yielding
   `Optimization.sqrt_iInf_quadForm_nonpos_eq_max_sSup_simplex`,
   `Optimization.sSup_simplex_eq_sqrt_iInf_quadForm_nonpos` (when `∃ j, 0 ≤ T j`), compact
   simplex attainment, and the intersection-bound equivalence
   `Optimization.iInf_quadForm_sub_const_nonpos_le_iff`.
5. **Planar examples**: concrete `Fin 2` examples at `S = 1` for `T = ![1, 2]` (value `√5`)
   and `T = ![-1, -1]` (where `√(qlrTestStat 1 T) = 0` while the simplex supremum is `-1 < 0`,
   showing that `max 0 ...` or `∃ j, 0 ≤ T j` is essential).

All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.qlrTestStat`, `Optimization.qlrDualObj`: primal orthant quadratic program value
  and unconstrained nonnegatively-constrained Lagrangian dual objective.
* `Optimization.qlrTestStat_eq_quadForm_orthantQPMinimizer`: reduction to
  `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer S T`.
* `Optimization.qlrTestStat_one_eq_sq_infDist_polar_nonnegOrthant`,
  `Optimization.sqrt_qlrTestStat_one_eq_norm_proj_nonnegOrthant`: equivalence with squared conic
  distance and cone projection norm on `ProperCone.nonnegOrthant`.
* `Optimization.iInf_quadForm_nonpos_eq_sSup_nonneg`: Lagrangian strong duality over
  `{u | ∀ i, 0 ≤ u i}`.
* `Optimization.sqrt_iInf_quadForm_nonpos_eq_max_sSup_simplex`,
  `Optimization.sSup_simplex_eq_sqrt_iInf_quadForm_nonpos`,
  `Optimization.iInf_quadForm_sub_const_nonpos_le_iff`: self-normalized simplex supremum duality
  and intersection-bound equivalence.
-/

public section

open Matrix Set
open PaperLib.OrthantQuadraticProgram

namespace Optimization

/-! ### 1. Core definitions and reduction to orthant quadratic programming -/

section DualObj

variable {ι : Type*} [Fintype ι]

/-- Unconstrained dual objective `u ⬝ᵥ T - (1 / 4) * (u ⬝ᵥ (S *ᵥ u))` on dual multipliers
`u ≥ 0` associated with `qlrTestStat S T`. -/
noncomputable def qlrDualObj (S : Matrix ι ι ℝ) (T u : ι → ℝ) : ℝ :=
  u ⬝ᵥ T - (4 : ℝ)⁻¹ * (u ⬝ᵥ (S *ᵥ u))

/-- Definitional equation for `Optimization.qlrDualObj`. -/
theorem qlrDualObj_def (S : Matrix ι ι ℝ) (T : ι → ℝ) :
    qlrDualObj S T = fun u ↦ u ⬝ᵥ T - (4 : ℝ)⁻¹ * (u ⬝ᵥ (S *ᵥ u)) := by
  rfl

/-- Coordinate application formula for `Optimization.qlrDualObj`. -/
theorem qlrDualObj_apply (S : Matrix ι ι ℝ) (T u : ι → ℝ) :
    qlrDualObj S T u = u ⬝ᵥ T - (4 : ℝ)⁻¹ * (u ⬝ᵥ (S *ᵥ u)) := by
  rfl

end DualObj

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthant-constrained positive-definite quadratic-program statistic
`inf_{t ≤ 0} (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))`. -/
noncomputable def qlrTestStat (S : Matrix ι ι ℝ) (T : ι → ℝ) : ℝ :=
  sInf ((fun t : ι → ℝ ↦ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))) '' {t : ι → ℝ | ∀ i, t i ≤ 0})

/-- Definitional equation for `Optimization.qlrTestStat`. -/
theorem qlrTestStat_def (S : Matrix ι ι ℝ) :
    qlrTestStat S = fun T ↦
      sInf ((fun t : ι → ℝ ↦ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))) '' {t : ι → ℝ | ∀ i, t i ≤ 0}) := by
  rfl

/-- Coordinate application formula for `Optimization.qlrTestStat`. -/
theorem qlrTestStat_apply (S : Matrix ι ι ℝ) (T : ι → ℝ) :
    qlrTestStat S T =
      sInf ((fun t : ι → ℝ ↦ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))) '' {t : ι → ℝ | ∀ i, t i ≤ 0}) := by
  rfl

/-- Equivalence between `qlrTestStat S T` and the subtype infimum over
`{t : ι → ℝ // ∀ i, t i ≤ 0}`. -/
theorem qlrTestStat_eq_iInf (S : Matrix ι ι ℝ) (T : ι → ℝ) :
    qlrTestStat S T =
      ⨅ t : {t : ι → ℝ // ∀ i, t i ≤ 0}, (T - t.1) ⬝ᵥ (S⁻¹ *ᵥ (T - t.1)) := by
  rw [qlrTestStat_apply, sInf_image']
  rfl

private theorem image_sub_quadForm_nonpos_eq (S : Matrix ι ι ℝ) (T : ι → ℝ) :
    (fun t : ι → ℝ ↦ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))) '' {t : ι → ℝ | ∀ i, t i ≤ 0} =
      quadForm S⁻¹ '' upperOrthant T := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨T - t, fun i ↦ ?_, rfl⟩
    have hti := ht i
    simp only [Pi.sub_apply]
    linarith
  · rintro ⟨y, hy, rfl⟩
    refine ⟨T - y, fun i ↦ ?_, ?_⟩
    · have hyi := hy i
      simp only [Pi.sub_apply]
      linarith
    · simp [quadForm_apply]

/-- Equivalence between `qlrTestStat S T` and the infimum of `quadForm S⁻¹` over the shifted
upper orthant `upperOrthant T`. -/
theorem qlrTestStat_eq_sInf_quadForm_upperOrthant (S : Matrix ι ι ℝ) (T : ι → ℝ) :
    qlrTestStat S T = sInf (quadForm S⁻¹ '' upperOrthant T) := by
  rw [qlrTestStat_apply, image_sub_quadForm_nonpos_eq]

/-- When `S` is positive definite, `qlrTestStat S T` equals `quadForm S⁻¹` evaluated at the
unique orthant quadratic-programming minimizer `orthantQPMinimizer S T`. -/
theorem qlrTestStat_eq_quadForm_orthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (T : ι → ℝ) :
    qlrTestStat S T = quadForm S⁻¹ (orthantQPMinimizer S T) := by
  rw [qlrTestStat_eq_sInf_quadForm_upperOrthant]
  have hmin := isOrthantQPMinimizer_orthantQPMinimizer hS T
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨orthantQPMinimizer S T, hmin.1, rfl⟩
    rintro _ ⟨y, _, rfl⟩
    exact quadForm_nonneg_of_posDef hS.inv y
  · refine le_csInf ⟨quadForm S⁻¹ T, T, self_mem_upperOrthant T, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin.2 y hy

/-- Nonnegativity of `qlrTestStat S T` for positive-definite `S`. -/
theorem qlrTestStat_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) :
    0 ≤ qlrTestStat S T := by
  rw [qlrTestStat_eq_quadForm_orthantQPMinimizer hS]
  exact quadForm_nonneg_of_posDef hS.inv _

/-- Upper bound `qlrTestStat S T ≤ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))` for every `t ≤ 0`. -/
theorem qlrTestStat_le_quadForm_sub {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ)
    {t : ι → ℝ} (ht : ∀ i, t i ≤ 0) :
    qlrTestStat S T ≤ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) := by
  rw [qlrTestStat_eq_quadForm_orthantQPMinimizer hS]
  refine quadForm_inv_orthantQPMinimizer_le hS (fun i ↦ ?_)
  have hti := ht i
  simp only [Pi.sub_apply]
  linarith

/-- Lower-bound characterization `c ≤ qlrTestStat S T` via universal inequality over `t ≤ 0`. -/
theorem le_qlrTestStat_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) {c : ℝ} :
    c ≤ qlrTestStat S T ↔ ∀ t : ι → ℝ, (∀ i, t i ≤ 0) → c ≤ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) := by
  refine ⟨fun h t ht ↦ h.trans (qlrTestStat_le_quadForm_sub hS T ht), fun h ↦ ?_⟩
  rw [qlrTestStat_apply]
  refine le_csInf ⟨T ⬝ᵥ (S⁻¹ *ᵥ T), 0, fun _ ↦ le_rfl, by simp⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- When every coordinate of `T` is nonpositive, `qlrTestStat S T = 0`. -/
theorem qlrTestStat_eq_zero_of_nonpos {S : Matrix ι ι ℝ} (hS : S.PosDef) {T : ι → ℝ}
    (hT : ∀ i, T i ≤ 0) : qlrTestStat S T = 0 := by
  refine le_antisymm ?_ (qlrTestStat_nonneg hS T)
  simpa using qlrTestStat_le_quadForm_sub hS T hT

/-- For positive-definite `S`, `qlrTestStat S T = 0` if and only if `∀ i, T i ≤ 0`. -/
theorem qlrTestStat_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) :
    qlrTestStat S T = 0 ↔ ∀ i, T i ≤ 0 := by
  refine ⟨fun h i ↦ ?_, fun hT ↦ qlrTestStat_eq_zero_of_nonpos hS hT⟩
  rw [qlrTestStat_eq_quadForm_orthantQPMinimizer hS, quadForm_eq_zero_iff_of_posDef hS.inv] at h
  have hle := le_orthantQPMinimizer hS T i
  simpa [h] using hle

/-- For positive-definite `S`, `0 < qlrTestStat S T` if and only if `∃ i, 0 < T i`. -/
theorem qlrTestStat_pos_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) :
    0 < qlrTestStat S T ↔ ∃ i, 0 < T i := by
  rw [← not_iff_not]
  push Not
  constructor
  · intro h
    exact (qlrTestStat_eq_zero_iff hS T).mp (le_antisymm h (qlrTestStat_nonneg hS T))
  · intro h
    exact (qlrTestStat_eq_zero_of_nonpos hS h).le

end Core

/-! ### 2. Equivalence with conic distance on `ProperCone.nonnegOrthant` -/

section ConicDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For the identity matrix `S = 1`, `qlrTestStat 1 T` equals `∑ i, (max (T i) 0) ^ 2`. -/
theorem qlrTestStat_one_eq_sum_max_sq (T : ι → ℝ) :
    qlrTestStat (1 : Matrix ι ι ℝ) T = ∑ i : ι, (max (T i) 0) ^ 2 := by
  have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  refine le_antisymm ?_ ?_
  · have hle := qlrTestStat_le_quadForm_sub h1 T (t := fun i ↦ min (T i) 0)
      (fun _ ↦ min_le_right _ _)
    refine hle.trans_eq ?_
    simp only [inv_one, one_mulVec, dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (T i) 0 with hTi | hTi
    · rw [min_eq_left hTi, max_eq_right hTi, sub_self, sq]
    · rw [min_eq_right hTi, max_eq_left hTi, sub_zero, sq]
  · refine (le_qlrTestStat_iff h1 T).mpr fun t ht ↦ ?_
    simp only [inv_one, one_mulVec, dotProduct, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hti := ht i
    rcases le_total (T i) 0 with hTi | hTi
    · rw [max_eq_right hTi, zero_pow two_ne_zero]
      exact mul_self_nonneg _
    · rw [max_eq_left hTi, ← sq]
      have hdiff : T i ≤ T i - t i := by linarith
      exact sq_le_sq' (by linarith) hdiff

/-- For the identity matrix `S = 1`, `√(qlrTestStat 1 T)` equals the Euclidean norm of the
metric projection of `WithLp.toLp 2 T` onto `ProperCone.nonnegOrthant ι`. -/
theorem sqrt_qlrTestStat_one_eq_norm_proj_nonnegOrthant (T : ι → ℝ) :
    √(qlrTestStat (1 : Matrix ι ι ℝ) T) =
      ‖(ProperCone.nonnegOrthant ι).proj (WithLp.toLp 2 T)‖ := by
  rw [qlrTestStat_one_eq_sum_max_sq]
  refine (Real.sqrt_eq_iff_mul_self_eq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (norm_nonneg _)).mpr ?_
  rw [← sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ProperCone.nonnegOrthant_proj_apply, Real.norm_eq_abs, sq_abs]

/-- For the identity matrix `S = 1`, `qlrTestStat 1 T` equals the squared Euclidean distance
from `WithLp.toLp 2 T` to the polar cone `(ProperCone.nonnegOrthant ι).polar`. -/
theorem qlrTestStat_one_eq_sq_infDist_polar_nonnegOrthant (T : ι → ℝ) :
    qlrTestStat (1 : Matrix ι ι ℝ) T =
      (Metric.infDist (WithLp.toLp 2 T)
        ((ProperCone.nonnegOrthant ι).polar : Set (EuclideanSpace ℝ ι))) ^ 2 := by
  rw [ProperCone.infDist_polar_eq_norm_proj, ← sqrt_qlrTestStat_one_eq_norm_proj_nonnegOrthant,
    Real.sq_sqrt (qlrTestStat_nonneg Matrix.PosDef.one T)]

/-- For the identity matrix `S = 1`, `qlrTestStat 1 T` equals the squared Euclidean distance
from `WithLp.toLp 2 (-T)` to `ProperCone.nonnegOrthant ι`. -/
theorem qlrTestStat_one_eq_sq_infDist_neg_nonnegOrthant (T : ι → ℝ) :
    qlrTestStat (1 : Matrix ι ι ℝ) T =
      (Metric.infDist (WithLp.toLp 2 (-T))
        (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) ^ 2 := by
  rw [qlrTestStat_one_eq_sum_max_sq,
    ProperCone.infDist_eq_norm_sub_proj (ProperCone.nonnegOrthant ι) (WithLp.toLp 2 (-T)),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, ProperCone.nonnegOrthant_proj_apply, Pi.neg_apply,
    Real.norm_eq_abs, sq_abs]
  rcases le_total (T i) 0 with hTi | hTi
  · have hneg : 0 ≤ -T i := neg_nonneg.mpr hTi
    rw [max_eq_right hTi, max_eq_left hneg, sub_self, zero_pow two_ne_zero]
  · have hneg : -T i ≤ 0 := neg_nonpos.mpr hTi
    rw [max_eq_left hTi, max_eq_right hneg, sub_zero, neg_sq]

end ConicDistance

/-! ### 3. Lagrangian strong duality -/

section LagrangianDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact primal-dual gap identity for `qlrTestStat` and `qlrDualObj`: for any positive-definite
`S` and vectors `T, t, u`,
`(T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) - qlrDualObj S T u` equals
`quadForm S⁻¹ ((T - t) - (2 : ℝ)⁻¹ • (S *ᵥ u)) + (-t) ⬝ᵥ u`. -/
theorem quadForm_sub_sub_qlrDualObj {S : Matrix ι ι ℝ} (hS : S.PosDef) (T t u : ι → ℝ) :
    (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) - qlrDualObj S T u =
      quadForm S⁻¹ ((T - t) - (2 : ℝ)⁻¹ • (S *ᵥ u)) + (-t) ⬝ᵥ u := by
  have hsymm_inv : S⁻¹.IsSymm := isHermitian_iff_isSymm.mp hS.inv.isHermitian
  let _ := hS.isUnit.invertible
  have hinv_mul : S⁻¹ *ᵥ (S *ᵥ u) = u := by simp [mulVec_mulVec]
  have hdot1 : ((2 : ℝ)⁻¹ • (S *ᵥ u)) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) = (2 : ℝ)⁻¹ * (u ⬝ᵥ (T - t)) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hsymm_inv.eq,
      hinv_mul]
  have hquad2 : quadForm S⁻¹ ((2 : ℝ)⁻¹ • (S *ᵥ u)) = (4 : ℝ)⁻¹ * (u ⬝ᵥ (S *ᵥ u)) := by
    rw [quadForm_smul, quadForm_apply, hinv_mul, dotProduct_comm]
    norm_num
  have hexp : quadForm S⁻¹ ((T - t) - (2 : ℝ)⁻¹ • (S *ᵥ u)) =
      (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) - u ⬝ᵥ (T - t) + (4 : ℝ)⁻¹ * (u ⬝ᵥ (S *ᵥ u)) := by
    rw [sub_eq_add_neg, quadForm_add hsymm_inv, neg_dotProduct, hdot1, quadForm_neg, hquad2,
      quadForm_apply]
    ring
  rw [hexp, qlrDualObj_apply, dotProduct_sub, neg_dotProduct, dotProduct_comm u t]
  ring

/-- Weak duality: for any `t ≤ 0` and `u ≥ 0`,
`qlrDualObj S T u ≤ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t))`. -/
theorem qlrDualObj_le_quadForm_sub {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ)
    {t u : ι → ℝ} (ht : ∀ i, t i ≤ 0) (hu : ∀ i, 0 ≤ u i) :
    qlrDualObj S T u ≤ (T - t) ⬝ᵥ (S⁻¹ *ᵥ (T - t)) := by
  have hgap := quadForm_sub_sub_qlrDualObj hS T t u
  have hq : 0 ≤ quadForm S⁻¹ ((T - t) - (2 : ℝ)⁻¹ • (S *ᵥ u)) :=
    quadForm_nonneg_of_posDef hS.inv _
  have hdot : 0 ≤ (-t) ⬝ᵥ u := by
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (neg_nonneg.mpr (ht i)) (hu i)
  linarith

/-- Weak duality against the primal infimum: for every `u ≥ 0`,
`qlrDualObj S T u ≤ qlrTestStat S T`. -/
theorem qlrDualObj_le_qlrTestStat {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    qlrDualObj S T u ≤ qlrTestStat S T := by
  rw [le_qlrTestStat_iff hS]
  intro t ht
  exact qlrDualObj_le_quadForm_sub hS T ht hu

/-- Dual attainment: `u* := (2 : ℝ) • (S⁻¹ *ᵥ orthantQPMinimizer S T)` is nonnegative and
achieves `qlrDualObj S T u* = qlrTestStat S T`. -/
theorem exists_nonneg_qlrDualObj_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ qlrDualObj S T u = qlrTestStat S T := by
  set y : ι → ℝ := orthantQPMinimizer S T
  set u : ι → ℝ := (2 : ℝ) • (S⁻¹ *ᵥ y)
  refine ⟨u, fun i ↦ mul_nonneg (by norm_num) (inv_mulVec_orthantQPMinimizer_nonneg hS T i), ?_⟩
  let _ := hS.isUnit.invertible
  have hSu : S *ᵥ u = (2 : ℝ) • y := by
    simp only [u, mulVec_smul, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
  have hcomp : (S⁻¹ *ᵥ y) ⬝ᵥ T = quadForm S⁻¹ y := by
    rw [quadForm_apply, dotProduct_comm y (S⁻¹ *ᵥ y), dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := sub_mul_inv_mulVec_orthantQPMinimizer_eq_zero hS T i
    linarith
  have hdot_uT : u ⬝ᵥ T = 2 * quadForm S⁻¹ y := by
    rw [show u = (2 : ℝ) • (S⁻¹ *ᵥ y) from rfl, smul_dotProduct, smul_eq_mul, hcomp]
  have hquad_u : u ⬝ᵥ (S *ᵥ u) = 4 * quadForm S⁻¹ y := by
    rw [show u = (2 : ℝ) • (S⁻¹ *ᵥ y) from rfl, hSu, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, quadForm_apply, dotProduct_comm y (S⁻¹ *ᵥ y)]
    ring
  rw [qlrDualObj_apply, hdot_uT, hquad_u, qlrTestStat_eq_quadForm_orthantQPMinimizer hS]
  ring

/-- Lagrangian strong duality for the orthant-constrained positive-definite quadratic program:
`qlrTestStat S T = sSup ((qlrDualObj S T) '' {u : ι → ℝ | ∀ i, 0 ≤ u i})`. -/
theorem iInf_quadForm_nonpos_eq_sSup_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) :
    qlrTestStat S T = sSup ((qlrDualObj S T) '' {u : ι → ℝ | ∀ i, 0 ≤ u i}) := by
  have hbdd : BddAbove ((qlrDualObj S T) '' {u : ι → ℝ | ∀ i, 0 ≤ u i}) :=
    ⟨qlrTestStat S T, by
      rintro _ ⟨u, hu, rfl⟩
      exact qlrDualObj_le_qlrTestStat hS T hu⟩
  have hne : ((qlrDualObj S T) '' {u : ι → ℝ | ∀ i, 0 ≤ u i}).Nonempty :=
    ⟨qlrDualObj S T 0, 0, fun _ ↦ le_rfl, rfl⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨u, hu, heq⟩ ↦ heq ▸ qlrDualObj_le_qlrTestStat hS T hu)
  obtain ⟨u, hu, hu_eq⟩ := exists_nonneg_qlrDualObj_eq hS T
  rw [← hu_eq]
  exact le_csSup hbdd ⟨u, hu, rfl⟩

end LagrangianDuality

/-! ### 4. Self-normalized simplex supremum duality -/

section SimplexDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Scaling identity
`qlrDualObj S T (c • l) = c * (l ⬝ᵥ T) - (1 / 4) * c ^ 2 * (l ⬝ᵥ (S *ᵥ l))`. -/
theorem qlrDualObj_smul_sub (S : Matrix ι ι ℝ) (T l : ι → ℝ) (c : ℝ) :
    qlrDualObj S T (c • l) = c * (l ⬝ᵥ T) - (4 : ℝ)⁻¹ * c ^ 2 * (l ⬝ᵥ (S *ᵥ l)) := by
  rw [qlrDualObj_apply, smul_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Every standard simplex weight `l` is nonzero, so `0 < l ⬝ᵥ (S *ᵥ l)` when `S.PosDef`. -/
theorem dotProduct_mulVec_pos_of_isSimplexWeight {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {l : ι → ℝ} (hl : PaperLib.Convex.IsSimplexWeight l) :
    0 < l ⬝ᵥ (S *ᵥ l) := by
  have hl_ne : l ≠ 0 := by
    intro h0
    have hsum := hl.sum_eq_one
    simp [h0] at hsum
  exact hS.dotProduct_mulVec_pos hl_ne

/-- Pointwise dual bound for every simplex weight `l`:
`(l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l)) ≤ √(qlrTestStat S T)`. -/
theorem selfNormSimplexRatio_le_sqrt_qlrTestStat {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (T : ι → ℝ) {l : ι → ℝ} (hl : PaperLib.Convex.IsSimplexWeight l) :
    (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l)) ≤ √(qlrTestStat S T) := by
  have hpos : 0 < l ⬝ᵥ (S *ᵥ l) := dotProduct_mulVec_pos_of_isSimplexWeight hS hl
  have hsqrt_pos : 0 < √(l ⬝ᵥ (S *ᵥ l)) := Real.sqrt_pos.mpr hpos
  rcases le_or_gt (l ⬝ᵥ T) 0 with hb | hb
  · exact (div_nonpos_of_nonpos_of_nonneg hb hsqrt_pos.le).trans (Real.sqrt_nonneg _)
  · set a := l ⬝ᵥ (S *ᵥ l)
    set b := l ⬝ᵥ T
    set c := 2 * b / a
    have hc : 0 < c := div_pos (mul_pos two_pos hb) hpos
    have hu : ∀ i, 0 ≤ (c • l) i := fun i ↦ mul_nonneg hc.le (hl.nonneg i)
    have hdual := qlrDualObj_le_qlrTestStat hS T hu
    have hval : qlrDualObj S T (c • l) = (b / √a) ^ 2 := by
      rw [qlrDualObj_smul_sub]
      have hsq : (√a) ^ 2 = a := Real.sq_sqrt hpos.le
      conv_rhs => rw [div_pow, hsq]
      dsimp [c]
      field_simp [hpos.ne']
      ring
    rw [hval] at hdual
    exact Real.le_sqrt_of_sq_le hdual

omit [DecidableEq ι] in
private theorem bddAbove_simplexRatio {S : Matrix ι ι ℝ} (hS : S.PosDef) (T : ι → ℝ) :
    BddAbove ((fun l : ι → ℝ ↦ (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))) ''
      {l : ι → ℝ | PaperLib.Convex.IsSimplexWeight l}) := by
  classical
  exact ⟨√(qlrTestStat S T), by
    rintro _ ⟨l, hl, rfl⟩
    exact selfNormSimplexRatio_le_sqrt_qlrTestStat hS T hl⟩

/-- Self-normalized simplex supremum duality with zero floor: for any positive-definite `S` and
any `T : ι → ℝ`, `√(qlrTestStat S T)` equals `max 0` of the supremum of
`(l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))` over `PaperLib.Convex.IsSimplexWeight l`. -/
theorem sqrt_iInf_quadForm_nonpos_eq_max_sSup_simplex {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (T : ι → ℝ) :
    √(qlrTestStat S T) =
      max 0 (sSup ((fun l : ι → ℝ ↦ (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))) ''
        {l : ι → ℝ | PaperLib.Convex.IsSimplexWeight l})) := by
  set f : (ι → ℝ) → ℝ := fun l ↦ (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))
  set sim : Set (ι → ℝ) := {l : ι → ℝ | PaperLib.Convex.IsSimplexWeight l}
  have hbdd : BddAbove (f '' sim) := bddAbove_simplexRatio hS T
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hu_eq⟩ := exists_nonneg_qlrDualObj_eq hS T
    by_cases hu0 : u = 0
    · have hzero : qlrTestStat S T = 0 := by
        rw [← hu_eq, hu0, qlrDualObj_apply, zero_dotProduct, mulVec_zero, dotProduct_zero,
          mul_zero, sub_zero]
      rw [hzero, Real.sqrt_zero]
      exact le_max_left 0 _
    · have hc_pos : 0 < ∑ i, u i := by
        have hle : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ ↦ hu i
        refine lt_of_le_of_ne hle (fun heq ↦ hu0 ?_)
        ext i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu j).mp heq.symm i (Finset.mem_univ i)
      set c := ∑ i, u i
      set l : ι → ℝ := c⁻¹ • u
      have hl : PaperLib.Convex.IsSimplexWeight l := by
        refine (PaperLib.Convex.isSimplexWeight_iff).mpr
          ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hu i), ?_⟩
        simp only [l, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [show ∑ i, u i = c from rfl, inv_mul_cancel₀ hc_pos.ne']
      have hu_smul : u = c • l := by
        ext i
        simp [l, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']
      have ha : 0 < l ⬝ᵥ (S *ᵥ l) := dotProduct_mulVec_pos_of_isSimplexWeight hS hl
      have hb_pos : 0 < l ⬝ᵥ T := by
        have hq : 0 ≤ qlrDualObj S T (c • l) := by
          rw [← hu_smul, hu_eq]
          exact qlrTestStat_nonneg hS T
        rw [qlrDualObj_smul_sub] at hq
        have hquad_pos : 0 < (4 : ℝ)⁻¹ * c ^ 2 * (l ⬝ᵥ (S *ᵥ l)) :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc_pos)) ha
        nlinarith
      have hsq_le : qlrTestStat S T ≤ (f l) ^ 2 := by
        rw [← hu_eq, hu_smul, qlrDualObj_smul_sub]
        have hcomp :
            (l ⬝ᵥ T) ^ 2 / (l ⬝ᵥ (S *ᵥ l)) -
                (c * (l ⬝ᵥ T) - (4 : ℝ)⁻¹ * c ^ 2 * (l ⬝ᵥ (S *ᵥ l))) =
              ((l ⬝ᵥ (S *ᵥ l)) / 4) * (c - 2 * (l ⬝ᵥ T) / (l ⬝ᵥ (S *ᵥ l))) ^ 2 := by
          field_simp [ha.ne']
          ring
        have hnonneg :
            0 ≤ ((l ⬝ᵥ (S *ᵥ l)) / 4) * (c - 2 * (l ⬝ᵥ T) / (l ⬝ᵥ (S *ᵥ l))) ^ 2 :=
          mul_nonneg (div_nonneg ha.le (by norm_num)) (sq_nonneg _)
        have hdiv_eq : (f l) ^ 2 = (l ⬝ᵥ T) ^ 2 / (l ⬝ᵥ (S *ᵥ l)) := by
          simp only [f, div_pow, Real.sq_sqrt ha.le]
        linarith
      have hle_fl : √(qlrTestStat S T) ≤ f l := by
        have hfl_nonneg : 0 ≤ f l := div_nonneg hb_pos.le (Real.sqrt_nonneg _)
        exact Real.sqrt_le_iff.mpr ⟨hfl_nonneg, hsq_le⟩
      exact hle_fl.trans ((le_csSup hbdd ⟨l, hl, rfl⟩).trans (le_max_right 0 _))
  · refine max_le (Real.sqrt_nonneg _) ?_
    rcases (f '' sim).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Real.sSup_empty]
      exact Real.sqrt_nonneg _
    · refine csSup_le hne ?_
      rintro _ ⟨l, hl, rfl⟩
      exact selfNormSimplexRatio_le_sqrt_qlrTestStat hS T hl

/-- When at least one coordinate of `T` is nonnegative, the zero floor in
`sqrt_iInf_quadForm_nonpos_eq_max_sSup_simplex` is redundant: the simplex supremum of
`(l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))` equals `√(qlrTestStat S T)`. -/
theorem sSup_simplex_eq_sqrt_iInf_quadForm_nonpos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {T : ι → ℝ} (hT : ∃ j, 0 ≤ T j) :
    sSup ((fun l : ι → ℝ ↦ (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))) ''
        {l : ι → ℝ | PaperLib.Convex.IsSimplexWeight l}) =
      √(qlrTestStat S T) := by
  obtain ⟨j, hj⟩ := hT
  let l₀ : ι → ℝ := Pi.single j (1 : ℝ)
  have hl₀ : PaperLib.Convex.IsSimplexWeight l₀ := by
    refine (PaperLib.Convex.isSimplexWeight_iff).mpr ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi; simp [l₀]
      · simp [l₀, hi]
    · simp [l₀]
  have hval_nonneg : 0 ≤ (l₀ ⬝ᵥ T) / √(l₀ ⬝ᵥ (S *ᵥ l₀)) := by
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    simpa [l₀] using hj
  have hbdd := bddAbove_simplexRatio hS T
  have hsSup_nonneg :
      0 ≤ sSup ((fun l : ι → ℝ ↦ (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))) ''
        {l : ι → ℝ | PaperLib.Convex.IsSimplexWeight l}) :=
    hval_nonneg.trans (le_csSup hbdd ⟨l₀, hl₀, rfl⟩)
  rw [sqrt_iInf_quadForm_nonpos_eq_max_sSup_simplex hS T, max_eq_right hsSup_nonneg]

omit [DecidableEq ι] in
/-- Compact attainment of the self-normalized simplex supremum for any nonempty finite index
type `ι`. -/
theorem exists_isSimplexWeight_eq_sSup_simplex [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (T : ι → ℝ) :
    ∃ l : ι → ℝ, PaperLib.Convex.IsSimplexWeight l ∧
      (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l)) =
        sSup ((fun q : ι → ℝ ↦ (q ⬝ᵥ T) / √(q ⬝ᵥ (S *ᵥ q))) ''
          {q : ι → ℝ | PaperLib.Convex.IsSimplexWeight q}) := by
  classical
  set sim : Set (ι → ℝ) := {q : ι → ℝ | PaperLib.Convex.IsSimplexWeight q}
  set f : (ι → ℝ) → ℝ := fun q ↦ (q ⬝ᵥ T) / √(q ⬝ᵥ (S *ᵥ q))
  have hcomp : IsCompact sim := PaperLib.Convex.isCompact_setOf_isSimplexWeight
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : sim.Nonempty := ⟨Pi.single i₀ (1 : ℝ), (PaperLib.Convex.isSimplexWeight_iff).mpr
    ⟨fun i ↦ by by_cases hi : i = i₀ <;> simp [hi], by simp⟩⟩
  have hcont_num : Continuous fun q : ι → ℝ ↦ q ⬝ᵥ T := by
    simp only [dotProduct]
    fun_prop
  have hcont_den : Continuous fun q : ι → ℝ ↦ √(q ⬝ᵥ (S *ᵥ q)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hcont : ContinuousOn f sim := by
    intro q hq
    have hden_ne : √(q ⬝ᵥ (S *ᵥ q)) ≠ 0 :=
      (Real.sqrt_pos.mpr (dotProduct_mulVec_pos_of_isSimplexWeight hS hq)).ne'
    exact (hcont_num.continuousAt.div hcont_den.continuousAt hden_ne).continuousWithinAt
  obtain ⟨l, hl, hl_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨l, hl, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_simplexRatio hS T) ⟨l, hl, rfl⟩
  · exact csSup_le (hne.image f) (by rintro _ ⟨q, hq, rfl⟩; exact hl_max hq)

/-- Attainment of `√(qlrTestStat S T)` by a simplex weight when `∃ j, 0 ≤ T j`. -/
theorem exists_isSimplexWeight_eq_sqrt_qlrTestStat {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {T : ι → ℝ} (hT : ∃ j, 0 ≤ T j) :
    ∃ l : ι → ℝ, PaperLib.Convex.IsSimplexWeight l ∧
      (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l)) = √(qlrTestStat S T) := by
  have : Nonempty ι := ⟨hT.choose⟩
  obtain ⟨l, hl, heq⟩ := exists_isSimplexWeight_eq_sSup_simplex hS T
  exact ⟨l, hl, heq.trans (sSup_simplex_eq_sqrt_iInf_quadForm_nonpos hS hT)⟩

omit [DecidableEq ι] in
private theorem dotProduct_sub_const_of_isSimplexWeight {l w : ι → ℝ}
    (hl : PaperLib.Convex.IsSimplexWeight l) (θ r : ℝ) :
    l ⬝ᵥ (fun i ↦ r * (w i - θ)) = r * (l ⬝ᵥ w - θ) := by
  calc l ⬝ᵥ (fun i ↦ r * (w i - θ))
      = ∑ i : ι, l i * (r * (w i - θ)) := rfl
    _ = r * ∑ i : ι, (l i * w i - l i * θ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = r * (∑ i : ι, l i * w i - (∑ i : ι, l i) * θ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ = r * (l ⬝ᵥ w - θ) := by
        rw [hl.sum_eq_one, one_mul]
        rfl

/-- Intersection-bound equivalence: for `c ≥ 0` and `r > 0`,
`qlrTestStat S (fun i ↦ r * (w i - θ)) ≤ c` if and only if every simplex weight `l` satisfies
`l ⬝ᵥ w - √c * √(l ⬝ᵥ (S *ᵥ l)) / r ≤ θ`. -/
theorem iInf_quadForm_sub_const_nonpos_le_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (w : ι → ℝ) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    qlrTestStat S (fun i ↦ r * (w i - θ)) ≤ c ↔
      ∀ l : ι → ℝ, PaperLib.Convex.IsSimplexWeight l →
        l ⬝ᵥ w - √c * √(l ⬝ᵥ (S *ᵥ l)) / r ≤ θ := by
  let T : ι → ℝ := fun i ↦ r * (w i - θ)
  let f : (ι → ℝ) → ℝ := fun l ↦ (l ⬝ᵥ T) / √(l ⬝ᵥ (S *ᵥ l))
  let sim : Set (ι → ℝ) := {l : ι → ℝ | PaperLib.Convex.IsSimplexWeight l}
  have hsqrt_le : qlrTestStat S T ≤ c ↔ √(qlrTestStat S T) ≤ √c := by
    rw [Real.sqrt_le_iff]
    exact ⟨fun h ↦ ⟨Real.sqrt_nonneg c, h.trans (Real.sq_sqrt hc).symm.le⟩,
      fun ⟨_, h⟩ ↦ h.trans (Real.sq_sqrt hc).le⟩
  rw [hsqrt_le, sqrt_iInf_quadForm_nonpos_eq_max_sSup_simplex hS T,
    max_le_iff, and_iff_right (Real.sqrt_nonneg c)]
  have hsSup_iff :
      sSup (f '' sim) ≤ √c ↔ ∀ l : ι → ℝ, PaperLib.Convex.IsSimplexWeight l → f l ≤ √c := by
    rcases (f '' sim).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Real.sSup_empty]
      refine ⟨fun _ l hl ↦ by
        have hmem : f l ∈ f '' sim := ⟨l, hl, rfl⟩
        simp [hempty] at hmem,
        fun _ ↦ Real.sqrt_nonneg c⟩
    · rw [csSup_le_iff (bddAbove_simplexRatio hS T) hne]
      exact ⟨fun h l hl ↦ h (f l) ⟨l, hl, rfl⟩,
        fun h _ ⟨l, hl, heq⟩ ↦ heq ▸ h l hl⟩
  rw [hsSup_iff]
  refine forall₂_congr fun l hl ↦ ?_
  have hden : 0 < √(l ⬝ᵥ (S *ᵥ l)) :=
    Real.sqrt_pos.mpr (dotProduct_mulVec_pos_of_isSimplexWeight hS hl)
  have hdot : l ⬝ᵥ T = r * (l ⬝ᵥ w - θ) := dotProduct_sub_const_of_isSimplexWeight hl θ r
  simp only [f, hdot]
  rw [div_le_iff₀ hden, sub_le_iff_le_add]
  constructor
  · intro h
    have h1 : l ⬝ᵥ w - θ ≤ √c * √(l ⬝ᵥ (S *ᵥ l)) / r :=
      (le_div_iff₀' hr).mpr h
    linarith
  · intro h
    have h1 : l ⬝ᵥ w - θ ≤ √c * √(l ⬝ᵥ (S *ᵥ l)) / r := by linarith
    exact (le_div_iff₀' hr).mp h1

/-- Symmetric upper intersection-bound equivalence: for `c ≥ 0` and `r > 0`,
`qlrTestStat S (fun i ↦ r * (θ - w i)) ≤ c` if and only if every simplex weight `l` satisfies
`θ ≤ l ⬝ᵥ w + √c * √(l ⬝ᵥ (S *ᵥ l)) / r`. -/
theorem iInf_quadForm_const_sub_nonpos_le_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (w : ι → ℝ) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    qlrTestStat S (fun i ↦ r * (θ - w i)) ≤ c ↔
      ∀ l : ι → ℝ, PaperLib.Convex.IsSimplexWeight l →
        θ ≤ l ⬝ᵥ w + √c * √(l ⬝ᵥ (S *ᵥ l)) / r := by
  have heq : (fun i ↦ r * (θ - w i)) = (fun i ↦ r * ((-w) i - (-θ))) := by
    ext i; simp only [Pi.neg_apply]; ring
  rw [heq, iInf_quadForm_sub_const_nonpos_le_iff hS hc (-w) (-θ) hr]
  refine forall₂_congr fun l _ ↦ ?_
  rw [dotProduct_neg]
  constructor <;> intro h <;> linarith

end SimplexDuality

/-! ### 5. Concrete `Fin 2` examples -/

section Fin2Examples

/- Positive example on `Fin 2` with `S = 1` and `T = ![1, 2]`:
`qlrTestStat 1 ![1, 2] = 5` and both `√(qlrTestStat 1 ![1, 2])` and the simplex supremum equal
`√5`. -/
example :
    qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2] = 5 ∧
      √(qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2]) = √5 ∧
      sSup ((fun l : Fin 2 → ℝ ↦
        (l ⬝ᵥ ![1, 2]) / √(l ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ l))) ''
          {l : Fin 2 → ℝ | PaperLib.Convex.IsSimplexWeight l}) = √5 := by
  have hval : qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2] = 5 := by
    rw [qlrTestStat_one_eq_sum_max_sq, Fin.sum_univ_two]
    norm_num
  have hsqrt : √(qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2]) = √5 := by
    rw [hval]
  have hsSup :
      sSup ((fun l : Fin 2 → ℝ ↦
        (l ⬝ᵥ ![1, 2]) / √(l ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ l))) ''
          {l : Fin 2 → ℝ | PaperLib.Convex.IsSimplexWeight l}) = √5 := by
    rw [sSup_simplex_eq_sqrt_iInf_quadForm_nonpos Matrix.PosDef.one ⟨0, by norm_num⟩, hsqrt]
  exact ⟨hval, hsqrt, hsSup⟩

/- Negative strict-orthant counterexample on `Fin 2` with `S = 1` and `T = ![-1, -1]`:
`qlrTestStat 1 ![-1, -1] = 0` and `√(qlrTestStat 1 ![-1, -1]) = 0`, whereas the simplex
supremum equals `-1 < 0`, demonstrating why the `max 0` floor (or `∃ j, 0 ≤ T j`) is
necessary. -/
example :
    qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1] = 0 ∧
      √(qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1]) = 0 ∧
      sSup ((fun l : Fin 2 → ℝ ↦
        (l ⬝ᵥ ![-1, -1]) / √(l ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ l))) ''
          {l : Fin 2 → ℝ | PaperLib.Convex.IsSimplexWeight l}) = -1 ∧
      sSup ((fun l : Fin 2 → ℝ ↦
        (l ⬝ᵥ ![-1, -1]) / √(l ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ l))) ''
          {l : Fin 2 → ℝ | PaperLib.Convex.IsSimplexWeight l}) < 0 := by
  have hval : qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1] = 0 := by
    refine qlrTestStat_eq_zero_of_nonpos Matrix.PosDef.one fun i ↦ ?_
    fin_cases i <;> norm_num
  have hsqrt : √(qlrTestStat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, -1]) = 0 := by
    rw [hval, Real.sqrt_zero]
  set f : (Fin 2 → ℝ) → ℝ := fun l ↦
    (l ⬝ᵥ ![-1, -1]) / √(l ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ l))
  set sim : Set (Fin 2 → ℝ) := {l : Fin 2 → ℝ | PaperLib.Convex.IsSimplexWeight l}
  have hl₀ : ![1, 0] ∈ sim := by
    refine (PaperLib.Convex.isSimplexWeight_iff).mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  have hf_l₀ : f ![1, 0] = -1 := by
    simp only [f, one_mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hle : ∀ l ∈ sim, f l ≤ -1 := by
    intro l hl
    have h0 := hl.nonneg 0
    have h1 := hl.nonneg 1
    have hsum : l 0 + l 1 = 1 := by simpa [Fin.sum_univ_two] using hl.sum_eq_one
    have hnum : l ⬝ᵥ ![-1, -1] = -1 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have hden_sq : l ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ l) = l 0 ^ 2 + l 1 ^ 2 := by
      simp only [one_mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hden_pos : 0 < √(l 0 ^ 2 + l 1 ^ 2) := by
      rw [← hden_sq]
      exact Real.sqrt_pos.mpr (dotProduct_mulVec_pos_of_isSimplexWeight Matrix.PosDef.one hl)
    have hden_le_one : √(l 0 ^ 2 + l 1 ^ 2) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      nlinarith
    simp only [f, hnum, hden_sq]
    rw [div_le_iff₀ hden_pos]
    linarith
  have hbdd : BddAbove (f '' sim) := ⟨-1, by rintro _ ⟨l, hl, rfl⟩; exact hle l hl⟩
  have hne : (f '' sim).Nonempty := ⟨f ![1, 0], ![1, 0], hl₀, rfl⟩
  have hsSup : sSup (f '' sim) = -1 := by
    refine le_antisymm (csSup_le hne fun _ ⟨l, hl, heq⟩ ↦ heq ▸ hle l hl) ?_
    rw [← hf_l₀]
    exact le_csSup hbdd ⟨![1, 0], hl₀, rfl⟩
  exact ⟨hval, hsqrt, hsSup, by rw [hsSup]; norm_num⟩

end Fin2Examples

end Optimization
