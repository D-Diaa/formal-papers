module

public import PaperLib.Optimization.SteepestDescent.BlockNorm
public import PaperLib.Optimization.SteepestDescent.DualNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Product Quadratic Subproblems and Linear Maximization Oracles

Closed-form global minimizers and optimality characterizations for separable block-$\ell_2$,
coupled block-maximum, and active-set block-sum regularized linear subproblems on finite
$L^2$-product inner product spaces `PiLp 2 E`, linear maximization oracles (LMOs) over the
block-sum unit ball, and concrete two-block tie sharpness witnesses:

1. **Separable $\ell_2$-Sum & $\ell_\infty$-Maximum Quadratic Subproblems (`Optimization`)**:
   - Coordinatewise separable optimality equivalence `Optimization.isMinOn_sum_regLinearObj_iff`.
   - Closed-form minimizer `Optimization.isMinOn_blockL2_regLinearObj` and characterization
     `Optimization.isMinOn_blockL2_regLinearObj_iff` for `blockL2Seminorm`.
   - Coupled-step minimizer `Optimization.isMinOn_blockMax_regLinearObj` and characterization
     `Optimization.isMinOn_blockMax_regLinearObj_iff` for `blockMaxSeminorm`.
2. **Block-Sum Quadratic Subproblem & Linear Maximization Oracle (`Optimization`)**:
   - Complete characterization `Optimization.isMinOn_blockSum_regLinearObj_iff`, weighted active-set
     minimizers `Optimization.isMinOn_blockSum_regLinearObj_weighted`, equal-weight $1/|J(g)|$
     minimizer `Optimization.isMinOn_blockSum_regLinearObj`, and singleton-active-set uniqueness
     `Optimization.unique_isMinOn_blockSum_regLinearObj_of_subsingleton`.
   - Block-sum unit-ball linear maximization oracle
     `Optimization.isGreatest_inner_blockSum_unitBall` and single-block vertex witness
     `Optimization.isGreatest_inner_blockSum_unitBall_single`.
3. **Two-Block Tie Sharpness Witnesses (`Optimization`)**:
   - Concrete witnesses `Optimization.blockSumTieWitness_suboptimality_gap`,
     `Optimization.blockSumTieWitness_lmo_nonunique`, and
     `Optimization.blockMaxWitness_suboptimality_gap` on
     `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))`.

## Main declarations

- **Separable $\ell_2$-sum & $\ell_\infty$-max quadratic subproblems**:
  `Optimization.regLinearObj_blockL2Seminorm_eq_sum`,
  `Optimization.isMinOn_sum_regLinearObj_iff`,
  `Optimization.isMinOn_blockL2_regLinearObj_iff`,
  `Optimization.isMinOn_blockL2_regLinearObj`,
  `Optimization.isMinOn_blockMax_regLinearObj_iff`,
  `Optimization.isMinOn_blockMax_regLinearObj`.
- **Block-sum quadratic subproblem & LMO**:
  `Optimization.isMinOn_blockSum_regLinearObj_iff`,
  `Optimization.isMinOn_blockSum_regLinearObj_weighted`,
  `Optimization.isMinOn_blockSum_regLinearObj`,
  `Optimization.unique_isMinOn_blockSum_regLinearObj_of_subsingleton`,
  `Optimization.unique_isMinOn_blockSum_normSeminorm_of_subsingleton`,
  `Optimization.eq_of_isMinOn_blockSum_regLinearObj_of_subsingleton`,
  `Optimization.blockSumSeminorm_single`, `Optimization.inner_single_right`,
  `Optimization.isGreatest_inner_blockSum_unitBall`,
  `Optimization.isGreatest_inner_blockSum_unitBall_single`,
  `Optimization.isLeast_inner_blockSum_unitBall`.
- **Two-block tie sharpness witnesses**:
  `Optimization.twoBlockVec`, `Optimization.twoBlockVec_def`,
  `Optimization.twoBlockSeminorm`, `Optimization.twoBlockSeminorm_def`,
  `Optimization.blockSumTieWitness_eq`, `Optimization.blockSumTieWitness_isMinOn_segment`,
  `Optimization.blockSumTieWitness_suboptimality_gap`,
  `Optimization.blockSumTieWitness_lmo_segment`,
  `Optimization.blockSumTieWitness_lmo_nonunique`,
  `Optimization.blockMaxWitness_suboptimality_gap`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Optimization

private lemma eq_of_le_of_sum_eq {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hle : ∀ i ∈ s, f i ≤ g i) (hsum : ∑ i ∈ s, f i = ∑ i ∈ s, g i) {i : ι} (hi : i ∈ s) :
    f i = g i := by
  have hdiff : ∑ j ∈ s, (g j - f j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have h0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.mpr (hle j hj)).mp hdiff i hi
  exact (sub_eq_zero.mp h0).symm


section SeparableSubproblems

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- The regularized linear objective for `blockL2Seminorm p` separates into the sum of block
regularized linear objectives. -/
theorem regLinearObj_blockL2Seminorm_eq_sum (p : ∀ i, Seminorm ℝ (E i)) (η : ℝ)
    (g x y : PiLp 2 E) :
    regLinearObj (blockL2Seminorm p) η g x y =
      ∑ i, regLinearObj (p i) η (g i) (x i) (y i) := by
  simp only [regLinearObj_def, PiLp.inner_apply, PiLp.sub_apply, blockL2Seminorm_sq,
    Finset.mul_sum, Finset.sum_add_distrib]

/-- A block vector `y : PiLp 2 E` minimizes `z ↦ ∑ i, regLinearObj (p i) η (g i) (x i) (z i)` on
`Set.univ` if and only if each coordinate `y i` minimizes `regLinearObj (p i) η (g i) (x i)` on
`Set.univ`. -/
theorem isMinOn_sum_regLinearObj_iff (p : ∀ i, Seminorm ℝ (E i)) (η : ℝ) (g x y : PiLp 2 E) :
    IsMinOn (fun z : PiLp 2 E ↦ ∑ i, regLinearObj (p i) η (g i) (x i) (z i)) Set.univ y ↔
      ∀ i, IsMinOn (regLinearObj (p i) η (g i) (x i)) Set.univ (y i) := by
  constructor
  · intro hmin i w _
    classical
    let z : PiLp 2 E := WithLp.toLp 2 (Function.update (fun j ↦ y j) i w)
    have hle : ∑ j, regLinearObj (p j) η (g j) (x j) (y j) ≤
        ∑ j, regLinearObj (p j) η (g j) (x j) (z j) := hmin (mem_univ z)
    have hy_split := Finset.add_sum_erase Finset.univ
      (fun j ↦ regLinearObj (p j) η (g j) (x j) (y j)) (Finset.mem_univ i)
    have hz_split := Finset.add_sum_erase Finset.univ
      (fun j ↦ regLinearObj (p j) η (g j) (x j) (z j)) (Finset.mem_univ i)
    have herase : ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (z j) =
        ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (y j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [z, Function.update_of_ne hne]
    have hzi : z i = w := by simp [z]
    calc regLinearObj (p i) η (g i) (x i) (y i)
        = (regLinearObj (p i) η (g i) (x i) (y i) +
            ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (y j)) -
            ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (y j) := by ring
      _ = (∑ j, regLinearObj (p j) η (g j) (x j) (y j)) -
            ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (y j) := by
            rw [← hy_split]
      _ ≤ (∑ j, regLinearObj (p j) η (g j) (x j) (z j)) -
            ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (y j) :=
            sub_le_sub_right hle _
      _ = (regLinearObj (p i) η (g i) (x i) (z i) +
            ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (z j)) -
            ∑ j ∈ Finset.univ.erase i, regLinearObj (p j) η (g j) (x j) (y j) := by
            rw [← hz_split]
      _ = regLinearObj (p i) η (g i) (x i) w := by
            rw [herase, hzi, add_sub_cancel_right]
  · intro hcoord z _
    exact Finset.sum_le_sum fun i _ ↦ hcoord i (mem_univ (z i))

/-- Necessary and sufficient coordinatewise optimality characterization for the block-$\ell_2$
regularized linear subproblem. -/
theorem isMinOn_blockL2_regLinearObj_iff [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    (g x y : PiLp 2 E) :
    IsMinOn (regLinearObj (blockL2Seminorm p) η g x) Set.univ y ↔
      ∀ i, p i (y i - x i) = η * dualNorm (p i) (g i) ∧
        ⟪g i, x i - y i⟫_ℝ = dualNorm (p i) (g i) * p i (y i - x i) := by
  have hfun : regLinearObj (blockL2Seminorm p) η g x =
      fun z : PiLp 2 E ↦ ∑ i, regLinearObj (p i) η (g i) (x i) (z i) :=
    funext (regLinearObj_blockL2Seminorm_eq_sum p η g x)
  rw [hfun, isMinOn_sum_regLinearObj_iff]
  exact forall_congr' fun i ↦ isMinOn_regLinearObj_iff (hp i) hη (g i) (x i) (y i)

/-- Closed-form global minimizer
`y = WithLp.toLp 2 (fun i ↦ x i - (η * dualNorm (p i) (g i)) • u i)` of the block-$\ell_2$
regularized linear subproblem. -/
theorem isMinOn_blockL2_regLinearObj [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    (g x : PiLp 2 E) {u : ∀ i, E i} (hu : ∀ i, IsDualGrad (p i) (g i) (u i)) :
    IsMinOn (regLinearObj (blockL2Seminorm p) η g x) Set.univ
      (WithLp.toLp 2 (fun i ↦ x i - (η * dualNorm (p i) (g i)) • u i)) := by
  have hfun : regLinearObj (blockL2Seminorm p) η g x =
      fun z : PiLp 2 E ↦ ∑ i, regLinearObj (p i) η (g i) (x i) (z i) :=
    funext (regLinearObj_blockL2Seminorm_eq_sum p η g x)
  rw [hfun, isMinOn_sum_regLinearObj_iff]
  intro i
  simpa only [PiLp.toLp_apply] using
    isMinOn_regLinearObj_sub_smul_dualGrad (hp i) hη (hu i) (x i)

/-- Necessary and sufficient optimality characterization for the block-maximum regularized linear
subproblem. -/
theorem isMinOn_blockMax_regLinearObj_iff [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    (g x y : PiLp 2 E) :
    IsMinOn (regLinearObj (blockMaxSeminorm p) η g x) Set.univ y ↔
      blockMaxSeminorm p (y - x) = η * blockSumDualNorm p g ∧
        ∀ i, ⟪g i, x i - y i⟫_ℝ = (η * blockSumDualNorm p g) * dualNorm (p i) (g i) := by
  rw [isMinOn_regLinearObj_iff (isDefinite_blockMaxSeminorm hp) hη g x y,
    dualNorm_blockMaxSeminorm hp g]
  set γ : ℝ := blockSumDualNorm p g
  constructor
  · rintro ⟨hmax, hinner⟩
    refine ⟨hmax, fun i ↦ ?_⟩
    have hle : ∀ j ∈ Finset.univ, ⟪g j, x j - y j⟫_ℝ ≤ (η * γ) * dualNorm (p j) (g j) := by
      intro j _
      have hpj : p j (x j - y j) ≤ η * γ := by
        have hsymm : p j (x j - y j) = p j (y j - x j) := by
          rw [← neg_sub (y j) (x j), map_neg_eq_map]
        rw [hsymm]
        exact (le_blockMaxSeminorm p (y - x) j).trans_eq hmax
      calc ⟪g j, x j - y j⟫_ℝ
          ≤ dualNorm (p j) (g j) * p j (x j - y j) := inner_le_dualNorm_mul (hp j) (g j) (x j - y j)
        _ ≤ dualNorm (p j) (g j) * (η * γ) :=
            mul_le_mul_of_nonneg_left hpj (dualNorm_nonneg (p j) (g j))
        _ = (η * γ) * dualNorm (p j) (g j) := mul_comm _ _
    have hsum : ∑ j ∈ Finset.univ, ⟪g j, x j - y j⟫_ℝ =
        ∑ j ∈ Finset.univ, (η * γ) * dualNorm (p j) (g j) := by
      have hinner' : ∑ j, ⟪g j, x j - y j⟫_ℝ = ⟪g, x - y⟫_ℝ := by
        simp only [PiLp.inner_apply, PiLp.sub_apply]
      rw [hinner', hinner, hmax, ← Finset.mul_sum, ← blockSumDualNorm_def p g]
      ring
    exact eq_of_le_of_sum_eq hle hsum (Finset.mem_univ i)
  · rintro ⟨hmax, hblock⟩
    refine ⟨hmax, ?_⟩
    rw [PiLp.inner_apply]
    calc ∑ i, ⟪g i, (x - y) i⟫_ℝ
        = ∑ i, ⟪g i, x i - y i⟫_ℝ := by simp only [PiLp.sub_apply]
      _ = ∑ i, (η * γ) * dualNorm (p i) (g i) := Finset.sum_congr rfl fun i _ ↦ hblock i
      _ = (η * γ) * ∑ i, dualNorm (p i) (g i) := by rw [← Finset.mul_sum]
      _ = γ * (η * γ) := by rw [← blockSumDualNorm_def p g]; ring
      _ = γ * blockMaxSeminorm p (y - x) := by rw [hmax]

/-- Closed-form coupled-step global minimizer
`y = WithLp.toLp 2 (fun i ↦ x i - (η * γ) • u i)` (with `γ = blockSumDualNorm p g`) of the
block-maximum regularized linear subproblem. -/
theorem isMinOn_blockMax_regLinearObj [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    (g x : PiLp 2 E) {u : ∀ i, E i} (hu : ∀ i, IsDualGrad (p i) (g i) (u i)) :
    let γ := blockSumDualNorm p g
    IsMinOn (regLinearObj (blockMaxSeminorm p) η g x) Set.univ
      (WithLp.toLp 2 (fun i ↦ x i - (η * γ) • u i)) := by
  dsimp only
  set γ : ℝ := blockSumDualNorm p g
  set y : PiLp 2 E := WithLp.toLp 2 (fun i ↦ x i - (η * γ) • u i)
  have hγ_nonneg : 0 ≤ η * γ := mul_nonneg hη.le (blockSumDualNorm_nonneg p g)
  have hp_block : ∀ i : ι, p i (y i - x i) = η * γ := fun i ↦ by
    have hsub : y i - x i = -((η * γ) • u i) := by simp [y]
    rw [hsub, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hγ_nonneg,
      (hu i).1, mul_one]
  rw [isMinOn_blockMax_regLinearObj_iff hp hη g x y]
  refine ⟨?_, fun i ↦ ?_⟩
  · rcases isEmpty_or_nonempty ι with hemp | hne
    · have hγ0 : blockSumDualNorm p g = 0 := by simp [blockSumDualNorm_def]
      rw [hγ0, mul_zero]
      exact le_antisymm (blockMaxSeminorm_le p (y - x) le_rfl fun i ↦ IsEmpty.elim hemp i)
        (apply_nonneg (blockMaxSeminorm p) (y - x))
    · refine le_antisymm (blockMaxSeminorm_le p (y - x) hγ_nonneg fun i ↦ (hp_block i).le) ?_
      obtain ⟨i₀⟩ := hne
      exact (hp_block i₀).symm.trans_le (le_blockMaxSeminorm p (y - x) i₀)
  · have hsub : x i - y i = (η * γ) • u i := by simp [y]
    rw [hsub, inner_smul_right, (hu i).2]

end SeparableSubproblems

section BlockSumSubproblem

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Necessary and sufficient optimality characterization for the block-sum regularized linear
subproblem in terms of the active maximizing block set `activeBlockSet p g`. -/
theorem isMinOn_blockSum_regLinearObj_iff [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    (g x y : PiLp 2 E) :
    IsMinOn (regLinearObj (blockSumSeminorm p) η g x) Set.univ y ↔
      (∀ i ∉ activeBlockSet p g, y i = x i) ∧
        ∑ i ∈ (let _instDec := Classical.propDecidable; (activeBlockSet p g).toFinset),
          p i (y i - x i) = η * blockMaxDualNorm p g ∧
        ∀ i ∈ activeBlockSet p g,
          ⟪g i, x i - y i⟫_ℝ = blockMaxDualNorm p g * p i (y i - x i) := by
  classical
  rw [isMinOn_regLinearObj_iff (isDefinite_blockSumSeminorm hp) hη g x y,
    dualNorm_blockSumSeminorm hp g]
  set M : ℝ := blockMaxDualNorm p g
  set J : Set ι := activeBlockSet p g
  constructor
  · rintro ⟨hsum_norm, hinner⟩
    have hle1 :
        ∀ i ∈ Finset.univ, ⟪g i, x i - y i⟫_ℝ ≤ dualNorm (p i) (g i) * p i (y i - x i) := by
      intro i _
      have hsymm : p i (x i - y i) = p i (y i - x i) := by
        rw [← neg_sub (y i) (x i), map_neg_eq_map]
      simpa only [hsymm] using inner_le_dualNorm_mul (hp i) (g i) (x i - y i)
    have hle2 : ∀ i ∈ Finset.univ, dualNorm (p i) (g i) * p i (y i - x i) ≤ M * p i (y i - x i) :=
      fun i _ ↦ mul_le_mul_of_nonneg_right (le_blockMaxDualNorm p g i) (apply_nonneg (p i) _)
    have hle : ∀ i ∈ Finset.univ, ⟪g i, x i - y i⟫_ℝ ≤ M * p i (y i - x i) :=
      fun i hi ↦ (hle1 i hi).trans (hle2 i hi)
    have hsum_eq : ∑ i ∈ Finset.univ, ⟪g i, x i - y i⟫_ℝ =
        ∑ i ∈ Finset.univ, M * p i (y i - x i) := by
      have hinner' : ∑ i, ⟪g i, x i - y i⟫_ℝ = ⟪g, x - y⟫_ℝ := by
        simp only [PiLp.inner_apply, PiLp.sub_apply]
      have hnorm' : ∑ i, M * p i (y i - x i) = M * blockSumSeminorm p (y - x) := by
        rw [blockSumSeminorm_apply, Finset.mul_sum]
        simp only [PiLp.sub_apply]
      rw [hinner', hnorm', hinner]
    have hpoint : ∀ i : ι, ⟪g i, x i - y i⟫_ℝ = M * p i (y i - x i) :=
      fun i ↦ eq_of_le_of_sum_eq hle hsum_eq (Finset.mem_univ i)
    have hout : ∀ i ∉ J, y i = x i := by
      intro i hi
      have hmid : dualNorm (p i) (g i) * p i (y i - x i) = M * p i (y i - x i) :=
        le_antisymm (hle2 i (Finset.mem_univ i))
          ((hpoint i).symm.trans_le (hle1 i (Finset.mem_univ i)))
      have hdiff : (M - dualNorm (p i) (g i)) * p i (y i - x i) = 0 := by linarith
      have hne : M - dualNorm (p i) (g i) ≠ 0 := by
        intro h0
        apply hi
        rw [mem_activeBlockSet_iff]
        linarith
      have hp0 : p i (y i - x i) = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
      exact sub_eq_zero.mp (hp i (y i - x i) hp0)
    have hJ_sum : ∑ i ∈ J.toFinset, p i (y i - x i) = η * M := by
      have hsub : ∑ i ∈ J.toFinset, p i (y i - x i) = ∑ i, p i (y i - x i) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [hout i (mt Set.mem_toFinset.mpr hi), sub_self, map_zero]
      exact hsub.trans hsum_norm
    exact ⟨hout, hJ_sum, fun i _ ↦ hpoint i⟩
  · rintro ⟨hout, hJ_sum, hin⟩
    have hsum_norm : blockSumSeminorm p (y - x) = η * M := by
      rw [blockSumSeminorm_apply]
      have hsub : ∑ i ∈ J.toFinset, p i (y i - x i) = ∑ i, p i (y i - x i) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [hout i (mt Set.mem_toFinset.mpr hi), sub_self, map_zero]
      exact hsub.symm.trans hJ_sum
    refine ⟨hsum_norm, ?_⟩
    rw [PiLp.inner_apply, blockSumSeminorm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · exact hin i hi
    · rw [PiLp.sub_apply, PiLp.sub_apply, hout i hi, sub_self, inner_zero_right, map_zero,
        mul_zero]

/-- Weighted active-set global minimizer for the block-sum regularized linear subproblem: for any
nonnegative weights `θ : ι → ℝ` summing to `1` over `(activeBlockSet p g).toFinset` and block dual
gradients `u i`, updating active blocks by `x i - (η * θ i * M) • u i` minimizes
`regLinearObj (blockSumSeminorm p) η g x` on `Set.univ`. -/
theorem isMinOn_blockSum_regLinearObj_weighted [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    (g x : PiLp 2 E) {u : ∀ i, E i} (hu : ∀ i, IsDualGrad (p i) (g i) (u i))
    {θ : ι → ℝ} (hθ_nonneg : ∀ i, 0 ≤ θ i)
    (hθ_sum : let _instDec := Classical.propDecidable
      ∑ i ∈ (activeBlockSet p g).toFinset, θ i = 1) :
    let _instDec := Classical.propDecidable
    let M := blockMaxDualNorm p g
    let J := activeBlockSet p g
    IsMinOn (regLinearObj (blockSumSeminorm p) η g x) Set.univ
      (WithLp.toLp 2 (fun i ↦ if i ∈ J then x i - (η * θ i * M) • u i else x i)) := by
  classical
  dsimp only at hθ_sum ⊢
  set M : ℝ := blockMaxDualNorm p g
  set J : Set ι := activeBlockSet p g
  set y : PiLp 2 E := WithLp.toLp 2 (fun i ↦ if i ∈ J then x i - (η * θ i * M) • u i else x i)
  have hM_nonneg : 0 ≤ M := blockMaxDualNorm_nonneg p g
  have hp_in : ∀ i ∈ J, p i (y i - x i) = η * θ i * M := fun i hi ↦ by
    have hc : 0 ≤ η * θ i * M := mul_nonneg (mul_nonneg hη.le (hθ_nonneg i)) hM_nonneg
    have hsub : y i - x i = -((η * θ i * M) • u i) := by
      change (if i ∈ J then x i - (η * θ i * M) • u i else x i) - x i = -((η * θ i * M) • u i)
      split_ifs
      exact sub_sub_cancel_left _ _
    rw [hsub, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc,
      (hu i).1, mul_one]
  rw [isMinOn_blockSum_regLinearObj_iff hp hη g x y]
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · change (if i ∈ J then x i - (η * θ i * M) • u i else x i) = x i
    split_ifs with hmem
    · exact absurd hmem hi
    · rfl
  · calc ∑ i ∈ J.toFinset, p i (y i - x i)
        = ∑ i ∈ J.toFinset, (η * M) * θ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hp_in i (Set.mem_toFinset.mp hi)]
          ring
      _ = (η * M) * ∑ i ∈ J.toFinset, θ i := by rw [← Finset.mul_sum]
      _ = η * M := by rw [hθ_sum, mul_one]
  · have hsub : x i - y i = (η * θ i * M) • u i := by
      change x i - (if i ∈ J then x i - (η * θ i * M) • u i else x i) = (η * θ i * M) • u i
      split_ifs with hmem
      · exact sub_sub_cancel _ _
      · exact absurd hi hmem
    rw [hsub, inner_smul_right, (hu i).2, (mem_activeBlockSet_iff p g i).mp hi, hp_in i hi]
    ring

/-- Equal-weight `1 / |J(g)|` global minimizer for the block-sum regularized linear subproblem
when `g ≠ 0`. -/
theorem isMinOn_blockSum_regLinearObj [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    {g : PiLp 2 E} (hg : g ≠ 0) (x : PiLp 2 E) {u : ∀ i, E i}
    (hu : ∀ i, IsDualGrad (p i) (g i) (u i)) :
    let _instDec := Classical.propDecidable
    let M := blockMaxDualNorm p g
    let J := activeBlockSet p g
    let c := (J.toFinset.card : ℝ)
    IsMinOn (regLinearObj (blockSumSeminorm p) η g x) Set.univ
      (WithLp.toLp 2 (fun i ↦ if i ∈ J then x i - (η / c * M) • u i else x i)) := by
  classical
  dsimp only
  have hne_i : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hg (PiLp.ext fun i ↦ IsEmpty.elim hemp i)
  obtain ⟨i₀, hi₀⟩ := activeBlockSet_nonempty p g
  set J : Set ι := activeBlockSet p g
  set c : ℝ := (J.toFinset.card : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, Set.mem_toFinset.mpr hi₀⟩)
  have hθ_sum : ∑ _i ∈ J.toFinset, (1 / c) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hc_pos.ne']
  have hweighted := isMinOn_blockSum_regLinearObj_weighted hp hη g x hu
    (θ := fun _ ↦ 1 / c) (fun _ ↦ one_div_nonneg.mpr hc_pos.le) hθ_sum
  dsimp only at hweighted
  have hvec : WithLp.toLp 2 (fun i ↦ if i ∈ activeBlockSet p g then
      x i - (η * (1 / c) * blockMaxDualNorm p g) • u i else x i) =
      WithLp.toLp 2 (fun i ↦
        if i ∈ J then x i - (η / c * blockMaxDualNorm p g) • u i else x i) := by
    congr 1
    funext i
    split_ifs with hi
    · congr 2
      ring
    · rfl
  rwa [← hvec]

/-- When `i₀` is the unique active maximizing block (`(activeBlockSet p g).Subsingleton`), every
global minimizer `y` of `regLinearObj (blockSumSeminorm p) η g x` leaves all other blocks
unchanged (`y i = x i` for `i ≠ i₀`) and minimizes the single-block subproblem at `i₀`. -/
theorem eq_of_isMinOn_blockSum_regLinearObj_of_subsingleton [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    {g x y : PiLp 2 E} (hmin : IsMinOn (regLinearObj (blockSumSeminorm p) η g x) Set.univ y)
    (hJ : (activeBlockSet p g).Subsingleton) {i₀ : ι} (hi₀ : i₀ ∈ activeBlockSet p g) :
    (∀ i ≠ i₀, y i = x i) ∧ IsMinOn (regLinearObj (p i₀) η (g i₀) (x i₀)) Set.univ (y i₀) := by
  classical
  obtain ⟨hout, hJ_sum, hin⟩ := (isMinOn_blockSum_regLinearObj_iff hp hη g x y).mp hmin
  have hfin_eq : (activeBlockSet p g).toFinset = {i₀} := by
    ext i
    simp only [Set.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hi ↦ hJ hi hi₀, fun h ↦ h ▸ hi₀⟩
  have hM : blockMaxDualNorm p g = dualNorm (p i₀) (g i₀) :=
    (mem_activeBlockSet_iff p g i₀).mp hi₀ |>.symm
  refine ⟨fun i hi ↦ hout i fun hmem ↦ hi (hJ hmem hi₀), ?_⟩
  rw [isMinOn_regLinearObj_iff (hp i₀) hη (g i₀) (x i₀) (y i₀)]
  rw [hfin_eq, Finset.sum_singleton, hM] at hJ_sum
  exact ⟨hJ_sum, (hin i₀ hi₀).trans (by rw [hM])⟩

/-- Uniqueness of the global minimizer of `regLinearObj (blockSumSeminorm p) η g x` when
`activeBlockSet p g` is a subsingleton and each active block has at most one unit-sphere dual
gradient. -/
theorem unique_isMinOn_blockSum_regLinearObj_of_subsingleton [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) {η : ℝ} (hη : 0 < η)
    {g x y₁ y₂ : PiLp 2 E}
    (hy₁ : IsMinOn (regLinearObj (blockSumSeminorm p) η g x) Set.univ y₁)
    (hy₂ : IsMinOn (regLinearObj (blockSumSeminorm p) η g x) Set.univ y₂)
    (hJ : (activeBlockSet p g).Subsingleton)
    (huniq : ∀ i ∈ activeBlockSet p g, ∀ u₁ u₂ : E i,
      IsDualGrad (p i) (g i) u₁ → IsDualGrad (p i) (g i) u₂ → u₁ = u₂) :
    y₁ = y₂ := by
  classical
  rcases eq_or_ne g 0 with rfl | hg
  · exact (eq_of_isMinOn_regLinearObj_zero (isDefinite_blockSumSeminorm hp) hη hy₁ rfl).trans
      (eq_of_isMinOn_regLinearObj_zero (isDefinite_blockSumSeminorm hp) hη hy₂ rfl).symm
  · have hM_pos : 0 < blockMaxDualNorm p g := blockMaxDualNorm_pos_of_ne_zero hp hg
    obtain ⟨hout₁, _, _⟩ := (isMinOn_blockSum_regLinearObj_iff hp hη g x y₁).mp hy₁
    obtain ⟨hout₂, _, _⟩ := (isMinOn_blockSum_regLinearObj_iff hp hη g x y₂).mp hy₂
    ext i
    by_cases hi : i ∈ activeBlockSet p g
    · have hmin₁ :=
        (eq_of_isMinOn_blockSum_regLinearObj_of_subsingleton hp hη hy₁ hJ hi).2
      have hmin₂ :=
        (eq_of_isMinOn_blockSum_regLinearObj_of_subsingleton hp hη hy₂ hJ hi).2
      have hdn_pos : 0 < dualNorm (p i) (g i) :=
        hM_pos.trans_eq ((mem_activeBlockSet_iff p g i).mp hi).symm
      have hgi : g i ≠ 0 := by
        intro h0
        rw [h0, dualNorm_zero] at hdn_pos
        exact lt_irrefl 0 hdn_pos
      obtain ⟨u₁, hu₁, heq₁⟩ := eq_sub_smul_of_isMinOn_regLinearObj (hp i) hη hmin₁ hgi
      obtain ⟨u₂, hu₂, heq₂⟩ := eq_sub_smul_of_isMinOn_regLinearObj (hp i) hη hmin₂ hgi
      rw [heq₁, heq₂, huniq i hi u₁ u₂ hu₁ hu₂]
    · rw [hout₁ i hi, hout₂ i hi]

/-- Uniqueness of the global minimizer of
`regLinearObj (blockSumSeminorm (fun i ↦ normSeminorm ℝ (E i))) η g x` when the active maximizing
block set is a subsingleton (greedy Euclidean block coordinate descent). -/
theorem unique_isMinOn_blockSum_normSeminorm_of_subsingleton [∀ i, FiniteDimensional ℝ (E i)]
    {η : ℝ} (hη : 0 < η) {g x y₁ y₂ : PiLp 2 E}
    (hy₁ : IsMinOn (regLinearObj (blockSumSeminorm (fun i ↦ normSeminorm ℝ (E i))) η g x)
      Set.univ y₁)
    (hy₂ : IsMinOn (regLinearObj (blockSumSeminorm (fun i ↦ normSeminorm ℝ (E i))) η g x)
      Set.univ y₂)
    (hJ : (activeBlockSet (fun i ↦ normSeminorm ℝ (E i)) g).Subsingleton) :
    y₁ = y₂ := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact (eq_of_isMinOn_regLinearObj_zero
      (isDefinite_blockSumSeminorm fun i ↦ Seminorm.isDefinite_normSeminorm ℝ (E i))
      hη hy₁ rfl).trans
      (eq_of_isMinOn_regLinearObj_zero
        (isDefinite_blockSumSeminorm fun i ↦ Seminorm.isDefinite_normSeminorm ℝ (E i))
        hη hy₂ rfl).symm
  · refine unique_isMinOn_blockSum_regLinearObj_of_subsingleton
      (fun i ↦ Seminorm.isDefinite_normSeminorm ℝ (E i)) hη hy₁ hy₂ hJ
      fun i hi u₁ u₂ hu₁ hu₂ ↦ ?_
    have hu₁_norm : ‖u₁‖ = 1 := hu₁.1
    have hu₂_norm : ‖u₂‖ = 1 := hu₂.1
    have hu₁_in : ⟪g i, u₁⟫_ℝ = ‖g i‖ := by simpa [dualNorm_normSeminorm] using hu₁.2
    have hu₂_in : ⟪g i, u₂⟫_ℝ = ‖g i‖ := by simpa [dualNorm_normSeminorm] using hu₂.2
    have hM_pos : 0 < blockMaxDualNorm (fun j ↦ normSeminorm ℝ (E j)) g :=
      blockMaxDualNorm_pos_of_ne_zero (fun j ↦ Seminorm.isDefinite_normSeminorm ℝ (E j)) hg
    have hdn_pos : 0 < dualNorm (normSeminorm ℝ (E i)) (g i) :=
      hM_pos.trans_eq ((mem_activeBlockSet_iff _ g i).mp hi).symm
    have hgi : g i ≠ 0 := by
      intro h0
      rw [h0, dualNorm_zero] at hdn_pos
      exact lt_irrefl 0 hdn_pos
    have hng : 0 < ‖g i‖ := norm_pos_iff.mpr hgi
    have heq : ∀ u : E i, ‖u‖ = 1 → ⟪g i, u⟫_ℝ = ‖g i‖ → u = ‖g i‖⁻¹ • g i := by
      intro u hun hin
      have hsq : ‖u - ‖g i‖⁻¹ • g i‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hun, inner_smul_right, real_inner_comm, hin, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hng)]
        field_simp [hng.ne']
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    exact (heq u₁ hu₁_norm hu₁_in).trans (heq u₂ hu₂_norm hu₂_in).symm

end BlockSumSubproblem

section BlockSumLMO

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Evaluation of `blockSumSeminorm p` on a single-block vector
`WithLp.toLp 2 (Pi.single i₀ v₀)`. -/
theorem blockSumSeminorm_single [DecidableEq ι] (p : ∀ i, Seminorm ℝ (E i)) (i₀ : ι)
    (v₀ : E i₀) : blockSumSeminorm p (WithLp.toLp 2 (Pi.single i₀ v₀)) = p i₀ v₀ := by
  rw [blockSumSeminorm_apply]
  refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem
  · simp [Pi.single_eq_same]

/-- Inner product of `g : PiLp 2 E` with a single-block vector
`WithLp.toLp 2 (Pi.single i₀ v₀)`. -/
theorem inner_single_right [DecidableEq ι] (g : PiLp 2 E) (i₀ : ι) (v₀ : E i₀) :
    ⟪g, WithLp.toLp 2 (Pi.single i₀ v₀)⟫_ℝ = ⟪g i₀, v₀⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem
  · simp [Pi.single_eq_same]

/-- **Block-sum unit-ball linear maximization oracle (LMO)**: the supremum of `d ↦ ⟪g, d⟫_ℝ` over
the block-sum closed unit ball `{d : PiLp 2 E | blockSumSeminorm p d ≤ 1}` is attained and equals
`blockMaxDualNorm p g`. -/
theorem isGreatest_inner_blockSum_unitBall [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) (g : PiLp 2 E) :
    IsGreatest ((fun d : PiLp 2 E ↦ ⟪g, d⟫_ℝ) '' {d | blockSumSeminorm p d ≤ 1})
      (blockMaxDualNorm p g) := by
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty ι with hemp | hne
    · refine ⟨0, by simp, ?_⟩
      simp [blockMaxDualNorm_def]
    · classical
      obtain ⟨i₀, hi₀⟩ := activeBlockSet_nonempty p g
      obtain ⟨v₀, hv₀⟩ := exists_isBallDualGrad (hp i₀) (g i₀)
      refine ⟨WithLp.toLp 2 (Pi.single i₀ v₀), ?_, ?_⟩
      · change blockSumSeminorm p (WithLp.toLp 2 (Pi.single i₀ v₀)) ≤ 1
        rw [blockSumSeminorm_single]
        exact hv₀.1
      · dsimp only
        rw [inner_single_right, hv₀.2, (mem_activeBlockSet_iff p g i₀).mp hi₀]
  · rintro _ ⟨d, hd, rfl⟩
    dsimp only
    rw [PiLp.inner_apply]
    calc ∑ i, ⟪g i, d i⟫_ℝ
        ≤ ∑ i, dualNorm (p i) (g i) * p i (d i) :=
          Finset.sum_le_sum fun i _ ↦ inner_le_dualNorm_mul (hp i) (g i) (d i)
      _ ≤ ∑ i, blockMaxDualNorm p g * p i (d i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (le_blockMaxDualNorm p g i) (apply_nonneg (p i) (d i))
      _ = blockMaxDualNorm p g * blockSumSeminorm p d := by
          rw [blockSumSeminorm_apply, Finset.mul_sum]
      _ ≤ blockMaxDualNorm p g * 1 :=
          mul_le_mul_of_nonneg_left hd (blockMaxDualNorm_nonneg p g)
      _ = blockMaxDualNorm p g := mul_one _

/-- **Single-block vertex LMO witness**: for any active maximizing block `i₀ ∈ activeBlockSet p g`
and any dual gradient `v₀` of `p i₀` at `g i₀`, the single-block vector
`u = WithLp.toLp 2 (Pi.single i₀ v₀)` has unit block-sum seminorm `blockSumSeminorm p u = 1`,
attains `⟪g, u⟫_ℝ = blockMaxDualNorm p g`, and solves the block-sum unit-ball LMO. -/
theorem isGreatest_inner_blockSum_unitBall_single [DecidableEq ι]
    [∀ i, FiniteDimensional ℝ (E i)] {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite)
    {g : PiLp 2 E} {i₀ : ι} (hi₀ : i₀ ∈ activeBlockSet p g) {v₀ : E i₀}
    (hv₀ : IsDualGrad (p i₀) (g i₀) v₀) :
    let u := WithLp.toLp 2 (Pi.single i₀ v₀)
    blockSumSeminorm p u = 1 ∧ ⟪g, u⟫_ℝ = blockMaxDualNorm p g ∧
      IsGreatest ((fun d : PiLp 2 E ↦ ⟪g, d⟫_ℝ) '' {d | blockSumSeminorm p d ≤ 1})
        (blockMaxDualNorm p g) := by
  dsimp only
  refine ⟨?_, ?_, isGreatest_inner_blockSum_unitBall hp g⟩
  · rw [blockSumSeminorm_single, hv₀.1]
  · rw [inner_single_right, hv₀.2, (mem_activeBlockSet_iff p g i₀).mp hi₀]

/-- **Block-sum unit-ball linear minimization oracle**: the infimum of `d ↦ ⟪g, d⟫_ℝ` over
`{d : PiLp 2 E | blockSumSeminorm p d ≤ 1}` is attained and equals `-blockMaxDualNorm p g`. -/
theorem isLeast_inner_blockSum_unitBall [∀ i, FiniteDimensional ℝ (E i)]
    {p : ∀ i, Seminorm ℝ (E i)} (hp : ∀ i, (p i).IsDefinite) (g : PiLp 2 E) :
    IsLeast ((fun d : PiLp 2 E ↦ ⟪g, d⟫_ℝ) '' {d | blockSumSeminorm p d ≤ 1})
      (-blockMaxDualNorm p g) := by
  obtain ⟨⟨d₀, hd₀, hval₀⟩, hmax⟩ := isGreatest_inner_blockSum_unitBall hp g
  dsimp only at hval₀
  refine ⟨⟨-d₀, by simpa [map_neg_eq_map] using hd₀,
    by dsimp only; rw [inner_neg_right, hval₀]⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  have hneg : ⟪g, -d⟫_ℝ ≤ blockMaxDualNorm p g :=
    hmax ⟨-d, by simpa [map_neg_eq_map] using hd, rfl⟩
  rw [inner_neg_right] at hneg
  linarith

end BlockSumLMO

section TwoBlockWitness

/-- Construct a two-block vector `(a, b)` in
`PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))`. -/
noncomputable def twoBlockVec (a b : ℝ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]]

/-- Definitional unfolding of `Optimization.twoBlockVec`. -/
theorem twoBlockVec_def (a b : ℝ) :
    twoBlockVec a b = WithLp.toLp 2 ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]] :=
  rfl

/-- Blockwise Euclidean norm seminorm on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))`. -/
noncomputable def twoBlockSeminorm :
    ∀ _ : Fin 2, Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
  fun _ ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))

/-- Definitional unfolding of `Optimization.twoBlockSeminorm`. -/
theorem twoBlockSeminorm_def :
    twoBlockSeminorm = fun _ : Fin 2 ↦ normSeminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
  rfl

private lemma twoBlockSeminorm_isDefinite : ∀ i : Fin 2, (twoBlockSeminorm i).IsDefinite :=
  fun _ ↦ Seminorm.isDefinite_normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))

private lemma norm_toLp_finOne (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma twoBlockVec_sub (a₁ b₁ a₂ b₂ : ℝ) :
    twoBlockVec a₁ b₁ - twoBlockVec a₂ b₂ = twoBlockVec (a₁ - a₂) (b₁ - b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoBlockVec]

private lemma twoBlockVec_zero : twoBlockVec 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoBlockVec]

private lemma inner_twoBlockVec (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪twoBlockVec a₁ b₁, twoBlockVec a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  simp [twoBlockVec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma blockSumSeminorm_twoBlockVec (a b : ℝ) :
    blockSumSeminorm twoBlockSeminorm (twoBlockVec a b) = |a| + |b| := by
  simp [blockSumSeminorm_apply, twoBlockSeminorm, twoBlockVec, Fin.sum_univ_two,
    norm_toLp_finOne]

private lemma blockMaxSeminorm_twoBlockVec (a b : ℝ) :
    blockMaxSeminorm twoBlockSeminorm (twoBlockVec a b) = max |a| |b| := by
  have h0 : twoBlockSeminorm 0 (twoBlockVec a b 0) = |a| := by
    simp [twoBlockSeminorm, twoBlockVec, norm_toLp_finOne]
  have h1 : twoBlockSeminorm 1 (twoBlockVec a b 1) = |b| := by
    simp [twoBlockSeminorm, twoBlockVec, norm_toLp_finOne]
  refine le_antisymm ?_ ?_
  · refine blockMaxSeminorm_le twoBlockSeminorm (twoBlockVec a b)
      (le_max_of_le_left (abs_nonneg a)) fun i ↦ ?_
    fin_cases i
    · exact h0.le.trans (le_max_left _ _)
    · exact h1.le.trans (le_max_right _ _)
  · exact max_le (h0.symm.trans_le (le_blockMaxSeminorm twoBlockSeminorm (twoBlockVec a b) 0))
      (h1.symm.trans_le (le_blockMaxSeminorm twoBlockSeminorm (twoBlockVec a b) 1))

private lemma blockMaxDualNorm_twoBlockVec_one_one :
    blockMaxDualNorm twoBlockSeminorm (twoBlockVec 1 1) = 1 := by
  have hd : ∀ i : Fin 2, dualNorm (twoBlockSeminorm i) (twoBlockVec 1 1 i) = 1 := fun i ↦ by
    fin_cases i <;>
      simp [twoBlockSeminorm, twoBlockVec, dualNorm_normSeminorm, norm_toLp_finOne]
  refine le_antisymm (blockMaxDualNorm_le twoBlockSeminorm _ zero_le_one fun i ↦ (hd i).le) ?_
  exact (hd 0).symm.trans_le (le_blockMaxDualNorm twoBlockSeminorm _ 0)

/-- Exact quadratic objective formula along equal-step updates `twoBlockVec (-α) (-α)` on the
two-block tied instance `g = twoBlockVec 1 1`, `x = 0`. -/
theorem blockSumTieWitness_eq {η : ℝ} (hη : 0 < η) (α : ℝ) :
    regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
      (twoBlockVec (-α) (-α)) = -(η / 2) + (2 / η) * (α - η / 2) ^ 2 := by
  have hsub : twoBlockVec (-α) (-α) - (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) =
      twoBlockVec (-α) (-α) := sub_zero _
  rw [regLinearObj_def, hsub, inner_twoBlockVec, blockSumSeminorm_twoBlockVec, abs_neg α]
  have hsq : (|α| + |α|) ^ 2 = 4 * α ^ 2 := by
    have : |α| + |α| = 2 * |α| := by ring
    rw [this, mul_pow, sq_abs]
    ring
  rw [hsq]
  have hne : η ≠ 0 := hη.ne'
  field_simp [hne]
  ring

/-- Along the tie segment `θ ∈ Set.Icc (0 : ℝ) 1`, every convex combination
`twoBlockVec (-(η * θ)) (-(η * (1 - θ)))` is a global minimizer of the block-sum regularized
linear subproblem at `g = twoBlockVec 1 1`, `x = 0` with optimal value `-(η / 2)`. -/
theorem blockSumTieWitness_isMinOn_segment {η : ℝ} (hη : 0 < η) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsMinOn (regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0) Set.univ
      (twoBlockVec (-(η * θ)) (-(η * (1 - θ)))) ∧
      regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-(η * θ)) (-(η * (1 - θ)))) = -(η / 2) := by
  have hM : dualNorm (blockSumSeminorm twoBlockSeminorm) (twoBlockVec 1 1) = 1 :=
    (dualNorm_blockSumSeminorm twoBlockSeminorm_isDefinite (twoBlockVec 1 1)).trans
      blockMaxDualNorm_twoBlockVec_one_one
  have h0 : 0 ≤ η * θ := mul_nonneg hη.le hθ.1
  have h1 : 0 ≤ η * (1 - θ) := mul_nonneg hη.le (sub_nonneg.mpr hθ.2)
  set y := twoBlockVec (-(η * θ)) (-(η * (1 - θ)))
  have hsub1 : y - (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) = y := sub_zero y
  have hsub2 : (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) - y =
      twoBlockVec (η * θ) (η * (1 - θ)) := by
    rw [← twoBlockVec_zero, twoBlockVec_sub]
    simp
  have hp_eq : blockSumSeminorm twoBlockSeminorm (y - 0) = η := by
    rw [hsub1, blockSumSeminorm_twoBlockVec, abs_neg (η * θ), abs_neg (η * (1 - θ)),
      abs_of_nonneg h0, abs_of_nonneg h1]
    ring
  have hinner_eq : ⟪twoBlockVec 1 1, (0 : PiLp 2 _) - y⟫_ℝ = η := by
    rw [hsub2, inner_twoBlockVec]
    ring
  have hval : regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0 y =
      -(η / 2) := by
    rw [regLinearObj_def, hp_eq, hsub1, inner_twoBlockVec]
    have hlin : 1 * -(η * θ) + 1 * -(η * (1 - θ)) = -η := by ring
    rw [hlin]
    have hne : η ≠ 0 := hη.ne'
    field_simp [hne]
    ring
  refine ⟨?_, hval⟩
  rw [isMinOn_regLinearObj_iff (isDefinite_blockSumSeminorm twoBlockSeminorm_isDefinite) hη, hM,
    mul_one, one_mul]
  exact ⟨hp_eq, hinner_eq.trans hp_eq.symm⟩

/-- **Two-block tie sharpness witness for `blockSumSeminorm`**: at `g = twoBlockVec 1 1` and
`x = 0` (`|J(g)| = 2`), the `1 / |J(g)| = 1 / 2` equal-step update
`twoBlockVec (-(η / 2)) (-(η / 2))` is globally optimal with value `-(η / 2)`, whereas the
unscaled equal-step update `twoBlockVec (-η) (-η)` attains value `0` and incurs a strict
suboptimality gap of `η / 2`. -/
theorem blockSumTieWitness_suboptimality_gap {η : ℝ} (hη : 0 < η) :
    IsMinOn (regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0) Set.univ
      (twoBlockVec (-(η / 2)) (-(η / 2))) ∧
      regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-(η / 2)) (-(η / 2))) = -(η / 2) ∧
      regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-η) (-η)) = 0 ∧
      regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-η) (-η)) -
        regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
          (twoBlockVec (-(η / 2)) (-(η / 2))) = η / 2 := by
  have hhalf : twoBlockVec (-(η / 2)) (-(η / 2)) =
      twoBlockVec (-(η * (1 / 2))) (-(η * (1 - 1 / 2))) := by
    congr 1 <;> ring
  obtain ⟨hmin, hval_half⟩ := blockSumTieWitness_isMinOn_segment hη
    (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← hhalf] at hmin hval_half
  have hval_full : regLinearObj (blockSumSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
      (twoBlockVec (-η) (-η)) = 0 := by
    rw [blockSumTieWitness_eq hη η]
    have hne : η ≠ 0 := hη.ne'
    field_simp [hne]
    ring
  refine ⟨hmin, hval_half, hval_full, ?_⟩
  rw [hval_full, hval_half]
  ring

/-- Along the tie segment `θ ∈ Set.Icc (0 : ℝ) 1`, every point `twoBlockVec θ (1 - θ)` lies on the
block-sum unit sphere and attains the maximum LMO value `1` at `g = twoBlockVec 1 1`. -/
theorem blockSumTieWitness_lmo_segment {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    blockSumSeminorm twoBlockSeminorm (twoBlockVec θ (1 - θ)) = 1 ∧
      ⟪twoBlockVec 1 1, twoBlockVec θ (1 - θ)⟫_ℝ = 1 ∧
      IsGreatest
        ((fun d : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ↦
          ⟪twoBlockVec 1 1, d⟫_ℝ) '' {d | blockSumSeminorm twoBlockSeminorm d ≤ 1}) 1 := by
  have hnorm : blockSumSeminorm twoBlockSeminorm (twoBlockVec θ (1 - θ)) = 1 := by
    rw [blockSumSeminorm_twoBlockVec, abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    ring
  have hinner : ⟪twoBlockVec 1 1, twoBlockVec θ (1 - θ)⟫_ℝ = 1 := by
    rw [inner_twoBlockVec]
    ring
  have hgreat := isGreatest_inner_blockSum_unitBall twoBlockSeminorm_isDefinite (twoBlockVec 1 1)
  rw [blockMaxDualNorm_twoBlockVec_one_one] at hgreat
  exact ⟨hnorm, hinner, hgreat⟩

/-- **LMO tie non-uniqueness witness**: over the block-sum unit ball, the linear maximization
oracle at `g = twoBlockVec 1 1` has optimal value `1` attained by distinct unit-norm vectors
`twoBlockVec 1 0` and `twoBlockVec 0 1`. -/
theorem blockSumTieWitness_lmo_nonunique :
    ∃ u₁ u₂ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)),
      u₁ ≠ u₂ ∧
        IsGreatest
          ((fun d : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ↦
            ⟪twoBlockVec 1 1, d⟫_ℝ) '' {d | blockSumSeminorm twoBlockSeminorm d ≤ 1}) 1 ∧
        blockSumSeminorm twoBlockSeminorm u₁ = 1 ∧ ⟪twoBlockVec 1 1, u₁⟫_ℝ = 1 ∧
        blockSumSeminorm twoBlockSeminorm u₂ = 1 ∧ ⟪twoBlockVec 1 1, u₂⟫_ℝ = 1 := by
  have h1 := blockSumTieWitness_lmo_segment (θ := 1) ⟨zero_le_one, le_rfl⟩
  have h0 := blockSumTieWitness_lmo_segment (θ := 0) ⟨le_rfl, zero_le_one⟩
  have h1_vec : twoBlockVec (1 : ℝ) (1 - 1) = twoBlockVec 1 0 := by norm_num
  have h0_vec : twoBlockVec (0 : ℝ) (1 - 0) = twoBlockVec 0 1 := by norm_num
  rw [h1_vec] at h1
  rw [h0_vec] at h0
  refine ⟨twoBlockVec 1 0, twoBlockVec 0 1, ?_, h1.2.2, h1.1, h1.2.1, h0.1, h0.2.1⟩
  intro heq
  have hcoord : (twoBlockVec 1 0 0) 0 = (twoBlockVec 0 1 0) 0 := by rw [heq]
  simp [twoBlockVec] at hcoord

/-- **Block-maximum contrast witness**: on the same tied instance `g = twoBlockVec 1 1`, `x = 0`
with `η > 0`, `twoBlockVec (-(2 * η)) (-(2 * η))` is the unique global minimizer of the
block-maximum regularized linear subproblem with optimal value `-(2 * η)`, whereas the
block-sum minimizer `twoBlockVec (-(η / 2)) (-(η / 2))` attains only `-(7 / 8 * η)` (strict
suboptimality gap `9 / 8 * η`). -/
theorem blockMaxWitness_suboptimality_gap {η : ℝ} (hη : 0 < η) :
    IsMinOn (regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0) Set.univ
      (twoBlockVec (-(2 * η)) (-(2 * η))) ∧
      (∀ y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)),
        IsMinOn (regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0)
          Set.univ y → y = twoBlockVec (-(2 * η)) (-(2 * η))) ∧
      regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-(2 * η)) (-(2 * η))) = -(2 * η) ∧
      regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-(η / 2)) (-(η / 2))) = -(7 / 8 * η) ∧
      regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
        (twoBlockVec (-(η / 2)) (-(η / 2))) -
        regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
          (twoBlockVec (-(2 * η)) (-(2 * η))) = 9 / 8 * η := by
  have hsum_dual : blockSumDualNorm twoBlockSeminorm (twoBlockVec 1 1) = 2 := by
    rw [blockSumDualNorm_def, Fin.sum_univ_two]
    simp [twoBlockSeminorm, twoBlockVec, dualNorm_normSeminorm, norm_toLp_finOne]
    norm_num
  have hopt_sub : twoBlockVec (-(2 * η)) (-(2 * η)) -
      (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) =
      twoBlockVec (-(2 * η)) (-(2 * η)) := sub_zero _
  have hhalf_sub : twoBlockVec (-(η / 2)) (-(η / 2)) -
      (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) =
      twoBlockVec (-(η / 2)) (-(η / 2)) := sub_zero _
  have hopt_norm :
      blockMaxSeminorm twoBlockSeminorm (twoBlockVec (-(2 * η)) (-(2 * η))) = 2 * η := by
    rw [blockMaxSeminorm_twoBlockVec, abs_neg (2 * η), max_self, abs_of_pos (by linarith)]
  have hhalf_norm :
      blockMaxSeminorm twoBlockSeminorm (twoBlockVec (-(η / 2)) (-(η / 2))) = η / 2 := by
    rw [blockMaxSeminorm_twoBlockVec, abs_neg (η / 2), max_self, abs_of_pos (by linarith)]
  have hopt_val : regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
      (twoBlockVec (-(2 * η)) (-(2 * η))) = -(2 * η) := by
    rw [regLinearObj_def, hopt_sub, inner_twoBlockVec, hopt_norm]
    have hne : η ≠ 0 := hη.ne'
    field_simp [hne]
    ring
  have hhalf_val : regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0
      (twoBlockVec (-(η / 2)) (-(η / 2))) = -(7 / 8 * η) := by
    rw [regLinearObj_def, hhalf_sub, inner_twoBlockVec, hhalf_norm]
    have hne : η ≠ 0 := hη.ne'
    field_simp [hne]
    ring
  have hmin : IsMinOn (regLinearObj (blockMaxSeminorm twoBlockSeminorm) η (twoBlockVec 1 1) 0)
      Set.univ (twoBlockVec (-(2 * η)) (-(2 * η))) := by
    rw [isMinOn_blockMax_regLinearObj_iff twoBlockSeminorm_isDefinite hη, hsum_dual]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hopt_sub, hopt_norm]
      ring
    · rw [PiLp.zero_apply, zero_sub]
      fin_cases i <;>
        simp [twoBlockSeminorm, twoBlockVec, dualNorm_normSeminorm, norm_toLp_finOne,
          PiLp.inner_apply] <;>
        ring
  refine ⟨hmin, fun y hy ↦ ?_, hopt_val, hhalf_val, ?_⟩
  · obtain ⟨hmax, hblock⟩ :=
      (isMinOn_blockMax_regLinearObj_iff twoBlockSeminorm_isDefinite hη (twoBlockVec 1 1) 0 y).mp hy
    rw [hsum_dual] at hmax hblock
    have hy0_eq : (y 0) 0 = -(2 * η) := by
      have hb0 := hblock 0
      rw [PiLp.zero_apply, zero_sub] at hb0
      have h0 : ⟪twoBlockVec 1 1 0, -y 0⟫_ℝ = -((y 0) 0) := by
        simp [twoBlockVec, PiLp.inner_apply]
      rw [h0] at hb0
      simp only [twoBlockSeminorm, twoBlockVec, dualNorm_normSeminorm, norm_toLp_finOne,
        Matrix.cons_val_zero, abs_one, mul_one] at hb0
      linarith
    have hy1_eq : (y 1) 0 = -(2 * η) := by
      have hb1 := hblock 1
      rw [PiLp.zero_apply, zero_sub] at hb1
      have h1 : ⟪twoBlockVec 1 1 1, -y 1⟫_ℝ = -((y 1) 0) := by
        simp [twoBlockVec, PiLp.inner_apply]
      rw [h1] at hb1
      simp only [twoBlockSeminorm, twoBlockVec, dualNorm_normSeminorm, norm_toLp_finOne,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_one, mul_one] at hb1
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoBlockVec, hy0_eq, hy1_eq]
  · rw [hhalf_val, hopt_val]
    ring

end TwoBlockWitness

end Optimization
