module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Brauer Ovals of Cassini, Ostrowski Localization, Singularity Distance, and Bauer–Fike Perturbation

For square matrices over normed fields and `RCLike` scalar fields (`ℝ` and `ℂ`), this module
develops eigenvalue localization refinements, condition-number calculus, exact rank-one distance to
singularity, and the Bauer–Fike eigenvalue perturbation theorem:

1. **Localization sets and convex radii**: `Matrix.gershgorinRowDisk`, `Matrix.brauerCassiniOval`,
   and `Matrix.ostrowskiRadius` built on `Matrix.offDiagRowSum` and `Matrix.offDiagColSum`, with
   pairwise and union inclusion in Gershgorin row disks.
2. **Brauer's ovals of Cassini**: eigenvalue localization to `A.brauerCassiniOval i j` (`i ≠ j`)
   under `[Nontrivial n]`, nonsingularity criterion, and a `2 × 2` separation witness.
3. **Ostrowski's convex row-column localization**: Hölder-weighted localization
   `‖μ - A i i‖ ≤ A.ostrowskiRadius α i` for `α ∈ Set.Icc 0 1`, endpoint Gershgorin corollaries at
   `α = 1` and `α = 0`, nonsingularity criterion, and a `2 × 2` separation witness at `α = 1 / 2`.
4. **Condition number calculus and Gastinel–Kahan–Eckart–Young singularity distance**: algebraic
   and unitary invariance of `Matrix.l2CondNumber`, Banach perturbation stability, and exact
   rank-at-most-one attainment of the distances `‖A⁻¹‖⁻¹` and `1 / A.l2CondNumber` to singularity.
5. **Bauer–Fike eigenvalue perturbation and condition amplification**: Euclidean `ℓ₂` Bauer–Fike
   bounds over `[RCLike 𝕜]`, `ℓ_∞` Bauer–Fike bounds via `Matrix.linftyCondNumber` over complete
   normed fields, and `2 × 2` real condition-amplification witnesses growing as `t * ‖E‖`.

## Main declarations

- `Matrix.gershgorinRowDisk`, `Matrix.brauerCassiniOval`, `Matrix.ostrowskiRadius`,
  `Matrix.l2CondNumber`, `Matrix.linftyCondNumber`.
- `Matrix.exists_mem_brauerCassiniOval_of_mulVec_eq_smul`,
  `Matrix.det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul`,
  `Matrix.brauer_strict_separation_twoByTwo`.
- `Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul`,
  `Matrix.det_ne_zero_of_ostrowskiRadius_lt_norm_diag`,
  `Matrix.ostrowski_strict_separation_twoByTwo`.
- `Matrix.l2CondNumber_unitary_mul_mul`, `Matrix.isUnit_add_and_l2_opNorm_inv_le`,
  `Matrix.inv_l2_opNorm_inv_le_of_det_add_eq_zero`,
  `Matrix.exists_rank_le_one_det_add_eq_zero_and_l2_opNorm_eq`.
- `Matrix.exists_norm_sub_le_l2CondNumber_mul_of_mulVec_eq_smul`,
  `Matrix.exists_norm_sub_le_linftyCondNumber_mul_of_mulVec_eq_smul`,
  `Matrix.bauerFike_cond_amplification_negShear_twoByTwo`,
  `Matrix.bauerFike_cond_amplification_posShear_twoByTwo`.
-/

public section

namespace Matrix

/-! ### Gershgorin row disks, Brauer ovals of Cassini, and Ostrowski radii -/

section GershgorinAndBrauerSets
variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]

/-- The `i`-th closed Gershgorin row disk `{z : K | ‖z - A i i‖ ≤ A.offDiagRowSum i}` of `A`. -/
def gershgorinRowDisk (A : Matrix n n K) (i : n) : Set K :=
  {z : K | ‖z - A i i‖ ≤ A.offDiagRowSum i}

/-- Definitional expansion of `Matrix.gershgorinRowDisk`. -/
theorem gershgorinRowDisk_def (A : Matrix n n K) (i : n) :
    A.gershgorinRowDisk i = {z : K | ‖z - A i i‖ ≤ A.offDiagRowSum i} := by rfl

/-- Membership characterization for `Matrix.gershgorinRowDisk`. -/
@[simp, grind =] theorem mem_gershgorinRowDisk_iff {A : Matrix n n K} {i : n} {z : K} :
    z ∈ A.gershgorinRowDisk i ↔ ‖z - A i i‖ ≤ A.offDiagRowSum i := by rfl

/-- Each Gershgorin row disk agrees with `Metric.closedBall (A i i) (A.offDiagRowSum i)`. -/
theorem gershgorinRowDisk_eq_closedBall (A : Matrix n n K) (i : n) :
    A.gershgorinRowDisk i = Metric.closedBall (A i i) (A.offDiagRowSum i) := by
  ext z; simp [Metric.mem_closedBall, dist_eq_norm]

/-- The diagonal entry `A i i` belongs to `A.gershgorinRowDisk i`. -/
theorem diag_mem_gershgorinRowDisk (A : Matrix n n K) (i : n) : A i i ∈ A.gershgorinRowDisk i := by
  rw [mem_gershgorinRowDisk_iff, sub_self, norm_zero]; exact A.offDiagRowSum_nonneg i

/-- For a diagonal matrix `diagonal d`, the `i`-th Gershgorin row disk collapses to `{d i}`. -/
@[simp, grind =] theorem gershgorinRowDisk_diagonal {G : Type*} [NormedAddCommGroup G]
    (d : n → G) (i : n) : (diagonal d).gershgorinRowDisk i = {d i} := by ext z; simp [sub_eq_zero]

/-- The `(i, j)` Brauer oval `{z : K | ‖z - A i i‖ * ‖z - A j j‖ ≤ A.offDiagRowSum i *
A.offDiagRowSum j}` of `A`. -/
def brauerCassiniOval (A : Matrix n n K) (i j : n) : Set K :=
  {z : K | ‖z - A i i‖ * ‖z - A j j‖ ≤ A.offDiagRowSum i * A.offDiagRowSum j}

/-- Definitional expansion of `Matrix.brauerCassiniOval`. -/
theorem brauerCassiniOval_def (A : Matrix n n K) (i j : n) :
    A.brauerCassiniOval i j =
      {z : K | ‖z - A i i‖ * ‖z - A j j‖ ≤ A.offDiagRowSum i * A.offDiagRowSum j} := by rfl

/-- Membership characterization for `Matrix.brauerCassiniOval`. -/
@[simp, grind =] theorem mem_brauerCassiniOval_iff {A : Matrix n n K} {i j : n} {z : K} :
    z ∈ A.brauerCassiniOval i j ↔
      ‖z - A i i‖ * ‖z - A j j‖ ≤ A.offDiagRowSum i * A.offDiagRowSum j := by rfl

/-- Symmetry of Brauer ovals of Cassini in `(i, j)`. -/
theorem brauerCassiniOval_comm (A : Matrix n n K) (i j : n) :
    A.brauerCassiniOval i j = A.brauerCassiniOval j i := by ext z; simp [mul_comm]

/-- A diagonal Brauer oval `A.brauerCassiniOval i i` coincides with `A.gershgorinRowDisk i`. -/
@[simp, grind =] theorem brauerCassiniOval_self (A : Matrix n n K) (i : n) :
    A.brauerCassiniOval i i = A.gershgorinRowDisk i := by
  ext z; rw [mem_brauerCassiniOval_iff, mem_gershgorinRowDisk_iff]
  exact (mul_self_le_mul_self_iff (norm_nonneg (z - A i i)) (A.offDiagRowSum_nonneg i)).symm

/-- The left focus `A i i` belongs to `A.brauerCassiniOval i j`. -/
theorem diag_mem_brauerCassiniOval_left (A : Matrix n n K) (i j : n) :
    A i i ∈ A.brauerCassiniOval i j := by
  rw [mem_brauerCassiniOval_iff, sub_self, norm_zero, zero_mul]
  exact mul_nonneg (A.offDiagRowSum_nonneg i) (A.offDiagRowSum_nonneg j)

/-- The right focus `A j j` belongs to `A.brauerCassiniOval i j`. -/
theorem diag_mem_brauerCassiniOval_right (A : Matrix n n K) (i j : n) :
    A j j ∈ A.brauerCassiniOval i j := by
  rw [brauerCassiniOval_comm]; exact A.diag_mem_brauerCassiniOval_left j i

/-- **Pairwise refinement of Gershgorin disks by Brauer ovals**: every Brauer oval
`A.brauerCassiniOval i j` lies inside `A.gershgorinRowDisk i ∪ A.gershgorinRowDisk j`. -/
theorem brauerCassiniOval_subset_gershgorinRowDisk_union (A : Matrix n n K) (i j : n) :
    A.brauerCassiniOval i j ⊆ A.gershgorinRowDisk i ∪ A.gershgorinRowDisk j := by
  intro z hz; by_contra hnot
  rw [Set.mem_union, not_or, mem_gershgorinRowDisk_iff, mem_gershgorinRowDisk_iff, not_le,
    not_le] at hnot
  exact hz.not_gt (mul_lt_mul'' hnot.1 hnot.2 (A.offDiagRowSum_nonneg i)
    (A.offDiagRowSum_nonneg j))

/-- **Refinement of Gershgorin's union by Brauer's ovals of Cassini**: the union of
`A.brauerCassiniOval i j` over all distinct indices `i ≠ j` lies inside
`⋃ i : n, A.gershgorinRowDisk i`. -/
theorem iUnion_brauerCassiniOval_subset_iUnion_gershgorinRowDisk (A : Matrix n n K) :
    (⋃ (i : n) (j : n) (_ : i ≠ j), A.brauerCassiniOval i j) ⊆ ⋃ i : n, A.gershgorinRowDisk i :=
  Set.iUnion₂_subset fun i j ↦ Set.iUnion_subset fun _ _ hz ↦
    (A.brauerCassiniOval_subset_gershgorinRowDisk_union i j hz).elim
      (fun hi ↦ Set.mem_iUnion.mpr ⟨i, hi⟩) fun hj ↦ Set.mem_iUnion.mpr ⟨j, hj⟩

end GershgorinAndBrauerSets

section OstrowskiRadius
variable {n K : Type*} [Fintype n] [DecidableEq n]

section Norm
variable [Norm K]

/-- The `i`-th Ostrowski convex row-column radius
`(A.offDiagRowSum i) ^ α * (A.offDiagColSum i) ^ (1 - α)` of `A : Matrix n n K`. -/
noncomputable def ostrowskiRadius (A : Matrix n n K) (α : ℝ) (i : n) : ℝ :=
  (A.offDiagRowSum i) ^ α * (A.offDiagColSum i) ^ (1 - α)

/-- Definitional expansion of `Matrix.ostrowskiRadius`. -/
theorem ostrowskiRadius_def (A : Matrix n n K) (α : ℝ) (i : n) :
    A.ostrowskiRadius α i = (A.offDiagRowSum i) ^ α * (A.offDiagColSum i) ^ (1 - α) := by rfl

/-- At `α = 1`, the `i`-th Ostrowski radius equals `A.offDiagRowSum i`. -/
@[simp, grind =] theorem ostrowskiRadius_one (A : Matrix n n K) (i : n) :
    A.ostrowskiRadius 1 i = A.offDiagRowSum i := by simp [ostrowskiRadius_def]

/-- At `α = 0`, the `i`-th Ostrowski radius equals `A.offDiagColSum i`. -/
@[simp, grind =] theorem ostrowskiRadius_zero (A : Matrix n n K) (i : n) :
    A.ostrowskiRadius 0 i = A.offDiagColSum i := by simp [ostrowskiRadius_def]

/-- Transposing complements the Ostrowski exponent: `Aᵀ.ostrowskiRadius α i =
A.ostrowskiRadius (1 - α) i`. -/
@[simp, grind =] theorem ostrowskiRadius_transpose (A : Matrix n n K) (α : ℝ) (i : n) :
    Aᵀ.ostrowskiRadius α i = A.ostrowskiRadius (1 - α) i := by simp [ostrowskiRadius_def, mul_comm]

end Norm

section SeminormedAddCommGroup
variable [SeminormedAddCommGroup K]

/-- Every Ostrowski radius over a seminormed additive group is nonnegative. -/
theorem ostrowskiRadius_nonneg (A : Matrix n n K) (α : ℝ) (i : n) : 0 ≤ A.ostrowskiRadius α i :=
  mul_nonneg (Real.rpow_nonneg (A.offDiagRowSum_nonneg i) α)
    (Real.rpow_nonneg (A.offDiagColSum_nonneg i) (1 - α))

end SeminormedAddCommGroup
end OstrowskiRadius

/-! ### Brauer's ovals of Cassini and Ostrowski's convex localization -/

section BrauerAndOstrowskiLocalization
variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

private lemma norm_sub_diag_mul_le_sum_of_mulVec_eq_smul {A : Matrix n n K} {x : n → K} {μ : K}
    (hAx : A *ᵥ x = μ • x) (i : n) :
    ‖μ - A i i‖ * ‖x i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ := by
  have hrow : (μ - A i i) * x i = ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    have hi : ∑ j : n, A i j * x j = μ * x i := congr_fun hAx i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)] at hi
    linear_combination hi.symm
  calc
    ‖μ - A i i‖ * ‖x i‖ = ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ := by rw [← norm_mul, hrow]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * x j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ := by simp_rw [norm_mul]

private lemma sum_sum_erase_norm_mul (A : Matrix n n K) (w : n → ℝ) :
    (∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) =
      ∑ j : n, A.offDiagColSum j * w j := by
  have hite : ∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) =
      ∑ j : n, if j = i then 0 else ‖A i j‖ * w j := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if j = i then (0 : ℝ) else ‖A i j‖ * w j) (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  simp_rw [hite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [offDiagColSum_def, Finset.sum_mul,
    ← Finset.add_sum_erase Finset.univ
      (fun i ↦ if j = i then (0 : ℝ) else ‖A i j‖ * w j) (Finset.mem_univ j)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]

/-- **Brauer's ovals of Cassini localization (`mulVec` form)**: over a normed field, when
`[Nontrivial n]`, every eigenvalue `μ` of `A : Matrix n n K` (`A *ᵥ x = μ • x`, `x ≠ 0`) lies in
`A.brauerCassiniOval i j` for some distinct indices `i ≠ j`. -/
theorem exists_mem_brauerCassiniOval_of_mulVec_eq_smul [Nontrivial n] {A : Matrix n n K}
    {x : n → K} {μ : K} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i j : n, i ≠ j ∧ μ ∈ A.brauerCassiniOval i j := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
  obtain ⟨i, -, hi_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖x k‖)
  have hxi_pos : 0 < ‖x i‖ := (norm_pos_iff.mpr hk₀).trans_le
    (hi_sup ▸ Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_univ k₀))
  obtain ⟨k₁, hk₁⟩ := exists_ne i
  obtain ⟨j, hj_mem, hj_sup⟩ := Finset.exists_mem_eq_sup'
    ⟨k₁, Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ k₁⟩⟩ (fun k ↦ ‖x k‖)
  have hrow_i : ‖μ - A i i‖ * ‖x i‖ ≤ A.offDiagRowSum i * ‖x j‖ := by
    refine (norm_sub_diag_mul_le_sum_of_mulVec_eq_smul hAx i).trans ?_
    rw [offDiagRowSum_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (hj_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) hk) (norm_nonneg _)
  refine ⟨i, j, (Finset.mem_erase.mp hj_mem).1.symm, ?_⟩; rw [mem_brauerCassiniOval_iff]
  rcases eq_or_lt_of_le (norm_nonneg (x j)) with hxj0 | hxj_pos
  · rw [← hxj0, mul_zero] at hrow_i
    rw [le_antisymm (nonpos_of_mul_nonpos_left hrow_i hxi_pos) (norm_nonneg _), zero_mul]
    exact mul_nonneg (A.offDiagRowSum_nonneg i) (A.offDiagRowSum_nonneg j)
  · have hrow_j : ‖μ - A j j‖ * ‖x j‖ ≤ A.offDiagRowSum j * ‖x i‖ := by
      refine (norm_sub_diag_mul_le_sum_of_mulVec_eq_smul hAx j).trans ?_
      rw [offDiagRowSum_def, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (hi_sup ▸ Finset.le_sup' (fun l ↦ ‖x l‖) (Finset.mem_univ k)) (norm_nonneg _)
    have hprod := mul_le_mul hrow_i hrow_j (mul_nonneg (norm_nonneg _) hxj_pos.le)
      (mul_nonneg (A.offDiagRowSum_nonneg i) hxj_pos.le)
    have hrearr : (‖μ - A i i‖ * ‖μ - A j j‖) * (‖x i‖ * ‖x j‖) ≤
        (A.offDiagRowSum i * A.offDiagRowSum j) * (‖x i‖ * ‖x j‖) := by linarith
    exact le_of_mul_le_mul_right hrearr (mul_pos hxi_pos hxj_pos)

/-- **Brauer's ovals of Cassini localization (`HasEigenvalue` form)**: when `[Nontrivial n]`, every
eigenvalue `μ` of `Matrix.toLin' A` belongs to `A.brauerCassiniOval i j` for some `i ≠ j`. -/
theorem exists_mem_brauerCassiniOval_of_hasEigenvalue [Nontrivial n] {A : Matrix n n K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i j : n, i ≠ j ∧ μ ∈ A.brauerCassiniOval i j :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_mem_brauerCassiniOval_of_mulVec_eq_smul (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- Cardinality form (`2 ≤ Fintype.card n`) of Brauer's eigenvalue localization (`mulVec` form). -/
theorem exists_mem_brauerCassiniOval_of_card_ge_two (hcard : 2 ≤ Fintype.card n) {A : Matrix n n K}
    {x : n → K} {μ : K} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i j : n, i ≠ j ∧ μ ∈ A.brauerCassiniOval i j :=
  have := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exists_mem_brauerCassiniOval_of_mulVec_eq_smul hAx hx

/-- Cardinality form (`2 ≤ Fintype.card n`) of Brauer's localization (`HasEigenvalue` form). -/
theorem exists_mem_brauerCassiniOval_of_hasEigenvalue_of_card_ge_two (hcard : 2 ≤ Fintype.card n)
    {A : Matrix n n K} {μ : K} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i j : n, i ≠ j ∧ μ ∈ A.brauerCassiniOval i j :=
  have := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exists_mem_brauerCassiniOval_of_hasEigenvalue hμ

/-- **Brauer's nonsingularity criterion (determinant form)**: when `[Nontrivial n]`, if
`A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖` for all `i ≠ j`, then `A.det ≠ 0`. -/
theorem det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul [Nontrivial n] {A : Matrix n n K}
    (hA : ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) :
    A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨x, hx_ne, hx0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i, j, hij, hmem⟩ := exists_mem_brauerCassiniOval_of_mulVec_eq_smul
    (μ := 0) (by rw [zero_smul, hx0]) hx_ne
  rw [mem_brauerCassiniOval_iff, zero_sub, zero_sub, norm_neg, norm_neg] at hmem
  exact (hA i j hij).not_ge hmem

/-- **Brauer's nonsingularity criterion (unit form)**: when `[Nontrivial n]`, if
`A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖` for all `i ≠ j`, then `IsUnit A`. -/
theorem isUnit_of_offDiagRowSum_mul_lt_norm_diag_mul [Nontrivial n] {A : Matrix n n K}
    (hA : ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) :
    IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr (det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul hA).isUnit

/-- Cardinality form (`2 ≤ Fintype.card n`) of Brauer's determinant criterion. -/
theorem det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul_of_card_ge_two
    (hcard : 2 ≤ Fintype.card n) {A : Matrix n n K}
    (hA : ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) :
    A.det ≠ 0 :=
  have := Fintype.one_lt_card_iff_nontrivial.mp hcard
  det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul hA

/-- Cardinality form (`2 ≤ Fintype.card n`) of Brauer's unit criterion. -/
theorem isUnit_of_offDiagRowSum_mul_lt_norm_diag_mul_of_card_ge_two (hcard : 2 ≤ Fintype.card n)
    {A : Matrix n n K}
    (hA : ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) :
    IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr
    (det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul_of_card_ge_two hcard hA).isUnit

/-- **Ostrowski's convex row-column localization (`mulVec` form)**: over a normed field, for
`α ∈ Set.Icc (0 : ℝ) 1` and any eigenvalue `μ` of `A : Matrix n n K` (`A *ᵥ x = μ • x`, `x ≠ 0`),
there exists `i : n` such that `‖μ - A i i‖ ≤ A.ostrowskiRadius α i`. -/
theorem exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul {A : Matrix n n K} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : n → K} {μ : K} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - A i i‖ ≤ A.ostrowskiRadius α i := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx; let : Nonempty n := ⟨i₀⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · obtain ⟨i, -, hi_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖x k‖)
    have hxi_pos : 0 < ‖x i‖ := (norm_pos_iff.mpr hi₀).trans_le
      (hi_sup ▸ Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_univ i₀))
    have hrow : ‖μ - A i i‖ * ‖x i‖ ≤ A.offDiagRowSum i * ‖x i‖ := by
      refine (norm_sub_diag_mul_le_sum_of_mulVec_eq_smul hAx i).trans ?_
      rw [offDiagRowSum_def, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hi_sup ▸ Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_univ j)) (norm_nonneg _)
    exact ⟨i, by simpa using le_of_mul_le_mul_right hrow hxi_pos⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · by_contra! hgt
    have hsum_lt : ∑ i : n, A.offDiagColSum i * ‖x i‖ <
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ := by
      refine (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩).trans_le
        (Finset.sum_le_sum fun i _ ↦ norm_sub_diag_mul_le_sum_of_mulVec_eq_smul hAx i)
      · exact mul_le_mul_of_nonneg_right (by simpa using (hgt i).le) (norm_nonneg _)
      · exact mul_lt_mul_of_pos_right (by simpa using hgt i₀) (norm_pos_iff.mpr hi₀)
    rw [sum_sum_erase_norm_mul] at hsum_lt; exact lt_irrefl _ hsum_lt
  · by_contra! hgt
    let q : ℝ := (1 - α)⁻¹
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hq_pos : 0 < q := inv_pos.mpr h1α_pos
    have hq_ge : 1 ≤ q := (one_le_inv₀ h1α_pos).mpr (by linarith)
    have hq_inv : q⁻¹ = 1 - α := inv_inv (1 - α)
    have h1q_inv : 1 - q⁻¹ = α := by rw [hq_inv]; ring
    have h1α_q : (1 - α) * q = 1 := mul_inv_cancel₀ h1α_pos.ne'
    have hstep : ∀ i : n, x i ≠ 0 →
        A.offDiagColSum i * ‖x i‖ ^ q < ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ q := by
      intro i hxi
      have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr hxi
      have hμ_pos : 0 < ‖μ - A i i‖ := (A.ostrowskiRadius_nonneg α i).trans_lt (hgt i)
      have hhold : ‖μ - A i i‖ * ‖x i‖ ≤ (A.offDiagRowSum i) ^ α *
          (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ q) ^ (1 - α) := by
        refine (norm_sub_diag_mul_le_sum_of_mulVec_eq_smul hAx i).trans ?_
        have hh := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ.erase i) hq_ge
          (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        rwa [← offDiagRowSum_def, h1q_inv, hq_inv] at hh
      have hR_pos : 0 < (A.offDiagRowSum i) ^ α := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) (Real.rpow_nonneg (A.offDiagRowSum_nonneg i) _),
          zero_mul] at hhold
        exact (mul_pos hμ_pos hxi_pos).not_ge hhold
      have hmul_lt : (A.offDiagRowSum i) ^ α * ((A.offDiagColSum i) ^ (1 - α) * ‖x i‖) <
          (A.offDiagRowSum i) ^ α *
            (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ q) ^ (1 - α) :=
        calc
          (A.offDiagRowSum i) ^ α * ((A.offDiagColSum i) ^ (1 - α) * ‖x i‖) =
              A.ostrowskiRadius α i * ‖x i‖ := by rw [ostrowskiRadius_def, mul_assoc]
          _ < ‖μ - A i i‖ * ‖x i‖ := mul_lt_mul_of_pos_right (hgt i) hxi_pos
          _ ≤ _ := hhold
      have hS_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ q :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hpow := Real.rpow_lt_rpow
        (mul_nonneg (Real.rpow_nonneg (A.offDiagColSum_nonneg i) _) hxi_pos.le)
        (lt_of_mul_lt_mul_left hmul_lt hR_pos.le) hq_pos
      rwa [Real.mul_rpow (Real.rpow_nonneg (A.offDiagColSum_nonneg i) _) hxi_pos.le,
        ← Real.rpow_mul (A.offDiagColSum_nonneg i), ← Real.rpow_mul hS_nonneg, h1α_q,
        Real.rpow_one, Real.rpow_one] at hpow
    have hle_all : ∀ i : n, A.offDiagColSum i * ‖x i‖ ^ q ≤
        ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ q := fun i ↦ by
      by_cases hxi : x i = 0
      · rw [hxi, norm_zero, Real.zero_rpow hq_pos.ne', mul_zero]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      · exact (hstep i hxi).le
    have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨i₀, Finset.mem_univ i₀, hstep i₀ hi₀⟩
    rw [sum_sum_erase_norm_mul] at hsum_lt; exact lt_irrefl _ hsum_lt

/-- **Ostrowski's convex row-column localization (`HasEigenvalue` form)**: for
`α ∈ Set.Icc (0 : ℝ) 1`, every eigenvalue `μ` of `Matrix.toLin' A` satisfies
`‖μ - A i i‖ ≤ A.ostrowskiRadius α i` for some `i : n`. -/
theorem exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue {A : Matrix n n K} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {μ : K} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : n, ‖μ - A i i‖ ≤ A.ostrowskiRadius α i :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul hα
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- Row Gershgorin specialization (`α = 1`) of Ostrowski localization (`mulVec` form). -/
theorem exists_mem_gershgorinRowDisk_of_mulVec_eq_smul {A : Matrix n n K} {x : n → K} {μ : K}
    (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) : ∃ i : n, μ ∈ A.gershgorinRowDisk i := by
  simpa using exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul
    (α := 1) ⟨zero_le_one, le_rfl⟩ hAx hx

/-- Row Gershgorin specialization (`α = 1`) of Ostrowski localization (`HasEigenvalue` form). -/
theorem exists_mem_gershgorinRowDisk_of_hasEigenvalue {A : Matrix n n K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : ∃ i : n, μ ∈ A.gershgorinRowDisk i := by
  simpa using exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue
    (α := 1) ⟨zero_le_one, le_rfl⟩ hμ

/-- Column Gershgorin specialization (`α = 0`) of Ostrowski localization (`mulVec` form). -/
theorem exists_norm_sub_diag_le_offDiagColSum_of_mulVec_eq_smul {A : Matrix n n K} {x : n → K}
    {μ : K} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) : ∃ i : n, ‖μ - A i i‖ ≤ A.offDiagColSum i := by
  simpa using exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul
    (α := 0) ⟨le_rfl, zero_le_one⟩ hAx hx

/-- Column Gershgorin specialization (`α = 0`) of Ostrowski localization (`HasEigenvalue` form). -/
theorem exists_norm_sub_diag_le_offDiagColSum_of_hasEigenvalue {A : Matrix n n K} {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : n, ‖μ - A i i‖ ≤ A.offDiagColSum i := by
  simpa using exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue
    (α := 0) ⟨le_rfl, zero_le_one⟩ hμ

/-- **Ostrowski's nonsingularity criterion (determinant form)**: if `α ∈ Set.Icc (0 : ℝ) 1` and
`A.ostrowskiRadius α i < ‖A i i‖` for every `i : n`, then `A.det ≠ 0`. -/
theorem det_ne_zero_of_ostrowskiRadius_lt_norm_diag {A : Matrix n n K} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hA : ∀ i : n, A.ostrowskiRadius α i < ‖A i i‖) :
    A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨x, hx_ne, hx0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i, hi⟩ := exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul hα
    (μ := 0) (by rw [zero_smul, hx0]) hx_ne
  rw [zero_sub, norm_neg] at hi; exact (hA i).not_ge hi

/-- **Ostrowski's nonsingularity criterion (unit form)**: if `α ∈ Set.Icc (0 : ℝ) 1` and
`A.ostrowskiRadius α i < ‖A i i‖` for every `i : n`, then `IsUnit A`. -/
theorem isUnit_of_ostrowskiRadius_lt_norm_diag {A : Matrix n n K} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hA : ∀ i : n, A.ostrowskiRadius α i < ‖A i i‖) :
    IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr (det_ne_zero_of_ostrowskiRadius_lt_norm_diag hα hA).isUnit

end BrauerAndOstrowskiLocalization

/-! ### `2 × 2` separation witnesses for Brauer and Ostrowski nonsingularity -/

section BrauerAndOstrowskiWitnesses
variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Strict `2 × 2` Brauer separation over Gershgorin**: over `[RCLike 𝕜]`,
`A = Matrix.of ![![1, 2], ![1 / 4, 1]]` contains `0` in `A.gershgorinRowDisk 0` and fails row and
column diagonal dominance, yet satisfies Brauer's strict inequality and is invertible. -/
theorem brauer_strict_separation_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 2], ![1 / 4, 1]]
    (0 : 𝕜) ∈ A.gershgorinRowDisk 0 ∧ ¬ A.IsRowDiagDominant ∧ ¬ A.IsColDiagDominant ∧
      (∀ i j : Fin 2, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) ∧
      A.det ≠ 0 ∧ IsUnit A := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 2], ![1 / 4, 1]]
  have hR0 : A.offDiagRowSum 0 = 2 := by simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hR1 : A.offDiagRowSum 1 = 1 / 4 := by simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hC1 : A.offDiagColSum 1 = 2 := by simp [A, offDiagColSum_def, Fin.sum_univ_two]
  have h0_mem : (0 : 𝕜) ∈ A.gershgorinRowDisk 0 := by rw [mem_gershgorinRowDisk_iff, hR0]; simp [A]
  have hnot_row : ¬ A.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0; rw [hR0] at h0; simp [A] at h0
  have hnot_col : ¬ A.IsColDiagDominant := fun h ↦ by
    have h1 := h 1; rw [hC1] at h1; simp [A] at h1
  have hbrauer : ∀ i j : Fin 2, i ≠ j →
      A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change A.offDiagRowSum 0 * A.offDiagRowSum 1 < ‖A 0 0‖ * ‖A 1 1‖
      rw [hR0, hR1]; simp [A]; norm_num
    · change A.offDiagRowSum 1 * A.offDiagRowSum 0 < ‖A 1 1‖ * ‖A 0 0‖
      rw [hR1, hR0]; simp [A]; norm_num
    · exact False.elim (hij rfl)
  exact ⟨h0_mem, hnot_row, hnot_col, hbrauer,
    det_ne_zero_of_offDiagRowSum_mul_lt_norm_diag_mul hbrauer,
    isUnit_of_offDiagRowSum_mul_lt_norm_diag_mul hbrauer⟩

/-- **Strict `2 × 2` Ostrowski separation over row and column diagonal dominance**: over
`[RCLike 𝕜]`, `A = Matrix.of ![![3, 4], ![1, 3]]` fails row and column diagonal dominance, yet
satisfies `A.ostrowskiRadius (1 / 2) i < ‖A i i‖` for every `i : Fin 2` and is invertible. -/
theorem ostrowski_strict_separation_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(3 : 𝕜), 4], ![1, 3]]
    ¬ A.IsRowDiagDominant ∧ ¬ A.IsColDiagDominant ∧
      (∀ i : Fin 2, A.ostrowskiRadius (1 / 2) i < ‖A i i‖) ∧ A.det ≠ 0 ∧ IsUnit A := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(3 : 𝕜), 4], ![1, 3]]
  have hR0 : A.offDiagRowSum 0 = 4 := by simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hR1 : A.offDiagRowSum 1 = 1 := by simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hC0 : A.offDiagColSum 0 = 1 := by simp [A, offDiagColSum_def, Fin.sum_univ_two]
  have hC1 : A.offDiagColSum 1 = 4 := by simp [A, offDiagColSum_def, Fin.sum_univ_two]
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hnot_row : ¬ A.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0; rw [hR0] at h0; simp [A] at h0; norm_num at h0
  have hnot_col : ¬ A.IsColDiagDominant := fun h ↦ by
    have h1 := h 1; rw [hC1] at h1; simp [A] at h1; norm_num at h1
  have host : ∀ i : Fin 2, A.ostrowskiRadius (1 / 2) i < ‖A i i‖ := fun i ↦ by
    fin_cases i
    · change A.ostrowskiRadius (1 / 2) 0 < ‖A 0 0‖
      rw [ostrowskiRadius_def, hR0, hC0, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.one_rpow,
        mul_one, h4half]; simp [A]; norm_num
    · change A.ostrowskiRadius (1 / 2) 1 < ‖A 1 1‖
      rw [ostrowskiRadius_def, hR1, hC1, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.one_rpow,
        one_mul, h4half]; simp [A]; norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  exact ⟨hnot_row, hnot_col, host, det_ne_zero_of_ostrowskiRadius_lt_norm_diag hα host,
    isUnit_of_ostrowskiRadius_lt_norm_diag hα host⟩

end BrauerAndOstrowskiWitnesses

/-! ### Shared algebraic helpers for Banach perturbation and Bauer–Fike -/

section AlgebraicPerturbationHelpers

private lemma isUnit_add_and_inv_eq_sub {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {A E : Matrix n n K} (hA : IsUnit A) (hu1 : IsUnit (1 - -(A⁻¹ * E))) :
    IsUnit (A + E) ∧ (A + E)⁻¹ = A⁻¹ - A⁻¹ * E * (A + E)⁻¹ := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hfac : A * (1 - -(A⁻¹ * E)) = A + E := by
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv A hdetA, Matrix.one_mul]
  have hunit : IsUnit (A + E) := hfac ▸ hA.mul hu1
  have hdetAE : IsUnit (A + E).det := (A + E).isUnit_iff_isUnit_det.mp hunit
  have h1 : A⁻¹ * (A + E) * (A + E)⁻¹ = A⁻¹ := by
    rw [Matrix.mul_assoc, mul_nonsing_inv (A + E) hdetAE, Matrix.mul_one]
  have h2 : A⁻¹ * (A + E) * (A + E)⁻¹ = (A + E)⁻¹ + A⁻¹ * E * (A + E)⁻¹ := by
    rw [Matrix.mul_add, nonsing_inv_mul A hdetA, Matrix.add_mul, Matrix.one_mul]
  exact ⟨hunit, eq_sub_of_add_eq (h2.symm.trans h1)⟩

private lemma not_isUnit_one_sub_diagonal_inv_mul {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A V E : Matrix n n K} {d : n → K} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹)
    {x : n → K} {μ : K} (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0)
    (hne : ∀ i : n, μ - d i ≠ 0) :
    ¬ IsUnit (1 - diagonal (fun i ↦ (μ - d i)⁻¹) * (V⁻¹ * E * V)) := by
  let D : Matrix n n K := diagonal fun i ↦ μ - d i
  let Dinv : Matrix n n K := diagonal fun i ↦ (μ - d i)⁻¹
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal, show (fun i : n ↦ (μ - d i)⁻¹ * (μ - d i)) = 1 from
      funext fun i ↦ inv_mul_cancel₀ (hne i)]; rfl
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  let y : n → K := V⁻¹ *ᵥ x
  have hVy : V *ᵥ y = x := by rw [mulVec_mulVec, mul_nonsing_inv V hdetV, one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [← hVy, hy0, mulVec_zero])
  have hDy : D *ᵥ y = (V⁻¹ * E * V) *ᵥ y := by
    have hsim : V⁻¹ * (A + E) * V = diagonal d + V⁻¹ * E * V := by
      rw [hA, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        nonsing_inv_mul V hdetV, Matrix.one_mul, Matrix.mul_assoc _ V⁻¹ V,
        nonsing_inv_mul V hdetV, Matrix.mul_one]
    have hμy : μ • y = (diagonal d + V⁻¹ * E * V) *ᵥ y := by
      calc
        μ • y = V⁻¹ *ᵥ ((A + E) *ᵥ (V *ᵥ y)) := by rw [hVy, hEx, mulVec_smul]
        _ = (diagonal d + V⁻¹ * E * V) *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, hsim]
    ext i; have hi := congr_fun hμy i
    simp only [D, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, add_mulVec, Pi.add_apply] at hi ⊢
    linear_combination hi
  have hker : (1 - Dinv * (V⁻¹ * E * V)) *ᵥ y = 0 := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hDy, mulVec_mulVec, hDinvD, one_mulVec,
      sub_self]
  exact fun hu ↦ hy_ne (mulVec_injective_iff_isUnit.mpr hu (hker.trans (mulVec_zero _).symm))

end AlgebraicPerturbationHelpers

/-! ### Euclidean `ℓ₂` condition number, Gastinel–Kahan distance, and `ℓ₂` Bauer–Fike -/

section L2Operator
open scoped Matrix.Norms.L2Operator InnerProductSpace

section GeneralRCLike
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Euclidean spectral condition number `‖A‖ * ‖A⁻¹‖` with respect to `L2Operator`. -/
noncomputable def l2CondNumber (A : Matrix n n 𝕜) : ℝ := ‖A‖ * ‖A⁻¹‖

/-- Definitional expansion of `Matrix.l2CondNumber`. -/
theorem l2CondNumber_def (A : Matrix n n 𝕜) : A.l2CondNumber = ‖A‖ * ‖A⁻¹‖ := by rfl

/-- The Euclidean spectral condition number of the zero matrix is `0`. -/
@[simp, grind =] theorem l2CondNumber_zero : (0 : Matrix n n 𝕜).l2CondNumber = 0 := by
  simp [l2CondNumber_def]

/-- Every singular matrix (`A.det = 0`) has `A.l2CondNumber = 0`. -/
theorem l2CondNumber_eq_zero_of_det_eq_zero {A : Matrix n n 𝕜} (hA : A.det = 0) :
    A.l2CondNumber = 0 := by
  rw [l2CondNumber_def, nonsing_inv_apply_not_isUnit A (by simp [hA]), norm_zero, mul_zero]

/-- The Euclidean condition number `A.l2CondNumber` is always nonnegative. -/
theorem l2CondNumber_nonneg (A : Matrix n n 𝕜) : 0 ≤ A.l2CondNumber :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A⁻¹)

/-- Inversion preserves `Matrix.l2CondNumber` unconditionally. -/
@[simp, grind =] theorem l2CondNumber_inv (A : Matrix n n 𝕜) :
    A⁻¹.l2CondNumber = A.l2CondNumber := by
  by_cases hA : IsUnit A
  · rw [l2CondNumber_def, l2CondNumber_def,
      Matrix.inv_eq_right_inv (nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)), mul_comm]
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit A hnotA, l2CondNumber_zero,
      l2CondNumber_eq_zero_of_det_eq_zero hdet0]

/-- Scaling by any nonzero scalar `c : 𝕜` preserves `Matrix.l2CondNumber`. -/
theorem l2CondNumber_smul_of_ne_zero (A : Matrix n n 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    (c • A).l2CondNumber = A.l2CondNumber := by
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    by_cases hA : IsUnit A
    · exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
        mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_smul])
    · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
      have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
      have hnotcA : ¬ IsUnit (c • A).det := by rw [det_smul, hdet0, mul_zero]; exact not_isUnit_zero
      rw [nonsing_inv_apply_not_isUnit A hnotA, nonsing_inv_apply_not_isUnit (c • A) hnotcA,
        smul_zero]
  rw [l2CondNumber_def, l2CondNumber_def, hinv, norm_smul, norm_smul, norm_inv]
  calc
    ‖c‖ * ‖A‖ * (‖c‖⁻¹ * ‖A⁻¹‖) = (‖c‖ * ‖c‖⁻¹) * (‖A‖ * ‖A⁻¹‖) := by ring
    _ = ‖A‖ * ‖A⁻¹‖ := by rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Submultiplicativity of `Matrix.l2CondNumber` under matrix multiplication. -/
theorem l2CondNumber_mul_le (A B : Matrix n n 𝕜) :
    (A * B).l2CondNumber ≤ A.l2CondNumber * B.l2CondNumber := by
  rw [l2CondNumber_def, l2CondNumber_def, l2CondNumber_def, Matrix.mul_inv_rev]
  calc
    ‖A * B‖ * ‖B⁻¹ * A⁻¹‖ ≤ (‖A‖ * ‖B‖) * (‖B⁻¹‖ * ‖A⁻¹‖) :=
      mul_le_mul (norm_mul_le A B) (norm_mul_le B⁻¹ A⁻¹) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖A‖ * ‖A⁻¹‖ * (‖B‖ * ‖B⁻¹‖) := by ring

/-- Conjugate transposition preserves `Matrix.l2CondNumber`. -/
@[simp, grind =] theorem l2CondNumber_conjTranspose (A : Matrix n n 𝕜) :
    Aᴴ.l2CondNumber = A.l2CondNumber := by
  rw [l2CondNumber_def, l2CondNumber_def, ← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose,
    l2_opNorm_conjTranspose]

/-- Two-sided unitary invariance of `Matrix.l2CondNumber`: for `U₁, U₂ ∈ unitaryGroup n 𝕜`,
`(U₁ * A * U₂).l2CondNumber = A.l2CondNumber`. -/
theorem l2CondNumber_unitary_mul_mul (A : Matrix n n 𝕜) {U₁ U₂ : Matrix n n 𝕜}
    (hU₁ : U₁ ∈ unitaryGroup n 𝕜) (hU₂ : U₂ ∈ unitaryGroup n 𝕜) :
    (U₁ * A * U₂).l2CondNumber = A.l2CondNumber := by
  have hnorm : ∀ {V₁ V₂ : Matrix n n 𝕜}, V₁ ∈ unitaryGroup n 𝕜 → V₂ ∈ unitaryGroup n 𝕜 →
      ∀ M : Matrix n n 𝕜, ‖V₁ * M * V₂‖ = ‖M‖ := fun {V₁ V₂} hV₁ hV₂ M ↦ by
    change ‖((⟨V₁, hV₁⟩ : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜) * M *
      ((⟨V₂, hV₂⟩ : unitary (Matrix n n 𝕜)) : Matrix n n 𝕜)‖ = ‖M‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hinv : (U₁ * A * U₂)⁻¹ = star U₂ * A⁻¹ * star U₁ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hU₁),
      Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hU₂), Matrix.mul_assoc]
  rw [l2CondNumber_def, l2CondNumber_def, hnorm hU₁ hU₂ A, hinv,
    hnorm (Unitary.star_mem hU₂) (Unitary.star_mem hU₁) A⁻¹]

/-- On `[Nonempty n]`, the identity matrix has `l2CondNumber = 1`. -/
@[simp, grind =] theorem l2CondNumber_one [Nonempty n] : (1 : Matrix n n 𝕜).l2CondNumber = 1 := by
  have hone : ‖(1 : Matrix n n 𝕜)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  rw [l2CondNumber_def, inv_one, hone, mul_one]

/-- On a nonempty index type, every nonsingular matrix satisfies `1 ≤ A.l2CondNumber`. -/
theorem one_le_l2CondNumber [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    1 ≤ A.l2CondNumber := by
  have hone : ‖(1 : Matrix n n 𝕜)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  calc
    (1 : ℝ) = ‖(1 : Matrix n n 𝕜)‖ := hone.symm
    _ = ‖A * A⁻¹‖ := by rw [mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
    _ ≤ ‖A‖ * ‖A⁻¹‖ := norm_mul_le A A⁻¹

/-- On a nonempty index type, every `U ∈ unitaryGroup n 𝕜` satisfies `U.l2CondNumber = 1`. -/
theorem l2CondNumber_eq_one_of_mem_unitaryGroup [Nonempty n] {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) : U.l2CondNumber = 1 := by
  simpa using l2CondNumber_unitary_mul_mul (1 : Matrix n n 𝕜) hU (one_mem _)

/-- **Banach perturbation stability (`ℓ₂` operator norm)**: if `IsUnit A` and `‖A⁻¹‖ * ‖E‖ < 1`,
then `IsUnit (A + E)` and `‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖)`. -/
theorem isUnit_add_and_l2_opNorm_inv_le {A E : Matrix n n 𝕜} (hA : IsUnit A)
    (hAE : ‖A⁻¹‖ * ‖E‖ < 1) :
    IsUnit (A + E) ∧ ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
  have hnorm : ‖-(A⁻¹ * E)‖ < 1 := by rw [norm_neg]; exact (norm_mul_le A⁻¹ E).trans_lt hAE
  obtain ⟨hunit, hid⟩ := isUnit_add_and_inv_eq_sub hA (isUnit_one_sub_of_norm_lt_one hnorm)
  refine ⟨hunit, (le_div_iff₀ (sub_pos.mpr hAE)).mpr ?_⟩
  have htri : ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ + ‖A⁻¹‖ * ‖E‖ * ‖(A + E)⁻¹‖ :=
    calc
      ‖(A + E)⁻¹‖ = ‖A⁻¹ - A⁻¹ * E * (A + E)⁻¹‖ := congr_arg norm hid
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E * (A + E)⁻¹‖ := norm_sub_le _ _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E‖ * ‖(A + E)⁻¹‖ := add_le_add_right (norm_mul_le _ _) _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹‖ * ‖E‖ * ‖(A + E)⁻¹‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) _
  linarith

/-- **Gastinel–Kahan absolute singularity distance lower bound**: on `[Nonempty n]`, if `IsUnit A`
and `(A + E).det = 0`, then `‖A⁻¹‖⁻¹ ≤ ‖E‖`. -/
theorem inv_l2_opNorm_inv_le_of_det_add_eq_zero [Nonempty n] {A E : Matrix n n 𝕜} (hA : IsUnit A)
    (hdet : (A + E).det = 0) : ‖A⁻¹‖⁻¹ ≤ ‖E‖ := by
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := one_le_l2CondNumber hA
  have hAinv_pos : 0 < ‖A⁻¹‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹), mul_zero] at h1le; linarith
  by_contra! hlt
  have hprod_lt : ‖A⁻¹‖ * ‖E‖ < 1 :=
    (mul_lt_mul_of_pos_left hlt hAinv_pos).trans_eq (mul_inv_cancel₀ hAinv_pos.ne')
  exact (isUnit_iff_ne_zero.mp
    ((A + E).isUnit_iff_isUnit_det.mp (isUnit_add_and_l2_opNorm_inv_le hA hprod_lt).1)) hdet

/-- **Gastinel–Kahan relative singularity distance lower bound**: on `[Nonempty n]`, if `IsUnit A`
and `(A + E).det = 0`, then `1 / A.l2CondNumber ≤ ‖E‖ / ‖A‖`. -/
theorem one_div_l2CondNumber_le_div_of_det_add_eq_zero [Nonempty n] {A E : Matrix n n 𝕜}
    (hA : IsUnit A) (hdet : (A + E).det = 0) : 1 / A.l2CondNumber ≤ ‖E‖ / ‖A‖ := by
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := one_le_l2CondNumber hA
  have hA_pos : 0 < ‖A‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le; linarith
  have hdiv := div_le_div_of_nonneg_right (inv_l2_opNorm_inv_le_of_det_add_eq_zero hA hdet)
    hA_pos.le
  have hlhs : ‖A⁻¹‖⁻¹ / ‖A‖ = 1 / A.l2CondNumber := by rw [l2CondNumber_def]; field_simp
  rwa [← hlhs]

/-- **Gastinel–Kahan–Eckart–Young exact rank-one distance to singularity**: on `[Nonempty n]`,
every nonsingular `A : Matrix n n 𝕜` admits `E` with `E.rank ≤ 1`, `(A + E).det = 0`,
`‖E‖ = ‖A⁻¹‖⁻¹`, and `‖E‖ / ‖A‖ = 1 / A.l2CondNumber`. -/
theorem exists_rank_le_one_det_add_eq_zero_and_l2_opNorm_eq [Nonempty n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) :
    ∃ E : Matrix n n 𝕜, E.rank ≤ 1 ∧ (A + E).det = 0 ∧ ‖E‖ = ‖A⁻¹‖⁻¹ ∧
      ‖E‖ / ‖A‖ = 1 / A.l2CondNumber := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := one_le_l2CondNumber hA
  have hAinv_pos : 0 < ‖A⁻¹‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹), mul_zero] at h1le; linarith
  obtain ⟨u, hu_norm, -, hu_att⟩ := exists_unit_eigenvector_conjTranspose_mul_self A⁻¹
  let σ : ℝ := ‖A⁻¹‖⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr hAinv_pos
  let v : EuclideanSpace 𝕜 n := (σ : 𝕜) • A⁻¹.toEuclideanLin u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hσ_pos, hu_att, inv_mul_cancel₀ hAinv_pos.ne']
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
    rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
  let L : Matrix n (Fin 1) 𝕜 := Matrix.of fun i _ ↦ -(σ : 𝕜) * u.ofLp i
  let R : Matrix (Fin 1) n 𝕜 := Matrix.of fun _ j ↦ star (v.ofLp j)
  let E : Matrix n n 𝕜 := L * R
  have hE_rank : E.rank ≤ 1 := (E.rank_le_iff_exists_eq_mul 1).mpr ⟨L, R, rfl⟩
  have hE_apply : ∀ x : EuclideanSpace 𝕜 n,
      toEuclideanCLM (n := n) (𝕜 := 𝕜) E x = (-(σ : 𝕜) * ⟪v, x⟫_𝕜) • u := by
    intro x; apply WithLp.ofLp_injective 2; ext i
    simp only [ofLp_toEuclideanCLM, E, L, R, mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_unique, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, ← RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hE_le : ‖E‖ ≤ σ := by
    rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hσ_pos.le fun x ↦ ?_
    rw [hE_apply x, norm_smul, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_pos hσ_pos,
      hu_norm, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm v x).trans_eq (by rw [hv_norm, one_mul])) hσ_pos.le
  have hAEv : (A + E) *ᵥ v.ofLp = 0 := by
    have hAv : A *ᵥ v.ofLp = (σ : 𝕜) • u.ofLp := by
      change A *ᵥ ((σ : 𝕜) • (A⁻¹ *ᵥ u.ofLp)) = (σ : 𝕜) • u.ofLp
      rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
    have hEv : E *ᵥ v.ofLp = (-(σ : 𝕜)) • u.ofLp := by
      have hclm := congr_arg WithLp.ofLp (hE_apply v)
      rw [ofLp_toEuclideanCLM, inner_self_eq_norm_sq_to_K, hv_norm] at hclm; simpa using hclm
    rw [add_mulVec, hAv, hEv, ← add_smul, add_neg_cancel, zero_smul]
  have hdet0 : (A + E).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨v.ofLp, hv_ne, hAEv⟩
  have hE_eq : ‖E‖ = σ := le_antisymm hE_le (inv_l2_opNorm_inv_le_of_det_add_eq_zero hA hdet0)
  refine ⟨E, hE_rank, hdet0, hE_eq, ?_⟩
  rw [hE_eq, l2CondNumber_def]; dsimp [σ]; field_simp

/-- **Euclidean `ℓ₂` Bauer–Fike eigenvalue perturbation theorem (`mulVec` form)**: if `IsUnit V`,
`A = V * diagonal d * V⁻¹`, and `(A + E) *ᵥ x = μ • x` (`x ≠ 0`), then there exists `i : n` such
that `‖μ - d i‖ ≤ V.l2CondNumber * ‖E‖`. -/
theorem exists_norm_sub_le_l2CondNumber_mul_of_mulVec_eq_smul {A V E : Matrix n n 𝕜} {d : n → 𝕜}
    (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) {x : n → 𝕜} {μ : 𝕜}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ ≤ V.l2CondNumber * ‖E‖ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx; let : Nonempty n := ⟨i₀⟩
  by_cases hmem : ∃ i : n, μ = d i
  · obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, by rw [sub_self, norm_zero]; exact mul_nonneg V.l2CondNumber_nonneg (norm_nonneg E)⟩
  push Not at hmem
  have hne : ∀ i : n, μ - d i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hmem i)
  let w : n → 𝕜 := fun i ↦ (μ - d i)⁻¹
  have hnot := not_isUnit_one_sub_diagonal_inv_mul hV hA hEx hx hne
  have hprod : 1 ≤ ‖w‖ * (V.l2CondNumber * ‖E‖) := by
    calc
      1 ≤ ‖diagonal w * (V⁻¹ * E * V)‖ :=
        not_lt.mp fun hlt ↦ hnot (isUnit_one_sub_of_norm_lt_one hlt)
      _ ≤ ‖diagonal w‖ * ‖V⁻¹ * E * V‖ := norm_mul_le _ _
      _ ≤ ‖diagonal w‖ * (‖V⁻¹ * E‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖diagonal w‖ * (‖V⁻¹‖ * ‖E‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          (norm_nonneg _)
      _ = ‖w‖ * (V.l2CondNumber * ‖E‖) := by rw [l2_opNorm_diagonal, l2CondNumber_def]; ring
  obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm w; dsimp only [w] at hi
  rw [← hi, norm_inv] at hprod
  exact ⟨i, (one_le_inv_mul₀ (norm_pos_iff.mpr (hne i))).mp hprod⟩

/-- **Euclidean `ℓ₂` Bauer–Fike eigenvalue perturbation theorem (`HasEigenvalue` form)**: if
`IsUnit V` and `A = V * diagonal d * V⁻¹`, every eigenvalue `μ` of `Matrix.toLin' (A + E)`
satisfies `‖μ - d i‖ ≤ V.l2CondNumber * ‖E‖` for some `i : n`. -/
theorem exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue {A V E : Matrix n n 𝕜} {d : n → 𝕜}
    (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ V.l2CondNumber * ‖E‖ :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_le_l2CondNumber_mul_of_mulVec_eq_smul hV hA
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Unitary Bauer–Fike corollary (`mulVec` form)**: if `V ∈ unitaryGroup n 𝕜` and
`A = V * diagonal d * V⁻¹`, every eigenvalue `μ` of `A + E` (`(A + E) *ᵥ x = μ • x`, `x ≠ 0`)
satisfies `‖μ - d i‖ ≤ ‖E‖` for some `i : n`. -/
theorem exists_norm_sub_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul {A V E : Matrix n n 𝕜}
    {d : n → 𝕜} (hV : V ∈ unitaryGroup n 𝕜) (hA : A = V * diagonal d * V⁻¹) {x : n → 𝕜} {μ : 𝕜}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) : ∃ i : n, ‖μ - d i‖ ≤ ‖E‖ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx; let : Nonempty n := ⟨i₀⟩
  have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr ⟨star V, Unitary.mul_star_self_of_mem hV⟩
  obtain ⟨i, hi⟩ := exists_norm_sub_le_l2CondNumber_mul_of_mulVec_eq_smul hV_unit hA hEx hx
  rw [l2CondNumber_eq_one_of_mem_unitaryGroup hV, one_mul] at hi
  exact ⟨i, hi⟩

/-- **Unitary Bauer–Fike corollary (`HasEigenvalue` form)**: if `V ∈ unitaryGroup n 𝕜` and
`A = V * diagonal d * V⁻¹`, every eigenvalue `μ` of `Matrix.toLin' (A + E)` satisfies
`‖μ - d i‖ ≤ ‖E‖` for some `i : n`. -/
theorem exists_norm_sub_le_l2_opNorm_of_mem_unitaryGroup_of_hasEigenvalue {A V E : Matrix n n 𝕜}
    {d : n → 𝕜} (hV : V ∈ unitaryGroup n 𝕜) (hA : A = V * diagonal d * V⁻¹) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) : ∃ i : n, ‖μ - d i‖ ≤ ‖E‖ :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul hV hA
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

end GeneralRCLike

section BauerFikeWitnesses

private lemma shear_twoByTwo_unit_and_conj (s : ℝ) :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), s], ![0, 1]]
    IsUnit V ∧ V * diagonal ![(1 : ℝ), -1] * V⁻¹ = Matrix.of ![![1, -2 * s], ![0, -1]] := by
  dsimp only
  set V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), s], ![0, 1]]
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -s], ![0, 1]]
  have hVW : V * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨V.isUnit_iff_isUnit_det.mpr (by rw [det_fin_two]; simp [V]), ?_⟩
  rw [Matrix.inv_eq_right_inv hVW]; ext i j; fin_cases i <;> fin_cases j
  · simp [V, W, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
  · simp [V, W, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]; ring
  · simp [V, W, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
  · simp [V, W, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

private lemma l2_opNorm_lower_offDiag_twoByTwo {c : ℝ} (hc : 0 ≤ c) (s : ℝ) (hs : s ^ 2 = c ^ 2) :
    ‖(Matrix.of ![![(0 : ℝ), 0], ![s, 0]] : Matrix (Fin 2) (Fin 2) ℝ)‖ = c := by
  set E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![s, 0]]
  have hEE : Eᴴ * E = diagonal ![c ^ 2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two, ← hs, sq]
  have hsq : ‖E‖ * ‖E‖ = c * c := by
    rw [← l2_opNorm_conjTranspose_mul_self, hEE, l2_opNorm_diagonal]
    have hsup : ‖![c ^ 2, (0 : ℝ)]‖ = c ^ 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg c)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [sq_nonneg c]
      · have h0 := norm_le_pi_norm ![c ^ 2, (0 : ℝ)] 0
        simp only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)] at h0
        exact h0
    linarith [hsup, sq c]
  nlinarith [norm_nonneg E, hc]

private lemma mul_le_abs_sqrt_sub_diag {t ε : ℝ} (ht : 1 ≤ t) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (2 * t)) (i : Fin 2) :
    t * ε ≤ |Real.sqrt (1 - 2 * t * ε) - ![(1 : ℝ), -1] i| := by
  set μ : ℝ := Real.sqrt (1 - 2 * t * ε)
  have h2tε_le : 2 * t * ε ≤ 1 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * t by linarith)).mp hε_le; linarith
  have hμ_sq : μ ^ 2 = 1 - 2 * t * ε := Real.sq_sqrt (by linarith)
  have hμ_nonneg : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ_ub : μ ≤ 1 - t * ε := by
    have h1 : 0 ≤ 1 - t * ε := by nlinarith
    nlinarith [hμ_sq, sq_nonneg (t * ε)]
  fin_cases i
  · change t * ε ≤ |μ - 1|; rw [abs_of_nonpos (by nlinarith)]; linarith
  · change t * ε ≤ |μ - -1|; rw [abs_of_nonneg (by linarith)]; nlinarith

/-- **Shear sign-orientation witness**: for `1 ≤ t` and `0 < ε ≤ 1 / (2 * t)`, the opposite shear
`V_t = Matrix.of ![![1, t], ![0, 1]]` gives `A_t = Matrix.of ![![1, -2 * t], ![0, -1]]`, for which
`Real.sqrt (1 - 2 * t * ε)` is not an eigenvalue of `A_t + Matrix.of ![![0, 0], ![-ε, 0]]`. -/
theorem bauerFike_posShear_negPerturb_not_eigenvalue_twoByTwo {t ε : ℝ} (ht : 1 ≤ t)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (2 * t)) :
    let V_t : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), t], ![0, 1]]
    let d : Fin 2 → ℝ := ![(1 : ℝ), -1]
    let A_t : Matrix (Fin 2) (Fin 2) ℝ := V_t * diagonal d * V_t⁻¹
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![-ε, 0]]
    let μ : ℝ := Real.sqrt (1 - 2 * t * ε)
    A_t = Matrix.of ![![1, -2 * t], ![0, -1]] ∧
      A_t ≠ Matrix.of ![![1, 2 * t], ![0, -1]] ∧
      ¬ ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (A_t + E) *ᵥ x = μ • x := by
  dsimp only; obtain ⟨-, hAt⟩ := shear_twoByTwo_unit_and_conj t
  have hne : Matrix.of ![![(1 : ℝ), -2 * t], ![0, -1]] ≠
      Matrix.of ![![(1 : ℝ), 2 * t], ![0, -1]] := fun heq ↦ by
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one] at h01; linarith
  have h2t_pos : 0 < 2 * t := by linarith
  have h2tε_le : 2 * t * ε ≤ 1 := by have h := (le_div_iff₀ h2t_pos).mp hε_le; linarith
  set μ : ℝ := Real.sqrt (1 - 2 * t * ε)
  have hμ_sq : μ ^ 2 = 1 - 2 * t * ε := Real.sq_sqrt (by linarith)
  refine ⟨hAt, hAt ▸ hne, ?_⟩
  rintro ⟨x, hx_ne, hx_eig⟩; rw [hAt] at hx_eig
  have h0 : x 0 + -2 * t * x 1 = μ * x 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx_eig 0
  have h1 : -ε * x 0 + -1 * x 1 = μ * x 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx_eig 1
  have hpoly : (4 * t * ε) * x 0 = 0 := by
    linear_combination (μ + 1) * h0 - 2 * t * h1 + x 0 * hμ_sq
  have hx0 : x 0 = 0 := (mul_eq_zero.mp hpoly).resolve_left (by nlinarith)
  have hx1 : x 1 = 0 := by
    rw [hx0] at h0
    exact (mul_eq_zero.mp (show 2 * t * x 1 = 0 by linarith)).resolve_left h2t_pos.ne'
  exact hx_ne (funext fun i ↦ by fin_cases i <;> assumption)

/-- **Bauer–Fike condition-amplification witness (`V_t = ![![1, -t], ![0, 1]]`)**: for `1 ≤ t`
and `0 < ε ≤ 1 / (2 * t)`, `V_t = Matrix.of ![![1, -t], ![0, 1]]` and `d = ![1, -1]` give
`A_t = Matrix.of ![![1, 2 * t], ![0, -1]]` and `E = Matrix.of ![![0, 0], ![-ε, 0]]` (`‖E‖ = ε`),
where `A_t + E` has eigenvalue `μ = Real.sqrt (1 - 2 * t * ε)` with `t * ‖E‖ ≤ |μ - d i|`. -/
theorem bauerFike_cond_amplification_negShear_twoByTwo {t ε : ℝ} (ht : 1 ≤ t) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (2 * t)) :
    let V_t : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -t], ![0, 1]]
    let d : Fin 2 → ℝ := ![(1 : ℝ), -1]
    let A_t : Matrix (Fin 2) (Fin 2) ℝ := V_t * diagonal d * V_t⁻¹
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![-ε, 0]]
    let μ : ℝ := Real.sqrt (1 - 2 * t * ε)
    IsUnit V_t ∧ A_t = Matrix.of ![![1, 2 * t], ![0, -1]] ∧ ‖E‖ = ε ∧
      (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (A_t + E) *ᵥ x = μ • x) ∧
      ∀ i : Fin 2, t * ‖E‖ ≤ |μ - d i| := by
  dsimp only; obtain ⟨hV_unit, hAt0⟩ := shear_twoByTwo_unit_and_conj (-t)
  have hAt : Matrix.of ![![(1 : ℝ), -t], ![0, 1]] * diagonal ![(1 : ℝ), -1] *
      (Matrix.of ![![(1 : ℝ), -t], ![0, 1]])⁻¹ = Matrix.of ![![1, 2 * t], ![0, -1]] := by
    simpa [neg_mul, neg_neg] using hAt0
  have hE_norm : ‖(Matrix.of ![![(0 : ℝ), 0], ![-ε, 0]] : Matrix (Fin 2) (Fin 2) ℝ)‖ = ε :=
    l2_opNorm_lower_offDiag_twoByTwo hε_pos.le (-ε) (by ring)
  have h2tε_le : 2 * t * ε ≤ 1 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * t by linarith)).mp hε_le; linarith
  set μ : ℝ := Real.sqrt (1 - 2 * t * ε)
  have hμ_sq : μ ^ 2 = 1 - 2 * t * ε := Real.sq_sqrt (by linarith)
  refine ⟨hV_unit, hAt, hE_norm, ⟨![2 * t, μ - 1], fun h0 ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · have h00 := congr_fun h0 0; simp at h00; linarith
  · rw [hAt]; ext i; fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hμ_sq
  · rw [hE_norm]; exact mul_le_abs_sqrt_sub_diag ht hε_pos hε_le i

/-- **Bauer–Fike condition-amplification witness (`V_t = ![![1, t], ![0, 1]]`)**: for `1 ≤ t` and
`0 < ε ≤ 1 / (2 * t)`, `V_t = Matrix.of ![![1, t], ![0, 1]]` and `d = ![1, -1]` give
`A_t = Matrix.of ![![1, -2 * t], ![0, -1]]` and `E = Matrix.of ![![0, 0], ![ε, 0]]` (`‖E‖ = ε`),
where `A_t + E` has eigenvalue `μ = Real.sqrt (1 - 2 * t * ε)` with `t * ‖E‖ ≤ |μ - d i|`. -/
theorem bauerFike_cond_amplification_posShear_twoByTwo {t ε : ℝ} (ht : 1 ≤ t) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (2 * t)) :
    let V_t : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), t], ![0, 1]]
    let d : Fin 2 → ℝ := ![(1 : ℝ), -1]
    let A_t : Matrix (Fin 2) (Fin 2) ℝ := V_t * diagonal d * V_t⁻¹
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![ε, 0]]
    let μ : ℝ := Real.sqrt (1 - 2 * t * ε)
    IsUnit V_t ∧ A_t = Matrix.of ![![1, -2 * t], ![0, -1]] ∧ ‖E‖ = ε ∧
      (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ (A_t + E) *ᵥ x = μ • x) ∧
      ∀ i : Fin 2, t * ‖E‖ ≤ |μ - d i| := by
  dsimp only; obtain ⟨hV_unit, hAt⟩ := shear_twoByTwo_unit_and_conj t
  have hE_norm : ‖(Matrix.of ![![(0 : ℝ), 0], ![ε, 0]] : Matrix (Fin 2) (Fin 2) ℝ)‖ = ε :=
    l2_opNorm_lower_offDiag_twoByTwo hε_pos.le ε rfl
  have h2tε_le : 2 * t * ε ≤ 1 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * t by linarith)).mp hε_le; linarith
  set μ : ℝ := Real.sqrt (1 - 2 * t * ε)
  have hμ_sq : μ ^ 2 = 1 - 2 * t * ε := Real.sq_sqrt (by linarith)
  refine ⟨hV_unit, hAt, hE_norm, ⟨![2 * t, 1 - μ], fun h0 ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · have h00 := congr_fun h0 0; simp at h00; linarith
  · rw [hAt]; ext i; fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hμ_sq
  · rw [hE_norm]; exact mul_le_abs_sqrt_sub_diag ht hε_pos hε_le i

end BauerFikeWitnesses
end L2Operator

/-! ### `ℓ_∞` condition number and `ℓ_∞` Bauer–Fike perturbation over complete normed fields -/

section LinftyOperator
open scoped Matrix.Norms.Operator

section NormedField
variable {n K : Type*} [NormedField K] [Fintype n] [DecidableEq n]

/-- The `ℓ_∞` operator condition number `‖A‖ * ‖A⁻¹‖` with respect to `Matrix.Norms.Operator`. -/
noncomputable def linftyCondNumber (A : Matrix n n K) : ℝ := ‖A‖ * ‖A⁻¹‖

/-- Definitional expansion of `Matrix.linftyCondNumber`. -/
theorem linftyCondNumber_def (A : Matrix n n K) : A.linftyCondNumber = ‖A‖ * ‖A⁻¹‖ := by rfl

/-- The `ℓ_∞` operator condition number of the zero matrix is `0`. -/
@[simp, grind =] theorem linftyCondNumber_zero : (0 : Matrix n n K).linftyCondNumber = 0 := by
  simp [linftyCondNumber_def]

/-- The `ℓ_∞` condition number `A.linftyCondNumber` is always nonnegative. -/
theorem linftyCondNumber_nonneg (A : Matrix n n K) : 0 ≤ A.linftyCondNumber :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A⁻¹)

/-- Every singular matrix (`A.det = 0`) has `A.linftyCondNumber = 0`. -/
theorem linftyCondNumber_eq_zero_of_det_eq_zero {A : Matrix n n K} (hA : A.det = 0) :
    A.linftyCondNumber = 0 := by
  rw [linftyCondNumber_def, nonsing_inv_apply_not_isUnit A (by simp [hA]), norm_zero, mul_zero]

/-- Inversion preserves `Matrix.linftyCondNumber` unconditionally. -/
@[simp, grind =] theorem linftyCondNumber_inv (A : Matrix n n K) :
    A⁻¹.linftyCondNumber = A.linftyCondNumber := by
  by_cases hA : IsUnit A
  · rw [linftyCondNumber_def, linftyCondNumber_def,
      Matrix.inv_eq_right_inv (nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)), mul_comm]
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
    rw [nonsing_inv_apply_not_isUnit A hnotA, linftyCondNumber_zero,
      linftyCondNumber_eq_zero_of_det_eq_zero hdet0]

end NormedField

section CompleteNormedField
variable {n K : Type*} [NormedField K] [CompleteSpace K] [Fintype n] [DecidableEq n]

/-- **Banach perturbation stability (`ℓ_∞` operator norm)**: over a complete normed field, if
`IsUnit A` and `‖A⁻¹‖ * ‖E‖ < 1`, then `IsUnit (A + E)` and
`‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖)`. -/
theorem isUnit_add_and_linfty_opNorm_inv_le {A E : Matrix n n K} (hA : IsUnit A)
    (hAE : ‖A⁻¹‖ * ‖E‖ < 1) :
    IsUnit (A + E) ∧ ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
  have hnorm : ‖-(A⁻¹ * E)‖ < 1 := by rw [norm_neg]; exact (norm_mul_le A⁻¹ E).trans_lt hAE
  obtain ⟨hunit, hid⟩ := isUnit_add_and_inv_eq_sub hA (isUnit_one_sub_of_norm_lt_one hnorm)
  refine ⟨hunit, (le_div_iff₀ (sub_pos.mpr hAE)).mpr ?_⟩
  have htri : ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ + ‖A⁻¹‖ * ‖E‖ * ‖(A + E)⁻¹‖ :=
    calc
      ‖(A + E)⁻¹‖ = ‖A⁻¹ - A⁻¹ * E * (A + E)⁻¹‖ := congr_arg norm hid
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E * (A + E)⁻¹‖ := norm_sub_le _ _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E‖ * ‖(A + E)⁻¹‖ := add_le_add_right (norm_mul_le _ _) _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹‖ * ‖E‖ * ‖(A + E)⁻¹‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) _
  linarith

/-- **`ℓ_∞` Bauer–Fike eigenvalue perturbation theorem (`mulVec` form)**: over any complete normed
field, if `IsUnit V`, `A = V * diagonal d * V⁻¹`, and `(A + E) *ᵥ x = μ • x` (`x ≠ 0`), then some
`i : n` satisfies `‖μ - d i‖ ≤ V.linftyCondNumber * ‖E‖` (`= ‖V‖ * ‖V⁻¹‖ * ‖E‖`). -/
theorem exists_norm_sub_le_linftyCondNumber_mul_of_mulVec_eq_smul {A V E : Matrix n n K}
    {d : n → K} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) {x : n → K} {μ : K}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ ≤ V.linftyCondNumber * ‖E‖ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx; let : Nonempty n := ⟨i₀⟩
  by_cases hmem : ∃ i : n, μ = d i
  · obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, by
      rw [sub_self, norm_zero]; exact mul_nonneg V.linftyCondNumber_nonneg (norm_nonneg E)⟩
  push Not at hmem
  have hne : ∀ i : n, μ - d i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hmem i)
  let w : n → K := fun i ↦ (μ - d i)⁻¹
  have hnot := not_isUnit_one_sub_diagonal_inv_mul hV hA hEx hx hne
  have hprod : 1 ≤ ‖w‖ * (V.linftyCondNumber * ‖E‖) := by
    calc
      1 ≤ ‖diagonal w * (V⁻¹ * E * V)‖ :=
        not_lt.mp fun hlt ↦ hnot (isUnit_one_sub_of_norm_lt_one hlt)
      _ ≤ ‖diagonal w‖ * ‖V⁻¹ * E * V‖ := norm_mul_le _ _
      _ ≤ ‖diagonal w‖ * (‖V⁻¹ * E‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖diagonal w‖ * (‖V⁻¹‖ * ‖E‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          (norm_nonneg _)
      _ = ‖w‖ * (V.linftyCondNumber * ‖E‖) := by
        rw [linfty_opNorm_diagonal, linftyCondNumber_def]; ring
  obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm w; dsimp only [w] at hi
  rw [← hi, norm_inv] at hprod
  exact ⟨i, (one_le_inv_mul₀ (norm_pos_iff.mpr (hne i))).mp hprod⟩

/-- **`ℓ_∞` Bauer–Fike eigenvalue perturbation theorem (`HasEigenvalue` form)**: over any complete
normed field, if `IsUnit V` and `A = V * diagonal d * V⁻¹`, every eigenvalue `μ` of
`Matrix.toLin' (A + E)` satisfies `‖μ - d i‖ ≤ V.linftyCondNumber * ‖E‖` for some `i : n`. -/
theorem exists_norm_sub_le_linftyCondNumber_mul_of_hasEigenvalue {A V E : Matrix n n K}
    {d : n → K} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ ≤ V.linftyCondNumber * ‖E‖ :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_le_linftyCondNumber_mul_of_mulVec_eq_smul hV hA
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

end CompleteNormedField
end LinftyOperator

end Matrix
