module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy

/-!
# Lattice Rules, Projection Regularity, Regular Cube Grids, and Finite-Set Discrepancy

Foundations of nonsingular Kronecker matrix determinant invertibility, normalized finite-point
$L_\infty$ star and extreme discrepancies (`PaperLib.NumberTheory.Discrepancy.starDiscrepancy` and
`PaperLib.NumberTheory.Discrepancy.extremeDiscrepancy`), low-discrepancy sequences
(`PaperLib.NumberTheory.Discrepancy.IsLowDiscrepancySeq`) with unconditional Halton witnesses,
coordinate full projection regularity (`PaperLib.Quadrature.IsFullyProjectionRegular`) and its
almost-sure realization under `ProbabilityTheory.uniformCubeSeqMeasure`, regular $n$-point cube
grids (`PaperLib.Quadrature.regularCubeGrid` and `PaperLib.Quadrature.regularCubeGridFin`) with
$n^{d-1}$ coordinate fiber multiplicity and $d / n$ star discrepancy bound, and rank-$1$, Korobov,
and Sloan--Joe maximal-rank lattice rules (`PaperLib.Quadrature.rankOneLatticePoint`,
`PaperLib.Quadrature.korobovLatticePoint`, and `PaperLib.Quadrature.maximalRankLatticePoint`) with
exact Chinese Remainder Theorem projection multiplicity $r^{s-1}$. Note that
`Matrix.inv_kronecker` (`(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`) is already exported unconditionally by
`Mathlib.LinearAlgebra.Matrix.NonsingularInverse`.

## Main definitions

* `PaperLib.NumberTheory.Discrepancy.starDiscrepancy`,
  `PaperLib.NumberTheory.Discrepancy.extremeDiscrepancy`: normalized $L_\infty$ star and extreme
  discrepancies $\bar{D}_N^*(\mathcal{P})$ and $\bar{D}_N(\mathcal{P})$ of an $N$-point
  configuration in $\mathbb{R}^d$.
* `PaperLib.NumberTheory.Discrepancy.IsLowDiscrepancySeq`: $1$-indexed sequences in $[0, 1]^d$
  with $\bar{D}_N^*(\omega) = O((\log N)^d / N)$.
* `PaperLib.Quadrature.IsFullyProjectionRegular`: coordinatewise injectivity of an $N$-point
  configuration in $\mathbb{R}^s$.
* `PaperLib.Quadrature.regularCubeGrid`, `PaperLib.Quadrature.regularCubeGridFin`: regular
  $n$-point cube grid $G_{d, n}$ on $[0, 1]^d$ and its `Fin (n ^ d)`-indexed enumeration.
* `PaperLib.Quadrature.rankOneLatticePoint`, `PaperLib.Quadrature.korobovGenVec`,
  `PaperLib.Quadrature.korobovLatticePoint`, `PaperLib.Quadrature.maximalRankLatticePoint`:
  rank-$1$, Korobov, and Sloan--Joe maximal-rank lattice configurations on $[0, 1)^s$.

## Main results

* `PaperLib.Matrix.isUnit_det_kronecker`, `PaperLib.Matrix.mul_nonsing_inv_kronecker`:
  unit-determinant preservation and two-sided nonsingular inverse product identities for Kronecker
  products (complementing Mathlib's `Matrix.inv_kronecker`).
* `PaperLib.NumberTheory.Discrepancy.IsLowDiscrepancySeq.tendsto_seqStarDiscrepancy_zero`,
  `PaperLib.NumberTheory.Discrepancy.IsLowDiscrepancySeq.isUniformlyDistributedCube`,
  `PaperLib.NumberTheory.Discrepancy.isLowDiscrepancySeq_haltonSeq`,
  `PaperLib.NumberTheory.Discrepancy.exists_isLowDiscrepancySeq`,
  `PaperLib.NumberTheory.Discrepancy.not_isLowDiscrepancySeq_const`: vanishing discrepancy, uniform
  cube equidistribution, Halton low-discrepancy witness, and non-low-discrepancy of constants.
* `PaperLib.ProbabilityTheory.ae_forall_isFullyProjectionRegular_seqPrefix`: almost-sure full
  projection regularity of all finite prefixes under the i.i.d. uniform cube sequence measure.
* `PaperLib.Quadrature.card_fiber_regularCubeGrid_eq`,
  `PaperLib.Quadrature.starDiscrepancy_regularCubeGrid_comp_equiv`,
  `PaperLib.Quadrature.starDiscrepancy_regularCubeGridFin_le`,
  `PaperLib.Quadrature.tendsto_starDiscrepancy_regularCubeGridFin_zero`: exact $n^{d-1}$
  coordinate fiber cardinality and $\bar{D}_{n^d}^*(G_{d, n}) \le d / n \to 0$.
* `PaperLib.Quadrature.existsUnique_maximalRankLatticePoint_coord_eq`,
  `PaperLib.Quadrature.card_fiber_maximalRankLatticePoint_eq`,
  `PaperLib.Quadrature.isFullyProjectionRegular_rankOneLatticePoint`,
  `PaperLib.Quadrature.isFullyProjectionRegular_korobovLatticePoint`,
  `PaperLib.Quadrature.range_rankOneLatticePoint_coord_eq`: Chinese Remainder Theorem coordinate
  projection multiplicity $r^{s-1}$ and full projection regularity of rank-$1$ and Korobov lattice
  rules.

## References

* Ian H. Sloan and Stephen Joe, *Lattice Methods for Multiple Integration*, Oxford University Press,
  1994.
* Harald Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992.
* Josef Dick and Friedrich Pillichshammer, *Digital Nets and Sequences*, Cambridge University Press,
  2010.
* Lauwerens Kuipers and Harald Niederreiter, *Uniform Distribution of Sequences*, John Wiley & Sons,
  1974.
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Kronecker Topology

/-! ### 1. Nonsingular Kronecker Determinant and Two-Sided Inverse Identities -/

namespace PaperLib.Matrix

open _root_.Matrix

section KroneckerInv

variable {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over a commutative ring, if `A` and `B` have unit determinants, then so does their Kronecker
product `A ⊗ₖ B`. -/
theorem isUnit_det_kronecker {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnit A.det) (hB : IsUnit B.det) : IsUnit (A ⊗ₖ B).det := by
  rw [det_kronecker]
  exact (hA.pow (Fintype.card n)).mul (hB.pow (Fintype.card m))

/-- Over a commutative ring, if `A` and `B` have unit determinants, then `A⁻¹ ⊗ₖ B⁻¹` is a
two-sided inverse of `A ⊗ₖ B` (see also Mathlib's `Matrix.inv_kronecker` for the identity
`(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`). -/
theorem mul_nonsing_inv_kronecker {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A ⊗ₖ B) * (A⁻¹ ⊗ₖ B⁻¹) = 1 ∧ (A⁻¹ ⊗ₖ B⁻¹) * (A ⊗ₖ B) = 1 :=
  ⟨by rw [← mul_kronecker_mul, mul_nonsing_inv A hA, mul_nonsing_inv B hB, one_kronecker_one],
   by rw [← mul_kronecker_mul, nonsing_inv_mul A hA, nonsing_inv_mul B hB, one_kronecker_one]⟩

end KroneckerInv

end PaperLib.Matrix

/-! ### 2. Normalized Finite-Configuration Discrepancies and Low-Discrepancy Sequences -/

namespace PaperLib.NumberTheory.Discrepancy

open _root_.NumberTheory.Discrepancy

/-- Permutation invariance of unnormalized `linfStarDiscrepancy` along `e : Fin M ≃ Fin N`. -/
@[simp, grind =] theorem linfStarDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : linfStarDiscrepancy (P ∘ e) = linfStarDiscrepancy P := by
  simp_rw [linfStarDiscrepancy_def, localDiscrepancy_comp_equiv]

/-- Permutation invariance of unnormalized `linfExtremeDiscrepancy` along `e : Fin M ≃ Fin N`. -/
@[simp, grind =] theorem linfExtremeDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : linfExtremeDiscrepancy (P ∘ e) = linfExtremeDiscrepancy P := by
  simp_rw [linfExtremeDiscrepancy_def, localDiscrepancy_comp_equiv]

/-- Normalized $L_\infty$ star discrepancy $\bar{D}_N^*(\mathcal{P}) = N^{-1} D_N^*(\mathcal{P})$
of an $N$-point configuration `P : Fin N → Fin d → ℝ` (equal to `0` when `N = 0`). -/
noncomputable def starDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  linfStarDiscrepancy P / (N : ℝ)

theorem starDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    starDiscrepancy P = linfStarDiscrepancy P / (N : ℝ) := by rfl

/-- Normalized $L_\infty$ extreme discrepancy $\bar{D}_N(\mathcal{P}) = N^{-1} D_N(\mathcal{P})$
of an $N$-point configuration `P : Fin N → Fin d → ℝ` (equal to `0` when `N = 0`). -/
noncomputable def extremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  linfExtremeDiscrepancy P / (N : ℝ)

theorem extremeDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    extremeDiscrepancy P = linfExtremeDiscrepancy P / (N : ℝ) := by rfl

@[simp, grind =] theorem starDiscrepancy_zero {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    starDiscrepancy P = 0 := by simp [starDiscrepancy_def]

@[simp, grind =] theorem extremeDiscrepancy_zero {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    extremeDiscrepancy P = 0 := by simp [extremeDiscrepancy_def]

/-- Sequence star discrepancy `seqStarDiscrepancy ω N` agrees with `starDiscrepancy` of the
$N$-point prefix `seqPrefix ω N`. -/
@[grind =] theorem seqStarDiscrepancy_eq_starDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqStarDiscrepancy ω N = starDiscrepancy (seqPrefix ω N) := by rfl

/-- Sequence extreme discrepancy `seqExtremeDiscrepancy ω N` agrees with `extremeDiscrepancy` of
the $N$-point prefix `seqPrefix ω N`. -/
@[grind =] theorem seqExtremeDiscrepancy_eq_extremeDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ)
    (N : ℕ) : seqExtremeDiscrepancy ω N = extremeDiscrepancy (seqPrefix ω N) := by rfl

@[simp, grind =] theorem starDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : starDiscrepancy (P ∘ e) = starDiscrepancy P := by
  have hMN : M = N := by simpa using Fintype.card_congr e
  rw [starDiscrepancy_def, starDiscrepancy_def, linfStarDiscrepancy_comp_equiv, hMN]

@[simp, grind =] theorem extremeDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : extremeDiscrepancy (P ∘ e) = extremeDiscrepancy P := by
  have hMN : M = N := by simpa using Fintype.card_congr e
  rw [extremeDiscrepancy_def, extremeDiscrepancy_def, linfExtremeDiscrepancy_comp_equiv, hMN]

/-- Nonnegativity of `starDiscrepancy`. -/
theorem starDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) : 0 ≤ starDiscrepancy P :=
  div_nonneg (linfStarDiscrepancy_nonneg P) (Nat.cast_nonneg N)

/-- Nonnegativity of `extremeDiscrepancy`. -/
theorem extremeDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) : 0 ≤ extremeDiscrepancy P :=
  div_nonneg (linfExtremeDiscrepancy_nonneg P) (Nat.cast_nonneg N)

/-- Normalized star discrepancy never exceeds $1$. -/
theorem starDiscrepancy_le_one {d N : ℕ} (P : Fin N → Fin d → ℝ) : starDiscrepancy P ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  exact (div_le_one (by positivity)).mpr (linfStarDiscrepancy_le_card P)

/-- Normalized extreme discrepancy never exceeds $1$. -/
theorem extremeDiscrepancy_le_one {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    extremeDiscrepancy P ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  exact (div_le_one (by positivity)).mpr (linfExtremeDiscrepancy_le_card P)

/-- Normalized star discrepancy never exceeds normalized extreme discrepancy. -/
theorem starDiscrepancy_le_extremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    starDiscrepancy P ≤ extremeDiscrepancy P :=
  div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme P) (Nat.cast_nonneg N)

/-- Normalized extreme discrepancy is bounded by $2^d$ times normalized star discrepancy. -/
theorem extremeDiscrepancy_le_two_pow_mul_starDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    extremeDiscrepancy P ≤ (2 : ℝ) ^ d * starDiscrepancy P := by
  rw [extremeDiscrepancy_def, starDiscrepancy_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (linfExtremeDiscrepancy_le_two_pow_mul_star P)
    (Nat.cast_nonneg N)

/-- For $N \ge 1$ and $t \in [0, 1]^d$, the anchored box empirical frequency error is bounded by
`starDiscrepancy P`. -/
theorem abs_div_pointCount_axisBox_zero_sub_volume_le_starDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (hN : 1 ≤ N) {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |(pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t)| ≤
      starDiscrepancy P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [starDiscrepancy_def,
    show (pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t) =
      localDiscrepancy P (axisBox 0 t) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'],
    abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right (abs_localDiscrepancy_le_linfStarDiscrepancy P ht) hNpos.le

/-- For $N \ge 1$ and $x, y \in [0, 1]^d$ with $x \le y$, the axis-aligned box empirical frequency
error is bounded by `extremeDiscrepancy P`. -/
theorem abs_div_pointCount_axisBox_sub_volume_le_extremeDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (hN : 1 ≤ N) {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) :
    |(pointCount P (axisBox x y) : ℝ) / (N : ℝ) - volume.real (axisBox x y)| ≤
      extremeDiscrepancy P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [extremeDiscrepancy_def,
    show (pointCount P (axisBox x y) : ℝ) / (N : ℝ) - volume.real (axisBox x y) =
      localDiscrepancy P (axisBox x y) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'],
    abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right (abs_localDiscrepancy_le_linfExtremeDiscrepancy P hx hy hxy)
    hNpos.le

/-- A $1$-indexed sequence $\omega : \mathbb{N} \to \mathbb{R}^d$ is a low-discrepancy sequence in
$[0, 1]^d$ if $\omega(n) \in [0, 1]^d$ for all $n \ge 1$ and
`seqStarDiscrepancy ω = O(N ↦ (log N)^d / N)` as $N \to \infty$. -/
def IsLowDiscrepancySeq {d : ℕ} (ω : ℕ → Fin d → ℝ) : Prop :=
  (∀ n, 1 ≤ n → ω n ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
    Asymptotics.IsBigO Filter.atTop (seqStarDiscrepancy ω)
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ d / (N : ℝ))

theorem isLowDiscrepancySeq_def {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    IsLowDiscrepancySeq ω =
      ((∀ n, 1 ≤ n → ω n ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
        Asymptotics.IsBigO Filter.atTop (seqStarDiscrepancy ω)
          (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ d / (N : ℝ))) := by rfl

@[grind =] theorem isLowDiscrepancySeq_iff {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    IsLowDiscrepancySeq ω ↔
      (∀ n, 1 ≤ n → ω n ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
        Asymptotics.IsBigO Filter.atTop (seqStarDiscrepancy ω)
          (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ d / (N : ℝ)) := by exact Iff.rfl

/-- Every term $\omega(n)$ ($n \ge 1$) of a low-discrepancy sequence belongs to $[0, 1]^d$. -/
theorem IsLowDiscrepancySeq.mem_Icc {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsLowDiscrepancySeq ω) {n : ℕ} (hn : 1 ≤ n) :
    ω n ∈ Set.Icc (0 : Fin d → ℝ) 1 := hω.1 n hn

/-- Big-$O$ star discrepancy rate of a low-discrepancy sequence. -/
theorem IsLowDiscrepancySeq.isBigO_seqStarDiscrepancy {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsLowDiscrepancySeq ω) :
    Asymptotics.IsBigO Filter.atTop (seqStarDiscrepancy ω)
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ d / (N : ℝ)) := hω.2

/-- Every low-discrepancy sequence has vanishing normalized star discrepancy as $N \to \infty$. -/
theorem IsLowDiscrepancySeq.tendsto_seqStarDiscrepancy_zero {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsLowDiscrepancySeq ω) :
    Filter.Tendsto (seqStarDiscrepancy ω) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ d / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp tendsto_natCast_atTop_atTop
  exact hω.2.trans_tendsto h0

/-- Every low-discrepancy sequence has vanishing normalized extreme discrepancy as
$N \to \infty$. -/
theorem IsLowDiscrepancySeq.tendsto_seqExtremeDiscrepancy_zero {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsLowDiscrepancySeq ω) :
    Filter.Tendsto (seqExtremeDiscrepancy ω) Filter.atTop (nhds 0) :=
  (tendsto_seqExtremeDiscrepancy_iff_tendsto_seqStarDiscrepancy ω).mpr
    hω.tendsto_seqStarDiscrepancy_zero

/-- Every low-discrepancy sequence in $[0, 1]^d$ is uniformly distributed in $[0, 1]^d$. -/
theorem IsLowDiscrepancySeq.isUniformlyDistributedCube {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : IsLowDiscrepancySeq ω) : IsUniformlyDistributedCube ω :=
  (isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy ω).mpr
    hω.tendsto_seqStarDiscrepancy_zero

/-- Halton's sequence `haltonSeq d` (built from the first $d$ prime bases) is a low-discrepancy
sequence in $[0, 1]^d$ for every $d \in \mathbb{N}$. -/
theorem isLowDiscrepancySeq_haltonSeq (d : ℕ) : IsLowDiscrepancySeq (haltonSeq d) := by
  refine ⟨fun n _ ↦ ⟨fun i ↦ (mem_unitCube.mp (haltonSeq_mem_unitCube d n) i).1,
      fun i ↦ (mem_unitCube.mp (haltonSeq_mem_unitCube d n) i).2.le⟩, ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_seqStarDiscrepancy_haltonSeq_le d
  refine Asymptotics.IsBigO.of_bound C ((Filter.eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  have hlog_nn : 0 ≤ (Real.log (N : ℝ)) ^ d / (N : ℝ) :=
    div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) d)
      (Nat.cast_nonneg N)
  rw [Real.norm_of_nonneg (seqStarDiscrepancy_nonneg _ N), Real.norm_of_nonneg hlog_nn,
    ← mul_div_assoc]
  exact hbound N hN

/-- Unconditional existence of a low-discrepancy sequence in $[0, 1]^d$ in every dimension
$d \in \mathbb{N}$. -/
theorem exists_isLowDiscrepancySeq (d : ℕ) :
    ∃ ω : ℕ → Fin d → ℝ, IsLowDiscrepancySeq ω :=
  ⟨haltonSeq d, isLowDiscrepancySeq_haltonSeq d⟩

/-- Negative witness: for $d \ge 1$, no constant sequence is a low-discrepancy sequence. -/
theorem not_isLowDiscrepancySeq_const {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) :
    ¬ IsLowDiscrepancySeq (fun _ ↦ c) :=
  fun h ↦ not_isUniformlyDistributedCube_const hd c h.isUniformlyDistributedCube

end PaperLib.NumberTheory.Discrepancy

/-! ### 3. Full Projection Regularity and Almost-Sure Prefix Realization -/

namespace PaperLib.Quadrature

/-- An $N$-point configuration `P : Fin N → Fin s → ℝ` is fully projection regular if for every
coordinate `j : Fin s`, the coordinate map `i ↦ P i j` is injective on `Fin N`. -/
def IsFullyProjectionRegular {N s : ℕ} (P : Fin N → Fin s → ℝ) : Prop :=
  ∀ j : Fin s, Function.Injective (fun i : Fin N ↦ P i j)

theorem isFullyProjectionRegular_def {N s : ℕ} (P : Fin N → Fin s → ℝ) :
    IsFullyProjectionRegular P = ∀ j : Fin s, Function.Injective (fun i : Fin N ↦ P i j) := by rfl

@[grind =] theorem isFullyProjectionRegular_iff {N s : ℕ} (P : Fin N → Fin s → ℝ) :
    IsFullyProjectionRegular P ↔ ∀ j : Fin s, Function.Injective (fun i : Fin N ↦ P i j) := by
  exact Iff.rfl

/-- Reindexing along `e : Fin M ≃ Fin N` preserves `IsFullyProjectionRegular`. -/
@[grind =] theorem isFullyProjectionRegular_comp_equiv {M N s : ℕ}
    (P : Fin N → Fin s → ℝ) (e : Fin M ≃ Fin N) :
    IsFullyProjectionRegular (P ∘ e) ↔ IsFullyProjectionRegular P :=
  forall_congr' fun j ↦ e.injective_comp (fun i : Fin N ↦ P i j)

end PaperLib.Quadrature

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

private lemma ae_ne_coord_uniformCubeSeqMeasure (s : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) (j : Fin s) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure s, ω m₁ j ≠ ω m₂ j := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let φ : Fin 2 → ℕ := ![m₁, m₂]
  have hφ : Function.Injective φ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [φ, hm, hm.symm] at hab ⊢
  have hmp_pair : MeasurePreserving (fun ω : ℕ → Fin s → ℝ ↦ (ω m₁, ω m₂))
      (uniformCubeSeqMeasure s) ((uniformCubeMeasure s).prod (uniformCubeMeasure s)) := by
    have hcomp := (measurePreserving_finTwoArrow (uniformCubeMeasure s)).comp
      (measurePreserving_comp_uniformCubeSeqMeasure s hφ)
    have hfun : (⇑MeasurableEquiv.finTwoArrow ∘ fun (ω : ℕ → Fin s → ℝ) (k : Fin 2) ↦ ω (φ k)) =
        fun ω ↦ (ω m₁, ω m₂) := by ext ω <;> rfl
    rwa [hfun] at hcomp
  have hmp_coord : MeasurePreserving (fun u : Fin s → ℝ ↦ u j) (uniformCubeMeasure s) μ₁ := by
    rw [uniformCubeMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin s ↦ μ₁) j
  let E : Set ((Fin s → ℝ) × (Fin s → ℝ)) := {p | p.1 j = p.2 j}
  have hE_meas : MeasurableSet E :=
    (isClosed_eq ((continuous_apply j).comp continuous_fst)
      ((continuous_apply j).comp continuous_snd)).measurableSet
  have hE_null : ((uniformCubeMeasure s).prod (uniformCubeMeasure s)) E = 0 := by
    rw [Measure.prod_apply hE_meas]
    have hslice : ∀ u : Fin s → ℝ, (uniformCubeMeasure s) (Prod.mk u ⁻¹' E) = 0 := fun u ↦ by
      have hpre : Prod.mk u ⁻¹' E = (fun v : Fin s → ℝ ↦ v j) ⁻¹' {u j} := by
        ext v; simp [E, eq_comm]
      rw [hpre, hmp_coord.measure_preimage (measurableSet_singleton (u j)).nullMeasurableSet]
      exact measure_singleton (u j)
    simp [hslice]
  rw [ae_iff]
  simp only [not_not]
  exact (hmp_pair.measure_preimage hE_meas.nullMeasurableSet).trans hE_null

/-- Under the i.i.d. uniform sequence measure `uniformCubeSeqMeasure s` on $[0, 1]^s$, almost
surely every finite $1$-indexed prefix `seqPrefix ω N` ($N \in \mathbb{N}$) is fully projection
regular. -/
theorem ae_forall_isFullyProjectionRegular_seqPrefix (s : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure s, ∀ N : ℕ,
      PaperLib.Quadrature.IsFullyProjectionRegular
        (_root_.NumberTheory.Discrepancy.seqPrefix ω N) := by
  simp_rw [PaperLib.Quadrature.isFullyProjectionRegular_iff, Function.Injective]
  rw [ae_all_iff]; intro N
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro i₁
  rw [ae_all_iff]; intro i₂
  by_cases hi : i₁ = i₂
  · exact Filter.Eventually.of_forall fun _ _ ↦ hi
  · have hm : i₁.val + 1 ≠ i₂.val + 1 := fun h ↦ hi (Fin.ext (Nat.add_right_cancel h))
    filter_upwards [ae_ne_coord_uniformCubeSeqMeasure s hm j] with ω hω h_eq
    exact (hω h_eq).elim

end PaperLib.ProbabilityTheory

/-! ### 4. Regular Cube Grids and Maximal-Rank / Rank-1 / Korobov Lattice Rules -/

namespace PaperLib.Quadrature

private def piCoordFiberEquiv {d : ℕ} {α : Type*} (j : Fin d) (a : α) :
    {f : Fin d → α // f j = a} ≃ ({i : Fin d // i ≠ j} → α) where
  toFun f i := f.1 i.1
  invFun g := ⟨fun i ↦ if hi : i = j then a else g ⟨i, hi⟩, by simp⟩
  left_inv f := Subtype.ext <| funext fun i ↦ by
    by_cases hi : i = j
    · subst hi; simp [f.2]
    · simp [hi]
  right_inv g := funext fun ⟨i, hi⟩ ↦ by simp [hi]

private lemma card_subtype_ne_fin {d : ℕ} (j : Fin d) :
    Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
  have heq : Fintype.card {i : Fin d // i ≠ j} = (Finset.univ.erase j).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩⟩
        invFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

private lemma card_pi_coord_eq {d : ℕ} {α : Type*} [Fintype α] (j : Fin d) (a : α)
    [Fintype {f : Fin d → α // f j = a}] :
    Fintype.card {f : Fin d → α // f j = a} = (Fintype.card α) ^ (d - 1) := by
  rw [Fintype.card_congr (piCoordFiberEquiv j a), Fintype.card_fun, card_subtype_ne_fin]

private lemma abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀, Finset.sum_insert hi₀]
    have ha0' := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have ha1' := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    have hb0' := fun i hi ↦ hb0 i (Finset.mem_insert_of_mem hi)
    have hb1' := fun i hi ↦ hb1 i (Finset.mem_insert_of_mem hi)
    have hP_nn : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg ha0'
    have hP_le : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ ha0' ha1'
    have hbi₀_nn : 0 ≤ b i₀ := hb0 i₀ (Finset.mem_insert_self i₀ s)
    have hbi₀_le : b i₀ ≤ 1 := hb1 i₀ (Finset.mem_insert_self i₀ s)
    calc |a i₀ * (∏ i ∈ s, a i) - b i₀ * (∏ i ∈ s, b i)|
        = |(a i₀ - b i₀) * (∏ i ∈ s, a i) + b i₀ * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)| := by ring_nf
      _ ≤ |(a i₀ - b i₀) * (∏ i ∈ s, a i)| + |b i₀ * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)| :=
          abs_add_le _ _
      _ = |a i₀ - b i₀| * (∏ i ∈ s, a i) + b i₀ * |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP_nn, abs_of_nonneg hbi₀_nn]
      _ ≤ |a i₀ - b i₀| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hP_le (abs_nonneg _))
            (mul_le_mul hbi₀_le (ih ha0' ha1' hb0' hb1') (abs_nonneg _) zero_le_one)
      _ = |a i₀ - b i₀| + ∑ i ∈ s, |a i - b i| := by ring

/-- Regular $n$-point cube grid $G_{d, n}$ on $[0, 1]^d$, sending `idx : Fin d → Fin n` to
`ℓ ↦ idx ℓ / (n - 1)` for $n \ge 2$ (and `0` for $n \le 1$). -/
noncomputable def regularCubeGrid (d n : ℕ) (idx : Fin d → Fin n) : Fin d → ℝ :=
  fun ℓ ↦ if n ≤ 1 then 0 else ((idx ℓ).val : ℝ) / ((n - 1 : ℕ) : ℝ)

theorem regularCubeGrid_def (d n : ℕ) (idx : Fin d → Fin n) :
    regularCubeGrid d n idx =
      fun ℓ ↦ if n ≤ 1 then 0 else ((idx ℓ).val : ℝ) / ((n - 1 : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem regularCubeGrid_apply (d n : ℕ) (idx : Fin d → Fin n) (ℓ : Fin d) :
    regularCubeGrid d n idx ℓ =
      if n ≤ 1 then 0 else ((idx ℓ).val : ℝ) / ((n - 1 : ℕ) : ℝ) := by rfl

/-- Evaluation of `regularCubeGrid` in the nondegenerate regime $n \ge 2$. -/
theorem regularCubeGrid_apply_of_two_le {d n : ℕ} (hn : 2 ≤ n) (idx : Fin d → Fin n)
    (ℓ : Fin d) :
    regularCubeGrid d n idx ℓ = ((idx ℓ).val : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  rw [regularCubeGrid_apply]
  split_ifs with h
  · omega
  · rfl

/-- Every point of `regularCubeGrid d n` lies in the closed unit cube $[0, 1]^d$. -/
theorem regularCubeGrid_mem_Icc (d n : ℕ) (idx : Fin d → Fin n) :
    regularCubeGrid d n idx ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩ <;> rw [regularCubeGrid_apply] <;> split_ifs with h
  · exact le_rfl
  · positivity
  · exact zero_le_one
  · have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    exact (div_le_one hn1).mpr (by exact_mod_cast (show (idx ℓ).val ≤ n - 1 by omega))

/-- For $n \ge 2$, the nodal map `k ↦ k / (n - 1)` on `Fin n` is injective. -/
theorem injective_regularCubeGridNode {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun k : Fin n ↦ (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  intro k₁ k₂ hk
  dsimp only at hk
  have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := (div_left_inj₀ hn1).mp hk
  exact Fin.ext (Nat.cast_injective hval)

/-- For $n \ge 2$, every coordinate `regularCubeGrid d n idx j` lies in the $n$-element equidistant
nodal set `{k / (n - 1) | k : Fin n}`. -/
theorem regularCubeGrid_coord_mem_range {d n : ℕ} (hn : 2 ≤ n) (idx : Fin d → Fin n)
    (j : Fin d) :
    regularCubeGrid d n idx j ∈ {(k.val : ℝ) / ((n - 1 : ℕ) : ℝ) | k : Fin n} :=
  ⟨idx j, (regularCubeGrid_apply_of_two_le hn idx j).symm⟩

/-- For $n \ge 2$ and `j : Fin d`, the $j$-th coordinate image of `regularCubeGrid d n` equals
`{k / (n - 1) | k : Fin n}`. -/
theorem range_regularCubeGrid_coord_eq {d n : ℕ} (hn : 2 ≤ n) (j : Fin d) :
    {regularCubeGrid d n idx j | idx : Fin d → Fin n} =
      {(k.val : ℝ) / ((n - 1 : ℕ) : ℝ) | k : Fin n} := by
  ext x; constructor
  · rintro ⟨idx, rfl⟩; exact regularCubeGrid_coord_mem_range hn idx j
  · rintro ⟨k, rfl⟩
    exact ⟨fun _ ↦ k, regularCubeGrid_apply_of_two_le hn (fun _ ↦ k) j⟩

/-- For $n \ge 2$, `j : Fin d`, and `k : Fin n`, the coordinate fiber of `regularCubeGrid d n` over
`k / (n - 1)` has exact cardinality $n^{d - 1}$. -/
theorem card_fiber_regularCubeGrid_eq {d n : ℕ} (hn : 2 ≤ n) (j : Fin d) (k : Fin n)
    [Fintype {idx : Fin d → Fin n // regularCubeGrid d n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)}] :
    Fintype.card
      {idx : Fin d → Fin n // regularCubeGrid d n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)} =
      n ^ (d - 1) := by
  classical
  have heq : ∀ idx : Fin d → Fin n,
      (regularCubeGrid d n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)) ↔ idx j = k := fun idx ↦ by
    rw [regularCubeGrid_apply_of_two_le hn]
    exact (injective_regularCubeGridNode hn).eq_iff
  have hcongr :
      {idx : Fin d → Fin n // regularCubeGrid d n idx j = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)} ≃
        {idx : Fin d → Fin n // idx j = k} :=
    Equiv.subtypeEquivRight heq
  rw [Fintype.card_congr hcongr, card_pi_coord_eq j k, Fintype.card_fin]

/-- Under any enumeration `e : Fin M ≃ (Fin d → Fin n)` with $n \ge 2$, the normalized star
discrepancy of `regularCubeGrid d n ∘ e` is at most $d / n$. -/
theorem starDiscrepancy_regularCubeGrid_comp_equiv {d n M : ℕ} (hn : 2 ≤ n)
    (e : Fin M ≃ (Fin d → Fin n)) :
    PaperLib.NumberTheory.Discrepancy.starDiscrepancy (regularCubeGrid d n ∘ e) ≤
      (d : ℝ) / (n : ℝ) := by
  classical
  have hM : M = n ^ d := by simpa using Fintype.card_congr e
  have hMpos : 0 < M := hM ▸ pow_pos (by omega) d
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1r : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  rw [PaperLib.NumberTheory.Discrepancy.starDiscrepancy_def, div_le_iff₀ hMr,
    _root_.NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  refine csSup_le
    ⟨|_root_.NumberTheory.Discrepancy.localDiscrepancy (regularCubeGrid d n ∘ e)
        (_root_.NumberTheory.Discrepancy.axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  let S (i : Fin d) : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n ↦ (u.val : ℝ) / ((n - 1 : ℕ) : ℝ) < t i
  have hpc : _root_.NumberTheory.Discrepancy.pointCount (regularCubeGrid d n ∘ e)
      (_root_.NumberTheory.Discrepancy.axisBox 0 t) = ∏ i : Fin d, (S i).card := by
    rw [_root_.NumberTheory.Discrepancy.pointCount_eq_card_filter]
    have hbij : (Finset.univ.filter fun m : Fin M ↦
        (regularCubeGrid d n ∘ e) m ∈ _root_.NumberTheory.Discrepancy.axisBox 0 t).card =
        (Fintype.piFinset S).card :=
      Finset.card_bij (fun m _ ↦ e m)
        (fun m hm ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            have hi :=
              (_root_.NumberTheory.Discrepancy.mem_axisBox.mp (Finset.mem_filter.mp hm).2 i).2
            rwa [Function.comp_apply, regularCubeGrid_apply_of_two_le hn] at hi⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun idx hidx ↦ ⟨e.symm idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          _root_.NumberTheory.Discrepancy.mem_axisBox.mpr fun i ↦ by
            rw [Function.comp_apply, Equiv.apply_symm_apply, regularCubeGrid_apply_of_two_le hn]
            exact ⟨by positivity, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hidx i)).2⟩⟩,
          e.apply_symm_apply idx⟩)
    rw [hbij, Fintype.card_piFinset]
  have hcoord (i : Fin d) :
      0 ≤ ((S i).card : ℝ) / (n : ℝ) ∧ ((S i).card : ℝ) / (n : ℝ) ≤ 1 ∧
        |((S i).card : ℝ) / (n : ℝ) - t i| ≤ 1 / (n : ℝ) := by
    let c : ℕ := ⌈t i * ((n - 1 : ℕ) : ℝ)⌉₊
    have hti0 : 0 ≤ t i := ht.1 i
    have hti1 : t i ≤ 1 := ht.2 i
    have hc_le : c ≤ n - 1 := Nat.ceil_le.mpr (by nlinarith)
    have hScard : (S i).card = c := by
      symm
      rw [← Finset.card_range c]
      refine Finset.card_bij (fun k hk ↦ (⟨k, by have := Finset.mem_range.mp hk; omega⟩ : Fin n))
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (div_lt_iff₀ hn1r).mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hk))⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun u hu ↦ ⟨u.val, Finset.mem_range.mpr
          (Nat.lt_ceil.mpr ((div_lt_iff₀ hn1r).mp (Finset.mem_filter.mp hu).2)), rfl⟩)
    rw [hScard]
    refine ⟨by positivity, (div_le_one hnr).mpr (by exact_mod_cast (show c ≤ n by omega)), ?_⟩
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlo : t i * (n : ℝ) - 1 ≤ (c : ℝ) := by
      have hceil : t i * ((n - 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
      rw [hn1_cast] at hceil; linarith
    have hhi : (c : ℝ) ≤ t i * (n : ℝ) + 1 := by
      rcases eq_or_lt_of_le (mul_nonneg hti0 hn1r.le) with h0 | hpos
      · have hc0 : c = 0 := by simp [c, ← h0]
        rw [hc0, Nat.cast_zero]; nlinarith
      · have hlt : (c : ℝ) ≤ t i * ((n - 1 : ℕ) : ℝ) + 1 := (Nat.ceil_lt_add_one hpos.le).le
        rw [hn1_cast] at hlt; linarith
    rw [show (c : ℝ) / (n : ℝ) - t i = ((c : ℝ) - t i * (n : ℝ)) / (n : ℝ) by
        field_simp [hnr.ne'], abs_div, abs_of_pos hnr]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hnr.le
  have hMcast : (M : ℝ) = (n : ℝ) ^ d := by rw [hM, Nat.cast_pow]
  have hloc : _root_.NumberTheory.Discrepancy.localDiscrepancy (regularCubeGrid d n ∘ e)
      (_root_.NumberTheory.Discrepancy.axisBox 0 t) =
      (M : ℝ) * ((∏ i : Fin d, (((S i).card : ℝ) / (n : ℝ))) - ∏ i : Fin d, t i) := by
    rw [_root_.NumberTheory.Discrepancy.localDiscrepancy_def, hpc,
      _root_.NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ ht.1 i), Nat.cast_prod,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hMcast]
    field_simp [hnr.ne']
  dsimp only
  rw [hloc, abs_mul, abs_of_pos hMr, mul_comm ((d : ℝ) / (n : ℝ)) (M : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hMr.le
  exact (abs_prod_sub_prod_le_sum Finset.univ
    (fun i _ ↦ (hcoord i).1) (fun i _ ↦ (hcoord i).2.1)
    (fun i _ ↦ ht.1 i) (fun i _ ↦ ht.2 i)).trans
    ((Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2).trans_eq (by simp [div_eq_mul_inv]))

/-- Canonical `Fin (n ^ d)`-indexed regular $n$-point cube grid on $[0, 1]^d$. -/
noncomputable def regularCubeGridFin (d n : ℕ) : Fin (n ^ d) → Fin d → ℝ :=
  regularCubeGrid d n ∘ (Fintype.equivFinOfCardEq (by simp)).symm

theorem regularCubeGridFin_def (d n : ℕ) :
    regularCubeGridFin d n =
      regularCubeGrid d n ∘ (Fintype.equivFinOfCardEq (by simp)).symm := by rfl

/-- Every point of `regularCubeGridFin d n` lies in $[0, 1]^d$. -/
theorem regularCubeGridFin_mem_Icc (d n : ℕ) (k : Fin (n ^ d)) :
    regularCubeGridFin d n k ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  regularCubeGrid_mem_Icc d n _

/-- For $n \ge 2$, the normalized star discrepancy of `regularCubeGridFin d n` is at most
$d / n$. -/
theorem starDiscrepancy_regularCubeGridFin_le {d n : ℕ} (hn : 2 ≤ n) :
    PaperLib.NumberTheory.Discrepancy.starDiscrepancy (regularCubeGridFin d n) ≤
      (d : ℝ) / (n : ℝ) :=
  starDiscrepancy_regularCubeGrid_comp_equiv hn (Fintype.equivFinOfCardEq (by simp)).symm

/-- As $n \to \infty$, the normalized star discrepancy of `regularCubeGridFin d n` tends to $0$. -/
theorem tendsto_starDiscrepancy_regularCubeGridFin_zero (d : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ PaperLib.NumberTheory.Discrepancy.starDiscrepancy (regularCubeGridFin d n))
      Filter.atTop (nhds 0) :=
  squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ PaperLib.NumberTheory.Discrepancy.starDiscrepancy_nonneg _)
    ((Filter.eventually_ge_atTop 2).mono fun _ hn ↦ starDiscrepancy_regularCubeGridFin_le hn)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Rank-$1$ lattice rule point $x_i = \{((i + 1) \cdot z) / N\} \in [0, 1)^s$ for `i : Fin N` and
generating vector `z : Fin s → ℕ`. -/
noncomputable def rankOneLatticePoint {s : ℕ} (N : ℕ) (z : Fin s → ℕ) (i : Fin N) : Fin s → ℝ :=
  fun j ↦ Int.fract ((((i.val + 1 : ℕ) * z j : ℕ) : ℝ) / (N : ℝ))

theorem rankOneLatticePoint_def {s : ℕ} (N : ℕ) (z : Fin s → ℕ) (i : Fin N) :
    rankOneLatticePoint N z i =
      fun j ↦ Int.fract ((((i.val + 1 : ℕ) * z j : ℕ) : ℝ) / (N : ℝ)) := by rfl

@[simp, grind =] theorem rankOneLatticePoint_apply {s : ℕ} (N : ℕ) (z : Fin s → ℕ) (i : Fin N)
    (j : Fin s) :
    rankOneLatticePoint N z i j = Int.fract ((((i.val + 1 : ℕ) * z j : ℕ) : ℝ) / (N : ℝ)) := by
  rfl

/-- Every coordinate of `rankOneLatticePoint N z i` lies in $[0, 1)$. -/
theorem rankOneLatticePoint_mem_Ico {s : ℕ} (N : ℕ) (z : Fin s → ℕ) (i : Fin N) (j : Fin s) :
    rankOneLatticePoint N z i j ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Korobov generating vector $z_j = \alpha^j$ (`j : Fin s`). -/
def korobovGenVec (s α : ℕ) (j : Fin s) : ℕ := α ^ j.val

theorem korobovGenVec_def (s α : ℕ) : korobovGenVec s α = fun j : Fin s ↦ α ^ j.val := by rfl

@[simp, grind =] theorem korobovGenVec_apply (s α : ℕ) (j : Fin s) :
    korobovGenVec s α j = α ^ j.val := by rfl

/-- $N$-point Korobov rank-$1$ lattice configuration generated by `(1, α, α², ..., α^{s-1})`. -/
noncomputable def korobovLatticePoint (N s α : ℕ) : Fin N → Fin s → ℝ :=
  rankOneLatticePoint N (korobovGenVec s α)

theorem korobovLatticePoint_def (N s α : ℕ) :
    korobovLatticePoint N s α = rankOneLatticePoint N (korobovGenVec s α) := by rfl

@[simp, grind =] theorem korobovLatticePoint_apply (N s α : ℕ) (i : Fin N) (j : Fin s) :
    korobovLatticePoint N s α i j =
      Int.fract ((((i.val + 1 : ℕ) * α ^ j.val : ℕ) : ℝ) / (N : ℝ)) := by rfl

/-- Sloan--Joe maximal-rank lattice configuration $\{(i + 1) z / \ell + k / r\} \in [0, 1)^s$
indexed by `idx : Fin ℓ × (Fin s → Fin r)`. -/
noncomputable def maximalRankLatticePoint {s : ℕ} (ℓ r : ℕ) (z : Fin s → ℕ)
    (idx : Fin ℓ × (Fin s → Fin r)) : Fin s → ℝ :=
  fun j ↦ Int.fract (((((idx.1.val + 1 : ℕ) * z j : ℕ) : ℝ) / (ℓ : ℝ)) +
    (((idx.2 j).val : ℝ) / (r : ℝ)))

theorem maximalRankLatticePoint_def {s : ℕ} (ℓ r : ℕ) (z : Fin s → ℕ)
    (idx : Fin ℓ × (Fin s → Fin r)) :
    maximalRankLatticePoint ℓ r z idx =
      fun j ↦ Int.fract (((((idx.1.val + 1 : ℕ) * z j : ℕ) : ℝ) / (ℓ : ℝ)) +
        (((idx.2 j).val : ℝ) / (r : ℝ))) := by rfl

@[simp, grind =] theorem maximalRankLatticePoint_apply {s : ℕ} (ℓ r : ℕ) (z : Fin s → ℕ)
    (idx : Fin ℓ × (Fin s → Fin r)) (j : Fin s) :
    maximalRankLatticePoint ℓ r z idx j =
      Int.fract (((((idx.1.val + 1 : ℕ) * z j : ℕ) : ℝ) / (ℓ : ℝ)) +
        (((idx.2 j).val : ℝ) / (r : ℝ))) := by rfl

/-- Every coordinate of `maximalRankLatticePoint ℓ r z idx` lies in $[0, 1)$. -/
theorem maximalRankLatticePoint_mem_Ico {s : ℕ} (ℓ r : ℕ) (z : Fin s → ℕ)
    (idx : Fin ℓ × (Fin s → Fin r)) (j : Fin s) :
    maximalRankLatticePoint ℓ r z idx j ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Total point count $\ell r^s$ of the maximal-rank lattice index type
`Fin ℓ × (Fin s → Fin r)`. -/
theorem card_maximalRankLatticeIdx (s ℓ r : ℕ) :
    Fintype.card (Fin ℓ × (Fin s → Fin r)) = ℓ * r ^ s := by simp

/-- At $r = 1$, `maximalRankLatticePoint ℓ 1 z idx` reduces to `rankOneLatticePoint ℓ z idx.1`. -/
theorem maximalRankLatticePoint_one_eq_rankOneLatticePoint {s : ℕ} (ℓ : ℕ) (z : Fin s → ℕ)
    (idx : Fin ℓ × (Fin s → Fin 1)) :
    maximalRankLatticePoint ℓ 1 z idx = rankOneLatticePoint ℓ z idx.1 := by
  ext j; simp

private lemma fract_natCast_div_eq_mod_div {M D : ℕ} (hD : 1 ≤ D) :
    Int.fract ((M : ℝ) / (D : ℝ)) = ((M % D : ℕ) : ℝ) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, (div_lt_one hDpos).mpr (by exact_mod_cast Nat.mod_lt M (by omega)),
    ((M / D : ℕ) : ℤ), ?_⟩
  have hdiv : (D : ℝ) * ((M / D : ℕ) : ℝ) + ((M % D : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.div_add_mod M D
  rw [Int.cast_natCast]; field_simp [hDpos.ne']; linarith

private lemma maximalRankLatticePoint_eq_mod_div {s ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (z : Fin s → ℕ) (idx : Fin ℓ × (Fin s → Fin r)) (j : Fin s) :
    maximalRankLatticePoint ℓ r z idx j =
      ((((((idx.1.val + 1) * z j * r + (idx.2 j).val * ℓ) % (ℓ * r) : ℕ) : ℝ)) /
        ((ℓ * r : ℕ) : ℝ)) := by
  have hℓr : 1 ≤ ℓ * r := Nat.mul_pos hℓ hr
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hadd : ((((idx.1.val + 1 : ℕ) * z j : ℕ) : ℝ) / (ℓ : ℝ)) +
      (((idx.2 j).val : ℝ) / (r : ℝ)) =
      ((((idx.1.val + 1) * z j * r + (idx.2 j).val * ℓ : ℕ) : ℝ) / ((ℓ * r : ℕ) : ℝ)) := by
    push_cast; field_simp [hℓ_ne, hr_ne]
  rw [maximalRankLatticePoint_apply, hadd, fract_natCast_div_eq_mod_div hℓr]

private def crtResidueMap {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (z₀ : ℕ)
    (p : Fin ℓ × Fin r) : Fin (ℓ * r) :=
  ⟨((p.1.val + 1) * z₀ * r + p.2.val * ℓ) % (ℓ * r), Nat.mod_lt _ (Nat.mul_pos hℓ hr)⟩

private noncomputable def crtResidueEquiv {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {z₀ : ℕ}
    (hcop_r : Nat.Coprime r ℓ) (hcop_z : Nat.Coprime z₀ ℓ) :
    Fin ℓ × Fin r ≃ Fin (ℓ * r) :=
  Equiv.ofBijective (crtResidueMap hℓ hr z₀) <|
    (Fintype.bijective_iff_injective_and_card (crtResidueMap hℓ hr z₀)).mpr ⟨by
      intro p₁ p₂ hp
      have hmod_ℓr : ((p₁.1.val + 1) * z₀ * r + p₁.2.val * ℓ) ≡
          ((p₂.1.val + 1) * z₀ * r + p₂.2.val * ℓ) [MOD ℓ * r] := congrArg Fin.val hp
      have hmul_r (p : Fin ℓ × Fin r) :
          ((p.1.val + 1) * z₀ * r + p.2.val * ℓ) % r = (p.2.val * ℓ) % r := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      have hu_mod : p₁.2.val * ℓ ≡ p₂.2.val * ℓ [MOD r] := by
        change (p₁.2.val * ℓ) % r = (p₂.2.val * ℓ) % r
        rw [← hmul_r p₁, ← hmul_r p₂]; exact hmod_ℓr.of_dvd (dvd_mul_left r ℓ)
      have hu_eq : p₁.2 = p₂.2 := Fin.ext (by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt p₁.2.isLt, Nat.mod_eq_of_lt p₂.2.isLt] using
          Nat.ModEq.cancel_right_of_coprime hcop_r hu_mod)
      have hmul_ℓ (p : Fin ℓ × Fin r) :
          ((p.1.val + 1) * z₀ * r + p.2.val * ℓ) % ℓ = ((p.1.val + 1) * (z₀ * r)) % ℓ := by
        rw [mul_assoc, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
      have hi_mod : (p₁.1.val + 1) * (z₀ * r) ≡ (p₂.1.val + 1) * (z₀ * r) [MOD ℓ] := by
        change ((p₁.1.val + 1) * (z₀ * r)) % ℓ = ((p₂.1.val + 1) * (z₀ * r)) % ℓ
        rw [← hmul_ℓ p₁, ← hmul_ℓ p₂]; exact hmod_ℓr.of_dvd (dvd_mul_right ℓ r)
      have hi1 := Nat.ModEq.cancel_right_of_coprime (hcop_z.mul_left hcop_r).symm hi_mod
      have hi0 := Nat.ModEq.add_right_cancel' 1 hi1
      exact Prod.ext (Fin.ext (by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt p₁.1.isLt, Nat.mod_eq_of_lt p₂.1.isLt] using hi0)) hu_eq,
      by simp⟩

private lemma crtResidueEquiv_apply_val {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) {z₀ : ℕ}
    (hcop_r : Nat.Coprime r ℓ) (hcop_z : Nat.Coprime z₀ ℓ) (p : Fin ℓ × Fin r) :
    (crtResidueEquiv hℓ hr hcop_r hcop_z p).val =
      ((p.1.val + 1) * z₀ * r + p.2.val * ℓ) % (ℓ * r) := rfl

/-- For $\ell \ge 1$, $r \ge 1$, `j : Fin s`, and any index `idx : Fin ℓ × (Fin s → Fin r)`, there
exists a unique `c : Fin (ℓ * r)` such that
`maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / (ℓ * r)`. -/
theorem existsUnique_maximalRankLatticePoint_coord_eq {s ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (z : Fin s → ℕ) (idx : Fin ℓ × (Fin s → Fin r)) (j : Fin s) :
    ∃! c : Fin (ℓ * r),
      maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ) := by
  have hℓr : 0 < ℓ * r := Nat.mul_pos hℓ hr
  have hℓr_ne : ((ℓ * r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hℓr.ne'
  refine ⟨⟨((idx.1.val + 1) * z j * r + (idx.2 j).val * ℓ) % (ℓ * r), Nat.mod_lt _ hℓr⟩,
    maximalRankLatticePoint_eq_mod_div hℓ hr z idx j, fun c hc ↦ ?_⟩
  rw [maximalRankLatticePoint_eq_mod_div hℓ hr z idx j] at hc
  have hval : (c.val : ℝ) =
      ((((idx.1.val + 1) * z j * r + (idx.2 j).val * ℓ) % (ℓ * r) : ℕ) : ℝ) :=
    (div_left_inj₀ hℓr_ne).mp hc.symm
  exact Fin.ext (Nat.cast_injective hval)

/-- **Sloan--Joe Chinese Remainder Projection Multiplicity Theorem**: for $\ell \ge 1$, $r \ge 1$,
`j : Fin s`, $\gcd(r, \ell) = 1$, and $\gcd(z_j, \ell) = 1$, every grid value
`c / (ℓ * r)` (`c : Fin (ℓ * r)`) is attained by `maximalRankLatticePoint ℓ r z · j` with exact
multiplicity $r^{s - 1}$. -/
theorem card_fiber_maximalRankLatticePoint_eq {s ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    {z : Fin s → ℕ} {j : Fin s} (hcop_r : Nat.Coprime r ℓ) (hcop_z : Nat.Coprime (z j) ℓ)
    (c : Fin (ℓ * r))
    [Fintype {idx : Fin ℓ × (Fin s → Fin r) //
      maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)}] :
    Fintype.card {idx : Fin ℓ × (Fin s → Fin r) //
      maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)} = r ^ (s - 1) := by
  classical
  have hℓr : 0 < ℓ * r := Nat.mul_pos hℓ hr
  have hℓr_ne : ((ℓ * r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hℓr.ne'
  let eCRT := crtResidueEquiv hℓ hr hcop_r hcop_z
  let p₀ : Fin ℓ × Fin r := eCRT.symm c
  have hiff : ∀ idx : Fin ℓ × (Fin s → Fin r),
      (maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)) ↔
        idx.1 = p₀.1 ∧ idx.2 j = p₀.2 := fun idx ↦ by
    rw [maximalRankLatticePoint_eq_mod_div hℓ hr z idx j, div_left_inj₀ hℓr_ne, Nat.cast_inj]
    have hcrt_eq : ((idx.1.val + 1) * z j * r + (idx.2 j).val * ℓ) % (ℓ * r) = c.val ↔
        eCRT (idx.1, idx.2 j) = c := by
      rw [← crtResidueEquiv_apply_val hℓ hr hcop_r hcop_z (idx.1, idx.2 j), Fin.ext_iff]
    rw [hcrt_eq, ← eCRT.eq_symm_apply, Prod.ext_iff]
  let eFiber : {idx : Fin ℓ × (Fin s → Fin r) //
      maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)} ≃
      {k : Fin s → Fin r // k j = p₀.2} :=
    { toFun := fun ⟨idx, h⟩ ↦ ⟨idx.2, ((hiff idx).mp h).2⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨(p₀.1, k), (hiff (p₀.1, k)).mpr ⟨rfl, hk⟩⟩
      left_inv := fun ⟨⟨i, k⟩, h⟩ ↦ by
        obtain ⟨hi, _⟩ := (hiff (i, k)).mp h
        subst hi; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eFiber, card_pi_coord_eq j p₀.2, Fintype.card_fin]

/-- Under the hypotheses of `card_fiber_maximalRankLatticePoint_eq`, the $j$-th coordinate image of
`maximalRankLatticePoint ℓ r z` equals `{c / (ℓ * r) | c : Fin (ℓ * r)}`. -/
theorem range_maximalRankLatticePoint_coord_eq {s ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    {z : Fin s → ℕ} {j : Fin s} (hcop_r : Nat.Coprime r ℓ) (hcop_z : Nat.Coprime (z j) ℓ) :
    {maximalRankLatticePoint ℓ r z idx j | idx : Fin ℓ × (Fin s → Fin r)} =
      {(c.val : ℝ) / ((ℓ * r : ℕ) : ℝ) | c : Fin (ℓ * r)} := by
  classical
  ext x; constructor
  · rintro ⟨idx, rfl⟩
    obtain ⟨c, hc, _⟩ := existsUnique_maximalRankLatticePoint_coord_eq hℓ hr z idx j
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    have hcard : 0 < Fintype.card {idx : Fin ℓ × (Fin s → Fin r) //
        maximalRankLatticePoint ℓ r z idx j = (c.val : ℝ) / ((ℓ * r : ℕ) : ℝ)} := by
      rw [card_fiber_maximalRankLatticePoint_eq hℓ hr hcop_r hcop_z c]
      exact pow_pos (by omega) (s - 1)
    obtain ⟨⟨idx, hidx⟩⟩ := Fintype.card_pos_iff.mp hcard
    exact ⟨idx, hidx⟩

/-- For $N \ge 1$, if $\gcd(z_j, N) = 1$ for every coordinate `j : Fin s`, then
`rankOneLatticePoint N z` is fully projection regular. -/
theorem isFullyProjectionRegular_rankOneLatticePoint {s N : ℕ} {z : Fin s → ℕ}
    (hN : 1 ≤ N) (hz : ∀ j : Fin s, Nat.Coprime (z j) N) :
    IsFullyProjectionRegular (rankOneLatticePoint N z) := by
  intro j i₁ i₂ h
  have h1 := maximalRankLatticePoint_one_eq_rankOneLatticePoint N z (i₁, fun _ ↦ 0)
  have h2 := maximalRankLatticePoint_one_eq_rankOneLatticePoint N z (i₂, fun _ ↦ 0)
  have hmax : maximalRankLatticePoint N 1 z (i₁, fun _ ↦ 0) j =
      maximalRankLatticePoint N 1 z (i₂, fun _ ↦ 0) j := by
    simpa [h1, h2] using h
  rw [maximalRankLatticePoint_eq_mod_div hN le_rfl,
    maximalRankLatticePoint_eq_mod_div hN le_rfl] at hmax
  have hN_ne : ((N * 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N * 1 ≠ 0 by omega)
  have hmod : (((i₁.val + 1) * z j * 1 + 0 * N) % (N * 1)) =
      (((i₂.val + 1) * z j * 1 + 0 * N) % (N * 1)) :=
    Nat.cast_injective ((div_left_inj₀ hN_ne).mp hmax)
  let eCRT := crtResidueEquiv hN le_rfl (Nat.coprime_one_left N) (hz j)
  have heq : eCRT (i₁, 0) = eCRT (i₂, 0) := Fin.ext hmod
  exact congrArg Prod.fst (eCRT.injective heq)

/-- For $N \ge 1$ and $\gcd(\alpha, N) = 1$, the Korobov lattice rule `korobovLatticePoint N s α`
is fully projection regular. -/
theorem isFullyProjectionRegular_korobovLatticePoint {N s α : ℕ}
    (hN : 1 ≤ N) (hα : Nat.Coprime α N) :
    IsFullyProjectionRegular (korobovLatticePoint N s α) :=
  isFullyProjectionRegular_rankOneLatticePoint hN fun j ↦ hα.pow_left j.val

/-- For $N \ge 1$ and $\gcd(z_j, N) = 1$, the $j$-th coordinate image of `rankOneLatticePoint N z`
equals `{k / N | k : Fin N}`. -/
theorem range_rankOneLatticePoint_coord_eq {s N : ℕ} {z : Fin s → ℕ}
    (hN : 1 ≤ N) {j : Fin s} (hz : Nat.Coprime (z j) N) :
    {rankOneLatticePoint N z i j | i : Fin N} = {(k.val : ℝ) / (N : ℝ) | k : Fin N} := by
  have hmax := range_maximalRankLatticePoint_coord_eq hN le_rfl (Nat.coprime_one_left N) hz
  ext x; constructor
  · rintro ⟨i, rfl⟩
    have hmem : maximalRankLatticePoint N 1 z (i, fun _ ↦ 0) j ∈
        {maximalRankLatticePoint N 1 z idx j | idx : Fin N × (Fin s → Fin 1)} := ⟨_, rfl⟩
    rw [hmax] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨⟨c.val, by have := c.isLt; omega⟩, ?_⟩
    simpa [maximalRankLatticePoint_one_eq_rankOneLatticePoint] using hc
  · rintro ⟨k, rfl⟩
    have hmem : (k.val : ℝ) / ((N * 1 : ℕ) : ℝ) ∈
        {(c.val : ℝ) / ((N * 1 : ℕ) : ℝ) | c : Fin (N * 1)} :=
      ⟨⟨k.val, by have := k.isLt; omega⟩, rfl⟩
    rw [← hmax] at hmem
    obtain ⟨idx, hidx⟩ := hmem
    refine ⟨idx.1, ?_⟩
    simpa [maximalRankLatticePoint_one_eq_rankOneLatticePoint] using hidx

/-- Sharpness witness: when $\gcd(z_j, N) \ne 1$, `rankOneLatticePoint N z` need not be fully
projection regular (`N = 4`, `s = 1`, `z = fun _ ↦ 2`). -/
theorem not_isFullyProjectionRegular_rankOneLatticePoint_four_two :
    ¬ IsFullyProjectionRegular (rankOneLatticePoint 4 (fun _ : Fin 1 ↦ 2)) := by
  intro h
  have hinj := h 0
  have heq : rankOneLatticePoint 4 (fun _ : Fin 1 ↦ 2) (0 : Fin 4) 0 =
      rankOneLatticePoint 4 (fun _ : Fin 1 ↦ 2) (2 : Fin 4) 0 := by
    rw [rankOneLatticePoint_apply, rankOneLatticePoint_apply]
    norm_num
  have hfin := hinj heq
  exact absurd (congrArg Fin.val hfin) (by decide)

end PaperLib.Quadrature
