module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete Kolmogorov Widths, Cumulative Singular Ratios, and Reference-Aligned Snapshots

Numerical analysis infrastructure for discrete $\ell^2$-snapshot Kolmogorov $R$-widths,
dimension-free cumulative singular-value truncation bounds, the orthogonal-pulse slow-decay
barrier, and reference-alignment reduction bounds motivating shifted Proper Orthogonal
Decomposition (shifted POD):

1. **Discrete subspace projection residual**: `discreteSubspaceResidualSq` via
   `Submodule.starProjection`, boundary values, Pythagorean decomposition, vanishing
   characterization, best-approximation optimality, and subspace antitonicity.
2. **Snapshot matrix and discrete Kolmogorov $R$-width**: `snapshotMatrix`,
   `snapshotSingularValues`, Frobenius and singular-value square-sum identities,
   `discreteKolmogorovWidth`, `relativeDiscreteKolmogorovWidth`, Grassmannian equality over
   `Module.finrank ℝ W = R`, comparison with `Metric.kolmogorovWidth`, and Mirsky–Eckart–Young
   subspace attainment via `Matrix.truncatedSVD`.
3. **Cumulative singular-value bound and orthogonal-pulse barrier**: universal bound
   `tail_sq_div_le_one_sub_podEnergyRatio` by `1 - podEnergyRatio σ R`, consequences for
   `relativeDiscreteKolmogorovWidth`, and exact widths `c * √(M - R)` and `√(1 - R / M)` for
   pairwise orthogonal equal-norm snapshots.
4. **Reference-alignment loss and shifted-snapshot bounds**: `refAlignmentLoss`, vanishing iff
   constant, reference-snapshot erase identity, rank-one span bounds on discrete Kolmogorov
   widths, collinear vanishing, and positive/negative benchmarks on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations (in `PaperLib.ReducedOrder`)

- Subspace residual: `discreteSubspaceResidualSq`,
  `discreteSubspaceResidualSq_add_sum_norm_starProjection_sq`,
  `discreteSubspaceResidualSq_eq_zero_iff`, `discreteSubspaceResidualSq_le_sum_norm_sub_sq`,
  `discreteSubspaceResidualSq_anti`.
- Snapshot matrix & discrete $R$-width: `snapshotMatrix`, `snapshotSingularValues`,
  `frobenius_norm_snapshotMatrix_sq`, `sum_sq_singularValues_snapshotMatrix`,
  `discreteKolmogorovWidth`, `relativeDiscreteKolmogorovWidth`,
  `discreteKolmogorovWidth_eq_sInf_finrank_eq`,
  `discreteKolmogorovWidth_sq_eq_sum_sq_singularValues`,
  `relativeDiscreteKolmogorovWidth_eq_sqrt_tail_ratio`,
  `sqrt_discreteSubspaceResidualSq_range_truncatedSVD`,
  `exists_finrank_le_discreteSubspaceResidualSq_eq`,
  `discreteKolmogorovWidth_eq_zero_iff_rank_le`.
- Cumulative bound, pulse barrier & reference alignment:
  `tail_sq_div_le_one_sub_podEnergyRatio`,
  `relativeDiscreteKolmogorovWidth_sq_le_one_sub_podEnergyRatio`,
  `relativeDiscreteKolmogorovWidth_le_sqrt_of_one_sub_podEnergyRatio_le`,
  `discreteKolmogorovWidth_of_pairwise_ortho_eq_norm`,
  `relativeDiscreteKolmogorovWidth_of_pairwise_ortho_eq_norm`, `refAlignmentLoss`,
  `refAlignmentLoss_eq_zero_iff`, `refAlignmentLoss_eq_sum_erase_div`,
  `discreteKolmogorovWidth_one_le_sqrt_sum_norm_sub_sq`,
  `discreteKolmogorovWidth_le_card_mul_refAlignmentLoss`,
  `relativeDiscreteKolmogorovWidth_le_of_refAlignmentLoss`,
  `discreteKolmogorovWidth_eq_zero_of_collinear`, `unshifted_vs_aligned_pulses_fin_two`,
  `cumSingular_strict_fin_two`.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

/-! ### 1. Discrete Subspace Projection Residual -/

section SubspaceResidual

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared discrete subspace projection residual $\sum_{k \in \iota} \|U_k - P_W U_k\|^2$. -/
noncomputable def discreteSubspaceResidualSq (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] : ℝ := ∑ k, ‖U k - W.starProjection (U k)‖ ^ 2

/-- Definitional formula for `PaperLib.ReducedOrder.discreteSubspaceResidualSq`. -/
theorem discreteSubspaceResidualSq_def (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] :
    discreteSubspaceResidualSq U W = ∑ k, ‖U k - W.starProjection (U k)‖ ^ 2 := by rfl

/-- Projecting onto `⊥` leaves the full squared norm sum `∑ k, ‖U k‖ ^ 2`. -/
@[simp, grind =] theorem discreteSubspaceResidualSq_bot (U : ι → H) :
    discreteSubspaceResidualSq U (⊥ : Submodule ℝ H) = ∑ k, ‖U k‖ ^ 2 := by
  simp [discreteSubspaceResidualSq_def]

/-- Projecting onto `⊤` yields zero discrete subspace residual. -/
@[simp, grind =] theorem discreteSubspaceResidualSq_top (U : ι → H) :
    discreteSubspaceResidualSq U (⊤ : Submodule ℝ H) = 0 := by
  have htop : ∀ u : H, (⊤ : Submodule ℝ H).starProjection u = u := fun _ ↦
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  simp [discreteSubspaceResidualSq_def, htop]

/-- Nonnegativity of `PaperLib.ReducedOrder.discreteSubspaceResidualSq`. -/
theorem discreteSubspaceResidualSq_nonneg (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] : 0 ≤ discreteSubspaceResidualSq U W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_sub_eq_norm_sub_starProjection_sq_add_sq (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] (u v : H) (hv : v ∈ W) :
    ‖u - v‖ ^ 2 = ‖u - W.starProjection u‖ ^ 2 + ‖W.starProjection u - v‖ ^ 2 := by
  have horth := Submodule.starProjection_inner_eq_zero u _
    (Submodule.sub_mem W (Submodule.starProjection_apply_mem W u) hv)
  rw [show u - v = (u - W.starProjection u) + (W.starProjection u - v) by abel, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]

/-- **Pythagorean decomposition**: residual plus projected squared norm equals `∑ k, ‖U k‖ ^ 2`. -/
theorem discreteSubspaceResidualSq_add_sum_norm_starProjection_sq (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] :
    discreteSubspaceResidualSq U W + ∑ k, ‖W.starProjection (U k)‖ ^ 2 = ∑ k, ‖U k‖ ^ 2 := by
  rw [discreteSubspaceResidualSq_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa using (norm_sub_eq_norm_sub_starProjection_sq_add_sq W (U k) 0 W.zero_mem).symm

/-- The squared discrete subspace residual never exceeds `∑ k, ‖U k‖ ^ 2`. -/
theorem discreteSubspaceResidualSq_le_sum_norm_sq (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] : discreteSubspaceResidualSq U W ≤ ∑ k, ‖U k‖ ^ 2 := by
  linarith [discreteSubspaceResidualSq_add_sum_norm_starProjection_sq U W,
    Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖W.starProjection (U k)‖]

/-- Vanishing characterization: `discreteSubspaceResidualSq U W = 0 ↔ ∀ k, U k ∈ W`. -/
theorem discreteSubspaceResidualSq_eq_zero_iff (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] : discreteSubspaceResidualSq U W = 0 ↔ ∀ k, U k ∈ W := by
  rw [discreteSubspaceResidualSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h k ↦ Submodule.starProjection_eq_self_iff.mp
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))))).symm,
    fun h k _ ↦ by rw [Submodule.starProjection_eq_self_iff.mpr (h k), sub_self, norm_zero, sq,
      mul_zero]⟩

/-- **Best-approximation optimality** over any `V : ι → H` taking values in `W`. -/
theorem discreteSubspaceResidualSq_le_sum_norm_sub_sq (U : ι → H) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] {V : ι → H} (hV : ∀ k, V k ∈ W) :
    discreteSubspaceResidualSq U W ≤ ∑ k, ‖U k - V k‖ ^ 2 := by
  rw [discreteSubspaceResidualSq_def]; refine Finset.sum_le_sum fun k _ ↦ ?_
  linarith [norm_sub_eq_norm_sub_starProjection_sq_add_sq W (U k) (V k) (hV k),
    sq_nonneg ‖W.starProjection (U k) - V k‖]

/-- **Subspace antitonicity**: `W₁ ≤ W₂` implies residual monotonicity `R²(U, W₂) ≤ R²(U, W₁)`. -/
theorem discreteSubspaceResidualSq_anti (U : ι → H) {W₁ W₂ : Submodule ℝ H}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection] (hW : W₁ ≤ W₂) :
    discreteSubspaceResidualSq U W₂ ≤ discreteSubspaceResidualSq U W₁ :=
  discreteSubspaceResidualSq_le_sum_norm_sub_sq U W₂ fun k ↦
    hW (Submodule.starProjection_apply_mem W₁ (U k))
end SubspaceResidual

/-! ### 2. Snapshot Matrix and Discrete Kolmogorov $R$-Width -/

section SnapshotMatrix

/-- Snapshot matrix `S_U : Matrix m n ℝ` with entry `(i, k)` equal to `U k i`. -/
def snapshotMatrix {m n : Type*} (U : n → EuclideanSpace ℝ m) : Matrix m n ℝ := fun i k ↦ U k i

/-- Definitional formula for `PaperLib.ReducedOrder.snapshotMatrix`. -/
theorem snapshotMatrix_def {m n : Type*} (U : n → EuclideanSpace ℝ m) :
    snapshotMatrix U = fun i k ↦ U k i := by rfl

/-- Coordinate evaluation of `PaperLib.ReducedOrder.snapshotMatrix`. -/
@[simp, grind =] theorem snapshotMatrix_apply {m n : Type*} (U : n → EuclideanSpace ℝ m)
    (i : m) (k : n) : snapshotMatrix U i k = U k i := by rfl

private lemma toEuclideanLin_snapshotMatrix_apply {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (snapshotMatrix V) x = ∑ k : ι, x k • V k := by
  ext i; let ev : EuclideanSpace ℝ m →+ ℝ := ⟨⟨fun v ↦ v.ofLp i, rfl⟩, fun _ _ ↦ rfl⟩
  change (snapshotMatrix V *ᵥ x.ofLp) i = ev (∑ k : ι, x k • V k)
  rw [map_sum]; simp only [snapshotMatrix_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma toEuclideanLin_single_apply {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix m ι ℝ) (k : ι) (i : m) :
    Matrix.toEuclideanLin B (EuclideanSpace.single k 1) i = B i k := by
  simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm identity: `‖snapshotMatrix U‖ ^ 2 = ∑ k, ‖U k‖ ^ 2`. -/
theorem frobenius_norm_snapshotMatrix_sq {m n : Type*} [Fintype m] [Fintype n]
    (U : n → EuclideanSpace ℝ m) : ‖snapshotMatrix U‖ ^ 2 = ∑ k : n, ‖U k‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : m, ∑ k : n, ‖snapshotMatrix U i k‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_congr rfl fun _ _ ↦
    Real.rpow_natCast _ 2).trans (EuclideanSpace.norm_sq_eq (U k)).symm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_snapshotMatrix_sub_sq {m n : Type*} [Fintype m] [Fintype n]
    (U V : n → EuclideanSpace ℝ m) :
    ‖snapshotMatrix U - snapshotMatrix V‖ ^ 2 = ∑ k : n, ‖U k - V k‖ ^ 2 := by
  rw [show snapshotMatrix U - snapshotMatrix V = snapshotMatrix (fun k ↦ U k - V k) by ext; simp,
    frobenius_norm_snapshotMatrix_sq]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Nonincreasing singular values of `snapshotMatrix U` on `Fin (min (card n) (card m))`. -/
noncomputable def snapshotSingularValues (U : n → EuclideanSpace ℝ m) :
    Fin (min (Fintype.card n) (Fintype.card m)) → ℝ :=
  fun j ↦ (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j

/-- Definitional formula for `PaperLib.ReducedOrder.snapshotSingularValues`. -/
theorem snapshotSingularValues_def (U : n → EuclideanSpace ℝ m) :
    snapshotSingularValues U = fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
      (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j := by rfl

/-- Evaluation of `PaperLib.ReducedOrder.snapshotSingularValues` at index `j`. -/
@[simp, grind =] theorem snapshotSingularValues_apply (U : n → EuclideanSpace ℝ m)
    (j : Fin (min (Fintype.card n) (Fintype.card m))) :
    snapshotSingularValues U j =
      (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j := by rfl

/-- **Singular-value energy identity**: `∑ j, σ_j(snapshotMatrix U) ^ 2 = ∑ k, ‖U k‖ ^ 2`. -/
theorem sum_sq_singularValues_snapshotMatrix (U : n → EuclideanSpace ℝ m) :
    ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
        ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2 = ∑ k : n, ‖U k‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have h := (snapshotMatrix U).frobenius_norm_sub_truncatedSVD_sq 0
  rw [Matrix.truncatedSVD_zero, sub_zero, frobenius_norm_snapshotMatrix_sq,
    Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _)] at h; exact h.symm

end SnapshotMatrix

section DiscreteKolmogorovWidth

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Discrete ($\ell^2$-snapshot) Kolmogorov $R$-width of `U : ι → EuclideanSpace ℝ m`. -/
noncomputable def discreteKolmogorovWidth (U : ι → EuclideanSpace ℝ m) (R : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ m),
    Module.finrank ℝ W ≤ R ∧ r = Real.sqrt (discreteSubspaceResidualSq U W)}

/-- Definitional formula for `PaperLib.ReducedOrder.discreteKolmogorovWidth`. -/
theorem discreteKolmogorovWidth_def (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    discreteKolmogorovWidth U R = sInf {r : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ m),
      Module.finrank ℝ W ≤ R ∧ r = Real.sqrt (discreteSubspaceResidualSq U W)} := by rfl

/-- Relative discrete Kolmogorov $R$-width `discreteKolmogorovWidth U R / √(∑ k, ‖U k‖ ^ 2)`. -/
noncomputable def relativeDiscreteKolmogorovWidth (U : ι → EuclideanSpace ℝ m) (R : ℕ) : ℝ :=
  discreteKolmogorovWidth U R / Real.sqrt (∑ k, ‖U k‖ ^ 2)

/-- Definitional formula for `PaperLib.ReducedOrder.relativeDiscreteKolmogorovWidth`. -/
theorem relativeDiscreteKolmogorovWidth_def (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    relativeDiscreteKolmogorovWidth U R =
      discreteKolmogorovWidth U R / Real.sqrt (∑ k, ‖U k‖ ^ 2) := by rfl

private lemma bddBelow_widthSet (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    BddBelow {r : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ m),
      Module.finrank ℝ W ≤ R ∧ r = Real.sqrt (discreteSubspaceResidualSq U W)} :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _⟩

/-- Nonnegativity of `PaperLib.ReducedOrder.discreteKolmogorovWidth`. -/
theorem discreteKolmogorovWidth_nonneg (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    0 ≤ discreteKolmogorovWidth U R := Real.sInf_nonneg <| by rintro _ ⟨_, -, rfl⟩; positivity

/-- Nonnegativity of `PaperLib.ReducedOrder.relativeDiscreteKolmogorovWidth`. -/
theorem relativeDiscreteKolmogorovWidth_nonneg (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    0 ≤ relativeDiscreteKolmogorovWidth U R :=
  div_nonneg (discreteKolmogorovWidth_nonneg U R) (Real.sqrt_nonneg _)

/-- Every subspace `W` with `Module.finrank ℝ W ≤ R` bounds `discreteKolmogorovWidth U R` above. -/
theorem discreteKolmogorovWidth_le_of_finrank_le (U : ι → EuclideanSpace ℝ m) {R : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ m)} (hW : Module.finrank ℝ W ≤ R) :
    discreteKolmogorovWidth U R ≤ Real.sqrt (discreteSubspaceResidualSq U W) :=
  csInf_le (bddBelow_widthSet U R) ⟨W, hW, rfl⟩

/-- Greatest-lower-bound characterization of `discreteKolmogorovWidth U R`. -/
theorem le_discreteKolmogorovWidth_iff (U : ι → EuclideanSpace ℝ m) {R : ℕ} {c : ℝ} :
    c ≤ discreteKolmogorovWidth U R ↔ ∀ W : Submodule ℝ (EuclideanSpace ℝ m),
      Module.finrank ℝ W ≤ R → c ≤ Real.sqrt (discreteSubspaceResidualSq U W) := by
  rw [discreteKolmogorovWidth_def, le_csInf_iff (bddBelow_widthSet U R)
    ⟨_, (⊥ : Submodule ℝ (EuclideanSpace ℝ m)), by simp, rfl⟩]
  exact ⟨fun h W hW ↦ h _ ⟨W, hW, rfl⟩, by rintro h _ ⟨W, hW, rfl⟩; exact h W hW⟩

/-- `discreteKolmogorovWidth U` is antitone in `R`. -/
theorem discreteKolmogorovWidth_anti (U : ι → EuclideanSpace ℝ m) :
    Antitone (discreteKolmogorovWidth U) := fun _ _ hle ↦ (le_discreteKolmogorovWidth_iff U).mpr
  fun _ hW ↦ discreteKolmogorovWidth_le_of_finrank_le U (hW.trans hle)

/-- `relativeDiscreteKolmogorovWidth U` is antitone in `R`. -/
theorem relativeDiscreteKolmogorovWidth_anti (U : ι → EuclideanSpace ℝ m) :
    Antitone (relativeDiscreteKolmogorovWidth U) := fun _ _ hle ↦
  div_le_div_of_nonneg_right (discreteKolmogorovWidth_anti U hle) (Real.sqrt_nonneg _)

/-- At `R = 0`, `discreteKolmogorovWidth U 0 = √(∑ k, ‖U k‖ ^ 2)`. -/
@[simp, grind =] theorem discreteKolmogorovWidth_zero (U : ι → EuclideanSpace ℝ m) :
    discreteKolmogorovWidth U 0 = Real.sqrt (∑ k, ‖U k‖ ^ 2) := by
  refine le_antisymm ?_ ((le_discreteKolmogorovWidth_iff U).mpr fun W hW ↦ ?_)
  · simpa using discreteKolmogorovWidth_le_of_finrank_le U
      (W := (⊥ : Submodule ℝ (EuclideanSpace ℝ m))) (by simp)
  · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW); subst hbot; simp

private lemma sum_norm_sq_pos_of_exists_ne_zero {U : ι → EuclideanSpace ℝ m} (hU : ∃ k, U k ≠ 0) :
    0 < ∑ k, ‖U k‖ ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := hU
  exact Finset.sum_pos' (fun k _ ↦ sq_nonneg ‖U k‖)
    ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩

/-- At `R = 0`, `relativeDiscreteKolmogorovWidth U 0 = 1` when some snapshot is nonzero. -/
theorem relativeDiscreteKolmogorovWidth_zero {U : ι → EuclideanSpace ℝ m} (hU : ∃ k, U k ≠ 0) :
    relativeDiscreteKolmogorovWidth U 0 = 1 := by
  rw [relativeDiscreteKolmogorovWidth_def, discreteKolmogorovWidth_zero,
    div_self (Real.sqrt_pos.mpr (sum_norm_sq_pos_of_exists_ne_zero hU)).ne']

/-- For every `R`, `relativeDiscreteKolmogorovWidth U R ≤ 1`. -/
theorem relativeDiscreteKolmogorovWidth_le_one (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    relativeDiscreteKolmogorovWidth U R ≤ 1 := by
  rw [relativeDiscreteKolmogorovWidth_def]
  have hle := (discreteKolmogorovWidth_anti U (Nat.zero_le R)).trans_eq
    (discreteKolmogorovWidth_zero U)
  rcases (Real.sqrt_nonneg (∑ k, ‖U k‖ ^ 2)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr hle

private lemma exists_superset_finrank_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : ∀ (k : ℕ) (W : Submodule ℝ E) {R : ℕ},
      R - Module.finrank ℝ W = k → Module.finrank ℝ W ≤ R → R ≤ Module.finrank ℝ E →
        ∃ W' : Submodule ℝ E, W ≤ W' ∧ Module.finrank ℝ W' = R
  | 0, W, _, hk, hWR, _ => ⟨W, le_rfl, by omega⟩
  | k + 1, W, R, hk, hWR, hRE => by
      have hne_top : W ≠ ⊤ := fun htop ↦ by
        have hlt : Module.finrank ℝ W < Module.finrank ℝ E := by omega
        exact lt_irrefl _ (htop ▸ finrank_top ℝ E ▸ hlt)
      have ⟨v, hv⟩ : ∃ v : E, v ∉ W := by
        by_contra h_all; push Not at h_all; exact hne_top (eq_top_iff.mpr fun v _ ↦ h_all v)
      have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
      let L : Submodule ℝ E := Submodule.span ℝ {v}
      have hdisj : Disjoint W L := Submodule.disjoint_def.mpr fun x hxW hxL ↦ by
        rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
        rcases eq_or_ne c 0 with rfl | hc; · simp
        exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hxW) hv
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W L
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hgrass
      obtain ⟨W', hW', hfinW'⟩ :=
        exists_superset_finrank_eq k (W ⊔ L) (R := R) (by omega) (by omega) hRE
      exact ⟨W', le_sup_left.trans hW', hfinW'⟩

/-- **Exact Grassmannian characterization**: whenever `R ≤ Fintype.card m`, the infimum over
`Module.finrank ℝ W ≤ R` equals the infimum over `Module.finrank ℝ W = R`. -/
theorem discreteKolmogorovWidth_eq_sInf_finrank_eq (U : ι → EuclideanSpace ℝ m) {R : ℕ}
    (hR : R ≤ Fintype.card m) : discreteKolmogorovWidth U R =
      sInf {r : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ m),
        Module.finrank ℝ W = R ∧ r = Real.sqrt (discreteSubspaceResidualSq U W)} := by
  have hRE : R ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := by simpa [finrank_euclideanSpace] using hR
  set S_eq := {r : ℝ | ∃ W : Submodule ℝ (EuclideanSpace ℝ m),
    Module.finrank ℝ W = R ∧ r = Real.sqrt (discreteSubspaceResidualSq U W)}
  obtain ⟨W₀, -, hW₀⟩ := exists_superset_finrank_eq (R - Module.finrank ℝ (⊥ : Submodule ℝ _))
    (⊥ : Submodule ℝ (EuclideanSpace ℝ m)) rfl (by simp) hRE
  have hbdd : BddBelow S_eq := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine le_antisymm (le_csInf ⟨_, W₀, hW₀, rfl⟩ fun _ ⟨W, hW, hr⟩ ↦
    hr ▸ discreteKolmogorovWidth_le_of_finrank_le U hW.le)
    ((le_discreteKolmogorovWidth_iff U).mpr fun W hW ↦ ?_)
  obtain ⟨W', hWW', hfinW'⟩ := exists_superset_finrank_eq (R - Module.finrank ℝ W) W rfl hW hRE
  exact (csInf_le hbdd ⟨W', hfinW', rfl⟩).trans
    (Real.sqrt_le_sqrt (discreteSubspaceResidualSq_anti U hWW'))

/-- Worst-case subset Kolmogorov $R$-width of `Set.range U` is at most
`discreteKolmogorovWidth U R`. -/
theorem kolmogorovWidth_range_le_discreteKolmogorovWidth (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    Metric.kolmogorovWidth ℝ (Set.range U) R ≤ discreteKolmogorovWidth U R :=
  (le_discreteKolmogorovWidth_iff U).mpr fun W hW ↦ by
    have hrank : Module.rank ℝ W ≤ R := by rw [← Module.finrank_eq_rank]; exact_mod_cast hW
    simpa [discreteSubspaceResidualSq_def] using
      Metric.kolmogorovWidth_range_le_sqrt_sum_norm_sub_starProjection_sq U hrank

section EckartYoungWidth

variable [DecidableEq ι]

/-- Dimension bound: the range of `(snapshotMatrix U).truncatedSVD R` has `finrank ≤ R`. -/
theorem finrank_range_truncatedSVD_snapshotMatrix_le (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    Module.finrank ℝ
      (LinearMap.range (Matrix.toEuclideanLin ((snapshotMatrix U).truncatedSVD R))) ≤ R := by
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (snapshotMatrix U).rank_truncatedSVD_le R

private lemma discreteSubspaceResidualSq_range_truncatedSVD_le
    (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    discreteSubspaceResidualSq U
        (LinearMap.range (Matrix.toEuclideanLin ((snapshotMatrix U).truncatedSVD R))) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card ι) (Fintype.card m)) ↦ R ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let B := (snapshotMatrix U).truncatedSVD R
  let V : ι → EuclideanSpace ℝ m := fun k ↦ Matrix.toEuclideanLin B (EuclideanSpace.single k 1)
  have hsnapV : snapshotMatrix V = B := by ext i k; exact toEuclideanLin_single_apply B k i
  exact (discreteSubspaceResidualSq_le_sum_norm_sub_sq U _ fun _ ↦
    LinearMap.mem_range_self _ _).trans_eq (by
      rw [← frobenius_norm_snapshotMatrix_sub_sq, hsnapV,
        (snapshotMatrix U).frobenius_norm_sub_truncatedSVD_sq R])

/-- **Mirsky–Eckart–Young discrete Kolmogorov $R$-width theorem**:
`discreteKolmogorovWidth U R ^ 2 = ∑_{j ≥ R} σ_j(S_U) ^ 2`. -/
theorem discreteKolmogorovWidth_sq_eq_sum_sq_singularValues
    (U : ι → EuclideanSpace ℝ m) (R : ℕ) : discreteKolmogorovWidth U R ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (Fintype.card ι) (Fintype.card m)) ↦ R ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; congr 1
  refine le_antisymm ((discreteKolmogorovWidth_le_of_finrank_le U
    (finrank_range_truncatedSVD_snapshotMatrix_le U R)).trans
    (Real.sqrt_le_sqrt (discreteSubspaceResidualSq_range_truncatedSVD_le U R)))
    ((le_discreteKolmogorovWidth_iff U).mpr fun W hW ↦ Real.sqrt_le_sqrt ?_)
  let B : Matrix m ι ℝ := snapshotMatrix fun k ↦ W.starProjection (U k)
  have hrange : LinearMap.range (Matrix.toEuclideanLin B) ≤ W := by
    rintro _ ⟨x, rfl⟩; rw [toEuclideanLin_snapshotMatrix_apply]
    exact Submodule.sum_mem W fun k _ ↦ W.smul_mem (x k) (Submodule.starProjection_apply_mem W _)
  have hrank : B.rank ≤ R :=
    Matrix.rank_eq_finrank_range_toEuclideanLin B ▸ (Submodule.finrank_mono hrange).trans hW
  exact ((snapshotMatrix U).sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    hrank).trans_eq (by rw [frobenius_norm_snapshotMatrix_sub_sq, discreteSubspaceResidualSq_def])

/-- Constructive subspace attainment by the range of `(snapshotMatrix U).truncatedSVD R`. -/
theorem sqrt_discreteSubspaceResidualSq_range_truncatedSVD (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    Real.sqrt (discreteSubspaceResidualSq U
      (LinearMap.range (Matrix.toEuclideanLin ((snapshotMatrix U).truncatedSVD R)))) =
      discreteKolmogorovWidth U R :=
  le_antisymm (Real.sqrt_sq (discreteKolmogorovWidth_nonneg U R) ▸
    discreteKolmogorovWidth_sq_eq_sum_sq_singularValues U R ▸
    Real.sqrt_le_sqrt (discreteSubspaceResidualSq_range_truncatedSVD_le U R))
    (discreteKolmogorovWidth_le_of_finrank_le U (finrank_range_truncatedSVD_snapshotMatrix_le U R))

/-- Exact singular-value tail-ratio formula for `relativeDiscreteKolmogorovWidth U R` when some
snapshot is nonzero. -/
theorem relativeDiscreteKolmogorovWidth_eq_sqrt_tail_ratio {U : ι → EuclideanSpace ℝ m}
    (hU : ∃ k, U k ≠ 0) (R : ℕ) : relativeDiscreteKolmogorovWidth U R = Real.sqrt
      ((∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card ι) (Fintype.card m)) ↦ R ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2) /
        (∑ j : Fin (min (Fintype.card ι) (Fintype.card m)),
          ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2)) := by
  rw [← Real.sqrt_sq (relativeDiscreteKolmogorovWidth_nonneg U R),
    relativeDiscreteKolmogorovWidth_def, div_pow,
    Real.sq_sqrt (sum_norm_sq_pos_of_exists_ne_zero hU).le,
    discreteKolmogorovWidth_sq_eq_sum_sq_singularValues, sum_sq_singularValues_snapshotMatrix U]

end EckartYoungWidth

/-- Unconditional existence of an optimal subspace `W` of dimension at most `R` attaining
`discreteKolmogorovWidth U R`. -/
theorem exists_finrank_le_discreteSubspaceResidualSq_eq (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ m), Module.finrank ℝ W ≤ R ∧
      Real.sqrt (discreteSubspaceResidualSq U W) = discreteKolmogorovWidth U R := by
  classical
  exact ⟨_, finrank_range_truncatedSVD_snapshotMatrix_le U R,
    sqrt_discreteSubspaceResidualSq_range_truncatedSVD U R⟩

/-- If `(snapshotMatrix U).rank ≤ R`, then `discreteKolmogorovWidth U R = 0`. -/
theorem discreteKolmogorovWidth_eq_zero_of_rank_le {U : ι → EuclideanSpace ℝ m} {R : ℕ}
    (hrank : (snapshotMatrix U).rank ≤ R) : discreteKolmogorovWidth U R = 0 := by
  classical
  let W := LinearMap.range (Matrix.toEuclideanLin (snapshotMatrix U))
  have hfinW : Module.finrank ℝ W ≤ R := by rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hres0 : discreteSubspaceResidualSq U W = 0 :=
    (discreteSubspaceResidualSq_eq_zero_iff U W).mpr fun k ↦
      ⟨EuclideanSpace.single k 1, by ext i; exact toEuclideanLin_single_apply _ k i⟩
  exact le_antisymm ((discreteKolmogorovWidth_le_of_finrank_le U hfinW).trans (by simp [hres0]))
    (discreteKolmogorovWidth_nonneg U R)

/-- Exact rank characterization: `discreteKolmogorovWidth U R = 0 ↔ (snapshotMatrix U).rank ≤ R`. -/
theorem discreteKolmogorovWidth_eq_zero_iff_rank_le (U : ι → EuclideanSpace ℝ m) (R : ℕ) :
    discreteKolmogorovWidth U R = 0 ↔ (snapshotMatrix U).rank ≤ R := by
  refine ⟨fun h0 ↦ ?_, discreteKolmogorovWidth_eq_zero_of_rank_le⟩
  classical
  obtain ⟨W, hfinW, hW_eq⟩ := exists_finrank_le_discreteSubspaceResidualSq_eq U R
  rw [h0, Real.sqrt_eq_zero (discreteSubspaceResidualSq_nonneg U W),
    discreteSubspaceResidualSq_eq_zero_iff] at hW_eq
  have hrange : LinearMap.range (Matrix.toEuclideanLin (snapshotMatrix U)) ≤ W := by
    rintro _ ⟨x, rfl⟩; rw [toEuclideanLin_snapshotMatrix_apply]
    exact Submodule.sum_mem W fun k _ ↦ W.smul_mem (x k) (hW_eq k)
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (Submodule.finrank_mono hrange).trans hfinW

end DiscreteKolmogorovWidth

/-! ### 3. Cumulative Singular-Value Bound and Orthogonal-Pulse Barrier -/

section CumulativeSingularBound

/-- **Dimension-free cumulative singular-value bound**: for nonnegative antitone `σ : Fin M → ℝ`
with some `σ j ≠ 0`, the squared tail ratio is at most `1 - podEnergyRatio σ R`. -/
theorem tail_sq_div_le_one_sub_podEnergyRatio {M : ℕ} {σ : Fin M → ℝ}
    (hσ_nn : ∀ j, 0 ≤ σ j) (hanti : Antitone σ) (hne : ∃ j, σ j ≠ 0) (R : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ R ≤ j.val), σ j ^ 2) /
        (∑ j : Fin M, σ j ^ 2) ≤ 1 - podEnergyRatio σ R := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hσj₀ : 0 < σ j₀ := lt_of_le_of_ne (hσ_nn j₀) (Ne.symm hj₀)
  have htot_pos : 0 < podTotalEnergy σ := podTotalEnergy_def σ ▸
    Finset.sum_pos' (fun j _ ↦ hσ_nn j) ⟨j₀, Finset.mem_univ j₀, hσj₀⟩
  have hsq_pos : 0 < ∑ j : Fin M, σ j ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos hσj₀⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · rw [Finset.filter_true_of_mem (fun _ _ ↦ Nat.zero_le _), div_self hsq_pos.ne',
      podEnergyRatio_zero, sub_zero]
  · rcases le_or_gt M R with hMR | hRM
    · rw [Finset.filter_false_of_mem (fun j _ ↦ not_le.mpr (lt_of_lt_of_le j.isLt hMR)),
        Finset.sum_empty, zero_div, podEnergyRatio_of_ge htot_pos hMR, sub_self]
    · set S₁ := Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < R)
      set S₂ := Finset.univ.filter (fun j : Fin M ↦ R ≤ j.val)
      set A := podCapturedEnergy σ R; set B := podResidualEnergy σ R
      set u := ∑ j ∈ S₁, σ j ^ 2; set v := ∑ j ∈ S₂, σ j ^ 2
      have hA_eq : A = ∑ j ∈ S₁, σ j := podCapturedEnergy_def σ R
      have hB_eq : B = ∑ j ∈ S₂, σ j := podResidualEnergy_def σ R
      have hAB_eq : A + B = podTotalEnergy σ := podCapturedEnergy_add_podResidualEnergy σ R
      have huv_eq : ∑ j : Fin M, σ j ^ 2 = u + v := by
        simpa [S₁, S₂, u, v, not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin M ↦ (j : ℕ) < R) (fun j ↦ σ j ^ 2)).symm
      have hcard_S₁ : (S₁.card : ℝ) = (R : ℝ) := by
        simp [S₁, Fin.card_filter_val_lt, Nat.min_eq_right hRM.le]
      have hA_pos : 0 < A := hA_eq ▸ Finset.sum_pos' (fun j _ ↦ hσ_nn j)
        ⟨⟨0, j₀.pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_pos⟩,
          hσj₀.trans_le (hanti (Fin.mk_le_mk.mpr (Nat.zero_le _)))⟩
      have hRv_le : (R : ℝ) * v ≤ A * B := by
        rw [Finset.mul_sum, hB_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hRσ : (R : ℝ) * σ k ≤ A := by
          rw [← hcard_S₁, hA_eq, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i hi ↦ hanti (Fin.le_iff_val_le_val.mpr
            (le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2)))
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right hRσ (hσ_nn k)
      have hCS : A ^ 2 ≤ (R : ℝ) * u := by
        simpa [hA_eq, u, hcard_S₁, mul_comm (R : ℝ)] using
          Finset.sum_mul_sq_le_sq_mul_sq S₁ σ (fun _ ↦ (1 : ℝ))
      have h1 := mul_le_mul_of_nonneg_left hRv_le hA_pos.le
      have h2 := mul_le_mul_of_nonneg_right hCS (podResidualEnergy_nonneg hσ_nn R)
      have hAv_le_Bu := le_of_mul_le_mul_left
        (by linarith : (R : ℝ) * (A * v) ≤ (R : ℝ) * (B * u)) (Nat.cast_pos.mpr hR_pos)
      rw [huv_eq, podEnergyRatio_eq_one_sub htot_pos R, ← hAB_eq, sub_sub_cancel,
        div_le_div_iff₀ (huv_eq ▸ hsq_pos) (hAB_eq.symm ▸ htot_pos)]; linarith

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Squared relative discrete Kolmogorov $R$-width is bounded above by
`1 - podEnergyRatio (snapshotSingularValues U) R` when some snapshot is nonzero. -/
theorem relativeDiscreteKolmogorovWidth_sq_le_one_sub_podEnergyRatio
    {U : ι → EuclideanSpace ℝ m} (hU : ∃ k, U k ≠ 0) (R : ℕ) :
    relativeDiscreteKolmogorovWidth U R ^ 2 ≤ 1 - podEnergyRatio (snapshotSingularValues U) R := by
  have hex : ∃ j, snapshotSingularValues U j ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hsum0 : ∑ j : Fin (min (Fintype.card ι) (Fintype.card m)),
        ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj := h_all j; rw [snapshotSingularValues_apply] at hj; rw [hj, sq, mul_zero]
    exact (sum_norm_sq_pos_of_exists_ne_zero hU).ne'
      (sum_sq_singularValues_snapshotMatrix U ▸ hsum0)
  rw [relativeDiscreteKolmogorovWidth_eq_sqrt_tail_ratio hU R,
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  simpa [snapshotSingularValues_def] using tail_sq_div_le_one_sub_podEnergyRatio
    (fun j ↦ (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues_nonneg j)
    (fun _ _ hij ↦ (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues_antitone hij) hex R

/-- Threshold corollary: if `1 - podEnergyRatio (snapshotSingularValues U) R ≤ ε` for a nonzero
snapshot ensemble `U`, then `relativeDiscreteKolmogorovWidth U R ≤ √ε`. -/
theorem relativeDiscreteKolmogorovWidth_le_sqrt_of_one_sub_podEnergyRatio_le
    {U : ι → EuclideanSpace ℝ m} (hU : ∃ k, U k ≠ 0) {R : ℕ} {ε : ℝ}
    (hε : 1 - podEnergyRatio (snapshotSingularValues U) R ≤ ε) :
    relativeDiscreteKolmogorovWidth U R ≤ Real.sqrt ε :=
  Real.sqrt_sq (relativeDiscreteKolmogorovWidth_nonneg U R) ▸
    Real.sqrt_le_sqrt ((relativeDiscreteKolmogorovWidth_sq_le_one_sub_podEnergyRatio hU R).trans hε)
end CumulativeSingularBound

section OrthogonalPulseBarrier
variable {m : Type*} [Fintype m]

private lemma norm_toEuclideanLin_snapshotMatrix_of_pairwise_ortho_eq_norm
    {M : ℕ} {U : Fin M → EuclideanSpace ℝ m} {c : ℝ} (hc : 0 ≤ c)
    (horth : ∀ i j : Fin M, ⟪U i, U j⟫_ℝ = if i = j then c ^ 2 else 0)
    (x : EuclideanSpace ℝ (Fin M)) : ‖Matrix.toEuclideanLin (snapshotMatrix U) x‖ = c * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [toEuclideanLin_snapshotMatrix_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, horth]
  have hsum : ∑ i : Fin M, ∑ j : Fin M,
      x i * (x j * (if i = j then c ^ 2 else 0)) = ∑ i : Fin M, c ^ 2 * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp; ring
  rw [hsum, ← Finset.mul_sum, mul_pow, EuclideanSpace.norm_sq_eq]; simp

/-- Any `M` pairwise orthogonal snapshots of norm `c > 0` in `EuclideanSpace ℝ m` satisfy
`M ≤ Fintype.card m`. -/
theorem card_le_of_pairwise_ortho_eq_norm {M : ℕ} {U : Fin M → EuclideanSpace ℝ m} {c : ℝ}
    (hc : 0 < c) (horth : ∀ i j : Fin M, ⟪U i, U j⟫_ℝ = if i = j then c ^ 2 else 0) :
    M ≤ Fintype.card m := by
  have hinj : Function.Injective (Matrix.toEuclideanLin (snapshotMatrix U)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have h := norm_toEuclideanLin_snapshotMatrix_of_pairwise_ortho_eq_norm hc.le horth x
    rw [LinearMap.mem_ker.mp hx, norm_zero] at h
    exact norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc.ne')
  simpa [finrank_euclideanSpace_fin, finrank_euclideanSpace] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- For pairwise orthogonal snapshots `U : Fin M → EuclideanSpace ℝ m` of norm `c > 0`, all `M`
singular values of `snapshotMatrix U` equal `c`. -/
theorem singularValues_snapshotMatrix_of_pairwise_ortho_eq_norm
    {M : ℕ} {U : Fin M → EuclideanSpace ℝ m} {c : ℝ} (hc : 0 < c)
    (horth : ∀ i j : Fin M, ⟪U i, U j⟫_ℝ = if i = j then c ^ 2 else 0) {j : ℕ} (hj : j < M) :
    (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j = c := by
  let A := Matrix.toEuclideanLin (snapshotMatrix U)
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) :=
    ⟨j, by simpa [finrank_euclideanSpace_fin] using hj⟩
  rw [← A.norm_apply_rightSingularBasis idx,
    norm_toEuclideanLin_snapshotMatrix_of_pairwise_ortho_eq_norm hc.le horth,
    OrthonormalBasis.norm_eq_one, mul_one]

/-- **Orthogonal-pulse slow-decay barrier (absolute width)**: for pairwise orthogonal snapshots
`U : Fin M → EuclideanSpace ℝ m` of norm `c > 0` and `R ≤ M`,
`discreteKolmogorovWidth U R = c * √(M - R)`. -/
theorem discreteKolmogorovWidth_of_pairwise_ortho_eq_norm
    {M : ℕ} {U : Fin M → EuclideanSpace ℝ m} {c : ℝ} (hc : 0 < c)
    (horth : ∀ i j : Fin M, ⟪U i, U j⟫_ℝ = if i = j then c ^ 2 else 0) {R : ℕ} (hR : R ≤ M) :
    discreteKolmogorovWidth U R = c * Real.sqrt ((M - R : ℕ) : ℝ) := by
  let K := min (Fintype.card (Fin M)) (Fintype.card m)
  have hK : K = M := by
    dsimp [K]; rw [Fintype.card_fin]
    exact Nat.min_eq_left (card_le_of_pairwise_ortho_eq_norm hc horth)
  have hcard_tail : (Finset.univ.filter (fun j : Fin K ↦ R ≤ (j : ℕ))).card = M - R := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin K))) (p := fun j : Fin K ↦ (j : ℕ) < R)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt, hK,
      Nat.min_eq_right hR] at htot; omega
  have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ R ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues j) ^ 2 =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin K ↦ R ≤ (j : ℕ)), c ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [singularValues_snapshotMatrix_of_pairwise_ortho_eq_norm hc horth (hK ▸ j.isLt)]
  refine (sq_eq_sq₀ (discreteKolmogorovWidth_nonneg U R)
    (mul_nonneg hc.le (Real.sqrt_nonneg _))).mp ?_
  rw [discreteKolmogorovWidth_sq_eq_sum_sq_singularValues, hconst, Finset.sum_const, hcard_tail,
    nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

/-- **Orthogonal-pulse slow-decay barrier (relative width)**: if `0 < M`, `0 < c`, and `U` consists
of pairwise orthogonal snapshots of norm `c`, then
`relativeDiscreteKolmogorovWidth U R = √(1 - R / M)` for all `R ≤ M`. -/
theorem relativeDiscreteKolmogorovWidth_of_pairwise_ortho_eq_norm
    {M : ℕ} (hM : 0 < M) {U : Fin M → EuclideanSpace ℝ m} {c : ℝ} (hc : 0 < c)
    (horth : ∀ i j : Fin M, ⟪U i, U j⟫_ℝ = if i = j then c ^ 2 else 0) {R : ℕ} (hR : R ≤ M) :
    relativeDiscreteKolmogorovWidth U R = Real.sqrt (1 - (R : ℝ) / (M : ℝ)) := by
  have hpt : ∀ k : Fin M, ‖U k‖ ^ 2 = c ^ 2 := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq, horth k k]; simp
  have hdenom : Real.sqrt (∑ k : Fin M, ‖U k‖ ^ 2) = c * Real.sqrt (M : ℝ) := by
    simp only [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [relativeDiscreteKolmogorovWidth_def,
    discreteKolmogorovWidth_of_pairwise_ortho_eq_norm hc horth hR, hdenom,
    mul_div_mul_left _ _ hc.ne', ← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub hR, sub_div,
    div_self (Nat.cast_ne_zero.mpr hM.ne')]
end OrthogonalPulseBarrier

/-! ### 4. Reference-Alignment Loss and Shifted-Snapshot Reduction Bounds -/

section ReferenceAlignment

/-- Empirical reference-alignment loss `(∑ k, ‖U k - uRef‖) / |ι|` (vanishing when `ι` is empty). -/
noncomputable def refAlignmentLoss {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (U : ι → H) (uRef : H) : ℝ := (∑ k, ‖U k - uRef‖) / (Fintype.card ι : ℝ)

/-- Definitional formula for `PaperLib.ReducedOrder.refAlignmentLoss`. -/
theorem refAlignmentLoss_def {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (U : ι → H) (uRef : H) :
    refAlignmentLoss U uRef = (∑ k, ‖U k - uRef‖) / (Fintype.card ι : ℝ) := by rfl

/-- Evaluating `refAlignmentLoss` on the constant family `fun _ ↦ uRef` gives `0`. -/
@[simp, grind =] theorem refAlignmentLoss_const_self {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] (uRef : H) : refAlignmentLoss (fun _ : ι ↦ uRef) uRef = 0 := by
  simp [refAlignmentLoss_def]

/-- Nonnegativity of `PaperLib.ReducedOrder.refAlignmentLoss`. -/
theorem refAlignmentLoss_nonneg {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (U : ι → H) (uRef : H) : 0 ≤ refAlignmentLoss U uRef :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty index set `ι`, `refAlignmentLoss U uRef = 0 ↔ ∀ k, U k = uRef`. -/
theorem refAlignmentLoss_eq_zero_iff {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] (U : ι → H) (uRef : H) :
    refAlignmentLoss U uRef = 0 ↔ ∀ k, U k = uRef := by
  rw [refAlignmentLoss_def, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]; simp [sub_eq_zero]

/-- When `U kRef = uRef`, omitting `kRef` from the sum leaves `refAlignmentLoss U uRef` unchanged.
-/
theorem refAlignmentLoss_eq_sum_erase_div {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] {U : ι → H} {uRef : H} {kRef : ι} (hk : U kRef = uRef) :
    (∑ k ∈ Finset.univ.erase kRef, ‖U k - uRef‖) / (Fintype.card ι : ℝ) =
      refAlignmentLoss U uRef := by
  rw [refAlignmentLoss_def]; congr 1
  have herase := Finset.add_sum_erase Finset.univ (fun k ↦ ‖U k - uRef‖) (Finset.mem_univ kRef)
  rwa [hk, sub_self, norm_zero, zero_add] at herase

private lemma finrank_span_singleton_le_one {E : Type*} [AddCommGroup E] [Module ℝ E] (uRef : E) :
    Module.finrank ℝ (ℝ ∙ uRef) ≤ 1 := by
  rcases eq_or_ne uRef 0 with rfl | hu
  · rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
  · exact (finrank_span_singleton hu).le

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Projecting onto `ℝ ∙ uRef` bounds `discreteKolmogorovWidth U 1` by
`√(∑ k, ‖U k - uRef‖ ^ 2)`. -/
theorem discreteKolmogorovWidth_one_le_sqrt_sum_norm_sub_sq
    (U : ι → EuclideanSpace ℝ m) (uRef : EuclideanSpace ℝ m) :
    discreteKolmogorovWidth U 1 ≤ Real.sqrt (∑ k, ‖U k - uRef‖ ^ 2) :=
  (discreteKolmogorovWidth_le_of_finrank_le U (finrank_span_singleton_le_one uRef)).trans <|
    Real.sqrt_le_sqrt <| discreteSubspaceResidualSq_le_sum_norm_sub_sq U (ℝ ∙ uRef)
      fun _ ↦ Submodule.mem_span_singleton_self uRef

/-- **Reference-alignment absolute width bound**: for `1 ≤ R`,
`discreteKolmogorovWidth U R ≤ |ι| * refAlignmentLoss U uRef`. -/
theorem discreteKolmogorovWidth_le_card_mul_refAlignmentLoss
    (U : ι → EuclideanSpace ℝ m) (uRef : EuclideanSpace ℝ m) {R : ℕ} (hR : 1 ≤ R) :
    discreteKolmogorovWidth U R ≤ (Fintype.card ι : ℝ) * refAlignmentLoss U uRef := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [le_antisymm ((discreteKolmogorovWidth_anti U (Nat.zero_le R)).trans_eq
      (by simp [discreteKolmogorovWidth_zero])) (discreteKolmogorovWidth_nonneg U R),
      Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
  · classical
    have hl2l1 : ∀ s : Finset ι, ∑ k ∈ s, ‖U k - uRef‖ ^ 2 ≤ (∑ k ∈ s, ‖U k - uRef‖) ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          nlinarith [norm_nonneg (U a - uRef),
            Finset.sum_nonneg fun k (_ : k ∈ s) ↦ norm_nonneg (U k - uRef)]
    calc discreteKolmogorovWidth U R
        ≤ discreteKolmogorovWidth U 1 := discreteKolmogorovWidth_anti U hR
      _ ≤ Real.sqrt (∑ k, ‖U k - uRef‖ ^ 2) :=
          discreteKolmogorovWidth_one_le_sqrt_sum_norm_sub_sq U uRef
      _ ≤ Real.sqrt ((∑ k, ‖U k - uRef‖) ^ 2) := Real.sqrt_le_sqrt (hl2l1 Finset.univ)
      _ = ∑ k, ‖U k - uRef‖ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (Fintype.card ι : ℝ) * refAlignmentLoss U uRef := by
          rw [refAlignmentLoss_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Reference-alignment relative width bound**: if `1 ≤ R`, `U kRef = uRef`, and `uRef ≠ 0`, then
`relativeDiscreteKolmogorovWidth U R ≤ |ι| * refAlignmentLoss U uRef / ‖uRef‖`. -/
theorem relativeDiscreteKolmogorovWidth_le_of_refAlignmentLoss
    {U : ι → EuclideanSpace ℝ m} {uRef : EuclideanSpace ℝ m} {kRef : ι} {R : ℕ}
    (hR : 1 ≤ R) (hk : U kRef = uRef) (hu : uRef ≠ 0) :
    relativeDiscreteKolmogorovWidth U R ≤
      (Fintype.card ι : ℝ) * refAlignmentLoss U uRef / ‖uRef‖ := by
  have hu_pos : 0 < ‖uRef‖ := norm_pos_iff.mpr hu
  have hnorm_le : ‖uRef‖ ≤ Real.sqrt (∑ k, ‖U k‖ ^ 2) := by
    rw [← Real.sqrt_sq hu_pos.le, ← hk]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U k‖) (Finset.mem_univ _))
  rw [relativeDiscreteKolmogorovWidth_def]
  exact (div_le_div_of_nonneg_right (discreteKolmogorovWidth_le_card_mul_refAlignmentLoss U uRef hR)
    (hu_pos.trans_le hnorm_le).le).trans (div_le_div_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (refAlignmentLoss_nonneg U uRef)) hu_pos hnorm_le)

/-- If every snapshot is collinear with `uRef`, then `discreteKolmogorovWidth U R = 0` for `R ≥ 1`.
-/
theorem discreteKolmogorovWidth_eq_zero_of_collinear
    {U : ι → EuclideanSpace ℝ m} {uRef : EuclideanSpace ℝ m} {R : ℕ}
    (hR : 1 ≤ R) (hcol : ∀ k, ∃ α : ℝ, U k = α • uRef) :
    discreteKolmogorovWidth U R = 0 := by
  have hres0 : discreteSubspaceResidualSq U (ℝ ∙ uRef) = 0 :=
    (discreteSubspaceResidualSq_eq_zero_iff U (ℝ ∙ uRef)).mpr fun k ↦ by
      obtain ⟨α, hα⟩ := hcol k
      exact hα ▸ Submodule.smul_mem _ α (Submodule.mem_span_singleton_self _)
  exact le_antisymm ((discreteKolmogorovWidth_le_of_finrank_le U
    ((finrank_span_singleton_le_one uRef).trans hR)).trans (by simp [hres0]))
    (discreteKolmogorovWidth_nonneg U R)

end ReferenceAlignment

/-! ### 5. Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Benchmarks

private lemma podEnergyRatio_fin_two_one (U : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    podEnergyRatio (snapshotSingularValues U) 1 =
      (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues 0 /
        ((Matrix.toEuclideanLin (snapshotMatrix U)).singularValues 0 +
          (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues 1) := by
  let eqv := finCongr (by simp : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2)
  rw [podEnergyRatio_def, podCapturedEnergy_def, podTotalEnergy_def, Finset.sum_filter,
    ← eqv.symm.sum_comp, ← eqv.symm.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [eqv, snapshotSingularValues_apply]

/-- Benchmark on `EuclideanSpace ℝ (Fin 2)` contrasting unshifted orthogonal pulses `(e₀, e₁)`
(where equality `relativeDiscreteKolmogorovWidth U 1 ^ 2 = 1 - podEnergyRatio = 1/2` holds) against
shift-aligned snapshots `(e₀, e₀)` (vanishing loss and $1$-width, but nonzero $0$-width). -/
theorem unshifted_vs_aligned_pulses_fin_two :
    ∃ (U U_aligned : Fin 2 → EuclideanSpace ℝ (Fin 2)) (uRef : EuclideanSpace ℝ (Fin 2)),
      uRef ≠ 0 ∧ discreteKolmogorovWidth U 0 = Real.sqrt 2 ∧ discreteKolmogorovWidth U 1 = 1 ∧
      discreteKolmogorovWidth U 2 = 0 ∧ relativeDiscreteKolmogorovWidth U 1 = Real.sqrt (1 / 2) ∧
      relativeDiscreteKolmogorovWidth U 1 ^ 2 = 1 - podEnergyRatio (snapshotSingularValues U) 1 ∧
      refAlignmentLoss U uRef = Real.sqrt 2 / 2 ∧ refAlignmentLoss U_aligned uRef = 0 ∧
      discreteKolmogorovWidth U_aligned 0 ≠ 0 ∧ discreteKolmogorovWidth U_aligned 1 = 0 ∧
      relativeDiscreteKolmogorovWidth U_aligned 1 = 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := e.orthonormal
  let U : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ e i
  let uRef : EuclideanSpace ℝ (Fin 2) := e 0
  let U_aligned : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ uRef
  have huRef_ne : uRef ≠ 0 := fun h0 ↦ by
    have h1 := he.1 0; rw [show e 0 = uRef from rfl, h0, norm_zero] at h1; norm_num at h1
  have horth : ∀ i j : Fin 2, ⟪U i, U j⟫_ℝ = if i = j then (1 : ℝ) ^ 2 else 0 := fun i j ↦ by
    simpa [U] using orthonormal_iff_ite.mp he i j
  have hw0 : discreteKolmogorovWidth U 0 = Real.sqrt 2 := by
    simpa using discreteKolmogorovWidth_of_pairwise_ortho_eq_norm one_pos horth (Nat.zero_le 2)
  have hw1 : discreteKolmogorovWidth U 1 = 1 := by
    simpa using discreteKolmogorovWidth_of_pairwise_ortho_eq_norm one_pos horth (by decide : 1 ≤ 2)
  have hw2 : discreteKolmogorovWidth U 2 = 0 := by
    simpa using discreteKolmogorovWidth_of_pairwise_ortho_eq_norm one_pos horth (le_refl 2)
  have hrw1 : relativeDiscreteKolmogorovWidth U 1 = Real.sqrt (1 / 2) := by
    rw [relativeDiscreteKolmogorovWidth_of_pairwise_ortho_eq_norm
      (by decide : 0 < 2) one_pos horth (by decide : 1 ≤ 2)]; congr 1; norm_num
  have hnu_eq : relativeDiscreteKolmogorovWidth U 1 ^ 2 =
      1 - podEnergyRatio (snapshotSingularValues U) 1 := by
    rw [hrw1, Real.sq_sqrt (by norm_num), podEnergyRatio_fin_two_one U,
      singularValues_snapshotMatrix_of_pairwise_ortho_eq_norm one_pos horth (by decide : 0 < 2),
      singularValues_snapshotMatrix_of_pairwise_ortho_eq_norm one_pos horth (by decide : 1 < 2)]
    norm_num
  have hdist1 : ‖e 1 - e 0‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, he.1 1, he.1 0,
      he.2 (by decide : (1 : Fin 2) ≠ 0)]; norm_num
  have hloss : refAlignmentLoss U uRef = Real.sqrt 2 / 2 := by
    rw [refAlignmentLoss_def, Fin.sum_univ_two, Fintype.card_fin]; simp [U, uRef, hdist1]
  have hw0_al : discreteKolmogorovWidth U_aligned 0 ≠ 0 := by
    rw [discreteKolmogorovWidth_zero, Fin.sum_univ_two]; simp only [U_aligned, uRef, he.1 0]
    norm_num
  have hw1_al : discreteKolmogorovWidth U_aligned 1 = 0 :=
    discreteKolmogorovWidth_eq_zero_of_collinear (le_refl 1) fun _ ↦ ⟨1, (one_smul ℝ uRef).symm⟩
  exact ⟨U, U_aligned, uRef, huRef_ne, hw0, hw1, hw2, hrw1, hnu_eq, hloss,
    refAlignmentLoss_const_self uRef, hw0_al, hw1_al,
    by rw [relativeDiscreteKolmogorovWidth_def, hw1_al, zero_div]⟩

/-- Strict-inequality benchmark on `EuclideanSpace ℝ (Fin 2)`: unequal orthogonal snapshots
`(2 • e₀, e₁)` satisfy `relativeDiscreteKolmogorovWidth U 1 ^ 2 = 1/5 < 1/3 = 1 - podEnergyRatio`.
-/
theorem cumSingular_strict_fin_two :
    ∃ U : Fin 2 → EuclideanSpace ℝ (Fin 2),
      relativeDiscreteKolmogorovWidth U 1 ^ 2 = 1 / 5 ∧
      1 - podEnergyRatio (snapshotSingularValues U) 1 = 1 / 3 ∧
      relativeDiscreteKolmogorovWidth U 1 ^ 2 <
        1 - podEnergyRatio (snapshotSingularValues U) 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let U : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then (2 : ℝ) • e 0 else e 1
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hA_eq : Matrix.toEuclideanLin (snapshotMatrix U) =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d) := e.toBasis.ext fun i ↦ by
    rw [e.coe_toBasis, Matrix.toLin_diagonal_apply_self e d i, toEuclideanLin_snapshotMatrix_apply,
      Fin.sum_univ_two]; fin_cases i <;> simp [U, d, e]
  have hd_anti : Antitone fun k : Fin 2 ↦ ‖d k‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hσ0 : (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues 0 = 2 := by
    simpa [hA_eq, d] using
      Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hd_anti (0 : Fin 2)
  have hσ1 : (Matrix.toEuclideanLin (snapshotMatrix U)).singularValues 1 = 1 := by
    simpa [hA_eq, d] using
      Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hd_anti (1 : Fin 2)
  have hU_ne : ∃ k, U k ≠ 0 := ⟨1, fun h0 ↦ by
    have he1 : e 1 = 0 := by simpa [U] using h0
    have h1 := e.orthonormal.1 1; rw [he1, norm_zero] at h1; norm_num at h1⟩
  let eqv := finCongr (by simp : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2)
  have hrwU_sq : relativeDiscreteKolmogorovWidth U 1 ^ 2 = 1 / 5 := by
    rw [relativeDiscreteKolmogorovWidth_eq_sqrt_tail_ratio hU_ne 1,
      Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      Finset.sum_filter, ← eqv.symm.sum_comp, ← eqv.symm.sum_comp, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [eqv, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.isValue]; norm_num [hσ0, hσ1]
  have hnuU : 1 - podEnergyRatio (snapshotSingularValues U) 1 = 1 / 3 := by
    rw [podEnergyRatio_fin_two_one U, hσ0, hσ1]; norm_num
  exact ⟨U, hrwU_sq, hnuU, by linarith⟩

end Benchmarks

end PaperLib.ReducedOrder
