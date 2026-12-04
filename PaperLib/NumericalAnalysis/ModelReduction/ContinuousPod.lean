module

public import PaperLib.NumericalAnalysis.ModelReduction.Pod

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Continuous-Time Proper Orthogonal Decomposition in Hilbert Spaces

Reusable numerical analysis foundations for continuous-time Proper Orthogonal Decomposition (POD)
of finite trajectory ensembles in real Hilbert spaces, following Kunisch and Volkwein (2001),
*Numerische Mathematik* 90(1):117–148. All results are formalized under standard Lean axioms.

## Main declarations

- Uniform snapshot ensemble measure: `PaperLib.ReducedOrder.uniformSnapshotMeasure`,
  `PaperLib.ReducedOrder.uniformSnapshotMeasure_def`,
  `PaperLib.ReducedOrder.uniformSnapshotMeasure_zero`,
  `PaperLib.ReducedOrder.integral_uniformSnapshotMeasure`,
  `PaperLib.ReducedOrder.integral_uniformSnapshotMeasure_real`.
- Discarded POD tail eigenvalue sum: `PaperLib.ReducedOrder.podTailSum`,
  `PaperLib.ReducedOrder.podTailSum_def`, `PaperLib.ReducedOrder.podTailSum_zero`,
  `PaperLib.ReducedOrder.podTailSum_of_ge`, `PaperLib.ReducedOrder.podTailSum_nonneg`,
  `PaperLib.ReducedOrder.podTailSum_eq_sum_lt_rank`.
- Continuous-time POD eigensystems, exact error, and optimality:
  `PaperLib.ReducedOrder.IsContinuousPodEigenSystem`,
  `PaperLib.ReducedOrder.isContinuousPodEigenSystem_def`,
  `PaperLib.ReducedOrder.isContinuousPodEigenSystem_iff`,
  `PaperLib.ReducedOrder.exists_isContinuousPodEigenSystem`,
  `PaperLib.ReducedOrder.continuousPod_exact_error`,
  `PaperLib.ReducedOrder.continuousPod_optimality`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace BigOperators

namespace PaperLib.ReducedOrder

section ContinuousPodSpectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniform probability measure $\frac{1}{M} \sum_{m=0}^{M-1} \delta_m$ on `Fin M`. -/
noncomputable def uniformSnapshotMeasure (M : ℕ) : Measure (Fin M) :=
  ((M : ENNReal)⁻¹) • Measure.count

/-- Definitional unfolding of `uniformSnapshotMeasure`. -/
theorem uniformSnapshotMeasure_def (M : ℕ) :
    uniformSnapshotMeasure M = ((M : ENNReal)⁻¹) • Measure.count := by rfl

/-- On the empty index set `Fin 0`, `uniformSnapshotMeasure 0` is the zero measure. -/
@[simp] theorem uniformSnapshotMeasure_zero : uniformSnapshotMeasure 0 = 0 := by
  refine Measure.ext fun s _ ↦ ?_
  rw [Set.eq_empty_of_isEmpty s, measure_empty, measure_empty]

/-- Integration against `uniformSnapshotMeasure M` is the uniform average over `Fin M`. -/
theorem integral_uniformSnapshotMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℕ} (f : Fin M → E) :
    ∫ m, f m ∂(uniformSnapshotMeasure M) = (M : ℝ)⁻¹ • ∑ m : Fin M, f m := by
  rw [uniformSnapshotMeasure_def, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  congr 1; rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real-valued specialization of `integral_uniformSnapshotMeasure`. -/
theorem integral_uniformSnapshotMeasure_real {M : ℕ} (f : Fin M → ℝ) :
    ∫ m, f m ∂(uniformSnapshotMeasure M) = (M : ℝ)⁻¹ * ∑ m : Fin M, f m := by
  simpa only [smul_eq_mul] using integral_uniformSnapshotMeasure f

/-- Discarded POD tail eigenvalue sum $\sum_{j=\ell}^{\mathcal{N}-1} \sigma_j$. -/
def podTailSum {nRank : ℕ} (σ : Fin nRank → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ℓ ≤ j.val), σ j

/-- Definitional unfolding of `podTailSum`. -/
theorem podTailSum_def {nRank : ℕ} (σ : Fin nRank → ℝ) (ℓ : ℕ) :
    podTailSum σ ℓ = ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ℓ ≤ j.val), σ j := by rfl

/-- At truncation rank `0`, `podTailSum σ 0` equals the full sum of all eigenvalues. -/
@[simp] theorem podTailSum_zero {nRank : ℕ} (σ : Fin nRank → ℝ) :
    podTailSum σ 0 = ∑ j : Fin nRank, σ j := by
  rw [podTailSum_def, Finset.filter_true_of_mem fun j _ ↦ Nat.zero_le j.val]

/-- When `nRank ≤ ℓ`, no eigenvalues are discarded and `podTailSum σ ℓ = 0`. -/
@[simp] theorem podTailSum_of_ge {nRank : ℕ} (σ : Fin nRank → ℝ) {ℓ : ℕ} (hℓ : nRank ≤ ℓ) :
    podTailSum σ ℓ = 0 := by
  rw [podTailSum_def]
  exact Finset.sum_eq_zero fun j hj ↦
    False.elim (Nat.not_le.mpr (lt_of_lt_of_le j.isLt hℓ) (Finset.mem_filter.mp hj).2)

/-- Nonnegativity of `podTailSum` when all eigenvalues are nonnegative. -/
theorem podTailSum_nonneg {nRank : ℕ} {σ : Fin nRank → ℝ} (hσ : ∀ j : Fin nRank, 0 ≤ σ j)
    (ℓ : ℕ) : 0 ≤ podTailSum σ ℓ := Finset.sum_nonneg fun j _ ↦ hσ j

/-- When eigenvalues beyond effective rank `r` vanish, `podTailSum σ ℓ` equals the
finite-rank tail sum $\sum_{\ell \le j < r} \sigma_j$. -/
theorem podTailSum_eq_sum_lt_rank {nRank r : ℕ} {σ : Fin nRank → ℝ}
    (hZero : ∀ j : Fin nRank, r ≤ j.val → σ j = 0) (ℓ : ℕ) :
    podTailSum σ ℓ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ℓ ≤ j.val ∧ j.val < r), σ j := by
  rw [podTailSum_def]
  symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩)
    fun j hj hnot ↦ ?_
  have hj_le : ℓ ≤ j.val := (Finset.mem_filter.mp hj).2
  have hj_r : r ≤ j.val := by
    by_contra hlt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_le, Nat.not_le.mp hlt⟩)
  exact hZero j hj_r

/-- Continuous-time spatial POD eigensystem for `M` trajectories `y : Fin M → ℝ → V` over
$[0, T]$: descending nonnegative eigenvalues $\sigma_0 \ge \dots \ge \sigma_{\mathcal{N}-1} \ge 0$
and an orthonormal spatial eigenbasis $\{\psi_j\}_{j < \mathcal{N}}$ of
`continuousPodOperator (uniformSnapshotMeasure M) T y` spanning all $y_m(t)$ ($t \in [0, T]$). -/
def IsContinuousPodEigenSystem {M nRank : ℕ} (T : ℝ) (y : Fin M → ℝ → V)
    (σ : Fin nRank → ℝ) (ψ : Fin nRank → V) : Prop :=
  Antitone σ ∧ (∀ j : Fin nRank, 0 ≤ σ j) ∧ Orthonormal ℝ ψ ∧
    (∀ j : Fin nRank, continuousPodOperator (uniformSnapshotMeasure M) T y (ψ j) = σ j • ψ j) ∧
    (∀ m : Fin M, ∀ t ∈ Set.Icc (0 : ℝ) T, y m t ∈ Submodule.span ℝ (Set.range ψ))

/-- Definitional characterization of `IsContinuousPodEigenSystem`. -/
theorem isContinuousPodEigenSystem_def {M nRank : ℕ} (T : ℝ) (y : Fin M → ℝ → V)
    (σ : Fin nRank → ℝ) (ψ : Fin nRank → V) :
    IsContinuousPodEigenSystem T y σ ψ ↔ Antitone σ ∧ (∀ j : Fin nRank, 0 ≤ σ j) ∧
      Orthonormal ℝ ψ ∧
      (∀ j : Fin nRank, continuousPodOperator (uniformSnapshotMeasure M) T y (ψ j) = σ j • ψ j) ∧
      (∀ m : Fin M, ∀ t ∈ Set.Icc (0 : ℝ) T, y m t ∈ Submodule.span ℝ (Set.range ψ)) := by rfl

/-- Equivalent characterization of `IsContinuousPodEigenSystem`. -/
theorem isContinuousPodEigenSystem_iff {M nRank : ℕ} (T : ℝ) (y : Fin M → ℝ → V)
    (σ : Fin nRank → ℝ) (ψ : Fin nRank → V) :
    IsContinuousPodEigenSystem T y σ ψ ↔ Antitone σ ∧ (∀ j : Fin nRank, 0 ≤ σ j) ∧
      Orthonormal ℝ ψ ∧
      (∀ j : Fin nRank, continuousPodOperator (uniformSnapshotMeasure M) T y (ψ j) = σ j • ψ j) ∧
      (∀ m : Fin M, ∀ t ∈ Set.Icc (0 : ℝ) T, y m t ∈ Submodule.span ℝ (Set.range ψ)) := Iff.rfl

private lemma isFiniteMeasure_uniformSnapshotMeasure {M : ℕ} (hM : 0 < M) :
    IsFiniteMeasure (uniformSnapshotMeasure M) := by
  refine ⟨?_⟩
  rw [uniformSnapshotMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)]

private lemma integrableOn_inner_smul {T : ℝ} {u : ℝ → V} (hu : ContinuousOn u (Set.Icc 0 T))
    (v : V) : IntegrableOn (fun t ↦ ⟪u t, v⟫_ℝ • u t) (Set.Icc 0 T) volume :=
  ((hu.inner continuousOn_const).smul hu).integrableOn_Icc

private lemma continuousPodOperator_add [CompleteSpace V] {M : ℕ} {T : ℝ}
    {y : Fin M → ℝ → V} (hcont : ∀ m, ContinuousOn (y m) (Set.Icc 0 T)) (u v : V) :
    continuousPodOperator (uniformSnapshotMeasure M) T y (u + v) =
      continuousPodOperator (uniformSnapshotMeasure M) T y u +
        continuousPodOperator (uniformSnapshotMeasure M) T y v := by
  simp only [continuousPodOperator_def, integral_uniformSnapshotMeasure]
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [← MeasureTheory.integral_add (integrableOn_inner_smul (hcont m) u)
    (integrableOn_inner_smul (hcont m) v)]
  simp only [inner_add_right, add_smul]

private lemma continuousPodOperator_smul [CompleteSpace V] {M : ℕ} {T : ℝ}
    {y : Fin M → ℝ → V} (c : ℝ) (u : V) :
    continuousPodOperator (uniformSnapshotMeasure M) T y (c • u) =
      c • continuousPodOperator (uniformSnapshotMeasure M) T y u := by
  simp only [continuousPodOperator_def, integral_uniformSnapshotMeasure]
  rw [smul_comm c ((M : ℝ)⁻¹)]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← MeasureTheory.integral_smul c (fun t ↦ ⟪y m t, u⟫_ℝ • y m t)]
  simp only [real_inner_smul_right, mul_smul]

private lemma continuousPodOperator_mem_submodule [CompleteSpace V] {M : ℕ} {T : ℝ}
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] {y : Fin M → ℝ → V}
    (hcont : ∀ m, ContinuousOn (y m) (Set.Icc 0 T))
    (hmem : ∀ m, ∀ t ∈ Set.Icc (0 : ℝ) T, y m t ∈ W) (u : V) :
    continuousPodOperator (uniformSnapshotMeasure M) T y u ∈ W := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  rw [continuousPodOperator_def, integral_uniformSnapshotMeasure]
  refine W.smul_mem _ (W.sum_mem fun m _ ↦ ?_)
  rw [← Submodule.starProjection_eq_self_iff,
    ← ContinuousLinearMap.integral_comp_comm W.starProjection (integrableOn_inner_smul (hcont m) u)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht ↦
    Submodule.starProjection_eq_self_iff.mpr (W.smul_mem _ (hmem m t ht))

private lemma podProject_eq_self_of_mem_span {n : ℕ} {ψ : Fin n → V} (hψ : Orthonormal ℝ ψ)
    {v : V} (hv : v ∈ Submodule.span ℝ (Set.range ψ)) : podProject ψ v = v := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact podProject_basis hψ j
  | zero => exact podProject_zero ψ
  | add x y _ _ ihx ihy => rw [podProject_add, ihx, ihy]
  | smul c x _ ihx => rw [podProject_smul, ihx]

private lemma sum_castLE_eq_filter_lt {nRank ℓ : ℕ} (hℓ : ℓ ≤ nRank) (f : Fin nRank → ℝ) :
    ∑ i : Fin ℓ, f (Fin.castLE hℓ i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ j.val < ℓ), f j :=
  Finset.sum_nbij (Fin.castLE hℓ) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hℓ h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      rfl⟩) (fun _ _ ↦ rfl)

/-- **Continuous-time POD spectral existence (Kunisch–Volkwein 2001)**: for any finite family
`y : Fin M → ℝ → V` (`M > 0`) of continuous trajectories taking values in a finite-dimensional
subspace `W`, the continuous POD covariance operator restricts to a symmetric positive
semidefinite endomorphism of `W` and admits a sorted orthonormal spatial eigenbasis in `W`. -/
theorem exists_isContinuousPodEigenSystem [CompleteSpace V] {M : ℕ} (hM : 0 < M) {T : ℝ}
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] {y : Fin M → ℝ → V}
    (hcont : ∀ m, ContinuousOn (y m) (Set.Icc 0 T))
    (hmem : ∀ m, ∀ t ∈ Set.Icc (0 : ℝ) T, y m t ∈ W) :
    ∃ (σ : Fin (Module.finrank ℝ W) → ℝ) (ψ : Fin (Module.finrank ℝ W) → V),
      IsContinuousPodEigenSystem T y σ ψ ∧ ∀ j, ψ j ∈ W := by
  have : IsFiniteMeasure (uniformSnapshotMeasure M) := isFiniteMeasure_uniformSnapshotMeasure hM
  let R : W →ₗ[ℝ] W :=
    { toFun := fun u ↦ ⟨continuousPodOperator (uniformSnapshotMeasure M) T y u.1,
        continuousPodOperator_mem_submodule W hcont hmem u.1⟩
      map_add' := fun u v ↦ Subtype.ext (continuousPodOperator_add hcont u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (continuousPodOperator_smul c u.1) }
  have hR_symm : R.IsSymmetric := fun u v ↦
    continuousPodOperator_symm (uniformSnapshotMeasure M) T y u.1 v.1
      (.of_finite) (fun m ↦ integrableOn_inner_smul (hcont m) u.1)
      (.of_finite) (fun m ↦ integrableOn_inner_smul (hcont m) v.1)
  let b := hR_symm.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  let μ := hR_symm.eigenvalues (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  let e : Equiv.Perm (Fin (Module.finrank ℝ W)) := Tuple.sortDesc μ
  refine ⟨μ ∘ e, fun j ↦ (b (e j) : V), ⟨Tuple.antitone_sortDesc μ, ?_, ?_, ?_, ?_⟩,
    fun j ↦ (b (e j)).2⟩
  · intro j
    have hval : continuousPodOperator (uniformSnapshotMeasure M) T y (b (e j) : V) =
        μ (e j) • (b (e j) : V) := congrArg Subtype.val (hR_symm.apply_eigenvectorBasis rfl (e j))
    have hnn := inner_continuousPodOperator_self_nonneg (uniformSnapshotMeasure M) T y
      (b (e j) : V) (.of_finite) (fun m ↦ integrableOn_inner_smul (hcont m) (b (e j) : V))
    rw [hval, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖(b (e j) : V)‖ = 1 from b.orthonormal.1 (e j), one_pow, mul_one] at hnn; exact hnn
  · exact (Orthonormal.comp ⟨fun j ↦ b.orthonormal.1 j, fun _ _ h ↦ b.orthonormal.2 h⟩
      e e.injective)
  · intro j; exact congrArg Subtype.val (hR_symm.apply_eigenvectorBasis rfl (e j))
  · intro m t ht; let w : W := ⟨y m t, hmem m t ht⟩
    have hy_eq : y m t = ∑ j : Fin (Module.finrank ℝ W), ⟪b (e j), w⟫_ℝ • (b (e j) : V) := by
      have h1 : y m t = W.subtype (∑ i : Fin (Module.finrank ℝ W), ⟪b i, w⟫_ℝ • b i) :=
        congrArg W.subtype (b.sum_repr' w).symm
      rw [h1, map_sum]; exact (Equiv.sum_comp e (fun i ↦ ⟪b i, w⟫_ℝ • (b i : V))).symm
    rw [hy_eq]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Exact continuous-time POD error identity (Kunisch–Volkwein 2001)**: for a continuous-time
POD eigensystem `(σ, ψ)` of `M` continuous trajectories `y` over `[0, T]` and `ℓ ≤ nRank`, the
ensemble-averaged squared $\mathcal{L}^2([0, T]; V)$ projection error onto the leading `ℓ` modes
equals the discarded tail eigenvalue sum `podTailSum σ ℓ`. -/
theorem continuousPod_exact_error [CompleteSpace V] {M nRank ℓ : ℕ} (hM : 0 < M) {T : ℝ}
    {y : Fin M → ℝ → V} (hcont : ∀ m, ContinuousOn (y m) (Set.Icc 0 T))
    {σ : Fin nRank → ℝ} {ψ : Fin nRank → V}
    (heig : IsContinuousPodEigenSystem T y σ ψ) (hℓ : ℓ ≤ nRank) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, trajectoryL2NormSq T
        (fun t ↦ y m t - podProject (fun i : Fin ℓ ↦ ψ (Fin.castLE hℓ i)) (y m t)) =
      podTailSum σ ℓ := by
  have : IsFiniteMeasure (uniformSnapshotMeasure M) := isFiniteMeasure_uniformSnapshotMeasure hM
  obtain ⟨_, _, hψ_orth, hψ_eig, hψ_span⟩ := heig
  let μ := uniformSnapshotMeasure M; let ψℓ : Fin ℓ → V := fun i ↦ ψ (Fin.castLE hℓ i)
  have hψℓ_orth : Orthonormal ℝ ψℓ := hψ_orth.comp (Fin.castLE hℓ) (Fin.castLE_injective hℓ)
  have hu_l2 : ∀ m, IsTrajectoryL2 T (y m) := fun m ↦ isTrajectoryL2_of_continuousOn (hcont m)
  have h_full := orthonormal_continuousPodError_eq_sub_sum_inner hψ_orth (μ := μ) hu_l2 (.of_finite)
    (fun _ ↦ .of_finite) (fun j m ↦ integrableOn_inner_smul (hcont m) (ψ j))
  have h_full_zero : continuousPodError μ T y ψ = 0 := by
    rw [continuousPodError_def, integral_uniformSnapshotMeasure_real]
    suffices ∑ m : Fin M, trajectoryL2NormSq T (fun t ↦ y m t - podProject ψ (y m t)) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_; rw [trajectoryL2NormSq_def]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [podProject_eq_self_of_mem_span hψ_orth (hψ_span m t ht), sub_self, norm_zero,
        zero_pow (by norm_num)], MeasureTheory.integral_zero]
  have h_inner_ψ : ∀ j : Fin nRank, ⟪continuousPodOperator μ T y (ψ j), ψ j⟫_ℝ = σ j := fun j ↦ by
    rw [hψ_eig j, real_inner_smul_left, real_inner_self_eq_norm_sq, hψ_orth.1 j, one_pow, mul_one]
  have h_total : ∫ m, trajectoryL2NormSq T (y m) ∂μ = ∑ j : Fin nRank, σ j := by
    have hsum : ∑ j : Fin nRank, ⟪continuousPodOperator μ T y (ψ j), ψ j⟫_ℝ =
        ∑ j : Fin nRank, σ j := Finset.sum_congr rfl fun j _ ↦ h_inner_ψ j
    linarith
  have h_trunc := orthonormal_continuousPodError_eq_sub_sum_inner hψℓ_orth (μ := μ) hu_l2
    (.of_finite) (fun _ ↦ .of_finite) (fun i m ↦ integrableOn_inner_smul (hcont m) (ψℓ i))
  rw [continuousPodError_def, integral_uniformSnapshotMeasure_real, h_total] at h_trunc
  have h_ret : ∑ i : Fin ℓ, ⟪continuousPodOperator μ T y (ψℓ i), ψℓ i⟫_ℝ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ¬ ℓ ≤ j.val), σ j := by
    rw [Finset.sum_congr rfl (fun i _ ↦ h_inner_ψ _), sum_castLE_eq_filter_lt hℓ σ]
    congr 1; ext j; simp
  rw [h_trunc, h_ret, podTailSum_def]
  linarith [Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin nRank ↦ ℓ ≤ j.val) σ]

/-- **Continuous-time POD rank-$\ell$ optimality (Kunisch–Volkwein 2001)**: among all orthonormal
`ℓ`-frames `ϕ` in `V`, the leading `ℓ` eigenmodes of a continuous-time POD eigensystem `(σ, ψ)`
minimize the ensemble-averaged squared $\mathcal{L}^2([0, T]; V)$ projection error. -/
theorem continuousPod_optimality [CompleteSpace V] {M nRank ℓ : ℕ} (hM : 0 < M) {T : ℝ}
    {y : Fin M → ℝ → V} (hcont : ∀ m, ContinuousOn (y m) (Set.Icc 0 T))
    {σ : Fin nRank → ℝ} {ψ : Fin nRank → V}
    (heig : IsContinuousPodEigenSystem T y σ ψ) (hℓ : ℓ ≤ nRank)
    {ϕ : Fin ℓ → V} (hϕ : Orthonormal ℝ ϕ) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, trajectoryL2NormSq T
        (fun t ↦ y m t - podProject (fun i : Fin ℓ ↦ ψ (Fin.castLE hℓ i)) (y m t)) ≤
      (M : ℝ)⁻¹ * ∑ m : Fin M, trajectoryL2NormSq T (fun t ↦ y m t - podProject ϕ (y m t)) := by
  have : IsFiniteMeasure (uniformSnapshotMeasure M) := isFiniteMeasure_uniformSnapshotMeasure hM
  obtain ⟨hσ_anti, hσ_nn, hψ_orth, hψ_eig, hψ_span⟩ := heig
  let μ := uniformSnapshotMeasure M; let ψℓ : Fin ℓ → V := fun i ↦ ψ (Fin.castLE hℓ i)
  have hψℓ_orth : Orthonormal ℝ ψℓ := hψ_orth.comp (Fin.castLE hℓ) (Fin.castLE_injective hℓ)
  have hu_l2 : ∀ m, IsTrajectoryL2 T (y m) := fun m ↦ isTrajectoryL2_of_continuousOn (hcont m)
  rw [← integral_uniformSnapshotMeasure_real, ← continuousPodError_def,
    ← integral_uniformSnapshotMeasure_real, ← continuousPodError_def,
    orthonormal_continuousPodError_le_iff hψℓ_orth hϕ hu_l2 (.of_finite)
      (fun _ ↦ .of_finite) (fun i m ↦ integrableOn_inner_smul (hcont m) (ψℓ i))
      (fun _ ↦ .of_finite) (fun i m ↦ integrableOn_inner_smul (hcont m) (ϕ i))]
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range ψ)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  have h_rayleigh_ψℓ : ∑ i : Fin ℓ, ⟪continuousPodOperator μ T y (ψℓ i), ψℓ i⟫_ℝ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ j.val < ℓ), σ j := by
    rw [← sum_castLE_eq_filter_lt hℓ σ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hψ_eig _, real_inner_smul_left, real_inner_self_eq_norm_sq, hψ_orth.1 _, one_pow, mul_one]
  let w : Fin nRank → ℝ := fun j ↦ ∑ i : Fin ℓ, ⟪ψ j, ϕ i⟫_ℝ ^ 2
  have h_sum_ϕ : ∑ i : Fin ℓ, ⟪continuousPodOperator μ T y (ϕ i), ϕ i⟫_ℝ =
      ∑ j : Fin nRank, σ j * w j := by
    have h_rayleigh_ϕ : ∀ i : Fin ℓ,
        ⟪continuousPodOperator μ T y (ϕ i), ϕ i⟫_ℝ = ∑ j : Fin nRank, σ j * ⟪ψ j, ϕ i⟫_ℝ ^ 2 :=
      fun i ↦ by
        rw [← podProject_eq_self_of_mem_span hψ_orth
          (continuousPodOperator_mem_submodule W hcont hψ_span (ϕ i)),
          podProject_def, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, continuousPodOperator_symm μ T y (ϕ i) (ψ j) (.of_finite)
          (fun m ↦ integrableOn_inner_smul (hcont m) (ϕ i)) (.of_finite)
          (fun m ↦ integrableOn_inner_smul (hcont m) (ψ j)),
          hψ_eig j, real_inner_smul_right, real_inner_comm (ϕ i) (ψ j)]; ring
    rw [Finset.sum_congr rfl (fun i _ ↦ h_rayleigh_ϕ i), Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hw_nn : ∀ j : Fin nRank, 0 ≤ w j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_le_one : ∀ j : Fin nRank, w j ≤ 1 := fun j ↦ by
    simpa only [hψ_orth.1 j, one_pow] using sum_sq_inner_le hϕ (ψ j)
  have hw_sum_le : ∑ j : Fin nRank, w j ≤ (ℓ : ℝ) := by
    have hswap : ∑ j : Fin nRank, w j = ∑ i : Fin ℓ, ∑ j : Fin nRank, ⟪ϕ i, ψ j⟫_ℝ ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
    rw [hswap]; have hsum1 : ∑ i : Fin ℓ, ∑ j : Fin nRank, ⟪ϕ i, ψ j⟫_ℝ ^ 2 ≤
        ∑ _ : Fin ℓ, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [hϕ.1 i, one_pow] using sum_sq_inner_le hψ_orth (ϕ i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      hsum1
  rw [h_sum_ϕ, h_rayleigh_ψℓ]
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · rw [Finset.filter_true_of_mem fun j _ ↦ j.isLt]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw_le_one j) (hσ_nn j)
  · let j₀ : Fin nRank := ⟨ℓ, hlt⟩; let c : ℝ := σ j₀
    have hsplit_w := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin nRank ↦ j.val < ℓ) w).symm
    have hsplit_sw := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin nRank ↦ j.val < ℓ) (fun j ↦ σ j * w j)).symm
    have hlt_part : ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ j.val < ℓ), (σ j * w j - σ j) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ j.val < ℓ), c * (w j - 1) :=
      Finset.sum_le_sum fun j hj ↦ by
        have hσ_ge : c ≤ σ j :=
          hσ_anti (Fin.mk_le_mk.mpr (Nat.le_of_lt (Finset.mem_filter.mp hj).2))
        nlinarith [hw_le_one j]
    have hge_part : ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ¬ j.val < ℓ), σ j * w j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ¬ j.val < ℓ), c * w j :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (hσ_anti (Fin.mk_le_mk.mpr (Nat.not_lt.mp (Finset.mem_filter.mp hj).2))) (hw_nn j)
    have hcard : ((Finset.univ.filter (fun j : Fin nRank ↦ j.val < ℓ)).card : ℝ) = (ℓ : ℝ) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] using (sum_castLE_eq_filter_lt hℓ (fun _ ↦ (1 : ℝ))).symm
    have h_comb : (∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ j.val < ℓ), c * (w j - 1)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin nRank ↦ ¬ j.val < ℓ), c * w j) =
        c * ((∑ j : Fin nRank, w j) - (ℓ : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, hcard, hsplit_w]; ring
    rw [Finset.sum_sub_distrib] at hlt_part
    have h_nonpos : c * ((∑ j : Fin nRank, w j) - (ℓ : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hσ_nn j₀) (by linarith)
    linarith

end ContinuousPodSpectral

end PaperLib.ReducedOrder
