module

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots

/-!
# Nested Two-Stage Proper Orthogonal Decomposition (Hierarchical Approximate POD)

Reusable numerical analysis infrastructure for two-stage (nested / hierarchical) Proper Orthogonal
Decomposition (POD) over arbitrary real inner product spaces:

1. **Stage 1 temporal compression and flattened intermediate ensemble**:
   `nestedPodStageOneMode` scales each local Sirovich POD mode $\phi_{i, k}$ by the singular value
   $\sqrt{J \sigma_{i, k}}$, `nestedPodIntermediate` retains the leading $N_{\mathrm{int}} \le J$
   scaled modes per trajectory, and `nestedPodEnsemble` flattens them into a
   $M \cdot N_{\mathrm{int}}$-column Stage 2 snapshot family with basis `nestedPodBasis`.
2. **Exact equivalence at full retention ($N_{\mathrm{int}} = J$)**:
   `snapshotPodOperator_nestedPodStageOneMode` and
   `snapshotPodOperator_nestedPodEnsemble_eq_empiricalPodOperator` prove operator equality
   $\mathbf{C}_{\widetilde{U}} = \mathbf{C}_U$ between Stage 2 and full-ensemble standard POD, while
   `sum_norm_sub_podProject_nestedPodEnsemble_full`, `podResidualEnergy_nestedPod_full`, and
   `eigenvalue_nestedPod_full` establish exact equality of all rank-$d$ projection residuals,
   eigenvalues, captured/residual energies, and energy ratios.
3. **Stage 1 Parseval transfer, two-stage error bounds, and Ky Fan tail-spectrum convergence**:
   `sum_norm_map_podProject_snapshotPodBasis_eq` proves exact Parseval norm preservation of linear
   maps between Stage 1 truncated projections and `nestedPodIntermediate`. Combining Stage 1 and
   Stage 2 energy truncation yields the exact Minkowski ($\ell^2$) error bound
   `sqrt_sum_norm_sub_podProject_nestedPodBasis_le`, the factor-2 squared bound
   `sum_norm_sub_podProject_nestedPodBasis_sq_le`, best-rank-$d$ quasi-optimality
   `sqrt_sum_norm_sub_podProject_nestedPodBasis_quasiOptimal`, and quantitative Ky Fan
   tail-spectrum stability `abs_sqrt_podResidualEnergy_nestedPod_sub_le` comparing Stage 2 against
   standard POD without requiring strict positivity of trailing eigenvalues.
4. **Nontrivial `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   explicit $2 \times 2$ verification of full-retention equivalence ($N_{\mathrm{int}} = J = 2$)
   and strict intermediate truncation error separation ($N_{\mathrm{int}} = 1 < 2$).

## Main declarations

- Stage 1–2 definitions: `PaperLib.ReducedOrder.nestedPodStageOneMode`,
  `PaperLib.ReducedOrder.nestedPodIntermediate`, `PaperLib.ReducedOrder.nestedPodEnsemble`,
  `PaperLib.ReducedOrder.nestedPodBasis`, `PaperLib.ReducedOrder.inner_nestedPodStageOneMode`,
  `PaperLib.ReducedOrder.norm_nestedPodStageOneMode_sq`,
  `PaperLib.ReducedOrder.sum_norm_nestedPodIntermediate_sq`,
  `PaperLib.ReducedOrder.orthonormal_nestedPodBasis`.
- Full-retention equivalence ($N_{\mathrm{int}} = J$):
  `PaperLib.ReducedOrder.snapshotPodOperator_nestedPodStageOneMode`,
  `PaperLib.ReducedOrder.snapshotPodOperator_nestedPodEnsemble_eq_empiricalPodOperator`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_nestedPodEnsemble_full`,
  `PaperLib.ReducedOrder.podResidualEnergy_nestedPod_full`,
  `PaperLib.ReducedOrder.eigenvalue_nestedPod_full`,
  `PaperLib.ReducedOrder.podEnergyRatio_nestedPod_full`.
- Parseval transfer, two-stage error bounds & tail-spectrum stability:
  `PaperLib.ReducedOrder.podProject_snapshotPodBasis_eq_sum_nestedPodIntermediate`,
  `PaperLib.ReducedOrder.sum_norm_map_podProject_snapshotPodBasis_eq`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_nestedPodEnsemble_eq_sum`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_nestedPodBasis_stageTwo_sq`,
  `PaperLib.ReducedOrder.sqrt_sum_norm_sub_podProject_le_of_nestedPod`,
  `PaperLib.ReducedOrder.sqrt_sum_norm_sub_podProject_nestedPodBasis_le`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_nestedPodBasis_sq_le`,
  `PaperLib.ReducedOrder.sqrt_sum_norm_sub_podProject_nestedPodBasis_quasiOptimal`,
  `PaperLib.ReducedOrder.abs_sqrt_podResidualEnergy_nestedPod_sub_le`.
- Nontrivial witnesses: `PaperLib.ReducedOrder.nestedPod_full_equivalence_witness_fin_two`,
  `PaperLib.ReducedOrder.nestedPod_truncation_witness_fin_two`.
-/

public section

open scoped InnerProductSpace BigOperators

namespace PaperLib.ReducedOrder

/-! ### Stage 1 temporal compression and flattened Stage 2 ensemble -/

section StageOneDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `k`-th Stage 1 scaled POD mode associated with trajectory `U i : Fin J → H`:
$\widetilde{U}_{i, k} = \sqrt{J \sigma_{i, k}} \, \phi_{i, k}$.
When $J \sigma_{i, k} = 0$, this vanishes cleanly. -/
noncomputable def nestedPodStageOneMode {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (i : Fin M) (k : Fin J) : H :=
  Real.sqrt ((J : ℝ) * σ_i i k) • snapshotPodMode (U i) (σ_i i) (a_i i) k

theorem nestedPodStageOneMode_def {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (i : Fin M) (k : Fin J) :
    nestedPodStageOneMode U σ_i a_i i k =
      Real.sqrt ((J : ℝ) * σ_i i k) • snapshotPodMode (U i) (σ_i i) (a_i i) k := by rfl

@[simp, grind =]
theorem nestedPodStageOneMode_eq_zero_of_eigenvalue_eq_zero {M J : ℕ}
    (U : Fin M → Fin J → H) (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ)
    {i : Fin M} {k : Fin J} (hσ : σ_i i k = 0) :
    nestedPodStageOneMode U σ_i a_i i k = 0 := by
  simp [nestedPodStageOneMode_def, hσ]

/-- The truncated Stage 1 compressed matrix for each trajectory `i : Fin M`, retaining the
leading `N_int ≤ J` scaled modes `nestedPodStageOneMode U σ_i a_i i k`. -/
noncomputable def nestedPodIntermediate {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J) :
    Fin M → Fin N_int → H :=
  fun i k ↦ nestedPodStageOneMode U σ_i a_i i (Fin.castLE hN k)

theorem nestedPodIntermediate_def {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J) :
    nestedPodIntermediate U σ_i a_i N_int hN =
      fun i k ↦ nestedPodStageOneMode U σ_i a_i i (Fin.castLE hN k) := by rfl

@[simp, grind =]
theorem nestedPodIntermediate_apply {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J)
    (i : Fin M) (k : Fin N_int) :
    nestedPodIntermediate U σ_i a_i N_int hN i k =
      nestedPodStageOneMode U σ_i a_i i (Fin.castLE hN k) := by rfl

/-- The flattened Stage 2 snapshot ensemble `Fin (M * N_int) → H` obtained by horizontally
stacking `nestedPodIntermediate U σ_i a_i N_int hN` across all `M` parameter samples. -/
noncomputable def nestedPodEnsemble {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J) :
    Fin (M * N_int) → H :=
  snapshotEnsemble M N_int (nestedPodIntermediate U σ_i a_i N_int hN)

theorem nestedPodEnsemble_def {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J) :
    nestedPodEnsemble U σ_i a_i N_int hN =
      snapshotEnsemble M N_int (nestedPodIntermediate U σ_i a_i N_int hN) := by rfl

@[simp, grind =]
theorem nestedPodEnsemble_apply {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J)
    (i : Fin M) (k : Fin N_int) :
    nestedPodEnsemble U σ_i a_i N_int hN (snapshotIndexEquiv M N_int (i, k)) =
      nestedPodIntermediate U σ_i a_i N_int hN i k := by
  rw [nestedPodEnsemble_def]
  exact snapshotEnsemble_apply M N_int (nestedPodIntermediate U σ_i a_i N_int hN) i k

/-- The rank-`d` nested POD spatial basis (`d ≤ M * N_int`) extracted from a Stage 2 Sirovich
eigensystem `(σ_g, a_g)` of `nestedPodEnsemble U σ_i a_i N_int hN`. -/
noncomputable def nestedPodBasis {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J)
    (σ_g : Fin (M * N_int) → ℝ) (a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ)
    (d : ℕ) (hd : d ≤ M * N_int) : Fin d → H :=
  snapshotPodBasis (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g d hd

theorem nestedPodBasis_def {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J)
    (σ_g : Fin (M * N_int) → ℝ) (a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ)
    (d : ℕ) (hd : d ≤ M * N_int) :
    nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd =
      snapshotPodBasis (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g d hd := by rfl

@[simp, grind =]
theorem nestedPodBasis_apply {M J : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (N_int : ℕ) (hN : N_int ≤ J)
    (σ_g : Fin (M * N_int) → ℝ) (a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ)
    (d : ℕ) (hd : d ≤ M * N_int) (r : Fin d) :
    nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd r =
      snapshotPodMode (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g (Fin.castLE hd r) := by
  rw [nestedPodBasis_def, snapshotPodBasis_apply]

/-- Exact inner product of Stage 1 scaled modes: distinct modes are orthogonal and the self-inner
product equals `J * σ_i i k`. -/
theorem inner_nestedPodStageOneMode {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ} {i : Fin M}
    (heig : IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) (k l : Fin J) :
    ⟪nestedPodStageOneMode U σ_i a_i i k, nestedPodStageOneMode U σ_i a_i i l⟫_ℝ =
      if k = l then (J : ℝ) * σ_i i l else 0 := by
  rw [nestedPodStageOneMode_def, nestedPodStageOneMode_def, real_inner_smul_left,
    real_inner_smul_right, inner_snapshotPodMode heig k l]
  split_ifs with hkl hpos
  · subst hkl
    rw [← mul_assoc, Real.mul_self_sqrt hpos.le, mul_one]
  · subst hkl
    have hle : (J : ℝ) * σ_i i k ≤ 0 := not_lt.mp hpos
    have hnn : 0 ≤ (J : ℝ) * σ_i i k :=
      mul_nonneg (Nat.cast_nonneg J) (((isCorrelationEigenSystem_iff _ _ _).mp heig).2.1 k)
    rw [le_antisymm hle hnn, mul_zero, mul_zero]
  · simp

/-- Squared norm identity for Stage 1 scaled modes: `‖nestedPodStageOneMode U σ_i a_i i k‖ ^ 2 =
(J : ℝ) * σ_i i k`. -/
@[grind =]
theorem norm_nestedPodStageOneMode_sq {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ} {i : Fin M}
    (heig : IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) (k : Fin J) :
    ‖nestedPodStageOneMode U σ_i a_i i k‖ ^ 2 = (J : ℝ) * σ_i i k := by
  rw [← real_inner_self_eq_norm_sq, inner_nestedPodStageOneMode heig k k]
  simp

/-- Total squared norm of the truncated Stage 1 intermediate ensemble equals `J` times the sum
of captured Stage 1 POD energies. -/
theorem sum_norm_nestedPodIntermediate_sq {M J N_int : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) (hN : N_int ≤ J) :
    ∑ i : Fin M, ∑ k : Fin N_int, ‖nestedPodIntermediate U σ_i a_i N_int hN i k‖ ^ 2 =
      (J : ℝ) * ∑ i : Fin M, podCapturedEnergy (σ_i i) N_int := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [nestedPodIntermediate_apply, norm_nestedPodStageOneMode_sq (heig i), ← Finset.mul_sum]
  congr 1
  rw [podCapturedEnergy_def]
  exact Finset.sum_nbij (fun k : Fin N_int ↦ Fin.castLE hN k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hN h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

/-- Orthonormality of the leading `d` modes of `nestedPodBasis` when `0 < M * N_int` and the
leading `d` Stage 2 correlation eigenvalues are strictly positive. -/
theorem orthonormal_nestedPodBasis {M J N_int d : ℕ} (U : Fin M → Fin J → H)
    (σ_i : Fin M → Fin J → ℝ) (a_i : Fin M → Fin J → Fin J → ℝ) (hN : N_int ≤ J)
    {σ_g : Fin (M * N_int) → ℝ} {a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ}
    (heig : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g)
    (hMN : 0 < M * N_int) (hd : d ≤ M * N_int)
    (hpos : ∀ r : Fin d, 0 < σ_g (Fin.castLE hd r)) :
    Orthonormal ℝ (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) := by
  rw [nestedPodBasis_def]
  exact orthonormal_snapshotPodBasis heig hMN hd hpos

end StageOneDefs

/-! ### Stage 1 Parseval transfer identity -/

section ParsevalTransfer

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_castLE_eq_sum_filter_lt_local {α : Type*} [AddCommMonoid α] {J N_int : ℕ}
    (hN : N_int ≤ J) (f : Fin J → α) :
    ∑ k : Fin N_int, f (Fin.castLE hN k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin J ↦ j.val < N_int), f j :=
  Finset.sum_nbij (fun k : Fin N_int ↦ Fin.castLE hN k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hN h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact expansion of the Stage 1 truncated POD projection of `U i j` as a linear combination of
the scaled modes `nestedPodIntermediate U σ_i a_i N_int hN i k` with right-singular coefficients
`a_i i (Fin.castLE hN k) j`. -/
theorem podProject_snapshotPodBasis_eq_sum_nestedPodIntermediate {M J N_int : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    {i : Fin M} (heig : IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hJ : 0 < J) (hN : N_int ≤ J) (j : Fin J) :
    podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN) (U i j) =
      ∑ k : Fin N_int,
        a_i i (Fin.castLE hN k) j • nestedPodIntermediate U σ_i a_i N_int hN i k := by
  rw [podProject_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [snapshotPodBasis_apply, inner_snapshot_snapshotPodMode heig hJ j (Fin.castLE hN k),
    nestedPodIntermediate_apply, nestedPodStageOneMode_def, smul_smul, mul_comm]

/-- **Stage 1 Parseval transfer identity**: for any linear map `T : H →ₗ[ℝ] E`, the total squared
norm of `T` applied to the Stage 1 projections of trajectory `U i` equals the total squared norm of
`T` applied to the scaled modes `nestedPodIntermediate U σ_i a_i N_int hN i`. -/
theorem sum_norm_map_podProject_snapshotPodBasis_eq {M J N_int : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    {i : Fin M} (heig : IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) (T : H →ₗ[ℝ] E) :
    ∑ j : Fin J,
        ‖T (podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN) (U i j))‖ ^ 2 =
      ∑ k : Fin N_int, ‖T (nestedPodIntermediate U σ_i a_i N_int hN i k)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · obtain rfl : N_int = 0 := Nat.le_zero.mp hN
    simp
  · have hexpand : ∀ j : Fin J,
        T (podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN) (U i j)) =
          ∑ k : Fin N_int,
            a_i i (Fin.castLE hN k) j • T (nestedPodIntermediate U σ_i a_i N_int hN i k) :=
      fun j ↦ by
        rw [podProject_snapshotPodBasis_eq_sum_nestedPodIntermediate heig hJ hN j, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ map_smul T _ _
    simp_rw [hexpand, ← real_inner_self_eq_norm_sq, sum_inner]
    calc ∑ j : Fin J, ∑ k : Fin N_int,
          ⟪a_i i (Fin.castLE hN k) j • T (nestedPodIntermediate U σ_i a_i N_int hN i k),
            ∑ k' : Fin N_int,
              a_i i (Fin.castLE hN k') j • T (nestedPodIntermediate U σ_i a_i N_int hN i k')⟫_ℝ
        = ∑ k : Fin N_int, ∑ k' : Fin N_int,
            (∑ j : Fin J, a_i i (Fin.castLE hN k) j * a_i i (Fin.castLE hN k') j) *
              ⟪T (nestedPodIntermediate U σ_i a_i N_int hN i k),
                T (nestedPodIntermediate U σ_i a_i N_int hN i k')⟫_ℝ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ k : Fin N_int,
            ⟪T (nestedPodIntermediate U σ_i a_i N_int hN i k),
              T (nestedPodIntermediate U σ_i a_i N_int hN i k)⟫_ℝ := by
          have heig' := (isCorrelationEigenSystem_iff _ _ _).mp heig
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · have hnorm := heig'.2.2.1 (Fin.castLE hN k) (Fin.castLE hN k)
            simp only [↓reduceIte] at hnorm
            rw [hnorm, one_mul]
          · intro k' _ hk'
            have hcast : Fin.castLE hN k ≠ Fin.castLE hN k' :=
              fun h ↦ hk' (Fin.castLE_injective hN h).symm
            have horth := heig'.2.2.1 (Fin.castLE hN k) (Fin.castLE hN k')
            simp only [hcast, ↓reduceIte] at horth
            rw [horth, zero_mul]
          · intro hk; exact absurd (Finset.mem_univ k) hk

end ParsevalTransfer

/-! ### Exact equivalence of full-retention nested POD (`N_int = J`) and standard POD -/

private lemma podResidualEnergy_eq_of_zero_band {K r d : ℕ} {σ : Fin K → ℝ}
    (hrd : r ≤ d) (hzero : ∀ j : Fin K, r ≤ j.val → j.val < d → σ j = 0) :
    podResidualEnergy σ r = podResidualEnergy σ d := by
  rw [podResidualEnergy_def, podResidualEnergy_def]
  symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, le_trans hrd (Finset.mem_filter.mp hj).2⟩)
    fun j hj hjn ↦ hzero j (Finset.mem_filter.mp hj).2
      (not_le.mp fun hge ↦ hjn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩))

section FullRetentionEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every trajectory's empirical POD covariance operator equals the covariance operator of its
full-retention Stage 1 scaled POD modes (`nestedPodStageOneMode U σ_i a_i i`). -/
theorem snapshotPodOperator_nestedPodStageOneMode {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ} {i : Fin M}
    (heig : IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) (v : H) :
    snapshotPodOperator (nestedPodStageOneMode U σ_i a_i i) v = snapshotPodOperator (U i) v := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · rw [snapshotPodOperator_eq_sum_snapshotPodMode heig v, snapshotPodOperator_def]
    have hterm : ∀ k : Fin J,
        ⟪nestedPodStageOneMode U σ_i a_i i k, v⟫_ℝ • nestedPodStageOneMode U σ_i a_i i k =
          ((J : ℝ) * (σ_i i k * ⟪snapshotPodMode (U i) (σ_i i) (a_i i) k, v⟫_ℝ)) •
            snapshotPodMode (U i) (σ_i i) (a_i i) k := fun k ↦ by
      rw [nestedPodStageOneMode_def, real_inner_smul_left, smul_smul, mul_comm,
        ← mul_assoc (Real.sqrt ((J : ℝ) * σ_i i k)),
        Real.mul_self_sqrt
          (mul_nonneg (Nat.cast_nonneg J) (((isCorrelationEigenSystem_iff _ _ _).mp heig).2.1 k))]
      exact congrArg (· • snapshotPodMode (U i) (σ_i i) (a_i i) k) (by ring)
    simp_rw [hterm, mul_smul]
    rw [← Finset.smul_sum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne' : (J : ℝ) ≠ 0),
      one_smul]

/-- **Exact covariance equivalence at full retention (`N_int = J`)**:
`snapshotPodOperator (nestedPodEnsemble U σ_i a_i J le_rfl)` coincides pointwise on `H` with the
full-ensemble empirical covariance operator `empiricalPodOperator U`. -/
theorem snapshotPodOperator_nestedPodEnsemble_eq_empiricalPodOperator {M J : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) (v : H) :
    snapshotPodOperator (nestedPodEnsemble U σ_i a_i J le_rfl) v = empiricalPodOperator U v := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [empiricalPodOperator_eq_sum, snapshotPodOperator_def]
    simp
  · rcases Nat.eq_zero_or_pos J with rfl | hJ
    · rw [empiricalPodOperator_eq_sum, snapshotPodOperator_def]
      simp
    · rw [nestedPodEnsemble_def, snapshotPodOperator_def,
        sum_snapshotEnsemble M J (nestedPodIntermediate U σ_i a_i J le_rfl)
          (fun u ↦ ⟪u, v⟫_ℝ • u),
        empiricalPodOperator_eq_sum, Nat.cast_mul, mul_inv, ← smul_smul, ← smul_smul]
      congr 1
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hop := snapshotPodOperator_nestedPodStageOneMode (heig i) v
      simpa only [nestedPodIntermediate_apply, Fin.castLE_rfl, id_eq,
        snapshotPodOperator_def] using hop

/-- For any finite frame `ψ : Fin d → H`, the total squared projection residual over the
full-retention Stage 2 ensemble (`N_int = J`) equals the total squared projection residual over the
original snapshot ensemble `U`. -/
theorem sum_norm_sub_podProject_nestedPodEnsemble_full {M J d : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (ψ : Fin d → H) :
    ∑ m : Fin (M * J),
        ‖nestedPodEnsemble U σ_i a_i J le_rfl m -
          podProject ψ (nestedPodEnsemble U σ_i a_i J le_rfl m)‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ (U i j)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · rw [nestedPodEnsemble_def, sum_snapshotEnsemble M J
      (nestedPodIntermediate U σ_i a_i J le_rfl) (fun u ↦ ‖u - podProject ψ u‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let T : H →ₗ[ℝ] H := LinearMap.id - podProjectLM ψ
    have hparseval :=
      sum_norm_map_podProject_snapshotPodBasis_eq (heig i) le_rfl T
    have hrecon : ∀ j : Fin J,
        podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) J le_rfl) (U i j) = U i j :=
      fun j ↦ by
        rw [podProject_def]
        simp_rw [snapshotPodBasis_apply, Fin.castLE_rfl]
        exact (snapshot_eq_sum_snapshotPodMode (heig i) hJ j).symm
    have hT : ∀ u : H, T u = u - podProject ψ u := fun u ↦ by
      simp only [T, LinearMap.sub_apply, LinearMap.id_apply, podProjectLM_apply]
    simp_rw [hT, hrecon] at hparseval
    exact hparseval.symm

private lemma podProject_snapshotPodBasis_trunc_of_eq_zero {M d r : ℕ}
    {U : Fin M → H} (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ)
    (hd : d ≤ M) (hrd : r ≤ d) (hzero : ∀ j : Fin M, r ≤ j.val → j.val < d → σ j = 0) (v : H) :
    podProject (snapshotPodBasis U σ a d hd) v =
      podProject (snapshotPodBasis U σ a r (hrd.trans hd)) v := by
  let f : Fin M → H := fun j ↦ ⟪v, snapshotPodMode U σ a j⟫_ℝ • snapshotPodMode U σ a j
  rw [podProject_def, podProject_def]
  simp_rw [snapshotPodBasis_apply]
  change (∑ j : Fin d, f (Fin.castLE hd j)) = ∑ j : Fin r, f (Fin.castLE (hrd.trans hd) j)
  rw [sum_castLE_eq_sum_filter_lt_local hd f, sum_castLE_eq_sum_filter_lt_local (hrd.trans hd) f]
  symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hrd⟩)
    fun j hj hjn ↦ ?_
  have hrle : r ≤ j.val := not_lt.mp fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
  have hjd : j.val < d := (Finset.mem_filter.mp hj).2
  dsimp only [f]
  rw [snapshotPodMode_eq_zero_of_eigenvalue_eq_zero U σ a (hzero j hrle hjd), smul_zero]

private lemma positivePrefixCount_spec {M d : ℕ} {σ : Fin M → ℝ} (hanti : Antitone σ)
    (hnn : ∀ j : Fin M, 0 ≤ σ j) (hd : d ≤ M) :
    let r := (Finset.univ.filter (fun j : Fin d ↦ 0 < σ (Fin.castLE hd j))).card
    r ≤ d ∧ (∀ k : Fin r, 0 < σ (Fin.castLE (le_trans (by
      exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin d)) hd) k)) ∧
      (∀ j : Fin M, r ≤ j.val → j.val < d → σ j = 0) := by
  classical
  let s := Finset.univ.filter (fun j : Fin d ↦ 0 < σ (Fin.castLE hd j))
  let r := s.card
  have hrd : r ≤ d := (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin d)
  have hmem : ∀ j : Fin d, j ∈ s ↔ j.val < r := fun j ↦ by
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ s := fun k hk ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        have hkj : k ≤ j := Finset.mem_Iic.mp hk
        exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2
          (hanti (show Fin.castLE hd k ≤ Fin.castLE hd j from Fin.le_iff_val_le_val.mpr hkj))
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hle
      exact hle
    · intro hlt
      by_contra hnot
      have hs_sub : s ⊆ Finset.Iio j := fun k hk ↦ by
        refine Finset.mem_Iio.mpr ?_
        by_contra hle
        have hk_gt : 0 < σ (Fin.castLE hd k) := (Finset.mem_filter.mp hk).2
        have hkj : Fin.castLE hd j ≤ Fin.castLE hd k := Fin.le_iff_val_le_val.mpr (not_lt.mp hle)
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hk_gt (hanti hkj)⟩)
      have hle := Finset.card_le_card hs_sub
      rw [Fin.card_Iio] at hle
      exact absurd hle (not_le_of_gt hlt)
  refine ⟨hrd, fun k ↦ ?_, fun j hjr hjd ↦ ?_⟩
  · have hk : (⟨k.val, lt_of_lt_of_le k.isLt hrd⟩ : Fin d) ∈ s := (hmem _).mpr k.isLt
    exact (Finset.mem_filter.mp hk).2
  · have hjnot : (⟨j.val, hjd⟩ : Fin d) ∉ s := fun hs ↦ by
      have hlt := (hmem _).mp hs
      change j.val < r at hlt
      exact absurd hjr (not_le_of_gt hlt)
    have hle : σ (Fin.castLE hd ⟨j.val, hjd⟩) ≤ 0 := by
      by_contra hpos
      exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩)
    exact le_antisymm hle (hnn j)

private lemma podResidualEnergy_nestedPod_full_le {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    {σ_g : Fin (M * J) → ℝ} {a_g : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i J le_rfl) σ_g a_g)
    {σ_s : Fin (M * J) → ℝ} {a_s : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_s : IsCorrelationEigenSystem (snapshotEnsemble M J U) σ_s a_s)
    {d : ℕ} (hd : d ≤ M * J) :
    podResidualEnergy σ_g d ≤ podResidualEnergy σ_s d := by
  rcases Nat.eq_zero_or_pos (M * J) with hMN0 | hMN_pos
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [hMN0]
  · let r := (Finset.univ.filter (fun j : Fin d ↦ 0 < σ_s (Fin.castLE hd j))).card
    have heig_s' := (isCorrelationEigenSystem_iff _ _ _).mp heig_s
    have heig_g' := (isCorrelationEigenSystem_iff _ _ _).mp heig_g
    have hspec := positivePrefixCount_spec heig_s'.1 heig_s'.2.1 hd
    have hrd : r ≤ d := hspec.1
    have hrM : r ≤ M * J := hrd.trans hd
    have hpos : ∀ k : Fin r, 0 < σ_s (Fin.castLE hrM k) := hspec.2.1
    have hzero_band : ∀ j : Fin (M * J), r ≤ j.val → j.val < d → σ_s j = 0 := hspec.2.2
    let ψ := snapshotPodBasis (snapshotEnsemble M J U) σ_s a_s r hrM
    have hψ : Orthonormal ℝ ψ := orthonormal_snapshotPodBasis heig_s hMN_pos hrM hpos
    have hopt := sum_norm_sub_podProject_snapshotPodBasis_sq_le heig_g hrM hψ
    rw [sum_norm_sub_podProject_snapshotPodBasis_sq heig_g hrM,
      sum_norm_sub_podProject_nestedPodEnsemble_full heig_i ψ,
      ← sum_snapshotEnsemble M J U (fun u ↦ ‖u - podProject ψ u‖ ^ 2),
      sum_norm_sub_podProject_snapshotPodBasis_sq heig_s hrM] at hopt
    have hres_r : podResidualEnergy σ_g r ≤ podResidualEnergy σ_s r := by
      have hmul : ((M * J : ℕ) : ℝ) * podResidualEnergy σ_g r ≤
          ((M * J : ℕ) : ℝ) * podResidualEnergy σ_s r := by
        simpa only [podResidualEnergy_def] using hopt
      exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hMN_pos)
    have hanti_g : podResidualEnergy σ_g d ≤ podResidualEnergy σ_g r :=
      podResidualEnergy_anti heig_g'.2.1 hrd
    have hpart_s : podResidualEnergy σ_s r = podResidualEnergy σ_s d :=
      podResidualEnergy_eq_of_zero_band hrd hzero_band
    linarith

/-- **Exact residual-energy equivalence at full retention (`N_int = J`)**: for every rank
`d ≤ M * J`, the Stage 2 residual energy equals the standard POD residual energy. -/
theorem podResidualEnergy_nestedPod_full {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    {σ_g : Fin (M * J) → ℝ} {a_g : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i J le_rfl) σ_g a_g)
    {σ_s : Fin (M * J) → ℝ} {a_s : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_s : IsCorrelationEigenSystem (snapshotEnsemble M J U) σ_s a_s)
    {d : ℕ} (hd : d ≤ M * J) :
    podResidualEnergy σ_g d = podResidualEnergy σ_s d := by
  refine le_antisymm
    (podResidualEnergy_nestedPod_full_le heig_i heig_g heig_s hd) ?_
  rcases Nat.eq_zero_or_pos (M * J) with hMN0 | hMN_pos
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [hMN0]
  · let r := (Finset.univ.filter (fun j : Fin d ↦ 0 < σ_g (Fin.castLE hd j))).card
    have heig_g' := (isCorrelationEigenSystem_iff _ _ _).mp heig_g
    have heig_s' := (isCorrelationEigenSystem_iff _ _ _).mp heig_s
    have hspec := positivePrefixCount_spec heig_g'.1 heig_g'.2.1 hd
    have hrd : r ≤ d := hspec.1
    have hrM : r ≤ M * J := hrd.trans hd
    have hpos : ∀ k : Fin r, 0 < σ_g (Fin.castLE hrM k) := hspec.2.1
    have hzero_band : ∀ j : Fin (M * J), r ≤ j.val → j.val < d → σ_g j = 0 := hspec.2.2
    let ψ := nestedPodBasis U σ_i a_i J le_rfl σ_g a_g r hrM
    have hψ : Orthonormal ℝ ψ := orthonormal_nestedPodBasis U σ_i a_i le_rfl heig_g hMN_pos hrM hpos
    have hopt := sum_norm_sub_podProject_snapshotPodBasis_sq_le heig_s hrM hψ
    rw [sum_norm_sub_podProject_snapshotPodBasis_sq heig_s hrM,
      sum_snapshotEnsemble M J U (fun u ↦ ‖u - podProject ψ u‖ ^ 2),
      ← sum_norm_sub_podProject_nestedPodEnsemble_full heig_i ψ] at hopt
    have hstage2 :
        ∑ m : Fin (M * J),
            ‖nestedPodEnsemble U σ_i a_i J le_rfl m -
              podProject ψ (nestedPodEnsemble U σ_i a_i J le_rfl m)‖ ^ 2 =
          ((M * J : ℕ) : ℝ) * podResidualEnergy σ_g r := by
      change ∑ m : Fin (M * J),
          ‖nestedPodEnsemble U σ_i a_i J le_rfl m -
            podProject (snapshotPodBasis (nestedPodEnsemble U σ_i a_i J le_rfl) σ_g a_g r hrM)
              (nestedPodEnsemble U σ_i a_i J le_rfl m)‖ ^ 2 =
        ((M * J : ℕ) : ℝ) * podResidualEnergy σ_g r
      rw [sum_norm_sub_podProject_snapshotPodBasis_sq heig_g hrM, podResidualEnergy_def]
    rw [hstage2] at hopt
    have hres_r : podResidualEnergy σ_s r ≤ podResidualEnergy σ_g r := by
      have hmul : ((M * J : ℕ) : ℝ) * podResidualEnergy σ_s r ≤
          ((M * J : ℕ) : ℝ) * podResidualEnergy σ_g r := by
        simpa only [podResidualEnergy_def] using hopt
      exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hMN_pos)
    have hanti_s : podResidualEnergy σ_s d ≤ podResidualEnergy σ_s r :=
      podResidualEnergy_anti heig_s'.2.1 hrd
    have hpart_g : podResidualEnergy σ_g r = podResidualEnergy σ_g d :=
      podResidualEnergy_eq_of_zero_band hrd hzero_band
    linarith

/-- **Exact eigenvalue-by-eigenvalue equivalence at full retention (`N_int = J`)**: every sorted
Stage 2 eigenvalue $\sigma_{\mathrm{g}, k}$ equals the corresponding standard POD eigenvalue
$\sigma_{\mathrm{std}, k}$. -/
theorem eigenvalue_nestedPod_full {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    {σ_g : Fin (M * J) → ℝ} {a_g : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i J le_rfl) σ_g a_g)
    {σ_s : Fin (M * J) → ℝ} {a_s : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_s : IsCorrelationEigenSystem (snapshotEnsemble M J U) σ_s a_s)
    (k : Fin (M * J)) : σ_g k = σ_s k := by
  have hres0 := podResidualEnergy_nestedPod_full heig_i heig_g heig_s (by omega : k.val ≤ M * J)
  have hres1 :=
    podResidualEnergy_nestedPod_full heig_i heig_g heig_s (by omega : k.val + 1 ≤ M * J)
  have hsplit : ∀ σ : Fin (M * J) → ℝ,
      podResidualEnergy σ k.val = σ k + podResidualEnergy σ (k.val + 1) := fun σ ↦ by
    rw [podResidualEnergy_def, podResidualEnergy_def]
    have hmem : k ∈ Finset.univ.filter (fun j : Fin (M * J) ↦ k.val ≤ j.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    rw [← Finset.add_sum_erase _ σ hmem]
    congr 1
    refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    omega
  rw [hsplit σ_g, hsplit σ_s, hres1] at hres0
  linarith

/-- Exact captured energy ratio equivalence at full retention (`N_int = J`) for every rank `d`. -/
theorem podEnergyRatio_nestedPod_full {M J : ℕ} {U : Fin M → Fin J → H}
    {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    {σ_g : Fin (M * J) → ℝ} {a_g : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i J le_rfl) σ_g a_g)
    {σ_s : Fin (M * J) → ℝ} {a_s : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_s : IsCorrelationEigenSystem (snapshotEnsemble M J U) σ_s a_s)
    (d : ℕ) : podEnergyRatio σ_g d = podEnergyRatio σ_s d := by
  have heq : σ_g = σ_s := funext (eigenvalue_nestedPod_full heig_i heig_g heig_s)
  rw [heq]

end FullRetentionEquivalence

/-! ### Two-stage error decomposition, bounds, and quasi-optimality -/

section NestedPodBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma sqrt_sum_norm_add_sq_le {ι : Type*} [Fintype ι] (f g : ι → H) :
    Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
  have hsum_f : 0 ≤ ∑ i : ι, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_g : 0 ≤ ∑ i : ι, ‖g i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_sq : (∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2 ≤
      (∑ i : ι, ‖f i‖ ^ 2) * (∑ i : ι, ‖g i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖f i‖) (fun i ↦ ‖g i‖)
  have hcs : ∑ i : ι, ‖f i‖ * ‖g i‖ ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
    rw [← Real.sqrt_mul hsum_f]
    exact Real.sqrt_le_sqrt hcs_sq |>.trans_eq' (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hpt : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤
      ∑ i : ι, ‖f i‖ ^ 2 + 2 * ∑ i : ι, ‖f i‖ * ‖g i‖ + ∑ i : ι, ‖g i‖ ^ 2 := by
    calc ∑ i : ι, ‖f i + g i‖ ^ 2
        ≤ ∑ i : ι, (‖f i‖ + ‖g i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le (f i) (g i))
      _ = ∑ i : ι, (‖f i‖ ^ 2 + 2 * (‖f i‖ * ‖g i‖) + ‖g i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : ι, ‖f i‖ ^ 2 + 2 * ∑ i : ι, ‖f i‖ * ‖g i‖ + ∑ i : ι, ‖g i‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_sq :
      (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2 =
        ∑ i : ι, ‖f i‖ ^ 2 + 2 * (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) *
          Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) + ∑ i : ι, ‖g i‖ ^ 2 := by
    rw [add_sq, Real.sq_sqrt hsum_f, Real.sq_sqrt hsum_g]
    ring
  have hle : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2 := by
    linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Stage 1 projected residuals evaluated with any linear map `podProject ψ` agree identically with
the Stage 2 ensemble residuals `nestedPodEnsemble U σ_i a_i N_int hN`. -/
theorem sum_norm_sub_podProject_nestedPodEnsemble_eq_sum {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) (ψ : Fin d → H) :
    ∑ m : Fin (M * N_int),
        ‖nestedPodEnsemble U σ_i a_i N_int hN m -
          podProject ψ (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin J,
        ‖podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN) (U i j) -
          podProject ψ (podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN)
            (U i j))‖ ^ 2 := by
  rw [nestedPodEnsemble_def, sum_snapshotEnsemble M N_int
    (nestedPodIntermediate U σ_i a_i N_int hN) (fun u ↦ ‖u - podProject ψ u‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let T : H →ₗ[ℝ] H := LinearMap.id - podProjectLM ψ
  have hT : ∀ u : H, T u = u - podProject ψ u := fun u ↦ by
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply, podProjectLM_apply]
  simpa only [hT] using (sum_norm_map_podProject_snapshotPodBasis_eq (heig i) hN T).symm

/-- Exact Stage 2 projection residual energy of `nestedPodBasis` evaluated on `nestedPodEnsemble`.
-/
theorem sum_norm_sub_podProject_nestedPodBasis_stageTwo_sq {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (hN : N_int ≤ J) {σ_g : Fin (M * N_int) → ℝ}
    {a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g)
    (hd : d ≤ M * N_int) :
    ∑ m : Fin (M * N_int),
        ‖nestedPodEnsemble U σ_i a_i N_int hN m -
          podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd)
            (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2 =
      ((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d := by
  rw [nestedPodBasis_def, sum_norm_sub_podProject_snapshotPodBasis_sq heig_g hd,
    podResidualEnergy_def]

/-- **General Minkowski residual bound for any orthonormal frame `ψ : Fin d → H`**:
the $\ell^2$ snapshot error of `ψ` on `U` is bounded by the $\ell^2$ error of `ψ` on the Stage 1
compressed ensemble `nestedPodEnsemble` plus the root Stage 1 truncation residual energy. -/
theorem sqrt_sum_norm_sub_podProject_le_of_nestedPod {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) {ψ : Fin d → H} (hψ : Orthonormal ℝ ψ) :
    Real.sqrt (∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ (U i j)‖ ^ 2) ≤
      Real.sqrt (∑ m : Fin (M * N_int),
        ‖nestedPodEnsemble U σ_i a_i N_int hN m -
          podProject ψ (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2) +
      Real.sqrt (∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int) := by
  let U_proj : Fin M → Fin J → H :=
    fun i j ↦ podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN) (U i j)
  let f : Fin (M * J) → H :=
    fun p ↦ let q := (snapshotIndexEquiv M J).symm p
      U_proj q.1 q.2 - podProject ψ (U_proj q.1 q.2)
  let g : Fin (M * J) → H :=
    fun p ↦ let q := (snapshotIndexEquiv M J).symm p
      (U q.1 q.2 - U_proj q.1 q.2) - podProject ψ (U q.1 q.2 - U_proj q.1 q.2)
  have hfg : ∀ p : Fin (M * J),
      let q := (snapshotIndexEquiv M J).symm p
      U q.1 q.2 - podProject ψ (U q.1 q.2) = f p + g p := fun p ↦ by
    dsimp only [f, g]
    rw [podProject_sub]
    abel
  have hlhs_eq : ∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ (U i j)‖ ^ 2 =
      ∑ p : Fin (M * J), ‖f p + g p‖ ^ 2 := by
    rw [← Fintype.sum_prod_type', ← (snapshotIndexEquiv M J).symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hfg p]
  have hf_eq : ∑ p : Fin (M * J), ‖f p‖ ^ 2 =
      ∑ m : Fin (M * N_int),
        ‖nestedPodEnsemble U σ_i a_i N_int hN m -
          podProject ψ (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2 := by
    rw [sum_norm_sub_podProject_nestedPodEnsemble_eq_sum heig hN ψ,
      ← (snapshotIndexEquiv M J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, U_proj]
  have hg_le : ∑ p : Fin (M * J), ‖g p‖ ^ 2 ≤
      ∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int := by
    rw [← (snapshotIndexEquiv M J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∑ j : Fin J, ‖g (snapshotIndexEquiv M J (i, j))‖ ^ 2
        ≤ ∑ j : Fin J, ‖U i j - U_proj i j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [g, Equiv.symm_apply_apply]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
            (norm_sub_podProject_le hψ (U i j - U_proj i j))
      _ = (J : ℝ) * podResidualEnergy (σ_i i) N_int := by
          rw [sum_norm_sub_podProject_snapshotPodBasis_sq (heig i) hN, podResidualEnergy_def]
  rw [hlhs_eq]
  refine (sqrt_sum_norm_add_sq_le f g).trans ?_
  rw [hf_eq]
  exact add_le_add_right (Real.sqrt_le_sqrt hg_le) _

/-- **Two-stage nested POD Minkowski error bound** (requiring zero positivity hypotheses on
eigenvalues):
`√(∑ i, ∑ j, ‖U i j - podProject φ_nested (U i j)‖^2)` is at most
`√((M * N_int) * E_res(σ_g, d)) + √(∑ i, J * E_res(σ_i i, N_int))`. -/
theorem sqrt_sum_norm_sub_podProject_nestedPodBasis_le {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) {σ_g : Fin (M * N_int) → ℝ}
    {a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g)
    (hd : d ≤ M * N_int) :
    Real.sqrt (∑ i : Fin M, ∑ j : Fin J,
        ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2) ≤
      Real.sqrt (((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d) +
        Real.sqrt (∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int) := by
  let r := (Finset.univ.filter (fun j : Fin d ↦ 0 < σ_g (Fin.castLE hd j))).card
  have heig_g' := (isCorrelationEigenSystem_iff _ _ _).mp heig_g
  have hspec := positivePrefixCount_spec heig_g'.1 heig_g'.2.1 hd
  have hrd : r ≤ d := hspec.1
  have hrM : r ≤ M * N_int := hrd.trans hd
  have hpos : ∀ k : Fin r, 0 < σ_g (Fin.castLE hrM k) := hspec.2.1
  have hzero_band : ∀ j : Fin (M * N_int), r ≤ j.val → j.val < d → σ_g j = 0 := hspec.2.2
  let ψ := nestedPodBasis U σ_i a_i N_int hN σ_g a_g r hrM
  have hproj : ∀ v : H,
      podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) v = podProject ψ v :=
    fun v ↦ podProject_snapshotPodBasis_trunc_of_eq_zero σ_g a_g hd hrd hzero_band v
  have hψ : Orthonormal ℝ ψ := by
    rcases Nat.eq_zero_or_pos (M * N_int) with h0 | hpos_MN
    · have hr0 : r = 0 := by omega
      rw [orthonormal_iff_ite]; intro i; exact absurd i.isLt (by omega)
    · exact orthonormal_nestedPodBasis U σ_i a_i hN heig_g hpos_MN hrM hpos
  have hres_r : podResidualEnergy σ_g r = podResidualEnergy σ_g d :=
    podResidualEnergy_eq_of_zero_band hrd hzero_band
  have hbound := sqrt_sum_norm_sub_podProject_le_of_nestedPod heig_i hN hψ
  simp_rw [hproj]
  refine hbound.trans_eq ?_
  congr 1
  rw [show ψ = nestedPodBasis U σ_i a_i N_int hN σ_g a_g r hrM from rfl,
    sum_norm_sub_podProject_nestedPodBasis_stageTwo_sq hN heig_g hrM, hres_r]

/-- **Two-stage nested POD squared residual bound (factor-2 inequality)**:
`∑ i, ∑ j, ‖U i j - podProject φ_nested (U i j)‖^2` is at most
`2 * ((M * N_int) * E_res(σ_g, d)) + 2 * ∑ i, J * E_res(σ_i i, N_int)`. -/
theorem sum_norm_sub_podProject_nestedPodBasis_sq_le {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) {σ_g : Fin (M * N_int) → ℝ}
    {a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g)
    (hd : d ≤ M * N_int) :
    ∑ i : Fin M, ∑ j : Fin J,
        ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2 ≤
      2 * (((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d) +
        2 * ∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int := by
  let a : ℝ := Real.sqrt (((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d)
  let b : ℝ := Real.sqrt (∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int)
  have hA : 0 ≤ ((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d :=
    mul_nonneg (Nat.cast_nonneg _)
      (podResidualEnergy_nonneg ((isCorrelationEigenSystem_iff _ _ _).mp heig_g).2.1 d)
  have hB : 0 ≤ ∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _)
        (podResidualEnergy_nonneg ((isCorrelationEigenSystem_iff _ _ _).mp (heig_i i)).2.1 N_int)
  have hL : 0 ≤ ∑ i : Fin M, ∑ j : Fin J,
      ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmink : Real.sqrt (∑ i : Fin M, ∑ j : Fin J,
      ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2) ≤
      a + b :=
    sqrt_sum_norm_sub_podProject_nestedPodBasis_le heig_i hN heig_g hd
  have hsq : ∑ i : Fin M, ∑ j : Fin J,
      ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2 ≤
      (a + b) ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hmink
    rwa [Real.sq_sqrt hL] at h
  have hab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  calc ∑ i : Fin M, ∑ j : Fin J,
        ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2
      ≤ 2 * a ^ 2 + 2 * b ^ 2 := hsq.trans hab
    _ = 2 * (((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d) +
          2 * ∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int := by
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]

private lemma sqrt_sum_norm_sub_podProject_nestedPodEnsemble_le {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ}
    {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) {ψ : Fin d → H} (hψ : Orthonormal ℝ ψ) :
    Real.sqrt (∑ m : Fin (M * N_int),
        ‖nestedPodEnsemble U σ_i a_i N_int hN m -
          podProject ψ (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ (U i j)‖ ^ 2) +
        Real.sqrt (∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int) := by
  let U_proj : Fin M → Fin J → H :=
    fun i j ↦ podProject (snapshotPodBasis (U i) (σ_i i) (a_i i) N_int hN) (U i j)
  let f : Fin (M * J) → H :=
    fun p ↦ let q := (snapshotIndexEquiv M J).symm p
      U q.1 q.2 - podProject ψ (U q.1 q.2)
  let g : Fin (M * J) → H :=
    fun p ↦ let q := (snapshotIndexEquiv M J).symm p
      (U_proj q.1 q.2 - U q.1 q.2) - podProject ψ (U_proj q.1 q.2 - U q.1 q.2)
  have hfg : ∀ p : Fin (M * J),
      let q := (snapshotIndexEquiv M J).symm p
      U_proj q.1 q.2 - podProject ψ (U_proj q.1 q.2) = f p + g p := fun p ↦ by
    dsimp only [f, g]
    rw [podProject_sub]
    abel
  have hlhs_eq :
      ∑ m : Fin (M * N_int),
          ‖nestedPodEnsemble U σ_i a_i N_int hN m -
            podProject ψ (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2 =
        ∑ p : Fin (M * J), ‖f p + g p‖ ^ 2 := by
    rw [sum_norm_sub_podProject_nestedPodEnsemble_eq_sum heig_i hN ψ,
      ← (snapshotIndexEquiv M J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hp := hfg (snapshotIndexEquiv M J (i, j))
    simp only [Equiv.symm_apply_apply] at hp
    exact congrArg (‖·‖ ^ 2) hp
  have hf_eq : ∑ p : Fin (M * J), ‖f p‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ (U i j)‖ ^ 2 := by
    rw [← (snapshotIndexEquiv M J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f]
  have hg_le : ∑ p : Fin (M * J), ‖g p‖ ^ 2 ≤
      ∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int := by
    rw [← (snapshotIndexEquiv M J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∑ j : Fin J, ‖g (snapshotIndexEquiv M J (i, j))‖ ^ 2
        ≤ ∑ j : Fin J, ‖U i j - U_proj i j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [g, Equiv.symm_apply_apply]
          have hnorm_neg : ‖U_proj i j - U i j‖ = ‖U i j - U_proj i j‖ := norm_sub_rev _ _
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
            ((norm_sub_podProject_le hψ (U_proj i j - U i j)).trans_eq hnorm_neg)
      _ = (J : ℝ) * podResidualEnergy (σ_i i) N_int := by
          rw [sum_norm_sub_podProject_snapshotPodBasis_sq (heig_i i) hN, podResidualEnergy_def]
  rw [hlhs_eq]
  refine (sqrt_sum_norm_add_sq_le f g).trans ?_
  rw [hf_eq]
  exact add_le_add_right (Real.sqrt_le_sqrt hg_le) _

/-- **Two-stage nested POD quasi-optimality**: for any orthonormal rank-`d` frame `ψ : Fin d → H`
(`d ≤ M * N_int`), the nested POD basis achieves root-sum-square error on the full ensemble `U`
within twice the Stage 1 root residual energy of `ψ`. -/
theorem sqrt_sum_norm_sub_podProject_nestedPodBasis_quasiOptimal {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) {σ_g : Fin (M * N_int) → ℝ}
    {a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g)
    (hd : d ≤ M * N_int) {ψ : Fin d → H} (hψ : Orthonormal ℝ ψ) :
    Real.sqrt (∑ i : Fin M, ∑ j : Fin J,
        ‖U i j - podProject (nestedPodBasis U σ_i a_i N_int hN σ_g a_g d hd) (U i j)‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ (U i j)‖ ^ 2) +
        2 * Real.sqrt (∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int) := by
  have h1 := sqrt_sum_norm_sub_podProject_nestedPodBasis_le heig_i hN heig_g hd
  rw [← sum_norm_sub_podProject_nestedPodBasis_stageTwo_sq hN heig_g hd, nestedPodBasis_def] at h1
  have hopt := sum_norm_sub_podProject_snapshotPodBasis_sq_le heig_g hd hψ
  have hstage2 := sqrt_sum_norm_sub_podProject_nestedPodEnsemble_le heig_i hN hψ
  have h1' := h1.trans (add_le_add_left (Real.sqrt_le_sqrt hopt) _)
  rw [nestedPodBasis_def]
  linarith

/-- **Ky Fan tail-spectrum stability of nested POD relative to standard POD**:
for every target rank `d ≤ M * N_int`, the difference between the root Stage 2 residual energy
`√((M * N_int) * E_res(σ_g, d))` and the root standard-POD residual energy
`√((M * J) * E_res(σ_s, d))` is bounded by the root Stage 1 temporal truncation energy
`√(∑ i, J * E_res(σ_i i, N_int))`. -/
theorem abs_sqrt_podResidualEnergy_nestedPod_sub_le {M J N_int d : ℕ}
    {U : Fin M → Fin J → H} {σ_i : Fin M → Fin J → ℝ} {a_i : Fin M → Fin J → Fin J → ℝ}
    (heig_i : ∀ i : Fin M, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i))
    (hN : N_int ≤ J) {σ_g : Fin (M * N_int) → ℝ}
    {a_g : Fin (M * N_int) → Fin (M * N_int) → ℝ}
    (heig_g : IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i N_int hN) σ_g a_g)
    {σ_s : Fin (M * J) → ℝ} {a_s : Fin (M * J) → Fin (M * J) → ℝ}
    (heig_s : IsCorrelationEigenSystem (snapshotEnsemble M J U) σ_s a_s)
    (hd : d ≤ M * N_int) :
    |Real.sqrt (((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d) -
        Real.sqrt (((M * J : ℕ) : ℝ) * podResidualEnergy σ_s d)| ≤
      Real.sqrt (∑ i : Fin M, (J : ℝ) * podResidualEnergy (σ_i i) N_int) := by
  have hd_s : d ≤ M * J := hd.trans (Nat.mul_le_mul_left M hN)
  have heig_s' := (isCorrelationEigenSystem_iff _ _ _).mp heig_s
  have heig_g' := (isCorrelationEigenSystem_iff _ _ _).mp heig_g
  rw [abs_sub_le_iff]
  constructor
  · let r_s := (Finset.univ.filter (fun j : Fin d ↦ 0 < σ_s (Fin.castLE hd_s j))).card
    have hspec_s := positivePrefixCount_spec heig_s'.1 heig_s'.2.1 hd_s
    have hrs_d : r_s ≤ d := hspec_s.1
    have hrs_MN : r_s ≤ M * N_int := hrs_d.trans hd
    have hrs_MJ : r_s ≤ M * J := hrs_d.trans hd_s
    let ψ_s := snapshotPodBasis (snapshotEnsemble M J U) σ_s a_s r_s hrs_MJ
    have hψ_s : Orthonormal ℝ ψ_s := by
      rcases Nat.eq_zero_or_pos (M * J) with h0 | hpos_MJ
      · have hr0 : r_s = 0 := by omega
        rw [orthonormal_iff_ite]; intro i; exact absurd i.isLt (by omega)
      · exact orthonormal_snapshotPodBasis heig_s hpos_MJ hrs_MJ hspec_s.2.1
    have hres_s : podResidualEnergy σ_s r_s = podResidualEnergy σ_s d :=
      podResidualEnergy_eq_of_zero_band hrs_d hspec_s.2.2
    have hmono_g : podResidualEnergy σ_g d ≤ podResidualEnergy σ_g r_s := by
      rw [podResidualEnergy_def, podResidualEnergy_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, le_trans hrs_d (Finset.mem_filter.mp hj).2⟩)
        fun j _ _ ↦ heig_g'.2.1 j
    have hopt_g : ((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g r_s ≤
        ∑ m : Fin (M * N_int),
          ‖nestedPodEnsemble U σ_i a_i N_int hN m -
            podProject ψ_s (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2 := by
      rw [← sum_norm_sub_podProject_nestedPodBasis_stageTwo_sq hN heig_g hrs_MN,
        nestedPodBasis_def]
      exact sum_norm_sub_podProject_snapshotPodBasis_sq_le heig_g hrs_MN hψ_s
    have hsum_s : ∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ_s (U i j)‖ ^ 2 =
        ((M * J : ℕ) : ℝ) * podResidualEnergy σ_s d := by
      rw [← sum_snapshotEnsemble M J U (fun u ↦ ‖u - podProject ψ_s u‖ ^ 2), ← hres_s,
        sum_norm_sub_podProject_snapshotPodBasis_sq heig_s hrs_MJ, podResidualEnergy_def]
    have hst := sqrt_sum_norm_sub_podProject_nestedPodEnsemble_le heig_i hN hψ_s
    rw [hsum_s] at hst
    have hle1 : Real.sqrt (((M * N_int : ℕ) : ℝ) * podResidualEnergy σ_g d) ≤
        Real.sqrt (∑ m : Fin (M * N_int),
          ‖nestedPodEnsemble U σ_i a_i N_int hN m -
            podProject ψ_s (nestedPodEnsemble U σ_i a_i N_int hN m)‖ ^ 2) :=
      Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hmono_g (Nat.cast_nonneg _)).trans hopt_g)
    linarith
  · let r_g := (Finset.univ.filter (fun j : Fin d ↦ 0 < σ_g (Fin.castLE hd j))).card
    have hspec_g := positivePrefixCount_spec heig_g'.1 heig_g'.2.1 hd
    have hrg_d : r_g ≤ d := hspec_g.1
    have hrg_MN : r_g ≤ M * N_int := hrg_d.trans hd
    have hrg_MJ : r_g ≤ M * J := hrg_d.trans hd_s
    let ψ_g := nestedPodBasis U σ_i a_i N_int hN σ_g a_g r_g hrg_MN
    have hψ_g : Orthonormal ℝ ψ_g := by
      rcases Nat.eq_zero_or_pos (M * N_int) with h0 | hpos_MN
      · have hr0 : r_g = 0 := by omega
        rw [orthonormal_iff_ite]; intro i; exact absurd i.isLt (by omega)
      · exact orthonormal_nestedPodBasis U σ_i a_i hN heig_g hpos_MN hrg_MN hspec_g.2.1
    have hres_g : podResidualEnergy σ_g r_g = podResidualEnergy σ_g d :=
      podResidualEnergy_eq_of_zero_band hrg_d hspec_g.2.2
    have hmono_s : podResidualEnergy σ_s d ≤ podResidualEnergy σ_s r_g := by
      rw [podResidualEnergy_def, podResidualEnergy_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, le_trans hrg_d (Finset.mem_filter.mp hj).2⟩)
        fun j _ _ ↦ heig_s'.2.1 j
    have hopt_s : ((M * J : ℕ) : ℝ) * podResidualEnergy σ_s r_g ≤
        ∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ_g (U i j)‖ ^ 2 := by
      have h1 : ((M * J : ℕ) : ℝ) * podResidualEnergy σ_s r_g =
          ∑ p : Fin (M * J),
            ‖snapshotEnsemble M J U p -
              podProject (snapshotPodBasis (snapshotEnsemble M J U) σ_s a_s r_g hrg_MJ)
                (snapshotEnsemble M J U p)‖ ^ 2 := by
        rw [sum_norm_sub_podProject_snapshotPodBasis_sq heig_s hrg_MJ, podResidualEnergy_def]
      rw [h1, ← sum_snapshotEnsemble M J U (fun u ↦ ‖u - podProject ψ_g u‖ ^ 2)]
      exact sum_norm_sub_podProject_snapshotPodBasis_sq_le heig_s hrg_MJ hψ_g
    have hst := sqrt_sum_norm_sub_podProject_le_of_nestedPod heig_i hN hψ_g
    rw [show ψ_g = nestedPodBasis U σ_i a_i N_int hN σ_g a_g r_g hrg_MN from rfl,
      sum_norm_sub_podProject_nestedPodBasis_stageTwo_sq hN heig_g hrg_MN, hres_g] at hst
    have hle2 : Real.sqrt (((M * J : ℕ) : ℝ) * podResidualEnergy σ_s d) ≤
        Real.sqrt (∑ i : Fin M, ∑ j : Fin J, ‖U i j - podProject ψ_g (U i j)‖ ^ 2) :=
      Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hmono_s (Nat.cast_nonneg _)).trans hopt_s)
    linarith

end NestedPodBounds

/-! ### Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Nontrivial full-retention equivalence witness on `EuclideanSpace ℝ (Fin 2)`:
for two trajectories `U 0 = [2 e₀, e₁]` and `U 1 = [e₀, 2 e₁]` (`M = 2, J = 2`), Stage 2 of
nested POD at `N_int = 2 = J` reproduces `empiricalPodOperator U` identically, preserves the sorted
correlation spectrum `(5/2, 5/2)` of standard POD, and yields identical residual energy `5/2` at
rank `d = 1`. -/
theorem nestedPod_full_equivalence_witness_fin_two :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let U : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i j ↦ if i = j then (2 : ℝ) • e j else e j
    ∃ (σ_i : Fin 2 → Fin 2 → ℝ) (a_i : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (σ_g σ_s : Fin 4 → ℝ) (a_g a_s : Fin 4 → Fin 4 → ℝ),
      (∀ i : Fin 2, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) ∧
      IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i 2 le_rfl) σ_g a_g ∧
      IsCorrelationEigenSystem (snapshotEnsemble 2 2 U) σ_s a_s ∧
      (∀ v, snapshotPodOperator (nestedPodEnsemble U σ_i a_i 2 le_rfl) v =
        empiricalPodOperator U v) ∧
      (∀ k : Fin 4, σ_g k = σ_s k) ∧
      podResidualEnergy σ_g 1 = podResidualEnergy σ_s 1 := by
  intro e U
  have heig_i_ex : ∀ i : Fin 2, ∃ σ a, IsCorrelationEigenSystem (U i) σ a :=
    fun i ↦ exists_isCorrelationEigenSystem (U i)
  choose σ_ex a_ex heig_ex using heig_i_ex
  obtain ⟨σ_g, a_g, heig_g⟩ :=
    exists_isCorrelationEigenSystem (nestedPodEnsemble U σ_ex a_ex 2 le_rfl)
  obtain ⟨σ_s, a_s, heig_s⟩ := exists_isCorrelationEigenSystem (snapshotEnsemble 2 2 U)
  exact ⟨σ_ex, a_ex, σ_g, σ_s, a_g, a_s, heig_ex, heig_g, heig_s,
    fun v ↦ snapshotPodOperator_nestedPodEnsemble_eq_empiricalPodOperator heig_ex v,
    fun k ↦ eigenvalue_nestedPod_full heig_ex heig_g heig_s k,
    podResidualEnergy_nestedPod_full heig_ex heig_g heig_s (by decide)⟩

/-- Nontrivial intermediate-truncation witness on `EuclideanSpace ℝ (Fin 2)` separating
`N_int = 1 < 2 = J`: for `U 0 = [2 e₀, e₁]` and `U 1 = [2 e₀, e₁]`, Stage 1 retains leading
mode `2 e₀` per trajectory (`σ_i i = (2, 1/2)`), leaving strictly positive Stage 1 residual energy
`∑ i, 2 * podResidualEnergy (σ_i i) 1 = 2` and positive rank-1 nested POD residual `2 > 0`, while
verifying the exact Minkowski and squared two-stage bounds. -/
theorem nestedPod_truncation_witness_fin_two :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let U : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ j ↦ if j = 0 then (2 : ℝ) • e 0 else e 1
    ∃ (σ_i : Fin 2 → Fin 2 → ℝ) (a_i : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (σ_g : Fin 2 → ℝ) (a_g : Fin 2 → Fin 2 → ℝ),
      (∀ i : Fin 2, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i)) ∧
      IsCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i 1 (by decide)) σ_g a_g ∧
      0 < (∑ i : Fin 2, (2 : ℝ) * podResidualEnergy (σ_i i) 1) ∧
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2,
          ‖U i j - podProject (nestedPodBasis U σ_i a_i 1 (by decide) σ_g a_g 1 (by decide))
            (U i j)‖ ^ 2) ≤
        Real.sqrt (((2 * 1 : ℕ) : ℝ) * podResidualEnergy σ_g 1) +
          Real.sqrt (∑ i : Fin 2, (2 : ℝ) * podResidualEnergy (σ_i i) 1) ∧
      ∑ i : Fin 2, ∑ j : Fin 2,
          ‖U i j - podProject (nestedPodBasis U σ_i a_i 1 (by decide) σ_g a_g 1 (by decide))
            (U i j)‖ ^ 2 ≤
        2 * (((2 * 1 : ℕ) : ℝ) * podResidualEnergy σ_g 1) +
          2 * ∑ i : Fin 2, (2 : ℝ) * podResidualEnergy (σ_i i) 1 := by
  intro e U
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let σ_0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else (1 / 2 : ℝ)
  let σ_i : Fin 2 → Fin 2 → ℝ := fun _ ↦ σ_0
  let a_0 : Fin 2 → Fin 2 → ℝ := fun k m ↦ if k = m then 1 else 0
  let a_i : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ ↦ a_0
  have hnorm0 : ‖(2 : ℝ) • e 0‖ ^ 2 = 4 := by
    simp only [norm_smul, Real.norm_ofNat, he.1 0]; norm_num
  have hnorm1 : ‖e 1‖ ^ 2 = 1 := by simp [he.1 1]
  have hinner01 : ⟪(2 : ℝ) • e 0, e 1⟫_ℝ = 0 := by
    simp [real_inner_smul_left, he.2 (by decide : (0 : Fin 2) ≠ 1)]
  have hinner10 : ⟪e 1, (2 : ℝ) • e 0⟫_ℝ = 0 := by rw [real_inner_comm, hinner01]
  have heig_i : ∀ i : Fin 2, IsCorrelationEigenSystem (U i) (σ_i i) (a_i i) := by
    intro i
    rw [isCorrelationEigenSystem_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp [σ_i, σ_0] at hkl ⊢; norm_num
    · intro k; fin_cases k <;> simp [σ_i, σ_0]
    · intro k l; fin_cases k <;> fin_cases l <;> simp [a_i, a_0]
    · intro k; ext m
      fin_cases k <;> fin_cases m <;>
        simp only [snapshotCorrelationMatrix_apply, U, a_i, a_0, σ_i, σ_0, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
          zero_ne_one, one_ne_zero, real_inner_self_eq_norm_sq, hnorm0, hnorm1, hinner01,
          hinner10] <;>
        norm_num
  obtain ⟨σ_g, a_g, heig_g⟩ :=
    exists_isCorrelationEigenSystem (nestedPodEnsemble U σ_i a_i 1 (by decide))
  have hres_pos : 0 < ∑ i : Fin 2, (2 : ℝ) * podResidualEnergy (σ_i i) 1 := by
    have h1 : podResidualEnergy σ_0 1 = 1 / 2 := by
      rw [podResidualEnergy_def, Finset.sum_filter, Fin.sum_univ_two]; simp [σ_0]
    simp only [σ_i, h1, Fin.sum_univ_two]; norm_num
  exact ⟨σ_i, a_i, σ_g, a_g, heig_i, heig_g, hres_pos,
    sqrt_sum_norm_sub_podProject_nestedPodBasis_le heig_i (by decide) heig_g (by decide),
    sum_norm_sub_podProject_nestedPodBasis_sq_le heig_i (by decide) heig_g (by decide)⟩

end Witnesses

end PaperLib.ReducedOrder
