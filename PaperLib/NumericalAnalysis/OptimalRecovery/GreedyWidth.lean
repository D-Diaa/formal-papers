module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Weak Greedy Reduced-Basis Approximation and Kolmogorov $n$-Width Rates

This module develops Hadamard's determinant inequality for real square matrices, weak greedy
reduced-basis sequences in normed and inner product spaces, the DeVore–Petrova–Wojtaszczyk (2013)
Hilbert-space Gram–Schmidt volume bound and dyadic recurrence inequalities, polynomial, exponential,
and stretched-exponential Kolmogorov $n$-width rate preservation theorems, and an explicit
infinite-dimensional witness in $\ell^2(\mathbb{N}, \mathbb{R})$.

All Hilbert-space results are proved over arbitrary real inner product spaces
`[NormedAddCommGroup V] [InnerProductSpace ℝ V]` without imposing finite dimensionality on the
ambient space `V`.

## Main declarations

* `Matrix.det_sq_le_prod_col_norm_sq`: Hadamard's determinant inequality
  $(\det B)^2 \le \prod_j \sum_i B_{ij}^2$ for $B \in M_{m \times m}(\mathbb{R})$.
* `OptimalRecovery.greedySpan`, `OptimalRecovery.greedySpan_def`,
  `OptimalRecovery.greedySpan_zero`, `OptimalRecovery.greedySpan_succ`,
  `OptimalRecovery.greedySpan_mono`, `OptimalRecovery.mem_greedySpan_of_lt`,
  `OptimalRecovery.instFiniteDimensionalGreedySpan`,
  `OptimalRecovery.finrank_greedySpan_le`, `OptimalRecovery.rank_greedySpan_le`,
  `OptimalRecovery.instHasOrthogonalProjectionGreedySpan`: finite-dimensional spans of greedy
  prefixes and their orthogonal projections.
* `OptimalRecovery.IsWeakGreedySeq`, `OptimalRecovery.isWeakGreedySeq_def`,
  `OptimalRecovery.isWeakGreedySeq_iff`, `OptimalRecovery.IsWeakGreedySeq.mem`,
  `OptimalRecovery.IsWeakGreedySeq.mul_worstApproxError_le_infDist`,
  `OptimalRecovery.exists_isWeakGreedySeq_of_isCompact`,
  `OptimalRecovery.exists_isWeakGreedySeq_of_isBounded`: $\gamma$-weak greedy sequences and
  existence on nonempty compact ($\gamma = 1$) and bounded ($\gamma < 1$) subsets.
* `OptimalRecovery.dpw_hilbert_volume_bound`,
  `OptimalRecovery.worstApproxError_greedySpan_two_mul_sq_le`,
  `OptimalRecovery.worstApproxError_greedySpan_four_mul_sq_le`: DeVore–Petrova–Wojtaszczyk (2013)
  Hilbert volume bound and dyadic recurrence inequalities.
* `OptimalRecovery.worstApproxError_le_rpow_of_kolmogorovWidth_le`,
  `OptimalRecovery.worstApproxError_le_exp_of_kolmogorovWidth_le`,
  `OptimalRecovery.worstApproxError_le_stretchedExp_of_kolmogorovWidth_le`: polynomial,
  exponential, and stretched-exponential Kolmogorov $n$-width rate preservation for weak greedy
  algorithms.
* `OptimalRecovery.expSpikeSeq`, `OptimalRecovery.expSpikeSet`,
  `OptimalRecovery.not_finiteDimensional_lp_nat_two`,
  `OptimalRecovery.isBounded_expSpikeSet`, `OptimalRecovery.isWeakGreedySeq_expSpikeSeq`,
  `OptimalRecovery.worstApproxError_expSpikeSet_greedySpan`,
  `OptimalRecovery.kolmogorovWidth_expSpikeSet_le`,
  `OptimalRecovery.kolmogorovWidth_expSpikeSet_pos`: non-degenerate infinite-dimensional witness in
  $\ell^2(\mathbb{N}, \mathbb{R})$.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

/-! ### 1. Hadamard's Determinant Inequality -/

namespace Matrix

/-- **Hadamard's determinant inequality**: for every real $m \times m$ matrix $B$, the squared
determinant $(\det B)^2$ is bounded above by the product of the squared Euclidean norms of the
columns of $B$. See R. DeVore, G. Petrova, and P. Wojtaszczyk, *Constructive Approximation*
37(3):455–466, 2013. -/
theorem det_sq_le_prod_col_norm_sq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (B.det) ^ 2 ≤ ∏ j : Fin m, ∑ i : Fin m, (B i j) ^ 2 := by
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
  have htoMat : b.toBasis.toMatrix v = B := by ext i j; simp [b, v, Module.Basis.toMatrix_apply]
  have hdet_v : b.toBasis.det v = B.det := by rw [Module.Basis.det_apply, htoMat]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis hfin v
  have hfactor : b.toBasis.det v = b.toBasis.det e * e.toBasis.det v := by
    simpa using congrFun (congrArg DFunLike.coe (b.toBasis.det.eq_smul_basis_det e.toBasis)) v
  have hnorm_le : ‖B.det‖ ≤ ∏ j : Fin m, ‖v j‖ := by
    rw [← hdet_v, hfactor, norm_mul, b.det_to_matrix_orthonormalBasis e, one_mul,
      InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
    gcongr with j
    simpa [e.norm_eq_one j] using norm_inner_le_norm (𝕜 := ℝ) (e j) (v j)
  calc
    (B.det) ^ 2 = ‖B.det‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (∏ j : Fin m, ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ∏ j : Fin m, ‖v j‖ ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = ∏ j : Fin m, ∑ i : Fin m, (B i j) ^ 2 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]

end Matrix

/-! ### 2. Weak Greedy Sequences and Greedy Spans -/

namespace OptimalRecovery

section GreedySpanModule

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The $k$-step greedy subspace $\mathrm{span}_{\mathbb{R}}\{u_0, \dots, u_{k - 1}\}$ generated by
the first $k$ terms of a sequence `u : ℕ → V`. -/
def greedySpan (u : ℕ → V) (k : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (u '' Set.Iio k)

/-- Definitional formula for `OptimalRecovery.greedySpan`. -/
theorem greedySpan_def (u : ℕ → V) (k : ℕ) :
    greedySpan u k = Submodule.span ℝ (u '' Set.Iio k) := rfl

@[simp]
theorem greedySpan_zero (u : ℕ → V) : greedySpan u 0 = ⊥ := by
  simp [greedySpan_def]

/-- Inductive expansion of `OptimalRecovery.greedySpan` at `k + 1`. -/
theorem greedySpan_succ (u : ℕ → V) (k : ℕ) :
    greedySpan u (k + 1) = greedySpan u k ⊔ Submodule.span ℝ {u k} := by
  have hIio : Set.Iio (k + 1) = Set.Iio k ∪ {k} := by
    ext j; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [greedySpan_def, greedySpan_def, hIio, Set.image_union, Set.image_singleton,
    Submodule.span_union]

/-- The sequence of greedy subspaces `greedySpan u` is monotone with respect to `k`. -/
theorem greedySpan_mono (u : ℕ → V) : Monotone (greedySpan u) := fun _ _ hjk ↦
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hjk))

/-- Every vector `u j` with `j < k` belongs to `greedySpan u k`. -/
theorem mem_greedySpan_of_lt (u : ℕ → V) {j k : ℕ} (hjk : j < k) : u j ∈ greedySpan u k :=
  Submodule.subset_span ⟨j, hjk, rfl⟩

/-- Every greedy subspace `greedySpan u k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalGreedySpan (u : ℕ → V) (k : ℕ) :
    FiniteDimensional ℝ (greedySpan u k) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_lt_nat k).image u)

/-- The dimension `Module.finrank ℝ (greedySpan u k)` is at most `k`. -/
theorem finrank_greedySpan_le (u : ℕ → V) (k : ℕ) : Module.finrank ℝ (greedySpan u k) ≤ k := by
  classical
  have himg : u '' Set.Iio k = ↑((Finset.range k).image u) := by ext x; simp
  rw [greedySpan_def, himg]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))

/-- The cardinal rank `Module.rank ℝ (greedySpan u k)` is at most `k`. -/
theorem rank_greedySpan_le (u : ℕ → V) (k : ℕ) : Module.rank ℝ (greedySpan u k) ≤ k := by
  rw [← Module.finrank_eq_rank]
  exact_mod_cast finrank_greedySpan_le u k

private lemma exists_seq_of_step {P : Submodule ℝ V → V → Prop}
    (hstep : ∀ W : Submodule ℝ V, ∃ x : V, P W x) :
    ∃ u : ℕ → V, ∀ k : ℕ, P (greedySpan u k) (u k) := by
  classical
  choose next hnext using hstep
  let tuple : ∀ k : ℕ, Fin k → V :=
    Nat.rec Fin.elim0 fun _ prev ↦ Fin.snoc prev (next (Submodule.span ℝ (Set.range prev)))
  have hprefix : ∀ {j k : ℕ} (hjk : j ≤ k) (i : Fin j),
      tuple k (Fin.castLE hjk i) = tuple j i := by
    intro j k hjk
    induction hjk with
    | refl => intro _; rfl
    | @step _ hjm ih =>
        intro i
        have hcast : Fin.castLE (Nat.le_succ_of_le hjm) i = (Fin.castLE hjm i).castSucc := rfl
        rw [hcast]
        exact (Fin.snoc_castSucc _ _ (Fin.castLE hjm i)).trans (ih i)
  let u : ℕ → V := fun k ↦ tuple (k + 1) (Fin.last k)
  have hu_eq : ∀ k : ℕ, u k = next (Submodule.span ℝ (Set.range (tuple k))) := fun k ↦
    @Fin.snoc_last k (fun _ ↦ V) (next (Submodule.span ℝ (Set.range (tuple k)))) (tuple k)
  have hspan : ∀ k : ℕ, greedySpan u k = Submodule.span ℝ (Set.range (tuple k)) := by
    intro k
    rw [greedySpan_def]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hcast : Fin.castLE (Nat.succ_le_of_lt hj) (Fin.last j) = ⟨j, hj⟩ := rfl
      exact ⟨⟨j, hj⟩, hcast ▸ hprefix (Nat.succ_le_of_lt hj) (Fin.last j)⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      have hcast : Fin.castLE (Nat.succ_le_of_lt hj) (Fin.last j) = ⟨j, hj⟩ := rfl
      exact ⟨j, hj, (hcast ▸ hprefix (Nat.succ_le_of_lt hj) (Fin.last j)).symm⟩
  refine ⟨u, fun k ↦ ?_⟩
  rw [hspan k, hu_eq k]
  exact hnext _

end GreedySpanModule

section GreedySpanInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every greedy subspace `greedySpan u k` admits an orthogonal projection in `V`, without requiring
completeness or finite dimensionality of the ambient inner product space `V`. -/
instance instHasOrthogonalProjectionGreedySpan (u : ℕ → V) (k : ℕ) :
    (greedySpan u k).HasOrthogonalProjection := inferInstance

end GreedySpanInnerProduct

section WeakGreedyNormed

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A sequence `u : ℕ → V` is a $\gamma$-weak greedy sequence in `M : Set V` if at every step `k`,
`u k ∈ M` and the distance from `u k` to `greedySpan u k` achieves at least $\gamma$ times the
worst-case approximation error `Metric.worstApproxError M (greedySpan u k)`. See R. DeVore,
G. Petrova, and P. Wojtaszczyk, *Constructive Approximation* 37(3):455–466, 2013, and P. Binev,
A. Cohen, W. Dahmen, R. DeVore, G. Petrova, and P. Wojtaszczyk, *SIAM J. Math. Anal.*
43(3):1457–1472, 2011. -/
def IsWeakGreedySeq (γ : ℝ) (M : Set V) (u : ℕ → V) : Prop :=
  ∀ k : ℕ, u k ∈ M ∧
    γ * Metric.worstApproxError M (greedySpan u k) ≤ Metric.infDist (u k) (greedySpan u k)

/-- Definitional formula for `OptimalRecovery.IsWeakGreedySeq`. -/
theorem isWeakGreedySeq_def (γ : ℝ) (M : Set V) (u : ℕ → V) :
    IsWeakGreedySeq γ M u = (∀ k : ℕ, u k ∈ M ∧
      γ * Metric.worstApproxError M (greedySpan u k) ≤ Metric.infDist (u k) (greedySpan u k)) := rfl

@[simp, grind =]
theorem isWeakGreedySeq_iff (γ : ℝ) (M : Set V) (u : ℕ → V) :
    IsWeakGreedySeq γ M u ↔ ∀ k : ℕ, u k ∈ M ∧
      γ * Metric.worstApproxError M (greedySpan u k) ≤ Metric.infDist (u k) (greedySpan u k) :=
  Iff.rfl

/-- Every term of a $\gamma$-weak greedy sequence belongs to the target set `M`. -/
theorem IsWeakGreedySeq.mem {γ : ℝ} {M : Set V} {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) (k : ℕ) :
    u k ∈ M := (hu k).1

/-- Greedy selection lower bound at step `k` for a $\gamma$-weak greedy sequence. -/
theorem IsWeakGreedySeq.mul_worstApproxError_le_infDist {γ : ℝ} {M : Set V} {u : ℕ → V}
    (hu : IsWeakGreedySeq γ M u) (k : ℕ) :
    γ * Metric.worstApproxError M (greedySpan u k) ≤ Metric.infDist (u k) (greedySpan u k) :=
  (hu k).2

/-- Every nonempty compact subset `M` of a seminormed `ℝ`-space admits a pure ($\gamma = 1$) greedy
sequence. -/
theorem exists_isWeakGreedySeq_of_isCompact {M : Set V} (hM_ne : M.Nonempty) (hM : IsCompact M) :
    ∃ u : ℕ → V, IsWeakGreedySeq 1 M u := by
  simp only [isWeakGreedySeq_iff]
  refine exists_seq_of_step
    (P := fun W x ↦ x ∈ M ∧ 1 * Metric.worstApproxError M W ≤ Metric.infDist x W) fun W ↦ ?_
  obtain ⟨x₀, hx₀M, hx₀max⟩ := hM.exists_isMaxOn hM_ne
    (Metric.continuous_infDist_pt (W : Set V)).continuousOn
  exact ⟨x₀, hx₀M, (one_mul _).trans_le
    (Metric.worstApproxError_le Metric.infDist_nonneg fun _ hx ↦ hx₀max hx)⟩

/-- Every nonempty bounded subset `M` of a seminormed `ℝ`-space admits a $\gamma$-weak greedy
sequence for every parameter $\gamma < 1$ (in particular for $0 < \gamma < 1$). -/
theorem exists_isWeakGreedySeq_of_isBounded {M : Set V} (hM_ne : M.Nonempty)
    (hM : Bornology.IsBounded M) {γ : ℝ} (hγ : γ < 1) :
    ∃ u : ℕ → V, IsWeakGreedySeq γ M u := by
  simp only [isWeakGreedySeq_iff]
  refine exists_seq_of_step
    (P := fun W x ↦ x ∈ M ∧ γ * Metric.worstApproxError M W ≤ Metric.infDist x W) fun W ↦ ?_
  set E := Metric.worstApproxError M W
  rcases (Metric.worstApproxError_nonneg M W).eq_or_lt with hE0 | hEpos
  · obtain ⟨x₀, hx₀M⟩ := hM_ne
    exact ⟨x₀, hx₀M, by simp [E, ← hE0, Metric.infDist_nonneg]⟩
  · have hlt : γ * E < sSup ((fun x ↦ Metric.infDist x (W : Set V)) '' M) := by
      rw [← Metric.worstApproxError_def]; change γ * E < E; nlinarith
    obtain ⟨_, ⟨x₀, hx₀M, rfl⟩, hx₀gt⟩ :=
      (lt_csSup_iff (Metric.bddAbove_image_infDist_of_isBounded hM W) (hM_ne.image _)).mp hlt
    exact ⟨x₀, hx₀M, hx₀gt.le⟩

end WeakGreedyNormed

/-! ### 3. DeVore–Petrova–Wojtaszczyk Hilbert Volume & Dyadic Recurrence Bounds -/

section DPWBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma finiteDimensional_of_rank_le_nat (Y : Submodule ℝ V) {n : ℕ}
    (hY : Module.rank ℝ Y ≤ n) : FiniteDimensional ℝ Y := by
  have hlt : Module.rank ℝ Y < Cardinal.aleph0 := hY.trans_lt Cardinal.natCast_lt_aleph0
  have : Finite _ := (Module.Basis.ofVectorSpace ℝ Y).finite_index_of_rank_lt_aleph0 hlt
  exact Module.Finite.of_basis (Module.Basis.ofVectorSpace ℝ Y)

private lemma prod_le_arith_mean_pow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hcard : s.card = k) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / k) ^ k := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (k : ℝ)⁻¹) f
    (fun _ _ ↦ by positivity) (by simp [hcard, hk_ne]) hf
  rw [Real.finsetProd_rpow _ _ hf, ← Finset.mul_sum, ← div_eq_inv_mul] at hamgm
  have hprod : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hamgm k
  rwa [Real.rpow_inv_natCast_pow hprod (by omega)] at hpow

/-- Constructs the lower-triangular Gram–Schmidt residual basis `e : Fin m → V` in
`(greedySpan u K)ᗮ` and matrix `G` with determinant lower bound across `K, ..., K + m - 1`. -/
private lemma exists_greedy_gramSchmidt_matrix {M : Set V} {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V}
    (hu : IsWeakGreedySeq γ M u) (K m : ℕ)
    (hσ_pos : ∀ r : Fin m, 0 < Metric.worstApproxError M (greedySpan u (K + r.1))) :
    ∃ (e : Fin m → V) (G : Matrix (Fin m) (Fin m) ℝ),
      Orthonormal ℝ e ∧ (∀ r : Fin m, e r ∈ (greedySpan u K)ᗮ) ∧
      (∀ i j : Fin m, G i j = ⟪u (K + i.1), e j⟫_ℝ) ∧
      γ ^ m * ∏ r : Fin m, Metric.worstApproxError M (greedySpan u (K + r.1)) ≤ G.det := by
  let z : Fin m → V := fun r ↦ u (K + r.1) - (greedySpan u (K + r.1)).starProjection (u (K + r.1))
  have hz_norm_ge : ∀ r : Fin m,
      γ * Metric.worstApproxError M (greedySpan u (K + r.1)) ≤ ‖z r‖ := fun r ↦ by
    rw [← Metric.infDist_eq_norm_sub_starProjection (greedySpan u (K + r.1)) (u (K + r.1))]
    exact hu.mul_worstApproxError_le_infDist (K + r.1)
  have hz_pos : ∀ r : Fin m, 0 < ‖z r‖ := fun r ↦
    lt_of_lt_of_le (mul_pos hγ (hσ_pos r)) (hz_norm_ge r)
  have hz_mem_succ : ∀ r : Fin m, z r ∈ greedySpan u (K + r.1 + 1) := fun r ↦
    sub_mem (mem_greedySpan_of_lt u (Nat.lt_succ_self _))
      (greedySpan_mono u (Nat.le_succ _)
        ((greedySpan u (K + r.1)).starProjection_apply_mem (u (K + r.1))))
  let e : Fin m → V := fun r ↦ ‖z r‖⁻¹ • z r
  have he_orth_span : ∀ r : Fin m, e r ∈ (greedySpan u (K + r.1))ᗮ := fun r ↦
    Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal (u (K + r.1)))
  have he_orth_K : ∀ r : Fin m, e r ∈ (greedySpan u K)ᗮ := fun r ↦
    Submodule.orthogonal_le (greedySpan_mono u (Nat.le_add_right K r.1)) (he_orth_span r)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hei : e i ∈ greedySpan u (K + j.1) := Submodule.smul_mem _ _
        (greedySpan_mono u (by omega : K + i.1 + 1 ≤ K + j.1) (hz_mem_succ i))
      simp [hij.ne, (he_orth_span j) (e i) hei]
    · simp only [↓reduceIte]; dsimp only [e]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hnz : ‖z i‖ ≠ 0 := (hz_pos i).ne'
      field_simp [hnz]
    · have hej : e j ∈ greedySpan u (K + i.1) := Submodule.smul_mem _ _
        (greedySpan_mono u (by omega : K + j.1 + 1 ≤ K + i.1) (hz_mem_succ j))
      simp only [hji.ne', ↓reduceIte]; rw [real_inner_comm]
      exact (he_orth_span i) (e j) hej
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ⟪u (K + i.1), e j⟫_ℝ
  have hG_lower : G.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    exact (he_orth_span j) (u (K + i.1)) (mem_greedySpan_of_lt u (Nat.add_lt_add_left hij' K))
  have hG_diag : ∀ i : Fin m, G i i = ‖z i‖ := fun i ↦ by
    change ⟪u (K + i.1), e i⟫_ℝ = ‖z i‖
    have hdecomp : u (K + i.1) = z i + (greedySpan u (K + i.1)).starProjection (u (K + i.1)) :=
      (sub_add_cancel _ _).symm
    have hp0 : ⟪(greedySpan u (K + i.1)).starProjection (u (K + i.1)), e i⟫_ℝ = 0 :=
      (he_orth_span i) _ ((greedySpan u (K + i.1)).starProjection_apply_mem (u (K + i.1)))
    rw [hdecomp, inner_add_left, hp0, add_zero]; dsimp only [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnz : ‖z i‖ ≠ 0 := (hz_pos i).ne'
    field_simp [hnz]
  refine ⟨e, G, he_ortho, he_orth_K, fun _ _ ↦ rfl, ?_⟩
  rw [Matrix.det_of_isLowerTriangular G hG_lower]
  calc
    γ ^ m * ∏ r : Fin m, Metric.worstApproxError M (greedySpan u (K + r.1))
        = ∏ r : Fin m, (γ * Metric.worstApproxError M (greedySpan u (K + r.1))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ r : Fin m, G r r := by
          gcongr with r
          · exact fun i _ ↦ mul_nonneg hγ.le (hσ_pos i).le
          · rw [hG_diag r]; exact hz_norm_ge r

/-- Rotates an orthonormal system `e : Fin m → V` inside `span(range e)` to an orthonormal family
`ψ : Fin m → V` whose last `m - n` vectors are orthogonal to a rank-`≤ n` subspace `Y`. -/
private lemma exists_adapted_orthonormal_matrix {u : ℕ → V} {K n m : ℕ}
    {e : Fin m → V} (he_ortho : Orthonormal ℝ e) {U₀ Y : Submodule ℝ V}
    (he_U₀ : ∀ r : Fin m, e r ∈ U₀ᗮ) (hY : Module.rank ℝ Y ≤ n)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : ∀ i j : Fin m, G i j = ⟪u (K + i.1), e j⟫_ℝ) :
    ∃ (ψ : Fin m → V) (B : Matrix (Fin m) (Fin m) ℝ),
      Orthonormal ℝ ψ ∧ (∀ s : Fin m, ψ s ∈ U₀ᗮ) ∧ (∀ s : Fin m, n ≤ s.1 → ψ s ∈ Yᗮ) ∧
      (∀ i s : Fin m, B i s = ⟪u (K + i.1), ψ s⟫_ℝ) ∧ (B.det) ^ 2 = (G.det) ^ 2 := by
  classical
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range e)
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have hW_dim : Module.finrank ℝ W = m := by
    simpa [W] using finrank_span_eq_card he_ortho.linearIndependent
  let eW : Fin m → W := fun j ↦ ⟨e j, Submodule.subset_span (Set.mem_range_self j)⟩
  have heW_ortho : Orthonormal ℝ eW := by
    rw [orthonormal_iff_ite]; intro i j; simpa [eW] using orthonormal_iff_ite.mp he_ortho i j
  have heW_span : ⊤ ≤ Submodule.span ℝ (Set.range eW) := by
    have hmap : (Submodule.span ℝ (Set.range eW)).map W.subtype = W := by
      rw [Submodule.map_span]
      have himg : W.subtype '' Set.range eW = Set.range e := by ext x; simp [eW]
      rw [himg]
    intro w _
    have hw : (w : V) ∈ (Submodule.span ℝ (Set.range eW)).map W.subtype := hmap.symm ▸ w.2
    rcases hw with ⟨w', hw', hval⟩
    exact (Subtype.ext hval : w' = w) ▸ hw'
  let be : OrthonormalBasis (Fin m) ℝ W := OrthonormalBasis.mk heW_ortho heW_span
  have hW_sub_U₀ : W ≤ U₀ᗮ := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact he_U₀ j)
  have _ : FiniteDimensional ℝ Y := finiteDimensional_of_rank_le_nat Y hY
  have hY_dim : Module.finrank ℝ Y ≤ n := by rw [← Module.finrank_eq_rank] at hY; exact_mod_cast hY
  let YW : Submodule ℝ W := Y.map W.orthogonalProjectionOnto.toLinearMap
  let k := Module.finrank ℝ YW
  have hk_le_n : k ≤ n :=
    (Submodule.finrank_map_le W.orthogonalProjectionOnto.toLinearMap Y).trans hY_dim
  have hk_add : k + Module.finrank ℝ (YWᗮ : Submodule ℝ W) = m :=
    (Submodule.finrank_add_eq_of_isCompl YW.isCompl_orthogonal).trans hW_dim
  let b1 : OrthonormalBasis (Fin k) ℝ YW := stdOrthonormalBasis ℝ YW
  let b2 : OrthonormalBasis (Fin (Module.finrank ℝ (YWᗮ : Submodule ℝ W))) ℝ YWᗮ :=
    stdOrthonormalBasis ℝ YWᗮ
  let ψW : Fin m → W := fun s ↦
    if hs : s.1 < k then (b1 ⟨s.1, hs⟩ : W) else (b2 ⟨s.1 - k, by omega⟩ : W)
  have hψW_ortho : Orthonormal ℝ ψW := by
    rw [orthonormal_iff_ite]; intro r s
    by_cases hr : r.1 < k <;> by_cases hs : s.1 < k
    · simp only [ψW, hr, hs, ↓reduceDIte]; rw [← Submodule.coe_inner]
      have hb1 := orthonormal_iff_ite.mp b1.orthonormal ⟨r.1, hr⟩ ⟨s.1, hs⟩
      by_cases hrs : r = s
      · subst hrs; simpa only [↓reduceIte] using hb1
      · have hne : (⟨r.1, hr⟩ : Fin k) ≠ ⟨s.1, hs⟩ := fun h ↦ hrs (Fin.ext (Fin.mk.inj h))
        simp only [hrs, ↓reduceIte]; simpa only [hne, ↓reduceIte] using hb1
    · have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
      simp only [ψW, hr, hs, ↓reduceDIte, hrs, ↓reduceIte]
      exact (b2 ⟨s.1 - k, by omega⟩).2 (b1 ⟨r.1, hr⟩).1 (b1 ⟨r.1, hr⟩).2
    · have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
      simp only [ψW, hr, hs, ↓reduceDIte, hrs, ↓reduceIte]; rw [real_inner_comm]
      exact (b2 ⟨r.1 - k, by omega⟩).2 (b1 ⟨s.1, hs⟩).1 (b1 ⟨s.1, hs⟩).2
    · simp only [ψW, hr, hs, ↓reduceDIte]; rw [← Submodule.coe_inner]
      have hb2 := orthonormal_iff_ite.mp b2.orthonormal ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩
      by_cases hrs : r = s
      · subst hrs; simpa only [↓reduceIte] using hb2
      · have hne : (⟨r.1 - k, by omega⟩ : Fin (Module.finrank ℝ (YWᗮ : Submodule ℝ W))) ≠
            ⟨s.1 - k, by omega⟩ := fun h ↦
          hrs (Fin.ext (by have := Fin.mk.inj h; omega))
        simp only [hrs, ↓reduceIte]; simpa only [hne, ↓reduceIte] using hb2
  let ψ : Fin m → V := fun s ↦ (ψW s : V)
  have hψ_ortho : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]; intro r s; simpa [ψ] using orthonormal_iff_ite.mp hψW_ortho r s
  have hψ_orth_Y : ∀ s : Fin m, n ≤ s.1 → ψ s ∈ Yᗮ := fun s hs y hy ↦ by
    have hnot : ¬ s.1 < k := by omega
    have hψs_mem : ψW s ∈ YWᗮ := by simp only [ψW, hnot, ↓reduceDIte]; exact (b2 _).2
    have hself : W.starProjection (ψ s) = ψ s := Submodule.starProjection_eq_self_iff.mpr (ψW s).2
    calc
      ⟪y, ψ s⟫_ℝ = ⟪y, W.starProjection (ψ s)⟫_ℝ := by rw [hself]
      _ = ⟪W.starProjection y, ψ s⟫_ℝ := (W.inner_starProjection_left_eq_right y (ψ s)).symm
      _ = ⟪(W.orthogonalProjectionOnto y : V), (ψW s : V)⟫_ℝ := by
            rw [W.coe_orthogonalProjectionOnto_apply]
      _ = ⟪W.orthogonalProjectionOnto y, ψW s⟫_ℝ := rfl
      _ = 0 := hψs_mem (W.orthogonalProjectionOnto y) ⟨y, hy, rfl⟩
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j s ↦ ⟪be j, ψW s⟫_ℝ
  have hQtQ : Qᵀ * Q = 1 := by
    ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ j : Fin m, (Qᵀ r j) * (Q j s) = ⟪ψW r, be j⟫_ℝ * ⟪be j, ψW s⟫_ℝ := fun j ↦ by
      change ⟪be j, ψW r⟫_ℝ * ⟪be j, ψW s⟫_ℝ = _; rw [real_inner_comm]
    simp_rw [hterm]
    rw [be.sum_inner_mul_inner (ψW r) (ψW s), orthonormal_iff_ite.mp hψW_ortho r s]
  have hQ_det_sq : (Q.det) ^ 2 = 1 := by
    have h := congrArg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; nlinarith
  refine ⟨ψ, G * Q, hψ_ortho, fun s ↦ hW_sub_U₀ (ψW s).2, hψ_orth_Y, fun i s ↦ ?_, ?_⟩
  · rw [Matrix.mul_apply]
    have hexpV : ψ s = ∑ j : Fin m, ⟪be j, ψW s⟫_ℝ • e j := by
      simpa [ψ, be, eW, Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (Subtype.val : W → V) (be.sum_repr' (ψW s)).symm
    rw [hexpV, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [hG i j, Q, real_inner_smul_right, mul_comm]
  · rw [Matrix.det_mul, mul_pow, hQ_det_sq, mul_one]

private lemma sum_colSq_le_mul_worstApproxError_sq {M : Set V} (hM : Bornology.IsBounded M)
    {u : ℕ → V} (hu_mem : ∀ k : ℕ, u k ∈ M) {K m : ℕ} {ψ : Fin m → V} (hψ : Orthonormal ℝ ψ)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i s : Fin m, B i s = ⟪u (K + i.1), ψ s⟫_ℝ)
    (S : Finset (Fin m)) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (hψ_orth : ∀ s ∈ S, ψ s ∈ Uᗮ) :
    ∑ s ∈ S, ∑ i : Fin m, (B i s) ^ 2 ≤ (m : ℝ) * (Metric.worstApproxError M U) ^ 2 := by
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin m, ∑ s ∈ S, (B i s) ^ 2 ≤ (Metric.worstApproxError M U) ^ 2 := fun i ↦ by
    let rU : V := u (K + i.1) - U.starProjection (u (K + i.1))
    have hB_rU : ∀ s ∈ S, (B i s) ^ 2 = ‖⟪ψ s, rU⟫_ℝ‖ ^ 2 := fun s hs ↦ by
      rw [hB i s, Real.norm_eq_abs, sq_abs, real_inner_comm]
      have hp0 : ⟪ψ s, U.starProjection (u (K + i.1))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hψ_orth s hs _ (U.starProjection_apply_mem (u (K + i.1)))
      simp [rU, inner_sub_right, hp0]
    calc
      ∑ s ∈ S, (B i s) ^ 2 = ∑ s ∈ S, ‖⟪ψ s, rU⟫_ℝ‖ ^ 2 := Finset.sum_congr rfl hB_rU
      _ ≤ ‖rU‖ ^ 2 := hψ.sum_inner_products_le rU
      _ = (Metric.infDist (u (K + i.1)) U) ^ 2 := by
          rw [Metric.infDist_eq_norm_sub_starProjection U (u (K + i.1))]
      _ ≤ (Metric.worstApproxError M U) ^ 2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg
            (Metric.infDist_le_worstApproxError
              (Metric.bddAbove_image_infDist_of_isBounded hM U) (hu_mem (K + i.1))) 2
  calc
    ∑ i : Fin m, ∑ s ∈ S, (B i s) ^ 2
        ≤ ∑ _i : Fin m, (Metric.worstApproxError M U) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (m : ℝ) * (Metric.worstApproxError M U) ^ 2 := by simp

private lemma dpw_volume_bound_for_subspace {M : Set V} (hM : Bornology.IsBounded M)
    {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) (K : ℕ) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n < m) {Y : Submodule ℝ V} (hY : Module.rank ℝ Y ≤ n) :
    γ ^ (2 * m) * ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 ≤
      ((m : ℝ) / n * (Metric.worstApproxError M (greedySpan u K)) ^ 2) ^ n *
        ((m : ℝ) / (m - n : ℕ) * (Metric.worstApproxError M Y) ^ 2) ^ (m - n) := by
  classical
  by_cases hzero : ∃ r : Fin m, Metric.worstApproxError M (greedySpan u (K + r.1)) = 0
  · obtain ⟨r₀, hr₀⟩ := hzero
    have hprod0 : ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [hprod0, mul_zero]; positivity
  · push Not at hzero
    have hσ_pos : ∀ r : Fin m, 0 < Metric.worstApproxError M (greedySpan u (K + r.1)) :=
      fun r ↦ lt_of_le_of_ne (Metric.worstApproxError_nonneg _ _) (Ne.symm (hzero r))
    obtain ⟨e, G, he_ortho, he_K, hG, hG_det⟩ :=
      exists_greedy_gramSchmidt_matrix hγ hu K m hσ_pos
    obtain ⟨ψ, B, hψ_ortho, hψ_K, hψ_Y, hB, hB_det_sq⟩ :=
      exists_adapted_orthonormal_matrix he_ortho he_K hY hG
    have _ : FiniteDimensional ℝ Y := finiteDimensional_of_rank_le_nat Y hY
    let colSq : Fin m → ℝ := fun s ↦ ∑ i : Fin m, (B i s) ^ 2
    let S₁ : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ s.1 < n
    let S₂ : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ n ≤ s.1
    have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hS_union : S₁ ∪ S₂ = Finset.univ := by
      ext s
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge s.1 n
    have hS₁_card : S₁.card = n := by
      have hbij : S₁ = Finset.map ⟨fun i : Fin n ↦ ⟨i.1, i.2.trans hnm⟩,
          fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩ Finset.univ := by
        ext s; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hs ↦ ⟨⟨s.1, hs⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hS₂_card : S₂.card = m - n := by
      have htot := Finset.card_union_of_disjoint hS_disj
      rw [hS_union, Finset.card_univ, Fintype.card_fin, hS₁_card] at htot; omega
    have hcolSq_nonneg : ∀ s : Fin m, 0 ≤ colSq s := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_S₁ := sum_colSq_le_mul_worstApproxError_sq hM hu.mem hψ_ortho hB S₁ (greedySpan u K)
      fun s _ ↦ hψ_K s
    have hsum_S₂ := sum_colSq_le_mul_worstApproxError_sq hM hu.mem hψ_ortho hB S₂ Y
      fun s hs ↦ hψ_Y s (Finset.mem_filter.mp hs).2
    have hprod_S₁ : ∏ s ∈ S₁, colSq s ≤
        ((m : ℝ) / n * (Metric.worstApproxError M (greedySpan u K)) ^ 2) ^ n := by
      calc
        ∏ s ∈ S₁, colSq s ≤ ((∑ s ∈ S₁, colSq s) / n) ^ n :=
          prod_le_arith_mean_pow S₁ hn hS₁_card fun s _ ↦ hcolSq_nonneg s
        _ ≤ (((m : ℝ) * (Metric.worstApproxError M (greedySpan u K)) ^ 2) / n) ^ n := by
          gcongr; exact div_nonneg (Finset.sum_nonneg fun s _ ↦ hcolSq_nonneg s) (Nat.cast_nonneg _)
        _ = ((m : ℝ) / n * (Metric.worstApproxError M (greedySpan u K)) ^ 2) ^ n := by
          rw [mul_div_right_comm]
    have hprod_S₂ : ∏ s ∈ S₂, colSq s ≤
        ((m : ℝ) / (m - n : ℕ) * (Metric.worstApproxError M Y) ^ 2) ^ (m - n) := by
      calc
        ∏ s ∈ S₂, colSq s ≤ ((∑ s ∈ S₂, colSq s) / (m - n : ℕ)) ^ (m - n) :=
          prod_le_arith_mean_pow S₂ (by omega) hS₂_card fun s _ ↦ hcolSq_nonneg s
        _ ≤ (((m : ℝ) * (Metric.worstApproxError M Y) ^ 2) / (m - n : ℕ)) ^ (m - n) := by
          gcongr; exact div_nonneg (Finset.sum_nonneg fun s _ ↦ hcolSq_nonneg s) (Nat.cast_nonneg _)
        _ = ((m : ℝ) / (m - n : ℕ) * (Metric.worstApproxError M Y) ^ 2) ^ (m - n) := by
          rw [mul_div_right_comm]
    have hLHS_le_Bdet :
        γ ^ (2 * m) * ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 ≤
          (B.det) ^ 2 := by
      have hpow_eq :
          γ ^ (2 * m) * ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 =
            (γ ^ m * ∏ r : Fin m, Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, ← Finset.prod_pow]
      rw [hpow_eq, hB_det_sq]
      exact pow_le_pow_left₀
        (mul_nonneg (pow_nonneg hγ.le m) (Finset.prod_nonneg fun r _ ↦ (hσ_pos r).le)) hG_det 2
    calc
      γ ^ (2 * m) * ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2
          ≤ (B.det) ^ 2 := hLHS_le_Bdet
      _ ≤ ∏ s : Fin m, colSq s := Matrix.det_sq_le_prod_col_norm_sq B
      _ = (∏ s ∈ S₁, colSq s) * (∏ s ∈ S₂, colSq s) := by
          rw [← hS_union, Finset.prod_union hS_disj]
      _ ≤ ((m : ℝ) / n * (Metric.worstApproxError M (greedySpan u K)) ^ 2) ^ n *
            ((m : ℝ) / (m - n : ℕ) * (Metric.worstApproxError M Y) ^ 2) ^ (m - n) :=
          mul_le_mul hprod_S₁ hprod_S₂
            (Finset.prod_nonneg fun s _ ↦ hcolSq_nonneg s) (by positivity)

/-- **DeVore–Petrova–Wojtaszczyk Hilbert volume bound** (R. DeVore, G. Petrova, and
P. Wojtaszczyk, *Constructive Approximation* 37(3):455–466, 2013): for any $\gamma$-weak greedy
sequence `u` in a bounded subset `M` of a real inner product space `V` and integers `K : ℕ` and
`1 ≤ n < m`, the product of squared greedy approximation errors over the window
`K, ..., K + m - 1` is controlled by the error at step `K` and the Kolmogorov $n$-width
`Metric.kolmogorovWidth ℝ M n`. -/
theorem dpw_hilbert_volume_bound {M : Set V} (hM : Bornology.IsBounded M) {γ : ℝ} (hγ : 0 < γ)
    {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) (K : ℕ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    γ ^ (2 * m) * ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 ≤
      ((m : ℝ) / n * (Metric.worstApproxError M (greedySpan u K)) ^ 2) ^ n *
        ((m : ℝ) / (m - n : ℕ) * (Metric.kolmogorovWidth ℝ M n) ^ 2) ^ (m - n) := by
  set L := γ ^ (2 * m) * ∏ r : Fin m, (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2
  set A := ((m : ℝ) / n * (Metric.worstApproxError M (greedySpan u K)) ^ 2) ^ n
  have hL_nonneg : 0 ≤ L :=
    mul_nonneg (pow_nonneg hγ.le _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_nonneg : 0 ≤ A := by positivity
  rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
  · rw [← hL0]; positivity
  · have hA_pos : 0 < A := by
      by_contra hA0
      have hA_eq : A = 0 := le_antisymm (not_lt.mp hA0) hA_nonneg
      have hbnd := dpw_volume_bound_for_subspace hM hγ hu K hn hnm
        (Y := (⊥ : Submodule ℝ V)) (by simp)
      change L ≤ A * _ at hbnd
      rw [hA_eq, zero_mul] at hbnd
      exact hL_pos.not_ge hbnd
    let p : ℕ := m - n
    have hp_ne : p ≠ 0 := by omega
    have hratio_pos : 0 < (m : ℝ) / (p : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    let q_val : ℝ := (L / A) ^ ((p : ℝ)⁻¹) / ((m : ℝ) / (p : ℝ))
    let c : ℝ := Real.sqrt q_val
    have hc_eq : A * ((m : ℝ) / (p : ℝ) * c ^ 2) ^ p = L := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ q_val), mul_div_cancel₀ _ hratio_pos.ne',
        Real.rpow_inv_natCast_pow (div_nonneg hL_pos.le hA_pos.le) hp_ne,
        mul_div_cancel₀ _ hA_pos.ne']
    have hc_le_d : c ≤ Metric.kolmogorovWidth ℝ M n := by
      refine (Metric.le_kolmogorovWidth_iff hM).mpr fun Y hY ↦ ?_
      by_contra hlt; push Not at hlt
      have hw_nonneg : 0 ≤ Metric.worstApproxError M Y := Metric.worstApproxError_nonneg M Y
      have hsq_lt : (Metric.worstApproxError M Y) ^ 2 < c ^ 2 :=
        (sq_lt_sq₀ hw_nonneg (hw_nonneg.trans_lt hlt).le).mpr hlt
      have hpow_lt : ((m : ℝ) / (p : ℝ) * (Metric.worstApproxError M Y) ^ 2) ^ p <
          ((m : ℝ) / (p : ℝ) * c ^ 2) ^ p :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hsq_lt hratio_pos) (by positivity) hp_ne
      exact (hc_eq ▸ mul_lt_mul_of_pos_left hpow_lt hA_pos).not_ge
        (dpw_volume_bound_for_subspace hM hγ hu K hn hnm hY)
    calc
      L = A * ((m : ℝ) / (p : ℝ) * c ^ 2) ^ p := hc_eq.symm
      _ ≤ A * ((m : ℝ) / (p : ℝ) * (Metric.kolmogorovWidth ℝ M n) ^ 2) ^ p := by gcongr

private lemma worstApproxError_greedySpan_add_two_mul_sq_le {M : Set V}
    (hM : Bornology.IsBounded M) {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V}
    (hu : IsWeakGreedySeq γ M u) (K : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (Metric.worstApproxError M (greedySpan u (K + 2 * N))) ^ 2 ≤
      (2 / γ ^ 2) * Metric.worstApproxError M (greedySpan u K) *
        Metric.kolmogorovWidth ℝ M N := by
  have hvol := dpw_hilbert_volume_bound hM hγ hu K hN (m := 2 * N) (by omega)
  have hsub : 2 * N - N = N := by omega
  have hratio : ((2 * N : ℕ) : ℝ) / (N : ℝ) = 2 := by
    push_cast; exact mul_div_cancel_right₀ 2 (Nat.cast_pos.mpr (by omega)).ne'
  rw [hsub, hratio] at hvol
  set σEnd := Metric.worstApproxError M (greedySpan u (K + 2 * N))
  set σK := Metric.worstApproxError M (greedySpan u K)
  set dN := Metric.kolmogorovWidth ℝ M N
  have hσEnd_nonneg : 0 ≤ σEnd := Metric.worstApproxError_nonneg _ _
  have hσK_nonneg : 0 ≤ σK := Metric.worstApproxError_nonneg _ _
  have hdN_nonneg : 0 ≤ dN := Metric.kolmogorovWidth_nonneg ℝ M N
  have hprod_ge : (σEnd ^ 2) ^ (2 * N) ≤
      ∏ r : Fin (2 * N), (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 := by
    calc
      (σEnd ^ 2) ^ (2 * N) = ∏ _r : Fin (2 * N), σEnd ^ 2 := by simp
      _ ≤ ∏ r : Fin (2 * N), (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 := by
          gcongr with r
          exact Metric.worstApproxError_anti_subspace
            (greedySpan_mono u (by omega : K + r.1 ≤ K + 2 * N))
            (Metric.bddAbove_image_infDist_of_isBounded hM _)
  have hpow_le : (γ ^ 2 * σEnd ^ 2) ^ (2 * N) ≤ (2 * σK * dN) ^ (2 * N) := by
    calc
      (γ ^ 2 * σEnd ^ 2) ^ (2 * N) = γ ^ (2 * (2 * N)) * (σEnd ^ 2) ^ (2 * N) := by
            rw [mul_pow, ← pow_mul]
      _ ≤ γ ^ (2 * (2 * N)) *
            ∏ r : Fin (2 * N), (Metric.worstApproxError M (greedySpan u (K + r.1))) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg hγ.le _)
      _ ≤ (2 * σK ^ 2) ^ N * (2 * dN ^ 2) ^ N := hvol
      _ = (2 * σK * dN) ^ (2 * N) := by rw [← mul_pow, pow_mul]; congr 1; ring
  have hbase_le := le_of_pow_le_pow_left₀ (by omega : 2 * N ≠ 0) (by positivity) hpow_le
  rw [← le_div_iff₀' (sq_pos_of_pos hγ)] at hbase_le
  exact hbase_le.trans_eq (by ring)

/-- **Dyadic initial bound** (`K = 0, m = 2 N, n = N` in `dpw_hilbert_volume_bound`): for `1 ≤ N`,
the squared greedy error at step `2 * N` is bounded by
`(2 / γ ^ 2) * Metric.worstApproxError M ⊥ * Metric.kolmogorovWidth ℝ M N`. -/
theorem worstApproxError_greedySpan_two_mul_sq_le {M : Set V} (hM : Bornology.IsBounded M)
    {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) {N : ℕ} (hN : 1 ≤ N) :
    (Metric.worstApproxError M (greedySpan u (2 * N))) ^ 2 ≤
      (2 / γ ^ 2) * Metric.worstApproxError M (⊥ : Submodule ℝ V) *
        Metric.kolmogorovWidth ℝ M N := by
  simpa using worstApproxError_greedySpan_add_two_mul_sq_le hM hγ hu 0 hN

/-- **Dyadic recurrence bound** (`K = 2 N, m = 2 N, n = N` in `dpw_hilbert_volume_bound`): for
`1 ≤ N`, the squared greedy error at step `4 * N` is bounded by
`(2 / γ ^ 2) * Metric.worstApproxError M (greedySpan u (2 * N)) * Metric.kolmogorovWidth ℝ M N`. -/
theorem worstApproxError_greedySpan_four_mul_sq_le {M : Set V} (hM : Bornology.IsBounded M)
    {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) {N : ℕ} (hN : 1 ≤ N) :
    (Metric.worstApproxError M (greedySpan u (4 * N))) ^ 2 ≤
      (2 / γ ^ 2) * Metric.worstApproxError M (greedySpan u (2 * N)) *
        Metric.kolmogorovWidth ℝ M N := by
  have h4 : 2 * N + 2 * N = 4 * N := by omega
  simpa [h4] using worstApproxError_greedySpan_add_two_mul_sq_le hM hγ hu (2 * N) hN

/-! ### 4. Polynomial, Exponential, and Stretched-Exponential Rate Theorems -/

private lemma dyadic_greedy_rate {M : Set V} (hM : Bornology.IsBounded M) {γ : ℝ} (hγ : 0 < γ)
    {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) {φ ψ : ℕ → ℝ} (hφ_nonneg : ∀ j, 0 ≤ φ j)
    (h0 : Metric.worstApproxError M (greedySpan u 0) ≤ φ 0)
    (h1 : Metric.worstApproxError M (greedySpan u 0) ≤ φ 1)
    (hd : ∀ j : ℕ, Metric.kolmogorovWidth ℝ M (2 ^ j) ≤ ψ j)
    (hstep : ∀ j : ℕ, (2 / γ ^ 2) * φ (j + 1) * ψ j ≤ (φ (j + 2)) ^ 2) (j : ℕ) :
    Metric.worstApproxError M (greedySpan u (2 ^ j)) ≤ φ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 =>
      rw [pow_zero]
      exact (Metric.worstApproxError_anti_subspace (greedySpan_mono u (by omega : 0 ≤ 1))
        (Metric.bddAbove_image_infDist_of_isBounded hM _)).trans h0
    | 1 =>
      rw [pow_one]
      exact (Metric.worstApproxError_anti_subspace (greedySpan_mono u (by omega : 0 ≤ 2))
        (Metric.bddAbove_image_infDist_of_isBounded hM _)).trans h1
    | j + 2 =>
      have hrec := worstApproxError_greedySpan_four_mul_sq_le hM hγ hu
        (N := 2 ^ j) (Nat.one_le_pow j 2 (by omega))
      rw [show 4 * 2 ^ j = 2 ^ (j + 2) by ring, show 2 * 2 ^ j = 2 ^ (j + 1) by ring] at hrec
      have h12 := mul_le_mul (ih (j + 1) (by omega)) (hd j)
        (Metric.kolmogorovWidth_nonneg ℝ M _) (hφ_nonneg (j + 1))
      have hsq : (Metric.worstApproxError M (greedySpan u (2 ^ (j + 2)))) ^ 2 ≤ (φ (j + 2)) ^ 2 :=
        (hrec.trans (by simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 / γ ^ 2))).trans (hstep j)
      exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (hφ_nonneg (j + 2)) hsq

private lemma pow_log_two_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.log 2 n ≤ n ∧ (n : ℝ) / 2 ≤ ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
  refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have hlt_real : (n : ℝ) ≤ ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hlt_real; linarith

/-- **Polynomial Kolmogorov $n$-width rate theorem** (R. DeVore, G. Petrova, and P. Wojtaszczyk,
*Constructive Approximation* 37(3):455–466, 2013; P. Binev, A. Cohen, W. Dahmen, R. DeVore,
G. Petrova, and P. Wojtaszczyk, *SIAM J. Math. Anal.* 43(3):1457–1472, 2011): if
$d_n(M) \le C_0 n^{-q}$ for all $n \ge 1$ with $C_0 \ge 0$ and $q > 0$, then any $\gamma$-weak
greedy sequence (`0 < γ`) achieves $\sigma_n(M) \le C_1 n^{-q}$ for all $n \ge 1$. -/
theorem worstApproxError_le_rpow_of_kolmogorovWidth_le {M : Set V} (hM : Bornology.IsBounded M)
    {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {q : ℝ} (hq : 0 < q)
    (hd : ∀ n : ℕ, 1 ≤ n → Metric.kolmogorovWidth ℝ M n ≤ C₀ * (n : ℝ) ^ (-q)) :
    ∃ C₁ ≥ 0, ∀ n : ℕ, 1 ≤ n →
      Metric.worstApproxError M (greedySpan u n) ≤ C₁ * (n : ℝ) ^ (-q) := by
  obtain ⟨σ₀, hσ₀_eq⟩ : ∃ σ₀ : ℝ, σ₀ = Metric.worstApproxError M (greedySpan u 0) := ⟨_, rfl⟩
  have hσ₀_nonneg : 0 ≤ σ₀ := hσ₀_eq ▸ Metric.worstApproxError_nonneg _ _
  obtain ⟨Cstar, hCstar_eq⟩ :
      ∃ Cstar : ℝ, Cstar = (2 : ℝ) ^ q * σ₀ + (2 / γ ^ 2) * C₀ * (2 : ℝ) ^ (3 * q) := ⟨_, rfl⟩
  have hterm2_nonneg : 0 ≤ (2 / γ ^ 2) * C₀ * (2 : ℝ) ^ (3 * q) :=
    mul_nonneg (mul_nonneg (by positivity) hC₀) (by positivity)
  have hCstar_left : (2 : ℝ) ^ q * σ₀ ≤ Cstar := hCstar_eq ▸ le_add_of_nonneg_right hterm2_nonneg
  have hCstar_right : (2 / γ ^ 2) * C₀ * (2 : ℝ) ^ (3 * q) ≤ Cstar :=
    hCstar_eq ▸ le_add_of_nonneg_left (by positivity)
  have hCstar_nonneg : 0 ≤ Cstar := le_trans (by positivity) hCstar_left
  have hdyadic : ∀ j : ℕ,
      Metric.worstApproxError M (greedySpan u (2 ^ j)) ≤ Cstar * ((2 ^ j : ℕ) : ℝ) ^ (-q) := by
    refine dyadic_greedy_rate hM hγ hu
      (ψ := fun j ↦ C₀ * ((2 ^ j : ℕ) : ℝ) ^ (-q))
      (fun _ ↦ by positivity) ?_ ?_
      (fun j ↦ hd (2 ^ j) (Nat.one_le_pow j 2 (by omega))) fun j ↦ ?_
    · rw [← hσ₀_eq, pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
      exact (le_mul_of_one_le_left hσ₀_nonneg (Real.one_le_rpow (by norm_num) hq.le)).trans
        hCstar_left
    · rw [← hσ₀_eq, pow_one, Nat.cast_ofNat]
      have hinv : (2 : ℝ) ^ q * (2 : ℝ) ^ (-q) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc
        σ₀ = ((2 : ℝ) ^ q * σ₀) * (2 : ℝ) ^ (-q) := by
              calc
                σ₀ = σ₀ * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-q)) := by rw [hinv, mul_one]
                _ = ((2 : ℝ) ^ q * σ₀) * (2 : ℝ) ^ (-q) := by ring
        _ ≤ Cstar * (2 : ℝ) ^ (-q) := mul_le_mul_of_nonneg_right hCstar_left (by positivity)
    · have hc : ∀ m : ℕ, ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := fun m ↦ by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      have hexp_id : ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-q) * ((2 ^ j : ℕ) : ℝ) ^ (-q) =
          (2 : ℝ) ^ (3 * q) * (((2 ^ (j + 2) : ℕ) : ℝ) ^ (-q)) ^ 2 := by
        rw [hc (j + 1), hc j, hc (j + 2), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      calc
        (2 / γ ^ 2) * (Cstar * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-q)) * (C₀ * ((2 ^ j : ℕ) : ℝ) ^ (-q))
            = ((2 / γ ^ 2) * C₀ * (2 : ℝ) ^ (3 * q)) * Cstar *
                (((2 ^ (j + 2) : ℕ) : ℝ) ^ (-q)) ^ 2 := by
              calc
                _ = (2 / γ ^ 2) * C₀ * Cstar *
                      (((2 ^ (j + 1) : ℕ) : ℝ) ^ (-q) * ((2 ^ j : ℕ) : ℝ) ^ (-q)) := by ring
                _ = _ := by rw [hexp_id]; ring
        _ ≤ Cstar * Cstar * (((2 ^ (j + 2) : ℕ) : ℝ) ^ (-q)) ^ 2 := by gcongr
        _ = (Cstar * ((2 ^ (j + 2) : ℕ) : ℝ) ^ (-q)) ^ 2 := by ring
  refine ⟨(2 : ℝ) ^ q * Cstar, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨hj_le, hn_div_le⟩ := pow_log_two_bounds hn
  have hn_half_pos : 0 < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrpow_le : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ (-q) ≤ (2 : ℝ) ^ q * (n : ℝ) ^ (-q) := by
    calc
      ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ (-q) ≤ ((n : ℝ) / 2) ^ (-q) :=
            Real.rpow_le_rpow_of_nonpos hn_half_pos hn_div_le (by linarith)
      _ = (n : ℝ) ^ (-q) / (2 : ℝ) ^ (-q) := Real.div_rpow (by positivity) (by norm_num) (-q)
      _ = (2 : ℝ) ^ q * (n : ℝ) ^ (-q) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
  calc
    Metric.worstApproxError M (greedySpan u n)
        ≤ Metric.worstApproxError M (greedySpan u (2 ^ Nat.log 2 n)) :=
          Metric.worstApproxError_anti_subspace (greedySpan_mono u hj_le)
            (Metric.bddAbove_image_infDist_of_isBounded hM _)
    _ ≤ Cstar * ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ (-q) := hdyadic (Nat.log 2 n)
    _ ≤ Cstar * ((2 : ℝ) ^ q * (n : ℝ) ^ (-q)) := mul_le_mul_of_nonneg_left hrpow_le hCstar_nonneg
    _ = ((2 : ℝ) ^ q * Cstar) * (n : ℝ) ^ (-q) := by ring

/-- **Exponential Kolmogorov $n$-width rate theorem** (R. DeVore, G. Petrova, and P. Wojtaszczyk,
*Constructive Approximation* 37(3):455–466, 2013): if
$d_n(M) \le C_0 \exp(-a n^b)$ for all $n \ge 1$ with $C_0 \ge 0$, $a > 0$, and $b > 0$, then any
$\gamma$-weak greedy sequence (`0 < γ`) achieves $\sigma_n(M) \le C_1 \exp(-a_1 n^b)$ for all
$n \ge 1$ with constants $C_1 > 0$ and $a_1 > 0$. -/
theorem worstApproxError_le_exp_of_kolmogorovWidth_le {M : Set V} (hM : Bornology.IsBounded M)
    {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V} (hu : IsWeakGreedySeq γ M u) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b)
    (hd : ∀ n : ℕ, 1 ≤ n → Metric.kolmogorovWidth ℝ M n ≤ C₀ * Real.exp (-a * (n : ℝ) ^ b)) :
    ∃ C₁ > 0, ∃ a₁ > 0, ∀ n : ℕ, 1 ≤ n →
      Metric.worstApproxError M (greedySpan u n) ≤ C₁ * Real.exp (-a₁ * (n : ℝ) ^ b) := by
  obtain ⟨σ₀, hσ₀_eq⟩ : ∃ σ₀ : ℝ, σ₀ = Metric.worstApproxError M (greedySpan u 0) := ⟨_, rfl⟩
  have hσ₀_nonneg : 0 ≤ σ₀ := hσ₀_eq ▸ Metric.worstApproxError_nonneg _ _
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = a / (2 * (4 : ℝ) ^ b) := ⟨_, rfl⟩
  have hα_pos : 0 < α := hα_eq ▸ by positivity
  obtain ⟨Cstar, hCstar_eq⟩ :
      ∃ Cstar : ℝ, Cstar = 1 + σ₀ * Real.exp (α * (2 : ℝ) ^ b) + (2 / γ ^ 2) * C₀ := ⟨_, rfl⟩
  have hterm_c0_nonneg : 0 ≤ (2 / γ ^ 2) * C₀ := mul_nonneg (by positivity) hC₀
  have hCstar_pos : 0 < Cstar := by
    rw [hCstar_eq]; linarith [mul_nonneg hσ₀_nonneg (Real.exp_pos (α * (2 : ℝ) ^ b)).le]
  have hCstar_mid : σ₀ * Real.exp (α * (2 : ℝ) ^ b) ≤ Cstar := by rw [hCstar_eq]; linarith
  have hCstar_right : (2 / γ ^ 2) * C₀ ≤ Cstar := by
    rw [hCstar_eq]; linarith [mul_nonneg hσ₀_nonneg (Real.exp_pos (α * (2 : ℝ) ^ b)).le]
  have hdyadic : ∀ j : ℕ, Metric.worstApproxError M (greedySpan u (2 ^ j)) ≤
      Cstar * Real.exp (-α * ((2 ^ j : ℕ) : ℝ) ^ b) := by
    refine dyadic_greedy_rate hM hγ hu
      (ψ := fun j ↦ C₀ * Real.exp (-a * ((2 ^ j : ℕ) : ℝ) ^ b))
      (fun _ ↦ by positivity) ?_ ?_
      (fun j ↦ hd (2 ^ j) (Nat.one_le_pow j 2 (by omega))) fun j ↦ ?_
    · rw [← hσ₀_eq, pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
      have h1_le_2b : (1 : ℝ) ≤ (2 : ℝ) ^ b := Real.one_le_rpow (by norm_num) hb.le
      have hσ₀_le : σ₀ * Real.exp α ≤ Cstar :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hσ₀_nonneg).trans
          hCstar_mid
      calc
        σ₀ = (σ₀ * Real.exp α) * Real.exp (-α) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cstar * Real.exp (-α) := mul_le_mul_of_nonneg_right hσ₀_le (Real.exp_pos _).le
    · rw [← hσ₀_eq, pow_one, Nat.cast_ofNat]
      calc
        σ₀ = (σ₀ * Real.exp (α * (2 : ℝ) ^ b)) * Real.exp (-(α * (2 : ℝ) ^ b)) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cstar * Real.exp (-α * (2 : ℝ) ^ b) := by
              rw [neg_mul]; exact mul_le_mul_of_nonneg_right hCstar_mid (Real.exp_pos _).le
    · have h4_rpow : ((2 ^ (j + 2) : ℕ) : ℝ) ^ b = (4 : ℝ) ^ b * ((2 ^ j : ℕ) : ℝ) ^ b := by
        rw [show (2 ^ (j + 2) : ℕ) = 4 * 2 ^ j by ring, Nat.cast_mul, Nat.cast_ofNat,
          Real.mul_rpow (by norm_num) (by positivity)]
      have hexp_le : Real.exp (-α * ((2 ^ (j + 1) : ℕ) : ℝ) ^ b) *
          Real.exp (-a * ((2 ^ j : ℕ) : ℝ) ^ b) ≤
            (Real.exp (-α * ((2 ^ (j + 2) : ℕ) : ℝ) ^ b)) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h4b_ne : (4 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) b).ne'
        have htwo_α : -α * ((2 ^ (j + 2) : ℕ) : ℝ) ^ b + -α * ((2 ^ (j + 2) : ℕ) : ℝ) ^ b =
            -a * ((2 ^ j : ℕ) : ℝ) ^ b := by rw [h4_rpow, hα_eq]; field_simp [h4b_ne]; ring
        rw [htwo_α]; linarith [show 0 ≤ α * ((2 ^ (j + 1) : ℕ) : ℝ) ^ b by positivity]
      calc
        (2 / γ ^ 2) * (Cstar * Real.exp (-α * ((2 ^ (j + 1) : ℕ) : ℝ) ^ b)) *
            (C₀ * Real.exp (-a * ((2 ^ j : ℕ) : ℝ) ^ b))
            = ((2 / γ ^ 2) * C₀) * Cstar *
                (Real.exp (-α * ((2 ^ (j + 1) : ℕ) : ℝ) ^ b) *
                  Real.exp (-a * ((2 ^ j : ℕ) : ℝ) ^ b)) := by ring
        _ ≤ Cstar * Cstar * (Real.exp (-α * ((2 ^ (j + 2) : ℕ) : ℝ) ^ b)) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCstar_right hCstar_pos.le) hexp_le
                (by positivity) (by positivity)
        _ = (Cstar * Real.exp (-α * ((2 ^ (j + 2) : ℕ) : ℝ) ^ b)) ^ 2 := by ring
  obtain ⟨a₁, ha₁_eq⟩ : ∃ a₁ : ℝ, a₁ = α / (2 : ℝ) ^ b := ⟨_, rfl⟩
  have ha₁_pos : 0 < a₁ := ha₁_eq ▸ by positivity
  refine ⟨Cstar, hCstar_pos, a₁, ha₁_pos, fun n hn ↦ ?_⟩
  obtain ⟨hj_le, hn_div_le⟩ := pow_log_two_bounds hn
  have hrpow_ge : (n : ℝ) ^ b / (2 : ℝ) ^ b ≤ ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ b := by
    rw [← Real.div_rpow (by positivity) (by norm_num) b]
    exact Real.rpow_le_rpow (by positivity) hn_div_le hb.le
  calc
    Metric.worstApproxError M (greedySpan u n)
        ≤ Metric.worstApproxError M (greedySpan u (2 ^ Nat.log 2 n)) :=
          Metric.worstApproxError_anti_subspace (greedySpan_mono u hj_le)
            (Metric.bddAbove_image_infDist_of_isBounded hM _)
    _ ≤ Cstar * Real.exp (-α * ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ b) := hdyadic (Nat.log 2 n)
    _ ≤ Cstar * Real.exp (-a₁ * (n : ℝ) ^ b) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCstar_pos.le
        have hmul := mul_le_mul_of_nonneg_left hrpow_ge hα_pos.le
        rw [ha₁_eq]
        linarith [show α * ((n : ℝ) ^ b / (2 : ℝ) ^ b) = (α / (2 : ℝ) ^ b) * (n : ℝ) ^ b by ring]

/-- **Stretched-exponential Kolmogorov $n$-width rate theorem** (P. Binev, A. Cohen, W. Dahmen,
R. DeVore, G. Petrova, and P. Wojtaszczyk, *SIAM J. Math. Anal.* 43(3):1457–1472, 2011; sharpened
in R. DeVore, G. Petrova, and P. Wojtaszczyk, *Constructive Approximation* 37(3):455–466, 2013):
if $d_n(M) \le C_0 \exp(-a n^b)$ for all $n \ge 1$ with $C_0 \ge 0$, $a > 0$, and $b > 0$, then
any $\gamma$-weak greedy sequence (`0 < γ`) satisfies
$\sigma_n(M) \le C_1 \exp(-a_1 n^{b / (b + 1)})$ for all $n \ge 1$ with $C_1 > 0$ and $a_1 > 0$. -/
theorem worstApproxError_le_stretchedExp_of_kolmogorovWidth_le {M : Set V}
    (hM : Bornology.IsBounded M) {γ : ℝ} (hγ : 0 < γ) {u : ℕ → V}
    (hu : IsWeakGreedySeq γ M u) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hb : 0 < b)
    (hd : ∀ n : ℕ, 1 ≤ n → Metric.kolmogorovWidth ℝ M n ≤ C₀ * Real.exp (-a * (n : ℝ) ^ b)) :
    ∃ C₁ > 0, ∃ a₁ > 0, ∀ n : ℕ, 1 ≤ n →
      Metric.worstApproxError M (greedySpan u n) ≤
        C₁ * Real.exp (-a₁ * (n : ℝ) ^ (b / (b + 1))) := by
  obtain ⟨C₁, hC₁, a₁, ha₁, hrate⟩ :=
    worstApproxError_le_exp_of_kolmogorovWidth_le hM hγ hu hC₀ ha hb hd
  refine ⟨C₁, hC₁, a₁, ha₁, fun n hn ↦ (hrate n hn).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (n : ℝ) ^ (b / (b + 1)) ≤ (n : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hn1 (div_le_self hb.le (by linarith))
  nlinarith

end DPWBounds

/-! ### 5. Infinite-Dimensional Hilbert-Space Witness in $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section HilbertWitness

/-- Exponentially decaying orthogonal spike sequence $u_k = e^{-k} \mathbf{e}_k$ in the
infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def expSpikeSeq (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 k (Real.exp (-(k : ℝ)))

/-- Definitional formula for `OptimalRecovery.expSpikeSeq`. -/
theorem expSpikeSeq_def (k : ℕ) : expSpikeSeq k = lp.single 2 k (Real.exp (-(k : ℝ))) := rfl

/-- Target subset `Set.range expSpikeSeq` in $\ell^2(\mathbb{N}, \mathbb{R})$ consisting of all
exponentially weighted coordinate spikes. -/
noncomputable def expSpikeSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Set.range expSpikeSeq

/-- Definitional formula for `OptimalRecovery.expSpikeSet`. -/
theorem expSpikeSet_def : expSpikeSet = Set.range expSpikeSeq := rfl

@[simp, grind =]
theorem mem_expSpikeSet_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ expSpikeSet ↔ ∃ k : ℕ, expSpikeSeq k = x := Iff.rfl

/-- The ambient Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ is genuinely infinite-dimensional
over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left, lp.coeFn_single]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact Module.Finite.not_linearIndependent_of_infinite e he_ortho.linearIndependent

private lemma norm_expSpikeSeq (k : ℕ) : ‖expSpikeSeq k‖ = Real.exp (-(k : ℝ)) := by
  rw [expSpikeSeq_def, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `OptimalRecovery.expSpikeSet` is bounded in $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isBounded_expSpikeSet : Bornology.IsBounded expSpikeSet := by
  refine (Metric.isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) 2)) (r := 1)).subset ?_
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_expSpikeSeq, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (Nat.cast_nonneg k)

private lemma infDist_expSpikeSeq_greedySpan_le (j k : ℕ) :
    Metric.infDist (expSpikeSeq j) (greedySpan expSpikeSeq k) ≤ Real.exp (-(k : ℝ)) := by
  by_cases hjk : j < k
  · rw [Metric.infDist_zero_of_mem (mem_greedySpan_of_lt expSpikeSeq hjk)]
    exact (Real.exp_pos _).le
  · push Not at hjk
    calc
      Metric.infDist (expSpikeSeq j) (greedySpan expSpikeSeq k)
          ≤ dist (expSpikeSeq j) 0 :=
            Metric.infDist_le_dist_of_mem (greedySpan expSpikeSeq k).zero_mem
      _ = Real.exp (-(j : ℝ)) := by rw [dist_zero_right, norm_expSpikeSeq]
      _ ≤ Real.exp (-(k : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hle : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjk
            linarith

private lemma exp_neg_le_infDist_expSpikeSeq_greedySpan (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ Metric.infDist (expSpikeSeq k) (greedySpan expSpikeSeq k) := by
  let ek : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := by simp [ek, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  have hek_orth : ∀ v ∈ greedySpan expSpikeSeq k, ⟪ek, v⟫_ℝ = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv
    rintro _ ⟨j, hj, rfl⟩
    have hne : j ≠ k := Nat.ne_of_lt hj
    simp [ek, expSpikeSeq_def, lp.inner_single_left, hne.symm]
  rw [Metric.infDist_eq_norm_sub_starProjection (greedySpan expSpikeSeq k) (expSpikeSeq k)]
  set pk := (greedySpan expSpikeSeq k).starProjection (expSpikeSeq k)
  have hinner : ⟪ek, expSpikeSeq k - pk⟫_ℝ = Real.exp (-(k : ℝ)) := by
    rw [inner_sub_right,
      hek_orth pk ((greedySpan expSpikeSeq k).starProjection_apply_mem _), sub_zero]
    simp [ek, expSpikeSeq_def, lp.inner_single_left]
  calc
    Real.exp (-(k : ℝ)) = ‖⟪ek, expSpikeSeq k - pk⟫_ℝ‖ := by
          rw [hinner, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ ‖ek‖ * ‖expSpikeSeq k - pk‖ := norm_inner_le_norm ek _
    _ = ‖expSpikeSeq k - pk‖ := by rw [hek_norm, one_mul]

/-- Exact worst-case greedy approximation error on `expSpikeSet`: at every step `k`,
`Metric.worstApproxError expSpikeSet (greedySpan expSpikeSeq k) = Real.exp (-k) > 0`. -/
theorem worstApproxError_expSpikeSet_greedySpan (k : ℕ) :
    Metric.worstApproxError expSpikeSet (greedySpan expSpikeSeq k) = Real.exp (-(k : ℝ)) := by
  refine le_antisymm
    (Metric.worstApproxError_le (Real.exp_pos _).le <| by
      rintro _ ⟨j, rfl⟩; exact infDist_expSpikeSeq_greedySpan_le j k)
    ((exp_neg_le_infDist_expSpikeSeq_greedySpan k).trans
      (Metric.infDist_le_worstApproxError
        (Metric.bddAbove_image_infDist_of_isBounded isBounded_expSpikeSet _) ⟨k, rfl⟩))

/-- `expSpikeSeq` is an exact ($\gamma = 1$) weak greedy sequence for `expSpikeSet` in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isWeakGreedySeq_expSpikeSeq : IsWeakGreedySeq 1 expSpikeSet expSpikeSeq := fun k ↦ by
  refine ⟨⟨k, rfl⟩, ?_⟩
  rw [one_mul, worstApproxError_expSpikeSet_greedySpan k]
  exact exp_neg_le_infDist_expSpikeSeq_greedySpan k

/-- The Kolmogorov $n$-width of `expSpikeSet` satisfies $d_n(\mathrm{expSpikeSet}) \le e^{-n}$ for
all $n \in \mathbb{N}$ (hence satisfies both exponential and polynomial decay bounds). -/
theorem kolmogorovWidth_expSpikeSet_le (n : ℕ) :
    Metric.kolmogorovWidth ℝ expSpikeSet n ≤ Real.exp (-(n : ℝ)) := by
  refine Metric.kolmogorovWidth_le_of_forall_infDist_le (rank_greedySpan_le expSpikeSeq n)
    (Real.exp_pos _).le ?_
  rintro _ ⟨j, rfl⟩; exact infDist_expSpikeSeq_greedySpan_le j n

/-- The Kolmogorov $n$-width of `expSpikeSet` is strictly positive for every $n \ge 1$, confirming
that `expSpikeSet` does not collapse into any finite-dimensional subspace of
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem kolmogorovWidth_expSpikeSet_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Metric.kolmogorovWidth ℝ expSpikeSet n := by
  have hrec := worstApproxError_greedySpan_two_mul_sq_le isBounded_expSpikeSet zero_lt_one
    isWeakGreedySeq_expSpikeSeq hn
  have hbot : Metric.worstApproxError expSpikeSet (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 := by
    simpa using worstApproxError_expSpikeSet_greedySpan 0
  rw [worstApproxError_expSpikeSet_greedySpan (2 * n), hbot] at hrec
  nlinarith [sq_pos_of_pos (Real.exp_pos (-((2 * n : ℕ) : ℝ)))]

end HilbertWitness

end OptimalRecovery
