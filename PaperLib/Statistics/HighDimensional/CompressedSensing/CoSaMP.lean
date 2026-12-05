module

public import PaperLib.Statistics.HighDimensional.CompressedSensing.Compressible

/-!
# Compressive Sampling Matching Pursuit (CoSaMP) and Foucart's $4s$-RIP Theorem

This module formalizes support-restricted Euclidean least-squares estimation, Needell and Tropp's
Compressive Sampling Matching Pursuit (CoSaMP) algorithm, Foucart's asymmetric disjoint-support
Gram ratio bound, one-step support identification and Pythagorean pruning inequalities, and
Foucart's $4s$-RIP linear convergence theorem for $s$-sparse and power-law $p$-compressible signals
on arbitrary finite index types:

1. **Support-restricted least squares and normal equations**:
   `PaperLib.Matrix.IsRestrictedLeastSquares`,
   `PaperLib.Matrix.isRestrictedLeastSquares_iff_dotProduct_eq_zero`, minimum-norm and general
   existence (`PaperLib.Matrix.exists_isRestrictedLeastSquares_vecL2Norm_le`,
   `PaperLib.Matrix.exists_isRestrictedLeastSquares`), and
   `PaperLib.Matrix.restrictedLeastSquares`.
2. **CoSaMP iteration and canonical trajectories**: `PaperLib.Matrix.IsCoSaMPStep`,
   `PaperLib.Matrix.IsCoSaMPSeq`, sparsity preservation, and constructive realizations
   `PaperLib.Matrix.cosampStep`, `PaperLib.Matrix.cosampSeq`.
3. **Foucart's disjoint-support ratio bound and restricted least-squares error**:
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint` and
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isRestrictedLeastSquares`.
4. **One-step support identification and Pythagorean pruning**:
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_compl_le_of_isTopMagnitudeSupport`
   and `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isTopMagnitudeSupport`.
5. **Foucart's $4s$-RIP convergence theorem and compressible signal recovery**:
   `PaperLib.Matrix.cosampRho`, `PaperLib.Matrix.cosampTau`,
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_cosamp_sub_le`, explicit $(1/2)^\ell$ rates under
   $\delta < 0.22665$, self-normalized $p$-compressible recovery
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_cosamp_sub_compressible_le`, and `Fin 2`
   witnesses.

## Main declarations

- `PaperLib.Matrix.IsRestrictedLeastSquares`,
  `PaperLib.Matrix.isRestrictedLeastSquares_iff_dotProduct_eq_zero`,
  `PaperLib.Matrix.exists_isRestrictedLeastSquares_vecL2Norm_le`,
  `PaperLib.Matrix.exists_isRestrictedLeastSquares`, `PaperLib.Matrix.restrictedLeastSquares`,
  `PaperLib.Matrix.isRestrictedLeastSquares_restrictedLeastSquares`,
  `PaperLib.Matrix.vecL2Norm_restrictedLeastSquares_le`.
- `PaperLib.Matrix.IsCoSaMPStep`, `PaperLib.Matrix.IsCoSaMPStep.isSparseVec`,
  `PaperLib.Matrix.cosampStep`, `PaperLib.Matrix.isCoSaMPStep_cosampStep`,
  `PaperLib.Matrix.IsCoSaMPSeq`, `PaperLib.Matrix.IsCoSaMPSeq.isSparseVec`,
  `PaperLib.Matrix.cosampSeq`, `PaperLib.Matrix.isCoSaMPSeq_cosampSeq`.
- `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mul_abs_dotProduct_mulVec_le_of_disjoint`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isRestrictedLeastSquares`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_compl_le_of_isTopMagnitudeSupport`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isTopMagnitudeSupport`.
- `PaperLib.Matrix.cosampRho`, `PaperLib.Matrix.cosampTau`, `PaperLib.Matrix.cosampRho_lt_one`,
  `PaperLib.Matrix.cosampRho_le_half_of_lt`,
  `PaperLib.Matrix.cosampTau_div_one_sub_cosampRho_le_nine_of_lt`,
  `PaperLib.Matrix.cosampTau_div_one_sub_cosampRho_le_eleven_of_lt`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_cosamp_sub_le`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_cosamp_sub_le_nine_of_lt`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_cosamp_sub_le_eleven_of_lt`,
  `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_cosamp_sub_compressible_le`,
  `PaperLib.Matrix.exists_noiseless_cosamp_exact_recovery_fin2`,
  `PaperLib.Matrix.exists_zero_matrix_cosamp_failure_fin2`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Support-restricted least squares, normal equations, and CoSaMP iteration -/

section RestrictedLeastSquares

variable {m J : Type*} [Fintype m] [Fintype J]

/-- Support-restricted Euclidean least-squares optimality: $b \in \mathbb{R}^J$ vanishes outside
$T \subseteq J$ and minimizes $\|A z - y\|_2$ over all $z \in \mathbb{R}^J$ vanishing outside
$T$. -/
def IsRestrictedLeastSquares (A : Matrix m J ℝ) (y : m → ℝ) (T : Finset J) (b : J → ℝ) : Prop :=
  (∀ j ∉ T, b j = 0) ∧
    ∀ z : J → ℝ, (∀ j ∉ T, z j = 0) → vecL2Norm (A *ᵥ b - y) ≤ vecL2Norm (A *ᵥ z - y)

/-- Definitional unfolding of `PaperLib.Matrix.IsRestrictedLeastSquares`. -/
lemma isRestrictedLeastSquares_def (A : Matrix m J ℝ) (y : m → ℝ) (T : Finset J) (b : J → ℝ) :
    IsRestrictedLeastSquares A y T b = ((∀ j ∉ T, b j = 0) ∧
      ∀ z : J → ℝ, (∀ j ∉ T, z j = 0) → vecL2Norm (A *ᵥ b - y) ≤ vecL2Norm (A *ᵥ z - y)) := by rfl

lemma isRestrictedLeastSquares_iff {A : Matrix m J ℝ} {y : m → ℝ} {T : Finset J}
    {b : J → ℝ} : IsRestrictedLeastSquares A y T b ↔ (∀ j ∉ T, b j = 0) ∧
      ∀ z : J → ℝ, (∀ j ∉ T, z j = 0) → vecL2Norm (A *ᵥ b - y) ≤ vecL2Norm (A *ᵥ z - y) := by
  exact Iff.rfl

/-- Normal-equation characterization of $T$-restricted least squares: $b \in \mathbb{R}^J$ is a
$T$-restricted least-squares solution for $(A, y)$ if and only if $b$ vanishes outside $T$ and
$(A b - y) \cdot (A z) = 0$ for every $z \in \mathbb{R}^J$ vanishing outside $T$. -/
theorem isRestrictedLeastSquares_iff_dotProduct_eq_zero {A : Matrix m J ℝ} {y : m → ℝ}
    {T : Finset J} {b : J → ℝ} :
    IsRestrictedLeastSquares A y T b ↔ (∀ j ∉ T, b j = 0) ∧
      ∀ z : J → ℝ, (∀ j ∉ T, z j = 0) → dotProduct (A *ᵥ b - y) (A *ᵥ z) = 0 := by
  rw [isRestrictedLeastSquares_iff]
  refine ⟨fun ⟨hb, hmin⟩ ↦ ⟨hb, fun w hw ↦ ?_⟩, fun ⟨hb, horth⟩ ↦ ⟨hb, fun z hz ↦ ?_⟩⟩
  · set d := dotProduct (A *ᵥ b - y) (A *ᵥ w)
    set q := vecL2NormSq (A *ᵥ w)
    by_cases hq : q = 0
    · simp only [d, vecL2NormSq_eq_zero_iff.mp hq, dotProduct_zero]
    · have hq_pos : 0 < q := lt_of_le_of_ne (vecL2NormSq_nonneg _) (Ne.symm hq)
      let z : J → ℝ := b - (d / q) • w
      have hz : ∀ j ∉ T, z j = 0 := fun j hj ↦ by
        simp only [z, Pi.sub_apply, Pi.smul_apply, hb j hj, hw j hj, smul_zero, sub_zero]
      have hle_sq : vecL2NormSq (A *ᵥ b - y) ≤ vecL2NormSq (A *ᵥ z - y) := by
        simpa only [sq_vecL2Norm] using pow_le_pow_left₀ (vecL2Norm_nonneg _) (hmin z hz) 2
      have hexp : A *ᵥ z - y = (A *ᵥ b - y) - (d / q) • (A *ᵥ w) := by
        simp only [z, mulVec_sub, mulVec_smul]; ext i; simp only [Pi.sub_apply, Pi.smul_apply]; ring
      rw [hexp, vecL2NormSq_sub (A *ᵥ b - y) ((d / q) • (A *ᵥ w)), dotProduct_smul, smul_eq_mul,
        vecL2NormSq_smul] at hle_sq
      have hnonpos : d ^ 2 / q ≤ 0 := by
        linarith [show 2 * (d / q * d) - (d / q) ^ 2 * q = d ^ 2 / q by
          field_simp [hq_pos.ne']; ring]
      have hd_sq : d ^ 2 ≤ 0 := by
        simpa only [div_mul_cancel₀ _ hq_pos.ne'] using
          mul_nonpos_of_nonpos_of_nonneg hnonpos hq_pos.le
      exact sq_eq_zero_iff.mp (le_antisymm hd_sq (sq_nonneg d))
  · have hzb : ∀ j ∉ T, (z - b) j = 0 := fun j hj ↦ by
      simp only [Pi.sub_apply, hz j hj, hb j hj, sub_zero]
    have hsplit : A *ᵥ z - y = (A *ᵥ b - y) + A *ᵥ (z - b) := by
      rw [mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [vecL2Norm_def, vecL2Norm_def]; refine Real.sqrt_le_sqrt ?_
    rw [hsplit, vecL2NormSq_add, horth (z - b) hzb]; linarith [vecL2NormSq_nonneg (A *ᵥ (z - b))]

private def supportSubmodule (T : Finset J) : Submodule ℝ (EuclideanSpace ℝ J) where
  carrier := {z | ∀ j ∉ T, z.ofLp j = 0}
  add_mem' hu hv j hj := by simp only [WithLp.ofLp_add, Pi.add_apply, hu j hj, hv j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c u hu j hj := by simp only [WithLp.ofLp_smul, Pi.smul_apply, hu j hj, smul_zero]

private def mulVecEuclideanLin (A : Matrix m J ℝ) :
    EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun z := WithLp.toLp 2 (A *ᵥ z.ofLp)
  map_add' u v := by ext i; simp only [WithLp.ofLp_add, mulVec_add, Pi.add_apply]
  map_smul' c u := by
    ext i; simp only [WithLp.ofLp_smul, mulVec_smul, RingHom.id_apply, Pi.smul_apply]

/-- Every $(A, y, T)$ admits a minimum-$\ell_2$-norm $T$-restricted least-squares solution. -/
theorem exists_isRestrictedLeastSquares_vecL2Norm_le (A : Matrix m J ℝ) (y : m → ℝ)
    (T : Finset J) : ∃ b : J → ℝ, IsRestrictedLeastSquares A y T b ∧
      ∀ z : J → ℝ, IsRestrictedLeastSquares A y T z → vecL2Norm b ≤ vecL2Norm z := by
  let V := supportSubmodule T; let L := mulVecEuclideanLin A
  let M : Submodule ℝ (EuclideanSpace ℝ m) := V.map L
  let N : Submodule ℝ (EuclideanSpace ℝ J) := V ⊓ LinearMap.ker L
  let y' : EuclideanSpace ℝ m := WithLp.toLp 2 y
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem M y') with ⟨b', hb'V, hb'L⟩
  let u : EuclideanSpace ℝ J := b' - N.starProjection b'
  rcases Submodule.mem_inf.mp (Submodule.starProjection_apply_mem N b') with ⟨hp_supp, hp_ker⟩
  have hLu : L u = M.starProjection y' := by
    rw [map_sub, LinearMap.mem_ker.mp hp_ker, sub_zero, hb'L]
  have hu_supp : ∀ j ∉ T, u.ofLp j = 0 := fun j hj ↦ by
    change b'.ofLp j - (N.starProjection b').ofLp j = 0; rw [hb'V j hj, hp_supp j hj, sub_zero]
  have hu_orth : ∀ z : J → ℝ, (∀ j ∉ T, z j = 0) → dotProduct (A *ᵥ u.ofLp - y) (A *ᵥ z) = 0 := by
    intro z hz; let z' : EuclideanSpace ℝ J := WithLp.toLp 2 z
    have horth := Submodule.starProjection_inner_eq_zero y' (L z')
      (Submodule.mem_map_of_mem (show z' ∈ V from hz))
    rw [← hLu] at horth
    have hinner : @inner ℝ (EuclideanSpace ℝ m) _ (y' - L u) (L z') =
        -dotProduct (A *ᵥ u.ofLp - y) (A *ᵥ z) := by
      rw [PiLp.inner_apply, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [L, mulVecEuclideanLin, y', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sub,
        WithLp.ofLp_toLp, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
    linarith
  have hu_ls : IsRestrictedLeastSquares A y T u.ofLp :=
    isRestrictedLeastSquares_iff_dotProduct_eq_zero.mpr ⟨hu_supp, hu_orth⟩
  refine ⟨u.ofLp, hu_ls, fun z hz_ls ↦ ?_⟩
  rcases isRestrictedLeastSquares_iff_dotProduct_eq_zero.mp hz_ls with ⟨hz_supp, hz_orth⟩
  have hzb_supp : ∀ j ∉ T, (z - u.ofLp) j = 0 := fun j hj ↦ by
    simp only [Pi.sub_apply, hz_supp j hj, hu_supp j hj, sub_zero]
  have hAzb : A *ᵥ (z - u.ofLp) = 0 := by
    have hdiff : (A *ᵥ z - y) - (A *ᵥ u.ofLp - y) = A *ᵥ (z - u.ofLp) := by
      rw [mulVec_sub]; ext i; simp only [Pi.sub_apply]; ring
    refine vecL2NormSq_eq_zero_iff.mp ?_
    rw [vecL2NormSq_eq_dotProduct]; nth_rw 1 [← hdiff]
    rw [sub_dotProduct, hz_orth _ hzb_supp, hu_orth _ hzb_supp, sub_zero]
  let z' : EuclideanSpace ℝ J := WithLp.toLp 2 z
  have hdiff_mem : z' - u ∈ N := Submodule.mem_inf.mpr ⟨hzb_supp, LinearMap.mem_ker.mpr <| by
    ext i; simpa only [L, mulVecEuclideanLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sub,
      WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrFun hAzb i⟩
  have hu_perp :=
    (Submodule.mem_orthogonal' N u).mp (Submodule.sub_starProjection_mem_orthogonal b') _ hdiff_mem
  have hnsq := norm_add_sq_real u (z' - u)
  rw [add_sub_cancel, hu_perp] at hnsq
  rw [vecL2Norm_eq_norm_toLp, vecL2Norm_eq_norm_toLp, WithLp.toLp_ofLp]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖z' - u‖])

/-- Every matrix $A \in \mathbb{R}^{m \times J}$, target $y \in \mathbb{R}^m$, and support
$T \subseteq J$ admit a $T$-restricted least-squares solution $b \in \mathbb{R}^J$. -/
theorem exists_isRestrictedLeastSquares (A : Matrix m J ℝ) (y : m → ℝ) (T : Finset J) :
    ∃ b : J → ℝ, IsRestrictedLeastSquares A y T b :=
  let ⟨b, hb, _⟩ := exists_isRestrictedLeastSquares_vecL2Norm_le A y T; ⟨b, hb⟩

/-- Canonical minimum-$\ell_2$-norm $T$-restricted least-squares estimator for $(A, y)$. -/
noncomputable def restrictedLeastSquares (A : Matrix m J ℝ) (y : m → ℝ) (T : Finset J) : J → ℝ :=
  Classical.choose (exists_isRestrictedLeastSquares_vecL2Norm_le A y T)

/-- Definitional unfolding of `PaperLib.Matrix.restrictedLeastSquares`. -/
lemma restrictedLeastSquares_def (A : Matrix m J ℝ) (y : m → ℝ) (T : Finset J) :
    restrictedLeastSquares A y T =
      Classical.choose (exists_isRestrictedLeastSquares_vecL2Norm_le A y T) := by rfl

/-- `PaperLib.Matrix.restrictedLeastSquares A y T` is a $T$-restricted least-squares solution. -/
theorem isRestrictedLeastSquares_restrictedLeastSquares (A : Matrix m J ℝ) (y : m → ℝ)
    (T : Finset J) : IsRestrictedLeastSquares A y T (restrictedLeastSquares A y T) :=
  (Classical.choose_spec (exists_isRestrictedLeastSquares_vecL2Norm_le A y T)).1

/-- `PaperLib.Matrix.restrictedLeastSquares A y T` has minimum $\ell_2$ norm among all
$T$-restricted least-squares solutions for $(A, y)$. -/
theorem vecL2Norm_restrictedLeastSquares_le {A : Matrix m J ℝ} {y : m → ℝ} {T : Finset J}
    {z : J → ℝ} (hz : IsRestrictedLeastSquares A y T z) :
    vecL2Norm (restrictedLeastSquares A y T) ≤ vecL2Norm z :=
  (Classical.choose_spec (exists_isRestrictedLeastSquares_vecL2Norm_le A y T)).2 z hz

/-- The canonical minimum-norm restricted least-squares estimator for the zero matrix is $0$. -/
@[simp, grind =] lemma restrictedLeastSquares_zero_left (y : m → ℝ) (T : Finset J) :
    restrictedLeastSquares (0 : Matrix m J ℝ) y T = 0 := by
  have h0_ls : IsRestrictedLeastSquares (0 : Matrix m J ℝ) y T 0 :=
    isRestrictedLeastSquares_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ by rw [zero_mulVec, zero_mulVec]⟩
  have hle := vecL2Norm_restrictedLeastSquares_le h0_ls
  rw [vecL2Norm_zero] at hle
  exact vecL2Norm_eq_zero_iff.mp (le_antisymm hle (vecL2Norm_nonneg _))

end RestrictedLeastSquares

section CoSaMPIteration
variable {m J : Type*} [Fintype m] [Fintype J] [DecidableEq J]

/-- Relational one-step CoSaMP update: $v^+$ is obtained from $v$ by identifying a top-$2s$
magnitude support $\Omega$ of $A^\top(y - A v)$, solving $T$-restricted least squares on
$T = \mathrm{supp}(v) \cup \Omega$ for $b$, and pruning $b$ to a top-$s$ magnitude support $U$. -/
def IsCoSaMPStep (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v vNext : J → ℝ) : Prop :=
  ∃ (Ω U : Finset J) (b : J → ℝ), IsTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)) Ω ∧
    IsRestrictedLeastSquares A y (sparseSupport v ∪ Ω) b ∧
    IsTopMagnitudeSupport s b U ∧ vNext = vecRestrict U b

/-- Definitional unfolding of `PaperLib.Matrix.IsCoSaMPStep`. -/
lemma isCoSaMPStep_def (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v vNext : J → ℝ) :
    IsCoSaMPStep A y s v vNext = ∃ (Ω U : Finset J) (b : J → ℝ),
      IsTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)) Ω ∧
        IsRestrictedLeastSquares A y (sparseSupport v ∪ Ω) b ∧
        IsTopMagnitudeSupport s b U ∧ vNext = vecRestrict U b := by rfl

lemma isCoSaMPStep_iff {A : Matrix m J ℝ} {y : m → ℝ} {s : ℕ} {v vNext : J → ℝ} :
    IsCoSaMPStep A y s v vNext ↔ ∃ (Ω U : Finset J) (b : J → ℝ),
      IsTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)) Ω ∧
        IsRestrictedLeastSquares A y (sparseSupport v ∪ Ω) b ∧
        IsTopMagnitudeSupport s b U ∧ vNext = vecRestrict U b := by exact Iff.rfl

/-- Every one-step CoSaMP update produces an $s$-sparse vector. -/
theorem IsCoSaMPStep.isSparseVec {A : Matrix m J ℝ} {y : m → ℝ} {s : ℕ} {v vNext : J → ℝ}
    (h : IsCoSaMPStep A y s v vNext) : IsSparseVec s vNext := by
  rcases isCoSaMPStep_iff.mp h with ⟨_, U, b, _, _, hU, rfl⟩
  exact (isSparseVec_vecRestrict U b).mono
    ((isTopMagnitudeSupport_iff.mp hU).1.le.trans (min_le_left s (Fintype.card J)))

/-- Canonical one-step CoSaMP operator built from `PaperLib.Matrix.exists_isTopMagnitudeSupport`
and `PaperLib.Matrix.restrictedLeastSquares`. -/
noncomputable def cosampStep (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v : J → ℝ) : J → ℝ :=
  let Ω := Classical.choose (exists_isTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)))
  let b := restrictedLeastSquares A y (sparseSupport v ∪ Ω)
  vecRestrict (Classical.choose (exists_isTopMagnitudeSupport s b)) b

/-- Definitional unfolding of `PaperLib.Matrix.cosampStep`. -/
lemma cosampStep_def (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v : J → ℝ) :
    cosampStep A y s v =
      let Ω := Classical.choose (exists_isTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)))
      let b := restrictedLeastSquares A y (sparseSupport v ∪ Ω)
      vecRestrict (Classical.choose (exists_isTopMagnitudeSupport s b)) b := by rfl

/-- `PaperLib.Matrix.cosampStep A y s v` is a valid one-step CoSaMP update of $v$. -/
theorem isCoSaMPStep_cosampStep (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v : J → ℝ) :
    IsCoSaMPStep A y s v (cosampStep A y s v) := by
  exact ⟨_, _, _, Classical.choose_spec (exists_isTopMagnitudeSupport (2 * s) _),
    isRestrictedLeastSquares_restrictedLeastSquares A y _,
    Classical.choose_spec (exists_isTopMagnitudeSupport s _), rfl⟩

/-- Relational CoSaMP trajectory: $v^0 = 0$ and each $v^{\ell + 1}$ is a one-step CoSaMP update of
$v^\ell$ for $(A, y, s)$. -/
def IsCoSaMPSeq (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v : ℕ → J → ℝ) : Prop :=
  v 0 = 0 ∧ ∀ ℓ : ℕ, IsCoSaMPStep A y s (v ℓ) (v (ℓ + 1))

/-- Definitional unfolding of `PaperLib.Matrix.IsCoSaMPSeq`. -/
lemma isCoSaMPSeq_def (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (v : ℕ → J → ℝ) :
    IsCoSaMPSeq A y s v = (v 0 = 0 ∧ ∀ ℓ : ℕ, IsCoSaMPStep A y s (v ℓ) (v (ℓ + 1))) := by rfl

lemma isCoSaMPSeq_iff {A : Matrix m J ℝ} {y : m → ℝ} {s : ℕ} {v : ℕ → J → ℝ} :
    IsCoSaMPSeq A y s v ↔ v 0 = 0 ∧ ∀ ℓ : ℕ, IsCoSaMPStep A y s (v ℓ) (v (ℓ + 1)) := by
  exact Iff.rfl

/-- Every iterate $v^\ell$ of a CoSaMP sequence for $(A, y, s)$ is $s$-sparse. -/
theorem IsCoSaMPSeq.isSparseVec {A : Matrix m J ℝ} {y : m → ℝ} {s : ℕ} {v : ℕ → J → ℝ}
    (hv : IsCoSaMPSeq A y s v) (ℓ : ℕ) : IsSparseVec s (v ℓ) := by
  rcases isCoSaMPSeq_iff.mp hv with ⟨hv0, hstep⟩
  cases ℓ with
  | zero => rw [hv0]; exact isSparseVec_zero s
  | succ k => exact (hstep k).isSparseVec

/-- Canonical CoSaMP iterate sequence starting at $0$ and iterating
`PaperLib.Matrix.cosampStep`. -/
noncomputable def cosampSeq (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) (ℓ : ℕ) : J → ℝ :=
  Nat.rec 0 (fun _ v ↦ cosampStep A y s v) ℓ

/-- Definitional unfolding of `PaperLib.Matrix.cosampSeq`. -/
lemma cosampSeq_def (A : Matrix m J ℝ) (y : m → ℝ) (s ℓ : ℕ) :
    cosampSeq A y s ℓ = Nat.rec 0 (fun _ v ↦ cosampStep A y s v) ℓ := by rfl

@[simp, grind =] lemma cosampSeq_zero (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) :
    cosampSeq A y s 0 = 0 := by rfl

@[simp, grind =] lemma cosampSeq_succ (A : Matrix m J ℝ) (y : m → ℝ) (s ℓ : ℕ) :
    cosampSeq A y s (ℓ + 1) = cosampStep A y s (cosampSeq A y s ℓ) := by rfl

/-- `PaperLib.Matrix.cosampSeq A y s` satisfies `PaperLib.Matrix.IsCoSaMPSeq A y s`. -/
theorem isCoSaMPSeq_cosampSeq (A : Matrix m J ℝ) (y : m → ℝ) (s : ℕ) :
    IsCoSaMPSeq A y s (cosampSeq A y s) := by
  exact ⟨rfl, fun ℓ ↦ isCoSaMPStep_cosampStep A y s (cosampSeq A y s ℓ)⟩
end CoSaMPIteration

/-! ### 2. Foucart's disjoint-support Gram ratio bound and restricted least-squares error -/

section DisjointSupportRatioAndLeastSquares

variable {m J : Type*} [Fintype m] [Fintype J] [DecidableEq J]

/-- **Foucart's asymmetric disjoint-support Gram ratio bound**: if $A$ satisfies the Restricted
Isometry Property of order $k$ with constant $\delta < 1$, and $h, w \in \mathbb{R}^J$ are
supported on disjoint subsets $T, W \subseteq J$ with $|T \cup W| \le k$, then
$\|h\|_2 \, (A h) \cdot (A w) \le \frac{\delta}{\sqrt{1 - \delta^2}}\,\|w\|_2\,\|A h\|_2^2$. -/
theorem IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint
    {A : Matrix m J ℝ} {k : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry k δ) (hδ : δ < 1)
    {T W : Finset J} (hdisj : Disjoint T W) (hcard : (T ∪ W).card ≤ k)
    {h w : J → ℝ} (hh : ∀ j ∉ T, h j = 0) (hw : ∀ j ∉ W, w j = 0) :
    vecL2Norm h * dotProduct (A *ᵥ h) (A *ᵥ w) ≤
      (δ / Real.sqrt (1 - δ ^ 2)) * vecL2Norm w * vecL2NormSq (A *ᵥ h) := by
  have hδ₀ : 0 ≤ δ := hA.delta_nonneg
  by_cases hh0 : h = 0
  · rw [hh0, vecL2Norm_zero, zero_mul, mulVec_zero, vecL2NormSq_zero, mul_zero]
  by_cases hw0 : w = 0
  · rw [hw0, vecL2Norm_zero, mulVec_zero, dotProduct_zero, mul_zero, mul_zero, zero_mul]
  have hh_pos : 0 < vecL2Norm h :=
    lt_of_le_of_ne (vecL2Norm_nonneg h) fun heq ↦ hh0 (vecL2Norm_eq_zero_iff.mp heq.symm)
  have hw_pos : 0 < vecL2Norm w :=
    lt_of_le_of_ne (vecL2Norm_nonneg w) fun heq ↦ hw0 (vecL2Norm_eq_zero_iff.mp heq.symm)
  set u₁ : J → ℝ := (vecL2Norm h)⁻¹ • h; set u₂ : J → ℝ := (vecL2Norm w)⁻¹ • w
  have hu₁_sq : vecL2NormSq u₁ = 1 := by
    rw [vecL2NormSq_smul, inv_pow, ← sq_vecL2Norm, inv_mul_cancel₀ (sq_pos_of_pos hh_pos).ne']
  have hu₂_sq : vecL2NormSq u₂ = 1 := by
    rw [vecL2NormSq_smul, inv_pow, ← sq_vecL2Norm, inv_mul_cancel₀ (sq_pos_of_pos hw_pos).ne']
  have hu₁₂_orth : dotProduct u₁ u₂ = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hjT : j ∈ T
    · simp only [u₂, Pi.smul_apply, hw j (Finset.disjoint_left.mp hdisj hjT), smul_zero, mul_zero]
    · simp only [u₁, Pi.smul_apply, hh j hjT, smul_zero, zero_mul]
  have hcomb_sp : ∀ α β : ℝ, IsSparseVec k (α • u₁ + β • u₂) := fun α β ↦
    ⟨T ∪ W, hcard, fun j hj ↦ by
      simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply,
        hh j fun hm ↦ hj (Finset.mem_union_left W hm),
        hw j fun hm ↦ hj (Finset.mem_union_right T hm), smul_zero, add_zero]⟩
  have hcomb_sq : ∀ α β : ℝ, vecL2NormSq (α • u₁ + β • u₂) = α ^ 2 + β ^ 2 := fun α β ↦ by
    rw [vecL2NormSq_add, vecL2NormSq_smul α u₁, vecL2NormSq_smul β u₂, hu₁_sq, hu₂_sq,
      smul_dotProduct α u₁, dotProduct_smul β u₁ u₂, hu₁₂_orth]
    simp only [smul_eq_mul, mul_zero, mul_one]; ring
  set c : ℝ := Real.sqrt ((1 + δ) / 2); set σ : ℝ := Real.sqrt ((1 - δ) / 2)
  have hc_sq : c ^ 2 = (1 + δ) / 2 := Real.sq_sqrt (by linarith)
  have hσ_sq : σ ^ 2 = (1 - δ) / 2 := Real.sq_sqrt (by linarith)
  have h1mδ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have h2cσ : 2 * c * σ = Real.sqrt (1 - δ ^ 2) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt h1mδ2.le, show (2 * c * σ) ^ 2 = 4 * c ^ 2 * σ ^ 2 by ring, hc_sq, hσ_sq]; ring
  set a : ℝ := vecL2NormSq (A *ᵥ u₁); set β : ℝ := dotProduct (A *ᵥ u₁) (A *ᵥ u₂)
  set γ : ℝ := vecL2NormSq (A *ᵥ u₂)
  have hexp_A : ∀ α τ : ℝ, vecL2NormSq (A *ᵥ (α • u₁ + τ • u₂)) =
      α ^ 2 * a + 2 * (α * τ * β) + τ ^ 2 * γ := fun α τ ↦ by
    rw [mulVec_add, mulVec_smul A α u₁, mulVec_smul A τ u₂, vecL2NormSq_add,
      vecL2NormSq_smul α (A *ᵥ u₁), vecL2NormSq_smul τ (A *ᵥ u₂),
      smul_dotProduct α (A *ᵥ u₁), dotProduct_smul τ (A *ᵥ u₁) (A *ᵥ u₂)]
    simp only [smul_eq_mul]; ring
  have hlow := hA.lower_bound (hcomb_sp c (-σ))
  rw [hcomb_sq c (-σ), neg_sq, hc_sq, hσ_sq, show (1 + δ) / 2 + (1 - δ) / 2 = 1 by ring, mul_one,
    hexp_A c (-σ), neg_sq, hc_sq, hσ_sq] at hlow
  have hupp := hA.upper_bound (hcomb_sp σ c)
  rw [hcomb_sq σ c, hσ_sq, hc_sq, show (1 - δ) / 2 + (1 + δ) / 2 = 1 by ring, mul_one,
    hexp_A σ c, hc_sq, hσ_sq] at hupp
  have hβ_bound : Real.sqrt (1 - δ ^ 2) * β ≤ δ * a := by rw [← h2cσ]; nlinarith [hlow, hupp]
  have hβ_div : β ≤ (δ / Real.sqrt (1 - δ ^ 2)) * a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr h1mδ2)]; linarith
  have hmul := mul_le_mul_of_nonneg_left hβ_div
    (mul_nonneg (sq_nonneg (vecL2Norm h)) (vecL2Norm_nonneg w))
  have hlhs : (vecL2Norm h ^ 2 * vecL2Norm w) * β =
      vecL2Norm h * dotProduct (A *ᵥ h) (A *ᵥ w) := by
    simp only [β, u₁, u₂, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [hh_pos.ne', hw_pos.ne']
  have hrhs : (vecL2Norm h ^ 2 * vecL2Norm w) * ((δ / Real.sqrt (1 - δ ^ 2)) * a) =
      (δ / Real.sqrt (1 - δ ^ 2)) * vecL2Norm w * vecL2NormSq (A *ᵥ h) := by
    simp only [a, u₁, mulVec_smul, vecL2NormSq_smul]; field_simp [hh_pos.ne']
  rwa [hlhs, hrhs] at hmul

/-- **Symmetric form of Foucart's disjoint-support Gram ratio bound**: under the hypotheses of
`PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint`,
$\|h\|_2 \, |(A h) \cdot (A w)| \le \frac{\delta}{\sqrt{1 - \delta^2}}\,\|w\|_2\,\|A h\|_2^2$. -/
theorem IsRestrictedIsometry.vecL2Norm_mul_abs_dotProduct_mulVec_le_of_disjoint
    {A : Matrix m J ℝ} {k : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry k δ) (hδ : δ < 1)
    {T W : Finset J} (hdisj : Disjoint T W) (hcard : (T ∪ W).card ≤ k)
    {h w : J → ℝ} (hh : ∀ j ∉ T, h j = 0) (hw : ∀ j ∉ W, w j = 0) :
    vecL2Norm h * |dotProduct (A *ᵥ h) (A *ᵥ w)| ≤
      (δ / Real.sqrt (1 - δ ^ 2)) * vecL2Norm w * vecL2NormSq (A *ᵥ h) := by
  have hpos := IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint
    hA hδ hdisj hcard hh hw
  have hneg := IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint
    hA hδ hdisj hcard hh (w := -w) (fun j hj ↦ by simp only [Pi.neg_apply, hw j hj, neg_zero])
  rw [mulVec_neg, dotProduct_neg, vecL2Norm_neg] at hneg
  rcases le_or_gt 0 (dotProduct (A *ᵥ h) (A *ᵥ w)) with hge | hlt
  · rwa [abs_of_nonneg hge]
  · rwa [abs_of_neg hlt]

/-- **$T$-restricted least-squares estimation error bound**: if $A$ has the Restricted Isometry
Property of order $k$ with constant $\delta < 1$, $y = A x + e$,
$|T \cup \mathrm{supp}(x_{J \setminus T})| \le k$, and $b$ is a $T$-restricted least-squares
solution for $(A, y)$, then
$\|b - x_T\|_2 \le \frac{\delta}{\sqrt{1 - \delta^2}}\,\|x_{J \setminus T}\|_2 +
\frac{1}{\sqrt{1 - \delta}}\,\|e\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isRestrictedLeastSquares
    {A : Matrix m J ℝ} {k : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry k δ) (hδ : δ < 1)
    {x : J → ℝ} {e y : m → ℝ} (hy : y = A *ᵥ x + e)
    {T : Finset J} (hcard : (T ∪ sparseSupport (vecRestrict Tᶜ x)).card ≤ k)
    {b : J → ℝ} (hb : IsRestrictedLeastSquares A y T b) :
    vecL2Norm (b - vecRestrict T x) ≤
      (δ / Real.sqrt (1 - δ ^ 2)) * vecL2Norm (vecRestrict Tᶜ x) +
        (1 / Real.sqrt (1 - δ)) * vecL2Norm e := by
  have hδ₀ : 0 ≤ δ := hA.delta_nonneg
  set h : J → ℝ := b - vecRestrict T x; set w : J → ℝ := vecRestrict Tᶜ x
  set W : Finset J := sparseSupport w
  by_cases hh0 : h = 0
  · rw [hh0, vecL2Norm_zero]
    exact add_nonneg (mul_nonneg (div_nonneg hδ₀ (Real.sqrt_nonneg _)) (vecL2Norm_nonneg w))
      (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (vecL2Norm_nonneg e))
  have hh_pos : 0 < vecL2Norm h :=
    lt_of_le_of_ne (vecL2Norm_nonneg h) fun heq ↦ hh0 (vecL2Norm_eq_zero_iff.mp heq.symm)
  rcases isRestrictedLeastSquares_iff_dotProduct_eq_zero.mp hb with ⟨hb_supp, hb_orth⟩
  have hh_supp : ∀ j ∉ T, h j = 0 := fun j hj ↦ by
    simp only [h, Pi.sub_apply, hb_supp j hj, vecRestrict_apply, hj, ↓reduceIte, sub_zero]
  have hw_supp : ∀ j ∉ W, w j = 0 := fun j hj ↦
    not_not.mp fun hne ↦ hj (mem_sparseSupport_iff.mpr hne)
  have hdisj : Disjoint T W := Finset.disjoint_left.mpr fun j hjT hjW ↦ by
    have hne := mem_sparseSupport_iff.mp hjW
    simp only [w, vecRestrict_apply, Finset.mem_compl, hjT, not_true_eq_false, ↓reduceIte,
      ne_eq, not_true_eq_false] at hne
  have hh_sp : IsSparseVec k h :=
    ⟨T, (Finset.card_le_card Finset.subset_union_left).trans hcard, hh_supp⟩
  have h1mδ : 0 < 1 - δ := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1mδ
  have hAh_low : Real.sqrt (1 - δ) * vecL2Norm h ≤ vecL2Norm (A *ᵥ h) := by
    rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul h1mδ.le]
    exact Real.sqrt_le_sqrt (hA.lower_bound hh_sp)
  have hAh_pos : 0 < vecL2Norm (A *ᵥ h) := (mul_pos hsqrt_pos hh_pos).trans_le hAh_low
  have hAh_sq_pos : 0 < vecL2NormSq (A *ᵥ h) := by
    rw [← sq_vecL2Norm]; exact sq_pos_of_pos hAh_pos
  have hres_eq : A *ᵥ b - y = A *ᵥ h - A *ᵥ w - e := by
    rw [hy, show A *ᵥ x = A *ᵥ vecRestrict T x + A *ᵥ w by
      conv_lhs => rw [← vecRestrict_add_compl T x]
      rw [mulVec_add]]
    simp only [h, mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have horth_h : vecL2NormSq (A *ᵥ h) = dotProduct (A *ᵥ h) (A *ᵥ w) + dotProduct e (A *ᵥ h) := by
    have h0 := hb_orth h hh_supp
    rw [hres_eq, sub_dotProduct, sub_dotProduct, ← vecL2NormSq_eq_dotProduct,
      dotProduct_comm (A *ᵥ w) (A *ᵥ h)] at h0; linarith
  have hratio :=
    IsRestrictedIsometry.vecL2Norm_mul_dotProduct_mulVec_le_of_disjoint hA hδ hdisj hcard hh_supp
      hw_supp
  have hcs : dotProduct e (A *ᵥ h) ≤ vecL2Norm e * vecL2Norm (A *ᵥ h) :=
    (le_abs_self _).trans (abs_dotProduct_le_vecL2Norm_mul e (A *ᵥ h))
  have hh_le : vecL2Norm h ≤ (1 / Real.sqrt (1 - δ)) * vecL2Norm (A *ᵥ h) := by
    rwa [one_div_mul_eq_div, le_div_iff₀' hsqrt_pos]
  have hnoise_term : vecL2Norm h * dotProduct e (A *ᵥ h) ≤
      (1 / Real.sqrt (1 - δ)) * vecL2Norm e * vecL2NormSq (A *ᵥ h) :=
    ((mul_le_mul_of_nonneg_left hcs hh_pos.le).trans
      (mul_le_mul_of_nonneg_right hh_le (mul_nonneg (vecL2Norm_nonneg e) hAh_pos.le))).trans_eq
      (by rw [← sq_vecL2Norm]; ring)
  have hcomb : vecL2Norm h * vecL2NormSq (A *ᵥ h) ≤
      ((δ / Real.sqrt (1 - δ ^ 2)) * vecL2Norm w + (1 / Real.sqrt (1 - δ)) * vecL2Norm e) *
        vecL2NormSq (A *ᵥ h) := by
    nth_rw 1 [horth_h]; rw [mul_add]; linarith [hratio, hnoise_term]
  exact le_of_mul_le_mul_right hcomb hAh_sq_pos

end DisjointSupportRatioAndLeastSquares

/-! ### 3. One-step CoSaMP support identification and Pythagorean pruning bounds -/

section IdentificationAndPruning

variable {m J : Type*} [Fintype m] [Fintype J] [DecidableEq J]

private lemma sum_sq_sdiff_le_of_isTopMagnitudeSupport {τ : ℕ} {u : J → ℝ} {Ω R : Finset J}
    (hΩ : IsTopMagnitudeSupport τ u Ω) (hR : R.card ≤ τ) :
    (∑ j ∈ R \ Ω, u j ^ 2) ≤ ∑ j ∈ Ω \ R, u j ^ 2 := by
  obtain ⟨hΩcard, hΩmax⟩ := isTopMagnitudeSupport_iff.mp hΩ
  have hR_le_Ω : R.card ≤ Ω.card := hΩcard ▸ le_min hR (Finset.card_le_univ R)
  have hcard_sdiff : (R \ Ω).card ≤ (Ω \ R).card := by
    have h1 := Finset.card_sdiff_add_card_inter R Ω
    have h2 := Finset.card_sdiff_add_card_inter Ω R
    rw [Finset.inter_comm Ω R] at h2; omega
  by_cases hemp : (R \ Ω) = ∅
  · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (R \ Ω) (fun j' ↦ u j' ^ 2)
    (Finset.nonempty_iff_ne_empty.mpr hemp)
  exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
    (nsmul_le_nsmul_left (sq_nonneg (u j₀)) hcard_sdiff)).trans <|
    Finset.card_nsmul_le_sum (Ω \ R) (fun j ↦ u j ^ 2) (u j₀ ^ 2) fun j hj ↦ by
      rw [← sq_abs (u j₀), ← sq_abs (u j)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (hΩmax j (Finset.mem_sdiff.mp hj).1 j₀ (Finset.mem_sdiff.mp hj₀).2) 2

private lemma vecL2Norm_vecRestrict_mono {S₁ S₂ : Finset J} (hsub : S₁ ⊆ S₂) (v : J → ℝ) :
    vecL2Norm (vecRestrict S₁ v) ≤ vecL2Norm (vecRestrict S₂ v) := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)

/-- **CoSaMP one-step support identification bound**: if $A$ satisfies the order-$4s$ Restricted
Isometry Property with constant $\delta$, $x$ and $v$ are $s$-sparse, $y = A x + e$, and $\Omega$
is a top-$2s$ magnitude support of $A^\top(y - A v)$, then for $T = \mathrm{supp}(v) \cup \Omega$,
$\|x_{J \setminus T}\|_2 \le 2\delta\,\|x - v\|_2 + \sqrt{2(1 + \delta)}\,\|e\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_vecRestrict_compl_le_of_isTopMagnitudeSupport
    {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (4 * s) δ)
    {x : J → ℝ} (hx : IsSparseVec s x) {e y : m → ℝ} (hy : y = A *ᵥ x + e)
    {v : J → ℝ} (hv : IsSparseVec s v)
    {Ω : Finset J} (hΩ : IsTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)) Ω) :
    vecL2Norm (vecRestrict (sparseSupport v ∪ Ω)ᶜ x) ≤
      2 * δ * vecL2Norm (x - v) + Real.sqrt (2 * (1 + δ)) * vecL2Norm e := by
  set r : J → ℝ := x - v; set R : Finset J := sparseSupport x ∪ sparseSupport v
  set T : Finset J := sparseSupport v ∪ Ω; set u : J → ℝ := Aᵀ *ᵥ (y - A *ᵥ v)
  set D₁ : Finset J := R \ Ω; set D₂ : Finset J := Ω \ R
  have hx_card : (sparseSupport x).card ≤ s := isSparseVec_iff_card_sparseSupport_le.mp hx
  have hv_card : (sparseSupport v).card ≤ s := isSparseVec_iff_card_sparseSupport_le.mp hv
  have hΩ_card : Ω.card ≤ 2 * s := (isTopMagnitudeSupport_iff.mp hΩ).1.le.trans (min_le_left _ _)
  have hR_card : R.card ≤ 2 * s := (Finset.card_union_le _ _).trans (by omega)
  have hr_supp : ∀ j ∉ R, r j = 0 := fun j hj ↦ by
    have hjx : x j = 0 := not_not.mp fun hne ↦
      hj (Finset.mem_union_left _ (mem_sparseSupport_iff.mpr hne))
    have hjv : v j = 0 := not_not.mp fun hne ↦
      hj (Finset.mem_union_right _ (mem_sparseSupport_iff.mpr hne))
    simp only [r, Pi.sub_apply, hjx, hjv, sub_zero]
  have hx_le_r : vecL2Norm (vecRestrict Tᶜ x) ≤ vecL2Norm (vecRestrict D₁ r) := by
    rw [show vecRestrict Tᶜ x = vecRestrict (Tᶜ ∩ D₁) r by
      ext j; by_cases hjT : j ∈ T
      · simp only [vecRestrict_apply, Finset.mem_compl, Finset.mem_inter, hjT, not_true_eq_false,
          false_and, ↓reduceIte]
      · have hjv0 : v j = 0 := not_not.mp fun hne ↦
          hjT (Finset.mem_union_left _ (mem_sparseSupport_iff.mpr hne))
        have hjΩ : j ∉ Ω := fun hm ↦ hjT (Finset.mem_union_right _ hm)
        by_cases hx0 : x j = 0
        · simp only [vecRestrict_apply, Finset.mem_compl, Finset.mem_inter, hjT, not_false_eq_true,
            true_and, r, Pi.sub_apply, hx0, hjv0, sub_zero, ite_self]
        · have hjD₁ : j ∈ D₁ := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (mem_sparseSupport_iff.mpr hx0), hjΩ⟩
          simp only [vecRestrict_apply, Finset.mem_compl, Finset.mem_inter, hjT, not_false_eq_true,
            hjD₁, and_self, ↓reduceIte, r, Pi.sub_apply, hjv0, sub_zero]]
    exact vecL2Norm_vecRestrict_mono Finset.inter_subset_right r
  have hu_sdiff : vecL2Norm (vecRestrict D₁ u) ≤ vecL2Norm (vecRestrict D₂ u) := by
    rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
    exact Real.sqrt_le_sqrt (sum_sq_sdiff_le_of_isTopMagnitudeSupport hΩ hR_card)
  have hu_eq : u = Aᵀ *ᵥ (A *ᵥ r) + Aᵀ *ᵥ e := by
    rw [show u = Aᵀ *ᵥ (y - A *ᵥ v) from rfl, show y - A *ᵥ v = A *ᵥ r + e by
      rw [hy, mulVec_sub]; abel, mulVec_add]
  have hD₁_gram : vecL2Norm (vecRestrict D₁ (r - Aᵀ *ᵥ (A *ᵥ r))) ≤ δ * vecL2Norm r := by
    rw [show vecRestrict D₁ (r - Aᵀ *ᵥ (A *ᵥ r)) =
        -vecRestrict D₁ (vecRestrict R (Aᵀ *ᵥ (A *ᵥ r)) - r) by
      ext j; by_cases hj : j ∈ D₁
      · simp only [Pi.neg_apply, Pi.sub_apply, vecRestrict_apply, hj,
          (Finset.mem_sdiff.mp hj).1, ↓reduceIte, neg_sub]
      · simp only [Pi.neg_apply, vecRestrict_apply, hj, ↓reduceIte, neg_zero], vecL2Norm_neg]
    exact (vecL2Norm_vecRestrict_le D₁ _).trans
      (hA.vecL2Norm_vecRestrict_gram_sub_le (hR_card.trans (by omega)) hr_supp)
  have hD₁_sub : vecL2Norm (vecRestrict D₁ (r - u)) ≤
      δ * vecL2Norm r + vecL2Norm (vecRestrict D₁ (Aᵀ *ᵥ e)) := by
    rw [show vecRestrict D₁ (r - u) =
        vecRestrict D₁ (r - Aᵀ *ᵥ (A *ᵥ r)) - vecRestrict D₁ (Aᵀ *ᵥ e) by
      rw [hu_eq]; ext j; by_cases hj : j ∈ D₁ <;>
        simp only [vecRestrict_apply, hj, ↓reduceIte, Pi.sub_apply, Pi.add_apply] <;> ring]
    exact (vecL2Norm_sub_le _ _).trans (add_le_add hD₁_gram le_rfl)
  have hD₂_gram : vecL2Norm (vecRestrict D₂ (Aᵀ *ᵥ (A *ᵥ r))) ≤ δ * vecL2Norm r := by
    let K : Finset J := R ∪ D₂
    have hD₂_le : D₂.card ≤ 2 * s := (Finset.card_le_card Finset.sdiff_subset).trans hΩ_card
    have hK_card : K.card ≤ 4 * s := (Finset.card_union_le R D₂).trans (by omega)
    have hr_K : ∀ j ∉ K, r j = 0 := fun j hj ↦ hr_supp j fun hm ↦ hj (Finset.mem_union_left _ hm)
    rw [show vecRestrict D₂ (Aᵀ *ᵥ (A *ᵥ r)) =
        vecRestrict D₂ (vecRestrict K (Aᵀ *ᵥ (A *ᵥ r)) - r) by
      ext j; by_cases hj : j ∈ D₂
      · have hjK : j ∈ K := Finset.mem_union_right R hj
        simp only [vecRestrict_apply, hj, hjK, ↓reduceIte, Pi.sub_apply,
          hr_supp j (Finset.mem_sdiff.mp hj).2, sub_zero]
      · simp only [vecRestrict_apply, hj, ↓reduceIte]]
    exact (vecL2Norm_vecRestrict_le D₂ _).trans (hA.vecL2Norm_vecRestrict_gram_sub_le hK_card hr_K)
  have hD₂_u : vecL2Norm (vecRestrict D₂ u) ≤
      δ * vecL2Norm r + vecL2Norm (vecRestrict D₂ (Aᵀ *ᵥ e)) := by
    rw [hu_eq, vecRestrict_add]; exact (vecL2Norm_add_le _ _).trans (add_le_add hD₂_gram le_rfl)
  have hnoise : vecL2Norm (vecRestrict D₁ (Aᵀ *ᵥ e)) + vecL2Norm (vecRestrict D₂ (Aᵀ *ᵥ e)) ≤
      Real.sqrt (2 * (1 + δ)) * vecL2Norm e := by
    set g : J → ℝ := Aᵀ *ᵥ e
    have hdisj : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_sdiff.mp hj₂).1
    have h1 : D₁.card ≤ 2 * s := (Finset.card_le_card Finset.sdiff_subset).trans hR_card
    have h2 : D₂.card ≤ 2 * s := (Finset.card_le_card Finset.sdiff_subset).trans hΩ_card
    have hD₁₂_card : (D₁ ∪ D₂).card ≤ 4 * s := (Finset.card_union_le D₁ D₂).trans (by omega)
    have hsum_sq : (vecL2Norm (vecRestrict D₁ g) + vecL2Norm (vecRestrict D₂ g)) ^ 2 ≤
        (Real.sqrt 2 * vecL2Norm (vecRestrict (D₁ ∪ D₂) g)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_vecL2Norm,
        vecL2NormSq_vecRestrict, Finset.sum_union hdisj]
      have ha := sq_vecL2Norm (vecRestrict D₁ g); have hb := sq_vecL2Norm (vecRestrict D₂ g)
      rw [vecL2NormSq_vecRestrict] at ha hb
      nlinarith [sq_nonneg (vecL2Norm (vecRestrict D₁ g) - vecL2Norm (vecRestrict D₂ g))]
    have hcs2 := (sq_le_sq₀ (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp hsum_sq
    refine (hcs2.trans (mul_le_mul_of_nonneg_left
      (hA.vecL2Norm_vecRestrict_transpose_mulVec_le hD₁₂_card e) (Real.sqrt_nonneg _))).trans_eq ?_
    rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hr_tri : vecL2Norm (vecRestrict D₁ r) ≤
      vecL2Norm (vecRestrict D₁ (r - u)) + vecL2Norm (vecRestrict D₁ u) := by
    rw [show vecRestrict D₁ r = vecRestrict D₁ (r - u) + vecRestrict D₁ u by
      rw [← vecRestrict_add, sub_add_cancel]]
    exact vecL2Norm_add_le _ _
  linarith

/-- **CoSaMP one-step Pythagorean least-squares pruning bound**: if $A$ satisfies the order-$4s$
Restricted Isometry Property with constant $\delta < 1$, $x$ and $v$ are $s$-sparse,
$y = A x + e$, $\Omega$ is a top-$2s$ magnitude support of $A^\top(y - A v)$, $b$ is a
$T$-restricted least-squares solution on $T = \mathrm{supp}(v) \cup \Omega$, and $U$ is a top-$s$
magnitude support of $b$, then
$\|x - b_U\|_2 \le \sqrt{\frac{1 + 3\delta^2}{1 - \delta^2}}\,\|x_{J \setminus T}\|_2 +
\frac{2}{\sqrt{1 - \delta}}\,\|e\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isTopMagnitudeSupport
    {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (4 * s) δ) (hδ : δ < 1)
    {x : J → ℝ} (hx : IsSparseVec s x) {e y : m → ℝ} (hy : y = A *ᵥ x + e)
    {v : J → ℝ} (hv : IsSparseVec s v)
    {Ω : Finset J} (hΩ : IsTopMagnitudeSupport (2 * s) (Aᵀ *ᵥ (y - A *ᵥ v)) Ω)
    {b : J → ℝ} (hb : IsRestrictedLeastSquares A y (sparseSupport v ∪ Ω) b)
    {U : Finset J} (hU : IsTopMagnitudeSupport s b U) :
    vecL2Norm (x - vecRestrict U b) ≤
      Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) *
          vecL2Norm (vecRestrict (sparseSupport v ∪ Ω)ᶜ x) +
        (2 / Real.sqrt (1 - δ)) * vecL2Norm e := by
  have hδ₀ : 0 ≤ δ := hA.delta_nonneg
  set T : Finset J := sparseSupport v ∪ Ω; set vNext : J → ℝ := vecRestrict U b
  have hb_supp : ∀ j ∉ T, b j = 0 := (isRestrictedLeastSquares_iff.mp hb).1
  have hvNext_supp : ∀ j ∉ T, vNext j = 0 := fun j hj ↦ by
    simp only [vNext, vecRestrict_apply, hb_supp j hj, ite_self]
  have hpyth : vecL2NormSq (x - vNext) =
      vecL2NormSq (vecRestrict T x - vNext) + vecL2NormSq (vecRestrict Tᶜ x) := by
    have hsplit := (vecL2NormSq_vecRestrict_add_compl T (x - vNext)).symm
    rw [vecRestrict_sub, vecRestrict_eq_self_of_support_subset hvNext_supp,
      show vecRestrict Tᶜ (x - vNext) = vecRestrict Tᶜ x by
        ext j; by_cases hj : j ∈ T
        · simp only [vecRestrict_apply, Finset.mem_compl, hj, not_true_eq_false, ↓reduceIte]
        · simp only [vecRestrict_apply, Finset.mem_compl, hj, not_false_eq_true, ↓reduceIte,
            Pi.sub_apply, hvNext_supp j hj, sub_zero]] at hsplit
    exact hsplit
  have hxT_sp : IsSparseVec s (vecRestrict T x) := by
    rcases isSparseVec_iff.mp hx with ⟨S, hScard, hxS⟩
    exact ⟨S, hScard, fun j hj ↦ by simp only [vecRestrict_apply, hxS j hj, ite_self]⟩
  have hprune_opt := vecL2Norm_sub_vecRestrict_le_of_isSparseVec hU hxT_sp
  have hT_err : vecL2Norm (vecRestrict T x - vNext) ≤ 2 * vecL2Norm (b - vecRestrict T x) := by
    have htri := vecL2Norm_add_le (vecRestrict T x - b) (b - vNext)
    rw [show (vecRestrict T x - b) + (b - vNext) = vecRestrict T x - vNext by
      ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring,
      vecL2Norm_sub_comm (vecRestrict T x) b] at htri; linarith
  have hcard : (T ∪ sparseSupport (vecRestrict Tᶜ x)).card ≤ 4 * s := by
    have hv_card : (sparseSupport v).card ≤ s := isSparseVec_iff_card_sparseSupport_le.mp hv
    have hΩ_card : Ω.card ≤ 2 * s := (isTopMagnitudeSupport_iff.mp hΩ).1.le.trans (min_le_left _ _)
    have hxTc_card : (sparseSupport (vecRestrict Tᶜ x)).card ≤ s := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans (isSparseVec_iff_card_sparseSupport_le.mp hx)
      refine mem_sparseSupport_iff.mpr fun hx0 ↦ mem_sparseSupport_iff.mp hj ?_
      simp only [vecRestrict_apply, hx0, ite_self]
    have hT_card : T.card ≤ 3 * s := (Finset.card_union_le _ _).trans (by omega)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hls :=
    IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isRestrictedLeastSquares hA hδ hy hcard hb
  set α : ℝ := vecL2Norm (vecRestrict Tᶜ x); set β : ℝ := (2 / Real.sqrt (1 - δ)) * vecL2Norm e
  have hT_bound : vecL2Norm (vecRestrict T x - vNext) ≤
      (2 * δ / Real.sqrt (1 - δ ^ 2)) * α + β := by
    have _h2 : 2 * vecL2Norm (b - vecRestrict T x) ≤
        2 * ((δ / Real.sqrt (1 - δ ^ 2)) * α + (1 / Real.sqrt (1 - δ)) * vecL2Norm e) :=
      mul_le_mul_of_nonneg_left hls (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * ((δ / Real.sqrt (1 - δ ^ 2)) * α + (1 / Real.sqrt (1 - δ)) * vecL2Norm e) =
      (2 * δ / Real.sqrt (1 - δ ^ 2)) * α + β by dsimp only [β]; ring]
  have h1mδ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hα_nn : 0 ≤ α := vecL2Norm_nonneg _
  have hβ_nn : 0 ≤ β :=
    mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecL2Norm_nonneg e)
  have hcoef_le : 2 * δ / Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) := by
    rw [Real.sqrt_div (by positivity : 0 ≤ 1 + 3 * δ ^ 2)]
    exact div_le_div_of_nonneg_right
      ((Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)) (Real.sqrt_nonneg _)
  refine (sq_le_sq₀ (vecL2Norm_nonneg _)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hα_nn) hβ_nn)).mp ?_
  rw [sq_vecL2Norm, hpyth, ← sq_vecL2Norm (vecRestrict T x - vNext),
    ← sq_vecL2Norm (vecRestrict Tᶜ x)]
  have hsq1 := pow_le_pow_left₀ (vecL2Norm_nonneg _) hT_bound 2
  have hsq_id : ((2 * δ / Real.sqrt (1 - δ ^ 2)) * α) ^ 2 + α ^ 2 =
      (Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) * α) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt h1mδ2.le,
      Real.sq_sqrt (div_nonneg (by positivity) h1mδ2.le)]; field_simp [h1mδ2.ne']; ring
  have hcross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hα_nn) hβ_nn
  linarith [show ((2 * δ / Real.sqrt (1 - δ ^ 2)) * α + β) ^ 2 + α ^ 2 =
      (((2 * δ / Real.sqrt (1 - δ ^ 2)) * α) ^ 2 + α ^ 2) +
        2 * ((2 * δ / Real.sqrt (1 - δ ^ 2)) * α * β) + β ^ 2 by ring,
    show (Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) * α + β) ^ 2 =
      (Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) * α) ^ 2 +
        2 * (Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) * α * β) + β ^ 2 by ring]

end IdentificationAndPruning

/-! ### 4. Foucart's $4s$-RIP convergence theorem and compressible signal recovery -/

section FoucartConvergence

/-- Contraction rate $\rho(\delta) = \sqrt{\frac{4\delta^2(1 + 3\delta^2)}{1 - \delta^2}}$ for
CoSaMP under the order-$4s$ Restricted Isometry Property. -/
noncomputable def cosampRho (δ : ℝ) : ℝ := Real.sqrt (4 * δ ^ 2 * (1 + 3 * δ ^ 2) / (1 - δ ^ 2))

/-- Definitional unfolding of `PaperLib.Matrix.cosampRho`. -/
lemma cosampRho_def (δ : ℝ) :
    cosampRho δ = Real.sqrt (4 * δ ^ 2 * (1 + 3 * δ ^ 2) / (1 - δ ^ 2)) := by rfl

/-- The CoSaMP contraction factor $\rho(\delta)$ is nonnegative. -/
lemma cosampRho_nonneg (δ : ℝ) : 0 ≤ cosampRho δ := Real.sqrt_nonneg _

/-- Noise amplification factor
$\tau(\delta) = \sqrt{\frac{2(1 + \delta)(1 + 3\delta^2)}{1 - \delta^2}} +
\frac{2}{\sqrt{1 - \delta}}$ for CoSaMP under the order-$4s$ Restricted Isometry Property. -/
noncomputable def cosampTau (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + δ) * (1 + 3 * δ ^ 2) / (1 - δ ^ 2)) + 2 / Real.sqrt (1 - δ)

/-- Definitional unfolding of `PaperLib.Matrix.cosampTau`. -/
lemma cosampTau_def (δ : ℝ) : cosampTau δ =
    Real.sqrt (2 * (1 + δ) * (1 + 3 * δ ^ 2) / (1 - δ ^ 2)) + 2 / Real.sqrt (1 - δ) := by rfl

/-- The CoSaMP noise amplification factor $\tau(\delta)$ is nonnegative. -/
lemma cosampTau_nonneg (δ : ℝ) : 0 ≤ cosampTau δ :=
  add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Whenever $\delta \ge 0$ and $12\delta^4 + 5\delta^2 < 1$, $\rho(\delta) < 1$. -/
theorem cosampRho_lt_one {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : 12 * δ ^ 4 + 5 * δ ^ 2 < 1) :
    cosampRho δ < 1 := by
  have h1pδ : 0 < 1 + δ := by linarith [hδ₀]
  have h1mδ : 0 < 1 - δ := by nlinarith [sq_nonneg (δ ^ 2)]
  have hden : 0 < 1 - δ ^ 2 := by
    linarith [mul_pos h1mδ h1pδ, show (1 - δ) * (1 + δ) = 1 - δ ^ 2 by ring]
  have hfrac_lt : 4 * δ ^ 2 * (1 + 3 * δ ^ 2) / (1 - δ ^ 2) < 1 := by rw [div_lt_one hden]; linarith
  rw [cosampRho_def]
  exact (Real.sqrt_lt_sqrt (div_nonneg (by positivity) hden.le) hfrac_lt).trans_eq Real.sqrt_one

/-- When $0 \le \delta < 0.22665$, $\rho(\delta) \le 1 / 2$. -/
theorem cosampRho_le_half_of_lt {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 0.22665) :
    cosampRho δ ≤ 1 / 2 := by
  have hδ2 := pow_le_pow_left₀ hδ₀ hδ.le 2; have hδ4 := pow_le_pow_left₀ hδ₀ hδ.le 4
  have hden : 0 < 1 - δ ^ 2 := by linarith [show (0.22665 : ℝ) ^ 2 < 1 by norm_num]
  have hfrac : 4 * δ ^ 2 * (1 + 3 * δ ^ 2) / (1 - δ ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [div_le_iff₀ hden]; linarith [show (48 : ℝ) * 0.22665 ^ 4 + 17 * 0.22665 ^ 2 ≤ 1 by norm_num]
  rw [cosampRho_def]; exact (Real.sqrt_le_sqrt hfrac).trans_eq (Real.sqrt_sq (by norm_num))

/-- When $0 \le \delta < 0.22665$, $\tau(\delta) / (1 - \rho(\delta)) \le 9$. -/
theorem cosampTau_div_one_sub_cosampRho_le_nine_of_lt {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < 0.22665) : cosampTau δ / (1 - cosampRho δ) ≤ 9 := by
  have hρ_le : cosampRho δ ≤ 1 / 2 := cosampRho_le_half_of_lt hδ₀ hδ
  have hδ2 := pow_le_pow_left₀ hδ₀ hδ.le 2
  have hden : 0 < 1 - δ ^ 2 := by linarith [show (0.22665 : ℝ) ^ 2 < 1 by norm_num]
  have hterm1 : Real.sqrt (2 * (1 + δ) * (1 + 3 * δ ^ 2) / (1 - δ ^ 2)) ≤ 2 := by
    have hfrac : 2 * (1 + δ) * (1 + 3 * δ ^ 2) / (1 - δ ^ 2) ≤ 2 ^ 2 := by
      rw [div_le_iff₀ hden]
      have hmul : (1 + δ) * (1 + 3 * δ ^ 2) ≤ 1.22665 * (1 + 3 * (0.22665 : ℝ) ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      linarith [show (2 : ℝ) * (1.22665 * (1 + 3 * 0.22665 ^ 2)) ≤
        4 * (1 - 0.22665 ^ 2) by norm_num]
    exact (Real.sqrt_le_sqrt hfrac).trans_eq (Real.sqrt_sq (by norm_num))
  have hterm2 : 2 / Real.sqrt (1 - δ) ≤ 16 / 7 := by
    have hsqrt_ge : (7 / 8 : ℝ) ≤ Real.sqrt (1 - δ) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)]; linarith
  rw [div_le_iff₀ (by linarith : 0 < 1 - cosampRho δ), cosampTau_def]; linarith

/-- Weakened integer constant $\tau(\delta) / (1 - \rho(\delta)) \le 11$ for
$0 \le \delta < 0.22665$. -/
theorem cosampTau_div_one_sub_cosampRho_le_eleven_of_lt {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < 0.22665) : cosampTau δ / (1 - cosampRho δ) ≤ 11 :=
  (cosampTau_div_one_sub_cosampRho_le_nine_of_lt hδ₀ hδ).trans (by norm_num)

section MatrixBounds
variable {m J : Type*} [Fintype m] [Fintype J] [DecidableEq J]

private lemma vecL2Norm_cosampStep_sub_le {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (4 * s) δ) (hδ : δ < 1)
    {x : J → ℝ} (hx : IsSparseVec s x) {e y : m → ℝ} (hy : y = A *ᵥ x + e)
    {u uNext : J → ℝ} (hu : IsSparseVec s u) (hstep : IsCoSaMPStep A y s u uNext) :
    vecL2Norm (uNext - x) ≤ cosampRho δ * vecL2Norm (u - x) + cosampTau δ * vecL2Norm e := by
  have hδ₀ : 0 ≤ δ := hA.delta_nonneg; have h1mδ2 : 0 < 1 - δ ^ 2 := by nlinarith
  rcases isCoSaMPStep_iff.mp hstep with ⟨Ω, U, b, hΩ, hb, hU, rfl⟩
  have hid :=
    IsRestrictedIsometry.vecL2Norm_vecRestrict_compl_le_of_isTopMagnitudeSupport hA hx hy hu hΩ
  have hpr :=
    IsRestrictedIsometry.vecL2Norm_sub_vecRestrict_le_of_isTopMagnitudeSupport hA hδ hx hy hu hΩ
      hb hU
  rw [vecL2Norm_sub_comm x u] at hid
  have hcomb : vecL2Norm (vecRestrict U b - x) ≤
      Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) *
          (2 * δ * vecL2Norm (u - x) + Real.sqrt (2 * (1 + δ)) * vecL2Norm e) +
        (2 / Real.sqrt (1 - δ)) * vecL2Norm e := by
    rw [vecL2Norm_sub_comm (vecRestrict U b) x]
    exact hpr.trans (add_le_add (mul_le_mul_of_nonneg_left hid (Real.sqrt_nonneg _)) le_rfl)
  have hρ_eq : Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) * (2 * δ) = cosampRho δ := by
    rw [show 2 * δ = Real.sqrt (4 * δ ^ 2) by
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)],
      ← Real.sqrt_mul (div_nonneg (by positivity) h1mδ2.le), cosampRho_def]; congr 1; ring
  have hτ_eq : Real.sqrt ((1 + 3 * δ ^ 2) / (1 - δ ^ 2)) * Real.sqrt (2 * (1 + δ)) +
      2 / Real.sqrt (1 - δ) = cosampTau δ := by
    rw [← Real.sqrt_mul (div_nonneg (by positivity) h1mδ2.le), cosampTau_def]; congr 2; ring
  refine hcomb.trans_eq ?_; rw [← hρ_eq, ← hτ_eq]; ring

/-- **Foucart's $4s$-RIP linear convergence theorem for CoSaMP**: if $A$ has the order-$4s$
Restricted Isometry Property with $12\delta^4 + 5\delta^2 < 1$, $x$ is $s$-sparse, $y = A x + e$,
and $(v^\ell)_{\ell \in \mathbb{N}}$ is a CoSaMP sequence for $(A, y, s)$, then
$\|v^\ell - x\|_2 \le \rho(\delta)^\ell \|x\|_2 + (\tau(\delta) / (1 - \rho(\delta)))\|e\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_cosamp_sub_le
    {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (4 * s) δ)
    (hδ : 12 * δ ^ 4 + 5 * δ ^ 2 < 1) {x : J → ℝ} (hx : IsSparseVec s x)
    {e y : m → ℝ} (hy : y = A *ᵥ x + e) {v : ℕ → J → ℝ} (hv : IsCoSaMPSeq A y s v) (ℓ : ℕ) :
    vecL2Norm (v ℓ - x) ≤
      (cosampRho δ) ^ ℓ * vecL2Norm x + (cosampTau δ / (1 - cosampRho δ)) * vecL2Norm e := by
  have hδ₀ : 0 ≤ δ := hA.delta_nonneg; have hδ_lt : δ < 1 := by nlinarith [sq_nonneg (δ ^ 2)]
  have h1mρ : 0 < 1 - cosampRho δ := sub_pos.mpr (cosampRho_lt_one hδ₀ hδ)
  induction ℓ with
  | zero =>
      rw [(isCoSaMPSeq_iff.mp hv).1, zero_sub, vecL2Norm_neg, pow_zero, one_mul]
      exact le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (cosampTau_nonneg δ) h1mρ.le) (vecL2Norm_nonneg e))
  | succ k ih =>
      have hstep := vecL2Norm_cosampStep_sub_le hA hδ_lt hx hy (hv.isSparseVec k)
        ((isCoSaMPSeq_iff.mp hv).2 k)
      refine (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left ih (cosampRho_nonneg δ))
        le_rfl)).trans_eq ?_
      rw [pow_succ']; field_simp [h1mρ.ne']; ring

/-- Explicit $(1 / 2)^\ell$ CoSaMP convergence bound with noise constant $9$ under
$\delta_{4s} < 0.22665$. -/
theorem IsRestrictedIsometry.vecL2Norm_cosamp_sub_le_nine_of_lt
    {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (4 * s) δ)
    (hδ : δ < 0.22665) {x : J → ℝ} (hx : IsSparseVec s x)
    {e y : m → ℝ} (hy : y = A *ᵥ x + e) {v : ℕ → J → ℝ} (hv : IsCoSaMPSeq A y s v) (ℓ : ℕ) :
    vecL2Norm (v ℓ - x) ≤ (1 / 2 : ℝ) ^ ℓ * vecL2Norm x + 9 * vecL2Norm e := by
  have hδ₀ : 0 ≤ δ := hA.delta_nonneg
  have hpoly : 12 * δ ^ 4 + 5 * δ ^ 2 < 1 := by
    have h2 := pow_le_pow_left₀ hδ₀ hδ.le 2; have h4 := pow_le_pow_left₀ hδ₀ hδ.le 4
    linarith [show (12 : ℝ) * 0.22665 ^ 4 + 5 * 0.22665 ^ 2 < 1 by norm_num]
  refine (IsRestrictedIsometry.vecL2Norm_cosamp_sub_le hA hpoly hx hy hv ℓ).trans (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cosampRho_nonneg δ)
      (cosampRho_le_half_of_lt hδ₀ hδ) ℓ) (vecL2Norm_nonneg x))
    (mul_le_mul_of_nonneg_right (cosampTau_div_one_sub_cosampRho_le_nine_of_lt hδ₀ hδ)
      (vecL2Norm_nonneg e)))

/-- Explicit $(1 / 2)^\ell$ CoSaMP convergence bound with noise constant $11$ under
$\delta_{4s} < 0.22665$. -/
theorem IsRestrictedIsometry.vecL2Norm_cosamp_sub_le_eleven_of_lt
    {A : Matrix m J ℝ} {s : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry (4 * s) δ)
    (hδ : δ < 0.22665) {x : J → ℝ} (hx : IsSparseVec s x)
    {e y : m → ℝ} (hy : y = A *ᵥ x + e) {v : ℕ → J → ℝ} (hv : IsCoSaMPSeq A y s v) (ℓ : ℕ) :
    vecL2Norm (v ℓ - x) ≤ (1 / 2 : ℝ) ^ ℓ * vecL2Norm x + 11 * vecL2Norm e := by
  linarith [IsRestrictedIsometry.vecL2Norm_cosamp_sub_le_nine_of_lt hA hδ hx hy hv ℓ,
    vecL2Norm_nonneg e]

/-- **CoSaMP recovery bound for self-normalized $p$-compressible signals**: if $s \ge 1$, $A$
satisfies the order-$4s$ Restricted Isometry Property with constant $\delta < 0.22665$, $u$ is
self-normalized $p$-compressible ($0 < p < 1$), $y = A u + w$, and $(v^\ell)_{\ell \in \mathbb{N}}$
is a CoSaMP sequence for $(A, y, s)$, then for every $\ell \in \mathbb{N}$,
$\|v^\ell - u\|_2 \le \bigl[\bigl(\frac{13.2}{\sqrt{2/p - 1}} + \frac{11}{1/p - 1}\bigr)
s^{-(2 - p)/(2p)} + (1/2)^\ell\bigr]\|u\|_2 + 11\|w\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_cosamp_sub_compressible_le
    {A : Matrix m J ℝ} {s : ℕ} {δ p : ℝ} (hs : 1 ≤ s) (hA : A.IsRestrictedIsometry (4 * s) δ)
    (hδ : δ < 0.22665) {u : J → ℝ} (hu : IsSelfNormalizedCompressible p u)
    {w y : m → ℝ} (hy : y = A *ᵥ u + w) {v : ℕ → J → ℝ} (hv : IsCoSaMPSeq A y s v) (ℓ : ℕ) :
    vecL2Norm (v ℓ - u) ≤ ((13.2 / Real.sqrt (2 / p - 1) + 11 / (1 / p - 1)) *
      (s : ℝ) ^ (-(2 - p) / (2 * p)) + (1 / 2 : ℝ) ^ ℓ) * vecL2Norm u + 11 * vecL2Norm w := by
  set x : J → ℝ := bestSparseApprox s u; set e : m → ℝ := A *ᵥ (u - x) + w
  have hx_sp : IsSparseVec s x := isSparseVec_bestSparseApprox s u
  have hx_norm : vecL2Norm x ≤ vecL2Norm u := vecL2Norm_bestSparseApprox_le s u
  have hy_x : y = A *ᵥ x + e := by
    rw [hy]; dsimp only [e]; rw [← add_assoc, ← mulVec_add, add_sub_cancel]
  have h9 := IsRestrictedIsometry.vecL2Norm_cosamp_sub_le_nine_of_lt hA hδ hx_sp hy_x hv ℓ
  have htri : vecL2Norm (v ℓ - u) ≤ vecL2Norm (v ℓ - x) + vecL2Norm (u - x) := by
    rw [show v ℓ - u = (v ℓ - x) + (x - u) by ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring]
    exact (vecL2Norm_add_le _ _).trans_eq (by rw [vecL2Norm_sub_comm x u])
  have he_le : vecL2Norm e ≤
      Real.sqrt (1 + δ) * (vecL2Norm (u - x) + (1 / Real.sqrt s) * vecL1Norm (u - x)) +
        vecL2Norm w := (vecL2Norm_add_le _ _).trans
    (add_le_add (IsRestrictedIsometry.vecL2Norm_mulVec_le_add_vecL1Norm_of_four_mul hs hA (u - x))
      le_rfl)
  have h9sqrt : 9 * Real.sqrt (1 + δ) ≤ 10 := by
    have hle := (Real.sqrt_le_sqrt (by linarith : 1 + δ ≤ (10 / 9 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num)); linarith
  have hstep1 : vecL2Norm (v ℓ - u) ≤
      (1 / 2 : ℝ) ^ ℓ * vecL2Norm u + 13.2 * vecL2Norm (u - x) +
        11 * ((1 / Real.sqrt s) * vecL1Norm (u - x)) + 11 * vecL2Norm w := by
    have hl1_nn : 0 ≤ (1 / Real.sqrt s) * vecL1Norm (u - x) :=
      mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (vecL1Norm_nonneg _)
    have hpow_le : (1 / 2 : ℝ) ^ ℓ * vecL2Norm x ≤ (1 / 2 : ℝ) ^ ℓ * vecL2Norm u :=
      mul_le_mul_of_nonneg_left hx_norm (by positivity)
    nlinarith [vecL2Norm_nonneg (u - x), vecL2Norm_nonneg w]
  have hl2_tail := hu.vecL2Norm_sub_bestSparseApprox_le_neg_div hs
  have hl1_tail : (1 / Real.sqrt s) * vecL1Norm (u - x) ≤
      (vecL2Norm u / (1 / p - 1)) * (s : ℝ) ^ (-(2 - p) / (2 * p)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hp_pos : 0 < p := (isSelfNormalizedCompressible_iff.mp hu).pos_p
    refine (mul_le_mul_of_nonneg_left (hu.vecL1Norm_sub_bestSparseApprox_le hs)
      (div_nonneg zero_le_one (Real.sqrt_nonneg s))).trans_eq ?_
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hs_pos.le, mul_left_comm,
      ← Real.rpow_add hs_pos]; congr 1; congr 1; field_simp [hp_pos.ne']; ring
  have hrew : ((13.2 / Real.sqrt (2 / p - 1) + 11 / (1 / p - 1)) *
      (s : ℝ) ^ (-(2 - p) / (2 * p)) + (1 / 2 : ℝ) ^ ℓ) * vecL2Norm u =
    (1 / 2 : ℝ) ^ ℓ * vecL2Norm u +
      13.2 * (vecL2Norm u / Real.sqrt (2 / p - 1) * (s : ℝ) ^ (-(2 - p) / (2 * p))) +
      11 * (vecL2Norm u / (1 / p - 1) * (s : ℝ) ^ (-(2 - p) / (2 * p))) := by ring
  linarith [mul_le_mul_of_nonneg_left hl2_tail (by norm_num : (0 : ℝ) ≤ 13.2),
    mul_le_mul_of_nonneg_left hl1_tail (by norm_num : (0 : ℝ) ≤ 11)]

end MatrixBounds
end FoucartConvergence

/-! ### 5. Benchmark witnesses on `Fin 2` -/

section BenchmarkWitnesses

/-- Positive exact-recovery witness on `Fin 2`: for $A = I_2$, $s = 1$, $x = (3, 0)$, and
noiseless measurements $y = A x$, every CoSaMP sequence recovers $v^\ell = x$ for all $\ell \ge 1$
(in particular `PaperLib.Matrix.cosampSeq`). -/
theorem exists_noiseless_cosamp_exact_recovery_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A = 1 ∧ x = ![3, 0] ∧ A.IsRestrictedIsometry (4 * 1) 0 ∧ IsSparseVec 1 x ∧
        (∀ v : ℕ → Fin 2 → ℝ, IsCoSaMPSeq A (A *ᵥ x) 1 v → ∀ ℓ ≥ 1, v ℓ = x) ∧
        ∀ ℓ ≥ 1, cosampSeq A (A *ᵥ x) 1 ℓ = x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let x : Fin 2 → ℝ := ![3, 0]
  have hA : A.IsRestrictedIsometry (4 * 1) 0 :=
    isOrthonormalCols_one.isRestrictedIsometry (4 * 1) le_rfl
  have hx : IsSparseVec 1 x := ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [x]⟩
  have hall : ∀ v : ℕ → Fin 2 → ℝ, IsCoSaMPSeq A (A *ᵥ x) 1 v → ∀ ℓ ≥ 1, v ℓ = x := by
    intro v hv ℓ hℓ
    have hbound :=
      IsRestrictedIsometry.vecL2Norm_cosamp_sub_le hA (by norm_num) hx (add_zero (A *ᵥ x)).symm hv ℓ
    have hρ0 : cosampRho 0 = 0 := by rw [cosampRho_def]; norm_num
    rw [hρ0, zero_pow (by omega : ℓ ≠ 0), zero_mul, vecL2Norm_zero, mul_zero, zero_add] at hbound
    exact sub_eq_zero.mp (vecL2Norm_eq_zero_iff.mp
      (le_antisymm hbound (vecL2Norm_nonneg (v ℓ - x))))
  exact ⟨A, x, rfl, rfl, hA, hx, hall, fun ℓ hℓ ↦ hall _ (isCoSaMPSeq_cosampSeq A (A *ᵥ x) 1) ℓ hℓ⟩

/-- Negative zero-matrix sharpness witness on `Fin 2`: when $A = 0$ (violating RIP), $s = 1$,
$x = (1, 0)$, and $y = A x = 0$, the canonical trajectory `PaperLib.Matrix.cosampSeq` stays
identically at $0$ and violates the $(1 / 2)^\ell \|x\|_2$ convergence bound for every $\ell \ge 1$.
-/
theorem exists_zero_matrix_cosamp_failure_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A = 0 ∧ x = ![1, 0] ∧ ¬ A.IsRestrictedIsometry (4 * 1) 0.22665 ∧ IsSparseVec 1 x ∧
        (∀ ℓ : ℕ, cosampSeq A (A *ᵥ x) 1 ℓ = 0) ∧
        ∀ ℓ ≥ 1, (1 / 2 : ℝ) ^ ℓ * vecL2Norm x < vecL2Norm (cosampSeq A (A *ᵥ x) 1 ℓ - x) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0; let x : Fin 2 → ℝ := ![1, 0]
  have hx : IsSparseVec 1 x := ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [x]⟩
  have hx_sq : vecL2NormSq x = 1 := by rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num [x]
  have hx_norm : vecL2Norm x = 1 := by rw [vecL2Norm_def, hx_sq, Real.sqrt_one]
  have hnot_rip : ¬ A.IsRestrictedIsometry (4 * 1) 0.22665 := fun hrip ↦ by
    have hlow := hrip.lower_bound (hx.mono (by omega : 1 ≤ 4 * 1))
    rw [show A *ᵥ x = 0 from zero_mulVec x, vecL2NormSq_zero, hx_sq] at hlow; linarith
  have hseq0 : ∀ ℓ : ℕ, cosampSeq A (A *ᵥ x) 1 ℓ = 0 := fun ℓ ↦ by
    cases ℓ with
    | zero => exact cosampSeq_zero A (A *ᵥ x) 1
    | succ k => rw [cosampSeq_succ, cosampStep_def]; dsimp only [A]; simp
  refine ⟨A, x, rfl, rfl, hnot_rip, hx, hseq0, fun ℓ hℓ ↦ ?_⟩
  rw [hseq0 ℓ, zero_sub, vecL2Norm_neg, hx_norm, mul_one]
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hℓ]

end BenchmarkWitnesses

end PaperLib.Matrix
