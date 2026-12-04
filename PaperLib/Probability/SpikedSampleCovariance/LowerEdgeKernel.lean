module

public import PaperLib.Probability.SpikedSampleCovariance.EdgePowerBounds
public import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Lower-Edge Eigenvalue Counting, Difference Kernels, and Marchenko–Pastur Stability

This module develops the deterministic lower-edge spectral counting, Weyl rank-one interlacing,
and Herglotz quadratic stability foundations for the Bai–Yin (1993) smallest eigenvalue theorem at
the lower Marchenko–Pastur spectral edge `(1 - √c)²` (`0 < c < 1`):

1. **Lower eigenvalue counting and Weyl interlacing**:
   `ProbabilityTheory.eigCountLt`, its sorted-eigenvalue and PSD characterizations, low-dimensional
   witnesses, column-space measurability, rank-one Weyl interlacing (`eigCountLt_zeroCol_le_succ`),
   and lower-edge resolvent Frobenius and real-part bounds (`resolvent_bounds_of_eigCountLt`).
2. **Difference-of-Poisson kernel counting and zero-eigenvalue elimination on `[0, a)`**:
   `ProbabilityTheory.card_eigenvalues_close_le_of_stieltjes_err_lower`,
   `ProbabilityTheory.eigCountLt_le_of_grid_stieltjes_err_lower`, and
   `ProbabilityTheory.le_eigenvalues₀_last_of_grid_stieltjes_err_lower`.
3. **Isotropic Marchenko–Pastur lower-strip stability and leave-one-out quadratic master identity**:
   `ProbabilityTheory.marchenkoPastur_lower_strip_bounds`,
   `ProbabilityTheory.norm_sub_marchenkoPastur_of_quad_residual`, and
   `ProbabilityTheory.isotropic_stieltjes_quad_master`.

## Main declarations

- `ProbabilityTheory.eigCountLt`, `ProbabilityTheory.eigCountLt_def`,
  `ProbabilityTheory.eigCountLt_eq_card_eigenvalues₀`,
  `ProbabilityTheory.eigCountLt_of_posSemidef_of_nonpos`,
  `ProbabilityTheory.eigCountLt_one_two`, `ProbabilityTheory.eigCountLt_one_zero`.
- `ProbabilityTheory.measurable_eigCountLt_sampleCovariance_matrixOfCols`,
  `ProbabilityTheory.measurable_eigCountLt_zeroCol_sampleCovariance`,
  `ProbabilityTheory.eigCountLt_zeroCol_le_succ`,
  `ProbabilityTheory.resolvent_bounds_of_eigCountLt`,
  `ProbabilityTheory.card_eigenvalues_close_le_of_stieltjes_err_lower`,
  `ProbabilityTheory.eigCountLt_le_of_grid_stieltjes_err_lower`,
  `ProbabilityTheory.le_eigenvalues₀_last_of_grid_stieltjes_err_lower`.
- `ProbabilityTheory.marchenkoPastur_lower_strip_bounds`,
  `ProbabilityTheory.norm_sub_marchenkoPastur_of_quad_residual`,
  `ProbabilityTheory.isotropic_stieltjes_quad_master`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder NNReal
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Lower-Edge Eigenvalue Counting, Interlacing, and Kernel Elimination -/

section LowerEigenvalueCount

/-- Number of eigenvalues (counted with multiplicity) of a real Hermitian `n × n` matrix strictly
below `a`. -/
def eigCountLt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (a : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i < a)).card

/-- Definitional expansion of `eigCountLt`. -/
theorem eigCountLt_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (a : ℝ) :
    eigCountLt hA a = (Finset.univ.filter (fun i : Fin n ↦ hA.eigenvalues i < a)).card := by
  rfl

/-- Reformulation of `eigCountLt` in terms of the sorted eigenvalue tuple `eigenvalues₀`. -/
theorem eigCountLt_eq_card_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (a : ℝ) :
    eigCountLt hA a =
      (Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) ↦ hA.eigenvalues₀ k < a).card := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [eigCountLt_def]
  refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have heq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      simpa [e] using hA.eigenvalues_apply_equivOfCardEq (e.symm i)
    rwa [← heq]
  · intro k hk
    refine ⟨e k, ?_, e.symm_apply_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [e] using hk

/-- A positive-semidefinite matrix has zero eigenvalues strictly below any nonpositive threshold. -/
@[simp, grind =]
theorem eigCountLt_of_posSemidef_of_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {a : ℝ} (ha : a ≤ 0) :
    eigCountLt hA.isHermitian a = 0 := by
  rw [eigCountLt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact not_lt.mpr (ha.trans (hA.eigenvalues_nonneg i))

/-- Positive witness on `Fin 2`: the `2 × 2` identity matrix has `2` eigenvalues below `2`. -/
theorem eigCountLt_one_two :
    eigCountLt (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)) 2 = 2 := by
  have heig : ∀ i : Fin 2, (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvalues i = 1 := by
    intro i
    have hmul := (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).mulVec_eigenvectorBasis i
    have hne :
        ⇑((Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvectorBasis i) ≠ (0 : Fin 2 → ℝ) :=
      fun h0 ↦ (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero
        i (WithLp.ofLp_injective 2 h0)
    rw [Matrix.one_mulVec] at hmul
    exact (smul_left_injective ℝ hne (by dsimp only; rw [one_smul]; exact hmul)).symm
  rw [eigCountLt_def]
  simp [heig]

/-- Negative/zero witness on `Fin 2`: the `2 × 2` identity matrix has `0` eigenvalues below `0`. -/
theorem eigCountLt_one_zero :
    eigCountLt (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)) 0 = 0 :=
  eigCountLt_of_posSemidef_of_nonpos Matrix.PosSemidef.one le_rfl

/-- Measurability of `Y ↦ (eigCountLt (isHermitian_sampleCovariance (matrixOfCols Y)) a : ℝ)`. -/
theorem measurable_eigCountLt_sampleCovariance_matrixOfCols {p n : ℕ} (a : ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (eigCountLt (Matrix.isHermitian_sampleCovariance (matrixOfCols Y)) a : ℝ)) := by
  have hS_meas :
      Measurable (fun Y : Fin n → Fin p → ℝ ↦ Matrix.sampleCovariance (matrixOfCols Y)) := by
    refine Measurable.of_eval_matrix _ fun i k ↦ ?_
    simp only [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, matrixOfCols_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
      ((measurable_pi_apply i).comp
        (measurable_pi_apply l : Measurable fun Y : Fin n → Fin p → ℝ ↦ Y l)).mul
        ((measurable_pi_apply k).comp
          (measurable_pi_apply l : Measurable fun Y : Fin n → Fin p → ℝ ↦ Y l)))
  let subF : (Fin n → Fin p → ℝ) → {M : Matrix (Fin p) (Fin p) ℝ // M.IsHermitian} :=
    Set.codRestrict (fun Y ↦ Matrix.sampleCovariance (matrixOfCols Y))
      {M | M.IsHermitian} (fun Y ↦ Matrix.isHermitian_sampleCovariance (matrixOfCols Y))
  have hsub_meas : Measurable subF := hS_meas.subtype_mk
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦
      (eigCountLt (Matrix.isHermitian_sampleCovariance (matrixOfCols Y)) a : ℝ)) =
      fun Y ↦ ∑ k : Fin (Fintype.card (Fin p)),
        {M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsHermitian} | M.2.eigenvalues₀ k < a}.indicator
          (fun _ ↦ (1 : ℝ)) (subF Y) := by
    ext Y
    rw [eigCountLt_eq_card_eigenvalues₀]
    change _ = ∑ k : Fin (Fintype.card (Fin p)),
      if (Matrix.isHermitian_sampleCovariance (matrixOfCols Y)).eigenvalues₀ k < a then (1 : ℝ)
      else 0
    simp
  rw [hrew]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hcont : Continuous (fun M : {M : Matrix (Fin p) (Fin p) ℝ // M.IsHermitian} ↦
      M.2.eigenvalues₀ k) := (continuous_apply k).comp Matrix.continuous_eigenvalues₀
  exact (measurable_const.indicator (measurableSet_lt hcont.measurable measurable_const)).comp
    hsub_meas

/-- Measurability of the leave-one-out lower eigenvalue count on column space. -/
theorem measurable_eigCountLt_zeroCol_sampleCovariance {p n : ℕ} (j : Fin n) (a : ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (eigCountLt (Matrix.isHermitian_sampleCovariance
        (matrixOfCols (Function.update Y j 0))) a : ℝ)) := by
  refine (measurable_eigCountLt_sampleCovariance_matrixOfCols a).comp ?_
  rw [measurable_pi_iff]
  intro l
  by_cases hlj : l = j
  · subst hlj; simp [measurable_const]
  · simpa [Function.update_of_ne hlj] using measurable_pi_apply l

/-- **Rank-one Weyl interlacing for lower eigenvalue counts**: zeroing one column of `Y` increases
the number of eigenvalues of `Y * Yᵀ` strictly below `a` by at most `1`. -/
theorem eigCountLt_zeroCol_le_succ {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) (j : Fin n)
    (a : ℝ) (hSj : (zeroCol Y j * (zeroCol Y j)ᵀ).IsHermitian) (hS : (Y * Yᵀ).IsHermitian) :
    eigCountLt hSj a ≤ eigCountLt hS a + 1 := by
  rw [eigCountLt_eq_card_eigenvalues₀ hSj a, eigCountLt_eq_card_eigenvalues₀ hS a]
  by_cases hp1 : Fintype.card (Fin p) ≤ 1
  · calc (Finset.univ.filter fun k : Fin (Fintype.card (Fin p)) ↦ hSj.eigenvalues₀ k < a).card
        ≤ Fintype.card (Fin p) := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
      _ ≤ 1 := hp1
      _ ≤ _ + 1 := Nat.le_add_left 1 _
  push Not at hp1
  set S := Y * Yᵀ
  set Sj := zeroCol Y j * (zeroCol Y j)ᵀ
  set v : Fin p → ℝ := fun i ↦ Y i j
  set R : Matrix (Fin p) (Fin p) ℝ := Matrix.vecMulVec v v
  have hR_psd : R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i k; simp [R, Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (R *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
      simp only [R, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq]
      calc ∑ i : Fin p, x i * ∑ k : Fin p, v i * v k * x k
          = ∑ i : Fin p, (v i * x i) * ∑ k : Fin p, v k * x k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ i : Fin p, v i * x i) * ∑ k : Fin p, v k * x k := (Finset.sum_mul _ _ _).symm
    rw [hq]; exact sq_nonneg _
  have hdecomp : Sj + R = S := by
    ext i k
    simp only [S, Sj, R, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, v]
    have hsum :
        ∑ l : Fin n, zeroCol Y j i l * zeroCol Y j k l =
          ∑ l ∈ Finset.univ.erase j, Y i l * Y k l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [zeroCol_apply_same, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [zeroCol_apply_ne Y _ (Finset.ne_of_mem_erase hl)]
    rw [hsum, add_comm]
    exact Finset.add_sum_erase Finset.univ (fun l : Fin n ↦ Y i l * Y k l) (Finset.mem_univ j)
  have hR_eig1 : hR_psd.isHermitian.eigenvalues₀ ⟨1, hp1⟩ = 0 := by
    have h0_lt : 0 < Fintype.card (Fin p) := Nat.zero_lt_of_lt hp1
    let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
    have htr_R : R.trace = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [R, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, w, Real.norm_eq_abs, sq]
    have htr_eigs :
        R.trace = ∑ k : Fin (Fintype.card (Fin p)), hR_psd.isHermitian.eigenvalues₀ k := by
      rw [hR_psd.isHermitian.trace_eq_sum_eigenvalues]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [e, RCLike.ofReal_real_eq_id]
    have hw_le_eig0 : ‖w‖ ^ 2 ≤ hR_psd.isHermitian.eigenvalues₀ ⟨0, h0_lt⟩ := by
      rw [← hR_psd.isHermitian.nthEigenvalue_of_lt h0_lt, ← hR_psd.l2_opNorm_eq_nthEigenvalue_zero]
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0, zero_pow two_ne_zero]; exact norm_nonneg R
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have hRw : Matrix.toEuclideanLin R w = (‖w‖ ^ 2) • w := by
          ext i
          have hns : ∑ k : Fin p, v k * v k = ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [w, Real.norm_eq_abs, sq]
          change (R *ᵥ v) i = ‖w‖ ^ 2 * v i
          simp only [R, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
          calc ∑ k : Fin p, v i * v k * v k
              = v i * ∑ k : Fin p, v k * v k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ‖w‖ ^ 2 * v i := by rw [hns, mul_comm]
        have hop := Matrix.l2_opNorm_mulVec R w
        change ‖Matrix.toEuclideanLin R w‖ ≤ ‖R‖ * ‖w‖ at hop
        rw [hRw, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hop
        exact le_of_mul_le_mul_right hop hw_pos
    have hpair_le : hR_psd.isHermitian.eigenvalues₀ ⟨0, h0_lt⟩ +
        hR_psd.isHermitian.eigenvalues₀ ⟨1, hp1⟩ ≤
        ∑ k : Fin (Fintype.card (Fin p)), hR_psd.isHermitian.eigenvalues₀ k := by
      have hne01 : (⟨0, h0_lt⟩ : Fin (Fintype.card (Fin p))) ≠ ⟨1, hp1⟩ := by simp
      calc hR_psd.isHermitian.eigenvalues₀ ⟨0, h0_lt⟩ + hR_psd.isHermitian.eigenvalues₀ ⟨1, hp1⟩
          = ∑ k ∈ ({⟨0, h0_lt⟩, ⟨1, hp1⟩} : Finset (Fin (Fintype.card (Fin p)))),
              hR_psd.isHermitian.eigenvalues₀ k := by rw [Finset.sum_pair hne01]
        _ ≤ ∑ k : Fin (Fintype.card (Fin p)), hR_psd.isHermitian.eigenvalues₀ k :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ hR_psd.eigenvalues₀_nonneg k
    have h1_nn : 0 ≤ hR_psd.isHermitian.eigenvalues₀ ⟨1, hp1⟩ :=
      hR_psd.eigenvalues₀_nonneg ⟨1, hp1⟩
    linarith
  have hinterlace (k : ℕ) (hk : k + 1 < Fintype.card (Fin p)) :
      hS.eigenvalues₀ ⟨k + 1, hk⟩ ≤ hSj.eigenvalues₀ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    have hweyl := hSj.eigenvalues₀_add_le hR_psd.isHermitian
      (i := ⟨k, Nat.lt_of_succ_lt hk⟩) (j := ⟨1, hp1⟩) (k := ⟨k + 1, hk⟩) (by simp)
    have hcongr : (hSj.add hR_psd.isHermitian).eigenvalues₀ ⟨k + 1, hk⟩ =
        hS.eigenvalues₀ ⟨k + 1, hk⟩ := by congr 1
    linarith [hR_eig1]
  set F_Sj := Finset.univ.filter fun k : Fin (Fintype.card (Fin p)) ↦ hSj.eigenvalues₀ k < a
  set F_S := Finset.univ.filter fun k : Fin (Fintype.card (Fin p)) ↦ hS.eigenvalues₀ k < a
  let last : Fin (Fintype.card (Fin p)) := ⟨Fintype.card (Fin p) - 1, by omega⟩
  have hcard_erase : (F_Sj.erase last).card ≤ F_S.card := by
    refine Finset.card_le_card_of_injOn
      (fun k ↦ ⟨min (k.val + 1) (Fintype.card (Fin p) - 1), by omega⟩) ?_ ?_
    · intro k hk
      have hne_last : k ≠ last := (Finset.mem_erase.mp hk).1
      have hk_lt : k.val + 1 < Fintype.card (Fin p) := by
        have := k.isLt
        have hval_ne : k.val ≠ Fintype.card (Fin p) - 1 := fun h ↦ hne_last (Fin.ext h)
        omega
      have hk_a : hSj.eigenvalues₀ k < a := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
      have hmin : min (k.val + 1) (Fintype.card (Fin p) - 1) = k.val + 1 :=
        Nat.min_eq_left (by omega)
      have hidx : (⟨min (k.val + 1) (Fintype.card (Fin p) - 1), by omega⟩ :
          Fin (Fintype.card (Fin p))) = ⟨k.val + 1, hk_lt⟩ := Fin.ext hmin
      rw [Finset.mem_coe]
      dsimp only
      rw [hidx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinterlace k.val hk_lt).trans_lt hk_a⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁.val + 1 < Fintype.card (Fin p) := by
        have := k₁.isLt
        have hne : k₁.val ≠ Fintype.card (Fin p) - 1 :=
          fun h ↦ (Finset.mem_erase.mp hk₁).1 (Fin.ext h)
        omega
      have h2 : k₂.val + 1 < Fintype.card (Fin p) := by
        have := k₂.isLt
        have hne : k₂.val ≠ Fintype.card (Fin p) - 1 :=
          fun h ↦ (Finset.mem_erase.mp hk₂).1 (Fin.ext h)
        omega
      simp only [Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
  by_cases hmem : last ∈ F_Sj
  · have := Finset.card_erase_add_one hmem
    omega
  · rw [Finset.erase_eq_of_notMem hmem] at hcard_erase
    omega

/-- Spectral diagonalization of `(A.map Complex.ofReal - z • 1)⁻¹` for real Hermitian `A`. -/
private theorem real_hermitian_resolvent_diag {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ∃ U : Matrix.unitaryGroup (Fin p) ℂ,
      (A.map Complex.ofReal - z • 1)⁻¹ =
        (U : Matrix (Fin p) (Fin p) ℂ) *
          Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) *
          (U : Matrix (Fin p) (Fin p) ℂ)ᴴ := by
  set U_R : Matrix (Fin p) (Fin p) ℝ := (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hUR1 : U_R * U_Rᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    simpa [U_R, Matrix.star_eq_conjTranspose] using this
  have h1UR : U_Rᵀ * U_R = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    simpa [U_R, Matrix.star_eq_conjTranspose] using this
  have hA_spec : A = U_R * Matrix.diagonal hA.eigenvalues * U_Rᵀ := by
    simpa [U_R, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  set Uℂ : Matrix (Fin p) (Fin p) ℂ := U_R.map Complex.ofReal
  have hct : Uℂᴴ = U_Rᵀ.map Complex.ofReal := by
    ext i k; simp [Uℂ, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hmul_map {l m r : ℕ} (M₁ : Matrix (Fin l) (Fin m) ℝ) (M₂ : Matrix (Fin m) (Fin r) ℝ) :
      (M₁ * M₂).map Complex.ofReal = M₁.map Complex.ofReal * M₂.map Complex.ofReal := by
    ext i k; simp [Matrix.mul_apply]
  have hUℂ_mem : Uℂ ∈ Matrix.unitaryGroup (Fin p) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct,
      show Uℂ = U_R.map Complex.ofReal from rfl, ← hmul_map, hUR1,
      Matrix.map_one Complex.ofReal (by simp) (by simp)]
  have hUℂ1 : Uℂ * Uℂᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUℂ_mem
  have h1Uℂ : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hUℂ_mem
  have hAC : A.map Complex.ofReal - z • 1 =
      Uℂ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) - z) * Uℂᴴ := by
    have hAm : A.map Complex.ofReal =
        Uℂ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uℂᴴ := by
      conv_lhs => rw [hA_spec]
      rw [hmul_map, hmul_map, hct]; congr 2
      ext i k; by_cases hik : i = k <;> simp [hik]
    rw [hAm]
    calc Uℂ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uℂᴴ - z • 1
        = Uℂ * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) - z • 1) * Uℂᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hUℂ1]
      _ = Uℂ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) - z) * Uℂᴴ := by
          congr 2; ext i k; by_cases hik : i = k <;> simp [hik]
  have hne (i : Fin p) : (hA.eigenvalues i : ℂ) - z ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  refine ⟨⟨Uℂ, hUℂ_mem⟩, Matrix.inv_eq_right_inv ?_⟩
  rw [hAC]
  calc Uℂ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) - z) * Uℂᴴ *
          (Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ)
      = Uℂ * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) - z) * (Uℂᴴ * Uℂ) *
          Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹)) * Uℂᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Uℂ * 1 * Uℂᴴ := by
        rw [h1Uℂ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i k; by_cases hik : i = k
        · subst hik; simp [mul_inv_cancel₀ (hne i)]
        · simp [hik]
    _ = 1 := by rw [Matrix.mul_one, hUℂ1]

/-- Unified lower-edge Frobenius, real-part, and trace bounds for `(Aℂ - z • 1)⁻¹` in terms of
`eigCountLt hA a` when `z.re ≤ a - δ` (`δ > 0`, `z.im > 0`). -/
theorem resolvent_bounds_of_eigCountLt {p n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) {a δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : 0 < z.im) (hre : z.re ≤ a - δ) :
    let R := (A.map Complex.ofReal - z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹
    Matrix.frobeniusSqC R ≤ (p : ℝ) / δ ^ 2 + (eigCountLt hA a : ℝ) / z.im ^ 2 ∧
      Matrix.frobeniusSqC (R * R) ≤ (p : ℝ) / δ ^ 4 + (eigCountLt hA a : ℝ) / z.im ^ 4 ∧
      1 - (eigCountLt hA a : ℝ) / ((n : ℝ) * z.im) ≤ (1 + ((n : ℂ)⁻¹) * R.trace).re ∧
      ‖((n : ℂ)⁻¹) * R.trace‖ ≤
        (p : ℝ) / ((n : ℝ) * δ) + (eigCountLt hA a : ℝ) / ((n : ℝ) * z.im) := by
  intro R
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨U, hR⟩ := real_hermitian_resolvent_diag hA hz
  set Uℂ : Matrix (Fin p) (Fin p) ℂ := U.1
  have hU2 : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hpow_sum (m : ℕ) :
      ∑ i : Fin p, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m ≤
        (p : ℝ) / δ ^ m + (eigCountLt hA a : ℝ) / z.im ^ m := by
    set S_lt := Finset.univ.filter fun i : Fin p ↦ hA.eigenvalues i < a
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p ↦ hA.eigenvalues i < a)]
    have h1 : ∑ i ∈ S_lt, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m ≤ (S_lt.card : ℝ) / z.im ^ m := by
      calc ∑ i ∈ S_lt, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m
          ≤ ∑ _ ∈ S_lt, (1 / z.im ^ m) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_inv, inv_pow, one_div]
            refine inv_anti₀ (pow_pos hz m) (pow_le_pow_left₀ hz.le ?_ m)
            have := Complex.abs_im_le_norm ((hA.eigenvalues i : ℂ) - z)
            simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at this
            exact this
        _ = (S_lt.card : ℝ) / z.im ^ m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬hA.eigenvalues i < a),
        ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m ≤ (p : ℝ) / δ ^ m := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬hA.eigenvalues i < a),
              ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ m
          ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin p ↦ ¬hA.eigenvalues i < a), (1 / δ ^ m) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hge : a ≤ hA.eigenvalues i := not_lt.mp (Finset.mem_filter.mp hi).2
              rw [norm_inv, inv_pow, one_div]
              refine inv_anti₀ (pow_pos hδ m) (pow_le_pow_left₀ hδ.le ?_ m)
              have := Complex.abs_re_le_norm ((hA.eigenvalues i : ℂ) - z)
              simp only [Complex.sub_re, Complex.ofReal_re] at this
              rw [abs_of_pos (by linarith)] at this; linarith
        _ ≤ (p : ℝ) / δ ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin p)
    rw [eigCountLt_def]; linarith
  have hf1 : Matrix.frobeniusSqC R ≤ (p : ℝ) / δ ^ 2 + (eigCountLt hA a : ℝ) / z.im ^ 2 := by
    dsimp only [R]; rw [hR, frobeniusSqC_unitary_conj U, Matrix.frobeniusSqC_def]
    have hd : ∑ i : Fin p, ∑ j : Fin p,
        ‖Matrix.diagonal (fun k ↦ ((hA.eigenvalues k : ℂ) - z)⁻¹) i j‖ ^ 2 =
        ∑ i : Fin p, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    rw [hd]; exact hpow_sum 2
  have hf2 : Matrix.frobeniusSqC (R * R) ≤ (p : ℝ) / δ ^ 4 + (eigCountLt hA a : ℝ) / z.im ^ 4 := by
    have hR2 : R * R = Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹ ^ 2) * Uℂᴴ := by
      dsimp only [R]; rw [hR]
      calc Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ *
              (Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ)
          = Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) *
              (Uℂᴴ * Uℂ) * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ := by
              simp only [Matrix.mul_assoc]
        _ = Uℂ * Matrix.diagonal (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹ ^ 2) * Uℂᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.mul_assoc Uℂ, Matrix.diagonal_mul_diagonal]
              simp_rw [sq]
    rw [hR2, frobeniusSqC_unitary_conj U, Matrix.frobeniusSqC_def]
    have hd : ∑ i : Fin p, ∑ j : Fin p,
        ‖Matrix.diagonal (fun k ↦ ((hA.eigenvalues k : ℂ) - z)⁻¹ ^ 2) i j‖ ^ 2 =
        ∑ i : Fin p, ‖((hA.eigenvalues i : ℂ) - z)⁻¹‖ ^ 4 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [norm_pow]; ring
    rw [hd]; exact hpow_sum 4
  have htr_R : R.trace = ∑ i : Fin p, ((hA.eigenvalues i : ℂ) - z)⁻¹ := by
    dsimp only [R]
    rw [hR, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.trace_diagonal]
  have hre_lb : 1 - (eigCountLt hA a : ℝ) / ((n : ℝ) * z.im) ≤ (1 + ((n : ℂ)⁻¹) * R.trace).re := by
    have hn_cast : ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [htr_R, hn_cast, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.re_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p ↦ hA.eigenvalues i < a)]
    set S_lt := Finset.univ.filter fun i : Fin p ↦ hA.eigenvalues i < a
    have hge_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬hA.eigenvalues i < a),
        (((hA.eigenvalues i : ℂ) - z)⁻¹).re := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hge : a ≤ hA.eigenvalues i := not_lt.mp (Finset.mem_filter.mp hi).2
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
        (Complex.normSq_nonneg _)
    have hlt_lb : -(S_lt.card : ℝ) / z.im ≤
        ∑ i ∈ S_lt, (((hA.eigenvalues i : ℂ) - z)⁻¹).re := by
      calc -(S_lt.card : ℝ) / z.im
          = ∑ _ ∈ S_lt, (-(z.im)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ S_lt, (((hA.eigenvalues i : ℂ) - z)⁻¹).re := Finset.sum_le_sum fun i _ ↦ by
            have h1 : |(((hA.eigenvalues i : ℂ) - z)⁻¹).re| ≤ (z.im)⁻¹ := by
              refine (Complex.abs_re_le_norm _).trans ?_
              rw [norm_inv]
              refine inv_anti₀ hz ?_
              have := Complex.abs_im_le_norm ((hA.eigenvalues i : ℂ) - z)
              simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg,
                abs_of_pos hz] at this
              exact this
            linarith [(abs_le.mp h1).1]
    have hsum_lb : -(eigCountLt hA a : ℝ) / z.im ≤
        ∑ i ∈ S_lt, (((hA.eigenvalues i : ℂ) - z)⁻¹).re +
          ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬hA.eigenvalues i < a),
            (((hA.eigenvalues i : ℂ) - z)⁻¹).re := by
      have hcard_eq : eigCountLt hA a = S_lt.card := rfl
      rw [hcard_eq]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * (-(eigCountLt hA a : ℝ) / z.im) =
        -((eigCountLt hA a : ℝ) / ((n : ℝ) * z.im)) := by ring
    rw [hrew] at hmul
    linarith
  have htr_norm : ‖((n : ℂ)⁻¹) * R.trace‖ ≤
      (p : ℝ) / ((n : ℝ) * δ) + (eigCountLt hA a : ℝ) / ((n : ℝ) * z.im) := by
    rw [htr_R, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := (norm_sum_le Finset.univ (fun i : Fin p ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹)).trans
      (by simpa only [pow_one] using hpow_sum 1)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin p, ((hA.eigenvalues i : ℂ) - z)⁻¹‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) / δ + (eigCountLt hA a : ℝ) / z.im) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (p : ℝ) / ((n : ℝ) * δ) + (eigCountLt hA a : ℝ) / ((n : ℝ) * z.im) := by ring
  exact ⟨hf1, hf2, hre_lb, htr_norm⟩

/-- **Lower-edge eigenvalue counting bound via the order-`m` difference-of-Poisson kernel**:
if `ν` is a probability measure supported on `[a₀, ∞)` (`∀ᵐ s ∂ν, a₀ ≤ s`), `u ≤ a₀ - δ` (`δ > 0`),
and the Stieltjes transform of `A.spectralMeasure hA` is within `err` of `resolventTransform ν` at
`z_j = u + i √(j + 1) v` (`0 ≤ j ≤ m`), then at most
`(m + 1)(m + 2) * p * v * (2^m * err + m! * v^(2m + 1) / δ^(2m + 2))` eigenvalues of `A` lie within
distance `v` of `u`. -/
theorem card_eigenvalues_close_le_of_stieltjes_err_lower {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {a₀ u v δ err : ℝ} (m : ℕ) (hv : 0 < v) (hδ : 0 < δ)
    (hν_supp : ∀ᵐ s ∂ν, a₀ ≤ s) (hu : u ≤ a₀ - δ)
    (herr : ∀ j ∈ Finset.range (m + 1),
      ‖resolventTransform (A.spectralMeasure hA : Measure ℝ)
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
        resolventTransform ν
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤ err) :
    ((Finset.univ.filter (fun i : Fin p ↦ |hA.eigenvalues i - u| ≤ v)).card : ℝ) ≤
      ((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v *
        ((2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  set S := Finset.univ.filter fun i : Fin p ↦ |hA.eigenvalues i - u| ≤ v
  have hLHS_ge :
      (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (p : ℝ)) ≤
        ∫ s, diffKernel m u v s ∂(A.spectralMeasure hA : Measure ℝ) := by
    rw [Matrix.integral_spectralMeasure A hA, Fintype.card_fin, smul_eq_mul]
    have hsum_ge :
        (S.card : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ ≤
          ∑ i : Fin p, diffKernel m u v (hA.eigenvalues i) := by
      calc (S.card : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹
          = ∑ _i ∈ S, (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, diffKernel m u v (hA.eigenvalues i) :=
            Finset.sum_le_sum fun i hi ↦
              diffKernel_ge_of_abs_sub_le m hv (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin p, diffKernel m u v (hA.eigenvalues i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ (diffKernel_pos m u hv _).le
    calc (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (p : ℝ))
        = (p : ℝ)⁻¹ * ((S.card : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹) := by ring
      _ ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, diffKernel m u v (hA.eigenvalues i) :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hp_pos.le)
  have hν_le :
      ∫ s, diffKernel m u v s ∂ν ≤
        (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2) := by
    have hprod_cont : Continuous fun s : ℝ ↦
        ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
      induction m + 1 with
      | zero => simpa using continuous_const
      | succ k ihk =>
        simp_rw [Finset.prod_range_succ]
        exact ihk.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    have hcont : Continuous (diffKernel m u v) := by
      rw [funext fun s ↦ diffKernel_eq_factorial_div_prod m u hv s]
      exact continuous_const.div hprod_cont fun s ↦
        (Finset.prod_pos fun j _ ↦ by positivity).ne'
    have htop_bd (s : ℝ) : diffKernel m u v s ≤
        (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / (v ^ 2) ^ (m + 1) := by
      rw [diffKernel_eq_factorial_div_prod m u hv s]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (v ^ 2) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), v ^ 2 := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
            gcongr with j _
            have hnn : (0 : ℝ) ≤ (s - u) ^ 2 + (j : ℝ) * v ^ 2 := by positivity
            linarith
    have hint : Integrable (diffKernel m u v) ν :=
      Integrable.of_bound hcont.aestronglyMeasurable
        ((Nat.factorial m : ℝ) * v ^ (2 * m + 1) / (v ^ 2) ^ (m + 1))
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (diffKernel_pos m u hv s).le]; exact htop_bd s)
    refine (integral_mono_ae hint
      (integrable_const ((Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2)))
      (hν_supp.mono fun s hs ↦ ?_)).trans_eq (by simp)
    exact diffKernel_le_of_le_abs_sub m hv hδ (by linarith [le_abs_self (s - u)])
  have hdiff_le :
      ∫ s, diffKernel m u v s ∂(A.spectralMeasure hA : Measure ℝ) -
        ∫ s, diffKernel m u v s ∂ν ≤ (2 : ℝ) ^ m * err := by
    rw [integral_diffKernel_eq_sum_im _ m u hv, integral_diffKernel_eq_sum_im _ m u hv,
      ← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range (m + 1),
            (diffKernelWeight m j *
              (resolventTransform (A.spectralMeasure hA : Measure ℝ)
                ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)).im -
            diffKernelWeight m j *
              (resolventTransform ν
                ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)).im)
        ≤ ∑ j ∈ Finset.range (m + 1), |diffKernelWeight m j| * err := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [← mul_sub, ← Complex.sub_im]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((Complex.abs_im_le_norm _).trans (herr j hj)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (m + 1), |diffKernelWeight m j|) * err :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ m * err := by
          have herr_nn : 0 ≤ err := (norm_nonneg _).trans (herr 0 (by simp))
          exact mul_le_mul_of_nonneg_right (sum_abs_diffKernelWeight_le m) herr_nn
  have hcomb : (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (p : ℝ)) ≤
      (2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (show (0 : ℝ) ≤ ((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v by positivity)
  have hfac_ne : ((m + 1 : ℝ) * (m + 2 : ℝ)) * v ≠ 0 := by positivity
  have hscale :
      (((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v) *
          ((((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (p : ℝ))) =
        (S.card : ℝ) := by
    field_simp [hp_pos.ne', hfac_ne]
  rwa [hscale] at hmul

/-- **Grid lower-eigenvalue count bound on `[0, a)`**: if `A` is real PSD and `[0, a)` is covered by
`M` grid intervals `[a - 2(l + 1)v, a - 2lv]` (`a ≤ 2 M v`), then `eigCountLt hA.isHermitian a` is
bounded by `M` times the per-interval `card_eigenvalues_close_le_of_stieltjes_err_lower` bound. -/
theorem eigCountLt_le_of_grid_stieltjes_err_lower {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a₀ a δ v err : ℝ} (m M : ℕ)
    (hν_supp : ∀ᵐ s ∂ν, a₀ ≤ s) (hδ : 0 < δ) (hv : 0 < v) (ha_pos : 0 < a) (ha : a ≤ a₀ - δ)
    (hcover : a ≤ 2 * (M : ℝ) * v)
    (herr : ∀ l ∈ Finset.range M, ∀ j ∈ Finset.range (m + 1),
      let u := a - (2 * (l : ℝ) + 1) * v
      ‖resolventTransform (A.spectralMeasure hA.isHermitian : Measure ℝ)
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
        resolventTransform ν
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤ err) :
    (eigCountLt hA.isHermitian a : ℝ) ≤
      (M : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v *
        ((2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2))) := by
  set u : ℕ → ℝ := fun l ↦ a - (2 * (l : ℝ) + 1) * v
  have hsub : Finset.univ.filter (fun i : Fin p ↦ hA.isHermitian.eigenvalues i < a) ⊆
      (Finset.range M).biUnion (fun l ↦
        Finset.univ.filter (fun i : Fin p ↦ |hA.isHermitian.eigenvalues i - u l| ≤ v)) := by
    intro i hi
    have hlt_a : hA.isHermitian.eigenvalues i < a := (Finset.mem_filter.mp hi).2
    have hnn_i : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    have hM_pos : 0 < M := by
      by_contra h0; have hM0 : M = 0 := by omega
      subst hM0; simp at hcover; linarith
    set q : ℝ := (a - hA.isHermitian.eigenvalues i) / (2 * v)
    have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
    have hq_le : q ≤ (M : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    set l : ℕ := min (M - 1) (Nat.floor q)
    have hl_lt : l < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, abs_le.mpr ?_⟩⟩
    have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_pos.le
    have hq_lt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
    by_cases hcase : Nat.floor q ≤ M - 1
    · have hl_eq : l = Nat.floor q := min_eq_right hcase
      have hlo : (l : ℝ) * (2 * v) ≤ a - hA.isHermitian.eigenvalues i := by
        rw [hl_eq]; exact (le_div_iff₀ (by positivity)).mp hfl_le
      have hhi : a - hA.isHermitian.eigenvalues i ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq]; exact ((div_lt_iff₀ (by positivity)).mp hq_lt).le
      dsimp only [u]; constructor <;> linarith
    · have hM1_le : M - 1 ≤ Nat.floor q := by omega
      have hl_eq : l = M - 1 := min_eq_left hM1_le
      have hM_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM_pos, Nat.cast_one]
      have hlo : (l : ℝ) * (2 * v) ≤ a - hA.isHermitian.eigenvalues i := by
        rw [hl_eq]
        exact (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr hM1_le).trans hfl_le)
      have hhi : a - hA.isHermitian.eigenvalues i ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq, hM_cast]; linarith
      dsimp only [u]; constructor <;> linarith
  have hcard : eigCountLt hA.isHermitian a ≤
      ∑ l ∈ Finset.range M,
        (Finset.univ.filter fun i : Fin p ↦ |hA.isHermitian.eigenvalues i - u l| ≤ v).card := by
    rw [eigCountLt_def]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (eigCountLt hA.isHermitian a : ℝ)
      ≤ ∑ l ∈ Finset.range M,
          ((Finset.univ.filter fun i : Fin p ↦
            |hA.isHermitian.eigenvalues i - u l| ≤ v).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _l ∈ Finset.range M,
          (((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v *
            ((2 : ℝ) ^ m * err +
              (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2))) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hu_le : u l ≤ a₀ - δ := by
          dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
        exact card_eigenvalues_close_le_of_stieltjes_err_lower hA.isHermitian m hv hδ hν_supp hu_le
          (herr l hl)
    _ = (M : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v *
          ((2 : ℝ) ^ m * err +
            (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Lower-edge zero-eigenvalue elimination**: if the per-interval count bound in
`card_eigenvalues_close_le_of_stieltjes_err_lower` is strictly less than `1` at every grid center
covering `[0, a)`, then the smallest eigenvalue `hA.isHermitian.nthEigenvalue (p - 1)` is `≥ a`. -/
theorem le_eigenvalues₀_last_of_grid_stieltjes_err_lower {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a₀ a δ v err : ℝ} (m M : ℕ)
    (hν_supp : ∀ᵐ s ∂ν, a₀ ≤ s) (hδ : 0 < δ) (hv : 0 < v) (ha_pos : 0 < a) (ha : a ≤ a₀ - δ)
    (hcover : a ≤ 2 * (M : ℝ) * v)
    (herr : ∀ l ∈ Finset.range M, ∀ j ∈ Finset.range (m + 1),
      let u := a - (2 * (l : ℝ) + 1) * v
      ‖resolventTransform (A.spectralMeasure hA.isHermitian : Measure ℝ)
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
        resolventTransform ν
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤ err)
    (hsmall : ((m + 1 : ℝ) * (m + 2 : ℝ)) * (p : ℝ) * v *
        ((2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2)) < 1) :
    a ≤ hA.isHermitian.nthEigenvalue (p - 1) := by
  set u : ℕ → ℝ := fun l ↦ a - (2 * (l : ℝ) + 1) * v
  have hzero (l : ℕ) (hl : l ∈ Finset.range M) :
      (Finset.univ.filter fun i : Fin p ↦
        |hA.isHermitian.eigenvalues i - u l| ≤ v).card = 0 := by
    have hu_le : u l ≤ a₀ - δ := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have hlt : ((Finset.univ.filter fun i : Fin p ↦
        |hA.isHermitian.eigenvalues i - u l| ≤ v).card : ℝ) < 1 :=
      (card_eigenvalues_close_le_of_stieltjes_err_lower hA.isHermitian m hv hδ hν_supp hu_le
        (herr l hl)).trans_lt hsmall
    have hnat : (Finset.univ.filter fun i : Fin p ↦
        |hA.isHermitian.eigenvalues i - u l| ≤ v).card < 1 := by exact_mod_cast hlt
    omega
  by_contra hlt_a
  push Not at hlt_a
  have hp_pos : 0 < p := Fin.pos_iff_nonempty.mpr ‹_›
  have hp_lt : p - 1 < Fintype.card (Fin p) := by simp; omega
  rw [hA.isHermitian.nthEigenvalue_of_lt hp_lt] at hlt_a
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  set i_min : Fin p := e ⟨p - 1, hp_lt⟩
  have hi_min : hA.isHermitian.eigenvalues i_min < a := by
    have heq : hA.isHermitian.eigenvalues i_min = hA.isHermitian.eigenvalues₀ ⟨p - 1, hp_lt⟩ :=
      hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨p - 1, hp_lt⟩
    rwa [heq]
  have hnn_min : 0 ≤ hA.isHermitian.eigenvalues i_min := hA.eigenvalues_nonneg i_min
  have hM_pos : 0 < M := by
    by_contra h0; have hM0 : M = 0 := by omega
    subst hM0; simp at hcover; linarith
  set q : ℝ := (a - hA.isHermitian.eigenvalues i_min) / (2 * v)
  have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
  have hq_le : q ≤ (M : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  set l : ℕ := min (M - 1) (Nat.floor q)
  have hl_lt : l < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
  have hmem : i_min ∈ Finset.univ.filter fun i : Fin p ↦
      |hA.isHermitian.eigenvalues i - u l| ≤ v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i_min, abs_le.mpr ?_⟩
    have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_pos.le
    have hq_lt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
    by_cases hcase : Nat.floor q ≤ M - 1
    · have hl_eq : l = Nat.floor q := min_eq_right hcase
      have hlo : (l : ℝ) * (2 * v) ≤ a - hA.isHermitian.eigenvalues i_min := by
        rw [hl_eq]; exact (le_div_iff₀ (by positivity)).mp hfl_le
      have hhi : a - hA.isHermitian.eigenvalues i_min ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq]; exact ((div_lt_iff₀ (by positivity)).mp hq_lt).le
      dsimp only [u]; constructor <;> linarith
    · have hM1_le : M - 1 ≤ Nat.floor q := by omega
      have hl_eq : l = M - 1 := min_eq_left hM1_le
      have hM_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM_pos, Nat.cast_one]
      have hlo : (l : ℝ) * (2 * v) ≤ a - hA.isHermitian.eigenvalues i_min := by
        rw [hl_eq]
        exact (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr hM1_le).trans hfl_le)
      have hhi : a - hA.isHermitian.eigenvalues i_min ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq, hM_cast]; linarith
      dsimp only [u]; constructor <;> linarith
  have hpos := Finset.card_pos.mpr ⟨i_min, hmem⟩
  have hz := hzero l (Finset.mem_range.mpr hl_lt)
  omega

end LowerEigenvalueCount

/-! ### Section 2: Isotropic Marchenko–Pastur Quadratic Stability and Master Equation -/

section IsotropicLowerStability

/-- Quantitative bounds on `m₀ = resolventTransform (marchenkoPastur y) z` on the lower-edge strip
`-1 ≤ z.re ≤ (1 - √y)² - δ₀`, `0 < z.im ≤ 4` for `0 ≤ y < 1` (`0 < δ₀`):
1. `‖m₀‖ ≤ δ₀⁻¹`,
2. `δ₀ ≤ ‖2 * (y : ℂ) * z * m₀ + (z + y - 1)‖`,
3. `(z.im / 64) * δ₀ ^ 2 ≤ (-m₀⁻¹).im`. -/
theorem marchenkoPastur_lower_strip_bounds {y : ℝ≥0} (hy_lt1 : y < 1) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) {z : ℂ} (hre_lo : -1 ≤ z.re) (hre_hi : z.re ≤ (1 - Real.sqrt y) ^ 2 - δ₀)
    (him_pos : 0 < z.im) (him_hi : z.im ≤ 4) :
    let m₀ := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
    ‖m₀‖ ≤ δ₀⁻¹ ∧
      δ₀ ≤ ‖2 * (y : ℂ) * z * m₀ + (z + (y : ℂ) - 1)‖ ∧
      (z.im / 64) * δ₀ ^ 2 ≤ (-m₀⁻¹).im := by
  intro m₀
  have hy_le1 : y ≤ 1 := hy_lt1.le
  have hy_nn : (0 : ℝ) ≤ y := y.coe_nonneg
  have hsupp_eq := TauCeti.Probability.support_marchenkoPastur_of_le_one hy_le1
  have hae_Icc : ∀ᵐ x ∂TauCeti.Probability.marchenkoPastur y,
      x ∈ Icc ((1 - Real.sqrt y) ^ 2) ((1 + Real.sqrt y) ^ 2) := by
    rw [← hsupp_eq]; exact Measure.support_mem_ae
  have hint_res : Integrable (resolvent (R := ℝ) z) (TauCeti.Probability.marchenkoPastur y) :=
    integrable_resolvent_of_im_ne_zero him_pos.ne'
  have hm₀_norm : ‖m₀‖ ≤ δ₀⁻¹ := by
    dsimp only [m₀]
    rw [resolventTransform_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hint_res.norm (integrable_const δ₀⁻¹) ?_).trans_eq
      (by simp [probReal_univ])
    filter_upwards [hae_Icc] with x hx
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv]
    refine inv_anti₀ hδ₀ ?_
    have hre_x : δ₀ ≤ ((x : ℂ) - z).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hx.1]
    exact hre_x.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hJ_lb : δ₀ ≤ ‖2 * (y : ℂ) * z * m₀ + (z + (y : ℂ) - 1)‖ := by
    have hquad := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
      (y := y) (z := z) (fun ⟨x, _, hxz⟩ ↦ him_pos.ne' (by rw [← hxz]; simp))
    change (y : ℂ) * z * (m₀ * m₀) + (z + (y : ℂ) - 1) * m₀ + 1 = 0 at hquad
    have hsq_id : (2 * (y : ℂ) * z * m₀ + (z + (y : ℂ) - 1)) ^ 2 =
        (z - (((1 - Real.sqrt y) ^ 2 : ℝ) : ℂ)) *
          (z - (((1 + Real.sqrt y) ^ 2 : ℝ) : ℂ)) := by
      have h1 : (2 * (y : ℂ) * z * m₀ + (z + (y : ℂ) - 1)) ^ 2 =
          (z + (y : ℂ) - 1) ^ 2 - 4 * (y : ℂ) * z := by
        linear_combination 4 * (y : ℂ) * z * hquad
      have hs : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by exact_mod_cast Real.sq_sqrt hy_nn
      have h2 : (z - (1 - (Real.sqrt y : ℂ)) ^ 2) * (z - (1 + (Real.sqrt y : ℂ)) ^ 2) =
          (z + (Real.sqrt y : ℂ) ^ 2 - 1) ^ 2 - 4 * (Real.sqrt y : ℂ) ^ 2 * z := by ring
      push_cast
      rw [h1, h2, hs]
    have hge1 : δ₀ ≤ ‖z - (((1 - Real.sqrt y) ^ 2 : ℝ) : ℂ)‖ := by
      have hre1 : δ₀ ≤ -((z - (((1 - Real.sqrt y) ^ 2 : ℝ) : ℂ)).re) := by
        simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      exact hre1.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have hge2 : δ₀ ≤ ‖z - (((1 + Real.sqrt y) ^ 2 : ℝ) : ℂ)‖ := by
      have hle_ed : (1 - Real.sqrt y) ^ 2 ≤ (1 + Real.sqrt y) ^ 2 := by
        nlinarith [Real.sqrt_nonneg y]
      have hre2 : δ₀ ≤ -((z - (((1 + Real.sqrt y) ^ 2 : ℝ) : ℂ)).re) := by
        simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      exact hre2.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have hsq_norm : δ₀ ^ 2 ≤ ‖2 * (y : ℂ) * z * m₀ + (z + (y : ℂ) - 1)‖ ^ 2 := by
      rw [← norm_pow, hsq_id, norm_mul, sq]
      exact mul_le_mul hge1 hge2 hδ₀.le (hδ₀.trans_le hge1).le
    exact le_of_sq_le_sq hsq_norm (norm_nonneg _)
  have him_lb : (z.im / 64) * δ₀ ^ 2 ≤ (-m₀⁻¹).im := by
    have hm₀_im_lb : z.im / 64 ≤ m₀.im := by
      dsimp only [m₀]
      rw [resolventTransform_apply]
      have hswap : (∫ x : ℝ, resolvent (R := ℝ) z x ∂TauCeti.Probability.marchenkoPastur y).im =
          ∫ x : ℝ, (resolvent (R := ℝ) z x).im ∂TauCeti.Probability.marchenkoPastur y := by
        simpa using (Complex.imCLM.integral_comp_comm hint_res).symm
      rw [hswap]
      have hle : ∫ _ : ℝ, z.im / 64 ∂TauCeti.Probability.marchenkoPastur y ≤
          ∫ x : ℝ, (resolvent (R := ℝ) z x).im ∂TauCeti.Probability.marchenkoPastur y := by
        refine integral_mono_ae (integrable_const _) hint_res.im ?_
        filter_upwards [hae_Icc] with x hx
        have him_eq : (resolvent (R := ℝ) z x).im = z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
          rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, Complex.inv_im]
          simp [Complex.normSq_apply, ← sq]
        rw [him_eq]
        have hy1 : (y : ℝ) ≤ 1 := by exact_mod_cast hy_le1
        have hsqrt_le1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy1
        have hx_hi : x ≤ 4 := by
          have : (1 + Real.sqrt y) ^ 2 ≤ (1 + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          linarith [hx.2]
        have hx_lo : 0 ≤ x := (sq_nonneg _).trans hx.1
        have hdiff_abs : |x - z.re| ≤ 5 := by
          rw [abs_le]; constructor
          · linarith [hx.1, hre_hi, hδ₀]
          · linarith
        have hden_le : (x - z.re) ^ 2 + z.im ^ 2 ≤ 64 := by
          have h1 : (x - z.re) ^ 2 ≤ 25 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2).trans (by norm_num)
          have h2 : z.im ^ 2 ≤ 16 :=
            (pow_le_pow_left₀ him_pos.le him_hi 2).trans (by norm_num)
          linarith
        exact div_le_div_of_nonneg_left him_pos.le (by positivity) hden_le
      simpa [probReal_univ] using hle
    have hm₀_ne : m₀ ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_im] at hm₀_im_lb; linarith
    have hns_pos : 0 < Complex.normSq m₀ := Complex.normSq_pos.mpr hm₀_ne
    have hns_le : Complex.normSq m₀ ≤ (δ₀⁻¹) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hm₀_norm 2
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    calc (z.im / 64) * δ₀ ^ 2
        = (z.im / 64) / (δ₀⁻¹) ^ 2 := by field_simp [hδ₀.ne']
      _ ≤ m₀.im / Complex.normSq m₀ :=
          div_le_div₀ (by linarith) hm₀_im_lb hns_pos hns_le
  exact ⟨hm₀_norm, hJ_lb, him_lb⟩

/-- **Two-pass Herglotz quadratic stability below the Marchenko–Pastur lower edge**:
if `0 ≤ y < 1`, `s : ℂ` satisfies `0 ≤ (z * s).im` and the approximate Marchenko–Pastur quadratic
equation `(s - m₀) * (y z (s + m₀) + (z + y - 1)) = res` on `-1 ≤ z.re ≤ (1 - √y)² - δ₀`,
`0 < z.im ≤ 4`, and `‖(y : ℂ) * z‖ * (‖res‖ / ((z.im / 64) * δ₀ ^ 2)) ≤ δ₀ / 2`, then
`‖s - m₀‖ ≤ (2 / δ₀) * ‖res‖`. -/
theorem norm_sub_marchenkoPastur_of_quad_residual {y : ℝ≥0} (hy_lt1 : y < 1) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) {z s res : ℂ} (hre_lo : -1 ≤ z.re)
    (hre_hi : z.re ≤ (1 - Real.sqrt y) ^ 2 - δ₀) (him_pos : 0 < z.im) (him_hi : z.im ≤ 4)
    (hzs_im : 0 ≤ (z * s).im)
    (heq : (s - resolventTransform (TauCeti.Probability.marchenkoPastur y) z) *
        ((y : ℂ) * z * (s + resolventTransform (TauCeti.Probability.marchenkoPastur y) z) +
          (z + (y : ℂ) - 1)) = res)
    (hsmall : ‖(y : ℂ) * z‖ * (‖res‖ / ((z.im / 64) * δ₀ ^ 2)) ≤ δ₀ / 2) :
    ‖s - resolventTransform (TauCeti.Probability.marchenkoPastur y) z‖ ≤ (2 / δ₀) * ‖res‖ := by
  set m₀ := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
  obtain ⟨_, hJ_lb, him_lb⟩ :=
    marchenkoPastur_lower_strip_bounds hy_lt1 hδ₀ hre_lo hre_hi him_pos him_hi
  have hm₀_im : 0 < m₀.im :=
    MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) him_pos
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ hm₀_im.ne' (by simp [h])
  have hquad := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
    (y := y) (z := z) (fun ⟨x, _, hxz⟩ ↦ him_pos.ne' (by rw [← hxz]; simp))
  change (y : ℂ) * z * (m₀ * m₀) + (z + (y : ℂ) - 1) * m₀ + 1 = 0 at hquad
  have hfac_eq1 : (y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1) = (y : ℂ) * (z * s) - m₀⁻¹ := by
    apply mul_right_cancel₀ hm₀_ne
    rw [sub_mul, inv_mul_cancel₀ hm₀_ne]
    linear_combination hquad
  have hfac_im : (z.im / 64) * δ₀ ^ 2 ≤ ((y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1)).im := by
    rw [hfac_eq1, sub_eq_add_neg, Complex.add_im, Complex.im_ofReal_mul]
    have hy_zs : 0 ≤ (y : ℝ) * (z * s).im := mul_nonneg y.coe_nonneg hzs_im
    linarith
  have hfac_norm1 : (z.im / 64) * δ₀ ^ 2 ≤ ‖(y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1)‖ :=
    hfac_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hpass1 : ‖s - m₀‖ ≤ ‖res‖ / ((z.im / 64) * δ₀ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc ‖s - m₀‖ * ((z.im / 64) * δ₀ ^ 2)
        ≤ ‖s - m₀‖ * ‖(y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1)‖ :=
          mul_le_mul_of_nonneg_left hfac_norm1 (norm_nonneg _)
      _ = ‖res‖ := by rw [← norm_mul, heq]
  set J₀ : ℂ := 2 * (y : ℂ) * z * m₀ + (z + (y : ℂ) - 1)
  have hfac_eq2 : (y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1) = J₀ + (y : ℂ) * z * (s - m₀) := by
    dsimp only [J₀]; ring
  have hyz_sm : ‖(y : ℂ) * z * (s - m₀)‖ ≤ δ₀ / 2 := by
    rw [norm_mul ((y : ℂ) * z)]
    exact (mul_le_mul_of_nonneg_left hpass1 (norm_nonneg _)).trans hsmall
  have hfac_norm2 : δ₀ / 2 ≤ ‖(y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1)‖ := by
    rw [hfac_eq2]
    have htri := norm_sub_norm_le J₀ (-((y : ℂ) * z * (s - m₀)))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith [hJ_lb, hyz_sm, htri]
  have hmul2 : ‖s - m₀‖ * (δ₀ / 2) ≤ ‖res‖ := by
    calc ‖s - m₀‖ * (δ₀ / 2)
        ≤ ‖s - m₀‖ * ‖(y : ℂ) * z * (s + m₀) + (z + (y : ℂ) - 1)‖ :=
          mul_le_mul_of_nonneg_left hfac_norm2 (norm_nonneg _)
      _ = ‖res‖ := by rw [← norm_mul, heq]
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀]
  linarith

/-- Isotropic leave-one-out quadratic identity for the Stieltjes transform
`s(Z) = p⁻¹ tr(gramRes (scaledSqrtMul 1 Z) z)` of `Matrix.sampleCovariance Z`:
1. `s(Z) = resolventTransform (sampleCovariance Z).spectralMeasure z`,
2. `0 ≤ (z * E[s]).im`,
3. `(E[s] - m₀) * ((p/n) * z * (E[s] + m₀) + (z + p/n - 1)) = E[R_quad]`,
where `R_quad` decomposes into the centered quadratic form, the rank-one trace step, and the
centered covariance `z * (s(Z) - E[s]) * (n⁻¹ tr(D) - E[n⁻¹ tr(D)])`. -/
theorem isotropic_stieltjes_quad_master {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)] {M4 B_ent : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ B_ent) {z : ℂ} (hz : 0 < z.im) :
    let B1 : Matrix (Fin p) (Fin p) ℝ := 1
    let Yof : (Fin n → Fin p → ℝ) → Matrix (Fin p) (Fin n) ℝ :=
      fun Y ↦ scaledSqrtMul B1 (matrixOfCols Y)
    let cols : Ω → Fin n → Fin p → ℝ := fun ω j i ↦ Z ω i j
    let s : Ω → ℂ := fun ω ↦
      resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    let sbar : ℂ := ∫ ω, s ω ∂P
    let y : ℝ≥0 := ⟨(p : ℝ) / (n : ℝ), by positivity⟩
    let m₀ : ℂ := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
    let tD : (Fin n → Fin p → ℝ) → ℂ := fun Y ↦ ((n : ℂ)⁻¹) * (gramRes (Yof Y) z).trace
    let tDj : Fin n → (Fin n → Fin p → ℝ) → ℂ :=
      fun j Y ↦ ((n : ℂ)⁻¹) * (gramRes (zeroCol (Yof Y) j) z).trace
    let qj : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j Y ↦ looQuad (Yof Y) j z
    (∀ ω, s ω = ((p : ℂ)⁻¹) * (gramRes (Yof (cols ω)) z).trace) ∧
    0 ≤ (z * sbar).im ∧
    (sbar - m₀) * ((y : ℂ) * z * (sbar + m₀) + (z + (y : ℂ) - 1)) =
      ((p : ℂ)⁻¹) * ∑ j : Fin n,
          ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P +
        ((p : ℂ)⁻¹) * ∑ j : Fin n,
          ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P -
        z * ∫ ω, (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P := by
  intro B1 Yof cols s sbar y m₀ tD tDj qj
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  have hz_ne : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hsqrt1 : CFC.sqrt B1 = 1 := by
    dsimp only [B1]
    rw [CFC.sqrt_eq_iff (1 : Matrix (Fin p) (Fin p) ℝ) 1 Matrix.PosSemidef.one.nonneg
      Matrix.PosSemidef.one.nonneg, Matrix.mul_one]
  have hgram_eq (M : Matrix (Fin p) (Fin n) ℝ) :
      gramRes (scaledSqrtMul B1 M) z =
        ((Matrix.sampleCovariance M).map Complex.ofReal - z • 1)⁻¹ := by
    rw [gramRes_def]; congr 2
    have hprod : scaledSqrtMul B1 M * (scaledSqrtMul B1 M)ᵀ = Matrix.sampleCovariance M := by
      rw [scaledSqrtMul_mul_transpose_eq B1 M, Matrix.anisotropicSampleCovariance_def, hsqrt1,
        Matrix.one_mul, Matrix.mul_one]
    rw [← hprod]
    ext i k; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hs_eq (ω : Ω) : s ω = ((p : ℂ)⁻¹) * (gramRes (Yof (cols ω)) z).trace := by
    dsimp only [s, Yof, cols]
    rw [matrixOfCols_cols, Matrix.resolventTransform_spectralMeasure_real _ hz.ne',
      Fintype.card_fin, hgram_eq]
  have hcols_meas : AEMeasurable cols P :=
    aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hZ.aemeasurable_entry)
  have htD_meas : Measurable tD := by
    have hrew : tD = fun Y ↦ ((n : ℂ)⁻¹) *
        (gramRes (Yof Y) z * (1 : Matrix (Fin p) (Fin p) ℂ)).trace := by ext Y; simp [tD]
    rw [hrew]; exact measurable_const.mul (measurable_trace_gramRes_mul B1 1 z)
  have htD_bdd (Y : Fin n → Fin p → ℝ) : ‖tD Y‖ ≤ (p : ℝ) / ((n : ℝ) * z.im) := by
    dsimp only [tD]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_gramRes_mul_le (Yof Y) hz (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [Matrix.mul_one, norm_one] at h1
    calc (n : ℝ)⁻¹ * ‖(gramRes (Yof Y) z).trace‖ ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (p : ℝ) / ((n : ℝ) * z.im) := by ring
  have hs_meas : AEMeasurable s P := by
    have hrew : s = fun ω ↦ ((n : ℂ) / (p : ℂ)) * tD (cols ω) := by
      ext ω; rw [hs_eq ω]; dsimp only [tD]; field_simp [hp_ne, hn_ne]
    rw [hrew]; exact aemeasurable_const.mul (htD_meas.comp_aemeasurable hcols_meas)
  have hs_bdd (ω : Ω) : ‖s ω‖ ≤ z.im⁻¹ := by
    simpa [s, abs_of_pos hz] using Matrix.norm_resolventTransform_spectralMeasure_real_le
      (Matrix.isHermitian_sampleCovariance (Z ω)) hz.ne'
  have hs_int : Integrable s P :=
    Integrable.of_bound hs_meas.aestronglyMeasurable z.im⁻¹ (ae_of_all _ hs_bdd)
  have htD_int : Integrable (fun ω ↦ tD (cols ω)) P :=
    Integrable.of_bound (htD_meas.comp_aemeasurable hcols_meas).aestronglyMeasurable
      ((p : ℝ) / ((n : ℝ) * z.im)) (ae_of_all _ fun ω ↦ htD_bdd _)
  -- Herglotz positivity `0 ≤ (z * sbar).im`
  have hzs_im : 0 ≤ (z * sbar).im := by
    have hswap : (z * sbar).im = ∫ ω, (z * s ω).im ∂P := by
      have h1 : z * sbar = ∫ ω, z * s ω ∂P := (integral_const_mul z s).symm
      rw [h1]; simpa using (Complex.imCLM.integral_comp_comm (hs_int.const_mul z)).symm
    rw [hswap]
    refine integral_nonneg fun ω ↦ ?_
    rw [hs_eq ω]
    obtain ⟨U, hR⟩ := real_hermitian_resolvent_diag
      (Matrix.isHermitian_sampleCovariance (Z ω)) hz
    set Uℂ : Matrix (Fin p) (Fin p) ℂ := U.1
    have hU2 : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have htr : (gramRes (Yof (cols ω)) z).trace =
        ∑ i : Fin p,
          (((Matrix.isHermitian_sampleCovariance (Z ω)).eigenvalues i : ℂ) - z)⁻¹ := by
      dsimp only [Yof, cols]
      rw [matrixOfCols_cols, hgram_eq, hR, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2,
        Matrix.one_mul, Matrix.trace_diagonal]
    have hp_cast : ((p : ℂ)⁻¹) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [htr, ← mul_assoc, mul_comm z, mul_assoc, hp_cast, Complex.im_ofReal_mul, Finset.mul_sum,
      Complex.im_sum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    set lam := (Matrix.isHermitian_sampleCovariance (Z ω)).eigenvalues i
    have hlam_nn : 0 ≤ lam := (Matrix.posSemidef_sampleCovariance (Z ω)).eigenvalues_nonneg i
    have hne_i : (lam : ℂ) - z ≠ 0 := fun h ↦ hz.ne' (by
      have := congrArg Complex.im h; simp at this; linarith)
    have hid_i : z * ((lam : ℂ) - z)⁻¹ = -1 + (lam : ℂ) * ((lam : ℂ) - z)⁻¹ := by
      field_simp [hne_i]; ring
    rw [hid_i, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, zero_add,
      Complex.im_ofReal_mul, Complex.inv_im]
    have him_pos_i : 0 ≤ -(((lam : ℂ) - z).im) / Complex.normSq ((lam : ℂ) - z) := by
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
      exact div_nonneg hz.le (Complex.normSq_nonneg _)
    exact mul_nonneg hlam_nn him_pos_i
  -- Pointwise quadratic identity from `(Y * Yᴴ - z • 1) * D = 1`
  have hy_val : (y : ℂ) = (p : ℂ) / (n : ℂ) := by
    change (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) = _; push_cast; rfl
  have hpt_id (ω : Ω) :
      (y : ℂ) * z * (s ω * s ω) + (z + (y : ℂ) - 1) * s ω + 1 =
        ((p : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (qj j (cols ω) - tDj j (cols ω)) +
          ((p : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
            (tDj j (cols ω) - tD (cols ω)) := by
    set Y := Yof (cols ω)
    set D := gramRes Y z
    have hYD : D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ - z • 1) = 1 :=
      gramRes_mul_sub_smul_one Y hz.ne'
    have htr1 : (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ)).trace - z * D.trace =
        (p : ℂ) := by
      have h := congrArg Matrix.trace hYD
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
      exact h
    have hS_sum :
        Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ =
          ∑ j : Fin n, Matrix.vecMulVec (colVecC Y j) (star (colVecC Y j)) := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, colVecC_apply,
        star_colVecC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
    have htr_YD : (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ)).trace =
        ∑ j : Fin n, looBeta Y j z * qj j (cols ω) := by
      rw [hS_sum, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmv : D * Matrix.vecMulVec (colVecC Y j) (star (colVecC Y j)) =
          Matrix.vecMulVec (D *ᵥ colVecC Y j) (star (colVecC Y j)) := by
        ext i k; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmv, Matrix.trace_vecMulVec, dotProduct_comm, gramRes_mulVec_colVecC Y j hz.ne',
        dotProduct_smul, smul_eq_mul]
      dsimp only [qj, Y]; rw [looQuad_def]
    have hsum_beta : ∑ j : Fin n, looBeta Y j z = (n : ℂ) - (p : ℂ) - z * D.trace := by
      have hcomp := trace_compRes_eq_neg_inv_sum_looBeta Y hz.ne'
      have hdiff := Matrix.trace_inv_conjTranspose_mul_self_sub_mul_conjTranspose_self
        (Y.map Complex.ofReal) hz.ne'
      rw [← compRes_def, ← gramRes_def] at hdiff
      have h1 : z * (compRes Y z).trace = -(∑ j : Fin n, looBeta Y j z) := by
        rw [hcomp]; field_simp [hz_ne]
      have h2 : z * ((compRes Y z).trace - D.trace) = (p : ℂ) - (n : ℂ) := by
        have := (eq_div_iff hz_ne).mp hdiff; linear_combination this
      linear_combination h1 - h2
    have hsplit_sum :
        ∑ j : Fin n, looBeta Y j z * (qj j (cols ω) - tDj j (cols ω)) +
          ∑ j : Fin n, looBeta Y j z * (tDj j (cols ω) - tD (cols ω)) =
          ∑ j : Fin n, looBeta Y j z * qj j (cols ω) -
            (∑ j : Fin n, looBeta Y j z) * tD (cols ω) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hs_D : D.trace = (p : ℂ) * s ω := by
      rw [hs_eq ω]; change D.trace = (p : ℂ) * ((p : ℂ)⁻¹ * D.trace)
      field_simp [hp_ne]
    have htD_s : tD (cols ω) = ((p : ℂ) / (n : ℂ)) * s ω := by
      dsimp only [tD]; change (n : ℂ)⁻¹ * D.trace = _
      rw [hs_D]; field_simp [hn_ne]
    rw [← mul_add, hsplit_sum, ← htr_YD, hsum_beta, hy_val, htD_s]
    have htr1' : (D * (Y.map Complex.ofReal * (Y.map Complex.ofReal)ᴴ)).trace =
        (p : ℂ) + z * ((p : ℂ) * s ω) := by
      rw [← hs_D]; linear_combination htr1
    rw [htr1', hs_D]
    field_simp [hp_ne, hn_ne]
    ring
  -- Integrability of the summands and covariance terms
  have hB1_norm : ‖B1‖ ≤ 1 := by
    dsimp only [B1]
    refine Matrix.l2_opNorm_le_of_row_col_sum 1 zero_le_one (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
  have hcol_meas (j : Fin n) : Measurable (fun Y : Fin n → Fin p → ℝ ↦ colVecC (Yof Y) j) := by
    have hrew : (fun Y : Fin n → Fin p → ℝ ↦ colVecC (Yof Y) j) =
        fun Y ↦ ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
          ((CFC.sqrt B1).map Complex.ofReal *ᵥ fun i ↦ (Y j i : ℂ)) := by
      ext Y i; exact congrFun (colVecC_scaledSqrtMul_eq B1 (matrixOfCols Y) j) i
    rw [hrew, measurable_pi_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_pi_apply l).comp (measurable_pi_apply j))))
  have hq_meas (j : Fin n) : Measurable (qj j) := by
    have hcol := hcol_meas j
    have hD := measurable_gramRes_zeroCol_matrixOfCols B1 j z
    have hrew : qj j = fun Y ↦ star (colVecC (Yof Y) j) ⬝ᵥ (gramRes (zeroCol (Yof Y) j) z *ᵥ
        colVecC (Yof Y) j) := by ext Y; exact looQuad_def (Yof Y) j z
    rw [hrew]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    exact Finset.measurable_sum _ fun a _ ↦
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply a).comp hcol)).mul
        (Finset.measurable_sum _ fun b _ ↦
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hD)).mul
            ((measurable_pi_apply b).comp hcol))
  have hβ_meas (j : Fin n) : Measurable (fun Y ↦ looBeta (Yof Y) j z) := by
    have hrew : (fun Y ↦ looBeta (Yof Y) j z) = fun Y ↦ (1 + qj j Y)⁻¹ := by
      ext Y; exact looBeta_def (Yof Y) j z
    rw [hrew]; exact (measurable_const.add (hq_meas j)).inv
  have hint_t1 (j : Fin n) :
      Integrable (fun ω ↦ looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω))) P := by
    have hq_m := hq_meas j
    have ht_m : Measurable (tDj j) := by
      have hD := measurable_gramRes_zeroCol_matrixOfCols B1 j z
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hD))
    have hm := ((hβ_meas j).mul (hq_m.sub ht_m)).comp_aemeasurable hcols_meas
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((‖z‖ / z.im) * (((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (1 / ((n : ℝ) * z.im))))
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul (norm_looBeta_le _ j hz) ?_ (norm_nonneg _) (by positivity)
    set Y' := cols ω
    have hupd_self : Function.update Y' j (Y' j) = Y' := Function.update_eq_self j Y'
    have hqf := quadForm_colVecC_scaledSqrtMul_eq B1 Y' j (Y' j) (gramRes (zeroCol (Yof Y') j) z)
    rw [hupd_self] at hqf
    set A_D := ((n : ℂ)⁻¹) • ((CFC.sqrt B1).map Complex.ofReal * gramRes (zeroCol (Yof Y') j) z *
      (CFC.sqrt B1).map Complex.ofReal)
    have hAD_norm : ‖A_D‖ ≤ 1 / ((n : ℝ) * z.im) := by
      have h1 := (norm_and_frobeniusSqC_scaled_conj_le (n := n) Matrix.PosSemidef.one hB1_norm
        (gramRes (zeroCol (Yof Y') j) z)).1
      have hD : ‖gramRes (zeroCol (Yof Y') j) z‖ ≤ z.im⁻¹ := by
        simpa [abs_of_pos hz] using l2_opNorm_gramRes_le (zeroCol (Yof Y') j) hz.ne'
      calc ‖A_D‖ ≤ 1 * ‖gramRes (zeroCol (Yof Y') j) z‖ / (n : ℝ) := h1
        _ ≤ 1 * z.im⁻¹ / (n : ℝ) := by gcongr
        _ = 1 / ((n : ℝ) * z.im) := by rw [div_eq_mul_inv, one_div, mul_inv]; ring
    have hu_sq : ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2 ≤ (p : ℝ) * B_ent ^ 2 := by
      calc ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2
          ≤ ∑ _i : Fin p, B_ent ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simp only [Y', cols, Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω i j) 2
        _ = (p : ℝ) * B_ent ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hq_le : ‖qj j Y'‖ ≤ (p : ℝ) * B_ent ^ 2 * (1 / ((n : ℝ) * z.im)) := by
      calc ‖qj j Y'‖ = ‖star (fun i ↦ (Y' j i : ℂ)) ⬝ᵥ (A_D *ᵥ fun i ↦ (Y' j i : ℂ))‖ := by
            dsimp only [qj, Yof]; rw [looQuad_def, hqf]
        _ ≤ ‖A_D‖ * ∑ i : Fin p, ‖(Y' j i : ℂ)‖ ^ 2 := norm_quadForm_le_l2_opNorm_mul_sum_sq _ _
        _ ≤ (1 / ((n : ℝ) * z.im)) * ((p : ℝ) * B_ent ^ 2) :=
            mul_le_mul hAD_norm hu_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (p : ℝ) * B_ent ^ 2 * (1 / ((n : ℝ) * z.im)) := by ring
    have ht_le : ‖tDj j Y'‖ ≤ (p : ℝ) * (1 / ((n : ℝ) * z.im)) := by
      dsimp only [tDj]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := norm_trace_gramRes_mul_le (zeroCol (Yof Y') j) hz (1 : Matrix (Fin p) (Fin p) ℂ)
      rw [Matrix.mul_one, norm_one] at h1
      calc (n : ℝ)⁻¹ * ‖(gramRes (zeroCol (Yof Y') j) z).trace‖
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (1 / z.im)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (p : ℝ) * (1 / ((n : ℝ) * z.im)) := by ring
    exact (norm_sub_le _ _).trans ((add_le_add hq_le ht_le).trans_eq (by ring))
  have hint_t2 (j : Fin n) :
      Integrable (fun ω ↦ looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))) P := by
    have ht_m : Measurable (tDj j) := by
      have hD := measurable_gramRes_zeroCol_matrixOfCols B1 j z
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hD))
    have hm := ((hβ_meas j).mul (ht_m.sub htD_meas)).comp_aemeasurable hcols_meas
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((‖z‖ / z.im) * (1 / ((n : ℝ) * z.im))) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [tDj, tD]
    rw [norm_mul, ← mul_sub, ← Matrix.trace_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have htr : ‖(gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z).trace‖ ≤
        1 / z.im := by
      have h1 := norm_trace_gramRes_sub_loo_mul_le (Yof (cols ω)) j hz
        (1 : Matrix (Fin p) (Fin p) ℂ)
      rw [Matrix.mul_one, norm_one] at h1
      have hneg : (gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z).trace =
          -(gramRes (Yof (cols ω)) z - gramRes (zeroCol (Yof (cols ω)) j) z).trace := by
        rw [← Matrix.trace_neg, neg_sub]
      rw [hneg, norm_neg]; exact h1
    calc ‖looBeta (Yof (cols ω)) j z‖ *
            ((n : ℝ)⁻¹ * ‖(gramRes (zeroCol (Yof (cols ω)) j) z - gramRes (Yof (cols ω)) z).trace‖)
        ≤ (‖z‖ / z.im) * ((n : ℝ)⁻¹ * (1 / z.im)) :=
          mul_le_mul (norm_looBeta_le _ j hz) (mul_le_mul_of_nonneg_left htr (by positivity))
            (by positivity) (by positivity)
      _ = (‖z‖ / z.im) * (1 / ((n : ℝ) * z.im)) := by ring
  have hs_sq_int : Integrable (fun ω ↦ s ω * s ω) P :=
    Integrable.of_bound (hs_meas.mul hs_meas).aestronglyMeasurable (z.im⁻¹ * z.im⁻¹)
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul (hs_bdd ω) (hs_bdd ω) (norm_nonneg _) (by positivity))
  have hcov_int : Integrable (fun ω ↦ (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P)) P := by
    set tm := ∫ ω', tD (cols ω') ∂P
    exact Integrable.of_bound
      ((hs_meas.sub aemeasurable_const).mul
        ((htD_meas.comp_aemeasurable hcols_meas).sub aemeasurable_const)).aestronglyMeasurable
      ((z.im⁻¹ + ‖sbar‖) * ((p : ℝ) / ((n : ℝ) * z.im) + ‖tm‖))
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hs_bdd ω) le_rfl))
          ((norm_sub_le _ _).trans (add_le_add (htD_bdd _) le_rfl)) (norm_nonneg _)
          (by positivity))
  -- Take expectations of `hpt_id` and subtract the MP quadratic equation for `m₀`
  have hmean_lhs :
      ∫ ω, ((y : ℂ) * z * (s ω * s ω) + (z + (y : ℂ) - 1) * s ω + 1) ∂P =
        (y : ℂ) * z * (∫ ω, s ω * s ω ∂P) + (z + (y : ℂ) - 1) * sbar + 1 := by
    have h1 : Integrable (fun ω ↦ (y : ℂ) * z * (s ω * s ω)) P := hs_sq_int.const_mul _
    have h2 : Integrable (fun ω ↦ (z + (y : ℂ) - 1) * s ω) P := hs_int.const_mul _
    have h12 : Integrable (fun ω ↦ (y : ℂ) * z * (s ω * s ω) + (z + (y : ℂ) - 1) * s ω) P :=
      h1.add h2
    rw [integral_add h12 (integrable_const _), integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hmean_rhs :
      ∫ ω, (((p : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
              (qj j (cols ω) - tDj j (cols ω)) +
            ((p : ℂ)⁻¹) * ∑ j : Fin n, looBeta (Yof (cols ω)) j z *
              (tDj j (cols ω) - tD (cols ω))) ∂P =
        ((p : ℂ)⁻¹) * ∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P +
          ((p : ℂ)⁻¹) * ∑ j : Fin n,
            ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P := by
    have h1 : Integrable (fun ω ↦ ((p : ℂ)⁻¹) * ∑ j : Fin n,
        looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω))) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_t1 j).const_mul _
    have h2 : Integrable (fun ω ↦ ((p : ℂ)⁻¹) * ∑ j : Fin n,
        looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω))) P :=
      (integrable_finsetSum _ fun j _ ↦ hint_t2 j).const_mul _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_t1 j, integral_finsetSum _ fun j _ ↦ hint_t2 j]
  have hmean_id : (y : ℂ) * z * (∫ ω, s ω * s ω ∂P) + (z + (y : ℂ) - 1) * sbar + 1 =
      ((p : ℂ)⁻¹) * ∑ j : Fin n,
          ∫ ω, looBeta (Yof (cols ω)) j z * (qj j (cols ω) - tDj j (cols ω)) ∂P +
        ((p : ℂ)⁻¹) * ∑ j : Fin n,
          ∫ ω, looBeta (Yof (cols ω)) j z * (tDj j (cols ω) - tD (cols ω)) ∂P := by
    rw [← hmean_lhs, ← hmean_rhs]
    exact integral_congr_ae (ae_of_all _ hpt_id)
  have hcov_eq :
      ∫ ω, (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P) ∂P =
        (y : ℂ) * ((∫ ω, s ω * s ω ∂P) - sbar * sbar) := by
    have htD_s_all (ω : Ω) : tD (cols ω) = (y : ℂ) * s ω := by
      dsimp only [tD]; rw [hy_val, hs_eq ω]; field_simp [hp_ne, hn_ne]
    have htD_mean : ∫ ω', tD (cols ω') ∂P = (y : ℂ) * sbar := by
      simp_rw [htD_s_all]; exact integral_const_mul (y : ℂ) s
    have hfun : (fun ω ↦ (s ω - sbar) * (tD (cols ω) - ∫ ω', tD (cols ω') ∂P)) =
        fun ω ↦ (y : ℂ) * (s ω * s ω - ((2 * sbar) * s ω - sbar * sbar)) := by
      ext ω; rw [htD_s_all ω, htD_mean]; ring
    have ha : Integrable (fun ω ↦ (2 * sbar) * s ω - sbar * sbar) P :=
      (hs_int.const_mul (2 * sbar)).sub (integrable_const _)
    rw [hfun, integral_const_mul, integral_sub hs_sq_int ha,
      integral_sub (hs_int.const_mul (2 * sbar)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    congr 1; ring
  have hm₀_quad := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
    (y := y) (z := z) (fun ⟨x, _, hxz⟩ ↦ hz.ne' (by rw [← hxz]; simp))
  change (y : ℂ) * z * (m₀ * m₀) + (z + (y : ℂ) - 1) * m₀ + 1 = 0 at hm₀_quad
  refine ⟨hs_eq, hzs_im, ?_⟩
  rw [hcov_eq]
  linear_combination hmean_id - hm₀_quad

end IsotropicLowerStability

end ProbabilityTheory
