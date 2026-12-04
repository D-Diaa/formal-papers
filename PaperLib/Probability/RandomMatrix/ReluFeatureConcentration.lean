module

public import PaperLib.Probability.RandomMatrix.ReluFeatureSpectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Deep Rectified Linear Feature Matrices: Multi-Layer Singular Value Concentration

Under standard Lean axioms, this module establishes the quantitative single-layer concentration
bounds and multi-layer inductive singular-value theorem proving Quynh Nguyen's Lemma 3.3
(`ProbabilityTheory.NguyenReluFeatureSingularValueHypothesis`) unconditionally for all
`L : ℕ`, `cMin cMax δX : ℝ`, and `n ≥ 1`.

## Main declarations

* `ProbabilityTheory.singularValue_ge_of_forall_norm_transpose_mul`
* `ProbabilityTheory.hasNonDegenerateDataRows_of_singularValue`
* `ProbabilityTheory.measureReal_reluFeature_row_norm_gt_le`
* `ProbabilityTheory.measureReal_reluFeature_dir_quad_lt_le`
* `ProbabilityTheory.nguyenReluFeatureSingularValue_ge_two`
* `ProbabilityTheory.nguyenReluFeatureSingularValue`
-/

public section

open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

open MeasureTheory Real TauCeti.Probability

/-! ### Section 1. Linear Algebra and Data-Row Preservation -/

section LinearAlgebraPreservation

/-- Lower bound on `B.singularValue (n - 1)` from a uniform lower bound on `‖Bᵀ v‖` over all
unit vectors `v : EuclideanSpace ℝ (Fin n)`. -/
theorem singularValue_ge_of_forall_norm_transpose_mul {n k : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (_hc : 0 ≤ c) (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → c ≤ ‖Bᵀ.toEuclideanLin v‖) :
    c ≤ B.singularValue (n - 1) := by
  let e := Bᵀ.toEuclideanLin.rightSingularBasis
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨n - 1, by rw [hfin]; omega⟩
  have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
  have hle := hB (e i) hnorm
  rw [LinearMap.norm_apply_rightSingularBasis Bᵀ.toEuclideanLin i] at hle
  change c ≤ Bᵀ.toEuclideanLin.singularValues (n - 1) at hle
  rwa [← Matrix.singularValue_def Bᵀ (n - 1), Matrix.singularValue_transpose] at hle

private theorem toEuclideanLin_transpose_single {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) :
    Bᵀ.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) = WithLp.toLp 2 (B i) := by
  ext j
  change (Bᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = B i j
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

private theorem norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single]

/-- A matrix `B : Matrix (Fin n) (Fin k) ℝ` with lower-bounded `(n - 1)`-st singular value and
upper-bounded row norms satisfies `HasNonDegenerateDataRows` with angular separation
`√2 * α / β`. -/
theorem hasNonDegenerateDataRows_of_singularValue {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (B : Matrix (Fin n) (Fin k) ℝ)
    (hsv : α * Real.sqrt k ≤ B.singularValue (n - 1))
    (hrow : ∀ i : Fin n, ‖WithLp.toLp 2 (B i)‖ ≤ β * Real.sqrt k) :
    HasNonDegenerateDataRows α β (Real.sqrt 2 * α / β) B := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hsvT : α * Real.sqrt k ≤ Bᵀ.singularValue (n - 1) := by
    rwa [Matrix.singularValue_transpose]
  have hrow_low (i : Fin n) : α * Real.sqrt k ≤ ‖WithLp.toLp 2 (B i)‖ := by
    have hmul := Matrix.singularValue_min_mul_norm_le_norm_apply (by omega : 1 ≤ n) Bᵀ
      (EuclideanSpace.single i (1 : ℝ))
    rw [norm_euclideanSpace_single_one, mul_one, toEuclideanLin_transpose_single] at hmul
    exact hsvT.trans hmul
  rw [hasNonDegenerateDataRows_iff]
  refine ⟨⟨hα, hαβ, by positivity⟩, fun i ↦ ⟨hrow_low i, hrow i⟩, ?_⟩
  intro i j hij
  let x : Fin n → EuclideanSpace ℝ (Fin k) := fun m ↦ WithLp.toLp 2 (B m)
  have hx_pos (m : Fin n) : 0 < ‖x m‖ := lt_of_lt_of_le (mul_pos hα hk_pos) (hrow_low m)
  have hpair_norm (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Real.sqrt 2 / (β * Real.sqrt k) ≤
        ‖‖x i‖⁻¹ • EuclideanSpace.single i (1 : ℝ) +
          (s * ‖x j‖⁻¹) • EuclideanSpace.single j (1 : ℝ)‖ := by
    let v : EuclideanSpace ℝ (Fin n) :=
      ‖x i‖⁻¹ • EuclideanSpace.single i (1 : ℝ) +
        (s * ‖x j‖⁻¹) • EuclideanSpace.single j (1 : ℝ)
    have horth : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.single, hij]
    have hv_sq : ‖v‖ ^ 2 = ‖x i‖⁻¹ ^ 2 + ‖x j‖⁻¹ ^ 2 := by
      dsimp only [v]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
        mul_zero, add_zero, norm_smul, norm_smul, norm_euclideanSpace_single_one,
        norm_euclideanSpace_single_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_pow]
      rcases hs with rfl | rfl <;> norm_num
    have hinv_le (m : Fin n) : (β * Real.sqrt k)⁻¹ ≤ ‖x m‖⁻¹ :=
      inv_anti₀ (hx_pos m) (hrow m)
    have hsq_ge : (Real.sqrt 2 / (β * Real.sqrt k)) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hv_sq, div_pow, Real.sq_sqrt zero_le_two]
      have hi2 : (β * Real.sqrt k)⁻¹ ^ 2 ≤ ‖x i‖⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hinv_le i) 2
      have hj2 : (β * Real.sqrt k)⁻¹ ^ 2 ≤ ‖x j‖⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hinv_le j) 2
      have hsum := add_le_add hi2 hj2
      calc (2 : ℝ) / (β * Real.sqrt k) ^ 2
          = (β * Real.sqrt k)⁻¹ ^ 2 + (β * Real.sqrt k)⁻¹ ^ 2 := by ring
        _ ≤ ‖x i‖⁻¹ ^ 2 + ‖x j‖⁻¹ ^ 2 := hsum
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_ge
  have hsep_sign (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Real.sqrt 2 * α / β ≤ ‖(‖x i‖⁻¹ • x i) + s • (‖x j‖⁻¹ • x j)‖ := by
    let v := ‖x i‖⁻¹ • EuclideanSpace.single i (1 : ℝ) +
      (s * ‖x j‖⁻¹) • EuclideanSpace.single j (1 : ℝ)
    have hv_img : Bᵀ.toEuclideanLin v = (‖x i‖⁻¹ • x i) + s • (‖x j‖⁻¹ • x j) := by
      dsimp only [v, x]
      rw [map_add, map_smul, map_smul, toEuclideanLin_transpose_single,
        toEuclideanLin_transpose_single, mul_smul]
    have hmul := Matrix.singularValue_min_mul_norm_le_norm_apply (by omega : 1 ≤ n) Bᵀ v
    rw [hv_img] at hmul
    calc Real.sqrt 2 * α / β
        = (α * Real.sqrt k) * (Real.sqrt 2 / (β * Real.sqrt k)) := by
          field_simp [hk_pos.ne', hβ.ne']
      _ ≤ Bᵀ.singularValue (n - 1) * ‖v‖ :=
          mul_le_mul hsvT (hpair_norm s hs) (by positivity) (Matrix.singularValue_nonneg _ _)
      _ ≤ ‖(‖x i‖⁻¹ • x i) + s • (‖x j‖⁻¹ • x j)‖ := hmul
  have hsub := hsep_sign (-1) (Or.inr rfl)
  have hadd := hsep_sign 1 (Or.inl rfl)
  rw [neg_one_smul, ← sub_eq_add_neg] at hsub
  rw [one_smul] at hadd
  exact ⟨hsub, hadd⟩

end LinearAlgebraPreservation

/-! ### Section 2. Unit-Sphere Net and Row-Norm Upper Tail -/

section NetAndRowTail

private theorem exists_unit_sphere_finset_net {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ u ∈ N, ‖v - u‖ ≤ ε) := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  let M : ℕ := Nat.ceil (2 * Real.sqrt n / ε₀) + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_bound : 2 * Real.sqrt n / M ≤ ε₀ := by
    have hceil : 2 * Real.sqrt n / ε₀ ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hM_pos).mpr ((div_le_iff₀ hε₀_pos).mp hceil |>.trans_eq (mul_comm _ _))
  have hsqrt_lt_M : Real.sqrt n < M := by
    have h1 : 2 * Real.sqrt n ≤ 2 * Real.sqrt n / ε₀ :=
      (le_div_iff₀ hε₀_pos).mpr (mul_le_of_le_one_right (by positivity) (min_le_right ε 1))
    have hceil : 2 * Real.sqrt n ≤ Nat.ceil (2 * Real.sqrt n / ε₀) := h1.trans (Nat.le_ceil _)
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hM_eq : (M : ℝ) = (Nat.ceil (2 * Real.sqrt n / ε₀) : ℝ) + 1 := by push_cast [M]; rfl
    linarith
  let gridPts : Finset (EuclideanSpace ℝ (Fin n)) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) M).image
      (fun z : Fin n → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ) / M)
  let N : Finset (EuclideanSpace ℝ (Fin n)) :=
    (gridPts.filter (fun w ↦ w ≠ 0)).image (fun w ↦ ‖w‖⁻¹ • w)
  refine ⟨N, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hw).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  · let z : Fin n → ℤ := fun i ↦ ⌊(M : ℝ) * v i⌋
    have hz_mem (i : Fin n) : z i ∈ Finset.Icc (-(M : ℤ)) M := by
      have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (v.ofLp j)) (Finset.mem_univ i)
      rw [hv, one_pow, ← sq_abs] at hsq
      have hvi_bd := abs_le.mp (by nlinarith [abs_nonneg (v i)] : |v i| ≤ 1)
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; nlinarith [hvi_bd.1]),
        Int.floor_le_iff.mpr (by push_cast; nlinarith [hvi_bd.2])⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (z i : ℝ) / M
    have hw_grid : w ∈ gridPts :=
      Finset.mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr hz_mem, rfl⟩
    have hdiff_coord (i : Fin n) : |v i - w i| ≤ 1 / (M : ℝ) := by
      have hfl := Int.floor_le ((M : ℝ) * v i)
      have hlt := Int.lt_floor_add_one ((M : ℝ) * v i)
      have hvw : v i - w i = ((M : ℝ) * v i - z i) / M := by
        dsimp only [w]; field_simp [hM_pos.ne']
      rw [hvw, abs_div, abs_of_pos hM_pos, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
    have hdiff_norm : ‖v - w‖ ≤ Real.sqrt n / M := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖(v - w) i‖ ^ 2
          = ∑ i : Fin n, |v i - w i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]; rfl
        _ ≤ ∑ _ : Fin n, (1 / (M : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord i) 2
        _ = (n : ℝ) / (M : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hw_ne : w ≠ 0 := norm_pos_iff.mp <| by
      have hlt : Real.sqrt n / M < 1 := (div_lt_one hM_pos).mpr hsqrt_lt_M
      have htri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
      rw [hv] at htri; linarith
    let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    refine ⟨u, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_grid, hw_ne⟩, rfl⟩, ?_⟩
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hwu : ‖w - u‖ = |1 - ‖w‖| := by
      rw [show w - u = (1 - ‖w‖⁻¹) • w by dsimp only [u]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      calc |1 - ‖w‖⁻¹| * ‖w‖ = |1 - ‖w‖⁻¹| * |‖w‖| := by rw [abs_of_pos hw_norm_pos]
        _ = |(1 - ‖w‖⁻¹) * ‖w‖| := (abs_mul _ _).symm
        _ = |‖w‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hw_norm_pos.ne']
        _ = |1 - ‖w‖| := abs_sub_comm _ _
    have hnorm_diff : |1 - ‖w‖| ≤ ‖v - w‖ := by rw [← hv]; exact abs_norm_sub_norm_le v w
    calc ‖v - u‖ ≤ ‖v - w‖ + ‖w - u‖ := norm_sub_le_norm_sub_add_norm_sub v w u
      _ = ‖v - w‖ + |1 - ‖w‖| := by rw [hwu]
      _ ≤ 2 * (Real.sqrt n / M) := by linarith
      _ = 2 * Real.sqrt n / M := by ring
      _ ≤ ε := hM_bound.trans (min_le_left ε 1)

private noncomputable def unitSphereNet (n : ℕ) (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  if h : 1 ≤ n ∧ 0 < ε then (exists_unit_sphere_finset_net h.1 h.2).choose else ∅

private theorem mem_unitSphereNet_norm {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ unitSphereNet n ε) : ‖u‖ = 1 := by
  simp only [unitSphereNet, hn, hε, and_self, ↓reduceDIte] at hu
  exact (exists_unit_sphere_finset_net hn hε).choose_spec.1 u hu

private theorem exists_mem_unitSphereNet_dist_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ u ∈ unitSphereNet n ε, ‖v - u‖ ≤ ε := by
  simp only [unitSphereNet, hn, hε, and_self, ↓reduceDIte]
  exact (exists_unit_sphere_finset_net hn hε).choose_spec.2 v hv

private theorem chebyshev_measureReal_sq_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (hXm : Measurable X)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ^ 2 ≤ (X ω - ∫ x, X x ∂μ) ^ 2} ≤ (c ^ 2)⁻¹ * Var[X; μ] := by
  rw [variance_eq_integral hX.aemeasurable]
  have hf_int : Integrable (fun ω ↦ (X ω - ∫ x, X x ∂μ) ^ 2) μ :=
    (hX.sub (memLp_const _)).integrable_sq
  have hs : MeasurableSet {ω | c ^ 2 ≤ (X ω - ∫ x, X x ∂μ) ^ 2} :=
    measurableSet_le measurable_const ((hXm.sub measurable_const).pow_const 2)
  refine (le_inv_mul_iff₀ (sq_pos_of_pos hc)).mpr ?_
  calc c ^ 2 * μ.real {ω | c ^ 2 ≤ (X ω - ∫ x, X x ∂μ) ^ 2}
      = ∫ _ in {ω | c ^ 2 ≤ (X ω - ∫ x, X x ∂μ) ^ 2}, c ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | c ^ 2 ≤ (X ω - ∫ x, X x ∂μ) ^ 2}, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn hs
          fun _ hω ↦ hω
    _ ≤ ∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ :=
        setIntegral_le_integral hf_int (ae_of_all μ fun _ ↦ sq_nonneg _)

private theorem measurable_smul_matrix {r k : ℕ} (c : ℝ) :
    Measurable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ c • G) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.mul (Matrix.measurable_apply (i := i) (j := j))

private theorem measurable_mul_left_matrix {n r k : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    Measurable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ A * W) :=
  measurable_pi_iff.mpr fun _i ↦ measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum Finset.univ fun a _ ↦
      measurable_const.mul (Matrix.measurable_apply (i := a) (j := j))

private theorem measurable_reluMatrix_mat {n k : ℕ} :
    Measurable (Matrix.reluMatrix : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp_rw [Matrix.reluMatrix_apply]
    exact measurable_const.max (Matrix.measurable_apply (i := i) (j := j))

private theorem memLp_sq_gaussianReal_zero_one :
    MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa [sq] using h4.fun_mul h4

private theorem variance_sq_gaussianReal_zero_one :
    Var[fun t : ℝ ↦ t ^ 2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub memLp_sq_gaussianReal_zero_one]
  have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using integral_sq_gaussianReal 0 1
  simp only [Pi.pow_apply, show (fun t : ℝ ↦ (t ^ 2) ^ 2) = fun t ↦ t ^ 4 by ext t; ring,
    h4, h2]
  norm_num

private theorem map_row_mul_scaledGaussianMatrix {n r k : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).map
        (fun W : Matrix (Fin r) (Fin k) ℝ ↦ (Matrix.of fun _ : Fin 1 ↦ A i) * W) =
      scaledGaussianMatrix 1 k ((Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 (A i)‖) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let x := WithLp.toLp 2 (A i)
  let s : ℝ := (Real.sqrt r)⁻¹ * ‖x‖
  let Ri : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ ↦ A i
  have hRi_norm : ‖x‖ ^ 2 = ∑ a : Fin r, (A i a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [x, Real.norm_eq_abs, sq_abs]
  have hs_sq : s ^ 2 = ‖x‖ ^ 2 / r := by
    simp only [s, mul_pow, inv_pow, Real.sq_sqrt hr_pos.le]; ring
  have hRR : ((Real.sqrt r)⁻¹ • Ri) * ((Real.sqrt r)⁻¹ • Ri)ᵀ =
      (s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Fin.mk_zero, ↓reduceIte, mul_one, hs_sq, hRi_norm, Ri, Matrix.of_apply]
    have hinv : ((Real.sqrt r)⁻¹) ^ 2 = (r : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hr_pos.le]
    calc ∑ c : Fin r, (Real.sqrt r)⁻¹ * A i c * ((Real.sqrt r)⁻¹ * A i c)
        = ∑ c : Fin r, ((Real.sqrt r)⁻¹) ^ 2 * (A i c) ^ 2 :=
          Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ c : Fin r, (A i c) ^ 2) / r := by rw [← Finset.mul_sum, hinv]; ring
  let Iₖ : Matrix (Fin k) (Fin k) ℝ := 1
  have hfn : ((fun W : Matrix (Fin r) (Fin k) ℝ ↦ Ri * W) ∘
      fun G : Matrix (Fin r) (Fin k) ℝ ↦ (Real.sqrt r)⁻¹ • G) =
      fun G ↦ ((Real.sqrt r)⁻¹ • Ri) * G * Iₖ + 0 := by
    funext G; simp [Iₖ, Matrix.mul_smul, Matrix.smul_mul]
  rw [scaledGaussianMatrix_def,
    Measure.map_map (measurable_mul_left_matrix (k := k) Ri) (measurable_smul_matrix _),
    hfn, stdGaussianMatrix_def,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
      ((Real.sqrt r)⁻¹ • Ri) Iₖ 0]
  simp only [Iₖ, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.transpose_one, hRR,
    scaledGaussianMatrix_eq_matrixNormalMeasure]
  rfl

/-- **Row-norm upper tail bound**: if every row of `A : Matrix (Fin n) (Fin r) ℝ` has Euclidean
norm at most `β * √r`, then under `W ~ scaledGaussianMatrix r k (√r)⁻¹`, the probability that any
row of `(A * W).reluMatrix` has norm exceeding `2 * β * √k` is at most `2 * n / (9 * k)`. -/
theorem measureReal_reluFeature_row_norm_gt_le {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {β : ℝ} (hβ : 0 < β) {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : ∀ i : Fin n, ‖WithLp.toLp 2 (A i)‖ ≤ β * Real.sqrt r) :
    (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).real
        {W | ∃ i : Fin n, 2 * β * Real.sqrt k < ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖} ≤
      2 * (n : ℝ) / (9 * k) := by
  let μ := scaledGaussianMatrix r k (Real.sqrt r)⁻¹
  let E : Fin n → Set (Matrix (Fin r) (Fin k) ℝ) := fun i ↦
    {W | 2 * β * Real.sqrt k < ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖}
  have hunion :
      {W | ∃ i : Fin n, 2 * β * Real.sqrt k < ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖} =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), E i := by ext W; simp [E]
  rw [hunion]
  refine (measureReal_biUnion_finset_le Finset.univ E).trans ?_
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsingle (i : Fin n) : μ.real (E i) ≤ 2 / (9 * (k : ℝ)) := by
    let s : ℝ := (Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 (A i)‖
    have hs_le : s ≤ β := by
      have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      calc s ≤ (Real.sqrt r)⁻¹ * (β * Real.sqrt r) :=
        mul_le_mul_of_nonneg_left (hA i) (by positivity)
        _ = β := by field_simp [hsq_pos.ne']
    let Ri : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ ↦ A i
    have hmap_Ri := map_row_mul_scaledGaussianMatrix (k := k) hr A i
    let μπ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
    have hmp_row : MeasurePreserving (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun j : Fin k ↦ H 0 j)
        (stdGaussianMatrix 1 k) μπ :=
      ((measurePreserving_piCongrLeft (fun _ : Fin k ↦ gaussianReal 0 1)
          (Equiv.uniqueProd (Fin k) (Fin 1))).comp
        (measurePreserving_entry_stdGaussianMatrix 1 k)).congr
        (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := 0) (j := j))
        (ae_of_all _ fun H ↦ by
          funext j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
    let S : (Fin k → ℝ) → ℝ := fun z ↦ ∑ j : Fin k, (z j) ^ 2
    have hS_meas : Measurable S :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2
    have hS_mem : MemLp S 2 μπ := memLp_finsetSum Finset.univ fun j _ ↦
      memLp_sq_gaussianReal_zero_one.comp_measurePreserving (measurePreserving_eval _ j)
    have hS_mean : ∫ z, S z ∂μπ = (k : ℝ) := by
      have hterm (j : Fin k) : ∫ z : Fin k → ℝ, (z j) ^ 2 ∂μπ = 1 := by
        have hmj := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j
        rw [← (integral_map hmj.measurable.aemeasurable
          (continuous_pow 2).aestronglyMeasurable), hmj.map_eq]
        simpa using integral_sq_gaussianReal 0 1
      calc ∫ z, S z ∂μπ
          = ∑ j : Fin k, ∫ z : Fin k → ℝ, (z j) ^ 2 ∂μπ :=
            integral_finsetSum Finset.univ fun j _ ↦
              (memLp_sq_gaussianReal_zero_one.comp_measurePreserving
                (measurePreserving_eval _ j)).integrable one_le_two
        _ = (k : ℝ) := by simp [hterm]
    have hS_var : Var[S; μπ] = 2 * (k : ℝ) := by
      rw [show S = ∑ j : Fin k, fun z : Fin k → ℝ ↦ (z j) ^ 2 by funext z; simp [S],
        variance_sum_pi (fun _ ↦ memLp_sq_gaussianReal_zero_one)]
      simp [variance_sq_gaussianReal_zero_one, mul_comm]
    let E_H : Set (Matrix (Fin 1) (Fin k) ℝ) :=
      {H | (2 * β * Real.sqrt k) ^ 2 < ∑ j : Fin k, (H 0 j) ^ 2}
    have hE_H_meas : MeasurableSet E_H := measurableSet_lt measurable_const <|
      Finset.measurable_sum Finset.univ fun j _ ↦ (Matrix.measurable_apply (i := 0) (j :=
        j)).pow_const 2
    have hE_sub : E i ⊆ (fun W ↦ Ri * W) ⁻¹' E_H := by
      intro W hW
      simp only [E, E_H, Set.mem_preimage, Set.mem_ofPred_eq] at hW ⊢
      refine (pow_lt_pow_left₀ hW (by positivity) two_ne_zero).trans_le ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Matrix.reluMatrix_apply,
        show (Ri * W) 0 j = (A * W) i j from by simp [Ri, Matrix.mul_apply]]
      rw [← sq_abs (max 0 ((A * W) i j)), ← sq_abs ((A * W) i j)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    have hE_pre_S : ((fun G : Matrix (Fin 1) (Fin k) ℝ ↦ s • G) ⁻¹' E_H) ⊆
        (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun j : Fin k ↦ H 0 j) ⁻¹'
          {z : Fin k → ℝ | 4 * (k : ℝ) < S z} := by
      intro G hG
      simp only [E_H, Set.mem_preimage, Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul,
        mul_pow, ← Finset.mul_sum, S] at hG ⊢
      have hleft : 4 * β ^ 2 * (k : ℝ) = (2 * β * Real.sqrt k) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
      have hright : s ^ 2 * ∑ j : Fin k, (G 0 j) ^ 2 ≤ β ^ 2 * ∑ j : Fin k, (G 0 j) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs_le 2)
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      exact lt_of_mul_lt_mul_left (by linarith : β ^ 2 * (4 * (k : ℝ)) < _) (sq_nonneg β)
    have hpull : μ.real (E i) ≤ μπ.real {z : Fin k → ℝ | 4 * (k : ℝ) < S z} := by
      calc μ.real (E i)
          ≤ μ.real ((fun W ↦ Ri * W) ⁻¹' E_H) := measureReal_mono hE_sub
        _ = (scaledGaussianMatrix 1 k s).real E_H := by
            rw [← hmap_Ri, Measure.real_def, Measure.real_def,
              Measure.map_apply (measurable_mul_left_matrix (k := k) Ri) hE_H_meas]
        _ = (stdGaussianMatrix 1 k).real ((fun G : Matrix (Fin 1) (Fin k) ℝ ↦ s • G) ⁻¹' E_H) := by
            rw [scaledGaussianMatrix_def, Measure.real_def, Measure.real_def,
              Measure.map_apply (measurable_smul_matrix s) hE_H_meas]
        _ ≤ (stdGaussianMatrix 1 k).real
              ((fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun j : Fin k ↦ H 0 j) ⁻¹'
                {z : Fin k → ℝ | 4 * (k : ℝ) < S z}) := measureReal_mono hE_pre_S
        _ = μπ.real {z : Fin k → ℝ | 4 * (k : ℝ) < S z} := by
            rw [← hmp_row.map_eq, Measure.real_def, Measure.real_def,
              Measure.map_apply hmp_row.measurable (measurableSet_lt measurable_const hS_meas)]
    refine hpull.trans ?_
    have hcheb_sub : {z : Fin k → ℝ | 4 * (k : ℝ) < S z} ⊆
        {z : Fin k → ℝ | (3 * (k : ℝ)) ^ 2 ≤ (S z - ∫ y, S y ∂μπ) ^ 2} := by
      intro z hz; simp only [Set.mem_ofPred_eq, hS_mean] at hz ⊢; nlinarith
    refine (measureReal_mono hcheb_sub).trans ?_
    refine (chebyshev_measureReal_sq_ge_le hS_mem hS_meas (by positivity)).trans_eq ?_
    rw [hS_var]; field_simp [hk_pos.ne']; norm_num
  calc ∑ i ∈ (Finset.univ : Finset (Fin n)), μ.real (E i)
      ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)), 2 / (9 * (k : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = 2 * (n : ℝ) / (9 * (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end NetAndRowTail

/-! ### Section 3. Directional Quadratic Lower Tail Bound -/

section DirectionalTail

private theorem measurePreserving_col_scaledGaussianMatrix (r : ℕ) (σ : ℝ) :
    MeasurePreserving
      (fun y : Fin r → ℝ ↦ Matrix.of fun (a : Fin r) (_ : Fin 1) ↦ σ * y a)
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
      (scaledGaussianMatrix r 1 σ) := by
  let e : Fin r ≃ Fin r × Fin 1 := (Equiv.prodUnique (Fin r) (Fin 1)).symm
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin 1 ↦ ℝ) e)
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin r × Fin 1 ↦ gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin r × Fin 1 ↦ gaussianReal 0 1) e
  have h2 : MeasurePreserving
      (fun x : Fin r × Fin 1 → ℝ ↦ Matrix.of fun i j ↦ x (i, j))
      (Measure.pi fun _ : Fin r × Fin 1 ↦ gaussianReal 0 1)
      (stdGaussianMatrix r 1) :=
    measurePreserving_of_pi_stdGaussianMatrix r 1
  have h3 : MeasurePreserving
      (fun G : Matrix (Fin r) (Fin 1) ℝ ↦ σ • G)
      (stdGaussianMatrix r 1)
      (scaledGaussianMatrix r 1 σ) :=
    ⟨measurable_smul_matrix σ, (scaledGaussianMatrix_def r 1 σ).symm⟩
  have hmeas : Measurable
      (fun y : Fin r → ℝ ↦ Matrix.of fun (a : Fin r) (_ : Fin 1) ↦ σ * y a) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (measurable_pi_apply a)
  refine (h3.comp (h2.comp h1)).congr hmeas (ae_of_all _ fun y ↦ ?_)
  ext a j
  fin_cases j
  simp [Matrix.smul_apply, smul_eq_mul, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e]

private theorem measurePreserving_cols_scaledGaussianMatrix (r k : ℕ) (σ : ℝ) :
    MeasurePreserving
      (fun x : Fin k → (Fin r → ℝ) ↦ Matrix.of fun a j ↦ σ * x j a)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
      (scaledGaussianMatrix r k σ) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin r) ↦ ℝ)).symm
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Σ _ : Fin k, Fin r ↦ gaussianReal 0 1) :=
    (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin k) (_ : Fin r) ↦ gaussianReal 0 1)).symm
  let e : (Σ _ : Fin k, Fin r) ≃ Fin r × Fin k :=
    (Equiv.sigmaEquivProd (Fin k) (Fin r)).trans (Equiv.prodComm (Fin k) (Fin r))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin k ↦ ℝ) e)
      (Measure.pi fun _ : Σ _ : Fin k, Fin r ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin r × Fin k ↦ gaussianReal 0 1) e
  have h3 : MeasurePreserving
      (fun z : Fin r × Fin k → ℝ ↦ Matrix.of fun a j ↦ z (a, j))
      (Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1)
      (stdGaussianMatrix r k) :=
    measurePreserving_of_pi_stdGaussianMatrix r k
  have h4 : MeasurePreserving
      (fun G : Matrix (Fin r) (Fin k) ℝ ↦ σ • G)
      (stdGaussianMatrix r k)
      (scaledGaussianMatrix r k σ) :=
    ⟨measurable_smul_matrix σ, (scaledGaussianMatrix_def r k σ).symm⟩
  have hmeas : Measurable (fun x : Fin k → (Fin r → ℝ) ↦ Matrix.of fun a j ↦ σ * x j a) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply a).comp (measurable_pi_apply j))
  refine (h4.comp (h3.comp (h2.comp h1))).congr hmeas (ae_of_all _ fun x ↦ ?_)
  ext a j
  change σ * ((MeasurableEquiv.piCongrLeft (fun _ : Fin r × Fin k ↦ ℝ) e)
    ((MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin r) ↦ ℝ)).symm x) (a, j)) = σ * x j a
  rfl

private theorem integral_row_mul_pow_four_scaledGaussianMatrix {n r : ℕ} (hr : 1 ≤ r)
    {β : ℝ} (hβ : 0 < β) {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : ∀ i : Fin n, ‖WithLp.toLp 2 (A i)‖ ≤ β * Real.sqrt r) (i : Fin n) :
    ∫ W : Matrix (Fin r) (Fin 1) ℝ, ((A * W) i 0) ^ 4
      ∂(scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹) ≤ 3 * β ^ 4 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let s : ℝ := (Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 (A i)‖
  have hs_le : s ≤ β := by
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    calc s ≤ (Real.sqrt r)⁻¹ * (β * Real.sqrt r) := mul_le_mul_of_nonneg_left (hA i) (by positivity)
      _ = β := by field_simp [hsq_pos.ne']
  let Ri : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ ↦ A i
  have hmap_Ri := map_row_mul_scaledGaussianMatrix (k := 1) hr A i
  have hmp_entry : MeasurePreserving (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
      (stdGaussianMatrix 1 1) (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).comp
      (measurePreserving_entry_stdGaussianMatrix 1 1)
  have hcont_M : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M 0 0) ^ 4) :=
    ((continuous_apply 0).comp (continuous_apply 0)).pow 4
  have hcont_t : Continuous (fun t : ℝ ↦ (s * t) ^ 4) := (continuous_const.mul continuous_id).pow 4
  have hint_eq : ∫ W : Matrix (Fin r) (Fin 1) ℝ, ((A * W) i 0) ^ 4
      ∂(scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹) = s ^ 4 * 3 := by
    calc ∫ W : Matrix (Fin r) (Fin 1) ℝ, ((A * W) i 0) ^ 4
          ∂(scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹)
        = ∫ W : Matrix (Fin r) (Fin 1) ℝ, ((Ri * W) 0 0) ^ 4
            ∂(scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹) :=
          integral_congr_ae (ae_of_all _ fun W ↦ by simp [Ri, Matrix.mul_apply])
      _ = ∫ M : Matrix (Fin 1) (Fin 1) ℝ, (M 0 0) ^ 4
            ∂((scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹).map (fun W ↦ Ri * W)) :=
          (integral_map (measurable_mul_left_matrix (k := 1) Ri).aemeasurable
            hcont_M.aestronglyMeasurable).symm
      _ = ∫ G : Matrix (Fin 1) (Fin 1) ℝ, ((s • G) 0 0) ^ 4 ∂(stdGaussianMatrix 1 1) := by
          rw [hmap_Ri, scaledGaussianMatrix_def]
          exact integral_map (measurable_smul_matrix s).aemeasurable hcont_M.aestronglyMeasurable
      _ = ∫ t : ℝ, (s * t) ^ 4 ∂(gaussianReal 0 1) := by
          rw [← hmp_entry.map_eq, integral_map hmp_entry.measurable.aemeasurable
            hcont_t.aestronglyMeasurable]; rfl
      _ = s ^ 4 * ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
      _ = s ^ 4 * 3 := by
          have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
            simpa using integral_sub_pow_four_gaussianReal 0 1
          rw [h4]
  rw [hint_eq]
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ s) hs_le 4]

/-- **Directional quadratic lower tail bound**: for `2 ≤ n`, `1 ≤ r`, `1 ≤ k`, a data matrix
`A : Matrix (Fin n) (Fin r) ℝ` satisfying `HasNonDegenerateDataRows α β δA A`, and any unit
vector `v : EuclideanSpace ℝ (Fin n)` (`‖v‖ = 1`), under `W ~ scaledGaussianMatrix r k (√r)⁻¹`,
the probability that `‖((A * W).reluMatrix)ᵀ v‖² < k * reluGramMinConst n α δA / 2` is at most
`12 * n ^ 2 * β ^ 4 / (k * reluGramMinConst n α δA ^ 2)`. -/
theorem measureReal_reluFeature_dir_quad_lt_le {n r k : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {α β δA : ℝ} {A : Matrix (Fin n) (Fin r) ℝ} (hA : HasNonDegenerateDataRows α β δA A)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).real
        {W | ‖((A * W).reluMatrix)ᵀ.toEuclideanLin v‖ ^ 2 <
          (k : ℝ) * reluGramMinConst n α δA / 2} ≤
      12 * (n : ℝ) ^ 2 * β ^ 4 / ((k : ℝ) * reluGramMinConst n α δA ^ 2) := by
  have hα : 0 < α := (hasNonDegenerateDataRows_iff.mp hA).1.1
  have hαβ : α ≤ β := (hasNonDegenerateDataRows_iff.mp hA).1.2.1
  have hδA : 0 < δA := (hasNonDegenerateDataRows_iff.mp hA).1.2.2
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hA_row : ∀ i : Fin n, ‖WithLp.toLp 2 (A i)‖ ≤ β * Real.sqrt r :=
    fun i ↦ ((hasNonDegenerateDataRows_iff.mp hA).2.1 i).2
  let cGram : ℝ := reluGramMinConst n α δA
  have hcGram_pos : 0 < cGram := reluGramMinConst_pos (by omega) hα hδA
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let σ : ℝ := (Real.sqrt r)⁻¹
  let ν₀ : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1
  let μ₀ : Measure (Fin k → (Fin r → ℝ)) := Measure.pi fun _ : Fin k ↦ ν₀
  let ψ : (Fin r → ℝ) → Matrix (Fin r) (Fin 1) ℝ := fun y ↦ Matrix.of fun a _ ↦ σ * y a
  let Φ : (Fin k → (Fin r → ℝ)) → Matrix (Fin r) (Fin k) ℝ :=
    fun x ↦ Matrix.of fun a j ↦ σ * x j a
  have hmp_col : MeasurePreserving ψ ν₀ (scaledGaussianMatrix r 1 σ) :=
    measurePreserving_col_scaledGaussianMatrix r σ
  have hmp_cols : MeasurePreserving Φ μ₀ (scaledGaussianMatrix r k σ) :=
    measurePreserving_cols_scaledGaussianMatrix r k σ
  let f : (Fin r → ℝ) → ℝ := fun y ↦ (∑ i : Fin n, v i * max 0 ((A * ψ y) i 0)) ^ 2
  have hf_cont : Continuous f := by
    have hcont_entry (i : Fin n) : Continuous (fun y : Fin r → ℝ ↦ (A * ψ y) i 0) := by
      simp only [Matrix.mul_apply, ψ, Matrix.of_apply]
      exact continuous_finsetSum Finset.univ fun a _ ↦
        continuous_const.mul (continuous_const.mul (continuous_apply a))
    refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).pow 2
    exact continuous_const.mul (continuous_const.max (hcont_entry i))
  let g : Fin n → (Fin r → ℝ) → ℝ := fun i y ↦ (A * ψ y) i 0
  have hg4 (i : Fin n) : MemLp (g i) 4 ν₀ := by
    rw [show g i = fun y ↦ ∑ a : Fin r, (A i a * σ) * y a by
      funext y; simp only [g, Matrix.mul_apply, ψ, Matrix.of_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by ring]
    exact memLp_finsetSum Finset.univ fun a _ ↦
      ((memLp_id_gaussianReal 4).comp_measurePreserving (measurePreserving_eval _ a)).const_mul _
  have hg2 (i : Fin n) : MemLp (fun y ↦ g i y ^ 2) 2 ν₀ := by
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    simpa [sq] using (hg4 i).fun_mul (hg4 i)
  let G : (Fin r → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, g i y ^ 2
  have hG2 : MemLp G 2 ν₀ := memLp_finsetSum Finset.univ fun i _ ↦ hg2 i
  have hv_sq : ∑ i : Fin n, v i ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hf_le_G (y : Fin r → ℝ) : f y ≤ G y := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ v i) (fun i ↦ max 0 (g i y))
    rw [hv_sq, one_mul] at hcs
    refine hcs.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rcases le_total 0 (g i y) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  have hf_mem : MemLp f 2 ν₀ :=
    hG2.mono' hf_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf_le_G y)
  have hf_mean : cGram ≤ ∫ y, f y ∂ν₀ := by
    have hcont_W : Continuous (fun W : Matrix (Fin r) (Fin 1) ℝ ↦
        (∑ i : Fin n, v i * max 0 ((A * W) i 0)) ^ 2) :=
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul <| continuous_const.max
        ((continuous_apply 0).comp ((continuous_apply i).comp
          (continuous_const.matrix_mul continuous_id)))).pow 2
    have heq_int : ∫ y, f y ∂ν₀ =
        ∫ W : Matrix (Fin r) (Fin 1) ℝ, (∑ i : Fin n, v i * max 0 ((A * W) i 0)) ^ 2
          ∂(scaledGaussianMatrix r 1 σ) := by
      rw [← hmp_col.map_eq,
        integral_map hmp_col.measurable.aemeasurable hcont_W.aestronglyMeasurable]
    rw [heq_int]
    have hgram := reluFeatureGram_posDef_of_nonDegenerateDataRows hn hr hA v
    rwa [hv, one_pow, mul_one] at hgram
  have hf_var : Var[f; ν₀] ≤ 3 * (n : ℝ) ^ 2 * β ^ 4 := by
    rw [variance_eq_sub hf_mem]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    have hf2_le (y : Fin r → ℝ) : f y ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, g i y ^ 4 := by
      have h1 : f y ^ 2 ≤ G y ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hf_le_G y) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ g i y ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
      refine h1.trans (hcs.trans_eq ?_)
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hg4_int (i : Fin n) : Integrable (fun y ↦ g i y ^ 4) ν₀ := by
      simpa [show (fun y ↦ g i y ^ 4) = fun y ↦ (g i y ^ 2) ^ 2 by ext y; ring] using
        (hg2 i).integrable_sq
    have hmono : ∫ y, f y ^ 2 ∂ν₀ ≤ ∫ y, (n : ℝ) * ∑ i : Fin n, g i y ^ 4 ∂ν₀ :=
      integral_mono hf_mem.integrable_sq
        (Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ hg4_int i) _) hf2_le
    have hsum_int : ∫ y, (n : ℝ) * ∑ i : Fin n, g i y ^ 4 ∂ν₀ =
        (n : ℝ) * ∑ i : Fin n, ∫ y, g i y ^ 4 ∂ν₀ := by
      rw [integral_const_mul]; congr 1
      exact integral_finsetSum Finset.univ fun i _ ↦ hg4_int i
    have hterm (i : Fin n) : ∫ y, g i y ^ 4 ∂ν₀ ≤ 3 * β ^ 4 := by
      have hcont_W : Continuous (fun W : Matrix (Fin r) (Fin 1) ℝ ↦ ((A * W) i 0) ^ 4) :=
        ((continuous_apply 0).comp ((continuous_apply i).comp
          (continuous_const.matrix_mul continuous_id))).pow 4
      have heq_W : ∫ y, g i y ^ 4 ∂ν₀ =
          ∫ W : Matrix (Fin r) (Fin 1) ℝ, ((A * W) i 0) ^ 4 ∂(scaledGaussianMatrix r 1 σ) := by
        rw [← hmp_col.map_eq,
          integral_map hmp_col.measurable.aemeasurable hcont_W.aestronglyMeasurable]
      rw [heq_W]
      exact integral_row_mul_pow_four_scaledGaussianMatrix hr hβ hA_row i
    refine hmono.trans (hsum_int.trans_le ?_)
    calc (n : ℝ) * ∑ i : Fin n, ∫ y, g i y ^ 4 ∂ν₀
        ≤ (n : ℝ) * ∑ _ : Fin n, (3 * β ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg n)
      _ = 3 * (n : ℝ) ^ 2 * β ^ 4 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  let S : (Fin k → (Fin r → ℝ)) → ℝ := fun x ↦ ∑ j : Fin k, f (x j)
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hf_cont.measurable.comp (measurable_pi_apply j)
  have hS_mem : MemLp S 2 μ₀ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hf_mem.comp_measurePreserving (measurePreserving_eval _ j)
  have hS_mean : (k : ℝ) * cGram ≤ ∫ x, S x ∂μ₀ := by
    have hterm (j : Fin k) : ∫ x, f (x j) ∂μ₀ = ∫ y, f y ∂ν₀ := by
      have hmj := measurePreserving_eval (fun _ : Fin k ↦ ν₀) j
      rw [← (integral_map hmj.measurable.aemeasurable hf_cont.aestronglyMeasurable), hmj.map_eq]
    have hint_S : ∫ x, S x ∂μ₀ = (k : ℝ) * ∫ y, f y ∂ν₀ := by
      calc ∫ x, S x ∂μ₀
          = ∑ j : Fin k, ∫ x, f (x j) ∂μ₀ :=
            integral_finsetSum Finset.univ fun j _ ↦
              (hf_mem.comp_measurePreserving (measurePreserving_eval _ j)).integrable one_le_two
        _ = (k : ℝ) * ∫ y, f y ∂ν₀ := by simp [hterm]
    rw [hint_S]
    exact mul_le_mul_of_nonneg_left hf_mean (Nat.cast_nonneg k)
  have hS_var : Var[S; μ₀] ≤ 3 * (k : ℝ) * (n : ℝ) ^ 2 * β ^ 4 := by
    rw [show S = ∑ j : Fin k, fun x : Fin k → (Fin r → ℝ) ↦ f (x j) by funext x; simp [S],
      variance_sum_pi (fun _ ↦ hf_mem)]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (k : ℝ) * Var[f; ν₀]
        ≤ (k : ℝ) * (3 * (n : ℝ) ^ 2 * β ^ 4) :=
          mul_le_mul_of_nonneg_left hf_var (Nat.cast_nonneg k)
      _ = 3 * (k : ℝ) * (n : ℝ) ^ 2 * β ^ 4 := by ring
  let E_W : Set (Matrix (Fin r) (Fin k) ℝ) :=
    {W | ‖((A * W).reluMatrix)ᵀ.toEuclideanLin v‖ ^ 2 < (k : ℝ) * cGram / 2}
  have hnorm_eq (W : Matrix (Fin r) (Fin k) ℝ) :
      ‖((A * W).reluMatrix)ᵀ.toEuclideanLin v‖ ^ 2 =
        ∑ j : Fin k, (∑ i : Fin n, v i * max 0 ((A * W) i j)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; congr 1
    change ((A * W).reluMatrixᵀ *ᵥ v.ofLp) j = ∑ i : Fin n, v i * max 0 ((A * W) i j)
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.transpose_apply, Matrix.reluMatrix_apply, mul_comm]
  have hE_W_meas : MeasurableSet E_W := by
    have hcont_W : Continuous
        (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖((A * W).reluMatrix)ᵀ.toEuclideanLin v‖ ^ 2) := by
      simp_rw [hnorm_eq]
      refine continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul <| continuous_const.max
          ((continuous_apply j).comp ((continuous_apply i).comp
            (continuous_const.matrix_mul continuous_id)))).pow 2
    exact (isOpen_lt hcont_W continuous_const).measurableSet
  have hpre_eq : Φ ⁻¹' E_W = {x : Fin k → (Fin r → ℝ) | S x < (k : ℝ) * cGram / 2} := by
    ext x; simp only [Set.mem_preimage, E_W, Set.mem_ofPred_eq, hnorm_eq, S, f]; congr! 3 with j i
  have hpull : (scaledGaussianMatrix r k σ).real E_W =
      μ₀.real {x : Fin k → (Fin r → ℝ) | S x < (k : ℝ) * cGram / 2} := by
    rw [← hmp_cols.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply hmp_cols.measurable hE_W_meas, hpre_eq]
  rw [show scaledGaussianMatrix r k (Real.sqrt r)⁻¹ = scaledGaussianMatrix r k σ from rfl, hpull]
  have hcheb_sub : {x : Fin k → (Fin r → ℝ) | S x < (k : ℝ) * cGram / 2} ⊆
      {x : Fin k → (Fin r → ℝ) | ((k : ℝ) * cGram / 2) ^ 2 ≤ (S x - ∫ y, S y ∂μ₀) ^ 2} := by
    intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [show (S x - ∫ y, S y ∂μ₀) ^ 2 = (∫ y, S y ∂μ₀ - S x) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine (measureReal_mono hcheb_sub).trans <|
    (chebyshev_measureReal_sq_ge_le hS_mem hS_meas (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left hS_var (by positivity)).trans_eq ?_
  dsimp only [cGram]; field_simp [hk_pos.ne', hcGram_pos.ne']; ring

end DirectionalTail

/-! ### Section 4. Single-Layer Preservation and Multi-Layer Induction -/

section MultiLayerInduction

private noncomputable def singleLayerNextMinConst (n : ℕ) (α δA : ℝ) : ℝ :=
  Real.sqrt (reluGramMinConst n α δA) / 3

private noncomputable def singleLayerWidthReq (n : ℕ) (α β δA η : ℝ) : ℕ :=
  let cGram := reluGramMinConst n α δA
  let ε := Real.sqrt (cGram / 8) / (2 * β * Real.sqrt n)
  let N := unitSphereNet n ε
  max (Nat.ceil (4 * (n : ℝ) / (9 * η)) + 1)
    (Nat.ceil (24 * (N.card : ℝ) * (n : ℝ) ^ 2 * β ^ 4 / (η * cGram ^ 2)) + 1)

private theorem singleLayerNextMinConst_pos {n : ℕ} (hn : 1 ≤ n) {α δA : ℝ}
    (hα : 0 < α) (hδA : 0 < δA) : 0 < singleLayerNextMinConst n α δA :=
  div_pos (Real.sqrt_pos.mpr (reluGramMinConst_pos hn hα hδA)) (by norm_num)

private theorem singleLayerWidthReq_pos (n : ℕ) (α β δA η : ℝ) :
    1 ≤ singleLayerWidthReq n α β δA η :=
  le_max_of_le_left (Nat.succ_le_succ (Nat.zero_le _))

private theorem measurable_hasNonDegenerateDataRows {n k : ℕ} (α β δA : ℝ) :
    MeasurableSet {B : Matrix (Fin n) (Fin k) ℝ | HasNonDegenerateDataRows α β δA B} := by
  have hrow_toLp (i : Fin n) : Measurable (fun B : Matrix (Fin n) (Fin k) ℝ ↦
      WithLp.toLp 2 (B i)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp
      (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := i) (j := j))
  have hrow_meas (i : Fin n) : Measurable (fun B : Matrix (Fin n) (Fin k) ℝ ↦
      ‖WithLp.toLp 2 (B i)‖) := continuous_norm.measurable.comp (hrow_toLp i)
  have hunit_meas (i : Fin n) : Measurable (fun B : Matrix (Fin n) (Fin k) ℝ ↦
      ‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) := (hrow_meas i).inv.smul (hrow_toLp i)
  have heq : {B : Matrix (Fin n) (Fin k) ℝ | HasNonDegenerateDataRows α β δA B} =
      {B | 0 < α ∧ α ≤ β ∧ 0 < δA} ∩
        (⋂ i : Fin n, {B | α * Real.sqrt k ≤ ‖WithLp.toLp 2 (B i)‖ ∧
          ‖WithLp.toLp 2 (B i)‖ ≤ β * Real.sqrt k}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {B | i ≠ j →
          δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) -
              (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖ ∧
            δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) +
              (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖}) := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      hasNonDegenerateDataRows_iff, and_assoc]
  rw [heq]
  refine ((MeasurableSet.const _).inter (MeasurableSet.iInter fun i ↦
    (measurableSet_le measurable_const (hrow_meas i)).inter
      (measurableSet_le (hrow_meas i) measurable_const))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  by_cases hij : i ≠ j
  · have hsub_eq : {B : Matrix (Fin n) (Fin k) ℝ | i ≠ j →
        δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) -
            (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖ ∧
          δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) +
            (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖} =
        {B | δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) -
            (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖} ∩
          {B | δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) +
            (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖} := by
      ext B; simp [hij]
    rw [hsub_eq]
    exact (measurableSet_le measurable_const
      (continuous_norm.measurable.comp ((hunit_meas i).sub (hunit_meas j)))).inter
      (measurableSet_le measurable_const
        (continuous_norm.measurable.comp ((hunit_meas i).add (hunit_meas j))))
  · have huniv : {B : Matrix (Fin n) (Fin k) ℝ | i ≠ j →
        δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) -
            (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖ ∧
          δA ≤ ‖(‖WithLp.toLp 2 (B i)‖⁻¹ • WithLp.toLp 2 (B i)) +
            (‖WithLp.toLp 2 (B j)‖⁻¹ • WithLp.toLp 2 (B j))‖} = Set.univ := by
      ext B; simp [hij]
    rw [huniv]; exact MeasurableSet.univ

open scoped Matrix.Norms.Frobenius in
private theorem measurable_singularValue_mat {n k : ℕ} (idx : ℕ) :
    Measurable (fun B : Matrix (Fin n) (Fin k) ℝ ↦ B.singularValue idx) := by
  let toEuc : Matrix (Fin n) (Fin k) ℝ → EuclideanSpace ℝ (Fin n × Fin k) :=
    fun B ↦ WithLp.toLp 2 fun p : Fin n × Fin k ↦ B p.1 p.2
  have htoEuc : Measurable toEuc := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2))
  let svEuc : EuclideanSpace ℝ (Fin n × Fin k) → ℝ :=
    fun z ↦ (Matrix.of fun i j ↦ z.ofLp (i, j)).singularValue idx
  have hlip : LipschitzWith 1 svEuc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, svEuc]; rw [Real.dist_eq, dist_eq_norm]
    refine (Matrix.abs_singularValue_sub_le _ _ idx).trans ?_
    let D : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ (x - y).ofLp (i, j)
    rw [show (Matrix.of fun i j ↦ x.ofLp (i, j)) - (Matrix.of fun i j ↦ y.ofLp (i, j)) = D by
      ext i j; rfl]
    refine (Matrix.spectralNorm_le_frobenius_norm D).trans_eq <|
      (sq_eq_sq₀ (norm_nonneg D) (norm_nonneg (x - y))).mp ?_
    have hsq : ‖D‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin k, (D i j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (D i j)).symm
    rw [hsq, EuclideanSpace.norm_sq_eq (x - y), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [D, Real.norm_eq_abs, sq_abs]
  rw [show (fun B : Matrix (Fin n) (Fin k) ℝ ↦ B.singularValue idx) = svEuc ∘ toEuc from
    funext fun B ↦ by dsimp only [Function.comp_apply, svEuc, toEuc]; congr 1]
  exact hlip.continuous.measurable.comp htoEuc

private theorem measurable_reluFeature_singularValue {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (idx : ℕ) :
    Measurable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ((A * W).reluMatrix).singularValue idx) :=
  (measurable_singularValue_mat idx).comp
    (measurable_reluMatrix_mat.comp (measurable_mul_left_matrix A))

private theorem singleLayerNextMinConst_le_two_mul {n : ℕ} (hn : 1 ≤ n)
    {α β δA : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hδA : 0 < δA) :
    singleLayerNextMinConst n α δA ≤ 2 * β := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let δBox : ℝ := min (1 / 2) (δA ^ 2 / (8 * (n : ℝ) ^ 2 * Real.sqrt n))
  let cGauss : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))
  have hδBox_nn : 0 ≤ δBox := by dsimp only [δBox]; positivity
  have hδBox_le : δBox ≤ 1 / 2 := min_le_left _ _
  have hc_nn : 0 ≤ cGauss := by dsimp only [cGauss]; positivity
  have hc_le : cGauss ≤ 1 := by
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpi) (by positivity)).trans
      (by linarith [Real.exp_le_one_iff.mpr (by norm_num : -(9 / 8 : ℝ) ≤ 0)])
  have hpow_le : (2 * δBox * cGauss) ^ n ≤ 1 := pow_le_one₀ (by positivity) <|
    (mul_le_mul (by linarith) hc_le hc_nn zero_le_one).trans_eq (by norm_num)
  have hcube_le : δBox ^ 3 ≤ 1 := pow_le_one₀ hδBox_nn (by linarith)
  have hα_sq : (α / (2 * Real.sqrt n)) ^ 2 ≤ α ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact div_le_self (sq_nonneg α) (by linarith)
  have hcGram_le : reluGramMinConst n α δA ≤ α ^ 2 := by
    rw [reluGramMinConst_def]
    change (2 * δBox * cGauss) ^ n * cGauss * (α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 / 12 ≤ α ^ 2
    have hprod :
        (2 * δBox * cGauss) ^ n * cGauss * (α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 ≤ α ^ 2 := by
      calc _ ≤ 1 * 1 * α ^ 2 * 1 := by gcongr
        _ = α ^ 2 := by ring
    linarith [sq_nonneg α]
  have hsqrt_le : Real.sqrt (reluGramMinConst n α δA) ≤ α :=
    (Real.sqrt_le_sqrt hcGram_le).trans_eq (Real.sqrt_sq hα.le)
  dsimp only [singleLayerNextMinConst]; linarith

open scoped Matrix.Norms.Frobenius in
private theorem spectralNorm_transpose_relu_le {n r k : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (A : Matrix (Fin n) (Fin r) ℝ) (W : Matrix (Fin r) (Fin k) ℝ)
    (hrow : ∀ i : Fin n, ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖ ≤ 2 * β * Real.sqrt k) :
    Matrix.spectralNorm ((A * W).reluMatrix)ᵀ ≤ 2 * β * Real.sqrt (n * k) := by
  rw [Matrix.spectralNorm_transpose]
  refine (Matrix.spectralNorm_le_frobenius_norm _).trans <|
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsq : ‖(A * W).reluMatrix‖ ^ 2 =
      ∑ i : Fin n, ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq]
  rw [hsq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc ∑ i : Fin n, ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖ ^ 2
      ≤ ∑ _ : Fin n, (2 * β * Real.sqrt k) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    _ = (2 * β) ^ 2 * ((n : ℝ) * (k : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg k)]
        ring
    _ = 2 ^ 2 * β ^ 2 * ((n : ℝ) * (k : ℝ)) := by ring

private theorem singleLayer_preservation_prob {n r k : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {α β δA η : ℝ} (hη : 0 < η) {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : HasNonDegenerateDataRows α β δA A) (hk : singleLayerWidthReq n α β δA η ≤ k) :
    1 - η ≤ (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).real
      {W | HasNonDegenerateDataRows (singleLayerNextMinConst n α δA) (2 * β)
          (Real.sqrt 2 * singleLayerNextMinConst n α δA / (2 * β)) ((A * W).reluMatrix) ∧
        singleLayerNextMinConst n α δA * Real.sqrt k ≤
          ((A * W).reluMatrix).singularValue (n - 1)} := by
  have hk1 : 1 ≤ k := (singleLayerWidthReq_pos n α β δA η).trans hk
  have hα : 0 < α := (hasNonDegenerateDataRows_iff.mp hA).1.1
  have hαβ : α ≤ β := (hasNonDegenerateDataRows_iff.mp hA).1.2.1
  have hδA : 0 < δA := (hasNonDegenerateDataRows_iff.mp hA).1.2.2
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hA_row : ∀ i : Fin n, ‖WithLp.toLp 2 (A i)‖ ≤ β * Real.sqrt r :=
    fun i ↦ ((hasNonDegenerateDataRows_iff.mp hA).2.1 i).2
  let cGram : ℝ := reluGramMinConst n α δA
  have hcGram_pos : 0 < cGram := reluGramMinConst_pos (by omega) hα hδA
  let ε : ℝ := Real.sqrt (cGram / 8) / (2 * β * Real.sqrt n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let N := unitSphereNet n ε
  let μ := scaledGaussianMatrix r k (Real.sqrt r)⁻¹
  let α' : ℝ := singleLayerNextMinConst n α δA
  let β' : ℝ := 2 * β
  let δ' : ℝ := Real.sqrt 2 * α' / β'
  have hα'_pos : 0 < α' := singleLayerNextMinConst_pos (by omega) hα hδA
  have hα'_le_β' : α' ≤ β' := singleLayerNextMinConst_le_two_mul (by omega) hα hαβ hδA
  let E_row : Set (Matrix (Fin r) (Fin k) ℝ) :=
    {W | ∃ i : Fin n, 2 * β * Real.sqrt k < ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖}
  let E_u (u : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin r) (Fin k) ℝ) :=
    {W | ‖((A * W).reluMatrix)ᵀ.toEuclideanLin u‖ ^ 2 < (k : ℝ) * cGram / 2}
  let E_net : Set (Matrix (Fin r) (Fin k) ℝ) := ⋃ u ∈ N, E_u u
  let E_good : Set (Matrix (Fin r) (Fin k) ℝ) :=
    {W | HasNonDegenerateDataRows α' β' δ' ((A * W).reluMatrix) ∧
      α' * Real.sqrt k ≤ ((A * W).reluMatrix).singularValue (n - 1)}
  have hE_good_meas : MeasurableSet E_good :=
    ((measurable_hasNonDegenerateDataRows α' β' δ').preimage
      (measurable_reluMatrix_mat.comp (measurable_mul_left_matrix A))).inter
      (measurableSet_le measurable_const (measurable_reluFeature_singularValue A (n - 1)))
  have hcompl_sub : E_goodᶜ ⊆ E_row ∪ E_net := by
    intro W hW; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_row, hnot_net⟩
    have hrow_bd (i : Fin n) : ‖WithLp.toLp 2 ((A * W).reluMatrix i)‖ ≤ 2 * β * Real.sqrt k := by
      by_contra hlt; exact hnot_row ⟨i, not_le.mp hlt⟩
    have hu_bd (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ N) :
        Real.sqrt ((k : ℝ) * cGram / 2) ≤ ‖((A * W).reluMatrix)ᵀ.toEuclideanLin u‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by
        by_contra hlt; exact hnot_net (Set.mem_biUnion hu (not_le.mp hlt))⟩
    have hsv_bd : α' * Real.sqrt k ≤ ((A * W).reluMatrix).singularValue (n - 1) := by
      refine singularValue_ge_of_forall_norm_transpose_mul (by omega : 1 ≤ n) (by positivity)
        ((A * W).reluMatrix) fun v hv ↦ ?_
      obtain ⟨u, hu_mem, hdist⟩ := exists_mem_unitSphereNet_dist_le (by omega : 1 ≤ n) hε_pos hv
      have hdiff_le : ‖((A * W).reluMatrix)ᵀ.toEuclideanLin (v - u)‖ ≤
          Real.sqrt ((k : ℝ) * cGram / 8) := by
        refine (Matrix.norm_toEuclideanLin_le_spectralNorm ((A * W).reluMatrix)ᵀ (v - u)).trans <|
          (mul_le_mul_of_nonneg_left hdist (Matrix.spectralNorm_nonneg _)).trans <|
          (mul_le_mul_of_nonneg_right (spectralNorm_transpose_relu_le hβ.le A W hrow_bd)
            hε_pos.le).trans_eq ?_
        dsimp only [ε]
        rw [Real.sqrt_mul (Nat.cast_nonneg n)]
        calc 2 * β * (Real.sqrt n * Real.sqrt k) * (Real.sqrt (cGram / 8) / (2 * β * Real.sqrt n))
            = Real.sqrt k * Real.sqrt (cGram / 8) := by
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hβ.ne']
          _ = Real.sqrt ((k : ℝ) * cGram / 8) := by
              rw [← Real.sqrt_mul (Nat.cast_nonneg k) (cGram / 8)]; congr 1; ring
      have hrev : ‖((A * W).reluMatrix)ᵀ.toEuclideanLin u‖ -
          ‖((A * W).reluMatrix)ᵀ.toEuclideanLin (v - u)‖ ≤
          ‖((A * W).reluMatrix)ᵀ.toEuclideanLin v‖ := by
        have heq : ((A * W).reluMatrix)ᵀ.toEuclideanLin u =
            ((A * W).reluMatrix)ᵀ.toEuclideanLin v -
              ((A * W).reluMatrix)ᵀ.toEuclideanLin (v - u) := by rw [← map_sub, sub_sub_cancel]
        have htri := norm_sub_le (((A * W).reluMatrix)ᵀ.toEuclideanLin v)
          (((A * W).reluMatrix)ᵀ.toEuclideanLin (v - u))
        rw [← heq] at htri; exact sub_le_iff_le_add.mpr htri
      have hlow_diff : α' * Real.sqrt k ≤
          Real.sqrt ((k : ℝ) * cGram / 2) - Real.sqrt ((k : ℝ) * cGram / 8) := by
        have h8 : Real.sqrt ((k : ℝ) * cGram / 8) = Real.sqrt ((k : ℝ) * cGram / 2) / 2 := by
          rw [show (k : ℝ) * cGram / 8 = ((k : ℝ) * cGram / 2) / 4 by ring,
            Real.sqrt_div (by positivity), show (4 : ℝ) =
              2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have h2 : Real.sqrt ((k : ℝ) * cGram / 2) =
            (Real.sqrt k * Real.sqrt cGram) / Real.sqrt 2 := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg k)]
        rw [h8, h2]; dsimp only [α', singleLayerNextMinConst]
        have hnum : (1 : ℝ) / 3 ≤ 1 / (2 * Real.sqrt 2) :=
          one_div_le_one_div_of_le (by positivity) <|
            (sq_le_sq₀ (by positivity) (by positivity)).mp
              (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
        calc (Real.sqrt cGram / 3) * Real.sqrt k
            = (1 / 3) * (Real.sqrt k * Real.sqrt cGram) := by ring
          _ ≤ (1 / (2 * Real.sqrt 2)) * (Real.sqrt k * Real.sqrt cGram) :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = Real.sqrt k * Real.sqrt cGram / Real.sqrt 2 -
              Real.sqrt k * Real.sqrt cGram / Real.sqrt 2 / 2 := by ring
      exact hlow_diff.trans <| (sub_le_sub (hu_bd u hu_mem) hdiff_le).trans hrev
    exact hW ⟨hasNonDegenerateDataRows_of_singularValue hn hk1 hα'_pos hα'_le_β'
      ((A * W).reluMatrix) hsv_bd hrow_bd, hsv_bd⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hrow_prob : μ.real E_row ≤ η / 2 := by
    refine (measureReal_reluFeature_row_norm_gt_le hr hk1 hβ hA_row).trans ?_
    have hceil : 4 * (n : ℝ) / (9 * η) ≤ k :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.le_succ _).trans (le_trans (le_max_left _ _) hk))
    have hmul : 4 * (n : ℝ) ≤ (k : ℝ) * (9 * η) := (div_le_iff₀ (by positivity)).mp hceil
    exact (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hnet_prob : μ.real E_net ≤ η / 2 := by
    refine (measureReal_biUnion_finset_le N E_u).trans ?_
    refine (Finset.sum_le_sum fun u hu ↦
      measureReal_reluFeature_dir_quad_lt_le hn hr hk1 hA
        (mem_unitSphereNet_norm (by omega) hε_pos hu)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    by_cases hN0 : N.card = 0
    · rw [hN0]; norm_num; positivity
    · have hceil : 24 * (N.card : ℝ) * (n : ℝ) ^ 2 * β ^ 4 / (η * cGram ^ 2) ≤ k :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (Nat.le_succ _).trans (le_trans (le_max_right _ _) hk))
      have hmul : 24 * (N.card : ℝ) * (n : ℝ) ^ 2 * β ^ 4 ≤ (k : ℝ) * (η * cGram ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hceil
      rw [show (N.card : ℝ) * (12 * (n : ℝ) ^ 2 * β ^ 4 / ((k : ℝ) * cGram ^ 2)) =
          (12 * (N.card : ℝ) * (n : ℝ) ^ 2 * β ^ 4) / ((k : ℝ) * cGram ^ 2) by ring,
        div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
  have hcompl_prob : μ.real E_goodᶜ ≤ η :=
    (measureReal_mono hcompl_sub).trans <| (measureReal_union_le E_row E_net).trans (by linarith)
  have hsum := measureReal_add_measureReal_compl (μ := μ) hE_good_meas
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real_def]
  linarith

private theorem hasNonDegenerateDataRows_submatrix_finCongr {n d₀ d₀' : ℕ}
    {cMin cMax δX : ℝ} {X : Matrix (Fin n) (Fin d₀) ℝ}
    (hX : HasNonDegenerateDataRows cMin cMax δX X) (h : d₀' = d₀) :
    HasNonDegenerateDataRows cMin cMax δX (X.submatrix id (finCongr h)) := by
  rw [hasNonDegenerateDataRows_iff] at hX ⊢
  rcases hX with ⟨hconst, hrow, hsep⟩
  have hrow_eq (i : Fin n) :
      ‖WithLp.toLp 2 ((X.submatrix id (finCongr h)) i)‖ = ‖WithLp.toLp 2 (X i)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (finCongr h) _ _ fun j ↦ by simp
  have hpair_eq (s : ℝ) (i j : Fin n) :
      ‖(‖WithLp.toLp 2 ((X.submatrix id (finCongr h)) i)‖⁻¹ •
          WithLp.toLp 2 ((X.submatrix id (finCongr h)) i)) +
        s • (‖WithLp.toLp 2 ((X.submatrix id (finCongr h)) j)‖⁻¹ •
          WithLp.toLp 2 ((X.submatrix id (finCongr h)) j))‖ =
      ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) +
        s • (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (finCongr h) _ _ fun a ↦ by simp [hrow_eq i, hrow_eq j]
  refine ⟨hconst, fun i ↦ by simpa [h, hrow_eq i] using hrow i, fun i j hij ↦ ?_⟩
  have hsub := hpair_eq (-1) i j
  have hadd := hpair_eq 1 i j
  simp only [neg_one_smul, one_smul, ← sub_eq_add_neg] at hsub hadd
  exact ⟨by simpa [hsub] using (hsep i j hij).1, by simpa [hadd] using (hsep i j hij).2⟩

private theorem measurable_fin_snoc {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
      Fin.snoc (α := α) p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
  · rw [show (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
        Fin.snoc (α := α) p.1 p.2 (Fin.last L)) = Prod.snd by
      funext p; exact Fin.snoc_last p.2 p.1]
    exact measurable_snd
  · intro l
    rw [show (fun p : ((a : Fin L) → α a.castSucc) × α (Fin.last L) ↦
        Fin.snoc (α := α) p.1 p.2 l.castSucc) = (Function.eval l ∘ Prod.fst) by
      funext p; exact Fin.snoc_castSucc p.2 p.1 l]
    exact (measurable_pi_apply l).comp measurable_fst

private def splitLastEquiv {L : ℕ} (α : Fin (L + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    ((i : Fin (L + 1)) → α i) ≃ᵐ ((l : Fin L) → α l.castSucc) × α (Fin.last L) where
  toFun W := (fun l ↦ W l.castSucc, W (Fin.last L))
  invFun p := Fin.snoc (α := α) p.1 p.2
  left_inv W := Fin.snoc_init_self W
  right_inv p := Prod.ext (funext fun l ↦ Fin.snoc_castSucc p.2 p.1 l) (Fin.snoc_last p.2 p.1)
  measurable_toFun :=
    (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc).prodMk
      (measurable_pi_apply (Fin.last L))
  measurable_invFun := measurable_fin_snoc

private theorem measurePreserving_splitLast_pi {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (splitLastEquiv α) (Measure.pi μ)
      ((Measure.pi fun l : Fin L ↦ μ l.castSucc).prod (μ (Fin.last L))) := by
  let e := (splitLastEquiv α).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun l : Fin L ↦ s l.castSucc) ×ˢ s (Fin.last L) := by
    ext ⟨w, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    rw [Fin.forall_fin_succ']
    change (∀ l : Fin L, Fin.snoc (α := α) w z l.castSucc ∈ s l.castSucc) ∧
        Fin.snoc (α := α) w z (Fin.last L) ∈ s (Fin.last L) ↔ _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

private theorem measurable_reluFeatureLayer_mat {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    Measurable (fun W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ ↦
      Matrix.reluFeatureLayer X W) := by
  induction L with
  | zero => simp_rw [Matrix.reluFeatureLayer_zero]; exact measurable_const
  | succ L ih =>
    simp_rw [Matrix.reluFeatureLayer_succ]
    have hinit : Measurable
        (fun W : (l : Fin (L + 1)) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ ↦
          Matrix.reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc)) :=
      (ih (dims := fun l ↦ dims l.castSucc) X).comp
        (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc)
    have hmul : Measurable
        (fun W : (l : Fin (L + 1)) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ ↦
          Matrix.reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc) *
            W (Fin.last L)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        Finset.measurable_sum Finset.univ fun a _ ↦
          ((Matrix.measurable_apply (i := i) (j := a)).comp hinit).mul
            ((Matrix.measurable_apply (i := a) (j := j)).comp (measurable_pi_apply (Fin.last L)))
    exact measurable_reluMatrix_mat.comp hmul

private theorem measurable_reluFeatureLayer_goodSet {L n : ℕ} (dims : Fin (L + 1) → ℕ)
    (X₀ : Matrix (Fin n) (Fin (dims 0)) ℝ) (α β δA : ℝ) :
    MeasurableSet
      {W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
        HasNonDegenerateDataRows α β δA (Matrix.reluFeatureLayer X₀ W) ∧
          (1 ≤ L → α * Real.sqrt (dims (Fin.last L)) ≤
            (Matrix.reluFeatureLayer X₀ W).singularValue (n - 1))} := by
  let S₁ : Set ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :=
    {W | HasNonDegenerateDataRows α β δA (Matrix.reluFeatureLayer X₀ W)}
  let S₂ : Set ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :=
    {W | 1 ≤ L → α * Real.sqrt (dims (Fin.last L)) ≤
      (Matrix.reluFeatureLayer X₀ W).singularValue (n - 1)}
  change MeasurableSet (S₁ ∩ S₂)
  refine ((measurable_hasNonDegenerateDataRows α β δA).preimage
    (measurable_reluFeatureLayer_mat X₀)).inter ?_
  by_cases hL : 1 ≤ L
  · rw [show S₂ = {W | α * Real.sqrt (dims (Fin.last L)) ≤
        (Matrix.reluFeatureLayer X₀ W).singularValue (n - 1)} by ext W; simp [S₂, hL]]
    exact measurableSet_le measurable_const
      ((measurable_singularValue_mat (n - 1)).comp (measurable_reluFeatureLayer_mat X₀))
  · rw [show S₂ = Set.univ by ext W; simp [S₂, hL]]
    exact MeasurableSet.univ

private theorem reluFeatureLayer_nonDegenerate_step {M n d₀ : ℕ} (hn : 2 ≤ n) (hd₀ : 1 ≤ d₀)
    {cMin cMax δX : ℝ} (_hcMin : 0 < cMin) (_hcMax : cMin ≤ cMax) (_hδX : 0 < δX)
    {η : ℝ} (hη : 0 < η) (X : Matrix (Fin n) (Fin d₀) ℝ)
    (hX : HasNonDegenerateDataRows cMin cMax δX X) :
    let seq : ℕ → ℝ × ℝ × ℝ := Nat.rec (cMin, cMax, δX)
      fun _ p ↦ (singleLayerNextMinConst n p.1 p.2.2, 2 * p.2.1,
        Real.sqrt 2 * singleLayerNextMinConst n p.1 p.2.2 / (2 * p.2.1))
    let α : ℕ → ℝ := fun l ↦ (seq l).1
    let β : ℕ → ℝ := fun l ↦ (seq l).2.1
    let δA : ℕ → ℝ := fun l ↦ (seq l).2.2
    let WReq : ℕ → ℝ → ℕ := fun l t ↦ singleLayerWidthReq n (α l) (β l) (δA l) t
    ∀ (dims : Fin (M + 1) → ℕ) (hd₀_eq : dims 0 = d₀),
      (∀ l : Fin M, WReq l.1 η ≤ dims l.succ) →
      1 - (M : ℝ) * η ≤
        (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
          {W | HasNonDegenerateDataRows (α M) (β M) (δA M)
              (Matrix.reluFeatureLayer (X.submatrix id (finCongr hd₀_eq)) W) ∧
            (1 ≤ M → α M * Real.sqrt (dims (Fin.last M)) ≤
              (Matrix.reluFeatureLayer
                (X.submatrix id (finCongr hd₀_eq)) W).singularValue (n - 1))} := by
  intro seq α β δA WReq
  induction M with
  | zero =>
    intro dims0 hd₀0 _
    have huniv :
        {W : (l : Fin 0) → Matrix (Fin (dims0 l.castSucc)) (Fin (dims0 l.succ)) ℝ |
          HasNonDegenerateDataRows (α 0) (β 0) (δA 0)
            (Matrix.reluFeatureLayer (X.submatrix id (finCongr hd₀0)) W) ∧
          (1 ≤ 0 → α 0 * Real.sqrt (dims0 (Fin.last 0)) ≤
            (Matrix.reluFeatureLayer
              (X.submatrix id (finCongr hd₀0)) W).singularValue (n - 1))} = Set.univ := by
      ext W; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Matrix.reluFeatureLayer_zero]
      exact ⟨hasNonDegenerateDataRows_submatrix_finCongr hX hd₀0, fun h ↦ absurd h (by omega)⟩
    rw [huniv]; simp [Measure.real_def]
  | succ M ih =>
    intro dimsS hd₀S hdimsS
    let dimsInit : Fin (M + 1) → ℕ := fun l ↦ dimsS l.castSucc
    have hd₀Init : dimsInit 0 = d₀ := hd₀S
    have hdimsInit : ∀ l : Fin M, WReq l.1 η ≤ dimsInit l.succ := fun l ↦ hdimsS l.castSucc
    let X₀ : Matrix (Fin n) (Fin (dimsS 0)) ℝ := X.submatrix id (finCongr hd₀S)
    let μInit := reluHiddenChainMeasure dimsInit (fun l ↦ (Real.sqrt (dimsInit l.castSucc))⁻¹)
    let r := dimsS (Fin.last M).castSucc
    let k := dimsS (Fin.last (M + 1))
    let μLast := scaledGaussianMatrix r k (Real.sqrt r)⁻¹
    have hr : 1 ≤ r := by
      cases M with
      | zero => change 1 ≤ dimsS 0; rw [hd₀S]; exact hd₀
      | succ M' =>
        have hreq := hdimsS ⟨M', by omega⟩
        change WReq M' η ≤ dimsS (Fin.last (M' + 1)).castSucc at hreq
        exact (singleLayerWidthReq_pos n (α M') (β M') (δA M') η).trans hreq
    have hk : WReq M η ≤ k := hdimsS (Fin.last M)
    have hmp := measurePreserving_splitLast_pi (fun l : Fin (M + 1) ↦
      scaledGaussianMatrix (dimsS l.castSucc) (dimsS l.succ) (Real.sqrt (dimsS l.castSucc))⁻¹)
    let GoodInit : Set
        ((l : Fin M) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) :=
      {WInit | HasNonDegenerateDataRows (α M) (β M) (δA M)
          (Matrix.reluFeatureLayer (dims := dimsInit) X₀ WInit) ∧
        (1 ≤ M → α M * Real.sqrt (dimsInit (Fin.last M)) ≤
          (Matrix.reluFeatureLayer (dims := dimsInit) X₀ WInit).singularValue (n - 1))}
    let GoodAll : Set
        (((l : Fin M) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) ×
          Matrix (Fin r) (Fin k) ℝ) :=
      {p | HasNonDegenerateDataRows (α (M + 1)) (β (M + 1)) (δA (M + 1))
          ((Matrix.reluFeatureLayer (dims := dimsInit) X₀ p.1 * p.2).reluMatrix) ∧
        α (M + 1) * Real.sqrt k ≤
          ((Matrix.reluFeatureLayer (dims := dimsInit) X₀ p.1 * p.2).reluMatrix).singularValue
            (n - 1)}
    have hmap_eq : (reluHiddenChainMeasure dimsS
        (fun l ↦ (Real.sqrt (dimsS l.castSucc))⁻¹)).map
          (splitLastEquiv fun l : Fin (M + 1) ↦
            Matrix (Fin (dimsS l.castSucc)) (Fin (dimsS l.succ)) ℝ) = μInit.prod μLast := by
      dsimp only [μInit, μLast]; rw [reluHiddenChainMeasure_def, reluHiddenChainMeasure_def]
      exact hmp.map_eq
    let S_W : Set
        ((l : Fin (M + 1)) → Matrix (Fin (dimsS l.castSucc)) (Fin (dimsS l.succ)) ℝ) :=
      {W | HasNonDegenerateDataRows (α (M + 1)) (β (M + 1)) (δA (M + 1))
          (Matrix.reluFeatureLayer X₀ W) ∧
        (1 ≤ M + 1 → α (M + 1) * Real.sqrt (dimsS (Fin.last (M + 1))) ≤
          (Matrix.reluFeatureLayer X₀ W).singularValue (n - 1))}
    let e := splitLastEquiv fun l : Fin (M + 1) ↦
      Matrix (Fin (dimsS l.castSucc)) (Fin (dimsS l.succ)) ℝ
    have hGoodAll_eq : GoodAll = e.symm ⁻¹' S_W := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, GoodAll, S_W, Matrix.reluFeatureLayer_succ,
        Nat.succ_le_succ (Nat.zero_le M), true_implies]
      have hfst : (fun l : Fin M ↦ e.symm p l.castSucc) = p.1 :=
        funext fun l ↦ @Fin.snoc_castSucc M (fun i : Fin (M + 1) ↦
          Matrix (Fin (dimsS i.castSucc)) (Fin (dimsS i.succ)) ℝ) p.2 p.1 l
      have hsnd : e.symm p (Fin.last M) = p.2 :=
        @Fin.snoc_last M (fun i : Fin (M + 1) ↦
          Matrix (Fin (dimsS i.castSucc)) (Fin (dimsS i.succ)) ℝ) p.2 p.1
      change (HasNonDegenerateDataRows (α (M + 1)) (β (M + 1)) (δA (M + 1))
          ((Matrix.reluFeatureLayer (dims := dimsInit) X₀ p.1 * p.2).reluMatrix) ∧
          α (M + 1) * Real.sqrt k ≤
            ((Matrix.reluFeatureLayer (dims := dimsInit) X₀ p.1 * p.2).reluMatrix).singularValue
              (n - 1)) ↔
        (HasNonDegenerateDataRows (α (M + 1)) (β (M + 1)) (δA (M + 1))
          ((Matrix.reluFeatureLayer (dims := dimsInit) X₀
              (fun l ↦ e.symm p l.castSucc) * e.symm p (Fin.last M)).reluMatrix) ∧
          α (M + 1) * Real.sqrt k ≤
            ((Matrix.reluFeatureLayer (dims := dimsInit) X₀
              (fun l ↦ e.symm p l.castSucc) * e.symm p (Fin.last M)).reluMatrix).singularValue
              (n - 1))
      rw [hfst, hsnd]
    have hGoodAll_meas : MeasurableSet GoodAll := by
      rw [hGoodAll_eq]
      exact (measurable_reluFeatureLayer_goodSet dimsS X₀ (α (M + 1)) (β (M + 1))
        (δA (M + 1))).preimage e.symm.measurable
    have hpull : (reluHiddenChainMeasure dimsS
        (fun l ↦ (Real.sqrt (dimsS l.castSucc))⁻¹)).real S_W =
        (μInit.prod μLast).real GoodAll := by
      have hpre : e ⁻¹' GoodAll = S_W := by
        ext W; rw [Set.mem_preimage, hGoodAll_eq, Set.mem_preimage, e.symm_apply_apply]
      rw [← hmap_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply hmp.measurable hGoodAll_meas, hpre]
    rw [hpull]
    have hGoodInit_meas : MeasurableSet GoodInit :=
      measurable_reluFeatureLayer_goodSet dimsInit X₀ (α M) (β M) (δA M)
    have hbad_sub : GoodAllᶜ ⊆ (GoodInitᶜ ×ˢ Set.univ) ∪ (GoodAllᶜ ∩ (GoodInit ×ˢ Set.univ)) := by
      classical
      exact fun p hp ↦ if h1 : p.1 ∈ GoodInit then Or.inr ⟨hp, ⟨h1, Set.mem_univ _⟩⟩
        else Or.inl ⟨h1, Set.mem_univ _⟩
    have hbad_init : (μInit.prod μLast).real (GoodInitᶜ ×ˢ Set.univ) ≤ (M : ℝ) * η := by
      rw [show (μInit.prod μLast).real (GoodInitᶜ ×ˢ Set.univ) = μInit.real GoodInitᶜ by
        simp [Measure.real_def, Measure.prod_prod]]
      have hih : 1 - (M : ℝ) * η ≤ μInit.real GoodInit := ih dimsInit hd₀Init hdimsInit
      have hsum := measureReal_add_measureReal_compl (μ := μInit) hGoodInit_meas
      have huniv : μInit.real Set.univ = 1 := by simp [Measure.real_def]
      linarith
    have hbad_step : (μInit.prod μLast).real (GoodAllᶜ ∩ (GoodInit ×ˢ Set.univ)) ≤ η := by
      have hmeas_inter : MeasurableSet (GoodAllᶜ ∩ (GoodInit ×ˢ Set.univ)) :=
        hGoodAll_meas.compl.inter (hGoodInit_meas.prod MeasurableSet.univ)
      have hle_enn : (μInit.prod μLast) (GoodAllᶜ ∩ (GoodInit ×ˢ Set.univ)) ≤ ENNReal.ofReal η := by
        rw [Measure.prod_apply hmeas_inter]
        refine (lintegral_mono fun WInit ↦ ?_).trans
          (by rw [lintegral_const, measure_univ, mul_one])
        by_cases hW : WInit ∈ GoodInit
        · let S_step : Set (Matrix (Fin r) (Fin k) ℝ) :=
            {W | HasNonDegenerateDataRows (α (M + 1)) (β (M + 1)) (δA (M + 1))
                ((Matrix.reluFeatureLayer (dims := dimsInit) X₀ WInit * W).reluMatrix) ∧
              α (M + 1) * Real.sqrt k ≤
                ((Matrix.reluFeatureLayer (dims := dimsInit) X₀ WInit *
                  W).reluMatrix).singularValue (n - 1)}
          rw [show Prod.mk WInit ⁻¹' (GoodAllᶜ ∩ (GoodInit ×ˢ Set.univ)) = S_stepᶜ by
            ext W; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_prod,
              Set.mem_univ, and_true, hW, GoodAll, S_step, Set.mem_ofPred_eq]]
          have hprob := singleLayer_preservation_prob hn hr hη hW.1 hk
          have hstep_meas : MeasurableSet S_step :=
            ((measurable_hasNonDegenerateDataRows (α (M + 1)) (β (M + 1)) (δA (M + 1))).preimage
              (measurable_reluMatrix_mat.comp (measurable_mul_left_matrix _))).inter
              (measurableSet_le measurable_const (measurable_reluFeature_singularValue _ (n - 1)))
          have hsum := measureReal_add_measureReal_compl (μ := μLast) hstep_meas
          have huniv : μLast.real Set.univ = 1 := by simp [Measure.real_def]
          have hcompl_le : μLast.real S_stepᶜ ≤ η := by
            dsimp only [α, β, δA, seq, S_step] at hprob ⊢; linarith
          rw [← ENNReal.ofReal_toReal (measure_ne_top μLast _), ← Measure.real_def]
          exact ENNReal.ofReal_le_ofReal hcompl_le
        · rw [show Prod.mk WInit ⁻¹' (GoodAllᶜ ∩ (GoodInit ×ˢ Set.univ)) = ∅ by
            ext W; simp [hW], measure_empty]
          exact bot_le
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
        (ENNReal.toReal_ofReal hη.le)
    have hbad_all : (μInit.prod μLast).real GoodAllᶜ ≤ ((M + 1 : ℕ) : ℝ) * η := by
      refine (measureReal_mono hbad_sub).trans <| (measureReal_union_le _ _).trans ?_
      push_cast; linarith
    have hsum := measureReal_add_measureReal_compl (μ := μInit.prod μLast) hGoodAll_meas
    have huniv : (μInit.prod μLast).real Set.univ = 1 := by simp [Measure.real_def]
    linarith

/-- **Multi-sample (`n ≥ 2`) unconditional rectified feature singular-value concentration**:
for every `1 ≤ L`, `(cMin, cMax, δX)`, and `2 ≤ n`, there exist a positive constant `cAlpha`
(depending only on `L, n, cMin, cMax, δX`) and a width threshold `WMin : ℝ → ℕ` such that for
all `1 ≤ d₀`, `δ ∈ (0, 1)`, data matrix `X : Matrix (Fin n) (Fin d₀) ℝ` satisfying
`HasNonDegenerateDataRows cMin cMax δX X`, and dimension tuple `dims` with `hd₀ : dims 0 = d₀`
and `WMin δ ≤ dims l.succ`, the `(n - 1)`-st singular value of `Matrix.reluFeatureLayer`
is at least `cAlpha * √(dims (Fin.last L))` with probability at least `1 - δ`. -/
theorem nguyenReluFeatureSingularValue_ge_two (L : ℕ) (hL : 1 ≤ L) (cMin cMax δX : ℝ)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (cAlpha : ℝ) (WMin : ℝ → ℕ), 0 < cAlpha ∧
      ∀ (d₀ : ℕ), 1 ≤ d₀ →
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (X : Matrix (Fin n) (Fin d₀) ℝ), HasNonDegenerateDataRows cMin cMax δX X →
      ∀ (dims : Fin (L + 1) → ℕ) (hd₀ : dims 0 = d₀),
        (∀ l : Fin L, WMin δ ≤ dims l.succ) →
        1 - δ ≤
          (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
            {W | cAlpha * Real.sqrt (dims (Fin.last L)) ≤
              (Matrix.reluFeatureLayer (X.submatrix id (finCongr hd₀)) W).singularValue
                (n - 1)} := by
  by_cases hvalid : 0 < cMin ∧ cMin ≤ cMax ∧ 0 < δX
  · rcases hvalid with ⟨hcMin, hcMax, hδX⟩
    let seq : ℕ → ℝ × ℝ × ℝ := Nat.rec (cMin, cMax, δX)
      fun _ p ↦ (singleLayerNextMinConst n p.1 p.2.2, 2 * p.2.1,
        Real.sqrt 2 * singleLayerNextMinConst n p.1 p.2.2 / (2 * p.2.1))
    let α : ℕ → ℝ := fun l ↦ (seq l).1
    let β : ℕ → ℝ := fun l ↦ (seq l).2.1
    let δA : ℕ → ℝ := fun l ↦ (seq l).2.2
    let WReq : ℕ → ℝ → ℕ := fun l t ↦ singleLayerWidthReq n (α l) (β l) (δA l) t
    have hpos (l : ℕ) : 0 < α l ∧ α l ≤ β l ∧ 0 < δA l := by
      induction l with
      | zero => exact ⟨hcMin, hcMax, hδX⟩
      | succ l ih =>
        rcases ih with ⟨hα, hαβ, hδ⟩
        have hα' := singleLayerNextMinConst_pos (by omega : 1 ≤ n) hα hδ
        have hβ_pos : 0 < β l := lt_of_lt_of_le hα hαβ
        exact ⟨hα', singleLayerNextMinConst_le_two_mul (by omega : 1 ≤ n) hα hαβ hδ,
          by dsimp only [α, β, δA, seq]; positivity⟩
    let WMin : ℝ → ℕ := fun δ ↦ (Finset.univ : Finset (Fin L)).sup fun l ↦ WReq l.1 (δ / L)
    refine ⟨α L, WMin, (hpos L).1, fun d₀ hd₀ δ hδ0 _ X hX dims hd₀_eq hWMin ↦ ?_⟩
    have hWReq : ∀ l : Fin L, WReq l.1 (δ / L) ≤ dims l.succ := fun l ↦
      (Finset.le_sup (f := fun l : Fin L ↦ WReq l.1 (δ / L)) (Finset.mem_univ l)).trans (hWMin l)
    have hstep := reluFeatureLayer_nonDegenerate_step (M := L) hn hd₀ hcMin hcMax hδX
      (div_pos hδ0 (Nat.cast_pos.mpr hL)) X hX dims hd₀_eq hWReq
    rw [mul_div_cancel₀ δ (by positivity)] at hstep
    exact hstep.trans <| measureReal_mono fun _ hW ↦ hW.2 hL
  · refine ⟨1, fun _ ↦ 1, zero_lt_one, fun _ _ _ _ _ _ hX ↦
      False.elim (hvalid (hasNonDegenerateDataRows_iff.mp hX).1)⟩

/-- **Quynh Nguyen's Lemma 3.3 (Deep ReLU Feature Minimum Singular Value Concentration)**:
for every depth `L : ℕ` and data parameters `cMin cMax δX : ℝ`,
`ProbabilityTheory.NguyenReluFeatureSingularValueHypothesis L cMin cMax δX` holds unconditionally
under standard Lean axioms. -/
theorem nguyenReluFeatureSingularValue (L : ℕ) (cMin cMax δX : ℝ) :
    NguyenReluFeatureSingularValueHypothesis L cMin cMax δX := by
  rw [nguyenReluFeatureSingularValueHypothesis_iff]
  intro hL
  have h1 := nguyenReluFeatureSingularValue_one L cMin cMax δX
  let c1 : ℝ := h1.choose
  let W1 : ℝ → ℕ := h1.choose_spec.choose
  have hspec1 := h1.choose_spec.choose_spec.2
  let cAlpha : ℕ → ℝ := fun n ↦ if n = 1 then c1 else if h2 : 2 ≤ n then
    (nguyenReluFeatureSingularValue_ge_two L hL cMin cMax δX n h2).choose else 1
  let WMin : ℕ → ℝ → ℕ := fun n δ ↦ if n = 1 then W1 δ else if h2 : 2 ≤ n then
    (nguyenReluFeatureSingularValue_ge_two L hL cMin cMax δX n h2).choose_spec.choose δ else 1
  refine ⟨cAlpha, WMin, fun n ↦ ?_, fun n d₀ hn1 hd₀ δ hδ0 hδ1 X hX dims hd₀_eq hWMin ↦ ?_⟩
  · by_cases hn1 : n = 1
    · simpa [cAlpha, hn1, c1] using h1.choose_spec.choose_spec.1
    · by_cases hn2 : 2 ≤ n
      · simp only [cAlpha, hn1, ↓reduceIte, hn2, ↓reduceDIte]
        exact
          (nguyenReluFeatureSingularValue_ge_two L hL cMin cMax δX n hn2).choose_spec.choose_spec.1
      · simp [cAlpha, hn1, hn2]
  · by_cases hneq1 : n = 1
    · subst hneq1; simp only [cAlpha, WMin, ↓reduceIte] at hWMin ⊢
      exact hspec1 d₀ hd₀ δ hδ0 hδ1 X hX dims hd₀_eq hWMin
    · have hn2 : 2 ≤ n := by omega
      simp only [cAlpha, WMin, hneq1, ↓reduceIte, hn2, ↓reduceDIte] at hWMin ⊢
      exact
        (nguyenReluFeatureSingularValue_ge_two L hL cMin cMax δX n hn2).choose_spec.choose_spec.2
          d₀ hd₀ δ hδ0 hδ1 X hX dims hd₀_eq hWMin

end MultiLayerInduction

end ProbabilityTheory
