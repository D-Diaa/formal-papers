module

public import PaperLib.Probability.RandomMatrix.ReluFeatureGram

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Deep Rectified Linear Feature Matrices: Expected ReLU Gram Positive-Definiteness

Under standard Lean axioms, this module establishes row-space compression and deterministic
expected ReLU Gram positive-definiteness (`n ≥ 2`) for rectified linear (`max 0`) feature
matrices, providing the spectral lower-bound ingredient toward
`ProbabilityTheory.NguyenReluFeatureSingularValueHypothesis` from
`PaperLib.Probability.RandomMatrix.ReluFeatureGram` (while single-layer concentration and
multi-layer induction live in a companion module):

1. **Row-space compression (`m ≤ n`)**: any `n × r` data matrix with pairwise non-parallel rows
   has row span of dimension `2 ≤ m ≤ n`; projecting Gaussian columns onto an orthonormal basis
   of the row span reduces the `r`-dimensional layer to an `m`-dimensional one with identical law
   and preserved row norms and angular separation.
2. **Deterministic ReLU Gram positive-definiteness**: via a quantitative margin vector in the
   orthogonal complement of the dominant row direction and Gaussian density lower bounds on a
   Cartesian box around it, the expected single-column ReLU Gram matrix satisfies a uniform lower
   spectral bound `reluGramMinConst n α δA > 0` depending only on `(n, α, δA)`.

## Main declarations

* `ProbabilityTheory.reluGramMinConst`, `ProbabilityTheory.reluGramMinConst_def`,
  `ProbabilityTheory.reluGramMinConst_pos`.
* `ProbabilityTheory.reluFeatureGram_posDef_of_nonDegenerateDataRows`.
-/

public section

open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

open MeasureTheory Real TauCeti.Probability

/-! ### Section 1. Spectral Constant and Row-Space Compression -/

section SpectralConstant

/-- Explicit positive lower bound on the expected single-column ReLU Gram quadratic form for `n`
non-degenerate rows of norm at least `α` and pairwise angular separation at least `δA`. -/
noncomputable def reluGramMinConst (n : ℕ) (α δA : ℝ) : ℝ :=
  let δBox : ℝ := min (1 / 2) (δA ^ 2 / (8 * (n : ℝ) ^ 2 * Real.sqrt n))
  let cGauss : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))
  (2 * δBox * cGauss) ^ n * cGauss * (α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 / 12

/-- Definitional expansion of `ProbabilityTheory.reluGramMinConst`. -/
theorem reluGramMinConst_def (n : ℕ) (α δA : ℝ) :
    reluGramMinConst n α δA =
      let δBox : ℝ := min (1 / 2) (δA ^ 2 / (8 * (n : ℝ) ^ 2 * Real.sqrt n))
      let cGauss : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))
      (2 * δBox * cGauss) ^ n * cGauss * (α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 / 12 := by
  rw [reluGramMinConst]

/-- Positivity of `ProbabilityTheory.reluGramMinConst` for `1 ≤ n`, `0 < α`, and `0 < δA`. -/
theorem reluGramMinConst_pos {n : ℕ} (hn : 1 ≤ n) {α δA : ℝ} (hα : 0 < α) (hδ : 0 < δA) :
    0 < reluGramMinConst n α δA := by
  rw [reluGramMinConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδBox : 0 < min (1 / 2 : ℝ) (δA ^ 2 / (8 * (n : ℝ) ^ 2 * Real.sqrt n)) :=
    lt_min (by norm_num) (by positivity)
  have hcGauss : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ)) := by positivity
  positivity

end SpectralConstant

section RowSpaceCompression

private theorem unit_row_norm_eq_one {n r : ℕ} {α β δA : ℝ}
    {A : Matrix (Fin n) (Fin r) ℝ} (hr : 1 ≤ r) (hA : HasNonDegenerateDataRows α β δA A)
    (i : Fin n) :
    ‖‖WithLp.toLp 2 (A i)‖⁻¹ • WithLp.toLp 2 (A i)‖ = 1 := by
  have hpos : 0 < ‖WithLp.toLp 2 (A i)‖ := by
    have hα := (hasNonDegenerateDataRows_iff.mp hA).1.1
    have hlow := ((hasNonDegenerateDataRows_iff.mp hA).2.1 i).1
    have hr_pos : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    exact lt_of_lt_of_le (mul_pos hα hr_pos) hlow
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private theorem compressed_row_span_finrank_bounds {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {α β δA : ℝ} {A : Matrix (Fin n) (Fin r) ℝ} (hA : HasNonDegenerateDataRows α β δA A) :
    2 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i ↦ WithLp.toLp 2 (A i)))) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i ↦ WithLp.toLp 2 (A i)))) ≤ n := by
  let x : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦ WithLp.toLp 2 (A i)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ (Set.range x)
  let m : ℕ := Module.finrank ℝ V
  have hmn : m ≤ n := by
    refine (finrank_span_le_card (R := ℝ) (Set.range x)).trans ?_
    simpa [Set.toFinset_range] using (Finset.card_image_le (s := Finset.univ) (f := x))
  have hx_mem (i : Fin n) : x i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m ≤ 1 := by omega
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let u₀ : EuclideanSpace ℝ (Fin r) := ‖x i₀‖⁻¹ • x i₀
    let u₁ : EuclideanSpace ℝ (Fin r) := ‖x i₁‖⁻¹ • x i₁
    have hu₀_norm : ‖u₀‖ = 1 := unit_row_norm_eq_one hr hA i₀
    have hu₁_norm : ‖u₁‖ = 1 := unit_row_norm_eq_one hr hA i₁
    have hu₀_mem : u₀ ∈ V := V.smul_mem _ (hx_mem i₀)
    have hu₁_mem : u₁ ∈ V := V.smul_mem _ (hx_mem i₁)
    have hu₀_ne : u₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hspan_eq : Submodule.span ℝ ({u₀} : Set (EuclideanSpace ℝ (Fin r))) = V := by
      refine Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_mem)) ?_
      rw [finrank_span_singleton hu₀_ne]
      exact hm1
    have hu₁_span : u₁ ∈ Submodule.span ℝ ({u₀} : Set (EuclideanSpace ℝ (Fin r))) :=
      hspan_eq.symm ▸ hu₁_mem
    rcases Submodule.mem_span_singleton.mp hu₁_span with ⟨c, hc⟩
    have hc_abs : |c| = 1 := by
      have h1 : ‖c • u₀‖ = 1 := hc.symm ▸ hu₁_norm
      rwa [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one] at h1
    have hδ_pos := (hasNonDegenerateDataRows_iff.mp hA).1.2.2
    have hsep := (hasNonDegenerateDataRows_iff.mp hA).2.2 i₀ i₁ hi01
    rcases abs_eq zero_le_one |>.mp hc_abs with rfl | rfl
    · have heq : u₀ - u₁ = 0 := by rw [← hc, one_smul, sub_self]
      have h0 : δA ≤ 0 := by simpa [u₀, u₁, x, heq] using hsep.1
      linarith
    · have heq : u₀ + u₁ = 0 := by rw [← hc, neg_one_smul, add_neg_cancel]
      have h0 : δA ≤ 0 := by simpa [u₀, u₁, x, heq] using hsep.2
      linarith
  exact ⟨hm2, hmn⟩

private theorem compressed_matrix_exists {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {α β δA : ℝ} {A : Matrix (Fin n) (Fin r) ℝ} (hA : HasNonDegenerateDataRows α β δA A) :
    ∃ (m : ℕ), ∃ (Q : Matrix (Fin r) (Fin m) ℝ) (Btilde : Matrix (Fin n) (Fin m) ℝ),
      2 ≤ m ∧ m ≤ n ∧ Qᵀ * Q = 1 ∧ (A * Q) * Qᵀ = A ∧
        Btilde = (Real.sqrt r)⁻¹ • (A * Q) ∧
        (∀ i : Fin n, α ≤ ‖WithLp.toLp 2 (Btilde i)‖ ∧ ‖WithLp.toLp 2 (Btilde i)‖ ≤ β) ∧
        (∀ i j : Fin n, i ≠ j →
          δA ≤ ‖(‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)) -
              (‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j))‖ ∧
            δA ≤ ‖(‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)) +
              (‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j))‖) := by
  let x : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦ WithLp.toLp 2 (A i)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ (Set.range x)
  let m : ℕ := Module.finrank ℝ V
  obtain ⟨hm2, hmn⟩ := compressed_row_span_finrank_bounds hn hr hA
  have hx_mem (i : Fin n) : x i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  let b := stdOrthonormalBasis ℝ V
  let Q : Matrix (Fin r) (Fin m) ℝ := Matrix.of fun a j ↦ (b j : EuclideanSpace ℝ (Fin r)).ofLp a
  have hQ_orth : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
    have hinner : ∑ a : Fin r, (b j₁ : EuclideanSpace ℝ (Fin r)).ofLp a *
        (b j₂ : EuclideanSpace ℝ (Fin r)).ofLp a =
        ⟪(b j₁ : EuclideanSpace ℝ (Fin r)), (b j₂ : EuclideanSpace ℝ (Fin r))⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [star_trivial, mul_comm]
    rw [hinner]
    change ⟪b j₁, b j₂⟫_ℝ = _
    rw [(orthonormal_iff_ite.mp b.orthonormal) j₁ j₂]
  have hAQ_repr (i : Fin n) (j : Fin m) :
      (A * Q) i j = b.repr ⟨x i, hx_mem i⟩ j := by
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪(b j : EuclideanSpace ℝ (Fin r)), x i⟫_ℝ = (A * Q) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Q, x, Matrix.of_apply, star_trivial]
  have hAQQ : (A * Q) * Qᵀ = A := by
    ext i a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hAQ_repr]
    have hsum := b.sum_repr ⟨x i, hx_mem i⟩
    have hval := congrArg (fun z : V ↦ (z : EuclideanSpace ℝ (Fin r)).ofLp a) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    simpa only [Q, Matrix.of_apply, x, WithLp.ofLp_toLp] using hval
  have hgram : (A * Q) * (A * Q)ᵀ = A * Aᵀ := by
    calc (A * Q) * (A * Q)ᵀ = (A * Q) * (Qᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
      _ = ((A * Q) * Qᵀ) * Aᵀ := by rw [← Matrix.mul_assoc (A * Q) Qᵀ Aᵀ]
      _ = A * Aᵀ := by rw [hAQQ]
  let Btilde : Matrix (Fin n) (Fin m) ℝ := (Real.sqrt r)⁻¹ • (A * Q)
  have hr_pos : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hBtilde_inner (i j : Fin n) :
      ⟪WithLp.toLp 2 (Btilde i), WithLp.toLp 2 (Btilde j)⟫_ℝ =
        (r : ℝ)⁻¹ * ⟪x i, x j⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    have hmul : ∑ k : Fin m, Btilde i k * Btilde j k = (r : ℝ)⁻¹ * ∑ a : Fin r, A i a * A j a := by
      have h1 : ∑ k : Fin m, (A * Q) i k * (A * Q) j k = ∑ a : Fin r, A i a * A j a := by
        have hij := congrFun (congrFun hgram i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at hij
        simpa only [Matrix.transpose_apply] using hij
      calc ∑ k : Fin m, Btilde i k * Btilde j k
          = ((Real.sqrt r)⁻¹) ^ 2 * ∑ k : Fin m, (A * Q) i k * (A * Q) j k := by
            simp only [Btilde, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (r : ℝ)⁻¹ * ∑ a : Fin r, A i a * A j a := by
            rw [h1, inv_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    rw [dotProduct, dotProduct]
    simp only [star_trivial, x]
    calc ∑ k : Fin m, Btilde j k * Btilde i k
        = ∑ k : Fin m, Btilde i k * Btilde j k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = (r : ℝ)⁻¹ * ∑ a : Fin r, A i a * A j a := hmul
      _ = (r : ℝ)⁻¹ * ∑ a : Fin r, A j a * A i a := by
          congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hBtilde_norm (i : Fin n) : ‖WithLp.toLp 2 (Btilde i)‖ = (Real.sqrt r)⁻¹ * ‖x i‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, hBtilde_inner i i, real_inner_self_eq_norm_sq, mul_pow,
      inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg r)]
  refine ⟨m, Q, Btilde, hm2, hmn, hQ_orth, hAQQ, rfl, ?_, ?_⟩
  · intro i
    have hrow := (hasNonDegenerateDataRows_iff.mp hA).2.1 i
    rw [hBtilde_norm i]
    constructor
    · calc α = (Real.sqrt r)⁻¹ * (α * Real.sqrt r) := by field_simp [hr_pos.ne']
        _ ≤ (Real.sqrt r)⁻¹ * ‖x i‖ := mul_le_mul_of_nonneg_left hrow.1 (by positivity)
    · calc (Real.sqrt r)⁻¹ * ‖x i‖ ≤ (Real.sqrt r)⁻¹ * (β * Real.sqrt r) :=
          mul_le_mul_of_nonneg_left hrow.2 (by positivity)
        _ = β := by field_simp [hr_pos.ne']
  · intro i j hij
    have hα_pos := (hasNonDegenerateDataRows_iff.mp hA).1.1
    have hxi_pos : 0 < ‖x i‖ := lt_of_lt_of_le (mul_pos hα_pos hr_pos)
      ((hasNonDegenerateDataRows_iff.mp hA).2.1 i).1
    have hxj_pos : 0 < ‖x j‖ := lt_of_lt_of_le (mul_pos hα_pos hr_pos)
      ((hasNonDegenerateDataRows_iff.mp hA).2.1 j).1
    have hbi_pos : 0 < ‖WithLp.toLp 2 (Btilde i)‖ := by rw [hBtilde_norm]; positivity
    have hbj_pos : 0 < ‖WithLp.toLp 2 (Btilde j)‖ := by rw [hBtilde_norm]; positivity
    have hu_inner :
        ⟪‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i),
          ‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j)⟫_ℝ =
          ⟪‖x i‖⁻¹ • x i, ‖x j‖⁻¹ • x j⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hBtilde_inner, hBtilde_norm i, hBtilde_norm j]
      field_simp [hr_pos.ne', hxi_pos.ne', hxj_pos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg r)]
    have hnorm_b_i : ‖‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hbi_pos.le),
        inv_mul_cancel₀ hbi_pos.ne']
    have hnorm_b_j : ‖‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hbj_pos.le),
        inv_mul_cancel₀ hbj_pos.ne']
    have hnorm_x_i : ‖‖x i‖⁻¹ • x i‖ = 1 := unit_row_norm_eq_one hr hA i
    have hnorm_x_j : ‖‖x j‖⁻¹ • x j‖ = 1 := unit_row_norm_eq_one hr hA j
    have hsub_eq :
        ‖(‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)) -
            (‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j))‖ =
          ‖(‖x i‖⁻¹ • x i) - (‖x j‖⁻¹ • x j)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sub_sq_real, norm_sub_sq_real, hnorm_b_i, hnorm_b_j, hnorm_x_i, hnorm_x_j,
          hu_inner]
    have hadd_eq :
        ‖(‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)) +
            (‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j))‖ =
          ‖(‖x i‖⁻¹ • x i) + (‖x j‖⁻¹ • x j)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_add_sq_real, norm_add_sq_real, hnorm_b_i, hnorm_b_j, hnorm_x_i, hnorm_x_j,
          hu_inner]
    have hsep := (hasNonDegenerateDataRows_iff.mp hA).2.2 i j hij
    rw [hsub_eq, hadd_eq]
    exact hsep

end RowSpaceCompression

/-! ### Section 2. Deterministic ReLU Gram Positive-Definiteness -/

section DeterministicReluGram

private theorem exists_max_abs_coord {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    ∃ i₀ : Fin n, ‖WithLp.toLp 2 v‖ / Real.sqrt n ≤ |v i₀| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hn_pos.le]
  calc ∑ i : Fin n, ‖v i‖ ^ 2
      = ∑ i : Fin n, |v i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin n, |v i₀| ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
    _ = |v i₀| ^ 2 * n := by simp [mul_comm]

private theorem inner_orth_proj_norm_ge {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hsub : δ ≤ ‖u - v‖) (hadd : δ ≤ ‖u + v‖) :
    δ ^ 2 / 2 ≤ ‖u - ⟪u, v⟫_ℝ • v‖ := by
  have h1 : δ ^ 2 / 2 ≤ 1 - ⟪u, v⟫_ℝ := by
    have hs : δ ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ hδ.le hsub 2
    rw [norm_sub_sq_real, hu, hv] at hs
    linarith
  have h2 : δ ^ 2 / 2 ≤ 1 + ⟪u, v⟫_ℝ := by
    have hs : δ ^ 2 ≤ ‖u + v‖ ^ 2 := pow_le_pow_left₀ hδ.le hadd 2
    rw [norm_add_sq_real, hu, hv] at hs
    linarith
  have hnorm_sq : ‖u - ⟪u, v⟫_ℝ • v‖ ^ 2 = (1 - ⟪u, v⟫_ℝ) * (1 + ⟪u, v⟫_ℝ) := by
    rw [norm_sub_sq_real, hu, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    ring
  have hprod : (δ ^ 2 / 2) ^ 2 ≤ ‖u - ⟪u, v⟫_ℝ • v‖ ^ 2 := by
    rw [hnorm_sq, sq]
    exact mul_le_mul h1 h2 (by positivity) (by linarith [sq_nonneg δ])
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hprod

private theorem volume_affine_abs_lt_le {a b ε : ℝ} (ha : a ≠ 0) (_hε : 0 ≤ ε) :
    volume {t : ℝ | |a * t + b| < ε} ≤ ENNReal.ofReal (2 * ε / |a|) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hsub : {t : ℝ | |a * t + b| < ε} ⊆ Set.Ioo (-b / a - ε / |a|) (-b / a + ε / |a|) := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have hab : |a| * |t + b / a| < ε := by
      have hfac : a * t + b = a * (t + b / a) := by field_simp [ha]
      rwa [hfac, abs_mul] at ht
    have hlt : |t - (-b / a)| < ε / |a| := by
      rw [neg_div, sub_neg_eq_add]
      exact (lt_div_iff₀' ha_pos).mpr hab
    exact abs_lt.mp hlt |>.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem exists_unit_orthogonal_margin_vector {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hmn : m ≤ n) {δ : ℝ} (hδ : 0 < δ) {u : Fin n → EuclideanSpace ℝ (Fin m)}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_sep : ∀ i j, i ≠ j → δ ≤ ‖u i - u j‖ ∧ δ ≤ ‖u i + u j‖) (i₀ : Fin n) :
    ∃ g₀ : EuclideanSpace ℝ (Fin m),
      ⟪g₀, u i₀⟫_ℝ = 0 ∧ ‖g₀‖ = 1 ∧ ∀ i : Fin n, i ≠ i₀ →
        δ ^ 2 / (4 * (n : ℝ) ^ 2) ≤ |⟪u i, g₀⟫_ℝ| := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (Submodule.span ℝ {u i₀})ᗮ
  have hu0_ne : u i₀ ≠ 0 := by
    intro h
    have h1 := hu_norm i₀
    rw [h, norm_zero] at h1
    norm_num at h1
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {u i₀}) = 1 := finrank_span_singleton hu0_ne
  have hfin_H : Module.finrank ℝ H = m - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u i₀})
    rw [hfin_span, finrank_euclideanSpace_fin] at hadd
    change 1 + Module.finrank ℝ H = m at hadd
    omega
  let d : ℕ := m - 1
  have hd_pos : 1 ≤ d := by omega
  have hd_le_n : d ≤ n := by omega
  let d' : ℕ := d - 1
  have hd_succ : d = d' + 1 := by omega
  let eH0 := stdOrthonormalBasis ℝ H
  let eH : OrthonormalBasis (Fin d) ℝ H := eH0.reindex (finCongr hfin_H)
  let p : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ u i - ⟪u i, u i₀⟫_ℝ • u i₀
  have hp_mem (i : Fin n) : p i ∈ H := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [p, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm i₀,
      one_pow, mul_one]
    rw [real_inner_comm (u i₀) (u i), sub_self]
  have hp_norm (i : Fin n) (hi : i ≠ i₀) : δ ^ 2 / 2 ≤ ‖p i‖ :=
    inner_orth_proj_norm_ge (hu_norm i) (hu_norm i₀) hδ (hu_sep i i₀ hi).1 (hu_sep i i₀ hi).2
  let q : Fin n → Fin d → ℝ := fun i j ↦ ⟪p i, (eH j : EuclideanSpace ℝ (Fin m))⟫_ℝ
  have hq_norm (i : Fin n) : ∑ j : Fin d, (q i j) ^ 2 = ‖p i‖ ^ 2 := by
    have hparseval : ‖(⟨p i, hp_mem i⟩ : H)‖ ^ 2 = ∑ j : Fin d, ‖eH.repr ⟨p i, hp_mem i⟩ j‖ ^ 2 :=
      eH.repr.norm_map _ ▸ EuclideanSpace.norm_sq_eq _
    change ∑ j : Fin d, (q i j) ^ 2 = ‖(⟨p i, hp_mem i⟩ : H)‖ ^ 2
    rw [hparseval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eH.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    change (q i j) ^ 2 = (⟪(eH j : EuclideanSpace ℝ (Fin m)), p i⟫_ℝ) ^ 2
    rw [real_inner_comm]
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
  have hν_univ : ν Set.univ = 2 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofNat_lt_top⟩
  let μBox : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ ν
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  have hμBox_box : μBox box = (2 : ℝ≥0∞) ^ d := by
    simp only [μBox, box, Measure.pi_pi]
    have hIcc : ν (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
      norm_num
    simp [hIcc]
  let ε : ℝ := δ ^ 2 / (4 * (n : ℝ) * Real.sqrt d)
  have hε_pos : 0 < ε := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hd_r : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
    positivity
  let bad (i : Fin n) : Set (Fin d → ℝ) := {y | |∑ j : Fin d, q i j * y j| < ε}
  have hbad_meas (i : Fin n) (hi : i ≠ i₀) :
      μBox (bad i) ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
    obtain ⟨j₀, hj₀⟩ := exists_max_abs_coord hd_pos (q i)
    have hq_j0 : δ ^ 2 / (2 * Real.sqrt d) ≤ |q i j₀| := by
      have hnorm_q : ‖WithLp.toLp 2 (q i)‖ = ‖p i‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Real.norm_eq_abs, sq_abs] using hq_norm i
      rw [hnorm_q] at hj₀
      calc δ ^ 2 / (2 * Real.sqrt d) = (δ ^ 2 / 2) / Real.sqrt d := by ring
        _ ≤ ‖p i‖ / Real.sqrt d := div_le_div_of_nonneg_right (hp_norm i hi) (Real.sqrt_nonneg _)
        _ ≤ |q i j₀| := hj₀
    have hq_ne : q i j₀ ≠ 0 := by
      have hsqd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
      exact abs_pos.mp (lt_of_lt_of_le (by positivity) hq_j0)
    let j₀' : Fin (d' + 1) := j₀.cast hd_succ
    let μRest : Measure (Fin d' → ℝ) := Measure.pi fun _ : Fin d' ↦ ν
    let μ' : Measure (Fin (d' + 1) → ℝ) := Measure.pi fun _ : Fin (d' + 1) ↦ ν
    have hmp_cast : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (d' + 1) ↦ ℝ) (finCongr hd_succ)).symm
        μ' μBox :=
      (measurePreserving_piCongrLeft (fun _ : Fin (d' + 1) ↦ ν) (finCongr hd_succ)).symm
    have hmp_split : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) j₀').symm
        (ν.prod μRest) μ' := by
      simpa [μRest, μ'] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ν) j₀').symm
    let φ : (Fin d' → ℝ) × ℝ → (Fin d → ℝ) := fun p_pair ↦
      fun j ↦ (j₀'.insertNth (α := fun _ ↦ ℝ) p_pair.2 p_pair.1) (j.cast hd_succ)
    have hmp_φ : MeasurePreserving φ (μRest.prod ν) μBox :=
      (hmp_cast.comp hmp_split).comp (Measure.measurePreserving_swap (μ := μRest) (ν := ν))
    have hbad_set : MeasurableSet (bad i) := by
      refine measurableSet_lt ?_ measurable_const
      exact Continuous.measurable (continuous_abs.comp
        (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)))
    rw [← hmp_φ.map_eq, Measure.map_apply hmp_φ.measurable hbad_set]
    have hpre_meas : MeasurableSet (φ ⁻¹' bad i) := hbad_set.preimage hmp_φ.measurable
    rw [Measure.prod_apply hpre_meas]
    have hslice (y' : Fin d' → ℝ) :
        ν {t : ℝ | (y', t) ∈ φ ⁻¹' bad i} ≤ ENNReal.ofReal (2 * ε / |q i j₀|) := by
      let c : ℝ := ∑ k : Fin d', q i ((j₀'.succAbove k).cast hd_succ.symm) * y' k
      have heq_set : {t : ℝ | (y', t) ∈ φ ⁻¹' bad i} = {t : ℝ | |q i j₀ * t + c| < ε} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad]
        have hsum : ∑ j : Fin d, q i j * φ (y', t) j = q i j₀ * t + c := by
          let f' : Fin (d' + 1) → ℝ :=
            fun k ↦ q i (k.cast hd_succ.symm) * j₀'.insertNth (α := fun _ ↦ ℝ) t y' k
          have hreind : ∑ j : Fin d, q i j * φ (y', t) j = ∑ k : Fin (d' + 1), f' k :=
            Fintype.sum_equiv (finCongr hd_succ) _ _ fun j ↦ by
              simp [f', φ]
          rw [hreind, Fin.sum_univ_succAbove f' j₀']
          simp [f', j₀', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c, add_comm]
        rw [hsum]
      rw [heq_set]
      refine (Measure.restrict_apply_le _ _).trans (volume_affine_abs_lt_le hq_ne hε_pos.le)
    calc ∫⁻ y' : Fin d' → ℝ, ν (Prod.mk y' ⁻¹' (φ ⁻¹' bad i)) ∂μRest
        ≤ ∫⁻ _ : Fin d' → ℝ, ENNReal.ofReal (2 * ε / |q i j₀|) ∂μRest :=
          lintegral_mono fun y' ↦ hslice y'
      _ = ENNReal.ofReal (2 * ε / |q i j₀|) * μRest Set.univ := by rw [lintegral_const]
      _ = ENNReal.ofReal (2 * ε / |q i j₀|) * (2 : ℝ≥0∞) ^ d' := by
          have hμRest_univ : μRest Set.univ = (2 : ℝ≥0∞) ^ d' := by
            simp only [μRest, Measure.pi_univ, hν_univ, Finset.prod_const, Finset.card_fin]
          rw [hμRest_univ]
      _ ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
          have hratio : 2 * ε / |q i j₀| ≤ 2 * (1 / (2 * (n : ℝ))) := by
            have hsqd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
            have h1 : 2 * ε / |q i j₀| ≤ 2 * ε / (δ ^ 2 / (2 * Real.sqrt d)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hq_j0
            refine h1.trans_eq ?_
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            have hδ_ne : δ ≠ 0 := hδ.ne'
            have hd_ne : Real.sqrt d ≠ 0 := hsqd.ne'
            simp only [ε]
            field_simp [hn_ne, hδ_ne, hd_ne]; norm_num
          have h2 : ENNReal.ofReal (2 * ε / |q i j₀|) ≤ 2 * ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
            refine (ENNReal.ofReal_le_ofReal hratio).trans_eq ?_
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          calc ENNReal.ofReal (2 * ε / |q i j₀|) * (2 : ℝ≥0∞) ^ d'
              ≤ (2 * ENNReal.ofReal (1 / (2 * (n : ℝ)))) * (2 : ℝ≥0∞) ^ d' := by gcongr
            _ = (2 : ℝ≥0∞) ^ (d' + 1) * ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
                rw [pow_succ]; ring
            _ = (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * (n : ℝ))) := by rw [← hd_succ]
  let badUnion : Set (Fin d → ℝ) := ⋃ i ∈ Finset.univ.erase i₀, bad i
  have hbadUnion_lt : μBox badUnion < μBox box := by
    have hcard : (Finset.univ.erase i₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have hle : μBox badUnion ≤
        ((n - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * (n : ℝ)))) := by
      refine (measure_biUnion_finset_le (Finset.univ.erase i₀) bad).trans ?_
      calc ∑ i ∈ Finset.univ.erase i₀, μBox (bad i)
          ≤ ∑ _ ∈ Finset.univ.erase i₀, (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * (n : ℝ))) :=
            Finset.sum_le_sum fun i hi ↦ hbad_meas i (Finset.ne_of_mem_erase hi)
        _ = ((n - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / (2 * (n : ℝ)))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hμBox_box]
    have hlt_one : ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (n : ℝ))) < 1 := by
      rw [← ENNReal.ofReal_natCast (n - 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
      have hn_pos : (0 : ℝ) < n := by positivity
      calc ((n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ)))
          ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := by gcongr; exact_mod_cast Nat.sub_le n 1
        _ = 1 / 2 := by field_simp [hn_pos.ne']
        _ < 1 := by norm_num
    calc μBox badUnion
        ≤ (2 : ℝ≥0∞) ^ d * (((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (n : ℝ)))) := by
          simpa [mul_comm, mul_assoc, mul_left_comm] using hle
      _ < (2 : ℝ≥0∞) ^ d * 1 :=
          ENNReal.mul_lt_mul_right (ENNReal.pow_pos (by norm_num) _).ne'
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hlt_one
      _ = (2 : ℝ≥0∞) ^ d := mul_one _
  have hgood_nonempty : (box \ badUnion).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hbadUnion_lt.not_ge (measure_mono hempty)
  obtain ⟨y, hy_box, hy_good⟩ := hgood_nonempty
  let h_vec : EuclideanSpace ℝ (Fin m) := ∑ j : Fin d, y j • (eH j : EuclideanSpace ℝ (Fin m))
  have hh_mem : h_vec ∈ H := Submodule.sum_mem H fun j _ ↦ Submodule.smul_mem H _ (eH j).2
  have hh_norm_le : ‖h_vec‖ ≤ Real.sqrt d := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg d)).mp ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    have hnorm_H : ‖(⟨h_vec, hh_mem⟩ : H)‖ ^ 2 = ∑ j : Fin d, (y j) ^ 2 := by
      have hsq : ‖eH.repr ⟨h_vec, hh_mem⟩‖ ^ 2 = ∑ j : Fin d, ‖eH.repr ⟨h_vec, hh_mem⟩ j‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq _
      rw [eH.repr.norm_map] at hsq
      rw [hsq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : eH.repr ⟨h_vec, hh_mem⟩ j = y j := by
        have heq : (⟨h_vec, hh_mem⟩ : H) = ∑ k : Fin d, y k • eH k := by
          ext a; simp [h_vec]
        rw [heq, map_sum]
        simp [eH.repr_self, Pi.single_apply]
      rw [hj, Real.norm_eq_abs, sq_abs]
    change ‖(⟨h_vec, hh_mem⟩ : H)‖ ^ 2 ≤ d
    rw [hnorm_H]
    calc ∑ j : Fin d, (y j) ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hyj : y j ∈ Set.Icc (-1 : ℝ) 1 := hy_box j (Set.mem_univ j)
          nlinarith [hyj.1, hyj.2]
      _ = d := by simp
  have hmargin (i : Fin n) (hi : i ≠ i₀) : ε ≤ |⟪p i, h_vec⟫_ℝ| := by
    have hnot : y ∉ bad i := fun hmem ↦
      hy_good (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hmem)
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot
    have hinner : ⟪p i, h_vec⟫_ℝ = ∑ j : Fin d, q i j * y j := by
      simp only [h_vec, inner_sum, inner_smul_right, q]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rwa [hinner]
  have hh_ne : h_vec ≠ 0 := by
    have hi₁ : ∃ i : Fin n, i ≠ i₀ := by
      rcases eq_or_ne i₀ ⟨0, by omega⟩ with h0 | hne
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, hne.symm⟩
    obtain ⟨i₁, hi₁⟩ := hi₁
    intro hh0
    have h0 := hmargin i₁ hi₁
    rw [hh0, inner_zero_right, abs_zero] at h0
    linarith
  have hh_norm_pos : 0 < ‖h_vec‖ := norm_pos_iff.mpr hh_ne
  let g₀ : EuclideanSpace ℝ (Fin m) := ‖h_vec‖⁻¹ • h_vec
  have hg₀_mem : g₀ ∈ H := Submodule.smul_mem H _ hh_mem
  have hg₀_orth : ⟪g₀, u i₀⟫_ℝ = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hg₀_mem
    exact hg₀_mem
  have hg₀_norm : ‖g₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh_norm_pos.le),
      inv_mul_cancel₀ hh_norm_pos.ne']
  refine ⟨g₀, hg₀_orth, hg₀_norm, fun i hi ↦ ?_⟩
  have hinner_eq : ⟪u i, g₀⟫_ℝ = ‖h_vec‖⁻¹ * ⟪p i, h_vec⟫_ℝ := by
    have hp_eq : ⟪p i, g₀⟫_ℝ = ⟪u i, g₀⟫_ℝ := by
      simp only [p, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
      rw [real_inner_comm g₀ (u i₀), hg₀_orth, mul_zero, sub_zero]
    rw [← hp_eq, real_inner_smul_right]
  rw [hinner_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh_norm_pos.le)]
  have h1 : ε / Real.sqrt d ≤ ‖h_vec‖⁻¹ * |⟪p i, h_vec⟫_ℝ| := by
    rw [div_eq_mul_inv, mul_comm ε (Real.sqrt d)⁻¹]
    exact mul_le_mul (inv_anti₀ hh_norm_pos hh_norm_le) (hmargin i hi) hε_pos.le
      (inv_nonneg.mpr hh_norm_pos.le)
  have h2 : δ ^ 2 / (4 * (n : ℝ) ^ 2) ≤ ε / Real.sqrt d := by
    have hd_r : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hε_eq : ε / Real.sqrt d = δ ^ 2 / (4 * (n : ℝ) * d) := by
      simp only [ε, div_div, mul_assoc, ← sq, hd_r]
    rw [hε_eq]
    refine div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) ?_
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast hd_le_n
    nlinarith [show (0 : ℝ) < n by positivity]
  exact h2.trans h1

private theorem integral_Icc_affine_sq_ge {δ A c : ℝ} (hδ : 0 ≤ δ) :
    c ^ 2 * δ ^ 3 / 12 ≤ ∫ t in Set.Icc (0 : ℝ) δ, (A + c * t) ^ 2 ∂volume ∧
      c ^ 2 * δ ^ 3 / 12 ≤ ∫ t in Set.Icc (-δ) (0 : ℝ), (A + c * t) ^ 2 ∂volume := by
  have hint_fn (u v : ℝ) :
      ∫ t in u..v, (A + c * t) ^ 2 =
        (A ^ 2 * v + A * c * v ^ 2 + c ^ 2 * v ^ 3 / 3) -
          (A ^ 2 * u + A * c * u ^ 2 + c ^ 2 * u ^ 3 / 3) := by
    let F : ℝ → ℝ := fun t ↦ A ^ 2 * t + A * c * t ^ 2 + c ^ 2 * t ^ 3 / 3
    have hderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt F ((A + c * t) ^ 2) t := by
      intro t _
      have h := (((hasDerivAt_id t).const_mul (A ^ 2)).add
        (((hasDerivAt_id t).pow 2).const_mul (A * c))).add
        ((((hasDerivAt_id t).pow 3).const_mul (c ^ 2)).div_const 3)
      refine h.congr_deriv ?_
      dsimp only [id_eq]
      ring
    have hcont : Continuous (fun t : ℝ ↦ (A + c * t) ^ 2) := by fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)
  have h0δ : ∫ t in Set.Icc (0 : ℝ) δ, (A + c * t) ^ 2 ∂volume =
      δ * (A + c * δ / 2) ^ 2 + c ^ 2 * δ ^ 3 / 12 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ, hint_fn 0 δ]
    ring
  have hnegδ0 : ∫ t in Set.Icc (-δ) (0 : ℝ), (A + c * t) ^ 2 ∂volume =
      δ * (A - c * δ / 2) ^ 2 + c ^ 2 * δ ^ 3 / 12 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_nonpos.mpr hδ),
      hint_fn (-δ) 0]
    ring
  rw [h0δ, hnegδ0]
  exact ⟨by nlinarith [sq_nonneg (A + c * δ / 2)], by nlinarith [sq_nonneg (A - c * δ / 2)]⟩

private theorem lintegral_gaussianReal_Icc_ge {a b : ℝ} (hab : a ≤ b)
    (ha : -3 / 2 ≤ a) (hb : b ≤ 3 / 2) :
    ENNReal.ofReal ((b - a) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ)))) ≤
      gaussianReal 0 1 (Set.Icc a b) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_apply_eq_integral 0 h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpdf_ge : ∀ x ∈ Set.Icc a b,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ)) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    gcongr
    have hx_abs : |x| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_sq : x ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
    linarith
  have hvol : (b - a) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))) =
      ∫ _ in Set.Icc a b, ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))) ∂volume := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      smul_eq_mul]
  rw [hvol]
  refine setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (Integrable.integrableOn (integrable_gaussianPDFReal 0 1)) measurableSet_Icc hpdf_ge

private theorem exists_orthonormalBasis_snoc_unit {m d : ℕ} (hd : d + 1 = m)
    (u₀ : EuclideanSpace ℝ (Fin m)) (hu₀ : ‖u₀‖ = 1) :
    ∃ (eH : OrthonormalBasis (Fin d) ℝ (Submodule.span ℝ {u₀})ᗮ)
      (e : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin m))),
      e (Fin.last d) = u₀ ∧
      ∀ j : Fin d, e j.castSucc = (eH j : EuclideanSpace ℝ (Fin m)) := by
  let K_span : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {u₀}
  let H_orth : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := K_spanᗮ
  have hu0_ne : u₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu₀
    norm_num at hu₀
  have hfin_H : Module.finrank ℝ H_orth = d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K_span
    rw [finrank_span_singleton hu0_ne, finrank_euclideanSpace_fin] at hadd
    change 1 + Module.finrank ℝ H_orth = m at hadd
    omega
  let eH : OrthonormalBasis (Fin d) ℝ H_orth :=
    (stdOrthonormalBasis ℝ H_orth).reindex (finCongr hfin_H)
  let eVec : Fin (d + 1) → EuclideanSpace ℝ (Fin m) :=
    Fin.snoc (fun j : Fin d ↦ (eH j : EuclideanSpace ℝ (Fin m))) u₀
  have heVec_orth : Orthonormal ℝ eVec := by
    rw [orthonormal_iff_ite]
    intro a₁ a₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) a₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) a₂
    · simp [eVec, hu₀]
    · simp only [eVec, Fin.snoc_last, Fin.snoc_castSucc, ite_false,
        (Fin.castSucc_lt_last j₂).ne']
      have hj₂ := (eH j₂).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hj₂
      exact hj₂
    · simp only [eVec, Fin.snoc_last, Fin.snoc_castSucc, ite_false, Fin.castSucc_ne_last]
      have hj₁ := (eH j₁).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hj₁
      exact hj₁
    · simp only [eVec, Fin.snoc_castSucc, Fin.castSucc_inj]
      exact (orthonormal_iff_ite.mp eH.orthonormal) j₁ j₂
  let bVec : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank heVec_orth.linearIndependent
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin, hd])
  let e : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin m)) :=
    bVec.toOrthonormalBasis (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      exact heVec_orth)
  have he_coe : (e : Fin (d + 1) → EuclideanSpace ℝ (Fin m)) = eVec := by
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨eH, e, ?_, ?_⟩
  · rw [show e (Fin.last d) = (e : Fin (d + 1) → EuclideanSpace ℝ (Fin m)) (Fin.last d) from rfl,
      he_coe]
    simp [eVec]
  · intro j
    rw [show e j.castSucc = (e : Fin (d + 1) → EuclideanSpace ℝ (Fin m)) j.castSucc from rfl,
      he_coe]
    simp [eVec]

private theorem integrable_relu_coord_split {n d m : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (b : Fin n → EuclideanSpace ℝ (Fin m))
    (e : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin m)))
    (u₀ : EuclideanSpace ℝ (Fin m)) (he_last : e (Fin.last d) = u₀) :
    Integrable (fun p_pair : (Fin d → ℝ) × ℝ ↦
      (∑ i : Fin n, v i * max 0 ⟪b i,
        ∑ j : Fin (d + 1),
          ((Fin.last d).insertNth (α := fun _ ↦ ℝ) p_pair.2 p_pair.1 j) • e j⟫_ℝ) ^ 2)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let μ' : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let γ : Measure ℝ := gaussianReal 0 1
  let coordMap : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin m) := fun y ↦ ∑ j, y j • e j
  let splitMap : (Fin d → ℝ) × ℝ → (Fin (d + 1) → ℝ) :=
    fun p_pair ↦ (Fin.last d).insertNth p_pair.2 p_pair.1
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦ (∑ i : Fin n, v i * max 0 ⟪b i, g⟫_ℝ) ^ 2
  have hψ_cont : Continuous ψ :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_const.max (continuous_inner.comp
        (continuous_const.prodMk continuous_id)))).pow 2
  have hcoord_cont : Continuous coordMap :=
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hmp_split : MeasurePreserving splitMap (μ'.prod γ)
      (Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 1) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ gaussianReal 0 1) (Fin.last d)).symm.comp
        (Measure.measurePreserving_swap (μ := μ') (ν := γ))
  have hmem_coord (j : Fin d) : MemLp (fun p_pair : (Fin d → ℝ) × ℝ ↦ p_pair.1 j) 2 (μ'.prod γ) :=
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j)).comp_measurePreserving
      measurePreserving_fst
  have hmem_last : MemLp (fun p_pair : (Fin d → ℝ) × ℝ ↦ p_pair.2) 2 (μ'.prod γ) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
  let term (i : Fin n) (p_pair : (Fin d → ℝ) × ℝ) : ℝ :=
    |v i| * (∑ j : Fin d, |⟪b i, e j.castSucc⟫_ℝ| * |p_pair.1 j| + |⟪b i, u₀⟫_ℝ| * |p_pair.2|)
  have hmem_term (i : Fin n) : MemLp (term i) 2 (μ'.prod γ) := by
    have hsum_j : MemLp (fun p_pair : (Fin d → ℝ) × ℝ ↦
        ∑ j : Fin d, |⟪b i, e j.castSucc⟫_ℝ| * |p_pair.1 j|) 2 (μ'.prod γ) :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hmem_coord j).abs.const_mul |⟪b i, e j.castSucc⟫_ℝ|
    exact (hsum_j.add (hmem_last.abs.const_mul |⟪b i, u₀⟫_ℝ|)).const_mul |v i|
  have hmem_bound : MemLp (fun p_pair ↦ ∑ i : Fin n, term i p_pair) 2 (μ'.prod γ) :=
    memLp_finsetSum Finset.univ fun i _ ↦ hmem_term i
  refine hmem_bound.integrable_sq.mono'
    ((hψ_cont.comp hcoord_cont).measurable.comp hmp_split.measurable).aestronglyMeasurable
    (ae_of_all _ fun ⟨y', t⟩ ↦ ?_)
  have hcoord_eq : coordMap (splitMap (y', t)) =
      (∑ j : Fin d, y' j • e j.castSucc) + t • u₀ := by
    simp only [coordMap, splitMap, Fin.sum_univ_castSucc, Fin.insertNth_apply_same, he_last]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← congrFun (Fin.succAbove_last (n := d)) j, Fin.insertNth_apply_succAbove]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hlin : |∑ i : Fin n, v i * max 0 ⟪b i, coordMap (splitMap (y', t))⟫_ℝ| ≤
      ∑ i : Fin n, term i (y', t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hmax : |max 0 ⟪b i, coordMap (splitMap (y', t))⟫_ℝ| ≤
        |⟪b i, coordMap (splitMap (y', t))⟫_ℝ| := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    refine hmax.trans ?_
    rw [hcoord_eq, inner_add_right, inner_sum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [inner_smul_right, abs_mul, mul_comm]
    · rw [inner_smul_right, abs_mul, mul_comm]
  rw [← sq_abs (∑ i : Fin n, v i * max 0 ⟪b i, coordMap (splitMap (y', t))⟫_ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) hlin 2

private theorem integral_relu_linear_sq_ge_of_compressed {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hmn : m ≤ n) {α δA : ℝ} (hα : 0 < α) (hδ : 0 < δA)
    {Btilde : Matrix (Fin n) (Fin m) ℝ}
    (hBtilde_norm : ∀ i : Fin n, α ≤ ‖WithLp.toLp 2 (Btilde i)‖)
    (hBtilde_sep : ∀ i j : Fin n, i ≠ j →
      δA ≤ ‖(‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)) -
          (‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j))‖ ∧
        δA ≤ ‖(‖WithLp.toLp 2 (Btilde i)‖⁻¹ • WithLp.toLp 2 (Btilde i)) +
          (‖WithLp.toLp 2 (Btilde j)‖⁻¹ • WithLp.toLp 2 (Btilde j))‖)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    reluGramMinConst n α δA ≤
      ∫ H : Matrix (Fin m) (Fin 1) ℝ, (∑ i : Fin n, v i * max 0 ((Btilde * H) i 0)) ^ 2
        ∂(stdGaussianMatrix m 1) := by
  let b : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (Btilde i)
  have hb_pos (i : Fin n) : 0 < ‖b i‖ := lt_of_lt_of_le hα (hBtilde_norm i)
  let u : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ ‖b i‖⁻¹ • b i
  have hu_norm (i : Fin n) : ‖u i‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hb_pos i).le),
      inv_mul_cancel₀ (hb_pos i).ne']
  obtain ⟨i₀, hi₀⟩ := exists_max_abs_coord (by omega : 1 ≤ n) (v.ofLp)
  have hv_norm : ‖WithLp.toLp 2 v.ofLp‖ = 1 := by simpa using hv
  rw [hv_norm] at hi₀
  obtain ⟨g₀, hg₀_orth, hg₀_norm, hg₀_margin⟩ :=
    exists_unit_orthogonal_margin_vector hn hm hmn hδ hu_norm hBtilde_sep i₀
  let d : ℕ := m - 1
  have hd_succ : d + 1 = m := by omega
  obtain ⟨eH, e, he_last, he_castSucc⟩ :=
    exists_orthonormalBasis_snoc_unit hd_succ (u i₀) (hu_norm i₀)
  let φ : Matrix (Fin m) (Fin 1) ℝ → EuclideanSpace ℝ (Fin m) :=
    fun M ↦ WithLp.toLp 2 fun a : Fin m ↦ M a 0
  have hφ_mp :
      MeasurePreserving φ (stdGaussianMatrix m 1) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    let e1 : Fin m ≃ Fin m × Fin 1 :=
      ⟨fun a ↦ (a, 0), fun p ↦ p.1, fun _ ↦ rfl, fun ⟨_, j⟩ ↦ by fin_cases j; rfl⟩
    have h1 := measurePreserving_entry_stdGaussianMatrix m 1
    have h2 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin 1 ↦ ℝ) e1).symm
        (Measure.pi fun _ : Fin m × Fin 1 ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
      (measurePreserving_piCongrLeft (fun _ : Fin m × Fin 1 ↦ gaussianReal 0 1) e1).symm
    have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
      ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
    exact h3.comp (h2.comp h1)
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦ (∑ i : Fin n, v i * max 0 ⟪b i, g⟫_ℝ) ^ 2
  have hψ_cont : Continuous ψ := by
    refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).pow 2
    exact continuous_const.mul ((continuous_const.max (continuous_inner.comp
      (continuous_const.prodMk continuous_id))))
  have h_eq_std :
      ∫ H : Matrix (Fin m) (Fin 1) ℝ, (∑ i : Fin n, v i * max 0 ((Btilde * H) i 0)) ^ 2
          ∂(stdGaussianMatrix m 1) =
        ∫ g : EuclideanSpace ℝ (Fin m), ψ g ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    have hfn : (fun H : Matrix (Fin m) (Fin 1) ℝ ↦ (∑ i : Fin n,
      v i * max 0 ((Btilde * H) i 0)) ^ 2) =
        ψ ∘ φ := by
      funext H
      simp only [Function.comp_apply, ψ]
      congr 2
      funext i
      congr 2
      rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [b, φ, star_trivial, mul_comm]
    rw [hfn, ← hφ_mp.map_eq]
    exact (integral_map hφ_mp.measurable.aemeasurable hψ_cont.aestronglyMeasurable).symm
  let πγ : Measure (Fin (d + 1) → ℝ) := Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal 0 1
  let μ' : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let γ : Measure ℝ := gaussianReal 0 1
  let coordMap : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin m) := fun y ↦ ∑ j, y j • e j
  have hcoord_cont : Continuous coordMap :=
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hstd_map : stdGaussian (EuclideanSpace ℝ (Fin m)) = πγ.map coordMap :=
    stdGaussian_eq_map_pi_orthonormalBasis e
  rw [h_eq_std, hstd_map,
    integral_map hcoord_cont.measurable.aemeasurable hψ_cont.aestronglyMeasurable]
  let splitMap : (Fin d → ℝ) × ℝ → (Fin (d + 1) → ℝ) :=
    fun p_pair ↦ (Fin.last d).insertNth p_pair.2 p_pair.1
  have hmp_split : MeasurePreserving splitMap (μ'.prod γ) πγ :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ gaussianReal 0 1) (Fin.last d)).symm.comp
        (Measure.measurePreserving_swap (μ := μ') (ν := γ))
  change _ ≤ ∫ y : Fin (d + 1) → ℝ, (ψ ∘ coordMap) y ∂πγ
  rw [← hmp_split.map_eq,
    integral_map hmp_split.measurable.aemeasurable (hψ_cont.comp hcoord_cont).aestronglyMeasurable]
  have h_int_prod : Integrable (fun p_pair : (Fin d → ℝ) × ℝ ↦ ψ (coordMap (splitMap p_pair)))
      (μ'.prod γ) :=
    integrable_relu_coord_split v b e (u i₀) he_last
  have hg₀_mem : g₀ ∈ (Submodule.span ℝ {u i₀})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hg₀_orth
  let c₀ : Fin d → ℝ := fun j ↦ eH.repr ⟨g₀, hg₀_mem⟩ j
  have hc₀_sum : ∑ j : Fin d, c₀ j • (eH j : EuclideanSpace ℝ (Fin m)) = g₀ := by
    have hsum := eH.sum_repr ⟨g₀, hg₀_mem⟩
    have hval := congrArg (fun z : (Submodule.span ℝ {u i₀})ᗮ ↦ (z : EuclideanSpace ℝ (Fin m)))
      hsum
    simpa [c₀] using hval
  have hc₀_sq : ∑ j : Fin d, (c₀ j) ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (eH.repr ⟨g₀, hg₀_mem⟩)
    rw [eH.repr.norm_map] at hsq
    change ‖g₀‖ ^ 2 = _ at hsq
    rw [hg₀_norm, one_pow] at hsq
    simpa [c₀, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hc₀_abs (j : Fin d) : |c₀ j| ≤ 1 := by
    have hle : (c₀ j) ^ 2 ≤ ∑ k : Fin d, (c₀ k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (c₀ k)) (Finset.mem_univ j)
    rw [hc₀_sq, ← sq_abs] at hle
    nlinarith [abs_nonneg (c₀ j)]
  let δBox : ℝ := min (1 / 2) (δA ^ 2 / (8 * (n : ℝ) ^ 2 * Real.sqrt n))
  have hδBox_pos : 0 < δBox := by
    have : (0 : ℝ) < n := by positivity
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr this
    exact lt_min (by norm_num) (by positivity)
  have hδBox_half : δBox ≤ 1 / 2 := min_le_left _ _
  let S' : Set (Fin d → ℝ) := Set.univ.pi fun j : Fin d ↦ Set.Icc (c₀ j - δBox) (c₀ j + δBox)
  have hS'_meas : MeasurableSet S' :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let g' : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun y' ↦ ∑ j : Fin d, y' j • (eH j : EuclideanSpace ℝ (Fin m))
  have hcoord_split (y' : Fin d → ℝ) (t : ℝ) :
      coordMap (splitMap (y', t)) = g' y' + t • u i₀ := by
    simp only [coordMap, splitMap, Fin.sum_univ_castSucc, Fin.insertNth_apply_same, he_last, g']
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← congrFun (Fin.succAbove_last (n := d)) j, Fin.insertNth_apply_succAbove,
      congrFun (Fin.succAbove_last (n := d)) j, he_castSucc]
  have hdiff_le {y' : Fin d → ℝ} {t : ℝ} (hy' : y' ∈ S') (ht : t ∈ Set.Icc (-δBox) δBox) :
      ‖g' y' + t • u i₀ - g₀‖ ≤ δA ^ 2 / (8 * (n : ℝ) ^ 2) := by
    have hg'_diff : g' y' + t • u i₀ - g₀ =
        (∑ j : Fin d, (y' j - c₀ j) • (eH j : EuclideanSpace ℝ (Fin m))) + t • u i₀ := by
      rw [← hc₀_sum]
      simp only [g', sub_smul, Finset.sum_sub_distrib]
      abel
    have hnorm_sq : ‖g' y' + t • u i₀ - g₀‖ ^ 2 ≤ (n : ℝ) * δBox ^ 2 := by
      have hsum_sq : ‖g' y' + t • u i₀ - g₀‖ ^ 2 =
          (∑ j : Fin d, (y' j - c₀ j) ^ 2) + t ^ 2 := by
        rw [hg'_diff]
        have he_orth_sum : ⟪∑ j : Fin d, (y' j -
          c₀ j) • (eH j : EuclideanSpace ℝ (Fin m)), t • u i₀⟫_ℝ = 0 := by
          rw [sum_inner]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
          have hj := (eH j).2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hj
          simp [hj]
        rw [norm_add_sq_real, he_orth_sum, mul_zero, add_zero, norm_smul, hu_norm i₀, mul_one,
          Real.norm_eq_abs, sq_abs]
        congr 1
        have hrepr : ‖∑ j : Fin d, (y' j - c₀ j) • (eH j : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
            ‖∑ j : Fin d, (y' j - c₀ j) • eH j‖ ^ 2 := by
          rw [show (∑ j : Fin d, (y' j - c₀ j) • (eH j : EuclideanSpace ℝ (Fin m))) =
              ((∑ j : Fin d, (y' j - c₀ j) • eH j : (Submodule.span ℝ {u i₀})ᗮ) :
                EuclideanSpace ℝ (Fin m)) by
            simp]
          rfl
        rw [hrepr]
        have heq := eH.repr.norm_map (∑ j : Fin d, (y' j - c₀ j) • eH j)
        rw [← heq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum]
        simp [eH.repr_self, Pi.single_apply, Real.norm_eq_abs, sq_abs]
      rw [hsum_sq]
      have hy_bd (j : Fin d) : (y' j - c₀ j) ^ 2 ≤ δBox ^ 2 := by
        have hyj := hy' j (Set.mem_univ j)
        have habs : |y' j - c₀ j| ≤ δBox :=
          abs_sub_le_iff.mpr ⟨by linarith [hyj.2], by linarith [hyj.1]⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have ht_bd : t ^ 2 ≤ δBox ^ 2 := by
        have habs : |t| ≤ δBox := abs_le.mpr ht
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc (∑ j : Fin d, (y' j - c₀ j) ^ 2) + t ^ 2
          ≤ (∑ _ : Fin d, δBox ^ 2) + δBox ^ 2 :=
            add_le_add (Finset.sum_le_sum fun j _ ↦ hy_bd j) ht_bd
        _ = (d + 1 : ℕ) * δBox ^ 2 := by simp; ring
        _ = (m : ℝ) * δBox ^ 2 := by rw [hd_succ]
        _ ≤ (n : ℝ) * δBox ^ 2 := by gcongr
    have hsq_le : ‖g' y' + t • u i₀ - g₀‖ ≤ Real.sqrt n * δBox :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hnorm_sq
    refine hsq_le.trans ?_
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    calc Real.sqrt n * δBox
        ≤ Real.sqrt n * (δA ^ 2 / (8 * (n : ℝ) ^ 2 * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hn_pos.le
      _ = δA ^ 2 / (8 * (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
  let s : Fin n → ℝ := fun i ↦ if 0 < ⟪u i, g₀⟫_ℝ then 1 else 0
  have hmax_on_box {y' : Fin d → ℝ} {t : ℝ} (hy' : y' ∈ S') (ht : t ∈ Set.Icc (-δBox) δBox)
      {i : Fin n} (hi : i ≠ i₀) :
      max 0 ⟪b i, g' y' + t • u i₀⟫_ℝ = s i * ⟪b i, g' y' + t • u i₀⟫_ℝ := by
    have hdiff_inner : |⟪u i, g' y' + t • u i₀⟫_ℝ - ⟪u i, g₀⟫_ℝ| ≤ δA ^ 2 / (8 * (n : ℝ) ^ 2) := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) (hu_norm i).le).trans (hdiff_le hy' ht)
    have hmargin := hg₀_margin i hi
    have h_abs_sub := abs_sub_le_iff.mp hdiff_inner
    have h_rel : 2 * (δA ^ 2 / (8 * (n : ℝ) ^ 2)) = δA ^ 2 / (4 * (n : ℝ) ^ 2) := by ring
    by_cases hpos : 0 < ⟪u i, g₀⟫_ℝ
    · have hinner_u : 0 ≤ ⟪u i, g' y' + t • u i₀⟫_ℝ := by
        rw [abs_of_pos hpos] at hmargin
        have hpos_m : 0 ≤ δA ^ 2 / (8 * (n : ℝ) ^ 2) := by positivity
        linarith
      have hinner_b : 0 ≤ ⟪b i, g' y' + t • u i₀⟫_ℝ := by
        have hb_eq : b i = ‖b i‖ • u i := by simp [u, smul_smul, (hb_pos i).ne']
        rw [hb_eq, real_inner_smul_left]
        exact mul_nonneg (hb_pos i).le hinner_u
      simp [s, hpos, max_eq_right hinner_b]
    · have hneg_u : ⟪u i, g₀⟫_ℝ ≤ - (δA ^ 2 / (4 * (n : ℝ) ^ 2)) := by
        rw [abs_of_nonpos (not_lt.mp hpos)] at hmargin
        linarith
      have hinner_u : ⟪u i, g' y' + t • u i₀⟫_ℝ ≤ 0 := by
        have hpos_m : 0 ≤ δA ^ 2 / (8 * (n : ℝ) ^ 2) := by positivity
        linarith
      have hinner_b : ⟪b i, g' y' + t • u i₀⟫_ℝ ≤ 0 := by
        have hb_eq : b i = ‖b i‖ • u i := by simp [u, smul_smul, (hb_pos i).ne']
        rw [hb_eq, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (hb_pos i).le hinner_u
      simp [s, hpos, max_eq_left hinner_b]
  let A_fn : (Fin d → ℝ) → ℝ := fun y' ↦ ∑ i ∈ Finset.univ.erase i₀, v i * s i * ⟪b i, g' y'⟫_ℝ
  let c_lin : ℝ := ∑ i ∈ Finset.univ.erase i₀, v i * s i * ⟪b i, u i₀⟫_ℝ
  let c_relu : ℝ := v i₀ * ‖b i₀‖
  have hformula {y' : Fin d → ℝ} {t : ℝ} (hy' : y' ∈ S') (ht : t ∈ Set.Icc (-δBox) δBox) :
      ∑ i : Fin n, v i * max 0 ⟪b i, g' y' + t • u i₀⟫_ℝ =
        A_fn y' + c_lin * t + c_relu * max 0 t := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀_term : v i₀ * max 0 ⟪b i₀, g' y' + t • u i₀⟫_ℝ = c_relu * max 0 t := by
      have hg'_orth : ⟪b i₀, g' y'⟫_ℝ = 0 := by
        have hb0 : b i₀ = ‖b i₀‖ • u i₀ := by simp [u, smul_smul, (hb_pos i₀).ne']
        rw [hb0, real_inner_smul_left]
        dsimp only [g']
        rw [inner_sum]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
        rw [inner_smul_right]
        have hj := (eH j).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hj
        simp [hj]
      have hb0_inner : ⟪b i₀, g' y' + t • u i₀⟫_ℝ = ‖b i₀‖ * t := by
        rw [inner_add_right, hg'_orth, zero_add, inner_smul_right]
        have hb0 : b i₀ = ‖b i₀‖ • u i₀ := by simp [u, smul_smul, (hb_pos i₀).ne']
        nth_rw 1 [hb0]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm i₀, one_pow, mul_one,
          mul_comm]
      rw [hb0_inner, show max 0 (‖b i₀‖ * t) = ‖b i₀‖ * max 0 t by
        simpa using (mul_max_of_nonneg (0 : ℝ) t (hb_pos i₀).le).symm]
      dsimp only [c_relu]; ring
    have hrest : ∑ i ∈ Finset.univ.erase i₀, v i * max 0 ⟪b i, g' y' + t • u i₀⟫_ℝ =
        A_fn y' + c_lin * t := by
      calc ∑ i ∈ Finset.univ.erase i₀, v i * max 0 ⟪b i, g' y' + t • u i₀⟫_ℝ
          = ∑ i ∈ Finset.univ.erase i₀, v i * (s i * ⟪b i, g' y' + t • u i₀⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hmax_on_box hy' ht (Finset.ne_of_mem_erase hi)]
        _ = ∑ i ∈ Finset.univ.erase i₀, (v i * s i * ⟪b i, g' y'⟫_ℝ +
          (v i * s i * ⟪b i, u i₀⟫_ℝ) * t) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_add_right, inner_smul_right]; ring
        _ = A_fn y' + c_lin * t := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hi₀_term, hrest]; ring
  have hc_relu_ge : α / Real.sqrt n ≤ |c_relu| := by
    have hα_n : α / Real.sqrt n = (1 / Real.sqrt n) * α := by ring
    rw [hα_n]
    dsimp only [c_relu]
    rw [abs_mul, abs_of_nonneg (hb_pos i₀).le]
    exact mul_le_mul (by simpa using hi₀) (hBtilde_norm i₀) hα.le (by positivity)
  have hcases : α / (2 * Real.sqrt n) ≤ |c_lin| ∨ α / (2 * Real.sqrt n) ≤ |c_lin + c_relu| := by
    by_contra hnot
    push Not at hnot
    have htri : |c_relu| ≤ |c_lin + c_relu| + |c_lin| := by
      simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le (c_lin + c_relu) 0 c_lin
    have hsum : α / (2 * Real.sqrt n) + α / (2 * Real.sqrt n) = α / Real.sqrt n := by ring
    linarith
  let cGauss : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))
  have hcGauss_pos : 0 < cGauss := by positivity
  let I_t : Set ℝ := if α / (2 * Real.sqrt n) ≤ |c_lin| then Set.Icc (-δBox) 0 else Set.Icc 0 δBox
  let slope : ℝ := if α / (2 * Real.sqrt n) ≤ |c_lin| then c_lin else c_lin + c_relu
  have hI_t_meas : MeasurableSet I_t := by
    dsimp only [I_t]; split_ifs <;> exact measurableSet_Icc
  have hI_t_sub : I_t ⊆ Set.Icc (-δBox) δBox := by
    dsimp only [I_t]; split_ifs
    · exact Set.Icc_subset_Icc_right hδBox_pos.le
    · exact Set.Icc_subset_Icc_left (neg_nonpos.mpr hδBox_pos.le)
  have hslope_ge : α / (2 * Real.sqrt n) ≤ |slope| := by
    dsimp only [slope]; split_ifs with hc
    · exact hc
    · exact hcases.resolve_left hc
  have h_le_prod :
      ∫ p_pair in S' ×ˢ I_t, ψ (coordMap (splitMap p_pair)) ∂(μ'.prod γ) ≤
        ∫ p_pair : (Fin d → ℝ) × ℝ, ψ (coordMap (splitMap p_pair)) ∂(μ'.prod γ) :=
    setIntegral_le_integral h_int_prod (ae_of_all _ fun _ ↦ sq_nonneg _)
  refine le_trans ?_ h_le_prod
  rw [setIntegral_prod _ h_int_prod.integrableOn]
  let C_t : ℝ := cGauss * (α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 / 12
  have h_inner_ge (y' : Fin d → ℝ) (hy' : y' ∈ S') :
      C_t ≤ ∫ t in I_t, ψ (coordMap (splitMap (y', t))) ∂γ := by
    have hfun_eq : Set.EqOn (fun t ↦ ψ (coordMap (splitMap (y', t))))
        (fun t ↦ (A_fn y' + slope * t) ^ 2) I_t := by
      intro t ht
      dsimp only
      rw [show ψ (coordMap (splitMap (y', t))) =
          (∑ i : Fin n, v i * max 0 ⟪b i, g' y' + t • u i₀⟫_ℝ) ^ 2 by
        simp [ψ, hcoord_split]]
      rw [hformula hy' (hI_t_sub ht)]
      dsimp only [I_t, slope] at ht ⊢
      split_ifs with hc
      · simp only [hc, ↓reduceIte] at ht
        rw [max_eq_left ht.2, mul_zero, add_zero]
      · simp only [hc, ↓reduceIte] at ht
        rw [max_eq_right ht.1]
        ring
    rw [setIntegral_congr_fun hI_t_meas hfun_eq]
    have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    rw [← integral_indicator hI_t_meas, integral_gaussianReal_eq_integral_smul h1]
    have hind_eq :
        (fun t ↦ gaussianPDFReal 0 1 t •
          I_t.indicator (fun t ↦ (A_fn y' + slope * t) ^ 2) t) =
        I_t.indicator (fun t ↦ gaussianPDFReal 0 1 t * (A_fn y' + slope * t) ^ 2) := by
      ext t; by_cases ht : t ∈ I_t <;> simp [ht, smul_eq_mul]
    rw [hind_eq, integral_indicator hI_t_meas]
    have hpdf_ge : ∀ t ∈ I_t, cGauss * (A_fn y' + slope * t) ^ 2 ≤
        gaussianPDFReal 0 1 t * (A_fn y' + slope * t) ^ 2 := by
      intro t ht
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [cGauss]
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      gcongr
      have ht_bd : t ∈ Set.Icc (-δBox) δBox := hI_t_sub ht
      have ht_abs : |t| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [ht_bd.1, hδBox_half],
        by linarith [ht_bd.2, hδBox_half]⟩
      have ht_sq : t ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
      linarith
    have hint_vol : IntegrableOn (fun t ↦ (A_fn y' + slope * t) ^ 2) I_t volume := by
      dsimp only [I_t]; split_ifs <;> exact ContinuousOn.integrableOn_Icc (by fun_prop)
    have hint_g : IntegrableOn (fun t ↦ gaussianPDFReal 0 1 t * (A_fn y' +
      slope * t) ^ 2) I_t volume := by
      have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
        rw [gaussianPDFReal_def]; fun_prop
      dsimp only [I_t]; split_ifs <;>
        exact ContinuousOn.integrableOn_Icc ((hcont_pdf.mul (by fun_prop)).continuousOn)
    have hint_vol_g : IntegrableOn (fun t ↦ cGauss * (A_fn y' + slope * t) ^ 2) I_t volume :=
      hint_vol.const_mul cGauss
    have hmono := setIntegral_mono_on hint_vol_g hint_g hI_t_meas hpdf_ge
    rw [integral_const_mul] at hmono
    have hvol_ge : slope ^ 2 * δBox ^ 3 / 12 ≤ ∫ t in I_t, (A_fn y' + slope * t) ^ 2 ∂volume := by
      dsimp only [I_t]; split_ifs
      · exact (integral_Icc_affine_sq_ge hδBox_pos.le).2
      · exact (integral_Icc_affine_sq_ge hδBox_pos.le).1
    have hslope_sq : (α / (2 * Real.sqrt n)) ^ 2 ≤ slope ^ 2 := by
      rw [← sq_abs slope]
      exact pow_le_pow_left₀ (by positivity) hslope_ge 2
    calc C_t
        = cGauss * ((α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 / 12) := by
          dsimp only [C_t]; ring
      _ ≤ cGauss * (slope ^ 2 * δBox ^ 3 / 12) := by gcongr
      _ ≤ cGauss * ∫ t in I_t, (A_fn y' + slope * t) ^ 2 ∂volume :=
          mul_le_mul_of_nonneg_left hvol_ge hcGauss_pos.le
      _ ≤ ∫ t in I_t, gaussianPDFReal 0 1 t * (A_fn y' + slope * t) ^ 2 ∂volume := hmono
  have hint_outer : IntegrableOn (fun y' ↦ ∫ t in I_t, ψ (coordMap (splitMap (y',
    t))) ∂γ) S' μ' := by
    have hrest : Integrable (fun p_pair : (Fin d → ℝ) × ℝ ↦ ψ (coordMap (splitMap p_pair)))
        ((μ'.restrict S').prod (γ.restrict I_t)) := by
      rw [Measure.prod_restrict]
      exact h_int_prod.integrableOn
    exact hrest.integral_prod_left
  have h_outer_ge : C_t * μ'.real S' ≤
      ∫ y' in S', ∫ t in I_t, ψ (coordMap (splitMap (y', t))) ∂γ ∂μ' := by
    have hconst : C_t * μ'.real S' = ∫ _ in S', C_t ∂μ' := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on (integrable_const C_t).integrableOn hint_outer hS'_meas h_inner_ge
  have hS'_prob : (2 * δBox * cGauss) ^ n ≤ μ'.real S' := by
    have hc_le1 : 2 * δBox * cGauss ≤ 1 := by
      have hcG_le1 : cGauss ≤ 1 := by
        have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
          Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
        have hinv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge1
        have hexp_le1 : Real.exp (-(9 / 8 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        exact (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)).trans (by linarith)
      have h2δ : 2 * δBox ≤ 1 := by linarith
      exact (mul_le_mul_of_nonneg_left hcG_le1 (by positivity)).trans (by linarith)
    have hpow_le : (2 * δBox * cGauss) ^ n ≤ (2 * δBox * cGauss) ^ d :=
      pow_le_pow_of_le_one (by positivity) hc_le1 (by omega)
    have hμ_ge : ENNReal.ofReal ((2 * δBox * cGauss) ^ d) ≤ μ' S' := by
      simp only [μ', S', Measure.pi_pi]
      rw [ENNReal.ofReal_pow (by positivity)]
      calc (ENNReal.ofReal (2 * δBox * cGauss)) ^ d
          = ∏ _ : Fin d, ENNReal.ofReal (2 * δBox * cGauss) := by
            rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ j : Fin d, gaussianReal 0 1 (Set.Icc (c₀ j - δBox) (c₀ j + δBox)) := by
            refine Finset.prod_le_prod fun j _ ↦ ?_
            have hab : c₀ j - δBox ≤ c₀ j + δBox := by linarith
            have ha : -3 / 2 ≤ c₀ j - δBox := by linarith [(abs_le.mp (hc₀_abs j)).1, hδBox_half]
            have hb : c₀ j + δBox ≤ 3 / 2 := by linarith [(abs_le.mp (hc₀_abs j)).2, hδBox_half]
            have hsub : (c₀ j + δBox) - (c₀ j - δBox) = 2 * δBox := by ring
            dsimp only [cGauss]
            simpa [hsub] using lintegral_gaussianReal_Icc_ge hab ha hb
    refine hpow_le.trans ?_
    rw [Measure.real_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * δBox * cGauss) ^ d)]
    exact ENNReal.toReal_mono (measure_ne_top μ' S') hμ_ge
  have hC_t_nn : 0 ≤ C_t := by
    dsimp only [C_t]; positivity
  refine le_trans ?_ (h_outer_ge)
  rw [reluGramMinConst_def]
  calc (2 * δBox * cGauss) ^ n * cGauss * (α / (2 * Real.sqrt n)) ^ 2 * δBox ^ 3 / 12
      = C_t * (2 * δBox * cGauss) ^ n := by dsimp only [C_t]; ring
    _ ≤ C_t * μ'.real S' := mul_le_mul_of_nonneg_left hS'_prob hC_t_nn

/-- **Positive-definiteness of the expected ReLU Gram matrix**: for `2 ≤ n`, `1 ≤ r`, and any
data matrix `A : Matrix (Fin n) (Fin r) ℝ` satisfying `HasNonDegenerateDataRows α β δA A`,
every vector `v : EuclideanSpace ℝ (Fin n)` satisfies
`reluGramMinConst n α δA * ‖v‖² ≤ 𝔼[(∑ i, v i * max 0 ((A * W) i 0))²]` under
`W ~ scaledGaussianMatrix r 1 (√r)⁻¹`. -/
theorem reluFeatureGram_posDef_of_nonDegenerateDataRows {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {α β δA : ℝ} {A : Matrix (Fin n) (Fin r) ℝ} (hA : HasNonDegenerateDataRows α β δA A)
    (v : EuclideanSpace ℝ (Fin n)) :
    reluGramMinConst n α δA * ‖v‖ ^ 2 ≤
      ∫ W : Matrix (Fin r) (Fin 1) ℝ, (∑ i : Fin n, v i * max 0 ((A * W) i 0)) ^ 2
        ∂(scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹) := by
  by_cases hv0 : v = 0
  · subst hv0
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨m, Q, Btilde, hm2, hmn, hQ_orth, hAQQ, hBtilde_eq, hBtilde_norm, hBtilde_sep⟩ :=
      compressed_matrix_exists hn hr hA
    have hα_pos : 0 < α := (hasNonDegenerateDataRows_iff.mp hA).1.1
    have hδ_pos : 0 < δA := (hasNonDegenerateDataRows_iff.mp hA).1.2.2
    have hcomp := integral_relu_linear_sq_ge_of_compressed hn hm2 hmn hα_pos hδ_pos
      (fun i ↦ (hBtilde_norm i).1) hBtilde_sep hw_norm
    have hmul_eq (G : Matrix (Fin r) (Fin 1) ℝ) :
        A * ((Real.sqrt r)⁻¹ • G) = Btilde * (Qᵀ * G) := by
      calc A * ((Real.sqrt r)⁻¹ • G)
          = (Real.sqrt r)⁻¹ • (A * G) := by rw [Matrix.mul_smul]
        _ = (Real.sqrt r)⁻¹ • (((A * Q) * Qᵀ) * G) := by rw [hAQQ]
        _ = ((Real.sqrt r)⁻¹ • (A * Q)) * (Qᵀ * G) := by
            rw [Matrix.mul_assoc, Matrix.smul_mul]
        _ = Btilde * (Qᵀ * G) := by rw [← hBtilde_eq]
    have hscale :
        ∫ W : Matrix (Fin r) (Fin 1) ℝ, (∑ i : Fin n, v i * max 0 ((A * W) i 0)) ^ 2
            ∂(scaledGaussianMatrix r 1 (Real.sqrt r)⁻¹) =
          ‖v‖ ^ 2 * ∫ H : Matrix (Fin m) (Fin 1) ℝ, (∑ i : Fin n,
            w i * max 0 ((Btilde * H) i 0)) ^ 2
            ∂(stdGaussianMatrix m 1) := by
      have hcont_fn : Continuous (fun W : Matrix (Fin r) (Fin 1) ℝ ↦
          (∑ i : Fin n, v i * max 0 ((A * W) i 0)) ^ 2) := by
        refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).pow 2
        exact continuous_const.mul (continuous_const.max
          ((continuous_apply 0).comp
            ((continuous_apply i).comp (continuous_const.matrix_mul continuous_id))))
      have hcont_B : Continuous (fun H : Matrix (Fin m) (Fin 1) ℝ ↦
          (∑ i : Fin n, w i * max 0 ((Btilde * H) i 0)) ^ 2) := by
        refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).pow 2
        exact continuous_const.mul (continuous_const.max
          ((continuous_apply 0).comp
            ((continuous_apply i).comp (continuous_const.matrix_mul continuous_id))))
      have hmp_Q : MeasurePreserving (fun G : Matrix (Fin r) (Fin 1) ℝ ↦ Qᵀ * G)
          (stdGaussianMatrix r 1) (stdGaussianMatrix m 1) :=
        measurePreserving_transpose_mul_stdGaussianMatrix hQ_orth
      rw [scaledGaussianMatrix_def, integral_map (continuous_const_smul _).measurable.aemeasurable
        hcont_fn.aestronglyMeasurable]
      have hpull : (fun G : Matrix (Fin r) (Fin 1) ℝ ↦
            (∑ i : Fin n, v i * max 0 ((A * ((Real.sqrt r)⁻¹ • G)) i 0)) ^ 2) =
          fun G ↦ ‖v‖ ^ 2 * (∑ i : Fin n, w i * max 0 ((Btilde * (Qᵀ * G)) i 0)) ^ 2 := by
        funext G
        rw [hmul_eq]
        have hsum_eq : ∑ i : Fin n, v i * max 0 ((Btilde * (Qᵀ * G)) i 0) =
            ‖v‖ * ∑ i : Fin n, w i * max 0 ((Btilde * (Qᵀ * G)) i 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hvi : v i = ‖v‖ * w i := by simp [w, mul_inv_cancel_left₀ hv_pos.ne']
          rw [hvi, mul_assoc]
        rw [hsum_eq, mul_pow]
      rw [hpull, integral_const_mul, ← hmp_Q.map_eq,
        integral_map hmp_Q.measurable.aemeasurable hcont_B.aestronglyMeasurable]
    rw [hscale, mul_comm (reluGramMinConst n α δA) (‖v‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hcomp (sq_nonneg _)

end DeterministicReluGram

end ProbabilityTheory
