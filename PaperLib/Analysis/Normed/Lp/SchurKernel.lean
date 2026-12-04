module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Schur's Test for Kernel and Banded Operators on `ℓ²`

This module formalizes Schur's test for infinite-matrix kernel operators between Hilbert sequence
spaces `lp (fun _ : β ↦ 𝕜) 2` and `lp (fun _ : α ↦ 𝕜) 2` over `[RCLike 𝕜]`, together with
banded-kernel specializations on `ℤ` and `ℕ` and sharpness witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.

Given a kernel `K : α → β → 𝕜` with uniform `ℓ¹` row bound `R ≥ 0` and column bound `C ≥ 0`,
rowwise Cauchy–Schwarz and finite-sum Fubini summation yield `Memℓp (kernelFun K x) 2` and the
Schur bound `‖kernelCLM K ...‖ ≤ Real.sqrt (R * C)`, along with coordinate-vector evaluations,
inner-product formulas, linearity, and the exact Hilbert-space adjoint
`(kernelCLM K ...).adjoint = kernelCLM (fun b a ↦ star (K a b)) ...`.

Specializing to `(2 * m + 1)`-banded kernels on `ℤ` and `ℕ` bounded entrywise by `B ≥ 0` yields
`lp.bandKernelIntCLM` and `lp.bandKernelNatCLM` with finite-sum `Finset.Icc` evaluation, norm
bound `(2 * m + 1 : ℝ) * B`, and adjoint formulas. Finally, the unilateral shift
(`lp.unilateralShiftKernelCLM`, `R = C = 1`, norm `1`) and an asymmetric rank-one row kernel
(`lp.asymmetricFourKernelCLM`, `R = 4`, `C = 1`, norm `2 = Real.sqrt (4 * 1)`) witness exact
sharpness of Schur's geometric-mean bound.

## Main declarations

- `lp.kernelFun`, `lp.kernelFun_def`, `lp.kernelFun_apply`: pointwise kernel action
  `a ↦ ∑' b, K a b * x b`.
- `lp.summable_kernel_mul`, `lp.memℓp_kernelFun`, `lp.tsum_norm_kernelFun_sq_le`: rowwise
  summability, `ℓ²` membership, and squared-`ℓ²` Schur inequality.
- `lp.kernelCLM`, `lp.kernelCLM_def`, `lp.kernelCLM_apply`, `lp.norm_kernelCLM_le`,
  `lp.kernelCLM_congr`, `lp.kernelCLM_single_apply`, `lp.inner_single_left_two`,
  `lp.inner_single_kernelCLM_single`, `lp.inner_kernelCLM_apply`, `lp.adjoint_kernelCLM`,
  `lp.kernelCLM_zero`, `lp.kernelCLM_add`, `lp.kernelCLM_neg`, `lp.kernelCLM_sub`,
  `lp.kernelCLM_smul`: bounded kernel operator construction, norm bound, coordinate/inner-product
  formulas, exact adjoint, and algebraic laws.
- `lp.bandKernelIntCLM`, `lp.bandKernelIntCLM_def`, `lp.bandKernelIntCLM_eq_kernelCLM`,
  `lp.bandKernelIntCLM_apply`, `lp.bandKernelIntCLM_apply_sum_Icc`,
  `lp.bandKernelIntCLM_single_apply`, `lp.inner_single_bandKernelIntCLM_single`,
  `lp.norm_bandKernelIntCLM_le`, `lp.adjoint_bandKernelIntCLM`: `(2 * m + 1)`-banded kernel
  operators on `lp (fun _ : ℤ ↦ 𝕜) 2`.
- `lp.bandKernelNatCLM`, `lp.bandKernelNatCLM_def`, `lp.bandKernelNatCLM_eq_kernelCLM`,
  `lp.bandKernelNatCLM_apply`, `lp.bandKernelNatCLM_apply_sum_Icc`,
  `lp.bandKernelNatCLM_single_apply`, `lp.inner_single_bandKernelNatCLM_single`,
  `lp.norm_bandKernelNatCLM_le`, `lp.adjoint_bandKernelNatCLM`: `(2 * m + 1)`-banded kernel
  operators on `lp (fun _ : ℕ ↦ 𝕜) 2`.
- `lp.unilateralShiftKernelCLM`, `lp.unilateralShiftKernelCLM_def`,
  `lp.unilateralShiftKernelCLM_apply`, `lp.norm_unilateralShiftKernelCLM_eq_one`,
  `lp.asymmetricFourKernelCLM`, `lp.asymmetricFourKernelCLM_def`,
  `lp.asymmetricFourKernelCLM_apply`, `lp.norm_asymmetricFourKernelCLM_eq_two`: concrete shift
  and asymmetric kernel witnesses attaining Schur's bound.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace lp

/-! ### General Schur-Test Kernel Operators on `ℓ²` -/

section SchurKernel

variable {𝕜 α β : Type*} [RCLike 𝕜]

/-- Pointwise kernel action `(K x)(a) = ∑' b, K a b * x b` of a scalar kernel `K : α → β → 𝕜`
on a sequence `x : lp (fun _ : β ↦ 𝕜) 2`. -/
noncomputable def kernelFun (K : α → β → 𝕜) (x : lp (fun _ : β ↦ 𝕜) 2) (a : α) : 𝕜 :=
  ∑' b, K a b * x b

/-- Definitional unfolding of `lp.kernelFun`. -/
theorem kernelFun_def (K : α → β → 𝕜) (x : lp (fun _ : β ↦ 𝕜) 2) :
    kernelFun K x = fun a ↦ ∑' b, K a b * x b :=
  rfl

/-- Pointwise evaluation of `lp.kernelFun`. -/
@[simp, grind =]
theorem kernelFun_apply (K : α → β → 𝕜) (x : lp (fun _ : β ↦ 𝕜) 2) (a : α) :
    kernelFun K x a = ∑' b, K a b * x b :=
  rfl

private theorem summable_norm_kernel_mul {K : α → β → 𝕜} {a : α}
    (hrow : Summable fun b ↦ ‖K a b‖) (x : lp (fun _ : β ↦ 𝕜) 2) :
    Summable fun b ↦ ‖K a b‖ * ‖x b‖ := by
  have hK1 : Memℓp (K a) 1 := (memℓp_gen_iff (by norm_num)).2 (by simpa using hrow)
  have hK2 : Memℓp (K a) 2 := hK1.of_exponent_ge (by norm_num)
  have hc : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]
    norm_num
  exact lp.summable_mul hc ⟨K a, hK2⟩ x

/-- If row `a` of `K` is `ℓ¹`-summable and `x ∈ ℓ²`, then `b ↦ K a b * x b` is summable. -/
theorem summable_kernel_mul {K : α → β → 𝕜} {a : α}
    (hrow : Summable fun b ↦ ‖K a b‖) (x : lp (fun _ : β ↦ 𝕜) 2) :
    Summable fun b ↦ K a b * x b :=
  Summable.of_norm <| by
    simpa only [norm_mul] using summable_norm_kernel_mul hrow x

private theorem summable_norm_mul_norm_sq {K : α → β → 𝕜} {a : α}
    (hrow : Summable fun b ↦ ‖K a b‖) (x : lp (fun _ : β ↦ 𝕜) 2) :
    Summable fun b ↦ ‖K a b‖ * ‖x b‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun b ↦ ?_)
    (hrow.mul_right (‖x‖ ^ 2))
  have hxb : ‖x b‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x b
  gcongr

private theorem norm_kernelFun_sq_le {K : α → β → 𝕜} {R : ℝ} {a : α}
    (hrow_sum : Summable fun b ↦ ‖K a b‖) (hrow : (∑' b, ‖K a b‖) ≤ R)
    (x : lp (fun _ : β ↦ 𝕜) 2) :
    ‖kernelFun K x a‖ ^ 2 ≤ R * ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 := by
  have hsum_abs : Summable fun b ↦ ‖K a b‖ * ‖x b‖ := summable_norm_kernel_mul hrow_sum x
  have hsum_sq : Summable fun b ↦ ‖K a b‖ * ‖x b‖ ^ 2 := summable_norm_mul_norm_sq hrow_sum x
  have hcs_fin (t : Finset β) :
      (∑ b ∈ t, ‖K a b‖ * ‖x b‖) ^ 2 ≤ (∑' b, ‖K a b‖) * ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq t
      (fun b ↦ √‖K a b‖) (fun b ↦ √‖K a b‖ * ‖x b‖)
    have hlhs : ∑ b ∈ t, √‖K a b‖ * (√‖K a b‖ * ‖x b‖) = ∑ b ∈ t, ‖K a b‖ * ‖x b‖ := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hrhs1 : ∑ b ∈ t, (√‖K a b‖) ^ 2 ≤ ∑' b, ‖K a b‖ := by
      have heq : ∑ b ∈ t, (√‖K a b‖) ^ 2 = ∑ b ∈ t, ‖K a b‖ :=
        Finset.sum_congr rfl fun b _ ↦ Real.sq_sqrt (norm_nonneg _)
      rw [heq]
      exact hrow_sum.sum_le_tsum t fun b _ ↦ norm_nonneg _
    have hrhs2 : ∑ b ∈ t, (√‖K a b‖ * ‖x b‖) ^ 2 ≤ ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 := by
      have heq : ∑ b ∈ t, (√‖K a b‖ * ‖x b‖) ^ 2 = ∑ b ∈ t, ‖K a b‖ * ‖x b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [heq]
      exact hsum_sq.sum_le_tsum t fun b _ ↦ by positivity
    rw [hlhs] at hcs
    exact hcs.trans (mul_le_mul hrhs1 hrhs2 (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (tsum_nonneg fun _ ↦ norm_nonneg _))
  have htsum_sq :
      (∑' b, ‖K a b‖ * ‖x b‖) ^ 2 ≤ (∑' b, ‖K a b‖) * ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 :=
    le_of_tendsto (hsum_abs.hasSum.pow 2) (Filter.Eventually.of_forall hcs_fin)
  have hsum_norm : Summable fun b ↦ ‖K a b * x b‖ := by
    simpa only [norm_mul] using hsum_abs
  have hnorm_le : ‖kernelFun K x a‖ ≤ ∑' b, ‖K a b‖ * ‖x b‖ := by
    have hle := norm_tsum_le_tsum_norm hsum_norm
    simpa only [kernelFun_apply, norm_mul] using hle
  calc ‖kernelFun K x a‖ ^ 2
      ≤ (∑' b, ‖K a b‖ * ‖x b‖) ^ 2 := by gcongr
    _ ≤ (∑' b, ‖K a b‖) * ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 := htsum_sq
    _ ≤ R * ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 := by gcongr

private theorem sum_norm_kernelFun_sq_le {K : α → β → 𝕜} {R C : ℝ} (hR : 0 ≤ R)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (x : lp (fun _ : β ↦ 𝕜) 2) (s : Finset α) :
    ∑ a ∈ s, ‖kernelFun K x a‖ ^ 2 ≤ (R * C) * ‖x‖ ^ 2 := by
  have hx2 : Summable fun b ↦ ‖x b‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (p := 2) (by norm_num)
  have hsum_row (a : α) : Summable fun b ↦ ‖K a b‖ * ‖x b‖ ^ 2 :=
    summable_norm_mul_norm_sq (hrow_sum a) x
  have hsum_fin : Summable fun b ↦ (∑ a ∈ s, ‖K a b‖) * ‖x b‖ ^ 2 := by
    simpa only [Finset.sum_mul] using summable_sum fun a _ ↦ hsum_row a
  have hxnorm : ∑' b, ‖x b‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm
  calc ∑ a ∈ s, ‖kernelFun K x a‖ ^ 2
      ≤ ∑ a ∈ s, R * ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ norm_kernelFun_sq_le (hrow_sum a) (hrow a) x
    _ = R * ∑ a ∈ s, ∑' b, ‖K a b‖ * ‖x b‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = R * ∑' b, ∑ a ∈ s, ‖K a b‖ * ‖x b‖ ^ 2 := by
        rw [Summable.tsum_finsetSum fun a _ ↦ hsum_row a]
    _ = R * ∑' b, (∑ a ∈ s, ‖K a b‖) * ‖x b‖ ^ 2 := by
        simp_rw [Finset.sum_mul]
    _ ≤ R * ∑' b, C * ‖x b‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (hsum_fin.tsum_le_tsum (fun b ↦ ?_) (hx2.mul_left C)) hR
        exact mul_le_mul_of_nonneg_right
          ((hcol_sum b).sum_le_tsum s (fun _ _ ↦ _root_.norm_nonneg _) |>.trans (hcol b))
          (sq_nonneg _)
    _ = (R * C) * ‖x‖ ^ 2 := by
        rw [tsum_mul_left, hxnorm, mul_assoc]

/-- Under Schur row and column `ℓ¹` bounds, `kernelFun K x` belongs to `ℓ²(α; 𝕜)`. -/
theorem memℓp_kernelFun {K : α → β → 𝕜} {R C : ℝ} (hR_nonneg : 0 ≤ R)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (x : lp (fun _ : β ↦ 𝕜) 2) :
    Memℓp (kernelFun K x) 2 := by
  refine memℓp_gen' (C := (R * C) * ‖x‖ ^ 2) fun s ↦ ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    sum_norm_kernelFun_sq_le hR_nonneg hrow_sum hrow hcol_sum hcol x s

/-- **Schur's inequality in squared `ℓ²` form.** Under uniform `ℓ¹` row bound `R ≥ 0` and
column bound `C`, `∑' a, ‖kernelFun K x a‖ ^ 2 ≤ (R * C) * ‖x‖ ^ 2`. -/
theorem tsum_norm_kernelFun_sq_le {K : α → β → 𝕜} {R C : ℝ} (hR_nonneg : 0 ≤ R)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (x : lp (fun _ : β ↦ 𝕜) 2) :
    (∑' a, ‖kernelFun K x a‖ ^ 2) ≤ (R * C) * ‖x‖ ^ 2 := by
  have hsumm : Summable fun a ↦ ‖kernelFun K x a‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_kernelFun hR_nonneg hrow_sum hrow hcol_sum hcol x).summable (p := 2) (by norm_num)
  exact hsumm.tsum_le_of_sum_le
    (sum_norm_kernelFun_sq_le hR_nonneg hrow_sum hrow hcol_sum hcol x)

/-- The continuous `𝕜`-linear kernel operator `lp (fun _ : β ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ↦ 𝕜) 2`
associated with a kernel `K : α → β → 𝕜` satisfying uniform `ℓ¹` row bound `R ≥ 0` and column
bound `C ≥ 0`. -/
noncomputable def kernelCLM (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C) :
    lp (fun _ : β ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨kernelFun K x, memℓp_kernelFun hR_nonneg hrow_sum hrow hcol_sum hcol x⟩
      map_add' := fun x y ↦ by
        ext a
        simp only [kernelFun_apply, lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_kernel_mul (hrow_sum a) x).tsum_add (summable_kernel_mul (hrow_sum a) y)
      map_smul' := fun c x ↦ by
        ext a
        simp only [kernelFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm, tsum_mul_left] }
    (Real.sqrt (R * C))
    fun x ↦ by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow,
        Real.sq_sqrt (mul_nonneg hR_nonneg hC_nonneg)]
      exact sum_norm_kernelFun_sq_le hR_nonneg hrow_sum hrow hcol_sum hcol x s

/-- Definitional unfolding of `lp.kernelCLM` on vectors. -/
theorem kernelCLM_def (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (x : lp (fun _ : β ↦ 𝕜) 2) :
    ⇑(kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol x) = kernelFun K x :=
  rfl

/-- Pointwise coordinate evaluation of `lp.kernelCLM`. -/
@[simp, grind =]
theorem kernelCLM_apply (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (x : lp (fun _ : β ↦ 𝕜) 2) (a : α) :
    kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol x a = ∑' b, K a b * x b :=
  rfl

/-- **Schur's test operator-norm bound.** `‖kernelCLM K ...‖ ≤ Real.sqrt (R * C)`. -/
theorem norm_kernelCLM_le (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C) :
    ‖kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol‖ ≤ Real.sqrt (R * C) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Equality of `lp.kernelCLM` under pointwise equal kernels and arbitrary valid bounds. -/
theorem kernelCLM_congr {K₁ K₂ : α → β → 𝕜} (hK : ∀ a b, K₁ a b = K₂ a b)
    {R₁ C₁ R₂ C₂ : ℝ} (hR₁ : 0 ≤ R₁) (hC₁ : 0 ≤ C₁)
    (hrow_sum₁ : ∀ a, Summable fun b ↦ ‖K₁ a b‖) (hrow₁ : ∀ a, (∑' b, ‖K₁ a b‖) ≤ R₁)
    (hcol_sum₁ : ∀ b, Summable fun a ↦ ‖K₁ a b‖) (hcol₁ : ∀ b, (∑' a, ‖K₁ a b‖) ≤ C₁)
    (hR₂ : 0 ≤ R₂) (hC₂ : 0 ≤ C₂)
    (hrow_sum₂ : ∀ a, Summable fun b ↦ ‖K₂ a b‖) (hrow₂ : ∀ a, (∑' b, ‖K₂ a b‖) ≤ R₂)
    (hcol_sum₂ : ∀ b, Summable fun a ↦ ‖K₂ a b‖) (hcol₂ : ∀ b, (∑' a, ‖K₂ a b‖) ≤ C₂) :
    kernelCLM K₁ hR₁ hC₁ hrow_sum₁ hrow₁ hcol_sum₁ hcol₁ =
      kernelCLM K₂ hR₂ hC₂ hrow_sum₂ hrow₂ hcol_sum₂ hcol₂ := by
  ext x a
  simp only [kernelCLM_apply]
  exact tsum_congr fun b ↦ by rw [hK a b]

/-- Action of `lp.kernelCLM` on a single-coordinate vector `lp.single 2 b c`. -/
theorem kernelCLM_single_apply [DecidableEq β] (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (b : β) (c : 𝕜) (a : α) :
    kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol (lp.single 2 b c) a =
      K a b * c := by
  rw [kernelCLM_apply]
  refine (tsum_eq_single b fun b' hb' ↦ ?_).trans ?_
  · simp [lp.single_apply, hb']
  · simp [lp.single_apply]

/-- Taking the inner product on the left with the unit coordinate vector `lp.single 2 a 1`
extracts the `a`-th coordinate of `y : lp (fun _ : α ↦ 𝕜) 2`. -/
theorem inner_single_left_two [DecidableEq α] (a : α) (y : lp (fun _ : α ↦ 𝕜) 2) :
    ⟪lp.single 2 a (1 : 𝕜), y⟫_𝕜 = y a := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

/-- Matrix coefficient of `lp.kernelCLM` between unit coordinate vectors. -/
theorem inner_single_kernelCLM_single [DecidableEq α] [DecidableEq β]
    (K : α → β → 𝕜) {R C : ℝ} (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (a : α) (b : β) :
    ⟪lp.single 2 a (1 : 𝕜),
        kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol (lp.single 2 b 1)⟫_𝕜 =
      K a b := by
  rw [inner_single_left_two, kernelCLM_single_apply, mul_one]

/-- Inner-product representation of `lp.kernelCLM`. -/
theorem inner_kernelCLM_apply (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C)
    (x : lp (fun _ : β ↦ 𝕜) 2) (y : lp (fun _ : α ↦ 𝕜) 2) :
    ⟪y, kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol x⟫_𝕜 =
      ∑' a, star (y a) * ∑' b, K a b * x b := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun a ↦ ?_
  rw [RCLike.inner_apply, kernelCLM_apply, ← RCLike.star_def, mul_comm]

/-- **Adjoint of a Schur kernel operator.** The Hilbert-space adjoint of `kernelCLM K ...` is
the kernel operator with conjugate-transpose kernel `(b, a) ↦ star (K a b)` and swapped bounds
`C` and `R`. -/
theorem adjoint_kernelCLM (K : α → β → 𝕜) {R C : ℝ}
    (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow : ∀ a, (∑' b, ‖K a b‖) ≤ R)
    (hcol_sum : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol : ∀ b, (∑' a, ‖K a b‖) ≤ C) :
    (kernelCLM K hR_nonneg hC_nonneg hrow_sum hrow hcol_sum hcol).adjoint =
      kernelCLM (fun b a ↦ star (K a b)) hC_nonneg hR_nonneg
        (fun b ↦ by simpa only [norm_star] using hcol_sum b)
        (fun b ↦ by simpa only [norm_star] using hcol b)
        (fun a ↦ by simpa only [norm_star] using hrow_sum a)
        (fun a ↦ by simpa only [norm_star] using hrow a) := by
  classical
  refine lp.ext_continuousLinearMap (p := 2) (by norm_num) fun a ↦ ?_
  ext b
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rw [← inner_single_left_two b, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_single_right, kernelCLM_single_apply, mul_one, RCLike.inner_apply,
    ← RCLike.star_def, mul_comm, kernelCLM_single_apply, mul_one]

/-- The kernel operator of the zero kernel is `0`. -/
@[simp]
theorem kernelCLM_zero {R C : ℝ} (hR_nonneg : 0 ≤ R) (hC_nonneg : 0 ≤ C)
    (hrow_sum : ∀ _a : α, Summable fun _b : β ↦ ‖(0 : 𝕜)‖)
    (hrow : ∀ _a : α, (∑' _b : β, ‖(0 : 𝕜)‖) ≤ R)
    (hcol_sum : ∀ _b : β, Summable fun _a : α ↦ ‖(0 : 𝕜)‖)
    (hcol : ∀ _b : β, (∑' _a : α, ‖(0 : 𝕜)‖) ≤ C) :
    kernelCLM (fun (_ : α) (_ : β) ↦ (0 : 𝕜)) hR_nonneg hC_nonneg
      hrow_sum hrow hcol_sum hcol = 0 := by
  ext x a
  simp

/-- The kernel operator is additive in the kernel. -/
theorem kernelCLM_add (K₁ K₂ : α → β → 𝕜) {R₁ C₁ R₂ C₂ R₃ C₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hC₁ : 0 ≤ C₁)
    (hrow_sum₁ : ∀ a, Summable fun b ↦ ‖K₁ a b‖) (hrow₁ : ∀ a, (∑' b, ‖K₁ a b‖) ≤ R₁)
    (hcol_sum₁ : ∀ b, Summable fun a ↦ ‖K₁ a b‖) (hcol₁ : ∀ b, (∑' a, ‖K₁ a b‖) ≤ C₁)
    (hR₂ : 0 ≤ R₂) (hC₂ : 0 ≤ C₂)
    (hrow_sum₂ : ∀ a, Summable fun b ↦ ‖K₂ a b‖) (hrow₂ : ∀ a, (∑' b, ‖K₂ a b‖) ≤ R₂)
    (hcol_sum₂ : ∀ b, Summable fun a ↦ ‖K₂ a b‖) (hcol₂ : ∀ b, (∑' a, ‖K₂ a b‖) ≤ C₂)
    (hR₃ : 0 ≤ R₃) (hC₃ : 0 ≤ C₃)
    (hrow_sum₃ : ∀ a, Summable fun b ↦ ‖K₁ a b + K₂ a b‖)
    (hrow₃ : ∀ a, (∑' b, ‖K₁ a b + K₂ a b‖) ≤ R₃)
    (hcol_sum₃ : ∀ b, Summable fun a ↦ ‖K₁ a b + K₂ a b‖)
    (hcol₃ : ∀ b, (∑' a, ‖K₁ a b + K₂ a b‖) ≤ C₃) :
    kernelCLM (fun a b ↦ K₁ a b + K₂ a b) hR₃ hC₃ hrow_sum₃ hrow₃ hcol_sum₃ hcol₃ =
      kernelCLM K₁ hR₁ hC₁ hrow_sum₁ hrow₁ hcol_sum₁ hcol₁ +
        kernelCLM K₂ hR₂ hC₂ hrow_sum₂ hrow₂ hcol_sum₂ hcol₂ := by
  ext x a
  simp only [kernelCLM_apply, add_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  exact (summable_kernel_mul (hrow_sum₁ a) x).tsum_add (summable_kernel_mul (hrow_sum₂ a) x)

/-- The kernel operator commutes with negation of the kernel. -/
theorem kernelCLM_neg (K : α → β → 𝕜) {R₁ C₁ R₂ C₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hC₁ : 0 ≤ C₁)
    (hrow_sum₁ : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow₁ : ∀ a, (∑' b, ‖K a b‖) ≤ R₁)
    (hcol_sum₁ : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol₁ : ∀ b, (∑' a, ‖K a b‖) ≤ C₁)
    (hR₂ : 0 ≤ R₂) (hC₂ : 0 ≤ C₂)
    (hrow_sum₂ : ∀ a, Summable fun b ↦ ‖-K a b‖) (hrow₂ : ∀ a, (∑' b, ‖-K a b‖) ≤ R₂)
    (hcol_sum₂ : ∀ b, Summable fun a ↦ ‖-K a b‖) (hcol₂ : ∀ b, (∑' a, ‖-K a b‖) ≤ C₂) :
    kernelCLM (fun a b ↦ -K a b) hR₂ hC₂ hrow_sum₂ hrow₂ hcol_sum₂ hcol₂ =
      -kernelCLM K hR₁ hC₁ hrow_sum₁ hrow₁ hcol_sum₁ hcol₁ := by
  ext x a
  simp only [kernelCLM_apply, neg_apply, lp.coeFn_neg, Pi.neg_apply, neg_mul]
  exact tsum_neg

/-- The kernel operator is subtractive in the kernel. -/
theorem kernelCLM_sub (K₁ K₂ : α → β → 𝕜) {R₁ C₁ R₂ C₂ R₃ C₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hC₁ : 0 ≤ C₁)
    (hrow_sum₁ : ∀ a, Summable fun b ↦ ‖K₁ a b‖) (hrow₁ : ∀ a, (∑' b, ‖K₁ a b‖) ≤ R₁)
    (hcol_sum₁ : ∀ b, Summable fun a ↦ ‖K₁ a b‖) (hcol₁ : ∀ b, (∑' a, ‖K₁ a b‖) ≤ C₁)
    (hR₂ : 0 ≤ R₂) (hC₂ : 0 ≤ C₂)
    (hrow_sum₂ : ∀ a, Summable fun b ↦ ‖K₂ a b‖) (hrow₂ : ∀ a, (∑' b, ‖K₂ a b‖) ≤ R₂)
    (hcol_sum₂ : ∀ b, Summable fun a ↦ ‖K₂ a b‖) (hcol₂ : ∀ b, (∑' a, ‖K₂ a b‖) ≤ C₂)
    (hR₃ : 0 ≤ R₃) (hC₃ : 0 ≤ C₃)
    (hrow_sum₃ : ∀ a, Summable fun b ↦ ‖K₁ a b - K₂ a b‖)
    (hrow₃ : ∀ a, (∑' b, ‖K₁ a b - K₂ a b‖) ≤ R₃)
    (hcol_sum₃ : ∀ b, Summable fun a ↦ ‖K₁ a b - K₂ a b‖)
    (hcol₃ : ∀ b, (∑' a, ‖K₁ a b - K₂ a b‖) ≤ C₃) :
    kernelCLM (fun a b ↦ K₁ a b - K₂ a b) hR₃ hC₃ hrow_sum₃ hrow₃ hcol_sum₃ hcol₃ =
      kernelCLM K₁ hR₁ hC₁ hrow_sum₁ hrow₁ hcol_sum₁ hcol₁ -
        kernelCLM K₂ hR₂ hC₂ hrow_sum₂ hrow₂ hcol_sum₂ hcol₂ := by
  ext x a
  simp only [kernelCLM_apply, sub_apply, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  exact (summable_kernel_mul (hrow_sum₁ a) x).tsum_sub (summable_kernel_mul (hrow_sum₂ a) x)

/-- The kernel operator is `𝕜`-homogeneous in the kernel. -/
theorem kernelCLM_smul (c : 𝕜) (K : α → β → 𝕜) {R₁ C₁ R₂ C₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hC₁ : 0 ≤ C₁)
    (hrow_sum₁ : ∀ a, Summable fun b ↦ ‖K a b‖) (hrow₁ : ∀ a, (∑' b, ‖K a b‖) ≤ R₁)
    (hcol_sum₁ : ∀ b, Summable fun a ↦ ‖K a b‖) (hcol₁ : ∀ b, (∑' a, ‖K a b‖) ≤ C₁)
    (hR₂ : 0 ≤ R₂) (hC₂ : 0 ≤ C₂)
    (hrow_sum₂ : ∀ a, Summable fun b ↦ ‖c • K a b‖) (hrow₂ : ∀ a, (∑' b, ‖c • K a b‖) ≤ R₂)
    (hcol_sum₂ : ∀ b, Summable fun a ↦ ‖c • K a b‖) (hcol₂ : ∀ b, (∑' a, ‖c • K a b‖) ≤ C₂) :
    kernelCLM (fun a b ↦ c • K a b) hR₂ hC₂ hrow_sum₂ hrow₂ hcol_sum₂ hcol₂ =
      c • kernelCLM K hR₁ hC₁ hrow_sum₁ hrow₁ hcol_sum₁ hcol₁ := by
  ext x a
  simp only [kernelCLM_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, mul_assoc, tsum_mul_left]

end SchurKernel

/-! ### Banded Kernel Specializations on `ℤ` and `ℕ` -/

section BandedKernel

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma band_int_lt_abs_of_notMem {a x : ℤ} {m : ℕ}
    (hx : x ∉ Finset.Icc (a - (m : ℤ)) (a + (m : ℤ))) :
    (m : ℤ) < |a - x| := by
  rw [Finset.mem_Icc] at hx
  rw [lt_abs]
  omega

private lemma summable_norm_band_int_row {K : ℤ → ℤ → 𝕜} {m : ℕ}
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (j : ℤ) :
    Summable fun k ↦ ‖K j k‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc (j - m) (j + m)) fun k hk ↦ by
    rw [hband j k (band_int_lt_abs_of_notMem hk), _root_.norm_zero]

private lemma summable_norm_band_int_col {K : ℤ → ℤ → 𝕜} {m : ℕ}
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (k : ℤ) :
    Summable fun j ↦ ‖K j k‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc (k - m) (k + m)) fun j hj ↦ by
    have hlt : (m : ℤ) < |j - k| := by
      rw [abs_sub_comm]
      exact band_int_lt_abs_of_notMem hj
    rw [hband j k hlt, _root_.norm_zero]

private lemma tsum_norm_band_int_le {f : ℤ → 𝕜} (a : ℤ) (m : ℕ) {B : ℝ}
    (hsupp : ∀ x ∉ Finset.Icc (a - (m : ℤ)) (a + (m : ℤ)), ‖f x‖ = 0)
    (hle : ∀ x, ‖f x‖ ≤ B) :
    (∑' x, ‖f x‖) ≤ (2 * m + 1 : ℝ) * B := by
  rw [tsum_eq_sum hsupp]
  calc ∑ x ∈ Finset.Icc (a - (m : ℤ)) (a + (m : ℤ)), ‖f x‖
      ≤ ∑ _x ∈ Finset.Icc (a - (m : ℤ)) (a + (m : ℤ)), B := Finset.sum_le_sum fun x _ ↦ hle x
    _ = ((Finset.Icc (a - (m : ℤ)) (a + (m : ℤ))).card : ℝ) * B := by simp
    _ = (2 * m + 1 : ℝ) * B := by
        rw [Int.card_Icc]
        have h2 : a + (m : ℤ) + 1 - (a - (m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) := by omega
        rw [h2, Int.toNat_natCast]
        push_cast
        ring

private lemma tsum_norm_band_int_row_le {K : ℤ → ℤ → 𝕜} {m : ℕ} {B : ℝ}
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) (j : ℤ) :
    (∑' k, ‖K j k‖) ≤ (2 * m + 1 : ℝ) * B :=
  tsum_norm_band_int_le j m
    (fun k hk ↦ by rw [hband j k (band_int_lt_abs_of_notMem hk), _root_.norm_zero])
    (fun k ↦ hle j k)

private lemma tsum_norm_band_int_col_le {K : ℤ → ℤ → 𝕜} {m : ℕ} {B : ℝ}
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) (k : ℤ) :
    (∑' j, ‖K j k‖) ≤ (2 * m + 1 : ℝ) * B :=
  tsum_norm_band_int_le k m
    (fun j hj ↦ by
      have hlt : (m : ℤ) < |j - k| := by
        rw [abs_sub_comm]
        exact band_int_lt_abs_of_notMem hj
      rw [hband j k hlt, _root_.norm_zero])
    (fun j ↦ hle j k)

/-- A `(2 * m + 1)`-banded kernel `K : ℤ → ℤ → 𝕜` with entrywise bound `‖K j k‖ ≤ B` defines a
continuous `𝕜`-linear operator on `lp (fun _ : ℤ ↦ 𝕜) 2`. -/
noncomputable def bandKernelIntCLM (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) :
    lp (fun _ : ℤ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) 2 :=
  kernelCLM (R := (2 * m + 1 : ℝ) * B) (C := (2 * m + 1 : ℝ) * B) K
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (fun j ↦ summable_of_ne_finset_zero (s := Finset.Icc (j - m) (j + m)) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [hband j k (by rw [lt_abs]; omega), _root_.norm_zero])
    (fun j ↦ by
      rw [tsum_eq_sum (s := Finset.Icc (j - m) (j + m)) fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [hband j k (by rw [lt_abs]; omega), _root_.norm_zero]]
      calc ∑ k ∈ Finset.Icc (j - m) (j + m), ‖K j k‖
          ≤ ∑ _k ∈ Finset.Icc (j - m) (j + m), B := Finset.sum_le_sum fun k _ ↦ hle j k
        _ = (2 * m + 1 : ℝ) * B := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            congr 1
            have h2 : j + (m : ℤ) + 1 - (j - (m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) := by omega
            rw [h2, Int.toNat_natCast]
            push_cast
            ring)
    (fun k ↦ summable_of_ne_finset_zero (s := Finset.Icc (k - m) (k + m)) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [hband j k (by rw [lt_abs]; omega), _root_.norm_zero])
    (fun k ↦ by
      rw [tsum_eq_sum (s := Finset.Icc (k - m) (k + m)) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [hband j k (by rw [lt_abs]; omega), _root_.norm_zero]]
      calc ∑ j ∈ Finset.Icc (k - m) (k + m), ‖K j k‖
          ≤ ∑ _j ∈ Finset.Icc (k - m) (k + m), B := Finset.sum_le_sum fun j _ ↦ hle j k
        _ = (2 * m + 1 : ℝ) * B := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            congr 1
            have h2 : k + (m : ℤ) + 1 - (k - (m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) := by omega
            rw [h2, Int.toNat_natCast]
            push_cast
            ring)

/-- Definitional unfolding of `lp.bandKernelIntCLM` on vectors. -/
theorem bandKernelIntCLM_def (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (x : lp (fun _ : ℤ ↦ 𝕜) 2) :
    ⇑(bandKernelIntCLM K m hB hband hle x) = kernelFun K x :=
  rfl

/-- Identification of `lp.bandKernelIntCLM` with `lp.kernelCLM` under any valid Schur bounds. -/
theorem bandKernelIntCLM_eq_kernelCLM (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow_sum : ∀ j, Summable fun k ↦ ‖K j k‖) (hrow : ∀ j, (∑' k, ‖K j k‖) ≤ R)
    (hcol_sum : ∀ k, Summable fun j ↦ ‖K j k‖) (hcol : ∀ k, (∑' j, ‖K j k‖) ≤ C) :
    bandKernelIntCLM K m hB hband hle =
      kernelCLM K hR hC hrow_sum hrow hcol_sum hcol := by
  ext x j
  rfl

/-- Pointwise evaluation of `lp.bandKernelIntCLM`. -/
@[simp, grind =]
theorem bandKernelIntCLM_apply (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (x : lp (fun _ : ℤ ↦ 𝕜) 2) (j : ℤ) :
    bandKernelIntCLM K m hB hband hle x j = ∑' k, K j k * x k :=
  rfl

/-- Finite-sum evaluation of `lp.bandKernelIntCLM` over the band `Finset.Icc (j - m) (j + m)`. -/
theorem bandKernelIntCLM_apply_sum_Icc (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (x : lp (fun _ : ℤ ↦ 𝕜) 2) (j : ℤ) :
    bandKernelIntCLM K m hB hband hle x j =
      ∑ k ∈ Finset.Icc (j - m) (j + m), K j k * x k := by
  rw [bandKernelIntCLM_apply, tsum_eq_sum]
  intro k hk
  rw [hband j k (band_int_lt_abs_of_notMem hk), zero_mul]

/-- Action of `lp.bandKernelIntCLM` on a single-coordinate vector `lp.single 2 k c`. -/
theorem bandKernelIntCLM_single_apply (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (k : ℤ) (c : 𝕜) (j : ℤ) :
    bandKernelIntCLM K m hB hband hle (lp.single 2 k c) j = K j k * c := by
  rw [bandKernelIntCLM_eq_kernelCLM K m hB hband hle
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (summable_norm_band_int_row hband) (tsum_norm_band_int_row_le hband hle)
    (summable_norm_band_int_col hband) (tsum_norm_band_int_col_le hband hle)]
  exact kernelCLM_single_apply K _ _ _ _ _ _ k c j

/-- Matrix coefficient of `lp.bandKernelIntCLM` between unit coordinate vectors. -/
theorem inner_single_bandKernelIntCLM_single (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (j k : ℤ) :
    ⟪lp.single 2 j (1 : 𝕜),
        bandKernelIntCLM K m hB hband hle (lp.single 2 k 1)⟫_𝕜 = K j k := by
  rw [inner_single_left_two, bandKernelIntCLM_single_apply, mul_one]

/-- Operator-norm bound `‖bandKernelIntCLM ...‖ ≤ (2 * m + 1 : ℝ) * B`. -/
theorem norm_bandKernelIntCLM_le (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) :
    ‖bandKernelIntCLM K m hB hband hle‖ ≤ (2 * m + 1 : ℝ) * B := by
  rw [bandKernelIntCLM_eq_kernelCLM K m hB hband hle
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (summable_norm_band_int_row hband) (tsum_norm_band_int_row_le hband hle)
    (summable_norm_band_int_col hband) (tsum_norm_band_int_col_le hband hle)]
  have hle_sqrt := norm_kernelCLM_le K
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (summable_norm_band_int_row hband) (tsum_norm_band_int_row_le hband hle)
    (summable_norm_band_int_col hband) (tsum_norm_band_int_col_le hband hle)
  rwa [Real.sqrt_mul_self (mul_nonneg (by positivity) hB)] at hle_sqrt

/-- Hilbert-space adjoint of `lp.bandKernelIntCLM`. -/
theorem adjoint_bandKernelIntCLM (K : ℤ → ℤ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℤ, (m : ℤ) < |j - k| → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) :
    (bandKernelIntCLM K m hB hband hle).adjoint =
      bandKernelIntCLM (fun k j ↦ star (K j k)) m hB
        (fun k j hkj ↦ by
          rw [hband j k (by simpa only [abs_sub_comm] using hkj), star_zero])
        (fun k j ↦ by simpa only [norm_star] using hle j k) := by
  refine lp.ext_continuousLinearMap (p := 2) (by norm_num) fun k ↦ ?_
  ext j
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rw [← inner_single_left_two j, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_single_right, bandKernelIntCLM_single_apply, mul_one, RCLike.inner_apply,
    ← RCLike.star_def, mul_comm, bandKernelIntCLM_single_apply, mul_one]

private lemma summable_norm_band_nat_row {K : ℕ → ℕ → 𝕜} {m : ℕ}
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (j : ℕ) :
    Summable fun k ↦ ‖K j k‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc (j - m) (j + m)) fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [hband j k (by omega), _root_.norm_zero]

private lemma summable_norm_band_nat_col {K : ℕ → ℕ → 𝕜} {m : ℕ}
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (k : ℕ) :
    Summable fun j ↦ ‖K j k‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc (k - m) (k + m)) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    rw [hband j k (by omega), _root_.norm_zero]

private lemma tsum_norm_band_nat_le {f : ℕ → 𝕜} (a m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ x ∉ Finset.Icc (a - m) (a + m), ‖f x‖ = 0)
    (hle : ∀ x, ‖f x‖ ≤ B) :
    (∑' x, ‖f x‖) ≤ (2 * m + 1 : ℝ) * B := by
  rw [tsum_eq_sum hsupp]
  calc ∑ x ∈ Finset.Icc (a - m) (a + m), ‖f x‖
      ≤ ∑ _x ∈ Finset.Icc (a - m) (a + m), B := Finset.sum_le_sum fun x _ ↦ hle x
    _ = ((Finset.Icc (a - m) (a + m)).card : ℝ) * B := by simp
    _ ≤ (2 * m + 1 : ℝ) * B := by
        gcongr
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : a + m + 1 - (a - m) ≤ 2 * m + 1)

private lemma tsum_norm_band_nat_row_le {K : ℕ → ℕ → 𝕜} {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0)
    (hle : ∀ j k, ‖K j k‖ ≤ B) (j : ℕ) :
    (∑' k, ‖K j k‖) ≤ (2 * m + 1 : ℝ) * B :=
  tsum_norm_band_nat_le j m hB
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [hband j k (by omega), _root_.norm_zero])
    (fun k ↦ hle j k)

private lemma tsum_norm_band_nat_col_le {K : ℕ → ℕ → 𝕜} {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0)
    (hle : ∀ j k, ‖K j k‖ ≤ B) (k : ℕ) :
    (∑' j, ‖K j k‖) ≤ (2 * m + 1 : ℝ) * B :=
  tsum_norm_band_nat_le k m hB
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [hband j k (by omega), _root_.norm_zero])
    (fun j ↦ hle j k)

/-- A `(2 * m + 1)`-banded kernel `K : ℕ → ℕ → 𝕜` with entrywise bound `‖K j k‖ ≤ B` defines a
continuous `𝕜`-linear operator on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
noncomputable def bandKernelNatCLM (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  kernelCLM (R := (2 * m + 1 : ℝ) * B) (C := (2 * m + 1 : ℝ) * B) K
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (fun j ↦ summable_of_ne_finset_zero (s := Finset.Icc (j - m) (j + m)) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [hband j k (by omega), _root_.norm_zero])
    (fun j ↦ by
      rw [tsum_eq_sum (s := Finset.Icc (j - m) (j + m)) fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [hband j k (by omega), _root_.norm_zero]]
      calc ∑ k ∈ Finset.Icc (j - m) (j + m), ‖K j k‖
          ≤ ∑ _k ∈ Finset.Icc (j - m) (j + m), B := Finset.sum_le_sum fun k _ ↦ hle j k
        _ = ((Finset.Icc (j - m) (j + m)).card : ℝ) * B := by simp
        _ ≤ (2 * m + 1 : ℝ) * B := by
            gcongr
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : j + m + 1 - (j - m) ≤ 2 * m + 1))
    (fun k ↦ summable_of_ne_finset_zero (s := Finset.Icc (k - m) (k + m)) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [hband j k (by omega), _root_.norm_zero])
    (fun k ↦ by
      rw [tsum_eq_sum (s := Finset.Icc (k - m) (k + m)) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [hband j k (by omega), _root_.norm_zero]]
      calc ∑ j ∈ Finset.Icc (k - m) (k + m), ‖K j k‖
          ≤ ∑ _j ∈ Finset.Icc (k - m) (k + m), B := Finset.sum_le_sum fun j _ ↦ hle j k
        _ = ((Finset.Icc (k - m) (k + m)).card : ℝ) * B := by simp
        _ ≤ (2 * m + 1 : ℝ) * B := by
            gcongr
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : k + m + 1 - (k - m) ≤ 2 * m + 1))

/-- Definitional unfolding of `lp.bandKernelNatCLM` on vectors. -/
theorem bandKernelNatCLM_def (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ⇑(bandKernelNatCLM K m hB hband hle x) = kernelFun K x :=
  rfl

/-- Identification of `lp.bandKernelNatCLM` with `lp.kernelCLM` under any valid Schur bounds. -/
theorem bandKernelNatCLM_eq_kernelCLM (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow_sum : ∀ j, Summable fun k ↦ ‖K j k‖) (hrow : ∀ j, (∑' k, ‖K j k‖) ≤ R)
    (hcol_sum : ∀ k, Summable fun j ↦ ‖K j k‖) (hcol : ∀ k, (∑' j, ‖K j k‖) ≤ C) :
    bandKernelNatCLM K m hB hband hle =
      kernelCLM K hR hC hrow_sum hrow hcol_sum hcol := by
  ext x j
  rfl

/-- Pointwise evaluation of `lp.bandKernelNatCLM`. -/
@[simp, grind =]
theorem bandKernelNatCLM_apply (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (j : ℕ) :
    bandKernelNatCLM K m hB hband hle x j = ∑' k, K j k * x k :=
  rfl

/-- Finite-sum evaluation of `lp.bandKernelNatCLM` over the band `Finset.Icc (j - m) (j + m)`. -/
theorem bandKernelNatCLM_apply_sum_Icc (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) (j : ℕ) :
    bandKernelNatCLM K m hB hband hle x j =
      ∑ k ∈ Finset.Icc (j - m) (j + m), K j k * x k := by
  rw [bandKernelNatCLM_apply, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [hband j k (by omega), zero_mul]

/-- Action of `lp.bandKernelNatCLM` on a single-coordinate vector `lp.single 2 k c`. -/
theorem bandKernelNatCLM_single_apply (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (k : ℕ) (c : 𝕜) (j : ℕ) :
    bandKernelNatCLM K m hB hband hle (lp.single 2 k c) j = K j k * c := by
  rw [bandKernelNatCLM_eq_kernelCLM K m hB hband hle
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (summable_norm_band_nat_row hband) (tsum_norm_band_nat_row_le hB hband hle)
    (summable_norm_band_nat_col hband) (tsum_norm_band_nat_col_le hB hband hle)]
  exact kernelCLM_single_apply K _ _ _ _ _ _ k c j

/-- Matrix coefficient of `lp.bandKernelNatCLM` between unit coordinate vectors. -/
theorem inner_single_bandKernelNatCLM_single (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B)
    (j k : ℕ) :
    ⟪lp.single 2 j (1 : 𝕜),
        bandKernelNatCLM K m hB hband hle (lp.single 2 k 1)⟫_𝕜 = K j k := by
  rw [inner_single_left_two, bandKernelNatCLM_single_apply, mul_one]

/-- Operator-norm bound `‖bandKernelNatCLM ...‖ ≤ (2 * m + 1 : ℝ) * B`. -/
theorem norm_bandKernelNatCLM_le (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) :
    ‖bandKernelNatCLM K m hB hband hle‖ ≤ (2 * m + 1 : ℝ) * B := by
  rw [bandKernelNatCLM_eq_kernelCLM K m hB hband hle
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (summable_norm_band_nat_row hband) (tsum_norm_band_nat_row_le hB hband hle)
    (summable_norm_band_nat_col hband) (tsum_norm_band_nat_col_le hB hband hle)]
  have hle_sqrt := norm_kernelCLM_le K
    (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)
    (summable_norm_band_nat_row hband) (tsum_norm_band_nat_row_le hB hband hle)
    (summable_norm_band_nat_col hband) (tsum_norm_band_nat_col_le hB hband hle)
  rwa [Real.sqrt_mul_self (mul_nonneg (by positivity) hB)] at hle_sqrt

/-- Hilbert-space adjoint of `lp.bandKernelNatCLM`. -/
theorem adjoint_bandKernelNatCLM (K : ℕ → ℕ → 𝕜) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hband : ∀ j k : ℕ, m < Int.natAbs ((j : ℤ) - k) → K j k = 0) (hle : ∀ j k, ‖K j k‖ ≤ B) :
    (bandKernelNatCLM K m hB hband hle).adjoint =
      bandKernelNatCLM (fun k j ↦ star (K j k)) m hB
        (fun k j hkj ↦ by
          have hsym : Int.natAbs ((j : ℤ) - k) = Int.natAbs ((k : ℤ) - j) := by omega
          rw [hband j k (hsym.symm ▸ hkj), star_zero])
        (fun k j ↦ by simpa only [norm_star] using hle j k) := by
  refine lp.ext_continuousLinearMap (p := 2) (by norm_num) fun k ↦ ?_
  ext j
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rw [← inner_single_left_two j, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_single_right, bandKernelNatCLM_single_apply, mul_one, RCLike.inner_apply,
    ← RCLike.star_def, mul_comm, bandKernelNatCLM_single_apply, mul_one]

end BandedKernel

/-! ### Concrete Witnesses and Sharpness Theorems on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section Witnesses

/-- The unilateral right-shift operator on `lp (fun _ : ℕ ↦ ℂ) 2`, realized as a `1`-banded
kernel operator with kernel `K j k = if j = k + 1 then 1 else 0`. -/
noncomputable def unilateralShiftKernelCLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  bandKernelNatCLM (fun j k ↦ if j = k + 1 then (1 : ℂ) else 0) 1 zero_le_one
    (fun j k hjk ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
    (fun j k ↦ by split_ifs <;> norm_num)

/-- Definitional unfolding of `lp.unilateralShiftKernelCLM` on vectors. -/
theorem unilateralShiftKernelCLM_def (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(unilateralShiftKernelCLM x) =
      kernelFun (fun j k ↦ if j = k + 1 then (1 : ℂ) else 0) x :=
  rfl

/-- Pointwise coordinate evaluation of `lp.unilateralShiftKernelCLM`. -/
@[simp, grind =]
theorem unilateralShiftKernelCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    unilateralShiftKernelCLM x j = ∑' k : ℕ, (if j = k + 1 then (1 : ℂ) else 0) * x k :=
  rfl

private lemma unilateralShift_row_sum (j : ℕ) :
    Summable fun k : ℕ ↦ ‖if j = k + 1 then (1 : ℂ) else 0‖ := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (j - 1) (j + 1)) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  simp [show j ≠ k + 1 by omega]

private lemma unilateralShift_row_le (j : ℕ) :
    (∑' k : ℕ, ‖if j = k + 1 then (1 : ℂ) else 0‖) ≤ 1 := by
  cases j with
  | zero =>
      have hzero (k : ℕ) : ‖if (0 : ℕ) = k + 1 then (1 : ℂ) else 0‖ = 0 := by simp
      simp_rw [hzero, tsum_zero]
      norm_num
  | succ j =>
      have hsing : (fun k : ℕ ↦ ‖if j + 1 = k + 1 then (1 : ℂ) else 0‖) =
          fun k ↦ if k = j then (1 : ℝ) else 0 := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk, Ne.symm hk]
      rw [hsing, tsum_ite_eq]

private lemma unilateralShift_col_sum (k : ℕ) :
    Summable fun j : ℕ ↦ ‖if j = k + 1 then (1 : ℂ) else 0‖ := by
  refine summable_of_ne_finset_zero (s := {k + 1}) fun j hj ↦ ?_
  rw [Finset.mem_singleton] at hj
  simp [hj]

private lemma unilateralShift_col_le (k : ℕ) :
    (∑' j : ℕ, ‖if j = k + 1 then (1 : ℂ) else 0‖) ≤ 1 := by
  have hsing : (fun j : ℕ ↦ ‖if j = k + 1 then (1 : ℂ) else 0‖) =
      fun j ↦ if j = k + 1 then (1 : ℝ) else 0 := by
    funext j
    split_ifs <;> norm_num
  rw [hsing, tsum_ite_eq]

/-- Sharpness witness for `R = C = 1`: `‖unilateralShiftKernelCLM‖ = 1`. -/
theorem norm_unilateralShiftKernelCLM_eq_one : ‖unilateralShiftKernelCLM‖ = 1 := by
  have heq : unilateralShiftKernelCLM =
      kernelCLM (fun j k ↦ if j = k + 1 then (1 : ℂ) else 0) zero_le_one zero_le_one
        unilateralShift_row_sum unilateralShift_row_le
        unilateralShift_col_sum unilateralShift_col_le :=
    bandKernelNatCLM_eq_kernelCLM _ 1 zero_le_one
      (fun j k hjk ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
      (fun j k ↦ by split_ifs <;> norm_num)
      zero_le_one zero_le_one unilateralShift_row_sum unilateralShift_row_le
      unilateralShift_col_sum unilateralShift_col_le
  have hle : ‖unilateralShiftKernelCLM‖ ≤ 1 := by
    rw [heq]
    simpa only [mul_one, Real.sqrt_one] using
      norm_kernelCLM_le _ zero_le_one zero_le_one
        unilateralShift_row_sum unilateralShift_row_le
        unilateralShift_col_sum unilateralShift_col_le
  have hge : 1 ≤ ‖unilateralShiftKernelCLM‖ := by
    have h1 := unilateralShiftKernelCLM.le_opNorm (lp.single 2 0 (1 : ℂ))
    have happ : unilateralShiftKernelCLM (lp.single 2 0 (1 : ℂ)) 1 = 1 := by
      have hs := bandKernelNatCLM_single_apply
        (fun j k ↦ if j = k + 1 then (1 : ℂ) else 0) 1 zero_le_one
        (fun j k hjk ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
        (fun j k ↦ by split_ifs <;> norm_num) 0 (1 : ℂ) 1
      change (bandKernelNatCLM _ 1 _ _ _) (lp.single 2 0 (1 : ℂ)) 1 = 1
      rw [hs]
      norm_num
    have hnorm_le := lp.norm_apply_le_norm (p := 2) (by norm_num)
      (unilateralShiftKernelCLM (lp.single 2 0 (1 : ℂ))) 1
    have hcoord : 1 ≤ ‖unilateralShiftKernelCLM (lp.single 2 0 (1 : ℂ))‖ := by
      rw [happ, norm_one] at hnorm_le
      exact hnorm_le
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one] at h1
    exact hcoord.trans h1
  exact le_antisymm hle hge

private lemma asymmetricFour_row_sum (j : ℕ) :
    Summable fun k : ℕ ↦ ‖if j = 0 ∧ k < 4 then (1 : ℂ) else 0‖ := by
  refine summable_of_ne_finset_zero (s := Finset.range 4) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp [hk]

private lemma asymmetricFour_row_le (j : ℕ) :
    (∑' k : ℕ, ‖if j = 0 ∧ k < 4 then (1 : ℂ) else 0‖) ≤ 4 := by
  by_cases hj : j = 0
  · subst hj
    rw [tsum_eq_sum (s := Finset.range 4) fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simp [hk]]
    calc ∑ k ∈ Finset.range 4, ‖if (0 : ℕ) = 0 ∧ k < 4 then (1 : ℂ) else 0‖
        = ∑ _k ∈ Finset.range 4, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk
            simp [hk]
      _ ≤ 4 := by norm_num
  · have hzero (k : ℕ) : ‖if j = 0 ∧ k < 4 then (1 : ℂ) else 0‖ = 0 := by simp [hj]
    simp_rw [hzero, tsum_zero]
    norm_num

private lemma asymmetricFour_col_sum (k : ℕ) :
    Summable fun j : ℕ ↦ ‖if j = 0 ∧ k < 4 then (1 : ℂ) else 0‖ := by
  refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
  rw [Finset.mem_singleton] at hj
  simp [hj]

private lemma asymmetricFour_col_le (k : ℕ) :
    (∑' j : ℕ, ‖if j = 0 ∧ k < 4 then (1 : ℂ) else 0‖) ≤ 1 := by
  rw [tsum_eq_sum (s := {0}) fun j hj ↦ by
    rw [Finset.mem_singleton] at hj
    simp [hj]]
  rw [Finset.sum_singleton]
  split_ifs <;> norm_num

/-- Asymmetric row-supported kernel operator on `lp (fun _ : ℕ ↦ ℂ) 2` with kernel
`K j k = if j = 0 ∧ k < 4 then 1 else 0`, row bound `R = 4`, and column bound `C = 1`. -/
noncomputable def asymmetricFourKernelCLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  kernelCLM (fun j k ↦ if j = 0 ∧ k < 4 then (1 : ℂ) else 0)
    (by norm_num : (0 : ℝ) ≤ 4) zero_le_one
    (fun j ↦ summable_of_ne_finset_zero (s := Finset.range 4) fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simp [hk])
    (fun j ↦ by
      by_cases hj : j = 0
      · subst hj
        rw [tsum_eq_sum (s := Finset.range 4) fun k hk ↦ by
          rw [Finset.mem_range] at hk
          simp [hk]]
        calc ∑ k ∈ Finset.range 4, ‖if (0 : ℕ) = 0 ∧ k < 4 then (1 : ℂ) else 0‖
            = ∑ _k ∈ Finset.range 4, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [Finset.mem_range] at hk
                simp [hk]
          _ ≤ 4 := by norm_num
      · have hzero (k : ℕ) : ‖if j = 0 ∧ k < 4 then (1 : ℂ) else 0‖ = 0 := by simp [hj]
        simp_rw [hzero, tsum_zero]
        norm_num)
    (fun k ↦ summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      simp [hj])
    (fun k ↦ by
      rw [tsum_eq_sum (s := {0}) fun j hj ↦ by
        rw [Finset.mem_singleton] at hj
        simp [hj]]
      rw [Finset.sum_singleton]
      split_ifs <;> norm_num)

/-- Definitional unfolding of `lp.asymmetricFourKernelCLM` on vectors. -/
theorem asymmetricFourKernelCLM_def (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(asymmetricFourKernelCLM x) =
      kernelFun (fun j k ↦ if j = 0 ∧ k < 4 then (1 : ℂ) else 0) x :=
  rfl

/-- Pointwise coordinate evaluation of `lp.asymmetricFourKernelCLM`. -/
@[simp, grind =]
theorem asymmetricFourKernelCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    asymmetricFourKernelCLM x j =
      ∑' k : ℕ, (if j = 0 ∧ k < 4 then (1 : ℂ) else 0) * x k :=
  rfl

/-- Sharpness witness for asymmetric bounds `R = 4, C = 1`:
`‖asymmetricFourKernelCLM‖ = 2 = Real.sqrt (4 * 1)`, attained on
`∑ k ∈ Finset.range 4, lp.single 2 k (1 : ℂ)`. -/
theorem norm_asymmetricFourKernelCLM_eq_two : ‖asymmetricFourKernelCLM‖ = 2 := by
  have hle : ‖asymmetricFourKernelCLM‖ ≤ 2 := by
    have h4 : Real.sqrt (4 * 1) = 2 := by
      rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have heq : asymmetricFourKernelCLM =
        kernelCLM (fun j k ↦ if j = 0 ∧ k < 4 then (1 : ℂ) else 0)
          (by norm_num : (0 : ℝ) ≤ 4) zero_le_one
          asymmetricFour_row_sum asymmetricFour_row_le
          asymmetricFour_col_sum asymmetricFour_col_le := by
      ext x j
      rfl
    rw [heq]
    exact (norm_kernelCLM_le _ (by norm_num : (0 : ℝ) ≤ 4) zero_le_one
      asymmetricFour_row_sum asymmetricFour_row_le
      asymmetricFour_col_sum asymmetricFour_col_le).trans_eq h4
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ k ∈ Finset.range 4, lp.single 2 k (1 : ℂ)
  have hv_norm : ‖v‖ = 2 := by
    have hsq := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)
      (fun _ ↦ (1 : ℂ)) (Finset.range 4)
    have hsq' : ‖v‖ ^ 2 = 4 := by
      simpa [v, ENNReal.toReal_ofNat] using hsq
    nlinarith [norm_nonneg v]
  have happ : asymmetricFourKernelCLM v 0 = 4 := by
    rw [map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply]
    calc ∑ k ∈ Finset.range 4,
            asymmetricFourKernelCLM (lp.single 2 k (1 : ℂ)) 0
        = ∑ _k ∈ Finset.range 4, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          change (kernelCLM _ _ _ _ _ _ _) (lp.single 2 k (1 : ℂ)) 0 = 1
          rw [kernelCLM_single_apply]
          simp [hk]
      _ = 4 := by norm_num
  have hge : 2 ≤ ‖asymmetricFourKernelCLM‖ := by
    have h1 := asymmetricFourKernelCLM.le_opNorm v
    have h0 : (4 : ℝ) ≤ ‖asymmetricFourKernelCLM v‖ := by
      have hna := lp.norm_apply_le_norm (p := 2) (by norm_num) (asymmetricFourKernelCLM v) 0
      simpa only [happ, Complex.norm_ofNat] using hna
    rw [hv_norm] at h1
    linarith
  exact le_antisymm hle hge

end Witnesses

end lp
