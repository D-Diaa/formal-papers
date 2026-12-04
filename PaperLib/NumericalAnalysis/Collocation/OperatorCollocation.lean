module

public import PaperLib.NumericalAnalysis.Collocation.RKHSCollocation

/-!
# Operator- and Jet-Nonlinear Reproducing Kernel Collocation

Extends the rank-adaptive reproducing kernel Hilbert space collocation framework of
`PaperLib.NumericalAnalysis.Collocation.RKHSCollocation` from zero-order Nemytskii nonlinearities
`M x (u x)` to general operator and differential-jet nonlinearities `N : H₁ → Ω → ℝ` solving
`(L u) x = N u x` (such as convection-reaction equations with first-derivative nonlinearities
`N u x = F (x, u x, (D u) x)` where `D : H₁ →L[ℝ] H₃` maps into a reproducing kernel Hilbert space
`H₃` over `Ω`):

1. **Joint evaluation and jet continuity**: `continuous_rkhs_eval_uncurry` and
   `continuous_uncurry_jet1` show that `(v, x) ↦ F (x, v x, (D v) x)` is jointly continuous on
   `H₁ × Ω` whenever `RKHS.kerFun H₁`, `RKHS.kerFun H₃`, and `F` are continuous.
2. **Unconditional exact series**: `opCollocTrunc`, `hasSum_opColloc_series`,
   `tendsto_opCollocTrunc`, `tendstoUniformly_opCollocTrunc_of_compactSpace`, and
   `norm_sq_sub_opCollocTrunc_eq_tsum` expand any solution of `(L u) x = N u x` without assuming
   linear independence of `collocAtom L pts`.
3. **Rank-adaptive iterative jet collocation**: `opIterApprox`, `opIterSeed`, `opIterCoeff`,
   `tendsto_opIterApprox_of_norm_bounded_of_pivot_subseq`, and
   `tendstoUniformly_opIterApprox_eq_unique_of_compactSpace_of_pivot_subseq` establish norm and
   uniform convergence from norm-boundedness and pivot accumulation alone.

## Main declarations

* `RKHSCollocation.continuous_rkhs_eval_uncurry`
* `RKHSCollocation.continuous_uncurry_jet1`
* `RKHSCollocation.opCollocTrunc`
* `RKHSCollocation.hasSum_opColloc_series`
* `RKHSCollocation.tendsto_opCollocTrunc`
* `RKHSCollocation.tendstoUniformly_opCollocTrunc_of_compactSpace`
* `RKHSCollocation.norm_sq_sub_opCollocTrunc_eq_tsum`
* `RKHSCollocation.opIterApprox`
* `RKHSCollocation.opIterSeed`
* `RKHSCollocation.opIterCoeff`
* `RKHSCollocation.norm_sq_opIterApprox_eq_sum`
* `RKHSCollocation.monotone_norm_opIterApprox`
* `RKHSCollocation.tendsto_opIterApprox_of_norm_bounded_of_pivot_subseq`
* `RKHSCollocation.tendsto_opIterApprox_eq_unique_of_pivot_subseq`
* `RKHSCollocation.tendstoUniformly_opIterApprox_eq_unique_of_compactSpace_of_pivot_subseq`
* `RKHSCollocation.tendsto_opIterApprox_of_norm_bounded`
-/

public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace RKHSCollocation

/-! ### Joint Continuity of RKHS Point Evaluation and First-Order Jet Maps -/

section JetContinuity

/-- Joint continuity of the evaluation pairing `(v, x) ↦ v x` on `H × Ω` whenever the kernel map
`RKHS.kerFun H` is continuous. -/
theorem continuous_rkhs_eval_uncurry {Ω H : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (hker : Continuous (RKHS.kerFun H)) :
    Continuous (fun p : H × Ω ↦ p.1 p.2) := by
  have heval : Continuous (fun x : Ω ↦ RKHS.eval H x) :=
    (RKHS.continuous_eval_iff_continuous_kerFun H).mpr hker
  simpa only [Function.comp_def, RKHS.eval_apply] using
    isBoundedBilinearMap_apply.continuous.comp ((heval.comp continuous_snd).prodMk continuous_fst)

/-- Joint continuity on `H₁ × Ω` of a first-order differential-jet nonlinearity
`(v, x) ↦ F (x, v x, (D v) x)` where `D : H₁ →L[ℝ] H₃` is a bounded linear operator into a
reproducing kernel Hilbert space `H₃` over `Ω`. -/
theorem continuous_uncurry_jet1 {Ω H₁ H₃ : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [RKHS ℝ H₃ Ω ℝ]
    (D : H₁ →L[ℝ] H₃) {F : Ω × ℝ × ℝ → ℝ}
    (hker₁ : Continuous (RKHS.kerFun H₁)) (hker₃ : Continuous (RKHS.kerFun H₃))
    (hF : Continuous F) :
    Continuous (Function.uncurry fun (v : H₁) (x : Ω) ↦ F (x, v x, (D v) x)) := by
  have heval₁ : Continuous (fun p : H₁ × Ω ↦ p.1 p.2) := continuous_rkhs_eval_uncurry hker₁
  have heval₃ : Continuous (fun p : H₁ × Ω ↦ (D p.1) p.2) :=
    (continuous_rkhs_eval_uncurry hker₃).comp ((D.continuous.comp continuous_fst).prodMk
      continuous_snd)
  exact hF.comp (continuous_snd.prodMk (heval₁.prodMk heval₃))

end JetContinuity

/-! ### Unconditional Exact Collocation Series for Operator Nonlinearities -/

section ExactOpSeries

variable {Ω H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- The `n`-th partial sum of the exact collocation series for an operator equation
`(L u) x = N u x`. -/
def opCollocTrunc (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (u : H₁) (n : ℕ) : H₁ :=
  ∑ i ∈ Finset.range n,
    (∑ k ∈ Finset.range (i + 1),
      collocTriCoeff (collocAtom L pts) i k * N u (pts k)) • collocBasis L pts i

/-- Definitional equation for `opCollocTrunc`. -/
theorem opCollocTrunc_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (u : H₁) (n : ℕ) :
    opCollocTrunc L pts N u n =
      ∑ i ∈ Finset.range n,
        (∑ k ∈ Finset.range (i + 1),
          collocTriCoeff (collocAtom L pts) i k * N u (pts k)) • collocBasis L pts i := by rfl

/-- Reduction of `opCollocTrunc` to `collocTrunc` with frozen right-hand side `x ↦ N u x`. -/
theorem opCollocTrunc_eq_collocTrunc [RKHS ℝ H₁ Ω ℝ] (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω)
    (N : H₁ → Ω → ℝ) (u : H₁) (n : ℕ) :
    opCollocTrunc L pts N u n = collocTrunc L pts (fun x _ ↦ N u x) u n := by
  rw [opCollocTrunc_def, collocTrunc_def]

@[simp, grind =]
theorem opCollocTrunc_zero (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (u : H₁) :
    opCollocTrunc L pts N u 0 = 0 := by simp [opCollocTrunc]

/-- One-step recurrence for `opCollocTrunc`. -/
theorem opCollocTrunc_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (u : H₁) (n : ℕ) :
    opCollocTrunc L pts N u (n + 1) = opCollocTrunc L pts N u n +
      (∑ k ∈ Finset.range (n + 1),
        collocTriCoeff (collocAtom L pts) n k * N u (pts k)) • collocBasis L pts n :=
  Finset.sum_range_succ _ n

/-- Unconditional one-step Pythagorean remainder identity for `opCollocTrunc`. -/
theorem norm_sq_sub_opCollocTrunc_succ [RKHS ℝ H₁ Ω ℝ] {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω}
    {N : H₁ → Ω → ℝ} {u : H₁} (hu : ∀ x : Ω, (L u) x = N u x) (n : ℕ) :
    ‖u - opCollocTrunc L pts N u (n + 1)‖ ^ 2 +
        (∑ k ∈ Finset.range (n + 1),
          collocTriCoeff (collocAtom L pts) n k * N u (pts k)) ^ 2 =
      ‖u - opCollocTrunc L pts N u n‖ ^ 2 := by
  rw [opCollocTrunc_eq_collocTrunc, opCollocTrunc_eq_collocTrunc]
  exact norm_sq_sub_collocTrunc_succ (pts := pts) (M := fun x _ ↦ N u x) hu n

section TopologicalExactOpSeries

variable [TopologicalSpace Ω] [RKHS ℝ H₁ Ω ℝ]
variable {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {N : H₁ → Ω → ℝ} {u : H₁}
variable (hL : Function.Injective L) (hpts : DenseRange pts)
variable (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
variable (hu : ∀ x : Ω, (L u) x = N u x)
include hL hpts hcont hu

/-- **Unconditional exact collocation series** for `(L u) x = N u x`: requires no linear
independence of `collocAtom L pts`. -/
theorem hasSum_opColloc_series :
    HasSum (fun i ↦
      (∑ k ∈ Finset.range (i + 1),
        collocTriCoeff (collocAtom L pts) i k * N u (pts k)) •
        collocBasis L pts i) u :=
  hasSum_colloc_series (M := fun x _ ↦ N u x) hL hpts hcont hu

/-- Norm convergence of `opCollocTrunc L pts N u` to `u` in `H₁`. -/
theorem tendsto_opCollocTrunc : Tendsto (opCollocTrunc L pts N u) atTop (𝓝 u) :=
  (hasSum_opColloc_series hL hpts hcont hu).tendsto_sum_nat

/-- Uniform convergence of `opCollocTrunc L pts N u` on a compact domain `Ω`. -/
theorem tendstoUniformly_opCollocTrunc_of_compactSpace [CompactSpace Ω]
    (hker : Continuous (RKHS.kerFun H₁)) :
    TendstoUniformly (fun n ↦ ⇑(opCollocTrunc L pts N u n)) (⇑u) atTop := by
  simpa only [← opCollocTrunc_eq_collocTrunc] using
    tendstoUniformly_collocTrunc_of_compactSpace (M := fun x _ ↦ N u x) hL hpts hcont hu hker

/-- Unconditional Parseval tail formula for `‖u - opCollocTrunc L pts N u n‖ ^ 2`. -/
theorem norm_sq_sub_opCollocTrunc_eq_tsum (n : ℕ) :
    ‖u - opCollocTrunc L pts N u n‖ ^ 2 =
      ∑' i : ℕ,
        (∑ k ∈ Finset.range (i + n + 1),
          collocTriCoeff (collocAtom L pts) (i + n) k * N u (pts k)) ^ 2 := by
  rw [opCollocTrunc_eq_collocTrunc]
  exact norm_sq_sub_collocTrunc_eq_tsum (M := fun x _ ↦ N u x) hL hpts hcont hu n

end TopologicalExactOpSeries

end ExactOpSeries

/-! ### Rank-Adaptive Iterative Scheme for Operator and Jet Nonlinearities -/

section OpIterativeScheme

variable {Ω H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- The `n`-th nonlinear collocation iterate generated from initial guess `w₀ : H₁`, operator
`L : H₁ →L[ℝ] H₂`, collocation points `pts : ℕ → Ω`, and operator nonlinearity `N : H₁ → Ω → ℝ`. -/
def opIterApprox (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) : ℕ → H₁
  | 0 => 0
  | n + 1 =>
    opIterApprox L pts N w₀ n +
      (∑ k ∈ (Finset.range (n + 1)).attach,
        collocTriCoeff (collocAtom L pts) n k.1 *
          N (if k.1 = 0 then w₀ else opIterApprox L pts N w₀ k.1) (pts k.1)) •
        collocBasis L pts n
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Finset.mem_range.mp k.2

/-- Seed iterate fed into `N` at collocation index `k`: `w₀` at `k = 0`, and `opIterApprox` for
`k ≥ 1`. -/
def opIterSeed (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (k : ℕ) : H₁ :=
  if k = 0 then w₀ else opIterApprox L pts N w₀ k

/-- Definitional equation for `opIterSeed`. -/
theorem opIterSeed_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (k : ℕ) :
    opIterSeed L pts N w₀ k = if k = 0 then w₀ else opIterApprox L pts N w₀ k := by rfl

@[simp, grind =]
theorem opIterSeed_zero (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) :
    opIterSeed L pts N w₀ 0 = w₀ := by simp [opIterSeed]

@[simp, grind =]
theorem opIterSeed_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (k : ℕ) :
    opIterSeed L pts N w₀ (k + 1) = opIterApprox L pts N w₀ (k + 1) := by simp [opIterSeed]

/-- The `i`-th iterative operator-collocation coefficient along `collocBasis L pts i`. -/
def opIterCoeff (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1),
    collocTriCoeff (collocAtom L pts) i k * N (opIterSeed L pts N w₀ k) (pts k)

/-- Definitional equation for `opIterCoeff`. -/
theorem opIterCoeff_def (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (i : ℕ) :
    opIterCoeff L pts N w₀ i =
      ∑ k ∈ Finset.range (i + 1),
        collocTriCoeff (collocAtom L pts) i k * N (opIterSeed L pts N w₀ k) (pts k) := by rfl

@[simp, grind =]
theorem opIterApprox_zero (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) :
    opIterApprox L pts N w₀ 0 = 0 := by rw [opIterApprox]

/-- Step recurrence `opIterApprox (n + 1) = opIterApprox n + opIterCoeff n • collocBasis n`. -/
theorem opIterApprox_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (n : ℕ) :
    opIterApprox L pts N w₀ (n + 1) =
      opIterApprox L pts N w₀ n + opIterCoeff L pts N w₀ n • collocBasis L pts n := by
  rw [opIterApprox, opIterCoeff]
  congr 2
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k ↦ collocTriCoeff (collocAtom L pts) n k * N (opIterSeed L pts N w₀ k) (pts k))

/-- Partial-sum representation `opIterApprox n = ∑ i < n, opIterCoeff i • collocBasis i`. -/
theorem opIterApprox_eq_sum (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) (n : ℕ) :
    opIterApprox L pts N w₀ n =
      ∑ i ∈ Finset.range n, opIterCoeff L pts N w₀ i • collocBasis L pts i := by
  induction n with
  | zero => simp
  | succ n ih => rw [opIterApprox_succ, ih, Finset.sum_range_succ]

/-- For a zero-order Nemytskii nonlinearity `N v x = M x (v x)`, `opIterApprox` coincides with
`iterApprox`. -/
theorem opIterApprox_eq_iterApprox [RKHS ℝ H₁ Ω ℝ] (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω)
    (M : Ω → ℝ → ℝ) (w₀ : H₁) (n : ℕ) :
    opIterApprox L pts (fun v x ↦ M x (v x)) w₀ n = iterApprox L pts M w₀ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [opIterApprox_succ, iterApprox_succ, ih m (Nat.lt_succ_self m), opIterCoeff_def,
        iterCoeff_def]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      cases k with
      | zero => simp
      | succ j =>
        simp only [opIterSeed_succ, iterSeed_succ]
        rw [ih (j + 1) (Finset.mem_range.mp hk)]

/-- At any non-pivot index `i` (`collocNormFactor = 0`), `opIterCoeff L pts N w₀ i = 0`. -/
theorem opIterCoeff_eq_zero_of_normFactor_eq_zero {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω}
    (N : H₁ → Ω → ℝ) (w₀ : H₁) {i : ℕ} (hi : collocNormFactor (collocAtom L pts) i = 0) :
    opIterCoeff L pts N w₀ i = 0 := by
  rw [opIterCoeff_def]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [collocTriCoeff_eq_zero_of_normFactor_left hi k, zero_mul]

/-- Unconditional Pythagorean squared-norm recurrence for `opIterApprox`. -/
theorem norm_sq_opIterApprox_succ (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁)
    (n : ℕ) :
    ‖opIterApprox L pts N w₀ (n + 1)‖ ^ 2 =
      ‖opIterApprox L pts N w₀ n‖ ^ 2 + (opIterCoeff L pts N w₀ n) ^ 2 := by
  rw [opIterApprox_succ]
  by_cases hn0 : collocBasis L pts n = 0
  · rw [hn0, smul_zero, add_zero,
      opIterCoeff_eq_zero_of_normFactor_eq_zero N w₀ ((collocBasis_eq_zero_iff L pts n).mp hn0),
      zero_pow two_ne_zero, add_zero]
  · have hunit : ‖collocBasis L pts n‖ = 1 := by
      rw [collocBasis_def] at hn0 ⊢
      exact InnerProductSpace.gramSchmidtNormed_unit_length' hn0
    have horth : ⟪opIterApprox L pts N w₀ n, opIterCoeff L pts N w₀ n • collocBasis L pts n⟫_ℝ =
        0 := by
      rw [opIterApprox_eq_sum, inner_smul_right, sum_inner]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦ ?_)
      have hin : i ≠ n := ne_of_lt (Finset.mem_range.mp hi)
      rw [inner_smul_left, collocBasis_def, InnerProductSpace.gramSchmidtNormed,
        InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
        InnerProductSpace.gramSchmidt_orthogonal ℝ (collocAtom L pts) hin,
        mul_zero, mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (opIterApprox L pts N w₀ n) (opIterCoeff L pts N w₀ n • collocBasis L pts n) horth
    have hterm : ‖opIterCoeff L pts N w₀ n • collocBasis L pts n‖ ^ 2 =
        (opIterCoeff L pts N w₀ n) ^ 2 := by
      rw [norm_smul, hunit, mul_one, Real.norm_eq_abs, sq_abs]
    rw [← sq, ← sq, ← sq, hterm] at hpyth
    exact hpyth

/-- Unconditional Parseval identity for `‖opIterApprox L pts N w₀ n‖ ^ 2`. -/
theorem norm_sq_opIterApprox_eq_sum (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁)
    (n : ℕ) :
    ‖opIterApprox L pts N w₀ n‖ ^ 2 = ∑ i ∈ Finset.range n, (opIterCoeff L pts N w₀ i) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [norm_sq_opIterApprox_succ, ih, Finset.sum_range_succ]

/-- The iterate norms `n ↦ ‖opIterApprox L pts N w₀ n‖` are unconditionally monotonically
nondecreasing. -/
theorem monotone_norm_opIterApprox (L : H₁ →L[ℝ] H₂) (pts : ℕ → Ω) (N : H₁ → Ω → ℝ) (w₀ : H₁) :
    Monotone (fun n ↦ ‖opIterApprox L pts N w₀ n‖) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hsq : ‖opIterApprox L pts N w₀ n‖ ^ 2 ≤ ‖opIterApprox L pts N w₀ (n + 1)‖ ^ 2 := by
    rw [norm_sq_opIterApprox_succ L pts N w₀ n]; linarith [sq_nonneg (opIterCoeff L pts N w₀ n)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end OpIterativeScheme

section OpIterativeConvergence

variable {Ω H₁ H₂ : Type*} [TopologicalSpace Ω]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ Ω ℝ]

/-- **Rank-adaptive iterative RKHS collocation convergence for operator/jet nonlinearities**:
when `(v, x) ↦ N v x` is jointly continuous on `H₁ × Ω`, every `x : Ω` is a limit of a strictly
increasing subsequence of Gram–Schmidt pivot nodes (`collocNormFactor ≠ 0`), and
`opIterApprox L pts N w₀` is norm-bounded, the iterates converge in `H₁` to a solution `w` of
`(L w) x = N w x` everywhere on `Ω`. -/
theorem tendsto_opIterApprox_of_norm_bounded_of_pivot_subseq
    {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {N : H₁ → Ω → ℝ} {w₀ : H₁}
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hN : Continuous (Function.uncurry N))
    (hpivot : ∀ x : Ω, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ n : ℕ, collocNormFactor (collocAtom L pts) (φ n) ≠ 0) ∧
        Tendsto (pts ∘ φ) atTop (𝓝 x))
    (hbd : ∃ C : ℝ, ∀ n : ℕ, ‖opIterApprox L pts N w₀ n‖ ≤ C) :
    ∃ w : H₁,
      Tendsto (opIterApprox L pts N w₀) atTop (𝓝 w) ∧
      HasSum (fun i ↦ opIterCoeff L pts N w₀ i • collocBasis L pts i) w ∧
      ∀ x : Ω, (L w) x = N w x := by
  let S : Set ℕ := { i | InnerProductSpace.gramSchmidtNormed ℝ (collocAtom L pts) i ≠ 0 }
  have hv : Orthonormal ℝ (fun s : S ↦ collocBasis L pts s.1) := by
    simpa only [collocBasis_def] using
      InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) (collocAtom L pts)
  obtain ⟨C, hC⟩ := hbd
  have hsum_sq : Summable (fun i : ℕ ↦ (opIterCoeff L pts N w₀ i) ^ 2) := by
    refine summable_of_sum_range_le (c := C ^ 2) (fun i ↦ sq_nonneg _) fun n ↦ ?_
    rw [← norm_sq_opIterApprox_eq_sum L pts N w₀ n]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
  have hnorm_sq : Summable (fun s : S ↦ ‖opIterCoeff L pts N w₀ s.1‖ ^ 2) := by
    have hcomp : Summable ((fun i : ℕ ↦ (opIterCoeff L pts N w₀ i) ^ 2) ∘ (Subtype.val : S → ℕ)) :=
      hsum_sq.comp_injective (Subtype.val_injective (p := (· ∈ S)))
    exact hcomp.congr fun s ↦ by simp [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  have hsum_S : Summable (fun s : S ↦ opIterCoeff L pts N w₀ s.1 • collocBasis L pts s.1) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hv.orthogonalFamily.summable_iff_norm_sq_summable
        (fun s : S ↦ opIterCoeff L pts N w₀ s.1)).mpr hnorm_sq
  let w : H₁ := ∑' s : S, opIterCoeff L pts N w₀ s.1 • collocBasis L pts s.1
  have hhasSum_S : HasSum (fun s : S ↦ opIterCoeff L pts N w₀ s.1 • collocBasis L pts s.1) w :=
    hsum_S.hasSum
  have hsupp :
      Function.support (fun i : ℕ ↦ opIterCoeff L pts N w₀ i • collocBasis L pts i) ⊆ S :=
    fun i hi hnotin ↦ by
      have hzero : collocBasis L pts i = 0 := by
        rw [collocBasis_def]; simpa [S] using hnotin
      exact hi (by simp [hzero])
  have hhasSum : HasSum (fun i ↦ opIterCoeff L pts N w₀ i • collocBasis L pts i) w :=
    (hasSum_subtype_iff_of_support_subset hsupp).mp hhasSum_S
  have htendsto : Tendsto (opIterApprox L pts N w₀) atTop (𝓝 w) := by
    simpa only [← opIterApprox_eq_sum L pts N w₀] using hhasSum.tendsto_sum_nat
  have hinner_w : ∀ i : ℕ, ⟪w, collocBasis L pts i⟫_ℝ = opIterCoeff L pts N w₀ i := fun i ↦ by
    by_cases hi0 : collocBasis L pts i = 0
    · rw [hi0, inner_zero_right,
        opIterCoeff_eq_zero_of_normFactor_eq_zero N w₀ ((collocBasis_eq_zero_iff L pts i).mp hi0)]
    · let s : S := ⟨i, by
        change InnerProductSpace.gramSchmidtNormed ℝ (collocAtom L pts) i ≠ 0
        rwa [← collocBasis_def]⟩
      have hmap := hhasSum_S.mapL (innerSL ℝ (collocBasis L pts s.1))
      have hite : (fun t : S ↦
          innerSL ℝ (collocBasis L pts s.1) (opIterCoeff L pts N w₀ t.1 • collocBasis L pts t.1)) =
            fun t : S ↦ if t = s then opIterCoeff L pts N w₀ s.1 else 0 := by
        ext t
        rw [innerSL_apply_apply, inner_smul_right]
        by_cases hts : t = s
        · subst hts; rw [real_inner_self_eq_norm_sq, hv.1 s]; simp
        · rw [hv.2 (Ne.symm hts), mul_zero]; simp [hts]
      rw [hite] at hmap
      rw [real_inner_comm]
      exact hmap.unique (hasSum_ite_eq s (opIterCoeff L pts N w₀ s.1))
  have hnode : ∀ i : ℕ, collocNormFactor (collocAtom L pts) i ≠ 0 →
      (L w) (pts i) = N (opIterSeed L pts N w₀ i) (pts i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have heq := (inner_collocBasis_eq_sum_collocTriCoeff L pts w i).symm.trans (hinner_w i)
      rw [opIterCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ] at heq
      have hpre :
          ∑ k ∈ Finset.range i, collocTriCoeff (collocAtom L pts) i k * (L w) (pts k) =
            ∑ k ∈ Finset.range i,
              collocTriCoeff (collocAtom L pts) i k * N (opIterSeed L pts N w₀ k) (pts k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          by_cases hk0 : collocNormFactor (collocAtom L pts) k = 0
          · rw [collocTriCoeff_eq_zero_of_normFactor_right hk0 i, zero_mul, zero_mul]
          · rw [ih k (Finset.mem_range.mp hk) hk0]
      rw [hpre] at heq
      have hdiag_eq := add_left_cancel heq
      rw [collocTriCoeff_diag hi] at hdiag_eq
      exact mul_left_cancel₀ (inv_ne_zero hi) hdiag_eq
  refine ⟨w, htendsto, hhasSum, fun x ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_piv, hφ_tend⟩ := hpivot x
  have hL_tend : Tendsto (fun n ↦ (L w) (pts (φ n))) atTop (𝓝 ((L w) x)) :=
    (hcont (L w)).continuousAt.tendsto.comp hφ_tend
  have hseed_tend : Tendsto (fun n ↦ opIterSeed L pts N w₀ (φ n)) atTop (𝓝 w) := by
    refine (htendsto.comp hφ_mono.tendsto_atTop).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    simp [opIterSeed, Nat.ne_of_gt (lt_of_lt_of_le hn (hφ_mono.id_le n))]
  have hN_tend : Tendsto (fun n ↦ N (opIterSeed L pts N w₀ (φ n)) (pts (φ n))) atTop
      (𝓝 (N w x)) :=
    hN.continuousAt.tendsto.comp (hseed_tend.prodMk_nhds hφ_tend)
  have hL_eq_N : (fun n ↦ (L w) (pts (φ n))) =
      fun n ↦ N (opIterSeed L pts N w₀ (φ n)) (pts (φ n)) :=
    funext fun n ↦ hnode (φ n) (hφ_piv n)
  exact tendsto_nhds_unique hL_tend (hL_eq_N ▸ hN_tend)

/-- Under pivot accumulation, if `u : H₁` is the unique solution of `(L v) x = N v x`, then
`opIterApprox L pts N w₀` converges to `u` in `H₁`. -/
theorem tendsto_opIterApprox_eq_unique_of_pivot_subseq
    {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {N : H₁ → Ω → ℝ} {w₀ u : H₁}
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hN : Continuous (Function.uncurry N))
    (hpivot : ∀ x : Ω, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ n : ℕ, collocNormFactor (collocAtom L pts) (φ n) ≠ 0) ∧
        Tendsto (pts ∘ φ) atTop (𝓝 x))
    (hbd : ∃ C : ℝ, ∀ n : ℕ, ‖opIterApprox L pts N w₀ n‖ ≤ C)
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = N v x) → v = u) :
    Tendsto (opIterApprox L pts N w₀) atTop (𝓝 u) := by
  obtain ⟨w, htend, _, hsol⟩ :=
    tendsto_opIterApprox_of_norm_bounded_of_pivot_subseq hcont hN hpivot hbd
  rwa [hu_uniq w hsol] at htend

/-- On a compact domain `Ω` with continuous `RKHS.kerFun H₁`, `opIterApprox L pts N w₀` converges
uniformly on `Ω` to the unique solution `u`. -/
theorem tendstoUniformly_opIterApprox_eq_unique_of_compactSpace_of_pivot_subseq
    [CompactSpace Ω] [RKHS ℝ H₁ Ω ℝ]
    {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {N : H₁ → Ω → ℝ} {w₀ u : H₁}
    (hker : Continuous (RKHS.kerFun H₁))
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hN : Continuous (Function.uncurry N))
    (hpivot : ∀ x : Ω, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ n : ℕ, collocNormFactor (collocAtom L pts) (φ n) ≠ 0) ∧
        Tendsto (pts ∘ φ) atTop (𝓝 x))
    (hbd : ∃ C : ℝ, ∀ n : ℕ, ‖opIterApprox L pts N w₀ n‖ ≤ C)
    (hu_uniq : ∀ v : H₁, (∀ x : Ω, (L v) x = N v x) → v = u) :
    TendstoUniformly (fun n ↦ ⇑(opIterApprox L pts N w₀ n)) (⇑u) atTop := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
  exact RKHS.tendstoUniformly_of_norm_kerFun_le (fun x ↦ hC x (Set.mem_univ x))
    (tendsto_opIterApprox_eq_unique_of_pivot_subseq hcont hN hpivot hbd hu_uniq)

/-- Linearly independent specialization of
`tendsto_opIterApprox_of_norm_bounded_of_pivot_subseq`. -/
theorem tendsto_opIterApprox_of_norm_bounded
    {L : H₁ →L[ℝ] H₂} {pts : ℕ → Ω} {N : H₁ → Ω → ℝ} {w₀ : H₁}
    (hli : LinearIndependent ℝ (collocAtom L pts))
    (hcont : ∀ v : H₂, Continuous (v : Ω → ℝ))
    (hN : Continuous (Function.uncurry N))
    (hsubseq : ∀ x : Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (pts ∘ φ) atTop (𝓝 x))
    (hbd : ∃ C : ℝ, ∀ n : ℕ, ‖opIterApprox L pts N w₀ n‖ ≤ C) :
    ∃ w : H₁,
      Tendsto (opIterApprox L pts N w₀) atTop (𝓝 w) ∧
      HasSum (fun i ↦ opIterCoeff L pts N w₀ i • collocBasis L pts i) w ∧
      ∀ x : Ω, (L w) x = N w x :=
  tendsto_opIterApprox_of_norm_bounded_of_pivot_subseq hcont hN
    (fun x ↦ let ⟨φ, hmono, htend⟩ := hsubseq x
      ⟨φ, hmono, fun n ↦ ne_of_gt (collocNormFactor_pos hli (φ n)), htend⟩) hbd

end OpIterativeConvergence

end RKHSCollocation
