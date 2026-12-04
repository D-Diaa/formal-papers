module

public import PaperLib.Analysis.Fourier.EndpointCorrection.BernoulliBasis

/-!
# Krylov--Lanczos Endpoint-Corrected Fourier Approximation

Develops the Krylov--Lanczos endpoint-correction procedure on `[0, T]` (`T > 0`): the correction
polynomial `P_q(t) = ∑_{k=0}^{q-1} A_k B_k(t)` built from the scaled Bernoulli basis `B_k`, the
corrected remainder `F = f - P_q`, and the reconstructed approximant `I_{N,q}^{KL} = S_N[F] + P_q`.
Proves endpoint compatibility of `F` up to order `q - 1`, exact formulas for the Fourier
coefficients of `F`, `L^2` and `L^∞` convergence rates for `I_{N,q}^{KL}`, term-by-term
differentiation and derivative error identities, `L^2` and `L^∞` derivative convergence rates,
exactness on the Bernoulli correction basis, and non-vacuity witnesses.

## Main declarations

* `FourierSeries.klCorrectionPoly`, `FourierSeries.klRemainder`, `FourierSeries.klApprox`:
  Krylov--Lanczos correction polynomial, corrected remainder, and reconstructed approximant.
* `FourierSeries.contDiff_klCorrectionPoly`, `FourierSeries.integral_klCorrectionPoly_eq_zero`,
  `FourierSeries.hasDerivAt_klCorrectionPoly`, `FourierSeries.iteratedDeriv_klCorrectionPoly`,
  `FourierSeries.endpointJump_klCorrectionPoly`: smoothness, zero-mean normalization, derivative
  formula, and Kronecker-delta endpoint jump reproduction for `klCorrectionPoly`.
* `FourierSeries.endpointJump_klRemainder`, `FourierSeries.iteratedDeriv_klRemainder_endpoint_eq`,
  `FourierSeries.realFourierCosCoeff_klRemainder_zero`,
  `FourierSeries.realFourierCosCoeff_klRemainder`, `FourierSeries.realFourierSinCoeff_klRemainder`:
  endpoint compatibility and exact Euler--Fourier coefficients of `klRemainder`.
* `FourierSeries.l2_error_klApprox_le`, `FourierSeries.isBigO_l2_error_klApprox`,
  `FourierSeries.sup_error_klApprox_le`, `FourierSeries.isBigO_sup_error_klApprox`,
  `FourierSeries.l2_error_klApprox_le_of_contDiff`,
  `FourierSeries.sup_error_klApprox_le_of_contDiff`: `L^2` and `L^∞` convergence rates of
  `klApprox`.
* `FourierSeries.deriv_realFourierPartialSum_klRemainder`, `FourierSeries.hasDerivAt_klApprox`,
  `FourierSeries.deriv_klApprox`, `FourierSeries.deriv_sub_deriv_klApprox_eq_remainder_sub`,
  `FourierSeries.iteratedDeriv_deriv_klRemainder_endpoint_eq`,
  `FourierSeries.l2_error_deriv_klApprox_le`, `FourierSeries.isBigO_l2_error_deriv_klApprox`,
  `FourierSeries.sup_error_deriv_klApprox_le`, `FourierSeries.isBigO_sup_error_deriv_klApprox`:
  differentiation of `klApprox`, derivative compatibility, and derivative `L^2`/`L^∞` rates.
* `FourierSeries.klApprox_bernoulliCorr_eq`,
  `FourierSeries.not_tendstoUniformlyOn_realFourierPartialSum_bernoulliCorr_zero`,
  `FourierSeries.endpointJump_exp`, `FourierSeries.endpointJump_klRemainder_exp`: exactness on the
  Bernoulli basis and nontrivial non-periodic witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics Real Topology

namespace FourierSeries

/-! ### 1. Krylov--Lanczos Correction Polynomial, Remainder, and Approximant -/

/-- The order-`q` Krylov--Lanczos endpoint-correction polynomial
`P_q(t) = ∑_{k=0}^{q-1} A_k B_k(t)` on `[0, T]`. -/
@[expose] def klCorrectionPoly (T : ℝ) (q : ℕ) (A : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range q, A k * bernoulliCorr T k t

lemma klCorrectionPoly_def (T : ℝ) (q : ℕ) (A : ℕ → ℝ) (t : ℝ) :
    klCorrectionPoly T q A t = ∑ k ∈ Finset.range q, A k * bernoulliCorr T k t := rfl

@[simp, grind =] lemma klCorrectionPoly_zero (T : ℝ) (A : ℕ → ℝ) (t : ℝ) :
    klCorrectionPoly T 0 A t = 0 := by simp [klCorrectionPoly]

lemma klCorrectionPoly_succ (T : ℝ) (q : ℕ) (A : ℕ → ℝ) (t : ℝ) :
    klCorrectionPoly T (q + 1) A t =
      klCorrectionPoly T q A t + A q * bernoulliCorr T q t := by
  simp [klCorrectionPoly, Finset.sum_range_succ]

@[simp, grind =] lemma klCorrectionPoly_zero_coeff (T : ℝ) (q : ℕ) (t : ℝ) :
    klCorrectionPoly T q 0 t = 0 := by simp [klCorrectionPoly]

lemma klCorrectionPoly_add (T : ℝ) (q : ℕ) (A B : ℕ → ℝ) (t : ℝ) :
    klCorrectionPoly T q (fun k ↦ A k + B k) t =
      klCorrectionPoly T q A t + klCorrectionPoly T q B t := by
  simp only [klCorrectionPoly_def, add_mul, Finset.sum_add_distrib]

lemma klCorrectionPoly_sub (T : ℝ) (q : ℕ) (A B : ℕ → ℝ) (t : ℝ) :
    klCorrectionPoly T q (fun k ↦ A k - B k) t =
      klCorrectionPoly T q A t - klCorrectionPoly T q B t := by
  simp only [klCorrectionPoly_def, sub_mul, Finset.sum_sub_distrib]

lemma klCorrectionPoly_smul (T c : ℝ) (q : ℕ) (A : ℕ → ℝ) (t : ℝ) :
    klCorrectionPoly T q (fun k ↦ c * A k) t = c * klCorrectionPoly T q A t := by
  simp only [klCorrectionPoly_def, mul_assoc, Finset.mul_sum]

lemma klCorrectionPoly_congr {T : ℝ} {q : ℕ} {A B : ℕ → ℝ} (h : ∀ k < q, A k = B k) (t : ℝ) :
    klCorrectionPoly T q A t = klCorrectionPoly T q B t := by
  simp only [klCorrectionPoly_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

/-- Smoothness (`C^∞`) of `FourierSeries.klCorrectionPoly`. -/
theorem contDiff_klCorrectionPoly (T : ℝ) (q : ℕ) (A : ℕ → ℝ) :
    ContDiff ℝ ⊤ (klCorrectionPoly T q A) := by
  change ContDiff ℝ ⊤ (fun t ↦ ∑ k ∈ Finset.range q, A k * bernoulliCorr T k t)
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_bernoulliCorr T k)

@[fun_prop] lemma continuous_klCorrectionPoly (T : ℝ) (q : ℕ) (A : ℕ → ℝ) :
    Continuous (klCorrectionPoly T q A) :=
  (contDiff_klCorrectionPoly T q A).continuous

/-- Zero-mean normalization `∫_0^T P_q(t) dt = 0` for every Krylov--Lanczos correction
polynomial. -/
theorem integral_klCorrectionPoly_eq_zero (T : ℝ) (q : ℕ) (A : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..T, klCorrectionPoly T q A t = 0 := by
  simp only [klCorrectionPoly_def]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    ((continuous_bernoulliCorr T k).intervalIntegrable 0 T).const_mul (A k)]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_bernoulliCorr_eq_zero, mul_zero]

/-- Derivative of `klCorrectionPoly T q A` for `T ≠ 0` and `1 ≤ q`. -/
theorem hasDerivAt_klCorrectionPoly {T : ℝ} (hT : T ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    (A : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (klCorrectionPoly T q A)
      (A 0 / T + ∑ k ∈ Finset.Ico 1 q, A k * bernoulliCorr T (k - 1) t) t := by
  have hsplit : klCorrectionPoly T q A = fun u ↦
      A 0 * bernoulliCorr T 0 u + ∑ k ∈ Finset.Ico 1 q, A k * bernoulliCorr T k u := by
    ext u
    rw [klCorrectionPoly_def,
      show Finset.range q = insert 0 (Finset.Ico 1 q) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  rw [hsplit]
  have h0 : HasDerivAt (fun u ↦ A 0 * bernoulliCorr T 0 u) (A 0 / T) t :=
    ((hasDerivAt_bernoulliCorr_zero T t).const_mul (A 0)).congr_deriv (by ring)
  have hrest : HasDerivAt (fun u ↦ ∑ k ∈ Finset.Ico 1 q, A k * bernoulliCorr T k u)
      (∑ k ∈ Finset.Ico 1 q, A k * bernoulliCorr T (k - 1) t) t := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hd := (hasDerivAt_bernoulliCorr_succ hT (k - 1) t).const_mul (A k)
    rwa [Nat.sub_add_cancel hk1] at hd
  exact h0.add hrest

/-- Formula for `deriv (klCorrectionPoly T q A) t` when `T ≠ 0` and `1 ≤ q`. -/
theorem deriv_klCorrectionPoly {T : ℝ} (hT : T ≠ 0) {q : ℕ} (hq : 1 ≤ q) (A : ℕ → ℝ) (t : ℝ) :
    deriv (klCorrectionPoly T q A) t =
      A 0 / T + ∑ k ∈ Finset.Ico 1 q, A k * bernoulliCorr T (k - 1) t :=
  (hasDerivAt_klCorrectionPoly hT hq A t).deriv

/-- Iterated derivatives of `klCorrectionPoly` distribute linearly over the Bernoulli basis. -/
theorem iteratedDeriv_klCorrectionPoly (T : ℝ) (q : ℕ) (A : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (klCorrectionPoly T q A) t =
      ∑ k ∈ Finset.range q, A k * iteratedDeriv j (bernoulliCorr T k) t := by
  have heq : klCorrectionPoly T q A =
      ∑ k ∈ Finset.range q, (fun u ↦ A k * bernoulliCorr T k u) := by
    ext u; simp [klCorrectionPoly_def]
  rw [heq, iteratedDeriv_sum (I := Finset.range q)
    (fun k _ ↦ (contDiff_const.mul (contDiff_bernoulliCorr T k)).contDiffAt.of_le le_top)]
  simp only [iteratedDeriv_const_mul_field]

/-- **Endpoint jump reproduction**: for `T ≠ 0`, `klCorrectionPoly T q A` reproduces `A j` for
`j < q` and has zero endpoint jump for `j ≥ q`. -/
theorem endpointJump_klCorrectionPoly {T : ℝ} (hT : T ≠ 0) (q : ℕ) (A : ℕ → ℝ) (j : ℕ) :
    endpointJump T (klCorrectionPoly T q A) j = if j < q then A j else 0 := by
  rw [endpointJump_def, iteratedDeriv_klCorrectionPoly, iteratedDeriv_klCorrectionPoly,
    ← Finset.sum_sub_distrib]
  have hterm (k : ℕ) :
      A k * iteratedDeriv j (bernoulliCorr T k) T - A k * iteratedDeriv j (bernoulliCorr T k) 0 =
        if k = j then A k else 0 := by
    rw [← mul_sub, bernoulliCorr_endpoint_jump hT j k]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  simp [Finset.mem_range]

/-- The `0`-th cosine coefficient of `klCorrectionPoly` vanishes. -/
@[simp] theorem realFourierCosCoeff_klCorrectionPoly_zero (T : ℝ) (q : ℕ) (A : ℕ → ℝ) :
    realFourierCosCoeff T (klCorrectionPoly T q A) 0 = 0 := by
  rw [realFourierCosCoeff_zero_index, integral_klCorrectionPoly_eq_zero, mul_zero]

/-- Exact cosine Fourier coefficients of `klCorrectionPoly T q A` for `1 ≤ n`. -/
theorem realFourierCosCoeff_klCorrectionPoly {T : ℝ} (hT : 0 < T) (q : ℕ) (A : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    realFourierCosCoeff T (klCorrectionPoly T q A) n =
      ∑ k ∈ Finset.range q, A k * bernoulliCosCoeff T k n := by
  change realFourierCosCoeff T (fun t ↦ ∑ k ∈ Finset.range q, A k * bernoulliCorr T k t) n = _
  rw [realFourierCosCoeff_sum (Finset.range q) (fun k _ ↦
    ((continuous_bernoulliCorr T k).intervalIntegrable 0 T).const_mul (A k)) n]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [realFourierCosCoeff_smul, realFourierCosCoeff_bernoulliCorr hT k hn]

/-- Exact sine Fourier coefficients of `klCorrectionPoly T q A` for `1 ≤ n`. -/
theorem realFourierSinCoeff_klCorrectionPoly {T : ℝ} (hT : 0 < T) (q : ℕ) (A : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    realFourierSinCoeff T (klCorrectionPoly T q A) n =
      ∑ k ∈ Finset.range q, A k * bernoulliSinCoeff T k n := by
  change realFourierSinCoeff T (fun t ↦ ∑ k ∈ Finset.range q, A k * bernoulliCorr T k t) n = _
  rw [realFourierSinCoeff_sum (Finset.range q) (fun k _ ↦
    ((continuous_bernoulliCorr T k).intervalIntegrable 0 T).const_mul (A k)) n]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [realFourierSinCoeff_smul, realFourierSinCoeff_bernoulliCorr hT k hn]

/-- The order-`q` Krylov--Lanczos corrected remainder
`F(t) = f(t) - ∑_{k=0}^{q-1} A_k(f) B_k(t)` on `[0, T]`. -/
@[expose] def klRemainder (T : ℝ) (f : ℝ → ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  f t - klCorrectionPoly T q (endpointJump T f) t

lemma klRemainder_def (T : ℝ) (f : ℝ → ℝ) (q : ℕ) (t : ℝ) :
    klRemainder T f q t = f t - klCorrectionPoly T q (endpointJump T f) t := rfl

@[simp, grind =] lemma klRemainder_zero (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    klRemainder T f 0 t = f t := by simp [klRemainder]

@[simp, grind =] lemma klRemainder_zero_fun (T : ℝ) (q : ℕ) (t : ℝ) :
    klRemainder T 0 q t = 0 := by simp [klRemainder, show endpointJump T 0 = 0 by ext; simp]

lemma klRemainder_smul (T c : ℝ) (f : ℝ → ℝ) (q : ℕ) (t : ℝ) :
    klRemainder T (fun s ↦ c * f s) q t = c * klRemainder T f q t := by
  simp only [klRemainder_def]
  rw [show endpointJump T (fun s ↦ c * f s) = fun k ↦ c * endpointJump T f k by
      ext k; exact endpointJump_smul T c f k, klCorrectionPoly_smul]; ring

lemma klRemainder_add {T : ℝ} {f g : ℝ → ℝ} {q : ℕ}
    (hf0 : ∀ k < q, ContDiffAt ℝ k f 0) (hfT : ∀ k < q, ContDiffAt ℝ k f T)
    (hg0 : ∀ k < q, ContDiffAt ℝ k g 0) (hgT : ∀ k < q, ContDiffAt ℝ k g T) (t : ℝ) :
    klRemainder T (fun s ↦ f s + g s) q t = klRemainder T f q t + klRemainder T g q t := by
  simp only [klRemainder_def]
  rw [klCorrectionPoly_congr (B := fun k ↦ endpointJump T f k + endpointJump T g k)
      (fun k hk ↦ endpointJump_add (hf0 k hk) (hfT k hk) (hg0 k hk) (hgT k hk)),
    klCorrectionPoly_add]; ring

lemma klRemainder_sub {T : ℝ} {f g : ℝ → ℝ} {q : ℕ}
    (hf0 : ∀ k < q, ContDiffAt ℝ k f 0) (hfT : ∀ k < q, ContDiffAt ℝ k f T)
    (hg0 : ∀ k < q, ContDiffAt ℝ k g 0) (hgT : ∀ k < q, ContDiffAt ℝ k g T) (t : ℝ) :
    klRemainder T (fun s ↦ f s - g s) q t = klRemainder T f q t - klRemainder T g q t := by
  simp only [klRemainder_def]
  rw [klCorrectionPoly_congr (B := fun k ↦ endpointJump T f k - endpointJump T g k)
      (fun k hk ↦ endpointJump_sub (hf0 k hk) (hfT k hk) (hg0 k hk) (hgT k hk)),
    klCorrectionPoly_sub]; ring

/-- The order-`(N, q)` Krylov--Lanczos endpoint-corrected Fourier approximant
`I_{N,q}^{KL}(t) = S_N[F](t) + ∑_{k=0}^{q-1} A_k(f) B_k(t)` on `[0, T]`. -/
@[expose] def klApprox (T : ℝ) (f : ℝ → ℝ) (N q : ℕ) (t : ℝ) : ℝ :=
  realFourierPartialSum T (klRemainder T f q) N t + klCorrectionPoly T q (endpointJump T f) t

lemma klApprox_def (T : ℝ) (f : ℝ → ℝ) (N q : ℕ) (t : ℝ) :
    klApprox T f N q t =
      realFourierPartialSum T (klRemainder T f q) N t +
        klCorrectionPoly T q (endpointJump T f) t := rfl

@[simp, grind =] lemma klApprox_zero (T : ℝ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    klApprox T f N 0 t = realFourierPartialSum T f N t := by
  simp [klApprox, show klRemainder T f 0 = f by ext; simp]

@[simp, grind =] lemma klApprox_zero_fun (T : ℝ) (N q : ℕ) (t : ℝ) :
    klApprox T 0 N q t = 0 := by
  simp [klApprox, show klRemainder T 0 q = 0 by ext; simp,
    show endpointJump T 0 = 0 by ext; simp]

@[fun_prop] lemma continuous_klApprox (T : ℝ) (f : ℝ → ℝ) (N q : ℕ) :
    Continuous (klApprox T f N q) :=
  (continuous_realFourierPartialSum T (klRemainder T f q) N).add
    (continuous_klCorrectionPoly T q (endpointJump T f))

/-- Exact error identity: the approximation error of `klApprox` equals the Fourier truncation
error of the corrected remainder `klRemainder`. -/
lemma klApprox_sub_eq_remainder_sub (T : ℝ) (f : ℝ → ℝ) (N q : ℕ) (t : ℝ) :
    f t - klApprox T f N q t =
      klRemainder T f q t - realFourierPartialSum T (klRemainder T f q) N t := by
  simp only [klApprox_def, klRemainder_def]; ring

lemma klApprox_smul (T c : ℝ) (f : ℝ → ℝ) (N q : ℕ) (t : ℝ) :
    klApprox T (fun s ↦ c * f s) N q t = c * klApprox T f N q t := by
  simp only [klApprox_def]
  rw [show klRemainder T (fun s ↦ c * f s) q = fun s ↦ c * klRemainder T f q s by
      ext s; exact klRemainder_smul T c f q s,
    realFourierPartialSum_smul,
    show endpointJump T (fun s ↦ c * f s) = fun k ↦ c * endpointJump T f k by
      ext k; exact endpointJump_smul T c f k,
    klCorrectionPoly_smul]; ring

lemma klApprox_add {T : ℝ} {f g : ℝ → ℝ} {q : ℕ}
    (hf_int : IntervalIntegrable f volume 0 T) (hg_int : IntervalIntegrable g volume 0 T)
    (hf0 : ∀ k < q, ContDiffAt ℝ k f 0) (hfT : ∀ k < q, ContDiffAt ℝ k f T)
    (hg0 : ∀ k < q, ContDiffAt ℝ k g 0) (hgT : ∀ k < q, ContDiffAt ℝ k g T)
    (N : ℕ) (t : ℝ) :
    klApprox T (fun s ↦ f s + g s) N q t = klApprox T f N q t + klApprox T g N q t := by
  have hrf : IntervalIntegrable (klRemainder T f q) volume 0 T :=
    hf_int.sub ((continuous_klCorrectionPoly T q (endpointJump T f)).intervalIntegrable 0 T)
  have hrg : IntervalIntegrable (klRemainder T g q) volume 0 T :=
    hg_int.sub ((continuous_klCorrectionPoly T q (endpointJump T g)).intervalIntegrable 0 T)
  simp only [klApprox_def]
  rw [show klRemainder T (fun s ↦ f s + g s) q =
        fun s ↦ klRemainder T f q s + klRemainder T g q s by
      ext s; exact klRemainder_add hf0 hfT hg0 hgT s,
    realFourierPartialSum_add hrf hrg,
    klCorrectionPoly_congr (B := fun k ↦ endpointJump T f k + endpointJump T g k)
      (fun k hk ↦ endpointJump_add (hf0 k hk) (hfT k hk) (hg0 k hk) (hgT k hk)),
    klCorrectionPoly_add]; ring

lemma klApprox_sub {T : ℝ} {f g : ℝ → ℝ} {q : ℕ}
    (hf_int : IntervalIntegrable f volume 0 T) (hg_int : IntervalIntegrable g volume 0 T)
    (hf0 : ∀ k < q, ContDiffAt ℝ k f 0) (hfT : ∀ k < q, ContDiffAt ℝ k f T)
    (hg0 : ∀ k < q, ContDiffAt ℝ k g 0) (hgT : ∀ k < q, ContDiffAt ℝ k g T)
    (N : ℕ) (t : ℝ) :
    klApprox T (fun s ↦ f s - g s) N q t = klApprox T f N q t - klApprox T g N q t := by
  have hrf : IntervalIntegrable (klRemainder T f q) volume 0 T :=
    hf_int.sub ((continuous_klCorrectionPoly T q (endpointJump T f)).intervalIntegrable 0 T)
  have hrg : IntervalIntegrable (klRemainder T g q) volume 0 T :=
    hg_int.sub ((continuous_klCorrectionPoly T q (endpointJump T g)).intervalIntegrable 0 T)
  simp only [klApprox_def]
  rw [show klRemainder T (fun s ↦ f s - g s) q =
        fun s ↦ klRemainder T f q s - klRemainder T g q s by
      ext s; exact klRemainder_sub hf0 hfT hg0 hgT s,
    realFourierPartialSum_sub hrf hrg,
    klCorrectionPoly_congr (B := fun k ↦ endpointJump T f k - endpointJump T g k)
      (fun k hk ↦ endpointJump_sub (hf0 k hk) (hfT k hk) (hg0 k hk) (hgT k hk)),
    klCorrectionPoly_sub]; ring

/-- Smoothness transfer from `f` to `klRemainder T f q`. -/
theorem contDiff_klRemainder {T : ℝ} {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (q : ℕ) : ContDiff ℝ n (klRemainder T f q) :=
  hf.sub ((contDiff_klCorrectionPoly T q (endpointJump T f)).of_le le_top)

/-- Local smoothness transfer from `f` to `klRemainder T f q`. -/
theorem contDiffAt_klRemainder {T : ℝ} {f : ℝ → ℝ} {n : WithTop ℕ∞} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (q : ℕ) : ContDiffAt ℝ n (klRemainder T f q) t :=
  hf.sub ((contDiff_klCorrectionPoly T q (endpointJump T f)).contDiffAt.of_le le_top)

/-- **Endpoint compatibility of the Krylov--Lanczos remainder**: for `T ≠ 0` and `j < q`,
`A_j(F) = 0`. -/
theorem endpointJump_klRemainder {T : ℝ} (hT : T ≠ 0) {f : ℝ → ℝ} {q j : ℕ} (hj : j < q)
    (hf0 : ContDiffAt ℝ j f 0) (hfT : ContDiffAt ℝ j f T) :
    endpointJump T (klRemainder T f q) j = 0 := by
  have hP0 : ContDiffAt ℝ j (klCorrectionPoly T q (endpointJump T f)) 0 :=
    (contDiff_klCorrectionPoly T q (endpointJump T f)).contDiffAt.of_le le_top
  have hPT : ContDiffAt ℝ j (klCorrectionPoly T q (endpointJump T f)) T :=
    (contDiff_klCorrectionPoly T q (endpointJump T f)).contDiffAt.of_le le_top
  change endpointJump T (fun t ↦ f t - klCorrectionPoly T q (endpointJump T f) t) j = 0
  rw [endpointJump_sub hf0 hfT hP0 hPT, endpointJump_klCorrectionPoly hT q (endpointJump T f) j,
    ite_eq_left_iff.mpr fun h ↦ (h hj).elim, sub_self]

/-- Endpoint value matching `F^{(j)}(T) = F^{(j)}(0)` for `j < q` and `T ≠ 0`. -/
theorem iteratedDeriv_klRemainder_endpoint_eq {T : ℝ} (hT : T ≠ 0) {f : ℝ → ℝ} {q j : ℕ}
    (hj : j < q) (hf0 : ContDiffAt ℝ j f 0) (hfT : ContDiffAt ℝ j f T) :
    iteratedDeriv j (klRemainder T f q) T = iteratedDeriv j (klRemainder T f q) 0 := by
  have h := endpointJump_klRemainder hT hj hf0 hfT
  rw [endpointJump_def] at h; linarith

/-- Iterated derivatives of `klRemainder` under differentiability of `iteratedDeriv k f` for
`k < j`. -/
theorem iteratedDeriv_klRemainder_of_differentiable (T : ℝ) {f : ℝ → ℝ} (q : ℕ) {j : ℕ}
    (hf : ∀ k < j, Differentiable ℝ (iteratedDeriv k f)) (t : ℝ) :
    iteratedDeriv j (klRemainder T f q) t =
      iteratedDeriv j f t - iteratedDeriv j (klCorrectionPoly T q (endpointJump T f)) t := by
  induction j generalizing t with
  | zero => simp [klRemainder_def]
  | succ j ih =>
    have hP : ContDiff ℝ ⊤ (klCorrectionPoly T q (endpointJump T f)) :=
      contDiff_klCorrectionPoly T q (endpointJump T f)
    have hfun : iteratedDeriv j (klRemainder T f q) =
        fun s ↦ iteratedDeriv j f s -
          iteratedDeriv j (klCorrectionPoly T q (endpointJump T f)) s :=
      funext (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ, iteratedDeriv_succ]
    exact (((hf j (Nat.lt_succ_self j) t).hasDerivAt).sub
      ((hP.differentiable_iteratedDeriv j (by simp) t).hasDerivAt)).deriv

/-- Endpoint value matching `F^{(j)}(T) = F^{(j)}(0)` for `j < q` and `T ≠ 0` when `f` has
differentiable iterated derivatives of order `< j`. -/
theorem iteratedDeriv_klRemainder_endpoint_eq_of_differentiable {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ} {q j : ℕ} (hj : j < q)
    (hf : ∀ k < j, Differentiable ℝ (iteratedDeriv k f)) :
    iteratedDeriv j (klRemainder T f q) T = iteratedDeriv j (klRemainder T f q) 0 := by
  rw [iteratedDeriv_klRemainder_of_differentiable T q hf T,
    iteratedDeriv_klRemainder_of_differentiable T q hf 0]
  have hP := endpointJump_klCorrectionPoly hT q (endpointJump T f) j
  rw [endpointJump_def, endpointJump_def, ite_eq_left_iff.mpr fun h ↦ (h hj).elim] at hP
  linarith

/-- Unconditional order-`0` endpoint matching `F(T) = F(0)` for `T ≠ 0` and `1 ≤ q`. -/
theorem klRemainder_endpoint_eq {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    klRemainder T f q T = klRemainder T f q 0 := by
  have hq0 : 0 < q := hq
  have hP : klCorrectionPoly T q (endpointJump T f) T -
      klCorrectionPoly T q (endpointJump T f) 0 = f T - f 0 := by
    simpa [endpointJump_zero, hq0] using
      endpointJump_klCorrectionPoly hT q (endpointJump T f) 0
  simp only [klRemainder_def]; linarith

/-- The `0`-th cosine coefficient of `klRemainder T f q` equals that of `f` (`c_0 = a_0`). -/
theorem realFourierCosCoeff_klRemainder_zero {T : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (q : ℕ) :
    realFourierCosCoeff T (klRemainder T f q) 0 = realFourierCosCoeff T f 0 := by
  change realFourierCosCoeff T (fun t ↦ f t - klCorrectionPoly T q (endpointJump T f) t) 0 = _
  rw [realFourierCosCoeff_sub hf
    ((continuous_klCorrectionPoly T q (endpointJump T f)).intervalIntegrable 0 T),
    realFourierCosCoeff_klCorrectionPoly_zero, sub_zero]

/-- Exact cosine Fourier coefficients of `klRemainder T f q` for `1 ≤ n`:
`c_n = a_n - ∑_{k=0}^{q-1} A_k(f) α_{k,n}`. -/
theorem realFourierCosCoeff_klRemainder {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    realFourierCosCoeff T (klRemainder T f q) n =
      realFourierCosCoeff T f n -
        ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n := by
  change realFourierCosCoeff T (fun t ↦ f t - klCorrectionPoly T q (endpointJump T f) t) n = _
  rw [realFourierCosCoeff_sub hf
    ((continuous_klCorrectionPoly T q (endpointJump T f)).intervalIntegrable 0 T),
    realFourierCosCoeff_klCorrectionPoly hT q (endpointJump T f) hn]

/-- Exact sine Fourier coefficients of `klRemainder T f q` for `1 ≤ n`:
`d_n = b_n - ∑_{k=0}^{q-1} A_k(f) β_{k,n}`. -/
theorem realFourierSinCoeff_klRemainder {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    realFourierSinCoeff T (klRemainder T f q) n =
      realFourierSinCoeff T f n -
        ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n := by
  change realFourierSinCoeff T (fun t ↦ f t - klCorrectionPoly T q (endpointJump T f) t) n = _
  rw [realFourierSinCoeff_sub hf
    ((continuous_klCorrectionPoly T q (endpointJump T f)).intervalIntegrable 0 T),
    realFourierSinCoeff_klCorrectionPoly hT q (endpointJump T f) hn]

/-! ### 2. Convergence Rates of Krylov--Lanczos Approximation -/

private lemma klRemainder_regularity {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (∀ k ≤ q, ∀ t ∈ Icc 0 T,
      HasDerivAt (iteratedDeriv k (klRemainder T f q))
        (iteratedDeriv (k + 1) (klRemainder T f q) t) t) ∧
    ContinuousOn (iteratedDeriv (q + 1) (klRemainder T f q)) (Icc 0 T) ∧
    (∀ j < q, iteratedDeriv j (klRemainder T f q) 0 = iteratedDeriv j (klRemainder T f q) T) := by
  set P : ℝ → ℝ := klCorrectionPoly T q (endpointJump T f)
  have hP : ContDiff ℝ ⊤ P := contDiff_klCorrectionPoly T q (endpointJump T f)
  have hdiff_F : ∀ k < q, Differentiable ℝ (iteratedDeriv k (klRemainder T f q)) := fun k hk ↦ by
    have heq : iteratedDeriv k (klRemainder T f q) =
        fun s ↦ iteratedDeriv k f s - iteratedDeriv k P s :=
      funext (iteratedDeriv_klRemainder_of_differentiable T q (fun i hi ↦ hf i (hi.trans hk)))
    rw [heq]
    exact (hf k hk).sub (hP.differentiable_iteratedDeriv k (by simp))
  have hfun_q : iteratedDeriv q (klRemainder T f q) =
      fun s ↦ iteratedDeriv q f s - iteratedDeriv q P s :=
    funext (iteratedDeriv_klRemainder_of_differentiable T q hf)
  have hd_q (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (iteratedDeriv q (klRemainder T f q))
        (iteratedDeriv (q + 1) f t - iteratedDeriv (q + 1) P t) t := by
    rw [hfun_q]
    exact (hderiv t ht).sub (by
      simpa [iteratedDeriv_succ] using (hP.differentiable_iteratedDeriv q (by simp) t).hasDerivAt)
  have hderiv_F : ∀ k ≤ q, ∀ t ∈ Icc 0 T,
      HasDerivAt (iteratedDeriv k (klRemainder T f q))
        (iteratedDeriv (k + 1) (klRemainder T f q) t) t := fun k hk t ht ↦ by
    rcases lt_or_eq_of_le hk with hlt | rfl
    · simpa [iteratedDeriv_succ] using (hdiff_F k hlt t).hasDerivAt
    · have h := hd_q t ht
      rwa [← h.deriv, ← iteratedDeriv_succ] at h
  have hcont_F : ContinuousOn (iteratedDeriv (q + 1) (klRemainder T f q)) (Icc 0 T) := by
    have heq : EqOn (iteratedDeriv (q + 1) (klRemainder T f q))
        (fun t ↦ iteratedDeriv (q + 1) f t - iteratedDeriv (q + 1) P t) (Icc 0 T) :=
      fun t ht ↦ by rw [iteratedDeriv_succ, (hd_q t ht).deriv]
    exact (hcont.sub (hP.continuous_iteratedDeriv (q + 1) le_top).continuousOn).congr heq
  have hcomp_F : ∀ j < q,
      iteratedDeriv j (klRemainder T f q) 0 = iteratedDeriv j (klRemainder T f q) T :=
    fun j hj ↦ (iteratedDeriv_klRemainder_endpoint_eq_of_differentiable hT.ne' hj
      fun k hk ↦ hf k (hk.trans hj)).symm
  exact ⟨hderiv_F, hcont_F, hcomp_F⟩

private lemma regularity_of_contDiff {T : ℝ} {f : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) :
    (∀ k < q, Differentiable ℝ (iteratedDeriv k f)) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t) ∧
    ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T) :=
  ⟨fun k hk ↦ hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_of_lt hk),
   fun t _ ↦ by
     simpa [iteratedDeriv_succ] using
       (hf.differentiable_iteratedDeriv q (by exact_mod_cast Nat.lt_succ_self q) t).hasDerivAt,
   (hf.continuous_iteratedDeriv (q + 1) le_rfl).continuousOn⟩

/-- **`L^2` error rate for Krylov--Lanczos approximation**: for `0 < T`, all `q : ℕ`, and `f` with
differentiable iterated derivatives of order `< q` and continuous `(q + 1)`-th derivative on
`[0, T]`, `‖f - I_{N,q}^{KL}‖_{L^2[0,T]} ≤ C / N^{q + 1/2}` for all `N ≥ 1`. -/
theorem l2_error_klApprox_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (∫ t in (0 : ℝ)..T, (f t - klApprox T f N q t) ^ 2) ≤
        C / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨hd, hc, hcomp⟩ := klRemainder_regularity hT hf hderiv hcont
  simpa only [klApprox_sub_eq_remainder_sub] using
    l2_error_realFourierPartialSum_le_of_compatible hT hd hc hcomp

/-- Big-O `L^2` error rate for Krylov--Lanczos approximation (valid for all `q : ℕ`). -/
theorem isBigO_l2_error_klApprox {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun N : ℕ ↦ Real.sqrt (∫ t in (0 : ℝ)..T, (f t - klApprox T f N q t) ^ 2))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨hd, hc, hcomp⟩ := klRemainder_regularity hT hf hderiv hcont
  simpa only [klApprox_sub_eq_remainder_sub] using
    isBigO_l2_error_realFourierPartialSum_of_compatible hT hd hc hcomp

/-- **`L^∞` error rate for Krylov--Lanczos approximation**: for `0 < T`, `1 ≤ q`, and `f` with
differentiable iterated derivatives of order `< q` and continuous `(q + 1)`-th derivative on
`[0, T]`, `sup_{t ∈ [0, T]} |f(t) - I_{N,q}^{KL}(t)| ≤ C / N^q` for all `N ≥ 1`. -/
theorem sup_error_klApprox_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T,
      |f t - klApprox T f N q t| ≤ C / (N : ℝ) ^ q := by
  obtain ⟨hd, hc, hcomp⟩ := klRemainder_regularity hT hf hderiv hcont
  simpa only [klApprox_sub_eq_remainder_sub] using
    sup_error_realFourierPartialSum_le_of_compatible hT hq hd hc hcomp

/-- Big-O `L^∞` error rate for Krylov--Lanczos approximation (`1 ≤ q`). -/
theorem isBigO_sup_error_klApprox {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun N : ℕ ↦ sSup ((fun t ↦ |f t - klApprox T f N q t|) '' Icc 0 T))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ q := by
  obtain ⟨hd, hc, hcomp⟩ := klRemainder_regularity hT hf hderiv hcont
  simpa only [klApprox_sub_eq_remainder_sub] using
    isBigO_sup_error_realFourierPartialSum_of_compatible hT hq hd hc hcomp

/-- `L^2` error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)` function. -/
theorem l2_error_klApprox_le_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (∫ t in (0 : ℝ)..T, (f t - klApprox T f N q t) ^ 2) ≤
        C / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact l2_error_klApprox_le hT hfd hd hc

/-- Big-O `L^2` error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)` function. -/
theorem isBigO_l2_error_klApprox_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) :
    (fun N : ℕ ↦ Real.sqrt (∫ t in (0 : ℝ)..T, (f t - klApprox T f N q t) ^ 2))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact isBigO_l2_error_klApprox hT hfd hd hc

/-- `L^∞` error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)` function
(`1 ≤ q`). -/
theorem sup_error_klApprox_le_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T,
      |f t - klApprox T f N q t| ≤ C / (N : ℝ) ^ q := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact sup_error_klApprox_le hT hq hfd hd hc

/-- Big-O `L^∞` error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)` function
(`1 ≤ q`). -/
theorem isBigO_sup_error_klApprox_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1) f) :
    (fun N : ℕ ↦ sSup ((fun t ↦ |f t - klApprox T f N q t|) '' Icc 0 T))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ q := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact isBigO_sup_error_klApprox hT hq hfd hd hc

/-! ### 3. Differentiation of Krylov--Lanczos Approximation and Derivative Rates -/

/-- **Commutation of differentiation and Fourier truncation on the KL remainder**: for `0 < T`,
`1 ≤ q`, and `f` with an integrable derivative on `[0, T]`, `(S_N[F])' = S_N[F']`. -/
theorem deriv_realFourierPartialSum_klRemainder {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t)
    (hf' : IntervalIntegrable (deriv f) volume 0 T) (N : ℕ) (t : ℝ) :
    deriv (realFourierPartialSum T (klRemainder T f q) N) t =
      realFourierPartialSum T (deriv (klRemainder T f q)) N t := by
  set P : ℝ → ℝ := klCorrectionPoly T q (endpointJump T f)
  have hP : ContDiff ℝ ⊤ P := contDiff_klCorrectionPoly T q (endpointJump T f)
  have hF_deriv (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (klRemainder T f q) (deriv f s - deriv P s) s :=
    (hf s hs).sub (hP.differentiable (by simp) s).hasDerivAt
  have hF_deriv' (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (klRemainder T f q) (deriv (klRemainder T f q) s) s := by
    have h := hF_deriv s hs; rwa [← h.deriv] at h
  have hF'_int : IntervalIntegrable (deriv (klRemainder T f q)) volume 0 T := by
    refine (hf'.sub ((hP.continuous_deriv (by simp)).intervalIntegrable 0 T)).congr fun s hs ↦ ?_
    rw [uIoc_of_le hT.le] at hs
    exact ((hF_deriv s (Ioc_subset_Icc_self hs)).deriv).symm
  exact deriv_realFourierPartialSum_eq_of_endpoint_eq hT hF_deriv' hF'_int
    (klRemainder_endpoint_eq hT.ne' f hq) N t

/-- Exact derivative of the Krylov--Lanczos approximant `klApprox T f N q` for `T ≠ 0` and
`1 ≤ q`. -/
theorem hasDerivAt_klApprox {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) (N : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (t : ℝ) :
    HasDerivAt (klApprox T f N q)
      (deriv (realFourierPartialSum T (klRemainder T f q) N) t +
        endpointJump T f 0 / T +
        ∑ k ∈ Finset.Ico 1 q, endpointJump T f k * bernoulliCorr T (k - 1) t) t := by
  have hS := hasDerivAt_realFourierPartialSum T (klRemainder T f q) N t
  rw [← hS.deriv] at hS
  exact (hS.fun_add (hasDerivAt_klCorrectionPoly hT hq (endpointJump T f) t)).congr_deriv (by ring)

/-- Formula for `deriv (klApprox T f N q) t` when `T ≠ 0` and `1 ≤ q`. -/
theorem deriv_klApprox {T : ℝ} (hT : T ≠ 0) (f : ℝ → ℝ) (N : ℕ) {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    deriv (klApprox T f N q) t =
      deriv (realFourierPartialSum T (klRemainder T f q) N) t +
        endpointJump T f 0 / T +
        ∑ k ∈ Finset.Ico 1 q, endpointJump T f k * bernoulliCorr T (k - 1) t :=
  (hasDerivAt_klApprox hT f N hq t).deriv

/-- Pointwise derivative error identity `f'(t) - (I_{N,q}^{KL})'(t) = F'(t) - (S_N[F])'(t)`. -/
theorem deriv_sub_deriv_klApprox_eq {T : ℝ} (hT : T ≠ 0) {f : ℝ → ℝ} {t : ℝ}
    (hft : HasDerivAt f (deriv f t) t) (N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    deriv f t - deriv (klApprox T f N q) t =
      deriv (klRemainder T f q) t - deriv (realFourierPartialSum T (klRemainder T f q) N) t := by
  have hP := hasDerivAt_klCorrectionPoly hT hq (endpointJump T f) t
  have hF : deriv (klRemainder T f q) t =
      deriv f t - (endpointJump T f 0 / T +
        ∑ k ∈ Finset.Ico 1 q, endpointJump T f k * bernoulliCorr T (k - 1) t) :=
    (hft.sub hP).deriv
  rw [deriv_klApprox hT f N hq t, hF]; ring

/-- **Derivative error identity**: for `0 < T`, `1 ≤ q`, and `f` with an integrable derivative on
`[0, T]`, `f'(t) - (I_{N,q}^{KL})'(t) = F'(t) - S_N[F'](t)` at every `t ∈ [0, T]`. -/
theorem deriv_sub_deriv_klApprox_eq_remainder_sub {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t)
    (hf' : IntervalIntegrable (deriv f) volume 0 T) (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv f t - deriv (klApprox T f N q) t =
      deriv (klRemainder T f q) t - realFourierPartialSum T (deriv (klRemainder T f q)) N t := by
  rw [deriv_sub_deriv_klApprox_eq hT.ne' (hf t ht) N hq,
    deriv_realFourierPartialSum_klRemainder hT hq hf hf' N t]

/-- **Derivative endpoint compatibility**: for `T ≠ 0` and `j + 1 < q`,
`(F')^{(j)}(T) = (F')^{(j)}(0)`. -/
theorem iteratedDeriv_deriv_klRemainder_endpoint_eq {T : ℝ} (hT : T ≠ 0) {f : ℝ → ℝ}
    {q j : ℕ} (hj : j + 1 < q)
    (hf0 : ContDiffAt ℝ (j + 1) f 0) (hfT : ContDiffAt ℝ (j + 1) f T) :
    iteratedDeriv j (deriv (klRemainder T f q)) T =
      iteratedDeriv j (deriv (klRemainder T f q)) 0 := by
  rw [← iteratedDeriv_succ']
  exact iteratedDeriv_klRemainder_endpoint_eq hT hj hf0 hfT

/-- Derivative endpoint compatibility `(F')^{(j)}(T) = (F')^{(j)}(0)` for `j + 1 < q` under
differentiability of `iteratedDeriv k f` for `k ≤ j`. -/
theorem iteratedDeriv_deriv_klRemainder_endpoint_eq_of_differentiable {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ} {q j : ℕ} (hj : j + 1 < q)
    (hf : ∀ k < j + 1, Differentiable ℝ (iteratedDeriv k f)) :
    iteratedDeriv j (deriv (klRemainder T f q)) T =
      iteratedDeriv j (deriv (klRemainder T f q)) 0 := by
  rw [← iteratedDeriv_succ']
  exact iteratedDeriv_klRemainder_endpoint_eq_of_differentiable hT hj hf

private lemma deriv_klRemainder_regularity {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (∀ k ≤ q - 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (iteratedDeriv k (deriv (klRemainder T f q)))
        (iteratedDeriv (k + 1) (deriv (klRemainder T f q)) t) t) ∧
    ContinuousOn (iteratedDeriv (q - 1 + 1) (deriv (klRemainder T f q))) (Icc 0 T) ∧
    (∀ j < q - 1,
      iteratedDeriv j (deriv (klRemainder T f q)) 0 =
        iteratedDeriv j (deriv (klRemainder T f q)) T) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t) ∧
    IntervalIntegrable (deriv f) volume 0 T := by
  obtain ⟨hd, hc, hcomp⟩ := klRemainder_regularity hT hf hderiv hcont
  have hd_g : ∀ k ≤ q - 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (iteratedDeriv k (deriv (klRemainder T f q)))
        (iteratedDeriv (k + 1) (deriv (klRemainder T f q)) t) t := fun k hk t ht ↦ by
    simpa only [iteratedDeriv_succ'] using hd (k + 1) (by omega) t ht
  have hc_g : ContinuousOn (iteratedDeriv (q - 1 + 1) (deriv (klRemainder T f q))) (Icc 0 T) := by
    have hq1 : q - 1 + 1 + 1 = q + 1 := by omega
    simpa only [← iteratedDeriv_succ', hq1] using hc
  have hcomp_g : ∀ j < q - 1,
      iteratedDeriv j (deriv (klRemainder T f q)) 0 =
        iteratedDeriv j (deriv (klRemainder T f q)) T := fun j hj ↦ by
    simpa only [← iteratedDeriv_succ'] using hcomp (j + 1) (by omega)
  have hf_d : ∀ t ∈ Icc 0 T, HasDerivAt f (deriv f t) t := fun t _ ↦ by
    simpa [iteratedDeriv_zero] using (hf 0 hq t).hasDerivAt
  have hf'_cont : ContinuousOn (deriv f) (Icc 0 T) := fun t ht ↦ by
    rcases lt_or_eq_of_le hq with hgt | rfl
    · simpa [iteratedDeriv_one] using (hf 1 hgt).continuous.continuousWithinAt
    · simpa [iteratedDeriv_one] using (hderiv t ht).continuousAt.continuousWithinAt
  exact ⟨hd_g, hc_g, hcomp_g, hf_d, hf'_cont.intervalIntegrable_of_Icc hT.le⟩

/-- **`L^2` derivative error rate for Krylov--Lanczos approximation**: for `0 < T`, `1 ≤ q`, and
`f` with differentiable iterated derivatives of order `< q` and continuous `(q + 1)`-th derivative
on `[0, T]`, `‖f' - (I_{N,q}^{KL})'‖_{L^2[0,T]} ≤ C / N^{q - 1/2}` for all `N ≥ 1`. -/
theorem l2_error_deriv_klApprox_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (∫ t in (0 : ℝ)..T, (deriv f t - deriv (klApprox T f N q) t) ^ 2) ≤
        C / (N : ℝ) ^ ((q : ℝ) - 1 / 2) := by
  obtain ⟨hd, hc, hcomp, hfd, hf'⟩ := deriv_klRemainder_regularity hT hq hf hderiv hcont
  obtain ⟨C, hC0, hC⟩ := l2_error_realFourierPartialSum_le_of_compatible hT hd hc hcomp
  refine ⟨C, hC0, fun N hN ↦ ?_⟩
  have hint_eq : ∫ t in (0 : ℝ)..T, (deriv f t - deriv (klApprox T f N q) t) ^ 2 =
      ∫ t in (0 : ℝ)..T,
        (deriv (klRemainder T f q) t -
          realFourierPartialSum T (deriv (klRemainder T f q)) N t) ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht
      rw [deriv_sub_deriv_klApprox_eq_remainder_sub hT hq hfd hf' N ht]
  have hexp : ((q - 1 : ℕ) : ℝ) + 1 / 2 = (q : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hq, Nat.cast_one]; ring
  rw [hint_eq, ← hexp]; exact hC N hN

/-- Big-O `L^2` derivative error rate for Krylov--Lanczos approximation (`1 ≤ q`). -/
theorem isBigO_l2_error_deriv_klApprox {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun N : ℕ ↦
        Real.sqrt (∫ t in (0 : ℝ)..T, (deriv f t - deriv (klApprox T f N q) t) ^ 2))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ ((q : ℝ) - 1 / 2) := by
  obtain ⟨C, _, hC⟩ := l2_error_deriv_klApprox_le hT hq hf hderiv hcont
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg N) _)), mul_one_div]
  exact hC N hN

/-- **`L^∞` derivative error rate for Krylov--Lanczos approximation**: for `0 < T`, `2 ≤ q`, and
`f` with differentiable iterated derivatives of order `< q` and continuous `(q + 1)`-th derivative
on `[0, T]`, `sup_{t ∈ [0, T]} |f'(t) - (I_{N,q}^{KL})'(t)| ≤ C / N^{q - 1}` for all `N ≥ 1`. -/
theorem sup_error_deriv_klApprox_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T,
      |deriv f t - deriv (klApprox T f N q) t| ≤ C / (N : ℝ) ^ (q - 1) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨hd, hc, hcomp, hfd, hf'⟩ := deriv_klRemainder_regularity hT hq1 hf hderiv hcont
  obtain ⟨C, hC0, hC⟩ :=
    sup_error_realFourierPartialSum_le_of_compatible hT (by omega : 1 ≤ q - 1) hd hc hcomp
  refine ⟨C, hC0, fun N hN t ht ↦ ?_⟩
  rw [deriv_sub_deriv_klApprox_eq_remainder_sub hT hq1 hfd hf' N ht]
  exact hC N hN t ht

/-- Big-O `L^∞` derivative error rate for Krylov--Lanczos approximation (`2 ≤ q`). -/
theorem isBigO_sup_error_deriv_klApprox {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hf : ∀ k < q, Differentiable ℝ (iteratedDeriv k f))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun N : ℕ ↦ sSup ((fun t ↦ |deriv f t - deriv (klApprox T f N q) t|) '' Icc 0 T))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (q - 1) := by
  obtain ⟨C, _, hC⟩ := sup_error_deriv_klApprox_le hT hq hf hderiv hcont
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hbd : BddAbove ((fun t ↦ |deriv f t - deriv (klApprox T f N q) t|) '' Icc 0 T) :=
    ⟨C / (N : ℝ) ^ (q - 1), by rintro _ ⟨t, ht, rfl⟩; exact hC N hN t ht⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (le_csSup_of_le hbd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩ (abs_nonneg _)),
    abs_of_nonneg (by positivity), mul_one_div]
  exact csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hC N hN t ht)

/-- `L^2` derivative error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)`
function (`1 ≤ q`). -/
theorem l2_error_deriv_klApprox_le_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (∫ t in (0 : ℝ)..T, (deriv f t - deriv (klApprox T f N q) t) ^ 2) ≤
        C / (N : ℝ) ^ ((q : ℝ) - 1 / 2) := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact l2_error_deriv_klApprox_le hT hq hfd hd hc

/-- Big-O `L^2` derivative error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)`
function (`1 ≤ q`). -/
theorem isBigO_l2_error_deriv_klApprox_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1) f) :
    (fun N : ℕ ↦
        Real.sqrt (∫ t in (0 : ℝ)..T, (deriv f t - deriv (klApprox T f N q) t) ^ 2))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ ((q : ℝ) - 1 / 2) := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact isBigO_l2_error_deriv_klApprox hT hq hfd hd hc

/-- `L^∞` derivative error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)`
function (`2 ≤ q`). -/
theorem sup_error_deriv_klApprox_le_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 2 ≤ q) (hf : ContDiff ℝ (q + 1) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T,
      |deriv f t - deriv (klApprox T f N q) t| ≤ C / (N : ℝ) ^ (q - 1) := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact sup_error_deriv_klApprox_le hT hq hfd hd hc

/-- Big-O `L^∞` derivative error rate for Krylov--Lanczos approximation of a `ContDiff ℝ (q + 1)`
function (`2 ≤ q`). -/
theorem isBigO_sup_error_deriv_klApprox_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 2 ≤ q) (hf : ContDiff ℝ (q + 1) f) :
    (fun N : ℕ ↦ sSup ((fun t ↦ |deriv f t - deriv (klApprox T f N q) t|) '' Icc 0 T))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (q - 1) := by
  obtain ⟨hfd, hd, hc⟩ := regularity_of_contDiff (T := T) hf
  exact isBigO_sup_error_deriv_klApprox hT hq hfd hd hc

/-! ### 4. Exactness on the Bernoulli Basis and Non-Periodic Witnesses -/

/-- The Krylov--Lanczos correction polynomial reproduces `bernoulliCorr T k` identically for
`k < q` and `T ≠ 0`. -/
theorem klCorrectionPoly_endpointJump_bernoulliCorr {T : ℝ} (hT : T ≠ 0) {k q : ℕ} (hk : k < q)
    (t : ℝ) :
    klCorrectionPoly T q (endpointJump T (bernoulliCorr T k)) t = bernoulliCorr T k t := by
  rw [klCorrectionPoly_def]
  have hterm (j : ℕ) :
      endpointJump T (bernoulliCorr T k) j * bernoulliCorr T j t =
        if k = j then bernoulliCorr T j t else 0 := by
    rw [endpointJump_bernoulliCorr hT j k]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr hk)).elim]

/-- The Krylov--Lanczos remainder of `bernoulliCorr T k` vanishes identically for `k < q` and
`T ≠ 0`. -/
theorem klRemainder_bernoulliCorr_eq_zero {T : ℝ} (hT : T ≠ 0) {k q : ℕ} (hk : k < q) (t : ℝ) :
    klRemainder T (bernoulliCorr T k) q t = 0 := by
  rw [klRemainder_def, klCorrectionPoly_endpointJump_bernoulliCorr hT hk t, sub_self]

/-- **Exactness on the Bernoulli correction basis**: for `T ≠ 0`, `k < q`, and every `N : ℕ`
(including `N = 0`), `klApprox T (bernoulliCorr T k) N q t = bernoulliCorr T k t`. -/
theorem klApprox_bernoulliCorr_eq {T : ℝ} (hT : T ≠ 0) {k q : ℕ} (hk : k < q) (N : ℕ) (t : ℝ) :
    klApprox T (bernoulliCorr T k) N q t = bernoulliCorr T k t := by
  rw [klApprox_def,
    show klRemainder T (bernoulliCorr T k) q = 0 from
      funext (klRemainder_bernoulliCorr_eq_zero hT hk),
    realFourierPartialSum_zero_fun, zero_add,
    klCorrectionPoly_endpointJump_bernoulliCorr hT hk t]

/-- In contrast with `klApprox_bernoulliCorr_eq`, the uncorrected Fourier partial sums of
`bernoulliCorr T 0` fail to converge uniformly on `[0, T]` for `0 < T`. -/
theorem not_tendstoUniformlyOn_realFourierPartialSum_bernoulliCorr_zero {T : ℝ} (hT : 0 < T) :
    ¬ TendstoUniformlyOn (realFourierPartialSum T (bernoulliCorr T 0))
      (bernoulliCorr T 0) atTop (Icc 0 T) := by
  refine not_tendstoUniformlyOn_realFourierPartialSum_of_endpoint_ne hT ?_
  rw [bernoulliCorr_zero, bernoulliCorr_zero, div_self hT.ne', zero_div]
  norm_num

private lemma iteratedDeriv_real_exp (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

/-- Every derivative endpoint jump of `Real.exp` on `[0, T]` equals `Real.exp T - 1`. -/
theorem endpointJump_exp (T : ℝ) (k : ℕ) : endpointJump T Real.exp k = Real.exp T - 1 := by
  rw [endpointJump_def, iteratedDeriv_real_exp, Real.exp_zero]

/-- For `T ≠ 0`, all derivative endpoint jumps of `Real.exp` on `[0, T]` are nonzero. -/
theorem endpointJump_exp_ne_zero {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    endpointJump T Real.exp k ≠ 0 := by
  rw [endpointJump_exp, sub_ne_zero]
  intro h
  exact hT (Real.exp_injective (by simpa [Real.exp_zero] using h))

/-- Non-periodic smooth witness: although `Real.exp` has nonzero endpoint jumps at every order for
`T ≠ 0`, its order-`q` Krylov--Lanczos remainder has vanishing endpoint jumps for all `j < q`. -/
theorem endpointJump_klRemainder_exp {T : ℝ} (hT : T ≠ 0) {q j : ℕ} (hj : j < q) :
    endpointJump T (klRemainder T Real.exp q) j = 0 :=
  endpointJump_klRemainder hT hj (Real.contDiff_exp.contDiffAt.of_le le_top)
    (Real.contDiff_exp.contDiffAt.of_le le_top)

end FourierSeries

end
end
