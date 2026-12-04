module

public import PaperLib.NumericalAnalysis.Interpolation.Prony.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Exponential Sums, Prony Moment Uniqueness, and Sub-Nyquist Delay Disambiguation

Complex exponential sums $g(t) = \sum_{k=0}^{K-1} c_k e^{i \omega_k t}$, uniform and delayed
sampling sequences $g(nT + \tau)$, backward-difference Prony moment representations, field-general
Vandermonde–Prony moment uniqueness, Hermitian conjugate frequency symmetry of real-valued
exponential sums, and sub-Nyquist two-channel delay phase disambiguation.

## Main definitions

* `PaperLib.UnlimitedSampling.expSum`: finite complex exponential sum
  $\sum_{k=0}^{K-1} c_k e^{i \omega_k t}$ with amplitudes `c : Fin K → ℂ` and real angular
  frequencies `ω : Fin K → ℝ`.
* `PaperLib.UnlimitedSampling.expSumSample`: uniformly spaced and delayed sample sequence
  $n \mapsto g(nT + \tau)$.

## Main results

* `PaperLib.UnlimitedSampling.expSumSample_eq_pronyMoment` and
  `PaperLib.UnlimitedSampling.expSumSample_sub_succ`: Prony moment representations of delayed
  samples and forward differences.
* `PaperLib.UnlimitedSampling.eq_zero_of_pronyMoment_eq_zero_of_lt`,
  `PaperLib.UnlimitedSampling.pronyMoment_eq_forall_of_lt_add`, and
  `PaperLib.UnlimitedSampling.exists_perm_of_pronyMoment_eq`: field-general Vandermonde–Prony
  moment vanishing, continuation, and parameter uniqueness up to permutation.
* `PaperLib.UnlimitedSampling.eq_zero_of_expSum_eq_zero`,
  `PaperLib.UnlimitedSampling.linearIndependent_exp_mul`, and
  `PaperLib.UnlimitedSampling.exists_neg_freq_of_expSum_real`: linear independence of distinct
  complex exponentials and Hermitian conjugate frequency symmetry of real-valued exponential sums.
* `PaperLib.UnlimitedSampling.eq_of_exp_mul_eq_of_abs_mul_le`,
  `PaperLib.UnlimitedSampling.expSum_eq_of_two_channel_samples`, and
  `PaperLib.UnlimitedSampling.exists_expSum_aliasing_ambiguity`: sub-Nyquist two-channel delay
  phase disambiguation, two-channel exponential-sum uniqueness, and delay-Nyquist aliasing
  sharpness.

## References

* A. Bhandari, F. Krahmer, and T. Poskitt, *Unlimited Sampling From Theory to Practice:
  Fourier-Prony Recovery and Prototype ADC*, IEEE Trans. Signal Process. **69** (2021),
  doi:10.1109/tsp.2021.3113497.
* A. Bhandari, F. Krahmer, and R. Raskar, *On Unlimited Sampling and Reconstruction*,
  IEEE Trans. Signal Process. **68** (2020), doi:10.1109/tsp.2020.3041955.
* G. H. Golub and G. Meurant, *Matrices, Moments and Quadrature with Applications*,
  Princeton University Press, 2010, doi:10.1515/9781400833887.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, doi:10.56021/9781421407944.
-/

open scoped Matrix Polynomial

namespace PaperLib.UnlimitedSampling

open PaperLib.NumericalAnalysis

/-! ### 1. Exponential sums and uniform/delayed sampling sequences -/

section ExponentialSumDefs

public section

/-- Finite complex exponential sum
`expSum c ω t = ∑ k, c k * Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ))`
with complex amplitudes `c : Fin K → ℂ` and real angular frequencies `ω : Fin K → ℝ`. -/
noncomputable def expSum {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ) (t : ℝ) : ℂ :=
  ∑ k, c k * Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ))

/-- Definitional unfolding of `PaperLib.UnlimitedSampling.expSum`. -/
theorem expSum_def {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ) (t : ℝ) :
    expSum c ω t = ∑ k, c k * Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ)) := by
  rfl

/-- When there are zero modes (`K = 0`), `expSum` vanishes identically. -/
@[simp, grind =] theorem expSum_zero_modes (c : Fin 0 → ℂ) (ω : Fin 0 → ℝ) (t : ℝ) :
    expSum c ω t = 0 := by
  simp [expSum]

/-- When all complex amplitudes vanish, `expSum` vanishes identically. -/
@[simp, grind =] theorem expSum_zero_weights {K : ℕ} (ω : Fin K → ℝ) (t : ℝ) :
    expSum (0 : Fin K → ℂ) ω t = 0 := by
  simp [expSum]

/-- Evaluating `expSum` at `t = 0` yields the sum of the complex amplitudes `∑ k, c k`. -/
@[simp, grind =] theorem expSum_zero_time {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ) :
    expSum c ω 0 = ∑ k, c k := by
  simp [expSum]

/-- Additivity of `expSum` in the amplitude vector `c`. -/
theorem expSum_add_weights {K : ℕ} (c₁ c₂ : Fin K → ℂ) (ω : Fin K → ℝ) (t : ℝ) :
    expSum (c₁ + c₂) ω t = expSum c₁ ω t + expSum c₂ ω t := by
  simp [expSum, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `expSum` in the amplitude vector `c`. -/
theorem expSum_smul_weights {K : ℕ} (a : ℂ) (c : Fin K → ℂ) (ω : Fin K → ℝ) (t : ℝ) :
    expSum (a • c) ω t = a * expSum c ω t := by
  simp [expSum, mul_assoc, Finset.mul_sum]

/-- Permutation invariance of `expSum` under reindexing modes by `e : Fin K ≃ Fin K`. -/
theorem expSum_reindex {K : ℕ} (e : Fin K ≃ Fin K) (c : Fin K → ℂ) (ω : Fin K → ℝ) (t : ℝ) :
    expSum (c ∘ e) (ω ∘ e) t = expSum c ω t :=
  Equiv.sum_comp e fun k ↦ c k * Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ))

/-- Complex conjugation negates the angular frequencies and conjugates the amplitudes of
`expSum`. -/
theorem starRingEnd_expSum {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ) (t : ℝ) :
    starRingEnd ℂ (expSum c ω t) = expSum (fun k ↦ starRingEnd ℂ (c k)) (-ω) t := by
  rw [expSum_def, expSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  simp [mul_comm]

/-- Unit-circle representation `(Circle.exp (ω * t) : ℂ)` of the complex exponential factor
`Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))`. -/
theorem coe_circleExp_mul (ω t : ℝ) :
    (Circle.exp (ω * t) : ℂ) = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Uniformly spaced sample sequence `expSumSample c ω T τ n = expSum c ω ((n : ℝ) * T + τ)`
with sampling interval `T` and channel delay `τ`. -/
noncomputable def expSumSample {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ) (T τ : ℝ) (n : ℕ) : ℂ :=
  expSum c ω ((n : ℝ) * T + τ)

/-- Definitional unfolding of `PaperLib.UnlimitedSampling.expSumSample`. -/
theorem expSumSample_def {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ) (T τ : ℝ) :
    expSumSample c ω T τ = fun n : ℕ ↦ expSum c ω ((n : ℝ) * T + τ) := by
  rfl

/-- Evaluation formula for `PaperLib.UnlimitedSampling.expSumSample`. -/
theorem expSumSample_apply {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ)
    (T τ : ℝ) (n : ℕ) :
    expSumSample c ω T τ n = expSum c ω ((n : ℝ) * T + τ) := by
  rfl

/-- Expresses `expSumSample c ω T τ n` as the `n`-th Prony moment with unit-circle nodes
`k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ))` and delayed weights
`k ↦ c k * Complex.exp (Complex.I * (ω k : ℂ) * (τ : ℂ))`. -/
theorem expSumSample_eq_pronyMoment {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ)
    (T τ : ℝ) (n : ℕ) :
    expSumSample c ω T τ n =
      pronyMoment (fun k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)))
        (fun k ↦ c k * Complex.exp (Complex.I * (ω k : ℂ) * (τ : ℂ))) n := by
  rw [expSumSample_apply, expSum_def, pronyMoment_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp :
      Complex.exp (Complex.I * (ω k : ℂ) * (((n : ℝ) * T + τ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω k : ℂ) * (τ : ℂ)) *
          Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)) ^ n := by
    have hlin :
        Complex.I * (ω k : ℂ) * (((n : ℝ) * T + τ : ℝ) : ℂ) =
          Complex.I * (ω k : ℂ) * (τ : ℂ) + (n : ℕ) * (Complex.I * (ω k : ℂ) * (T : ℂ)) := by
      push_cast
      ring
    rw [hlin, Complex.exp_add, Complex.exp_nat_mul]
  rw [hexp]
  ring

/-- Forward difference `expSumSample c ω T τ (n + 1) - expSumSample c ω T τ n` written as a
`pronyMoment` with factor `(Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)) - 1)`. -/
theorem expSumSample_sub_succ {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ)
    (T τ : ℝ) (n : ℕ) :
    expSumSample c ω T τ (n + 1) - expSumSample c ω T τ n =
      pronyMoment (fun k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)))
        (fun k ↦ c k * (Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)) - 1) *
          Complex.exp (Complex.I * (ω k : ℂ) * (τ : ℂ))) n := by
  rw [expSumSample_eq_pronyMoment, expSumSample_eq_pronyMoment, pronyMoment_def, pronyMoment_def,
    pronyMoment_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end

private lemma expSum_nat_mul_eq_pronyMoment {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ)
    (T : ℝ) (n : ℕ) :
    expSum c ω ((n : ℝ) * T) =
      pronyMoment (fun k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ))) c n := by
  simpa only [expSumSample_apply, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] using expSumSample_eq_pronyMoment c ω T 0 n

private lemma expSum_nat_mul_sub_succ_eq_pronyMoment {K : ℕ} (c : Fin K → ℂ) (ω : Fin K → ℝ)
    (T : ℝ) (n : ℕ) :
    expSum c ω ((n + 1 : ℕ) * T) - expSum c ω (n * T) =
      pronyMoment (fun k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)))
        (fun k ↦ c k * (Complex.exp (Complex.I * (ω k : ℂ) * (T : ℂ)) - 1)) n := by
  simpa only [expSumSample_apply, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] using expSumSample_sub_succ c ω T 0 n

end ExponentialSumDefs

/-! ### 2. Field-general Prony and Vandermonde uniqueness theorems -/

section PronyUniqueness

private lemma natDegree_pronyPoly_eq {F : Type*} [Field F] {M : ℕ} (z : Fin M → F) :
    (pronyPoly z).natDegree = M := by
  have hdeg := degree_pronyPoly z
  rw [Polynomial.degree_eq_natDegree (monic_pronyPoly z).ne_zero] at hdeg
  exact Nat.cast_injective hdeg

private lemma sum_poly_coeff_mul_pronyMoment_eq_zero {F : Type*} [Field F] {M N : ℕ}
    (z c : Fin M → F) (P : F[X]) (hdeg : P.natDegree ≤ N)
    (hroot : ∀ j : Fin M, P.eval (z j) = 0) (m : ℕ) :
    ∑ k ∈ Finset.range (N + 1), P.coeff k * pronyMoment z c (k + m) = 0 := by
  simp_rw [pronyMoment_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have heval :
      ∑ k ∈ Finset.range (N + 1), P.coeff k * (c j * z j ^ (k + m)) =
        c j * z j ^ m * ∑ k ∈ Finset.range (N + 1), P.coeff k * z j ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  rw [heval, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (z j), hroot j, mul_zero]

private lemma pronyMoment_indicator_sum {F : Type*} [Field F] [DecidableEq F]
    {M M₀ : ℕ} (z : Fin M → F) (hz : Function.Injective z)
    (z₀ c₀ : Fin M₀ → F) (hmem : ∀ j : Fin M₀, ∃ k : Fin M, z k = z₀ j) (m : ℕ) :
    pronyMoment z (fun k ↦ ∑ j : Fin M₀, if z₀ j = z k then c₀ j else 0) m =
      pronyMoment z₀ c₀ m := by
  rw [pronyMoment_def, pronyMoment_def]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := hmem j
  rw [Fintype.sum_eq_single k₀]
  · simp [hk₀]
  · intro k hk
    have hne : z₀ j ≠ z k := fun h ↦ hk (hz (hk₀.trans h).symm)
    simp [hne]

public section

/-- **Vandermonde moment vanishing**: over any field `F`, if the nodes `z : Fin M → F` are
pairwise distinct and the first `M` Prony moments `pronyMoment z c m` (`m < M`) vanish, then the
weight vector `c` is identically zero. -/
theorem eq_zero_of_pronyMoment_eq_zero_of_lt {F : Type*} [Field F] {M : ℕ}
    {z c : Fin M → F} (hz : Function.Injective z)
    (hm : ∀ m < M, pronyMoment z c m = 0) : c = 0 := by
  have hVT_det : IsUnit ((Matrix.vandermonde z).transpose).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hmul : (Matrix.vandermonde z).transpose *ᵥ c = 0 := by
    rw [vandermonde_transpose_mulVec_weights]
    ext r
    simpa [hankelInitVec_apply] using hm r.val r.isLt
  have h0 :
      ((Matrix.vandermonde z).transpose)⁻¹ *ᵥ ((Matrix.vandermonde z).transpose *ᵥ c) =
        ((Matrix.vandermonde z).transpose)⁻¹ *ᵥ 0 :=
    congrArg _ hmul
  rw [Matrix.mulVec_mulVec, ((Matrix.vandermonde z).transpose).nonsing_inv_mul hVT_det,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  exact h0

/-- **Prony moment continuation**: over any field `F`, if two exponential-sum moment sequences
of orders `M₁` and `M₂` agree on the first `M₁ + M₂` moments `m < M₁ + M₂`, then they agree for
all `m : ℕ`. -/
theorem pronyMoment_eq_forall_of_lt_add {F : Type*} [Field F] {M₁ M₂ : ℕ}
    {z₁ c₁ : Fin M₁ → F} {z₂ c₂ : Fin M₂ → F}
    (hm : ∀ m < M₁ + M₂, pronyMoment z₁ c₁ m = pronyMoment z₂ c₂ m) :
    ∀ m : ℕ, pronyMoment z₁ c₁ m = pronyMoment z₂ c₂ m := by
  let Q : F[X] := pronyPoly z₁ * pronyPoly z₂
  have hQ_monic : Q.Monic := (monic_pronyPoly z₁).mul (monic_pronyPoly z₂)
  have hQ_deg : Q.natDegree = M₁ + M₂ := by
    rw [Polynomial.natDegree_mul (monic_pronyPoly z₁).ne_zero (monic_pronyPoly z₂).ne_zero,
      natDegree_pronyPoly_eq, natDegree_pronyPoly_eq]
  have hQ_lead : Q.coeff (M₁ + M₂) = 1 := by
    have hl : Q.coeff Q.natDegree = 1 := hQ_monic.leadingCoeff
    rwa [hQ_deg] at hl
  have hrec₁ : ∀ n : ℕ,
      pronyMoment z₁ c₁ (M₁ + M₂ + n) =
        -∑ k ∈ Finset.range (M₁ + M₂), Q.coeff k * pronyMoment z₁ c₁ (k + n) := by
    intro n
    have hsum := sum_poly_coeff_mul_pronyMoment_eq_zero z₁ c₁ Q hQ_deg.le
      (fun j ↦ by simp [Q]) n
    rw [Finset.sum_range_succ, hQ_lead, one_mul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hrec₂ : ∀ n : ℕ,
      pronyMoment z₂ c₂ (M₁ + M₂ + n) =
        -∑ k ∈ Finset.range (M₁ + M₂), Q.coeff k * pronyMoment z₂ c₂ (k + n) := by
    intro n
    have hsum := sum_poly_coeff_mul_pronyMoment_eq_zero z₂ c₂ Q hQ_deg.le
      (fun j ↦ by simp [Q]) n
    rw [Finset.sum_range_succ, hQ_lead, one_mul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < M₁ + M₂
    · exact hm m hlt
    · obtain ⟨n, rfl⟩ : ∃ n, m = M₁ + M₂ + n := ⟨m - (M₁ + M₂), by omega⟩
      rw [hrec₁ n, hrec₂ n]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < M₁ + M₂ := Finset.mem_range.mp hk
      rw [ih (k + n) (by omega)]

/-- **Prony parameter uniqueness up to permutation**: over any field `F`, two reduced
exponential-sum representations `(z₁, c₁)` of order `M₁` and `(z₂, c₂)` of order `M₂` (with
injective nodes and nonzero weights) whose Prony moments agree for `m < M₁ + M₂` have equal order
`M₁ = M₂` and identical node-weight pairs up to a permutation `σ : Fin M₂ ≃ Fin M₁`. -/
theorem exists_perm_of_pronyMoment_eq {F : Type*} [Field F] {M₁ M₂ : ℕ}
    {z₁ c₁ : Fin M₁ → F} {z₂ c₂ : Fin M₂ → F}
    (hz₁ : Function.Injective z₁) (hc₁ : ∀ j, c₁ j ≠ 0)
    (hz₂ : Function.Injective z₂) (hc₂ : ∀ j, c₂ j ≠ 0)
    (hm : ∀ m < M₁ + M₂, pronyMoment z₁ c₁ m = pronyMoment z₂ c₂ m) :
    M₁ = M₂ ∧ ∃ σ : Fin M₂ ≃ Fin M₁, ∀ j, z₂ j = z₁ (σ j) ∧ c₂ j = c₁ (σ j) := by
  classical
  have hm_all : ∀ m : ℕ, pronyMoment z₁ c₁ m = pronyMoment z₂ c₂ m :=
    pronyMoment_eq_forall_of_lt_add hm
  let S : Finset F := Finset.univ.image z₁ ∪ Finset.univ.image z₂
  let e : Fin S.card ≃ S := S.equivFin.symm
  let z : Fin S.card → F := fun k ↦ (e k).1
  have hz : Function.Injective z := fun a b hab ↦ e.injective (Subtype.ext hab)
  have hmem₁ : ∀ i : Fin M₁, ∃ k : Fin S.card, z k = z₁ i := by
    intro i
    have hi : z₁ i ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨e.symm ⟨z₁ i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z₁ i, hi⟩)⟩
  have hmem₂ : ∀ j : Fin M₂, ∃ k : Fin S.card, z k = z₂ j := by
    intro j
    have hj : z₂ j ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact ⟨e.symm ⟨z₂ j, hj⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z₂ j, hj⟩)⟩
  let w₁ : Fin S.card → F := fun k ↦ ∑ i : Fin M₁, if z₁ i = z k then c₁ i else 0
  let w₂ : Fin S.card → F := fun k ↦ ∑ j : Fin M₂, if z₂ j = z k then c₂ j else 0
  have hw_eq : w₁ = w₂ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_pronyMoment_eq_zero_of_lt hz fun m _ ↦ ?_
    have hsub :
        pronyMoment z (w₁ - w₂) m = pronyMoment z w₁ m - pronyMoment z w₂ m := by
      simp [pronyMoment_def, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, pronyMoment_indicator_sum z hz z₁ c₁ hmem₁ m,
      pronyMoment_indicator_sum z hz z₂ c₂ hmem₂ m, hm_all m, sub_self]
  have hw₁_at : ∀ i : Fin M₁, ∀ k : Fin S.card, z k = z₁ i → w₁ k = c₁ i := by
    intro i k hk
    dsimp [w₁]
    rw [Fintype.sum_eq_single i]
    · simp [hk]
    · intro i' hi'
      have hne : z₁ i' ≠ z k := fun h ↦ hi' (hz₁ (h.trans hk))
      simp [hne]
  have hw₂_at : ∀ j : Fin M₂, ∀ k : Fin S.card, z k = z₂ j → w₂ k = c₂ j := by
    intro j k hk
    dsimp [w₂]
    rw [Fintype.sum_eq_single j]
    · simp [hk]
    · intro j' hj'
      have hne : z₂ j' ≠ z k := fun h ↦ hj' (hz₂ (h.trans hk))
      simp [hne]
  have hex₁ : ∀ j : Fin M₂, ∃ i : Fin M₁, z₁ i = z₂ j := by
    intro j
    obtain ⟨k, hk⟩ := hmem₂ j
    have hne : w₁ k ≠ 0 := by
      rw [hw_eq, hw₂_at j k hk]
      exact hc₂ j
    by_contra! hno
    apply hne
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.trans hk) (hno i)
  have hex₂ : ∀ i : Fin M₁, ∃ j : Fin M₂, z₂ j = z₁ i := by
    intro i
    obtain ⟨k, hk⟩ := hmem₁ i
    have hne : w₂ k ≠ 0 := by
      rw [← hw_eq, hw₁_at i k hk]
      exact hc₁ i
    by_contra! hno
    apply hne
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.trans hk) (hno j)
  let f : Fin M₂ → Fin M₁ := fun j ↦ Classical.choose (hex₁ j)
  let g : Fin M₁ → Fin M₂ := fun i ↦ Classical.choose (hex₂ i)
  have hf : ∀ j : Fin M₂, z₁ (f j) = z₂ j := fun j ↦ Classical.choose_spec (hex₁ j)
  have hg : ∀ i : Fin M₁, z₂ (g i) = z₁ i := fun i ↦ Classical.choose_spec (hex₂ i)
  let σ : Fin M₂ ≃ Fin M₁ :=
    { toFun := f
      invFun := g
      left_inv := fun j ↦ hz₂ ((hg (f j)).trans (hf j))
      right_inv := fun i ↦ hz₁ ((hf (g i)).trans (hg i)) }
  have hM : M₁ = M₂ := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr σ).symm
  refine ⟨hM, σ, fun j ↦ ?_⟩
  have hz_eq : z₂ j = z₁ (σ j) := (hf j).symm
  refine ⟨hz_eq, ?_⟩
  obtain ⟨k, hk⟩ := hmem₂ j
  rw [← hw₂_at j k hk, ← hw_eq, hw₁_at (σ j) k (hk.trans hz_eq)]

end

end PronyUniqueness

/-! ### 3. Real-valuedness frequency symmetry and delay phase disambiguation -/

section RealSymmetryAndDelay

private lemma exp_I_mul_eq_one_iff (α δ : ℝ) :
    Complex.exp (Complex.I * (α : ℂ) * (δ : ℂ)) = 1 ↔
      ∃ n : ℤ, α * δ = (n : ℝ) * (2 * Real.pi) := by
  have hmul : Complex.I * (α : ℂ) * (δ : ℂ) = ((α * δ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.exp_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  have hrhs : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrhs, mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj]

private lemma exp_I_mul_eq_exp_I_mul_iff (ω₁ ω₂ δ : ℝ) :
    Complex.exp (Complex.I * (ω₁ : ℂ) * (δ : ℂ)) =
        Complex.exp (Complex.I * (ω₂ : ℂ) * (δ : ℂ)) ↔
      ∃ n : ℤ, (ω₁ - ω₂) * δ = (n : ℝ) * (2 * Real.pi) := by
  rw [← exp_I_mul_eq_one_iff]
  have hsub : Complex.I * ((ω₁ - ω₂ : ℝ) : ℂ) * (δ : ℂ) =
      Complex.I * (ω₁ : ℂ) * (δ : ℂ) - Complex.I * (ω₂ : ℂ) * (δ : ℂ) := by
    push_cast
    ring
  rw [hsub, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]

private lemma eq_or_abs_sub_mul_eq_of_exp_eq {ω₁ ω₂ δ : ℝ}
    (hδ : 0 < δ) (hle : |ω₁ - ω₂| * δ ≤ 2 * Real.pi)
    (hexp : Complex.exp (Complex.I * (ω₁ : ℂ) * (δ : ℂ)) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (δ : ℂ))) :
    ω₁ = ω₂ ∨ |ω₁ - ω₂| * δ = 2 * Real.pi := by
  obtain ⟨n, hn⟩ := (exp_I_mul_eq_exp_I_mul_iff ω₁ ω₂ δ).mp hexp
  have h2pi : 0 < 2 * Real.pi := by positivity
  have habs : |ω₁ - ω₂| * δ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [← abs_of_pos hδ, ← abs_mul, hn, abs_mul, abs_of_pos h2pi]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hn_lt : |(n : ℝ)| < 1 := by nlinarith
    have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hn_lt)
    left
    have hzero : (ω₁ - ω₂) * δ = 0 := by rw [hn, hn0, Int.cast_zero, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hδ.ne')
  · exact Or.inr heq

private lemma eq_of_exp_mul_eq_of_abs_sub_mul_lt {ω₁ ω₂ δ : ℝ}
    (hδ : 0 < δ) (hlt : |ω₁ - ω₂| * δ < 2 * Real.pi)
    (hexp : Complex.exp (Complex.I * (ω₁ : ℂ) * (δ : ℂ)) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (δ : ℂ))) :
    ω₁ = ω₂ :=
  (eq_or_abs_sub_mul_eq_of_exp_eq hδ hlt.le hexp).resolve_right hlt.ne

private lemma abs_sub_mul_pi_div_lt {K : ℕ} (ω₁ ω₂ : Fin K → ℝ) (j m : Fin K) :
    |ω₁ j - ω₂ m| * (Real.pi / (1 + ∑ i : Fin K, |ω₁ i| + ∑ i : Fin K, |ω₂ i|)) <
      2 * Real.pi := by
  set B : ℝ := 1 + ∑ i : Fin K, |ω₁ i| + ∑ i : Fin K, |ω₂ i|
  have hs₁ : 0 ≤ ∑ i : Fin K, |ω₁ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω₁ i)
  have hs₂ : 0 ≤ ∑ i : Fin K, |ω₂ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω₂ i)
  have hB : 0 < B := by linarith
  have hj_le : |ω₁ j| ≤ ∑ i : Fin K, |ω₁ i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (ω₁ i)) (Finset.mem_univ j)
  have hm_le : |ω₂ m| ≤ ∑ i : Fin K, |ω₂ i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (ω₂ i)) (Finset.mem_univ m)
  have hdiff : |ω₁ j - ω₂ m| < 2 * B := by
    have htri : |ω₁ j - ω₂ m| ≤ |ω₁ j| + |ω₂ m| := abs_sub (ω₁ j) (ω₂ m)
    linarith
  have hδ : 0 < Real.pi / B := div_pos Real.pi_pos hB
  calc
    |ω₁ j - ω₂ m| * (Real.pi / B) < (2 * B) * (Real.pi / B) :=
      mul_lt_mul_of_pos_right hdiff hδ
    _ = 2 * Real.pi := by field_simp [hB.ne']

public section

/-- **Vandermonde time-discretization identity**: if `ω : Fin K → ℝ` is injective and
`expSum c ω t = 0` for all `t : ℝ`, then all complex amplitudes vanish (`c = 0`). -/
theorem eq_zero_of_expSum_eq_zero {K : ℕ} {c : Fin K → ℂ} {ω : Fin K → ℝ}
    (hω : Function.Injective ω) (ht : ∀ t : ℝ, expSum c ω t = 0) : c = 0 := by
  let B : ℝ := 1 + ∑ i : Fin K, |ω i| + ∑ i : Fin K, |ω i|
  have hs : 0 ≤ ∑ i : Fin K, |ω i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)
  have hB : 0 < B := by linarith
  let δ : ℝ := Real.pi / B
  have hδ : 0 < δ := div_pos Real.pi_pos hB
  let z : Fin K → ℂ := fun k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (δ : ℂ))
  have hz : Function.Injective z := fun j k hjk ↦
    hω (eq_of_exp_mul_eq_of_abs_sub_mul_lt hδ (abs_sub_mul_pi_div_lt ω ω j k) hjk)
  refine eq_zero_of_pronyMoment_eq_zero_of_lt hz fun m _ ↦ ?_
  rw [← expSum_nat_mul_eq_pronyMoment, ht]

/-- Complex exponentials `fun k (t : ℝ) ↦ Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ))` with
pairwise distinct real angular frequencies `ω : Fin K → ℝ` are `ℂ`-linearly independent. -/
theorem linearIndependent_exp_mul {K : ℕ} {ω : Fin K → ℝ} (hω : Function.Injective ω) :
    LinearIndependent ℂ (fun k (t : ℝ) ↦ Complex.exp (Complex.I * (ω k : ℂ) * (t : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hzero : expSum c ω = 0 := by
    ext t
    have ht := congrFun hc t
    simpa only [expSum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ht
  exact congrFun (eq_zero_of_expSum_eq_zero hω (congrFun hzero)) k

/-- **Hermitian conjugate frequency symmetry**: if a real-valued exponential sum
`∀ t : ℝ, (expSum c ω t).im = 0` has pairwise distinct real frequencies `ω : Fin K → ℝ` and
nonzero amplitudes `∀ k, c k ≠ 0`, then the frequency spectrum is symmetric under negation:
for every `k : Fin K`, there exists `m : Fin K` with `ω m = -ω k`. -/
theorem exists_neg_freq_of_expSum_real {K : ℕ} {c : Fin K → ℂ} {ω : Fin K → ℝ}
    (hω : Function.Injective ω) (hc : ∀ k, c k ≠ 0)
    (hreal : ∀ t : ℝ, (expSum c ω t).im = 0) :
    ∀ k : Fin K, ∃ m : Fin K, ω m = -ω k := by
  let B : ℝ := 1 + ∑ i : Fin K, |ω i| + ∑ i : Fin K, |ω i|
  have hs : 0 ≤ ∑ i : Fin K, |ω i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)
  have hB : 0 < B := by linarith
  let δ : ℝ := Real.pi / B
  have hδ : 0 < δ := div_pos Real.pi_pos hB
  let z₁ : Fin K → ℂ := fun k ↦ Complex.exp (Complex.I * (ω k : ℂ) * (δ : ℂ))
  let z₂ : Fin K → ℂ := fun m ↦ Complex.exp (Complex.I * ((-ω m : ℝ) : ℂ) * (δ : ℂ))
  let c₂ : Fin K → ℂ := fun m ↦ starRingEnd ℂ (c m)
  have hz₁ : Function.Injective z₁ := fun j k hjk ↦
    hω (eq_of_exp_mul_eq_of_abs_sub_mul_lt hδ (abs_sub_mul_pi_div_lt ω ω j k) hjk)
  have hω_neg : Function.Injective (-ω) := fun j k hjk ↦ hω (neg_inj.mp hjk)
  have hz₂ : Function.Injective z₂ := by
    intro j k hjk
    apply hω_neg
    refine eq_of_exp_mul_eq_of_abs_sub_mul_lt hδ ?_ hjk
    have hδ_neg :
        δ = Real.pi / (1 + ∑ i : Fin K, |(-ω) i| + ∑ i : Fin K, |(-ω) i|) := by
      simp only [Pi.neg_apply, abs_neg]
      rfl
    rw [hδ_neg]
    exact abs_sub_mul_pi_div_lt (-ω) (-ω) j k
  have hc₂ : ∀ m, c₂ m ≠ 0 := fun m ↦ star_ne_zero.mpr (hc m)
  have hmom : ∀ n < K + K, pronyMoment z₁ c n = pronyMoment z₂ c₂ n := by
    intro n _
    have hs₁' : pronyMoment z₁ c n = expSum c ω ((n : ℝ) * δ) :=
      (expSum_nat_mul_eq_pronyMoment c ω δ n).symm
    have hs₂' : pronyMoment z₂ c₂ n = expSum c₂ (-ω) ((n : ℝ) * δ) := by
      simpa only [Pi.neg_apply] using (expSum_nat_mul_eq_pronyMoment c₂ (-ω) δ n).symm
    rw [hs₁', hs₂', ← starRingEnd_expSum, Complex.conj_eq_iff_im.mpr (hreal ((n : ℝ) * δ))]
  obtain ⟨_, σ, hσ⟩ := exists_perm_of_pronyMoment_eq hz₁ hc hz₂ hc₂ hmom
  intro k
  refine ⟨σ.symm k, ?_⟩
  have hexp : z₁ k = z₂ (σ.symm k) := by
    have h := (hσ (σ.symm k)).1
    simpa only [Equiv.apply_symm_apply] using h.symm
  have hδ_mix :
      δ = Real.pi / (1 + ∑ i : Fin K, |ω i| + ∑ i : Fin K, |(-ω) i|) := by
    simp only [Pi.neg_apply, abs_neg]
    rfl
  have hlt : |ω k - (-ω) (σ.symm k)| * δ < 2 * Real.pi := by
    rw [hδ_mix]
    exact abs_sub_mul_pi_div_lt ω (-ω) k (σ.symm k)
  have heq : ω k = -ω (σ.symm k) :=
    eq_of_exp_mul_eq_of_abs_sub_mul_lt hδ hlt hexp
  linarith

/-- **Sub-Nyquist delay phase disambiguation**: if `T_d > 0`, `|ω₁| * T_d ≤ Real.pi`,
`|ω₂| * T_d ≤ Real.pi`, `exp (I * ω₁ * T) = exp (I * ω₂ * T)`, and
`exp (I * ω₁ * T_d) = exp (I * ω₂ * T_d)`, and either `|ω₁| * T_d < Real.pi` or
`exp (I * ω₁ * T) ≠ exp (I * (-ω₁) * T)`, then `ω₁ = ω₂`. -/
theorem eq_of_exp_mul_eq_of_abs_mul_le {ω₁ ω₂ T T_d : ℝ}
    (hTd : 0 < T_d)
    (h1 : |ω₁| * T_d ≤ Real.pi) (h2 : |ω₂| * T_d ≤ Real.pi)
    (hexpT : Complex.exp (Complex.I * (ω₁ : ℂ) * (T : ℂ)) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (T : ℂ)))
    (hexpTd : Complex.exp (Complex.I * (ω₁ : ℂ) * (T_d : ℂ)) =
      Complex.exp (Complex.I * (ω₂ : ℂ) * (T_d : ℂ)))
    (hdisambig : |ω₁| * T_d < Real.pi ∨
      Complex.exp (Complex.I * (ω₁ : ℂ) * (T : ℂ)) ≠
        Complex.exp (Complex.I * (-ω₁ : ℂ) * (T : ℂ))) :
    ω₁ = ω₂ := by
  have htri : |ω₁ - ω₂| * T_d ≤ |ω₁| * T_d + |ω₂| * T_d := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub ω₁ ω₂) hTd.le
  have hle : |ω₁ - ω₂| * T_d ≤ 2 * Real.pi := by linarith
  rcases eq_or_abs_sub_mul_eq_of_exp_eq hTd hle hexpTd with heq | heq_pi
  · exact heq
  · have h1_eq : |ω₁| * T_d = Real.pi := by linarith
    have h2_eq : |ω₂| * T_d = Real.pi := by linarith
    rcases hdisambig with hlt | hne
    · exact False.elim (hlt.ne h1_eq)
    · have habs_eq : |ω₁| = |ω₂| := mul_right_cancel₀ hTd.ne' (h1_eq.trans h2_eq.symm)
      have hdiff_eq : |ω₁ - ω₂| = 2 * |ω₁| := by
        apply mul_right_cancel₀ hTd.ne'
        linarith
      have hsq1 : ω₂ ^ 2 = ω₁ ^ 2 := by
        rw [← sq_abs ω₂, ← sq_abs ω₁, habs_eq]
      have hsq2 : (ω₁ - ω₂) ^ 2 = 4 * ω₁ ^ 2 := by
        rw [← sq_abs (ω₁ - ω₂), hdiff_eq, mul_pow, sq_abs]
        ring
      have hsum_sq : (ω₁ + ω₂) ^ 2 = 0 := by nlinarith
      have hω₂ : ω₂ = -ω₁ := eq_neg_of_add_eq_zero_right (sq_eq_zero_iff.mp hsum_sq)
      have hne' : Complex.exp (Complex.I * (ω₁ : ℂ) * (T : ℂ)) ≠
          Complex.exp (Complex.I * ((-ω₁ : ℝ) : ℂ) * (T : ℂ)) := by
        simpa only [Complex.ofReal_neg] using hne
      rw [hω₂] at hexpT
      exact False.elim (hne' hexpT)

/-- **Two-channel sub-Nyquist exponential-sum uniqueness**: if `g₁ = expSum c₁ ω₁` (`K₁ ≤ K`) is
real-valued on `ℝ`, `g₂ = expSum c₂ ω₂` (`K₂ ≤ K`), both have nonzero amplitudes, injective
unit-circle nodes `k ↦ Complex.exp (Complex.I * (ωᵢ k : ℂ) * (T : ℂ))` all `≠ 1`, satisfy the
delay Nyquist bound `|ωᵢ k| * T_d ≤ Real.pi` (for `T_d > 0`), and agree on `2 * K` uniform
first-difference samples at `n * T` and `K` delayed first-difference samples at `n * T + T_d`,
then `g₁ t = g₂ t` for all `t : ℝ`. -/
theorem expSum_eq_of_two_channel_samples {K K₁ K₂ : ℕ}
    (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K)
    (c₁ : Fin K₁ → ℂ) (ω₁ : Fin K₁ → ℝ)
    (c₂ : Fin K₂ → ℂ) (ω₂ : Fin K₂ → ℝ)
    (hreal₁ : ∀ t : ℝ, (expSum c₁ ω₁ t).im = 0)
    (hc₁ : ∀ k, c₁ k ≠ 0) (hc₂ : ∀ k, c₂ k ≠ 0)
    {T T_d : ℝ} (hTd : 0 < T_d)
    (hz₁ : Function.Injective (fun k ↦ Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ))))
    (hz₁_ne : ∀ k, Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ)) ≠ 1)
    (hz₂ : Function.Injective (fun k ↦ Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ))))
    (hz₂_ne : ∀ k, Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ)) ≠ 1)
    (hnyq₁ : ∀ k, |ω₁ k| * T_d ≤ Real.pi)
    (hnyq₂ : ∀ k, |ω₂ k| * T_d ≤ Real.pi)
    (hch₁ : ∀ n < 2 * K,
      expSum c₁ ω₁ ((n + 1 : ℕ) * T) - expSum c₁ ω₁ (n * T) =
        expSum c₂ ω₂ ((n + 1 : ℕ) * T) - expSum c₂ ω₂ (n * T))
    (hch₂ : ∀ n < K,
      expSum c₁ ω₁ ((n + 1 : ℕ) * T + T_d) - expSum c₁ ω₁ (n * T + T_d) =
        expSum c₂ ω₂ ((n + 1 : ℕ) * T + T_d) - expSum c₂ ω₂ (n * T + T_d)) :
    ∀ t : ℝ, expSum c₁ ω₁ t = expSum c₂ ω₂ t := by
  let z₁ : Fin K₁ → ℂ := fun k ↦ Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ))
  let z₂ : Fin K₂ → ℂ := fun j ↦ Complex.exp (Complex.I * (ω₂ j : ℂ) * (T : ℂ))
  let w₁ : Fin K₁ → ℂ := fun k ↦ c₁ k * (z₁ k - 1)
  let w₂ : Fin K₂ → ℂ := fun j ↦ c₂ j * (z₂ j - 1)
  have hw₁ : ∀ k, w₁ k ≠ 0 := fun k ↦ mul_ne_zero (hc₁ k) (sub_ne_zero.mpr (hz₁_ne k))
  have hw₂ : ∀ j, w₂ j ≠ 0 := fun j ↦ mul_ne_zero (hc₂ j) (sub_ne_zero.mpr (hz₂_ne j))
  have hmom₁ : ∀ n < K₁ + K₂, pronyMoment z₁ w₁ n = pronyMoment z₂ w₂ n := by
    intro n hn
    have hnK : n < 2 * K := by omega
    rw [← expSum_nat_mul_sub_succ_eq_pronyMoment, ← expSum_nat_mul_sub_succ_eq_pronyMoment]
    exact hch₁ n hnK
  obtain ⟨_, σ, hσ⟩ := exists_perm_of_pronyMoment_eq hz₁ hw₁ hz₂ hw₂ hmom₁
  have hz_eq : ∀ j : Fin K₂, z₂ j = z₁ (σ j) := fun j ↦ (hσ j).1
  have hc_eq : ∀ j : Fin K₂, c₂ j = c₁ (σ j) := by
    intro j
    have hw_eq : c₂ j * (z₂ j - 1) = c₁ (σ j) * (z₁ (σ j) - 1) := (hσ j).2
    rw [hz_eq j] at hw_eq
    exact mul_right_cancel₀ (sub_ne_zero.mpr (hz₁_ne (σ j))) hw_eq
  let u₁ : Fin K₁ → ℂ := fun k ↦ w₁ k * Complex.exp (Complex.I * (ω₁ k : ℂ) * (T_d : ℂ))
  let u₂ : Fin K₁ → ℂ :=
    fun k ↦ w₁ k * Complex.exp (Complex.I * (ω₂ (σ.symm k) : ℂ) * (T_d : ℂ))
  have hu_eq : u₁ = u₂ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_pronyMoment_eq_zero_of_lt hz₁ fun n hn ↦ ?_
    have hnK : n < K := lt_of_lt_of_le hn hK₁
    have hsub : pronyMoment z₁ (u₁ - u₂) n = pronyMoment z₁ u₁ n - pronyMoment z₁ u₂ n := by
      simp [pronyMoment_def, sub_mul, Finset.sum_sub_distrib]
    have h1 :
        pronyMoment z₁ u₁ n =
          expSum c₁ ω₁ ((n + 1 : ℕ) * T + T_d) - expSum c₁ ω₁ (n * T + T_d) :=
      (expSumSample_sub_succ c₁ ω₁ T T_d n).symm
    have h2 :
        pronyMoment z₁ u₂ n =
          expSum c₂ ω₂ ((n + 1 : ℕ) * T + T_d) - expSum c₂ ω₂ (n * T + T_d) := by
      have hs :
          expSum c₂ ω₂ ((n + 1 : ℕ) * T + T_d) - expSum c₂ ω₂ (n * T + T_d) =
            pronyMoment z₂ (fun j ↦ w₂ j * Complex.exp (Complex.I * (ω₂ j : ℂ) * (T_d : ℂ))) n :=
        expSumSample_sub_succ c₂ ω₂ T T_d n
      rw [hs, pronyMoment_def, pronyMoment_def]
      refine (Equiv.sum_comp σ fun k ↦ u₂ k * z₁ k ^ n).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u₂, Equiv.symm_apply_apply, hz_eq j, (hσ j).2]
    rw [hsub, h1, h2, hch₂ n hnK, sub_self]
  have hω₁_inj : Function.Injective ω₁ := by
    intro a b hab
    apply hz₁
    simp [hab]
  have hneg₁ := exists_neg_freq_of_expSum_real hω₁_inj hc₁ hreal₁
  have hω_eq : ∀ j : Fin K₂, ω₂ j = ω₁ (σ j) := by
    intro j
    let k := σ j
    have hexpT_k :
        Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ)) =
          Complex.exp (Complex.I * (ω₂ (σ.symm k) : ℂ) * (T : ℂ)) := by
      simpa only [k, Equiv.symm_apply_apply] using (hz_eq j).symm
    have hexpTd_k :
        Complex.exp (Complex.I * (ω₁ k : ℂ) * (T_d : ℂ)) =
          Complex.exp (Complex.I * (ω₂ (σ.symm k) : ℂ) * (T_d : ℂ)) := by
      have huk := congrFun hu_eq k
      exact mul_left_cancel₀ (hw₁ k) huk
    have hanti_k :
        Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ)) ≠
          Complex.exp (Complex.I * (-ω₁ k : ℂ) * (T : ℂ)) := by
      obtain ⟨m, hm⟩ := hneg₁ k
      have hmk : m ≠ k := by
        rintro rfl
        have hzero : ω₁ k = 0 := by linarith
        apply hz₁_ne k
        simp [hzero]
      have hzne : z₁ k ≠ z₁ m := fun h ↦ hmk (hz₁ h).symm
      simpa only [z₁, hm, Complex.ofReal_neg] using hzne
    have hk_eq :=
      eq_of_exp_mul_eq_of_abs_mul_le hTd (hnyq₁ k) (hnyq₂ (σ.symm k))
        hexpT_k hexpTd_k (Or.inr hanti_k)
    simpa only [k, Equiv.symm_apply_apply] using hk_eq.symm
  intro t
  rw [expSum_def, expSum_def]
  refine (Equiv.sum_comp σ fun k ↦
    c₁ k * Complex.exp (Complex.I * (ω₁ k : ℂ) * (t : ℂ))).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hc_eq j, hω_eq j]

end

end RealSymmetryAndDelay

/-! ### 4. Sharpness of the delay Nyquist condition -/

section WitnessesAndSharpness

private lemma expSum_two_cos (ω t : ℝ) :
    expSum ![(1 : ℂ), 1] ![ω, -ω] t = ((2 * Real.cos (ω * t) : ℝ) : ℂ) := by
  rw [expSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Complex.ofReal_neg]
  have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : Complex.I * -(ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private lemma exp_pi_div_two_mul_I' :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have h : (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

private lemma exp_three_pi_div_two_mul_I :
    Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have hsplit : (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I']
  ring

private lemma exp_neg_three_pi_div_two_mul_I :
    Complex.exp (((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have hsplit : (((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      -((Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_two_mul_I']
  norm_num [Complex.ext_iff]

private lemma injective_fin_two_of_ne {α : Type*} {f : Fin 2 → α} (hne : f 0 ≠ f 1) :
    Function.Injective f := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab hne
  · exact absurd hab.symm hne
  · rfl

public section

/-- **Sharpness of the delay Nyquist condition (aliasing ambiguity)**: when `T = 1 / 2` and
`T_d = 1`, the distinct real-valued signals `g₁(t) = 2 cos(π t)` and `g₂(t) = 2 cos(3π t)` have
distinct unit-circle nodes `≠ 1` at `T` and identical sample and finite-difference sequences on both
channels (`n * T` and `n * T + T_d`) for all `n : ℕ`, while `g₁` satisfies `|ω₁ k| * T_d ≤ π` and
`g₂` violates `|ω₂ k| * T_d ≤ π`, and `g₁ (1 / 3) ≠ g₂ (1 / 3)`. -/
theorem exists_expSum_aliasing_ambiguity :
    ∃ (c₁ c₂ : Fin 2 → ℂ) (ω₁ ω₂ : Fin 2 → ℝ) (T T_d : ℝ),
      0 < T ∧ 0 < T_d ∧
      (∀ t : ℝ, (expSum c₁ ω₁ t).im = 0) ∧
      (∀ t : ℝ, (expSum c₂ ω₂ t).im = 0) ∧
      (∀ k : Fin 2, c₁ k ≠ 0) ∧
      (∀ k : Fin 2, c₂ k ≠ 0) ∧
      Function.Injective (fun k ↦ Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ))) ∧
      (∀ k : Fin 2, Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ)) ≠ 1) ∧
      Function.Injective (fun k ↦ Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ))) ∧
      (∀ k : Fin 2, Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ)) ≠ 1) ∧
      (∀ k : Fin 2, |ω₁ k| * T_d ≤ Real.pi) ∧
      ¬ (∀ k : Fin 2, |ω₂ k| * T_d ≤ Real.pi) ∧
      (∀ n : ℕ, expSum c₁ ω₁ ((n : ℝ) * T) = expSum c₂ ω₂ ((n : ℝ) * T)) ∧
      (∀ n : ℕ, expSum c₁ ω₁ ((n : ℝ) * T + T_d) = expSum c₂ ω₂ ((n : ℝ) * T + T_d)) ∧
      expSum c₁ ω₁ (1 / 3) ≠ expSum c₂ ω₂ (1 / 3) := by
  let c₁ : Fin 2 → ℂ := ![(1 : ℂ), 1]
  let c₂ : Fin 2 → ℂ := ![(1 : ℂ), 1]
  let ω₁ : Fin 2 → ℝ := ![Real.pi, -Real.pi]
  let ω₂ : Fin 2 → ℝ := ![3 * Real.pi, -3 * Real.pi]
  let T : ℝ := 1 / 2
  let T_d : ℝ := 1
  have hT : 0 < T := by norm_num
  have hTd : 0 < T_d := by norm_num
  have hreal₁ : ∀ t : ℝ, (expSum c₁ ω₁ t).im = 0 := fun t ↦ by
    rw [expSum_two_cos, Complex.ofReal_im]
  have hreal₂ : ∀ t : ℝ, (expSum c₂ ω₂ t).im = 0 := fun t ↦ by
    have h : ω₂ = ![3 * Real.pi, -(3 * Real.pi)] := by
      ext k
      fin_cases k <;> simp [ω₂]
    rw [h, expSum_two_cos, Complex.ofReal_im]
  have hc₁ : ∀ k : Fin 2, c₁ k ≠ 0 := by rw [Fin.forall_fin_two]; norm_num [c₁]
  have hc₂ : ∀ k : Fin 2, c₂ k ≠ 0 := by rw [Fin.forall_fin_two]; norm_num [c₂]
  have hz₁_fn :
      (fun k ↦ Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ))) = ![Complex.I, -Complex.I] := by
    ext k
    fin_cases k
    · have h : Complex.I * (ω₁ 0 : ℂ) * (T : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [ω₁, T, Matrix.cons_val_zero]
        push_cast
        ring
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [h, exp_pi_div_two_mul_I']
    · have h : Complex.I * (ω₁ 1 : ℂ) * (T : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        simp only [ω₁, T, Matrix.cons_val_one]
        push_cast
        ring
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h, Complex.exp_neg, exp_pi_div_two_mul_I']
      norm_num [Complex.ext_iff]
  have hz₂_fn :
      (fun k ↦ Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ))) = ![-Complex.I, Complex.I] := by
    ext k
    fin_cases k
    · have h : Complex.I * (ω₂ 0 : ℂ) * (T : ℂ) = ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [ω₂, T, Matrix.cons_val_zero]
        push_cast
        ring
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [h, exp_three_pi_div_two_mul_I]
    · have h : Complex.I * (ω₂ 1 : ℂ) * (T : ℂ) = ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        simp only [ω₂, T, Matrix.cons_val_one]
        push_cast
        ring
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h, exp_neg_three_pi_div_two_mul_I]
  have hz₁ : Function.Injective (fun k ↦ Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ))) := by
    apply injective_fin_two_of_ne
    simp_rw [congrFun hz₁_fn]
    norm_num [Complex.ext_iff]
  have hzne₁ : ∀ k : Fin 2, Complex.exp (Complex.I * (ω₁ k : ℂ) * (T : ℂ)) ≠ 1 := by
    simp_rw [congrFun hz₁_fn]
    rw [Fin.forall_fin_two]
    norm_num [Complex.ext_iff]
  have hz₂ : Function.Injective (fun k ↦ Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ))) := by
    apply injective_fin_two_of_ne
    simp_rw [congrFun hz₂_fn]
    norm_num [Complex.ext_iff]
  have hzne₂ : ∀ k : Fin 2, Complex.exp (Complex.I * (ω₂ k : ℂ) * (T : ℂ)) ≠ 1 := by
    simp_rw [congrFun hz₂_fn]
    rw [Fin.forall_fin_two]
    norm_num [Complex.ext_iff]
  have hnyq₁ : ∀ k : Fin 2, |ω₁ k| * T_d ≤ Real.pi := by
    rw [Fin.forall_fin_two]
    simp [ω₁, T_d, abs_of_pos Real.pi_pos]
  have hnot_nyq₂ : ¬ (∀ k : Fin 2, |ω₂ k| * T_d ≤ Real.pi) := by
    intro h
    have h0 := h 0
    simp only [ω₂, T_d, Matrix.cons_val_zero, mul_one] at h0
    have habs : |3 * Real.pi| = 3 * Real.pi := abs_of_pos (by positivity)
    linarith [Real.pi_pos]
  have hd₁_fn :
      (fun k ↦ Complex.exp (Complex.I * (ω₁ k : ℂ) * (T_d : ℂ))) = ![-1, -1] := by
    ext k
    fin_cases k
    · have h : Complex.I * (ω₁ 0 : ℂ) * (T_d : ℂ) = (Real.pi : ℂ) * Complex.I := by
        simp only [ω₁, T_d, Matrix.cons_val_zero]
        push_cast
        ring
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [h, Complex.exp_pi_mul_I]
    · have h : Complex.I * (ω₁ 1 : ℂ) * (T_d : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
        simp only [ω₁, T_d, Matrix.cons_val_one]
        push_cast
        ring
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have hd₂_fn :
      (fun k ↦ Complex.exp (Complex.I * (ω₂ k : ℂ) * (T_d : ℂ))) = ![-1, -1] := by
    ext k
    fin_cases k
    · have h : Complex.I * (ω₂ 0 : ℂ) * (T_d : ℂ) =
          (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I) := by
        simp only [ω₂, T_d, Matrix.cons_val_zero]
        push_cast
        ring
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
      norm_num
    · have h :
          Complex.I * (ω₂ 1 : ℂ) * (T_d : ℂ) =
            -((Real.pi : ℂ) * Complex.I +
              ((Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I)) := by
        simp only [ω₂, T_d, Matrix.cons_val_one]
        push_cast
        ring
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h, Complex.exp_neg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
      norm_num
  have hch₁ : ∀ n : ℕ, expSum c₁ ω₁ ((n : ℝ) * T) = expSum c₂ ω₂ ((n : ℝ) * T) := by
    intro n
    rw [expSum_nat_mul_eq_pronyMoment, expSum_nat_mul_eq_pronyMoment, hz₁_fn, hz₂_fn]
    simp [c₁, c₂, pronyMoment_def, Fin.sum_univ_two, add_comm]
  have hch₂ : ∀ n : ℕ,
      expSum c₁ ω₁ ((n : ℝ) * T + T_d) = expSum c₂ ω₂ ((n : ℝ) * T + T_d) := by
    intro n
    have hs₁ : expSum c₁ ω₁ ((n : ℝ) * T + T_d) = expSumSample c₁ ω₁ T T_d n := rfl
    have hs₂ : expSum c₂ ω₂ ((n : ℝ) * T + T_d) = expSumSample c₂ ω₂ T T_d n := rfl
    rw [hs₁, hs₂, expSumSample_eq_pronyMoment, expSumSample_eq_pronyMoment]
    simp_rw [congrFun hz₁_fn, congrFun hz₂_fn, congrFun hd₁_fn, congrFun hd₂_fn]
    simp [c₁, c₂, pronyMoment_def, Fin.sum_univ_two, add_comm]
  have hneq : expSum c₁ ω₁ (1 / 3) ≠ expSum c₂ ω₂ (1 / 3) := by
    have hω₂_eq : ω₂ = ![3 * Real.pi, -(3 * Real.pi)] := by
      ext k
      fin_cases k <;> simp [ω₂]
    rw [expSum_two_cos Real.pi (1 / 3), hω₂_eq, expSum_two_cos (3 * Real.pi) (1 / 3)]
    have hmul1 : Real.pi * (1 / 3) = Real.pi / 3 := by ring
    have hmul2 : 3 * Real.pi * (1 / 3) = Real.pi := by ring
    rw [hmul1, hmul2, Real.cos_pi_div_three, Real.cos_pi]
    norm_num
  refine ⟨c₁, c₂, ω₁, ω₂, T, T_d, hT, hTd, hreal₁, hreal₂, hc₁, hc₂,
    hz₁, hzne₁, hz₂, hzne₂, hnyq₁, hnot_nyq₂, hch₁, hch₂, hneq⟩

end

end WitnessesAndSharpness

end PaperLib.UnlimitedSampling
