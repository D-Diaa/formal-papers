module

public import PaperLib.Analysis.FredholmDeterminant.CarlemanDet2

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Spectral, Multiplicative, and Symmetry Theory of the Carleman Determinant

This module develops finite-basis Galerkin matrix convergence, the sharp quadratic exponential
bound $\|\det_2(I + A)\| \le \exp(\frac{1}{2}\|A\|_{\mathrm{HS}}^2)$, the Carleman
multiplicativity formula, the invertibility criterion `IsUnit (1 + A) ↔ A.carlemanDet ≠ 0`,
adjoint and unitary symmetries, and infinite-dimensional non-trace-class
$\ell^2(\mathbb{N}, \mathbb{C})$ witnesses for `ContinuousLinearMap.carlemanDet`.

## Main declarations

- `ContinuousLinearMap.tendsto_carlemanDet_matrix_hilbertBasis`: finite-basis Galerkin matrix
  convergence $(I + M_S) \exp(-\mathrm{tr}(M_S)) \to \det_2(I + A)$ along `Finset ι`.
- `ContinuousLinearMap.norm_carlemanDet_le_exp`: sharp quadratic exponential bound
  $\|\det_2(I + A)\| \le \exp(\frac{1}{2}\|A\|_{\mathrm{HS}}^2)$.
- `ContinuousLinearMap.carlemanDet_mul_formula`: Carleman multiplicativity
  $\det_2((I + A)(I + B)) = \det_2(I + A) \det_2(I + B) \exp(-\mathrm{tr}(AB))$ for
  Hilbert–Schmidt `A, B`.
- `ContinuousLinearMap.isUnit_one_add_iff_carlemanDet_ne_zero`,
  `ContinuousLinearMap.carlemanDet_adjoint`,
  `ContinuousLinearMap.carlemanDet_conj_linearIsometryEquiv`: invertibility criterion, adjoint
  conjugation, and unitary invariance.
- `ContinuousLinearMap.exists_infiniteRank_isHilbertSchmidt_not_traceClass_carlemanDet_pos`,
  `ContinuousLinearMap.exists_infiniteRank_isHilbertSchmidt_carlemanDet_eq_zero`: non-vacuity and
  sharpness witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$ demonstrating that `carlemanDet`
  strictly extends `fredholmDet` to non-trace-class Hilbert–Schmidt operators.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix ComplexOrder lp

namespace ContinuousLinearMap

/-! ### Private Helpers -/

section PrivateHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_le_hs [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ‖A‖ ≤ A.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  exact A.norm_le_hilbertSchmidtNorm b (hA.hilbertSchmidtEnergy_ne_top b)

private lemma mul_eq_comp (A B : H →L[ℂ] H) : A * B = A ∘L B := rfl

private lemma nuc_add_lt [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (hB : B.nuclearENorm < ∞) : (A + B).nuclearENorm < ∞ :=
  (nuclearENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)

private lemma nuc_comp_left_le (B A : H →L[ℂ] H) :
    (B ∘L A).nuclearENorm ≤ ‖B‖ₑ * A.nuclearENorm := by
  have hid : ‖ContinuousLinearMap.id ℂ H‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le).trans_eq ENNReal.ofReal_one
  calc (B ∘L A).nuclearENorm = (B ∘L A ∘L ContinuousLinearMap.id ℂ H).nuclearENorm := rfl
    _ ≤ ‖B‖ₑ * A.nuclearENorm * ‖ContinuousLinearMap.id ℂ H‖ₑ :=
      nuclearENorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H)
    _ ≤ ‖B‖ₑ * A.nuclearENorm * 1 := mul_le_mul' le_rfl hid
    _ = ‖B‖ₑ * A.nuclearENorm := mul_one _

private lemma hs_comp_toReal [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).nuclearENorm.toReal ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA.nuclearENorm_comp_le_ofReal hB)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)))

private lemma mem_traceClass_of_lt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) :
    A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma hs_of_nuc_lt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) : A.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, -, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass (mem_traceClass_of_lt hA)
  exact hS₁.comp_left (adjoint S₂)

private lemma nuc_lt_of_fd {F : H →L[ℂ] H}
    (hF : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) : F.nuclearENorm < ∞ := by
  rw [lt_top_iff_ne_top]
  refine F.nuclearENorm_ne_top_of_rank_le (k := Module.finrank ℂ (LinearMap.range F.toLinearMap)) ?_
  change Module.rank ℂ (LinearMap.range F.toLinearMap) ≤ _
  rw [Module.finrank_eq_rank]

private lemma finiteDimensional_range_of_le {F : H →L[ℂ] H} {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] (hW : LinearMap.range F.toLinearMap ≤ W) :
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
  FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)

private lemma hs_norm_comp_left_le [CompleteSpace H] (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    (B ∘L A).hilbertSchmidtNorm ≤ ‖B‖ * A.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hle := hilbertSchmidtNorm_comp_comp_le B A (ContinuousLinearMap.id ℂ H) b
    (hA.hilbertSchmidtEnergy_ne_top b)
  have hid : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact hle.trans ((mul_le_mul_of_nonneg_left hid
    (mul_nonneg (norm_nonneg B) (hilbertSchmidtNorm_nonneg A))).trans_eq (mul_one _))

private lemma hs_norm_comp_right_le [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (B : H →L[ℂ] H) :
    (A ∘L B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm * ‖B‖ := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hle := hilbertSchmidtNorm_comp_comp_le (ContinuousLinearMap.id ℂ H) A B b
    (hA.hilbertSchmidtEnergy_ne_top b)
  have hid : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact hle.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hid (hilbertSchmidtNorm_nonneg _)).trans_eq (one_mul _))
    (norm_nonneg _))

private lemma one_add_exp_neg_scalar_norm_le (z : ℂ) :
    ‖(1 + z) * Complex.exp (-z)‖ ≤ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have hsq_u : ‖1 + z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hnorm_exp : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by
    rw [Complex.norm_exp, Complex.neg_re]
  have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set u : ℝ := (1 + z.re) ^ 2 + z.im ^ 2
  have hu_le : u ≤ Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    have h := Real.add_one_le_exp (u - 1)
    have heq : 2 * z.re + ‖z‖ ^ 2 = u - 1 := by
      rw [hz_sq]; dsimp only [u]; ring
    rw [heq]; linarith
  have hprod_sq : ‖(1 + z) * Complex.exp (-z)‖ ^ 2 ≤ (Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2)) ^ 2 := by
    rw [norm_mul, mul_pow, hsq_u, hnorm_exp]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp_sq : u * Real.exp ((2 : ℕ) * (-z.re)) ≤
        Real.exp (2 * z.re + ‖z‖ ^ 2) * Real.exp ((2 : ℕ) * (-z.re)) :=
      mul_le_mul_of_nonneg_right hu_le (Real.exp_nonneg _)
    refine hexp_sq.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  exact le_of_sq_le_sq hprod_sq (Real.exp_nonneg _)

end PrivateHelpers

section FrobeniusHelper

open scoped Matrix.Norms.Frobenius

private lemma frobenius_diag_sum_norm_sq_conj_unitary {n : ℕ}
    (U M : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ i : Fin n, Complex.normSq ((star U * M * U) i i) ≤
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) := by
  have hfrob : ‖star U * M * U‖ ^ 2 = ‖M‖ ^ 2 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.frobenius_norm_sq_conj_unitary U M hU
  have hfrob' :
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((star U * M * U) i j) =
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) := by
    rw [← Matrix.frobenius_norm_sq_eq_sum_normSq, ← Matrix.frobenius_norm_sq_eq_sum_normSq, hfrob]
  rw [← hfrob']
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)

end FrobeniusHelper

/-! ### Galerkin Approximation, Quadratic Bound, Multiplicativity, and Symmetries -/

section SpectralAndSymmetries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma starProjection_hilbertBasis_sub_norm_sq {ι : Type*}
    (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (hT : T.IsHilbertSchmidt) (S : Finset ι) :
    (T ∘L (Submodule.span ℂ (b '' (S : Set ι))).starProjection - T).hilbertSchmidtNorm =
      √((∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ S, ‖T (b i)‖ ^ 2) := by
  classical
  let W : Submodule ℂ H := Submodule.span ℂ (b '' (S : Set ι))
  let P : H →L[ℂ] H := W.starProjection
  have hsq : Summable (fun i : ι ↦ ‖T (b i)‖ ^ 2) := hT.summable_norm_sq_apply b
  have hnorm_i (i : ι) : ‖(T ∘L P - T) (b i)‖ ^ 2 = if i ∈ S then 0 else ‖T (b i)‖ ^ 2 := by
    have hPb : P (b i) = if i ∈ S then b i else 0 := by
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        exact (Submodule.starProjection_eq_self_iff (K := W)).2
          (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [ite_eq_right hi]
        refine (Submodule.starProjection_apply_eq_zero_iff (K := W)).2 fun v hv ↦ ?_
        change ⟪v, b i⟫_ℂ = 0
        refine Submodule.span_induction (p := fun w _ ↦ ⟪w, b i⟫_ℂ = 0) ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
        rintro _ ⟨j, hj, rfl⟩
        exact b.orthonormal.2 (ne_of_mem_of_not_mem hj hi)
    by_cases hi : i ∈ S
    · simp [sub_apply, comp_apply, hPb, hi]
    · simp [sub_apply, comp_apply, hPb, hi]
  have h1 := ((hT.comp_right P).sub hT).tsum_norm_sq_apply b
  simp_rw [hnorm_i] at h1
  have hsum_ite : Summable (fun i : ι ↦ if i ∈ S then (0 : ℝ) else ‖T (b i)‖ ^ 2) :=
    hsq.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> linarith [sq_nonneg ‖T (b i)‖])
  have hhs_fin : HasSum (fun i : ι ↦ if i ∈ S then ‖T (b i)‖ ^ 2 else 0)
      (∑ i ∈ S, ‖T (b i)‖ ^ 2) := by
    have hhs : HasSum (fun i : ι ↦ if i ∈ S then ‖T (b i)‖ ^ 2 else 0)
        (∑ i ∈ S, if i ∈ S then ‖T (b i)‖ ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
    rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at hhs
  have hadd : HasSum (fun i : ι ↦ ‖T (b i)‖ ^ 2)
      ((∑' i : ι, if i ∈ S then (0 : ℝ) else ‖T (b i)‖ ^ 2) + ∑ i ∈ S, ‖T (b i)‖ ^ 2) :=
    (hsum_ite.hasSum.add hhs_fin).congr_fun fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  have hts : (∑' i : ι, if i ∈ S then (0 : ℝ) else ‖T (b i)‖ ^ 2) =
      (∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ S, ‖T (b i)‖ ^ 2 := by linarith [hadd.unique hsq.hasSum]
  change (T ∘L P - T).hilbertSchmidtNorm = √((∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ S, ‖T (b i)‖ ^ 2)
  rw [← hts, h1, Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]

/-- **Finite-basis Galerkin matrix convergence for the Carleman determinant.** For any Hilbert basis
`b : HilbertBasis ι ℂ H` and any Hilbert–Schmidt operator `A : H →L[ℂ] H`, letting
`M_S = (⟪b i, A (b j)⟫)_{i, j ∈ S}`, we have
`(1 + M_S).det * exp(-M_S.trace) → A.carlemanDet` along `Finset ι`. -/
theorem tendsto_carlemanDet_matrix_hilbertBasis {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    Tendsto (fun S : Finset ι ↦
        ((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det *
          Complex.exp (-(Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).trace))
      atTop (𝓝 A.carlemanDet) := by
  classical
  let W : Finset ι → Submodule ℂ H := fun S ↦ Submodule.span ℂ (b '' (S : Set ι))
  let P : Finset ι → (H →L[ℂ] H) := fun S ↦ (W S).starProjection
  have hPS_fd (S : Finset ι) :
      FiniteDimensional ℂ (LinearMap.range (P S ∘L A ∘L P S).toLinearMap) := by
    have : FiniteDimensional ℂ (W S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
    refine finiteDimensional_range_of_le (W := W S) ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.starProjection_apply_mem (W S) _
  have hPS_tc (S : Finset ι) : (P S ∘L A ∘L P S).nuclearENorm < ∞ := nuc_lt_of_fd (hPS_fd S)
  have hPS_hs (S : Finset ι) : (P S ∘L A ∘L P S).IsHilbertSchmidt := hs_of_nuc_lt (hPS_tc S)
  have hP_norm (S : Finset ι) : ‖P S‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa using Submodule.norm_starProjection_apply_le _ x
  have hAP_lim : Tendsto (fun S : Finset ι ↦ (A ∘L P S - A).hilbertSchmidtNorm) atTop (𝓝 0) := by
    have hsq : Summable (fun i : ι ↦ ‖A (b i)‖ ^ 2) := hA.summable_norm_sq_apply b
    have htail_lim : Tendsto (fun S : Finset ι ↦ (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ S, ‖A (b i)‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' i, ‖A (b i)‖ ^ 2)).sub hsq.hasSum
      rwa [sub_self] at hsub
    have hsqrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp htail_lim
    rw [Real.sqrt_zero] at hsqrt_lim
    exact hsqrt_lim.congr fun S ↦ (starProjection_hilbertBasis_sub_norm_sq b hA S).symm
  have hPA_lim : Tendsto (fun S : Finset ι ↦ (P S ∘L A - A).hilbertSchmidtNorm) atTop (𝓝 0) := by
    have h1 := hA.adjoint
    have hsq : Summable (fun i : ι ↦ ‖adjoint A (b i)‖ ^ 2) := h1.summable_norm_sq_apply b
    have htail_lim : Tendsto (fun S : Finset ι ↦
        (∑' i, ‖adjoint A (b i)‖ ^ 2) - ∑ i ∈ S, ‖adjoint A (b i)‖ ^ 2) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' i, ‖adjoint A (b i)‖ ^ 2)).sub hsq.hasSum
      rwa [sub_self] at hsub
    have hsqrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp htail_lim
    rw [Real.sqrt_zero] at hsqrt_lim
    refine hsqrt_lim.congr fun S ↦ ?_
    have hPadj : adjoint (P S) = P S := by
      ext x
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [adjoint_inner_right]
      change ⟪(W S).starProjection y, x⟫_ℂ = ⟪y, (W S).starProjection x⟫_ℂ
      exact Submodule.inner_starProjection_left_eq_right (W S) y x
    have hnorm_adj : (P S ∘L A - A).hilbertSchmidtNorm =
        (adjoint A ∘L P S - adjoint A).hilbertSchmidtNorm := by
      rw [← hilbertSchmidtNorm_adjoint (P S ∘L A - A), map_sub, adjoint_comp, hPadj]
    dsimp only [Function.comp_apply]
    rw [hnorm_adj, starProjection_hilbertBasis_sub_norm_sq b h1 S]
  have hPAP_lim :
      Tendsto (fun S : Finset ι ↦ (P S ∘L A ∘L P S - A).hilbertSchmidtNorm) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ hilbertSchmidtNorm_nonneg _) (fun S ↦ ?_)
      (by simpa using hAP_lim.add hPA_lim)
    have hsplit : P S ∘L A ∘L P S - A = P S ∘L (A ∘L P S - A) + (P S ∘L A - A) := by
      ext x; simp [comp_apply, sub_apply]
    have h1 := ((hA.comp_right (P S)).sub hA).comp_left (P S)
    have hadd := hilbertSchmidtNorm_add_le (P S ∘L (A ∘L P S - A)) (P S ∘L A - A) b
      (h1.hilbertSchmidtEnergy_ne_top b)
    rw [← hsplit] at hadd
    have hcomp := (hs_norm_comp_left_le (P S) ((hA.comp_right (P S)).sub hA)).trans
      (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) (hP_norm S))
    linarith
  have hlim :=
    tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm hA (Eventually.of_forall hPS_hs) hPAP_lim
  refine hlim.congr fun S ↦ ?_
  rw [carlemanDet_eq_fredholmDet_mul_exp (hPS_tc S),
    fredholmDet_starProjection_comp_starProjection b A S]
  congr 2
  have h_tr_eq : (P S ∘L A ∘L P S).operatorTrace =
      (Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).trace := by
    have : FiniteDimensional ℂ (W S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
    let v : S → W S := fun i ↦ ⟨b i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
    have hv_on : Orthonormal ℂ v :=
      ⟨fun i ↦ b.orthonormal.1 i.1, fun i j hij ↦ b.orthonormal.2 fun h ↦ hij (Subtype.ext h)⟩
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := fun ⟨x, hx⟩ _ ↦
      Submodule.span_induction (p := fun x hx ↦ (⟨x, hx⟩ : W S) ∈ Submodule.span ℂ (Set.range v))
        (by rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun c _ _ ↦ Submodule.smul_mem _ c) hx
    let bS : OrthonormalBasis S ℂ (W S) := OrthonormalBasis.mk hv_on hspan
    have hbS_apply (i : S) : (bS i : H) = b i.1 := by simp [bS, v]
    have hb_ext : P S ∘L A ∘L P S =
        ∑ i : S, rankOne ℂ (bS i : H) (adjoint (P S ∘L A ∘L P S) (bS i : H)) := by
      ext x
      have hFPW : P S ((P S ∘L A ∘L P S) x) = (P S ∘L A ∘L P S) x :=
        (Submodule.starProjection_eq_self_iff (K := W S)).2 (Submodule.starProjection_apply_mem _ _)
      change (P S ∘L A ∘L P S) x = _
      rw [← hFPW]
      change (W S).starProjection ((P S ∘L A ∘L P S) x) = _
      rw [bS.starProjection_eq_sum_rankOne]
      simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_apply, adjoint_inner_left]
    have hsum_tr : ∀ t : Finset S,
        (∑ i ∈ t, rankOne ℂ (bS i : H) (adjoint (P S ∘L A ∘L P S) (bS i : H))).operatorTrace =
          ∑ i ∈ t, ⟪(bS i : H), (P S ∘L A ∘L P S) (bS i : H)⟫_ℂ ∧
        (∑ i ∈ t, rankOne ℂ (bS i : H) (adjoint (P S ∘L A ∘L P S) (bS i : H))) ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      intro t; induction t using Finset.induction_on with
      | empty => exact ⟨by simp [operatorTrace_def], Submodule.zero_mem _⟩
      | insert a t ha ih =>
        have hmem :=
          rankOne_mem_traceClass (𝕜 := ℂ) (bS a : H) (adjoint (P S ∘L A ∘L P S) (bS a : H))
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ⟨by rw [operatorTrace_add_of_mem_traceClass hmem ih.2, ih.1,
          operatorTrace_rankOne, adjoint_inner_left], Submodule.add_mem _ hmem ih.2⟩
    rw [hb_ext, (hsum_tr Finset.univ).1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbS_apply, comp_apply, comp_apply]
    have hPi : P S (b i.1) = b i.1 :=
      (Submodule.starProjection_eq_self_iff (K := W S)).2 (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
    have hPi_inner : ⟪b i.1, P S (A (b i.1))⟫_ℂ = ⟪b i.1, A (b i.1)⟫_ℂ := by
      have horth := Submodule.starProjection_inner_eq_zero (K := W S) (A (b i.1)) (b i.1)
        (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
      rw [← inner_conj_symm (A (b i.1) - P S (A (b i.1))) (b i.1), map_eq_zero, inner_sub_right,
        sub_eq_zero] at horth
      exact horth.symm
    rw [hPi, hPi_inner]
    rfl
  rw [h_tr_eq]

/-- **Quadratic exponential bound for the Carleman determinant.** For every Hilbert–Schmidt
operator `A : H →L[ℂ] H`, `‖A.carlemanDet‖ ≤ Real.exp ((1 / 2 : ℝ) * A.hilbertSchmidtNorm ^ 2)`. -/
theorem norm_carlemanDet_le_exp {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    ‖A.carlemanDet‖ ≤ Real.exp ((1 / 2 : ℝ) * A.hilbertSchmidtNorm ^ 2) := by
  classical
  let ι := (exists_hilbertBasis ℂ H).choose
  let b : HilbertBasis ι ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hlim_det := (tendsto_carlemanDet_matrix_hilbertBasis b hA).norm
  have hM_bound (S : Finset ι) :
      ‖((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det *
        Complex.exp (-(Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).trace)‖ ≤
        Real.exp ((1 / 2 : ℝ) * A.hilbertSchmidtNorm ^ 2) := by
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let M : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card S)) ℂ :=
      Matrix.reindex e e (Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ)
    have hdet_eq : ((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det =
        ((1 : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card S)) ℂ) + M).det := by
      rw [← Matrix.det_reindex_self e]
      congr 1
      ext i j
      simp [M, Matrix.reindex_apply, Matrix.one_apply]
    have htr_eq : (Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).trace = M.trace := by
      simpa [Matrix.trace, M, Matrix.reindex_apply] using
        (Fintype.sum_equiv e.symm (fun i ↦ (Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ) (e.symm i)
          (e.symm i)) (fun i ↦ ⟪b i, A (b i)⟫_ℂ) (fun _ ↦ rfl)).symm
    obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
    let T := star U * M * U
    have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
    have hT_det : ((1 : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card S)) ℂ) + M).det =
        ∏ i : Fin (Fintype.card S), (1 + T i i) := by
      have hid : star U * (1 + M) * U = 1 + T := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, T]
      have h1T_ut : (1 + T).IsUpperTriangular := by
        intro i j hij
        have hij' : i ≠ j := ne_of_gt hij
        rw [Matrix.add_apply, Matrix.one_apply_ne hij', zero_add]
        exact htri hij
      have hdet_mul_eq : (1 + M).det = (1 + T).det := by
        rw [← hid, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
          Matrix.det_one, one_mul]
      rw [hdet_mul_eq, Matrix.det_of_isUpperTriangular h1T_ut]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.one_apply_eq]
    have hM_tr : M.trace = ∑ i : Fin (Fintype.card S), T i i := by
      simpa [pow_one, T] using
        Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU htri 1
    have hexp_prod : Complex.exp (-M.trace) =
        ∏ i : Fin (Fintype.card S), Complex.exp (-T i i) := by
      rw [hM_tr, ← Finset.sum_neg_distrib, Complex.exp_sum]
    have hnorm_prod : ‖((1 : Matrix S S ℂ) + Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).det *
        Complex.exp (-(Matrix.of fun i j : S ↦ ⟪b i, A (b j)⟫_ℂ).trace)‖ =
        ∏ i : Fin (Fintype.card S), ‖(1 + T i i) * Complex.exp (-T i i)‖ := by
      rw [hdet_eq, htr_eq, hT_det, hexp_prod, norm_mul, norm_prod, norm_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ (norm_mul _ _).symm
    have hnorm_le_prod : ∏ i : Fin (Fintype.card S), ‖(1 + T i i) * Complex.exp (-T i i)‖ ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin (Fintype.card S), ‖T i i‖ ^ 2) := by
      calc ∏ i : Fin (Fintype.card S), ‖(1 + T i i) * Complex.exp (-T i i)‖
          ≤ ∏ i : Fin (Fintype.card S), Real.exp ((1 / 2 : ℝ) * ‖T i i‖ ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ one_add_exp_neg_scalar_norm_le (T i i)
        _ = Real.exp (∑ i : Fin (Fintype.card S), (1 / 2 : ℝ) * ‖T i i‖ ^ 2) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp ((1 / 2 : ℝ) * ∑ i : Fin (Fintype.card S), ‖T i i‖ ^ 2) := by
            rw [← Finset.mul_sum]
    have hdiag_le_frob :
        ∑ i : Fin (Fintype.card S), ‖T i i‖ ^ 2 ≤
          ∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card S), Complex.normSq (M i j) := by
      have hsum := frobenius_diag_sum_norm_sq_conj_unitary U M hU
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hsum
      exact (Complex.normSq_eq_norm_sq _).symm
    have hfrob_le_hs :
        (∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card S), Complex.normSq (M i j)) ≤
          A.hilbertSchmidtNorm ^ 2 := by
      have hreind : ∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card S), Complex.normSq (M i j) =
          ∑ i : S, ∑ j : S, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 := by
        have h1 : (∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card S), Complex.normSq (M i j)) =
            ∑ i : S, ∑ j : S, Complex.normSq (⟪b i, A (b j)⟫_ℂ) := by
          rw [← Fintype.sum_equiv e.symm]
          intro i
          rw [← Fintype.sum_equiv e.symm]
          intro j
          simp [M, Matrix.reindex_apply]
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.normSq_eq_norm_sq]
      rw [hreind]
      have hcol (j : S) : ∑ i : S, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 ≤ ‖A (b j)‖ ^ 2 := by
        have hpars : HasSum (fun i : ι ↦ ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) (‖A (b j)‖ ^ 2) := by
          have h := b.hasSum_inner_mul_inner (A (b j)) (A (b j))
          have hr : HasSum (fun i : ι ↦ (⟪A (b j), b i⟫_ℂ * ⟪b i, A (b j)⟫_ℂ).re)
              (⟪A (b j), A (b j)⟫_ℂ).re := Complex.reCLM.hasSum h
          have hre_eq : (⟪A (b j), A (b j)⟫_ℂ).re = ‖A (b j)‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K]
            norm_cast
          rw [hre_eq] at hr
          refine hr.congr_fun fun i ↦ ?_
          have hconj : ⟪A (b j), b i⟫_ℂ = starRingEnd ℂ ⟪b i, A (b j)⟫_ℂ :=
            (inner_conj_symm _ _).symm
          rw [hconj, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hfin_eq : (∑ i : S, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) =
            ∑ i ∈ (S : Finset ι), ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 :=
          Finset.sum_coe_sort S (fun i ↦ ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2)
        rw [hfin_eq]
        exact (hpars.summable.sum_le_tsum (S : Finset ι) fun _ _ ↦ sq_nonneg _).trans_eq
          hpars.tsum_eq
      have hsum_j : ∑ j : S, ‖A (b j)‖ ^ 2 ≤ A.hilbertSchmidtNorm ^ 2 := by
        have hsq := hA.summable_norm_sq_apply b
        have hfin_eq : (∑ j : S, ‖A (b j)‖ ^ 2) = ∑ j ∈ (S : Finset ι), ‖A (b j)‖ ^ 2 :=
          Finset.sum_coe_sort S (fun j ↦ ‖A (b j)‖ ^ 2)
        rw [hfin_eq, ← hA.tsum_norm_sq_apply b]
        exact hsq.sum_le_tsum (S : Finset ι) fun _ _ ↦ sq_nonneg _
      calc ∑ i : S, ∑ j : S, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2
          = ∑ j : S, ∑ i : S, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
        _ ≤ ∑ j : S, ‖A (b j)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
        _ ≤ A.hilbertSchmidtNorm ^ 2 := hsum_j
    rw [hnorm_prod]
    exact hnorm_le_prod.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (hdiag_le_frob.trans hfrob_le_hs) (by positivity)))
  exact le_of_tendsto_of_tendsto hlim_det tendsto_const_nhds (Eventually.of_forall hM_bound)

/-- **Carleman multiplicativity formula.** For any two Hilbert–Schmidt operators
`A, B : H →L[ℂ] H`, `A ∘L B` is trace-class and
`det₂(I + A) * det₂(I + B) = det₂((I + A)(I + B)) * exp(tr(A ∘L B))`. -/
theorem carlemanDet_mul_formula {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    A.carlemanDet * B.carlemanDet =
      (A + B + A ∘L B).carlemanDet * Complex.exp ((A ∘L B).operatorTrace) := by
  classical
  obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_hilbertSchmidtNorm hA
  obtain ⟨G, hG_fd, hG_lim⟩ := exists_finiteRank_tendsto_hilbertSchmidtNorm hB
  have hF_fin (n : ℕ) := nuc_lt_of_fd (hF_fd n)
  have hG_fin (n : ℕ) := nuc_lt_of_fd (hG_fd n)
  have hF_hs (n : ℕ) := hs_of_nuc_lt (hF_fin n)
  have hG_hs (n : ℕ) := hs_of_nuc_lt (hG_fin n)
  have hAB_hs : (A + B + A ∘L B).IsHilbertSchmidt := (hA.add hB).add (hB.comp_left A)
  have hFG_hs (n : ℕ) : (F n + G n + F n ∘L G n).IsHilbertSchmidt :=
    ((hF_hs n).add (hG_hs n)).add ((hG_hs n).comp_left (F n))
  have hFG_fin (n : ℕ) : (F n + G n + F n ∘L G n).nuclearENorm < ∞ :=
    nuc_add_lt (nuc_add_lt (hF_fin n) (hG_fin n))
      ((nuc_comp_left_le (F n) (G n)).trans_lt (ENNReal.mul_lt_top eNorm_lt_top (hG_fin n)))
  have hG_hs_bdd : ∀ᶠ n in atTop, (G n).hilbertSchmidtNorm ≤ B.hilbertSchmidtNorm + 1 := by
    filter_upwards [hG_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    let b := (exists_hilbertBasis ℂ H).choose_spec.choose
    have hadd := hilbertSchmidtNorm_add_le (G n - B) B b
      ((hG_hs n |>.sub hB).hilbertSchmidtEnergy_ne_top b)
    rw [show G n - B + B = G n by abel] at hadd
    linarith
  have hFG_lim : Tendsto (fun n ↦
      ((F n + G n + F n ∘L G n) - (A + B + A ∘L B)).hilbertSchmidtNorm) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n ↦
        ((F n - A).hilbertSchmidtNorm + (G n - B).hilbertSchmidtNorm) +
          ((F n - A).hilbertSchmidtNorm * (B.hilbertSchmidtNorm + 1) +
            ‖A‖ * (G n - B).hilbertSchmidtNorm)) atTop (𝓝 0) := by
      have h1 := hF_lim.add hG_lim
      have h2 := (hF_lim.mul_const (B.hilbertSchmidtNorm + 1)).add (hG_lim.const_mul ‖A‖)
      simpa using h1.add h2
    refine squeeze_zero_norm' (a := fun n ↦
        ((F n - A).hilbertSchmidtNorm + (G n - B).hilbertSchmidtNorm) +
          ((F n - A).hilbertSchmidtNorm * (B.hilbertSchmidtNorm + 1) +
            ‖A‖ * (G n - B).hilbertSchmidtNorm)) ?_ hbound_lim
    filter_upwards [hG_hs_bdd] with n hGn
    rw [Real.norm_of_nonneg (hilbertSchmidtNorm_nonneg _)]
    let b := (exists_hilbertBasis ℂ H).choose_spec.choose
    rw [show (F n + G n + F n ∘L G n) - (A + B + A ∘L B) =
      ((F n - A) + (G n - B)) + ((F n - A) ∘L G n + A ∘L (G n - B)) by ext x; simp; abel]
    have h1 := (hF_hs n |>.sub hA).hilbertSchmidtEnergy_ne_top b
    have h3 := (((hF_hs n |>.sub hA).comp_right (G n)).hilbertSchmidtEnergy_ne_top b)
    have ha1 := hilbertSchmidtNorm_add_le ((F n - A) + (G n - B))
      ((F n - A) ∘L G n + A ∘L (G n - B)) b
      (((hF_hs n |>.sub hA).add (hG_hs n |>.sub hB)).hilbertSchmidtEnergy_ne_top b)
    have ha2 := hilbertSchmidtNorm_add_le (F n - A) (G n - B) b h1
    have ha3 := hilbertSchmidtNorm_add_le ((F n - A) ∘L G n) (A ∘L (G n - B)) b h3
    have hc1 := hs_norm_comp_right_le (hF_hs n |>.sub hA) (G n)
    have hGn_op : ‖G n‖ ≤ (G n).hilbertSchmidtNorm := norm_le_hs (hG_hs n)
    have hc1' : ((F n - A) ∘L G n).hilbertSchmidtNorm ≤
        (F n - A).hilbertSchmidtNorm * (B.hilbertSchmidtNorm + 1) :=
      hc1.trans (mul_le_mul_of_nonneg_left (hGn_op.trans hGn) (hilbertSchmidtNorm_nonneg _))
    have hc2 := hs_norm_comp_left_le A (hG_hs n |>.sub hB)
    linarith
  have htr_lim : Tendsto (fun n ↦ (F n ∘L G n).operatorTrace) atTop
      (𝓝 (A ∘L B).operatorTrace) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : Tendsto (fun n ↦
        (F n - A).hilbertSchmidtNorm * (B.hilbertSchmidtNorm + 1) +
          A.hilbertSchmidtNorm * (G n - B).hilbertSchmidtNorm) atTop (𝓝 0) := by
      simpa using (hF_lim.mul_const (B.hilbertSchmidtNorm + 1)).add
        (hG_lim.const_mul A.hilbertSchmidtNorm)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hG_hs_bdd] with n hGn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hFG_mem := (hF_hs n).comp_mem_traceClass (hG_hs n)
    have hAB_mem := hA.comp_mem_traceClass hB
    have htr_sub : (F n ∘L G n).operatorTrace - (A ∘L B).operatorTrace =
        (F n ∘L G n - A ∘L B).operatorTrace := by
      rw [sub_eq_add_neg, ← operatorTrace_neg,
        ← operatorTrace_add_of_mem_traceClass hFG_mem (Submodule.neg_mem _ hAB_mem),
        ← sub_eq_add_neg]
    rw [htr_sub, show F n ∘L G n - A ∘L B = (F n - A) ∘L G n + A ∘L (G n - B) by ext x; simp]
    have h1 := ((hF_hs n |>.sub hA).comp_mem_traceClass (hG_hs n))
    have h2 := hA.comp_mem_traceClass (hG_hs n |>.sub hB)
    rw [operatorTrace_add_of_mem_traceClass h1 h2]
    refine (norm_add_le _ _).trans ?_
    have hn1 := (norm_operatorTrace_le_nuclearENorm h1).trans
      (hs_comp_toReal (hF_hs n |>.sub hA) (hG_hs n))
    have hn2 := (norm_operatorTrace_le_nuclearENorm h2).trans
      (hs_comp_toReal hA (hG_hs n |>.sub hB))
    have hm1 : (F n - A).hilbertSchmidtNorm * (G n).hilbertSchmidtNorm ≤
        (F n - A).hilbertSchmidtNorm * (B.hilbertSchmidtNorm + 1) :=
      mul_le_mul_of_nonneg_left hGn (hilbertSchmidtNorm_nonneg _)
    linarith
  have hlhs := (tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm hA (Eventually.of_forall hF_hs)
    hF_lim).mul (tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm hB
      (Eventually.of_forall hG_hs) hG_lim)
  have hrhs := (tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm hAB_hs
    (Eventually.of_forall hFG_hs) hFG_lim).mul
      (Complex.continuous_exp.continuousAt.tendsto.comp htr_lim)
  refine tendsto_nhds_unique (hlhs.congr fun n ↦ ?_) hrhs
  dsimp only [Function.comp_apply]
  rw [carlemanDet_eq_fredholmDet_mul_exp (hF_fin n),
    carlemanDet_eq_fredholmDet_mul_exp (hG_fin n),
    carlemanDet_eq_fredholmDet_mul_exp (hFG_fin n)]
  have htr_FG : (F n + G n + F n ∘L G n).operatorTrace =
      (F n).operatorTrace + (G n).operatorTrace + (F n ∘L G n).operatorTrace := by
    have hm1 := mem_traceClass_of_lt (hF_fin n)
    have hm2 := mem_traceClass_of_lt (hG_fin n)
    have hm3 := (hF_hs n).comp_mem_traceClass (hG_hs n)
    rw [operatorTrace_add_of_mem_traceClass (Submodule.add_mem _ hm1 hm2) hm3,
      operatorTrace_add_of_mem_traceClass hm1 hm2]
  rw [htr_FG]
  have hdet_mul := fredholmDet_mul_formula (hF_fin n) (hG_fin n)
  calc (F n).fredholmDet * Complex.exp (-(F n).operatorTrace) *
        ((G n).fredholmDet * Complex.exp (-(G n).operatorTrace))
      = ((F n).fredholmDet * (G n).fredholmDet) *
          (Complex.exp (-(F n).operatorTrace) * Complex.exp (-(G n).operatorTrace)) := by ring
    _ = (F n + G n + F n ∘L G n).fredholmDet *
          (Complex.exp (-(F n).operatorTrace) * Complex.exp (-(G n).operatorTrace)) := by
        rw [hdet_mul]
    _ = (F n + G n + F n ∘L G n).fredholmDet *
          (Complex.exp (-((F n).operatorTrace + (G n).operatorTrace +
            (F n ∘L G n).operatorTrace)) *
            Complex.exp ((F n ∘L G n).operatorTrace)) := by
        congr 1
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
    _ = _ := by ring

/-- **Invertibility criterion for the Carleman determinant.** For every Hilbert–Schmidt operator
`A : H →L[ℂ] H`, `1 + A` is invertible in `H →L[ℂ] H` if and only if `A.carlemanDet ≠ 0`. -/
theorem isUnit_one_add_iff_carlemanDet_ne_zero {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    IsUnit (1 + A) ↔ A.carlemanDet ≠ 0 := by
  classical
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hdet_eq : A.carlemanDet = A.carlemanRemainder.fredholmDet :=
    carlemanDet_eq_fredholmDet_of_isHilbertSchmidt hA
  have hrem_eq : 1 + A.carlemanRemainder = (1 + A) ∘L NormedSpace.exp (-A) := by
    rw [carlemanRemainder_def]; ext x; simp
  have hexp_unit : IsUnit (NormedSpace.exp (-A)) := by
    refine ⟨⟨NormedSpace.exp (-A), NormedSpace.exp A, ?_, ?_⟩, rfl⟩
    · rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]
    · rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
        NormedSpace.exp_zero]
  rw [hdet_eq, ← isUnit_one_add_iff_fredholmDet_ne_zero (carlemanRemainder_nuclearENorm_lt_top hA),
    hrem_eq, ← mul_eq_comp]
  exact hexp_unit.mul_right_iff.symm

/-- **Adjoint conjugation of the Carleman determinant.** For every bounded operator
`A : H →L[ℂ] H`, `(adjoint A).carlemanDet = starRingEnd ℂ A.carlemanDet`. -/
@[simp]
theorem carlemanDet_adjoint (A : H →L[ℂ] H) :
    (adjoint A).carlemanDet = starRingEnd ℂ A.carlemanDet := by
  classical
  by_cases hA : A.IsHilbertSchmidt
  · have hA_adj : (adjoint A).IsHilbertSchmidt := (isHilbertSchmidt_adjoint_iff A).2 hA
    obtain ⟨F, hF_fd, hF_lim⟩ := exists_finiteRank_tendsto_hilbertSchmidtNorm hA
    have hF_fin (n : ℕ) := nuc_lt_of_fd (hF_fd n)
    have hF_hs (n : ℕ) := hs_of_nuc_lt (hF_fin n)
    have hF_adj_fin (n : ℕ) : (adjoint (F n)).nuclearENorm < ∞ := by
      rw [nuclearENorm_adjoint]; exact hF_fin n
    have hF_adj_hs (n : ℕ) : (adjoint (F n)).IsHilbertSchmidt :=
      (isHilbertSchmidt_adjoint_iff (F n)).2 (hF_hs n)
    have hF_adj_lim : Tendsto (fun n ↦ (adjoint (F n) - adjoint A).hilbertSchmidtNorm)
        atTop (𝓝 0) :=
      hF_lim.congr fun n ↦ by rw [← map_sub, hilbertSchmidtNorm_adjoint]
    have hlhs := tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm hA_adj
      (Eventually.of_forall hF_adj_hs) hF_adj_lim
    have hrhs := Complex.continuous_conj.continuousAt.tendsto.comp
      (tendsto_carlemanDet_of_tendsto_hilbertSchmidtNorm hA (Eventually.of_forall hF_hs) hF_lim)
    refine tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [carlemanDet_eq_fredholmDet_mul_exp (hF_fin n),
      carlemanDet_eq_fredholmDet_mul_exp (hF_adj_fin n),
      fredholmDet_adjoint, operatorTrace_adjoint, Complex.star_def, map_mul,
      ← Complex.exp_conj, map_neg]
  · have hA_adj : ¬ (adjoint A).IsHilbertSchmidt := by rwa [isHilbertSchmidt_adjoint_iff]
    rw [carlemanDet_of_not_isHilbertSchmidt hA,
      carlemanDet_of_not_isHilbertSchmidt hA_adj, map_zero]

/-- **Unitary conjugation invariance of the Carleman determinant.** For any linear isometry
equivalence `U : H ≃ₗᵢ[ℂ] H` and `A : H →L[ℂ] H`, conjugating `A` by `U` leaves
`carlemanDet` unchanged. -/
theorem carlemanDet_conj_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).carlemanDet = A.carlemanDet := by
  classical
  let uL : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let uR : H →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  change (uL ∘L A ∘L uR).carlemanDet = A.carlemanDet
  have hback : A = uR ∘L (uL ∘L A ∘L uR) ∘L uL := by ext x; simp [uL, uR]
  by_cases hA : A.IsHilbertSchmidt
  · have hUAU : (uL ∘L A ∘L uR).IsHilbertSchmidt := (hA.comp_left uL).comp_right uR
    have heq_det : (uL ∘L A ∘L uR).carlemanDet = (uL ∘L A ∘L uR).carlemanRemainder.fredholmDet :=
      carlemanDet_eq_fredholmDet_of_isHilbertSchmidt hUAU
    have hA_det : A.carlemanDet = A.carlemanRemainder.fredholmDet :=
      carlemanDet_eq_fredholmDet_of_isHilbertSchmidt hA
    have hrem_conj : (uL ∘L A ∘L uR).carlemanRemainder = uL ∘L A.carlemanRemainder ∘L uR := by
      let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
      let Ψ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
        { toFun := fun T ↦ uL ∘L T ∘L uR
          map_add' := fun S T ↦ by ext x; simp
          map_smul' := fun c T ↦ by ext x; simp
          cont := (ContinuousLinearMap.compL ℂ H H H uL).continuous.comp
            ((ContinuousLinearMap.compL ℂ H H H).flip uR).continuous }
      have hpow_conj (k : ℕ) : (-(uL ∘L A ∘L uR)) ^ k = uL ∘L ((-A) ^ k) ∘L uR := by
        induction k with
        | zero => ext x; simp [uL, uR]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, mul_eq_comp, mul_eq_comp]
          ext x; simp [uL, uR]
      have hhas1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-(uL ∘L A ∘L uR))
      have hhas2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (-(uL ∘L A ∘L uR)) ^ k)
          (Ψ (NormedSpace.exp (-A))) := by
        refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-A)).mapL
          (Ψ.restrictScalars ℚ)).congr_fun fun k ↦ ?_
        rw [map_smul, ContinuousLinearMap.coe_restrictScalars', hpow_conj k]
        rfl
      have hexp_eq : NormedSpace.exp (-(uL ∘L A ∘L uR)) = uL ∘L NormedSpace.exp (-A) ∘L uR :=
        hhas1.unique hhas2
      rw [carlemanRemainder_def, carlemanRemainder_def, hexp_eq]
      ext x; simp [uL, uR]
    rw [heq_det, hA_det, hrem_conj]
    exact fredholmDet_conj_linearIsometryEquiv U A.carlemanRemainder
  · have hUAU : ¬ (uL ∘L A ∘L uR).IsHilbertSchmidt := fun h ↦ by
      apply hA; rw [hback]; exact (h.comp_left uR).comp_right uL
    rw [carlemanDet_of_not_isHilbertSchmidt hA, carlemanDet_of_not_isHilbertSchmidt hUAU]

end SpectralAndSymmetries

/-! ### Infinite-Dimensional Non-Trace-Class Hilbert–Schmidt Witnesses -/

section Witnesses

private lemma harmonicInv_antitone : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) :=
  fun _ _ hij ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

private lemma summable_norm_sq_harmonicInv :
    Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ)⁻¹)‖ ^ 2) := by
  have hs := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine hs.congr fun n ↦ ?_
  rw [norm_inv, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
    Complex.norm_natCast, one_div, inv_pow]

private lemma not_summable_norm_harmonicInv :
    ¬ Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ)⁻¹)‖) := by
  intro hs
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (hs.congr fun n ↦ ?_))
  rw [norm_inv, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
    Complex.norm_natCast, one_div]

/-- **Non-vacuity witness: non-trace-class Hilbert–Schmidt operator with positive `carlemanDet`.**
On `ℓ²(ℕ, ℂ)`, the diagonal operator with entries `(n + 1)⁻¹` has infinite rank, is
Hilbert–Schmidt, is not trace-class (`A.nuclearENorm = ∞`), has invertible `1 + A`, and has
nonzero `A.carlemanDet ≠ 0`. -/
theorem exists_infiniteRank_isHilbertSchmidt_not_traceClass_carlemanDet_pos :
    ∃ A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      A.IsHilbertSchmidt ∧
      A.nuclearENorm = ∞ ∧
      IsUnit (1 + A) ∧
      A.carlemanDet ≠ 0 := by
  let d := lp.ofAntitone ℂ harmonicInv_antitone
  let A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hc_eq (n : ℕ) : d n = ((n + 1 : ℂ)⁻¹) := by simp [d, lp.ofAntitone_apply]
  have hA_diag (n : ℕ) : A (b n) = ((n + 1 : ℂ)⁻¹) • b n := by
    rw [hb]; dsimp only [A]
    rw [lp.diagonalCLM_single, hc_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hA_hs : A.IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top A b]
    exact (hilbertSchmidtEnergy_ne_top_iff_summable A b).2
      (summable_norm_sq_harmonicInv.congr fun n ↦ by
        rw [hA_diag, norm_smul, b.orthonormal.1 n, mul_one])
  have hA_not_tc : A.nuclearENorm = ∞ := by
    refine top_unique (le_of_not_gt fun hlt ↦ ?_)
    have hmem := mem_traceClass_of_lt hlt
    have hsum := summable_norm_inner_apply_of_mem_traceClass hmem b
    refine not_summable_norm_harmonicInv (hsum.congr fun n ↦ ?_)
    rw [hA_diag, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]
    simp
  have hinf_rank : ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b n ∈ LinearMap.range A.toLinearMap :=
      ⟨((n + 1 : ℂ)) • b n, by
        rw [coe_coe, map_smul, hA_diag, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ (⟨b n, hmem n⟩ : LinearMap.range A.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
        b.orthonormal.linearIndependent
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  have hunit : IsUnit (1 + A) := by
    have hmem_inv : Memℓp (fun n : ℕ ↦ (1 + (n + 1 : ℂ)⁻¹)⁻¹) ∞ := by
      refine memℓp_infty_iff.2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
      have hre : 1 ≤ 1 + ((n : ℝ) + 1)⁻¹ :=
        le_add_of_nonneg_right (by positivity)
      have hnorm : ‖1 + (n + 1 : ℂ)⁻¹‖ = 1 + ((n : ℝ) + 1)⁻¹ := by
        rw [show (1 + (n + 1 : ℂ)⁻¹ : ℂ) = ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_inv, hnorm]
      exact inv_le_one_of_one_le₀ hre
    let u_seq : ℓ^∞(ℕ, ℂ) := ⟨fun n ↦ (1 + (n + 1 : ℂ)⁻¹)⁻¹, hmem_inv⟩
    let U := lp.diagonalCLM (p := 2) u_seq
    have h1A_eq : 1 + A = lp.diagonalCLM (p := 2) (1 + d) := by
      rw [lp.diagonalCLM_add, lp.diagonalCLM_one]; rfl
    have hmul1 : (1 + d) * u_seq = 1 := by
      ext n
      change (1 + d n) * (1 + (n + 1 : ℂ)⁻¹)⁻¹ = 1
      rw [hc_eq]
      have hne : (1 + (n + 1 : ℂ)⁻¹ : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        have hpos : (0 : ℝ) < ((n + 1 : ℂ)⁻¹).re := by
          rw [show (n + 1 : ℂ)⁻¹ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]
          positivity
        linarith
      exact mul_inv_cancel₀ hne
    have hmul2 : u_seq * (1 + d) = 1 := mul_comm (1 + d) u_seq ▸ hmul1
    refine ⟨⟨1 + A, U, ?_, ?_⟩, rfl⟩
    · rw [h1A_eq]
      ext x i
      rw [mul_eq_comp, comp_apply]
      change (lp.diagonalCLM (p := 2) (1 + d) (U x) : ℕ → ℂ) i =
        (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) x i
      rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, ← mul_assoc,
        show (1 + d) i * u_seq i = ((1 + d) * u_seq) i from rfl, hmul1]
      simp
    · rw [h1A_eq]
      ext x i
      rw [mul_eq_comp, comp_apply]
      change (U (lp.diagonalCLM (p := 2) (1 + d) x) : ℕ → ℂ) i =
        (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) x i
      rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, ← mul_assoc,
        show u_seq i * (1 + d) i = (u_seq * (1 + d)) i from rfl, hmul2]
      simp
  exact ⟨A, hinf_rank, hA_hs, hA_not_tc, hunit,
    (isUnit_one_add_iff_carlemanDet_ne_zero hA_hs).1 hunit⟩

/-- **Sharpness witness: non-trace-class Hilbert–Schmidt operator with vanishing `carlemanDet`.**
There exists an infinite-rank Hilbert–Schmidt operator `A` on `ℓ²(ℕ, ℂ)` that is not trace-class
(`A.nuclearENorm = ∞`), such that `¬ IsUnit (1 + A)` and `A.carlemanDet = 0`. -/
theorem exists_infiniteRank_isHilbertSchmidt_carlemanDet_eq_zero :
    ∃ A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
      A.IsHilbertSchmidt ∧
      A.nuclearENorm = ∞ ∧
      ¬ IsUnit (1 + A) ∧
      A.carlemanDet = 0 := by
  let d := lp.ofAntitone ℂ harmonicInv_antitone
  let A₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := (b.repr_symm_single n).symm
  have hc_eq (n : ℕ) : d n = ((n + 1 : ℂ)⁻¹) := by simp [d, lp.ofAntitone_apply]
  have hA₀_diag (n : ℕ) : A₀ (b n) = ((n + 1 : ℂ)⁻¹) • b n := by
    rw [hb]; dsimp only [A₀]
    rw [lp.diagonalCLM_single, hc_eq, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  have hA₀_hs : A₀.IsHilbertSchmidt := by
    rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top A₀ b]
    exact (hilbertSchmidtEnergy_ne_top_iff_summable A₀ b).2
      (summable_norm_sq_harmonicInv.congr fun n ↦ by
        rw [hA₀_diag, norm_smul, b.orthonormal.1 n, mul_one])
  have hA₀_not_tc : A₀.nuclearENorm = ∞ := by
    refine top_unique (le_of_not_gt fun hlt ↦ ?_)
    have hmem := mem_traceClass_of_lt hlt
    have hsum := summable_norm_inner_apply_of_mem_traceClass hmem b
    refine not_summable_norm_harmonicInv (hsum.congr fun n ↦ ?_)
    rw [hA₀_diag, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]
    simp
  let A : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := A₀ - (2 : ℂ) • rankOne ℂ (b 0) (b 0)
  have hA_diag_zero : A (b 0) = (-1 : ℂ) • b 0 := by
    change A₀ (b 0) - (2 : ℂ) • (rankOne ℂ (b 0) (b 0)) (b 0) = (-1 : ℂ) • b 0
    rw [hA₀_diag 0, rankOne_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
    norm_num; module
  have hA_diag_succ (n : ℕ) : A (b (n + 1)) = (((n + 1 : ℕ) + 1 : ℂ)⁻¹) • b (n + 1) := by
    change A₀ (b (n + 1)) - (2 : ℂ) • (rankOne ℂ (b 0) (b 0)) (b (n + 1)) = _
    rw [hA₀_diag (n + 1), rankOne_apply, b.orthonormal.2 (Nat.zero_ne_add_one n)]
    simp
  have hrk_tc : ((2 : ℂ) • rankOne ℂ (b 0) (b 0)).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul, nuclearENorm_rankOne]
    exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
  have hhs : A.IsHilbertSchmidt := hA₀_hs.sub (hs_of_nuc_lt hrk_tc)
  have hnot_tc : A.nuclearENorm = ∞ := by
    refine top_unique (le_of_not_gt fun hlt ↦ ?_)
    have hA0_lt : A₀.nuclearENorm < ∞ := by
      rw [show A₀ = A + (2 : ℂ) • rankOne ℂ (b 0) (b 0) by ext x; simp [A]]
      exact nuc_add_lt hlt hrk_tc
    exact absurd hA0_lt (by rw [hA₀_not_tc]; exact lt_irrefl ∞)
  have hinf_rank : ¬ FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := fun _ ↦ by
    have hmem (n : ℕ) : b (n + 1) ∈ LinearMap.range A.toLinearMap :=
      ⟨(((n + 1 : ℕ) + 1 : ℂ)) • b (n + 1), by
        rw [coe_coe, map_smul, hA_diag_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩
    have hli : LinearIndependent ℂ
        (fun n : ℕ ↦ (⟨b (n + 1), hmem n⟩ : LinearMap.range A.toLinearMap)) :=
      LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype
        (b.orthonormal.linearIndependent.comp Nat.succ Nat.succ_injective)
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  have hnot_unit : ¬ IsUnit (1 + A) := fun ⟨u, hu_eq⟩ ↦ by
    have hzero_b0 : (1 + A) (b 0) = 0 := by
      change b 0 + A (b 0) = 0; rw [hA_diag_zero]; simp
    have hb0_eq : b 0 = 0 := by
      calc b 0 = u.inv ((u : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (b 0)) :=
            (congrArg (fun L : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) ↦ L (b 0)) u.inv_val).symm
        _ = u.inv ((1 + A) (b 0)) := by rw [hu_eq]
        _ = 0 := by rw [hzero_b0, map_zero]
    have hb0_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
    rw [hb0_eq, norm_zero] at hb0_norm; norm_num at hb0_norm
  have hdet0 : A.carlemanDet = 0 := by
    by_contra hne
    exact hnot_unit ((isUnit_one_add_iff_carlemanDet_ne_zero hhs).2 hne)
  exact ⟨A, hinf_rank, hhs, hnot_tc, hnot_unit, hdet0⟩

end Witnesses

end ContinuousLinearMap
