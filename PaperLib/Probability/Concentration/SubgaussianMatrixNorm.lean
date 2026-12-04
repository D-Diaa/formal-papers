module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.InnerProductSpace.BilinearNet
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Sub-Gaussian Random Matrix Spectral Norm Concentration

This module establishes Vershynin's $\varepsilon$-net tail bound for the Euclidean ($\ell^2$)
operator norm of real random matrices with sub-Gaussian bilinear forms, proved entirely under
standard Lean axioms on top of `TauCeti`'s sphere covering and bilinear net operator-norm bounds.

## Main declarations

- **Sub-Gaussian spectral norm tail inequality**:
  `ProbabilityTheory.measureReal_l2_opNorm_ge_le_of_bilinear_subgaussian` establishes a
  non-asymptotic exponential tail bound on `‖A ω‖` whenever every unit bilinear form
  $\langle x, A(\omega) y \rangle$ is sub-Gaussian with variance proxy $K^2$.
- **Non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.subgaussianMatrixNorm_rademacher_bilinear_witness` and
  `ProbabilityTheory.subgaussianMatrixNorm_dimension_scaling_witness`.
-/

public section

open Filter MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

section SubgaussianMatrixTail

private lemma bilinear_abs_tail_le {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    [DecidableEq n] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Matrix m n ℝ}
    {x : EuclideanSpace ℝ m} {y : EuclideanSpace ℝ n} {K : ℝ}
    (hSub : HasSubgaussianMGF (fun ω ↦ inner ℝ x ((A ω).toEuclideanLin y))
      (Real.toNNReal (K ^ 2)) P)
    {M : ℝ} (hM : 0 ≤ M) :
    P.real {ω | M ≤ |inner ℝ x ((A ω).toEuclideanLin y)|} ≤
      2 * Real.exp (-M ^ 2 / (2 * K ^ 2)) := by
  let Z : Ω → ℝ := fun ω ↦ inner ℝ x ((A ω).toEuclideanLin y)
  have hSubset : {ω | M ≤ |Z ω|} ⊆ {ω | M ≤ Z ω} ∪ {ω | M ≤ -Z ω} := by
    intro ω hω
    rcases le_abs.mp (show M ≤ |Z ω| from hω) with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr hneg
  have hPos : P.real {ω | M ≤ Z ω} ≤ Real.exp (-M ^ 2 / (2 * K ^ 2)) := by
    have h := hSub.measure_ge_le hM
    rwa [Real.coe_toNNReal (K ^ 2) (sq_nonneg K)] at h
  have hNeg : P.real {ω | M ≤ -Z ω} ≤ Real.exp (-M ^ 2 / (2 * K ^ 2)) := by
    have h := hSub.neg.measure_ge_le hM
    rwa [Real.coe_toNNReal (K ^ 2) (sq_nonneg K)] at h
  calc
    P.real {ω | M ≤ |Z ω|}
      ≤ P.real ({ω | M ≤ Z ω} ∪ {ω | M ≤ -Z ω}) := measureReal_mono hSubset
    _ ≤ P.real {ω | M ≤ Z ω} + P.real {ω | M ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-M ^ 2 / (2 * K ^ 2)) + Real.exp (-M ^ 2 / (2 * K ^ 2)) := add_le_add hPos hNeg
    _ = 2 * Real.exp (-M ^ 2 / (2 * K ^ 2)) := by ring

private lemma subgaussian_matrix_exponent_le (m n : ℕ) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ((m : ℝ) + (n : ℝ)) * Real.log 9 +
      (-(Real.sqrt (2 * Real.log 9 + 2) * K *
        (Real.sqrt m + Real.sqrt n + δ)) ^ 2 / (2 * K ^ 2)) ≤ -δ ^ 2 := by
  have hLogNonneg : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hConstSq : (Real.sqrt (2 * Real.log 9 + 2)) ^ 2 = 2 * Real.log 9 + 2 :=
    Real.sq_sqrt (by linarith)
  have hSqrtM : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hSqrtN : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hSqrtMSq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hSqrtNSq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hSumSq : (m : ℝ) + (n : ℝ) + δ ^ 2 ≤ (Real.sqrt m + Real.sqrt n + δ) ^ 2 := by
    nlinarith
  have hProd :
      ((m : ℝ) + (n : ℝ)) * Real.log 9 + δ ^ 2 ≤
        (Real.log 9 + 1) * (Real.sqrt m + Real.sqrt n + δ) ^ 2 := by
    nlinarith
  have hKsqPos : 0 < 2 * K ^ 2 := by positivity
  rw [neg_div, ← sub_eq_add_neg, sub_le_iff_le_add, add_comm (-δ ^ 2), ← sub_eq_add_neg,
    le_sub_iff_add_le, le_div_iff₀ hKsqPos]
  calc
    (((m : ℝ) + (n : ℝ)) * Real.log 9 + δ ^ 2) * (2 * K ^ 2)
      ≤ ((Real.log 9 + 1) * (Real.sqrt m + Real.sqrt n + δ) ^ 2) * (2 * K ^ 2) := by
        gcongr
    _ = (2 * Real.log 9 + 2) * K ^ 2 * (Real.sqrt m + Real.sqrt n + δ) ^ 2 := by ring
    _ = (Real.sqrt (2 * Real.log 9 + 2)) ^ 2 * K ^ 2 * (Real.sqrt m + Real.sqrt n + δ) ^ 2 := by
        rw [hConstSq]
    _ = (Real.sqrt (2 * Real.log 9 + 2) * K * (Real.sqrt m + Real.sqrt n + δ)) ^ 2 := by ring

/-- **Sub-Gaussian spectral norm tail inequality (bilinear form)**: if `A : Ω → Matrix m n ℝ` is
a random matrix on a probability space `(Ω, P)` and every unit bilinear form `⟪x, A(ω) y⟫` is
sub-Gaussian with variance proxy `K ^ 2` (`K > 0`), then for any `δ > 0`,
`P.real {ω | 2 * √(2 log 9 + 2) * K * (√|m| + √|n| + δ) ≤ ‖A ω‖} ≤ 2 * exp (-δ ^ 2)`. -/
theorem measureReal_l2_opNorm_ge_le_of_bilinear_subgaussian
    {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix m n ℝ} {K : ℝ} (hK : 0 < K)
    (hSubG : ∀ (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n),
      ‖x‖ = 1 → ‖y‖ = 1 →
        HasSubgaussianMGF (fun ω ↦ inner ℝ x ((A ω).toEuclideanLin y))
          (Real.toNNReal (K ^ 2)) P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | 2 * Real.sqrt (2 * Real.log 9 + 2) * K *
      (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + δ) ≤ ‖A ω‖} ≤
      2 * Real.exp (-δ ^ 2) := by
  classical
  let M : ℝ := Real.sqrt (2 * Real.log 9 + 2) * K *
    (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + δ)
  have hLogNonneg : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hMPos : 0 < M := by positivity
  by_cases hNonempty : Nonempty m ∧ Nonempty n
  · obtain ⟨hm_ne, hn_ne⟩ := hNonempty
    let η : ℝ≥0 := (1 / 4 : ℝ≥0)
    have hηNe : η ≠ 0 := by norm_num [η]
    have hηLt : η < (1 / 2 : ℝ≥0) := by norm_num [η]
    obtain ⟨N_m, hN_m_sub, hN_m_cov, hN_m_card⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ m) hηNe
    obtain ⟨N_n, hN_n_sub, hN_n_cov, hN_n_card⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ n) hηNe
    have hN_m_norm : ∀ x ∈ N_m, ‖x‖ = 1 := fun x hx ↦ by
      have hmem := hN_m_sub hx
      simpa [Metric.sphere, dist_zero_right] using hmem
    have hN_n_norm : ∀ y ∈ N_n, ‖y‖ = 1 := fun y hy ↦ by
      have hmem := hN_n_sub hy
      simpa [Metric.sphere, dist_zero_right] using hmem
    have hN_m_ne : N_m.Nonempty := by
      obtain ⟨i₀⟩ := hm_ne
      let u₀ : EuclideanSpace ℝ m := PiLp.single 2 i₀ (1 : ℝ)
      have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ m) 1 := by
        simp [Metric.sphere, dist_zero_right, u₀, PiLp.norm_single]
      obtain ⟨x, hx, _⟩ := hN_m_cov.exists_norm_sub_le hu₀
      exact ⟨x, Finset.mem_coe.mp hx⟩
    have hN_n_ne : N_n.Nonempty := by
      obtain ⟨j₀⟩ := hn_ne
      let v₀ : EuclideanSpace ℝ n := PiLp.single 2 j₀ (1 : ℝ)
      have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        simp [Metric.sphere, dist_zero_right, v₀, PiLp.norm_single]
      obtain ⟨y, hy, _⟩ := hN_n_cov.exists_norm_sub_le hv₀
      exact ⟨y, Finset.mem_coe.mp hy⟩
    let pairs : Finset (EuclideanSpace ℝ m × EuclideanSpace ℝ n) := N_m ×ˢ N_n
    have hPairsNe : pairs.Nonempty := hN_m_ne.product hN_n_ne
    have hEventSub :
        {ω | 2 * M ≤ ‖A ω‖} ⊆
          ⋃ p ∈ pairs, {ω | M ≤ |inner ℝ p.1 ((A ω).toEuclideanLin p.2)|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      obtain ⟨p₀, hp₀, hMax⟩ := Finset.exists_max_image pairs
        (fun p ↦ |inner ℝ p.1 ((A ω).toEuclideanLin p.2)|) hPairsNe
      let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
          LinearMap.toContinuousLinearMap (A ω)
      have hTnorm : ‖T‖ = ‖A ω‖ := (Matrix.l2_opNorm_def (A ω)).symm
      have hTle : ‖T‖ ≤
          (1 - 2 * (η : ℝ))⁻¹ * |inner ℝ p₀.1 ((A ω).toEuclideanLin p₀.2)| := by
        refine T.opNorm_le_of_isCover_sphere hηLt (abs_nonneg _)
          (hN_m_sub.trans (Metric.sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ m))))
          ?_ hN_n_cov hN_m_cov
        intro u hu v hv
        exact hMax (v, u) (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hv, Finset.mem_coe.mp hu⟩)
      have hInvTwo : (1 - 2 * (η : ℝ))⁻¹ = 2 := by norm_num [η]
      rw [hTnorm, hInvTwo] at hTle
      have hMp₀ : M ≤ |inner ℝ p₀.1 ((A ω).toEuclideanLin p₀.2)| := by linarith
      exact Set.mem_biUnion hp₀ hMp₀
    have hUnionBound :
        P.real {ω | 2 * M ≤ ‖A ω‖} ≤
          ∑ p ∈ pairs, P.real {ω | M ≤ |inner ℝ p.1 ((A ω).toEuclideanLin p.2)|} :=
      (measureReal_mono hEventSub (measure_ne_top P _)).trans
        (measureReal_biUnion_finset_le _ _)
    have hTermBound : ∀ p ∈ pairs,
        P.real {ω | M ≤ |inner ℝ p.1 ((A ω).toEuclideanLin p.2)|} ≤
          2 * Real.exp (-M ^ 2 / (2 * K ^ 2)) := by
      intro p hp
      obtain ⟨hxm, hyn⟩ := Finset.mem_product.mp hp
      exact bilinear_abs_tail_le
        (hSubG p.1 p.2 (hN_m_norm p.1 hxm) (hN_n_norm p.2 hyn)) hMPos.le
    have hSumBound :
        ∑ p ∈ pairs, P.real {ω | M ≤ |inner ℝ p.1 ((A ω).toEuclideanLin p.2)|} ≤
          (pairs.card : ℝ) * (2 * Real.exp (-M ^ 2 / (2 * K ^ 2))) := by
      calc
        ∑ p ∈ pairs, P.real {ω | M ≤ |inner ℝ p.1 ((A ω).toEuclideanLin p.2)|}
          ≤ ∑ _p ∈ pairs, (2 * Real.exp (-M ^ 2 / (2 * K ^ 2))) := Finset.sum_le_sum hTermBound
        _ = (pairs.card : ℝ) * (2 * Real.exp (-M ^ 2 / (2 * K ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hCardLe :
        (pairs.card : ℝ) ≤
          Real.exp (((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) * Real.log 9) := by
      have hBase : (1 + 2 / (η : ℝ)) = 9 := by norm_num [η]
      rw [finrank_euclideanSpace, hBase] at hN_m_card hN_n_card
      have hProdCast : (pairs.card : ℝ) = (N_m.card : ℝ) * (N_n.card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
      have hMulLe :
          (pairs.card : ℝ) ≤ (9 : ℝ) ^ Fintype.card m * (9 : ℝ) ^ Fintype.card n := by
        rw [hProdCast]
        exact mul_le_mul hN_m_card hN_n_card (Nat.cast_nonneg _) (by positivity)
      have hPowAdd :
          (9 : ℝ) ^ Fintype.card m * (9 : ℝ) ^ Fintype.card n =
            (9 : ℝ) ^ (Fintype.card m + Fintype.card n) := by
        rw [pow_add]
      have hPowExp :
          (9 : ℝ) ^ (Fintype.card m + Fintype.card n) =
            Real.exp (((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) * Real.log 9) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9), Nat.cast_add,
          mul_comm]
      rwa [hPowAdd, hPowExp] at hMulLe
    have hExpLe := subgaussian_matrix_exponent_le (Fintype.card m) (Fintype.card n) hK hδ
    have hFinal :
        (pairs.card : ℝ) * (2 * Real.exp (-M ^ 2 / (2 * K ^ 2))) ≤ 2 * Real.exp (-δ ^ 2) := by
      calc
        (pairs.card : ℝ) * (2 * Real.exp (-M ^ 2 / (2 * K ^ 2)))
          ≤ Real.exp (((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) * Real.log 9) *
              (2 * Real.exp (-M ^ 2 / (2 * K ^ 2))) := by gcongr
        _ = 2 * (Real.exp (((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) * Real.log 9) *
              Real.exp (-M ^ 2 / (2 * K ^ 2))) := by ring
        _ = 2 * Real.exp (((Fintype.card m : ℝ) + (Fintype.card n : ℝ)) * Real.log 9 +
              (-M ^ 2 / (2 * K ^ 2))) := by rw [← Real.exp_add]
        _ ≤ 2 * Real.exp (-δ ^ 2) := by gcongr
    have hGoalEq :
        2 * Real.sqrt (2 * Real.log 9 + 2) * K *
          (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + δ) = 2 * M := by
      dsimp [M]
      ring
    rw [hGoalEq]
    exact hUnionBound.trans (hSumBound.trans hFinal)
  · have hNormZero : ∀ ω, ‖A ω‖ = 0 := by
      intro ω
      have hLinZero : (A ω).toEuclideanLin = 0 := by
        ext y i
        by_cases hm : Nonempty m
        · have : IsEmpty n := not_nonempty_iff.mp fun hn ↦ hNonempty ⟨hm, hn⟩
          simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec]
        · have : IsEmpty m := not_nonempty_iff.mp hm
          exact False.elim (IsEmpty.false i)
      rw [Matrix.l2_opNorm_def]
      have hCLMZero :
          ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
            LinearMap.toContinuousLinearMap (A ω)) = 0 := by
        ext y i
        have := congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun hLinZero y)) i
        simpa using this
      rw [hCLMZero, norm_zero]
    have hEmptySet :
        {ω | 2 * Real.sqrt (2 * Real.log 9 + 2) * K *
          (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card n) + δ) ≤ ‖A ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hNormZero]
      have hTwoMPos : 0 < 2 * M := by positivity
      dsimp [M] at hTwoMPos
      linarith
    rw [hEmptySet, measureReal_empty]
    positivity

end SubgaussianMatrixTail

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_rademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure := by
  constructor
  simp [rademacherBoolMeasure, ENNReal.inv_two_add_inv_two]

private noncomputable def rademacherScaledMatrix (c : ℝ) (b : Bool) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ if b then c else -c

private lemma hasSubgaussianMGF_rademacherBool {c : ℝ} (hc : 0 ≤ c) :
    HasSubgaussianMGF (fun b : Bool ↦ if b then c else -c)
      (Real.toNNReal (c ^ 2)) rademacherBoolMeasure := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  have hInt : ∫ b : Bool, (if b then c else -c) ∂rademacherBoolMeasure = 0 := by
    have hint1 :
        Integrable (fun b : Bool ↦ if b then c else -c)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite.smul_measure (by simp)
    have hint2 :
        Integrable (fun b : Bool ↦ if b then c else -c)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite.smul_measure (by simp)
    rw [rademacherBoolMeasure, integral_add_measure hint1 hint2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hMem : ∀ᵐ b ∂rademacherBoolMeasure, (if b then c else -c) ∈ Set.Icc (-c) c :=
    Filter.Eventually.of_forall fun b ↦ by
      cases b <;> simp [hc]
  have hSub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable _).aemeasurable hMem hInt
  have hProxy : (‖c - -c‖₊ / 2) ^ 2 = Real.toNNReal (c ^ 2) := by
    apply NNReal.eq
    push_cast
    have hnn : ‖c - -c‖ = 2 * c := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by linarith)]
    rw [hnn, Real.coe_toNNReal (c ^ 2) (sq_nonneg c)]
    ring
  rwa [hProxy] at hSub

/-- **Non-vacuity witness (random Rademacher matrix)**: on `Bool` equipped with the fair
Rademacher law, the `1 × 1` random matrix with entry `±c` (`c > 0`) satisfies all unit bilinear
sub-Gaussian hypotheses of `measureReal_l2_opNorm_ge_le_of_bilinear_subgaussian` with variance
proxy `c ^ 2`, has `‖A b‖ = c` identically, and yields zero tail probability above the threshold
while `2 * exp (-δ ^ 2) > 0`. -/
theorem subgaussianMatrixNorm_rademacher_bilinear_witness {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (A : Bool → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
        ‖x‖ = 1 → ‖y‖ = 1 →
          HasSubgaussianMGF (fun b ↦ inner ℝ x ((A b).toEuclideanLin y))
            (Real.toNNReal (c ^ 2)) P) ∧
      (∀ b : Bool, ‖A b‖ = c) ∧
      P.real {b | 2 * Real.sqrt (2 * Real.log 9 + 2) * c *
        (Real.sqrt (Fintype.card (Fin 1)) + Real.sqrt (Fintype.card (Fin 1)) + δ) ≤ ‖A b‖} = 0 ∧
      0 < 2 * Real.exp (-δ ^ 2) := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBoolMeasure
  have hNormAll : ∀ b : Bool, ‖rademacherScaledMatrix c b‖ = c := by
    intro b
    have hDiag :
        rademacherScaledMatrix c b =
          Matrix.diagonal (fun _ : Fin 1 ↦ if b then c else -c) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [rademacherScaledMatrix]
    rw [hDiag, Matrix.l2_opNorm_diagonal, pi_norm_const]
    cases b <;> simp [abs_of_pos hc]
  refine ⟨rademacherBoolMeasure, inferInstance, rademacherScaledMatrix c, ?_, hNormAll, ?_,
    by positivity⟩
  · intro x y hx hy
    have hInnerEq :
        (fun b ↦ inner ℝ x ((rademacherScaledMatrix c b).toEuclideanLin y)) =
          (fun b ↦ (x.ofLp 0 * y.ofLp 0) * (if b then c else -c)) := by
      ext b
      cases b <;>
        simp [rademacherScaledMatrix, PiLp.inner_apply,
          Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
          dotProduct, EuclideanSpace.basisFun_apply] <;>
        ring
    rw [hInnerEq]
    have hSub0 := (hasSubgaussianMGF_rademacherBool hc.le).const_mul (x.ofLp 0 * y.ofLp 0)
    have hxSq : (x.ofLp 0) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow, Finset.univ_unique, Finset.sum_singleton] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hySq : (y.ofLp 0) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq y
      rw [hy, one_pow, Finset.univ_unique, Finset.sum_singleton] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hProxyEq :
        Real.toNNReal ((x.ofLp 0 * y.ofLp 0) ^ 2) * Real.toNNReal (c ^ 2) =
          Real.toNNReal (c ^ 2) := by
      apply NNReal.eq
      push_cast
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      have hOne : (x.ofLp 0 * y.ofLp 0) ^ 2 = 1 := by
        calc
          (x.ofLp 0 * y.ofLp 0) ^ 2 = (x.ofLp 0) ^ 2 * (y.ofLp 0) ^ 2 := by ring
          _ = 1 * 1 := by rw [hxSq, hySq]
          _ = 1 := by ring
      rw [hOne, one_mul]
    have hSub1 :
        HasSubgaussianMGF (fun b ↦ (x.ofLp 0 * y.ofLp 0) * (if b then c else -c))
          (Real.toNNReal ((x.ofLp 0 * y.ofLp 0) ^ 2) * Real.toNNReal (c ^ 2))
          rademacherBoolMeasure := by
      convert hSub0 using 1
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
      rfl
    rwa [hProxyEq] at hSub1
  · have hLogPos : 0 < Real.log 9 := Real.log_pos (by norm_num)
    have hSqrtTwo : 1 < Real.sqrt (2 * Real.log 9 + 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hThreshGt :
        ∀ b : Bool, ‖rademacherScaledMatrix c b‖ <
          2 * Real.sqrt (2 * Real.log 9 + 2) * c *
            (Real.sqrt (Fintype.card (Fin 1)) + Real.sqrt (Fintype.card (Fin 1)) + δ) := by
      intro b
      rw [hNormAll b]
      simp only [Fintype.card_unique, Nat.cast_one, Real.sqrt_one]
      have hProdGt :
          1 * c * 2 < Real.sqrt (2 * Real.log 9 + 2) * c * (1 + 1 + δ) := by
        gcongr
        linarith
      linarith
    have hEmpty :
        {b | 2 * Real.sqrt (2 * Real.log 9 + 2) * c *
          (Real.sqrt (Fintype.card (Fin 1)) + Real.sqrt (Fintype.card (Fin 1)) + δ) ≤
            ‖rademacherScaledMatrix c b‖} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hThreshGt b
    rw [hEmpty, measureReal_empty]

/-- **Sharpness witness (dimensional scaling $\sqrt{|m|} + \sqrt{|n|}$)**: for the deterministic
$1 \times n$ all-ones row matrix (`A 0 j = 1`), `‖A‖ = √(Fintype.card n)`, matching the
`√(Fintype.card n)` dimensional growth in the sub-Gaussian operator-norm threshold up to a
universal constant factor. -/
theorem subgaussianMatrixNorm_dimension_scaling_witness (n : Type*) [Fintype n] [DecidableEq n] :
    let A : Matrix (Fin 1) n ℝ := Matrix.of fun _ _ ↦ 1
    ‖A‖ = Real.sqrt (Fintype.card n) := by
  intro A
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := n)).trans LinearMap.toContinuousLinearMap A
  have hTnorm : ‖T‖ = ‖A‖ := (Matrix.l2_opNorm_def A).symm
  rw [← hTnorm]
  apply le_antisymm
  · refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun y ↦ ?_
    have hCoord : (T y).ofLp 0 = ∑ j : n, y.ofLp j := by
      simp [T, A, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec,
        dotProduct, EuclideanSpace.basisFun_apply]
    have hNormTy : ‖T y‖ = |∑ j : n, y.ofLp j| := by
      have hSq := EuclideanSpace.norm_sq_eq (T y)
      rw [Finset.univ_unique, Finset.sum_singleton] at hSq
      change ‖T y‖ ^ 2 = ‖(T y).ofLp 0‖ ^ 2 at hSq
      rw [hCoord, Real.norm_eq_abs, sq_abs, ← sq_abs (∑ j : n, y.ofLp j)] at hSq
      nlinarith [norm_nonneg (T y), abs_nonneg (∑ j : n, y.ofLp j)]
    have hCS : |∑ j : n, y.ofLp j| ≤ Real.sqrt (Fintype.card n) * ‖y‖ := by
      have hOne :
          |inner ℝ (WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))) y| ≤
            ‖WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))‖ * ‖y‖ := abs_real_inner_le_norm _ _
      have hSumEq : inner ℝ (WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))) y = ∑ j : n, y.ofLp j := by
        simp [PiLp.inner_apply]
      have hOneNorm : ‖WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))‖ = Real.sqrt (Fintype.card n) := by
        have hSq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ)))
        simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one] at hSq
        have hGe : 0 ≤ ‖WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))‖ := norm_nonneg _
        have hSqrtGe : 0 ≤ Real.sqrt (Fintype.card n) := Real.sqrt_nonneg _
        have hSqrtSq : (Real.sqrt (Fintype.card n)) ^ 2 = (Fintype.card n : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith
      rwa [hSumEq, hOneNorm] at hOne
    rwa [hNormTy]
  · by_cases hn : Nonempty n
    · let y₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun _ : n ↦ (Real.sqrt (Fintype.card n))⁻¹)
      have hCardPos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
      have hSqrtPos : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr hCardPos
      have hy₀ : ‖y₀‖ = 1 := by
        have hSq := EuclideanSpace.norm_sq_eq y₀
        simp only [y₀, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt hCardPos.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ hCardPos.ne'] at hSq
        nlinarith [norm_nonneg y₀]
      have hTy₀ : ‖T y₀‖ = Real.sqrt (Fintype.card n) := by
        have hCoord : (T y₀).ofLp 0 = Real.sqrt (Fintype.card n) := by
          have hEval : (T y₀).ofLp 0 = ∑ _j : n, (Real.sqrt (Fintype.card n))⁻¹ := by
            simp [T, A, y₀, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply,
              Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
          rw [hEval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc
            (Fintype.card n : ℝ) * (Real.sqrt (Fintype.card n))⁻¹
              = (Real.sqrt (Fintype.card n)) ^ 2 * (Real.sqrt (Fintype.card n))⁻¹ := by
                rw [Real.sq_sqrt hCardPos.le]
            _ = Real.sqrt (Fintype.card n) := by
                rw [sq, mul_assoc, mul_inv_cancel₀ hSqrtPos.ne', mul_one]
        have hSq := EuclideanSpace.norm_sq_eq (T y₀)
        rw [Finset.univ_unique, Finset.sum_singleton] at hSq
        change ‖T y₀‖ ^ 2 = ‖(T y₀).ofLp 0‖ ^ 2 at hSq
        rw [hCoord, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hCardPos.le,
          ← Real.sq_sqrt hCardPos.le] at hSq
        nlinarith [norm_nonneg (T y₀), Real.sqrt_nonneg (Fintype.card n)]
      calc
        Real.sqrt (Fintype.card n) = ‖T y₀‖ := hTy₀.symm
        _ ≤ ‖T‖ * ‖y₀‖ := T.le_opNorm y₀
        _ = ‖T‖ := by rw [hy₀, mul_one]
    · have : IsEmpty n := not_nonempty_iff.mp hn
      simp

end Witnesses

end ProbabilityTheory
