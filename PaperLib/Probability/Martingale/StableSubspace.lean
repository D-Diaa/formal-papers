module

public import PaperLib.Probability.Martingale.StrongOrthogonality
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Vector Stochastic Integrals and Orthogonal Stable Subspaces

Predictable variation clocks, positive-semidefinite covariation density matrices for general clock
measures (with Lebesgue and Stieltjes specializations), vector integrand $L^2$ forms, elementary
predictable vector stochastic integrals, $L^2$-closedness of strong orthogonality, intrinsic
linear-map characterization of vector stochastic integrals, orthogonal stable subspaces,
finite-family and three-block direct sum decompositions, disjunctive-orthogonality counterexample,
and `[Nontrivial]` probability-space witnesses.

## Main declarations

* `predictableVariationClock`, `covMatrixBilinearForm`, `covMatrixQuadForm`,
  `IsCovariationDensityMatrix`, `isCovariationDensityMatrix_diagonal`,
  `isCovariationDensityMatrix_volume_iff`, `isCovariationDensityMatrix_stieltjes_const`,
  `vectorL2Inner`, `vectorL2NormSq`.
* `IsStronglyOrthogonalMartingales.of_tendsto_martingaleL2NormSq_left`,
  `elementaryStepIntegral`, `elementaryVectorStochasticIntegral`,
  `isCenteredL2Martingale_elementaryVectorStochasticIntegral`,
  `isStronglyOrthogonalMartingales_elementaryVectorStochasticIntegral`,
  `IsElementaryVectorIntegral`, `IsApproximableByElementary`.
* `IsVectorStochasticIntegral`, `stableSubspace`,
  `IsVectorStochasticIntegral.stronglyOrthogonal_of_forall_component`,
  `IsVectorStochasticIntegral.stronglyOrthogonal_integral_of_mutuallyOrthogonal`,
  `IsVectorStochasticIntegral.martingaleL2Inner_integral_eq_zero_of_mutuallyOrth`,
  `IsVectorStochasticIntegral.stronglyOrthogonal_of_mem_stableSubspace`.
* `familySumLinearMap`, `stableSubspace_familySumLinearMap_eq_iSup`,
  `martingaleL2NormSq_familySum_eq`, `exists_family_decomposition`, `ae_eq_of_familySum_ae_eq`,
  `tripleLinearMap`, `stableSubspace_tripleLinearMap_eq`, `martingaleL2NormSq_triple_add_eq`,
  `exists_triple_decomposition`, `ae_eq_of_triple_sum_ae_eq`.
* `exists_isCovariationDensityMatrix_witness_finTwo`,
  `exists_isVectorStochasticIntegral_witness_finTwo`,
  `exists_nonunique_triple_of_disjunctive_orthogonality`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory Matrix

namespace MeasureTheory

/-! ### Predictable variation clock, covariation density matrix, and vector $L^2$ forms -/

section CovariationForms

variable {ι Ω I : Type*} [Fintype ι]

/-- Predictable variation clock `∑ i, q i i t ω` of a finite family of bracket processes. -/
def predictableVariationClock (q : ι → ι → I → Ω → ℝ) (t : I) (ω : Ω) : ℝ := ∑ i : ι, q i i t ω

@[simp, grind =] theorem predictableVariationClock_apply (q : ι → ι → I → Ω → ℝ) (t : I) (ω : Ω) :
    predictableVariationClock q t ω = ∑ i : ι, q i i t ω := rfl

theorem predictableVariationClock_nonneg {q : ι → ι → I → Ω → ℝ} {t : I} {ω : Ω}
    (hq : ∀ i, 0 ≤ q i i t ω) : 0 ≤ predictableVariationClock q t ω :=
  Finset.sum_nonneg fun i _ ↦ hq i

/-- Bilinear form `∑ i, ∑ j, M i j * u i * v j` associated to `M : Matrix ι ι ℝ`. -/
def covMatrixBilinearForm (M : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, M i j * u i * v j

@[simp, grind =] theorem covMatrixBilinearForm_apply (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    covMatrixBilinearForm M u v = ∑ i : ι, ∑ j : ι, M i j * u i * v j := rfl

/-- Quadratic form `∑ i, ∑ j, M i j * u i * u j` associated to `M : Matrix ι ι ℝ`. -/
def covMatrixQuadForm (M : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := ∑ i : ι, ∑ j : ι, M i j * u i * u j

@[simp, grind =] theorem covMatrixQuadForm_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    covMatrixQuadForm M u = ∑ i : ι, ∑ j : ι, M i j * u i * u j := rfl

theorem covMatrixBilinearForm_eq_dotProduct_mulVec (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    covMatrixBilinearForm M u v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [covMatrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem covMatrixBilinearForm_comm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : ι → ℝ) :
    covMatrixBilinearForm M u v = covMatrixBilinearForm M v u := by
  simp only [covMatrixBilinearForm_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M i j = M j i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using (congr_fun (congr_fun hM i) j).symm
  rw [hij]; ring

theorem covMatrixQuadForm_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (u : ι → ℝ) : 0 ≤ covMatrixQuadForm M u := by
  rw [show covMatrixQuadForm M u = covMatrixBilinearForm M u u from rfl,
    covMatrixBilinearForm_eq_dotProduct_mulVec]
  simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 u

theorem covMatrixQuadForm_diagonal [DecidableEq ι] (d u : ι → ℝ) :
    covMatrixQuadForm (Matrix.diagonal d) u = ∑ i : ι, d i * (u i) ^ 2 := by
  simp only [covMatrixQuadForm_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [sq, mul_assoc]

end CovariationForms

section CovariationDensity

variable {ι Ω : Type*} {q : ι → ι → ℝ → Ω → ℝ} {ν : Ω → Measure ℝ}
  {C : ℝ → Ω → Matrix ι ι ℝ} {t₀ T : ℝ} {ω : Ω}

/-- `IsCovariationDensityMatrix q ν C t₀ T ω` states that `C t ω` is positive semidefinite on
`(t₀, T]` and every increment `q i j t ω - q i j s ω` (`t₀ ≤ s ≤ t ≤ T`) equals
`∫ u in Set.Ioc s t, C u ω i j ∂(ν ω)` with explicit `IntegrableOn` on `Set.Ioc s t`. -/
def IsCovariationDensityMatrix (q : ι → ι → ℝ → Ω → ℝ) (ν : Ω → Measure ℝ)
    (C : ℝ → Ω → Matrix ι ι ℝ) (t₀ T : ℝ) (ω : Ω) : Prop :=
  (∀ t ∈ Set.Ioc t₀ T, (C t ω).PosSemidef) ∧
  ∀ i j, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
    IntegrableOn (fun u ↦ C u ω i j) (Set.Ioc s t) (ν ω) ∧
    q i j t ω - q i j s ω = ∫ u in Set.Ioc s t, C u ω i j ∂(ν ω)

@[simp, grind =] theorem isCovariationDensityMatrix_iff :
    IsCovariationDensityMatrix q ν C t₀ T ω ↔
      (∀ t ∈ Set.Ioc t₀ T, (C t ω).PosSemidef) ∧
      ∀ i j, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
        IntegrableOn (fun u ↦ C u ω i j) (Set.Ioc s t) (ν ω) ∧
        q i j t ω - q i j s ω = ∫ u in Set.Ioc s t, C u ω i j ∂(ν ω) := Iff.rfl

theorem IsCovariationDensityMatrix.sub_comm (h : IsCovariationDensityMatrix q ν C t₀ T ω)
    (i j : ι) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    q i j t ω - q i j s ω = q j i t ω - q j i s ω := by
  rw [(h.2 i j s t hs hst ht).2, (h.2 j i s t hs hst ht).2]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hsym := (h.1 u ⟨hs.trans_lt hu.1, hu.2.trans ht⟩).isHermitian
  simpa only [Matrix.conjTranspose_apply, star_trivial] using (congr_fun (congr_fun hsym i) j).symm

theorem IsCovariationDensityMatrix.diag_sub_nonneg (h : IsCovariationDensityMatrix q ν C t₀ T ω)
    (i : ι) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) : 0 ≤ q i i t ω - q i i s ω := by
  rw [(h.2 i i s t hs hst ht).2]
  refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
  simpa [Matrix.mulVec, dotProduct, Finsupp.sum_single_index] using
    (h.1 u ⟨hs.trans_lt hu.1, hu.2.trans ht⟩).2 (Finsupp.single i (1 : ℝ))

/-- Clock increment equals the clock integral of the trace of the covariation density matrix. -/
theorem IsCovariationDensityMatrix.clock_sub_eq_integral_trace [Fintype ι]
    (h : IsCovariationDensityMatrix q ν C t₀ T ω) {s t : ℝ}
    (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    predictableVariationClock q t ω - predictableVariationClock q s ω =
      ∫ u in Set.Ioc s t, (C u ω).trace ∂(ν ω) := by
  simp only [predictableVariationClock_apply, ← Finset.sum_sub_distrib, Matrix.trace, Matrix.diag]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (h.2 i i s t hs hst ht).1]
  exact Finset.sum_congr rfl fun i _ ↦ (h.2 i i s t hs hst ht).2

/-- Diagonal covariation density criterion when all off-diagonal increments vanish. -/
theorem isCovariationDensityMatrix_diagonal [DecidableEq ι] {d : ι → ℝ → Ω → ℝ}
    (hd_nonneg : ∀ i, ∀ t ∈ Set.Ioc t₀ T, 0 ≤ d i t ω)
    (hd_diag : ∀ i, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
      IntegrableOn (fun u ↦ d i u ω) (Set.Ioc s t) (ν ω) ∧
      q i i t ω - q i i s ω = ∫ u in Set.Ioc s t, d i u ω ∂(ν ω))
    (hd_off : ∀ i j, i ≠ j → ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → q i j t ω - q i j s ω = 0) :
    IsCovariationDensityMatrix q ν (fun t ω' ↦ Matrix.diagonal fun i ↦ d i t ω') t₀ T ω := by
  refine ⟨fun t ht ↦ Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hd_nonneg i t ht,
    fun i j s t hs hst ht ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using hd_diag i s t hs hst ht
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact ⟨integrableOn_zero, by rw [hd_off i j hij s t hs hst ht, integral_zero]⟩

/-- Equivalence between `IsCovariationDensityMatrix` for `ν _ = volume` and interval integrals. -/
theorem isCovariationDensityMatrix_volume_iff :
    IsCovariationDensityMatrix q (fun _ ↦ volume) C t₀ T ω ↔
      (∀ t ∈ Set.Ioc t₀ T, (C t ω).PosSemidef) ∧
      ∀ i j, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
        IntervalIntegrable (fun u ↦ C u ω i j) volume s t ∧
        q i j t ω - q i j s ω = ∫ u in s..t, C u ω i j ∂volume := by
  simp only [isCovariationDensityMatrix_iff, and_congr_right_iff]
  refine fun _ ↦ forall₅_congr fun _ _ s t _ ↦ forall₂_congr fun hst _ ↦ ?_
  rw [intervalIntegral.integral_of_le hst, intervalIntegrable_iff_integrableOn_Ioc_of_le hst]

/-- Constant-density Stieltjes-clock criterion for `B : Ω → StieltjesFunction ℝ`. -/
theorem isCovariationDensityMatrix_stieltjes_const (B : Ω → StieltjesFunction ℝ)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hq : ∀ i j, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
      q i j t ω - q i j s ω = (B ω t - B ω s) * A i j) :
    IsCovariationDensityMatrix q (fun ω' ↦ (B ω').measure) (fun _ _ ↦ A) t₀ T ω := by
  refine ⟨fun _ _ ↦ hA, fun i j s t hs hst ht ↦
    ⟨integrableOn_const (by rw [(B ω).measure_Ioc s t]; exact ENNReal.ofReal_ne_top), ?_⟩⟩
  rw [hq i j s t hs hst ht, setIntegral_const, smul_eq_mul, Measure.real, (B ω).measure_Ioc s t,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((B ω).mono hst))]

section VectorL2

variable [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- Vector-integrand $L^2$ bilinear form over `(t₀, T]` with clock `ν` and density `C`. -/
def vectorL2Inner (P : Measure Ω) (t₀ T : ℝ) (ν : Ω → Measure ℝ) (C : ℝ → Ω → Matrix ι ι ℝ)
    (ξ η : ℝ → Ω → ι → ℝ) : ℝ :=
  ∫ ω, ∫ t in Set.Ioc t₀ T, covMatrixBilinearForm (C t ω) (ξ t ω) (η t ω) ∂(ν ω) ∂P

@[simp, grind =] theorem vectorL2Inner_apply (P : Measure Ω) (t₀ T : ℝ) (ν : Ω → Measure ℝ)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ξ η : ℝ → Ω → ι → ℝ) :
    vectorL2Inner P t₀ T ν C ξ η =
      ∫ ω, ∫ t in Set.Ioc t₀ T, covMatrixBilinearForm (C t ω) (ξ t ω) (η t ω) ∂(ν ω) ∂P := rfl

/-- Vector-integrand squared $L^2$ norm over `(t₀, T]` with clock `ν` and density `C`. -/
def vectorL2NormSq (P : Measure Ω) (t₀ T : ℝ) (ν : Ω → Measure ℝ) (C : ℝ → Ω → Matrix ι ι ℝ)
    (ξ : ℝ → Ω → ι → ℝ) : ℝ :=
  ∫ ω, ∫ t in Set.Ioc t₀ T, covMatrixQuadForm (C t ω) (ξ t ω) ∂(ν ω) ∂P

@[simp, grind =] theorem vectorL2NormSq_apply (P : Measure Ω) (t₀ T : ℝ) (ν : Ω → Measure ℝ)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ξ : ℝ → Ω → ι → ℝ) :
    vectorL2NormSq P t₀ T ν C ξ =
      ∫ ω, ∫ t in Set.Ioc t₀ T, covMatrixQuadForm (C t ω) (ξ t ω) ∂(ν ω) ∂P := rfl

theorem vectorL2Inner_comm {P : Measure Ω}
    (hC : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc t₀ T, (C t ω).IsHermitian) (ξ η : ℝ → Ω → ι → ℝ) :
    vectorL2Inner P t₀ T ν C ξ η = vectorL2Inner P t₀ T ν C η ξ :=
  integral_congr_ae <| hC.mono fun _ hω ↦
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ covMatrixBilinearForm_comm (hω t ht) _ _

theorem vectorL2Inner_smul_left (P : Measure Ω) (t₀ T : ℝ) (ν : Ω → Measure ℝ)
    (C : ℝ → Ω → Matrix ι ι ℝ) (c : ℝ) (ξ η : ℝ → Ω → ι → ℝ) :
    vectorL2Inner P t₀ T ν C (c • ξ) η = c * vectorL2Inner P t₀ T ν C ξ η := by
  simp only [vectorL2Inner_apply, Pi.smul_apply, covMatrixBilinearForm_eq_dotProduct_mulVec,
    smul_dotProduct, smul_eq_mul, integral_const_mul]

theorem vectorL2Inner_add_left {P : Measure Ω} {ξ₁ ξ₂ η : ℝ → Ω → ι → ℝ}
    (h₁ : ∀ᵐ ω ∂P, IntegrableOn
      (fun t ↦ covMatrixBilinearForm (C t ω) (ξ₁ t ω) (η t ω)) (Set.Ioc t₀ T) (ν ω))
    (h₂ : ∀ᵐ ω ∂P, IntegrableOn
      (fun t ↦ covMatrixBilinearForm (C t ω) (ξ₂ t ω) (η t ω)) (Set.Ioc t₀ T) (ν ω))
    (hI₁ : Integrable
      (fun ω ↦ ∫ t in Set.Ioc t₀ T, covMatrixBilinearForm (C t ω) (ξ₁ t ω) (η t ω) ∂(ν ω)) P)
    (hI₂ : Integrable
      (fun ω ↦ ∫ t in Set.Ioc t₀ T, covMatrixBilinearForm (C t ω) (ξ₂ t ω) (η t ω) ∂(ν ω)) P) :
    vectorL2Inner P t₀ T ν C (ξ₁ + ξ₂) η =
      vectorL2Inner P t₀ T ν C ξ₁ η + vectorL2Inner P t₀ T ν C ξ₂ η := by
  simp only [vectorL2Inner_apply, Pi.add_apply, covMatrixBilinearForm_eq_dotProduct_mulVec,
    add_dotProduct] at h₁ h₂ hI₁ hI₂ ⊢
  rw [← integral_add hI₁ hI₂]
  exact integral_congr_ae <| h₁.mp (h₂.mono fun _ hω₂ hω₁ ↦ integral_add hω₁ hω₂)

theorem vectorL2NormSq_nonneg {P : Measure Ω}
    (hC : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc t₀ T, (C t ω).PosSemidef) (ξ : ℝ → Ω → ι → ℝ) :
    0 ≤ vectorL2NormSq P t₀ T ν C ξ :=
  integral_nonneg_of_ae <| hC.mono fun ω hω ↦ setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    covMatrixQuadForm_nonneg_of_posSemidef (hω t ht) (ξ t ω)

theorem vectorL2NormSq_diagonal [DecidableEq ι] {P : Measure Ω} {d : ι → ℝ → Ω → ℝ}
    {ξ : ℝ → Ω → ι → ℝ}
    (h_in : ∀ᵐ ω ∂P, ∀ i, IntegrableOn (fun t ↦ d i t ω * (ξ t ω i) ^ 2) (Set.Ioc t₀ T) (ν ω))
    (h_out : ∀ i, Integrable (fun ω ↦ ∫ t in Set.Ioc t₀ T, d i t ω * (ξ t ω i) ^ 2 ∂(ν ω)) P) :
    vectorL2NormSq P t₀ T ν (fun t ω ↦ Matrix.diagonal fun i ↦ d i t ω) ξ =
      ∑ i : ι, ∫ ω, ∫ t in Set.Ioc t₀ T, d i t ω * (ξ t ω i) ^ 2 ∂(ν ω) ∂P := by
  simp only [vectorL2NormSq_apply, covMatrixQuadForm_diagonal]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ h_out i]
  exact integral_congr_ae <| h_in.mono fun _ hω ↦ integral_finsetSum Finset.univ fun i _ ↦ hω i

theorem vectorL2Inner_volume_eq_intervalIntegral (P : Measure Ω) (ht₀ : t₀ ≤ T)
    (C : ℝ → Ω → Matrix ι ι ℝ) (ξ η : ℝ → Ω → ι → ℝ) :
    vectorL2Inner P t₀ T (fun _ ↦ volume) C ξ η =
      ∫ ω, ∫ t in t₀..T, covMatrixBilinearForm (C t ω) (ξ t ω) (η t ω) ∂volume ∂P := by
  simp only [vectorL2Inner_apply, intervalIntegral.integral_of_le ht₀]

end VectorL2

end CovariationDensity

/-! ### Elementary predictable vector integrals and $L^2$-closedness of strong orthogonality -/

section ElementaryAndClosure

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω}

private lemma memLp_mul_of_bdd {P : Measure Ω} {H f : Ω → ℝ} {C : ℝ}
    (hH_sm : StronglyMeasurable H) (hH_bdd : ∀ ω, |H ω| ≤ C) (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ H ω * f ω) 2 P :=
  hf.of_le_mul (hH_sm.aestronglyMeasurable.mul hf.aestronglyMeasurable) <| ae_of_all P fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right (hH_bdd ω) (abs_nonneg _)

private lemma setIntegral_prod_sub_zero_of_orth [Preorder I] {ℱ : Filtration I mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {t₀ s t : I} {X N : I → Ω → ℝ}
    (hXN : IsStronglyOrthogonalMartingales ℱ P t₀ X N) (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) : ∫ ω in A, (X t ω * N t ω - X s ω * N s ω) ∂P = 0 := by
  have h1 := hXN.2.2.setIntegral_eq hst hA
  have hsub := integral_sub (hXN.2.2.integrable t).integrableOn
    (hXN.2.2.integrable s).integrableOn (μ := P.restrict A)
  rw [show (fun ω ↦ (X t ω * N t ω - X t₀ ω * N t₀ ω) - (X s ω * N s ω - X t₀ ω * N t₀ ω)) =
      fun ω ↦ X t ω * N t ω - X s ω * N s ω by ext ω; ring] at hsub
  linarith

private lemma setIntegral_mul_inc_zero [Preorder I] {ℱ : Filtration I mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {s u v : I} {U : Ω → ℝ} {V : I → Ω → ℝ}
    (hsu : s ≤ u) (huv : u ≤ v) (hU_sm : StronglyMeasurable[ℱ u] U) (hV : Martingale V ℱ P)
    (hprod : Integrable (fun ω ↦ U ω * (V v ω - V u ω)) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) : ∫ ω in A, U ω * (V v ω - V u ω) ∂P = 0 := by
  have hAu := ℱ.mono hsu A hA
  have hpull : P[fun ω ↦ U ω * (V v ω - V u ω) | ℱ u] =ᵐ[P] fun ω ↦ U ω * P[V v - V u | ℱ u] ω :=
    condExp_mul_of_stronglyMeasurable_left hU_sm hprod ((hV.integrable v).sub (hV.integrable u))
  have hce := condExp_of_stronglyMeasurable (ℱ.le u) (hV.stronglyMeasurable u) (hV.integrable u)
  have h0 : P[fun ω ↦ U ω * (V v ω - V u ω) | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [hpull, condExp_sub (hV.integrable v) (hV.integrable u) (ℱ u),
      hV.condExp_ae_eq huv] with ω hp hsub hmv
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub hmv ⊢
    rw [hp, hsub, hmv, hce, sub_self, mul_zero]
  rw [← setIntegral_condExp (ℱ.le u) hprod hAu,
    setIntegral_congr_ae (ℱ.le u A hAu) (h0.mono fun _ hω _ ↦ hω)]
  simp

private lemma setIntegral_mul_inc_mul_zero [Preorder I] {ℱ : Filtration I mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {t₀ u v s : I} {H : Ω → ℝ} {X N : I → Ω → ℝ} {C : ℝ}
    (hH_sm : StronglyMeasurable[ℱ u] H) (hH_bdd : ∀ ω, |H ω| ≤ C)
    (hXN : IsStronglyOrthogonalMartingales ℱ P t₀ X N) (hsu : s ≤ u) (huv : u ≤ v)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, H ω * (X v ω - X u ω) * (N v ω - N u ω) ∂P = 0 := by
  have hAu := ℱ.mono hsu A hA
  have hdX := (hXN.1.2 v).sub (hXN.1.2 u); have hdN := (hXN.2.1.2 v).sub (hXN.2.1.2 u)
  have hinc : Integrable (fun ω ↦ (X v ω - X u ω) * (N v ω - N u ω)) P := hdX.integrable_mul hdN
  have hprod : Integrable (fun ω ↦ H ω * ((X v ω - X u ω) * (N v ω - N u ω))) P :=
    hinc.bdd_mul (hH_sm.mono (ℱ.le u)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hH_bdd ω)
  have hce : P[fun ω ↦ (X v ω - X u ω) * (N v ω - N u ω) | ℱ u] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) hinc (fun _ _ _ ↦ integrableOn_zero)
      (fun B hB _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
    have h1 : Integrable (fun ω ↦ X u ω * (N v ω - N u ω)) P := (hXN.1.2 u).integrable_mul hdN
    have h2 : Integrable (fun ω ↦ N u ω * (X v ω - X u ω)) P := (hXN.2.1.2 u).integrable_mul hdX
    have hZ : Integrable (fun ω ↦ X v ω * N v ω - X u ω * N u ω) P :=
      ((hXN.1.2 v).integrable_mul (hXN.2.1.2 v)).sub ((hXN.1.2 u).integrable_mul (hXN.2.1.2 u))
    have h12 : Integrable (fun ω ↦ X u ω * (N v ω - N u ω) + N u ω * (X v ω - X u ω)) P := h1.add h2
    rw [show (fun ω ↦ (X v ω - X u ω) * (N v ω - N u ω)) = fun ω ↦
        (X v ω * N v ω - X u ω * N u ω) - (X u ω * (N v ω - N u ω) + N u ω * (X v ω - X u ω)) by
      ext ω; ring, integral_sub hZ.integrableOn h12.integrableOn,
      integral_add h1.integrableOn h2.integrableOn, setIntegral_prod_sub_zero_of_orth hXN huv hB,
      setIntegral_mul_inc_zero le_rfl huv (hXN.1.1.stronglyMeasurable u) hXN.2.1.1 h1 hB,
      setIntegral_mul_inc_zero le_rfl huv (hXN.2.1.1.stronglyMeasurable u) hXN.1.1 h2 hB]
    simp
  have hpull : P[fun ω ↦ H ω * ((X v ω - X u ω) * (N v ω - N u ω)) | ℱ u] =ᵐ[P] 0 :=
    (condExp_mul_of_stronglyMeasurable_left hH_sm hprod hinc).trans <|
      hce.mono fun ω hω ↦ by simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢; rw [hω, mul_zero]
  rw [show (fun ω ↦ H ω * (X v ω - X u ω) * (N v ω - N u ω)) =
      fun ω ↦ H ω * ((X v ω - X u ω) * (N v ω - N u ω)) by ext ω; ring,
    ← setIntegral_condExp (ℱ.le u) hprod hAu,
    setIntegral_congr_ae (ℱ.le u A hAu) (hpull.mono fun _ hω _ ↦ hω)]
  simp

private lemma abs_setIntegral_mul_le_sqrt_mul {P : Measure Ω} {f g : Ω → ℝ} {A : Set Ω}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω in A, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hfa : MemLp (fun ω ↦ |f ω|) 2 P := by simpa only [Real.norm_eq_abs] using hf.norm
  have hga : MemLp (fun ω ↦ |g ω|) 2 P := by simpa only [Real.norm_eq_abs] using hg.norm
  have hn {v : Ω → ℝ} (hv : MemLp (fun ω ↦ |v ω|) 2 P) :
      ‖hv.toLp (fun ω ↦ |v ω|)‖ = Real.sqrt (∫ ω, (v ω) ^ 2 ∂P) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1; refine integral_congr_ae (hv.coeFn_toLp.mono fun ω hω ↦ ?_)
    change inner ℝ ((hv.toLp fun x ↦ |v x|) ω) ((hv.toLp fun x ↦ |v x|) ω) = (v ω) ^ 2
    rw [hω]; simp [sq]
  calc |∫ ω in A, f ω * g ω ∂P|
      ≤ ∫ ω in A, |f ω * g ω| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := P.restrict A) (fun ω ↦ f ω * g ω)
    _ ≤ ∫ ω, |f ω * g ω| ∂P :=
        setIntegral_le_integral (hf.integrable_mul hg).abs (.of_forall fun _ ↦ abs_nonneg _)
    _ = inner ℝ (hfa.toLp _) (hga.toLp _) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hfa.coeFn_toLp, hga.coeFn_toLp] with ω huf hug
        change |f ω * g ω| = inner ℝ ((hfa.toLp fun x ↦ |f x|) ω) ((hga.toLp fun x ↦ |g x|) ω)
        rw [huf, hug]; simp [abs_mul, mul_comm]
    _ ≤ ‖hfa.toLp _‖ * ‖hga.toLp _‖ := real_inner_le_norm _ _
    _ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by rw [hn hfa, hn hga]

/-- **Closedness of strong orthogonality under $L^2$ convergence**: if `(MSeq k)` are strongly
orthogonal to `N` starting at `t₀`, `MSeq k → M` in `martingaleL2NormSq P t` for every `t`, and
`M t₀ * N t₀` is `ℱ t`-measurable for every `t`, then `M` and `N` are strongly orthogonal. -/
theorem IsStronglyOrthogonalMartingales.of_tendsto_martingaleL2NormSq_left
    [Preorder I] {ℱ : Filtration I mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ : I}
    {MSeq : ℕ → I → Ω → ℝ} {M N : I → Ω → ℝ}
    (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N)
    (h0_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ M t₀ ω * N t₀ ω))
    (horth : ∀ k, IsStronglyOrthogonalMartingales ℱ P t₀ (MSeq k) N)
    (hlim : ∀ t : I, Tendsto (fun k ↦ martingaleL2NormSq P t (MSeq k - M)) atTop (𝓝 0)) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M N := by
  refine ⟨hM, hN, ?_⟩
  have hadp : StronglyAdapted ℱ (fun t ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) :=
    fun t ↦ ((hM.1.stronglyMeasurable t).mul (hN.1.stronglyMeasurable t)).sub (h0_sm t)
  have hint : ∀ t, Integrable (fun ω ↦ M t ω * N t ω - M t₀ ω * N t₀ ω) P :=
    fun t ↦ ((hM.2 t).integrable_mul (hN.2 t)).sub ((hM.2 t₀).integrable_mul (hN.2 t₀))
  rw [hadp.martingale_iff_setIntegral_eq hint]; intro s t hst A hA
  have hdiff_zero : ∫ ω in A, (M t ω * N t ω - M s ω * N s ω) ∂P = 0 := by
    let bnd (k : ℕ) :=
      Real.sqrt (martingaleL2NormSq P t (MSeq k - M)) * Real.sqrt (martingaleL2NormSq P t N) +
      Real.sqrt (martingaleL2NormSq P s (MSeq k - M)) * Real.sqrt (martingaleL2NormSq P s N)
    have hbound (k : ℕ) : |∫ ω in A, (M t ω * N t ω - M s ω * N s ω) ∂P| ≤ bnd k := by
      have hd (u : I) : Integrable (fun ω ↦ (M u ω - MSeq k u ω) * N u ω) P :=
        ((hM.2 u).sub ((horth k).1.2 u)).integrable_mul (hN.2 u)
      have hMN : Integrable (fun ω ↦ M t ω * N t ω - M s ω * N s ω) P :=
        ((hM.2 t).integrable_mul (hN.2 t)).sub ((hM.2 s).integrable_mul (hN.2 s))
      have hKN : Integrable (fun ω ↦ MSeq k t ω * N t ω - MSeq k s ω * N s ω) P :=
        (((horth k).1.2 t).integrable_mul (hN.2 t)).sub
          (((horth k).1.2 s).integrable_mul (hN.2 s))
      rw [show ∫ ω in A, (M t ω * N t ω - M s ω * N s ω) ∂P =
          ∫ ω in A, (M t ω - MSeq k t ω) * N t ω ∂P -
          ∫ ω in A, (M s ω - MSeq k s ω) * N s ω ∂P by
        rw [← integral_sub (hd t).integrableOn (hd s).integrableOn, ← sub_zero (∫ ω in A, _ ∂P),
          ← setIntegral_prod_sub_zero_of_orth (horth k) hst hA,
          ← integral_sub hMN.integrableOn hKN.integrableOn]
        exact setIntegral_congr_fun (ℱ.le s A hA) fun _ _ ↦ by ring]
      have hcs (u : I) : |∫ ω in A, (M u ω - MSeq k u ω) * N u ω ∂P| ≤
          Real.sqrt (martingaleL2NormSq P u (MSeq k - M)) *
            Real.sqrt (martingaleL2NormSq P u N) := by
        have hle := abs_setIntegral_mul_le_sqrt_mul (A := A) (f := fun ω ↦ M u ω - MSeq k u ω)
          ((hM.2 u).sub ((horth k).1.2 u)) (hN.2 u)
        rwa [show ∫ ω, (M u ω - MSeq k u ω) ^ 2 ∂P = martingaleL2NormSq P u (MSeq k - M) by
            simp only [martingaleL2NormSq_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
            congr 1 with ω; ring,
          show ∫ ω, (N u ω) ^ 2 ∂P = martingaleL2NormSq P u N by
            simp only [martingaleL2NormSq_apply, Real.norm_eq_abs, sq_abs]] at hle
      exact (abs_sub _ _).trans (add_le_add (hcs t) (hcs s))
    have ht0 : Tendsto (fun k ↦ Real.sqrt (martingaleL2NormSq P t (MSeq k - M))) atTop (𝓝 0) :=
      Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp (hlim t)
    have hs0 : Tendsto (fun k ↦ Real.sqrt (martingaleL2NormSq P s (MSeq k - M))) atTop (𝓝 0) :=
      Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp (hlim s)
    have htend : Tendsto bnd atTop (𝓝 0) := by
      simpa only [bnd, zero_mul, add_zero] using (ht0.mul_const _).add (hs0.mul_const _)
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' htend hbound) (abs_nonneg _))
  have hsub := integral_sub (hint t).integrableOn (hint s).integrableOn (μ := P.restrict A)
  rw [show (fun ω ↦ (M t ω * N t ω - M t₀ ω * N t₀ ω) - (M s ω * N s ω - M t₀ ω * N t₀ ω)) =
      fun ω ↦ M t ω * N t ω - M s ω * N s ω by ext ω; ring, hdiff_zero] at hsub
  linarith

/-- Elementary predictable single-step integral `H ω * (X (min t b) ω - X (min t a) ω)`. -/
def elementaryStepIntegral [LinearOrder I] (a b : I) (H : Ω → ℝ) (X : I → Ω → ℝ)
    (t : I) (ω : Ω) : ℝ := H ω * (X (min t b) ω - X (min t a) ω)

@[simp, grind =] theorem elementaryStepIntegral_apply [LinearOrder I] (a b : I) (H : Ω → ℝ)
    (X : I → Ω → ℝ) (t : I) (ω : Ω) :
    elementaryStepIntegral a b H X t ω = H ω * (X (min t b) ω - X (min t a) ω) := rfl

theorem elementaryStepIntegral_eq_zero_of_le [LinearOrder I] {a b t : I} (hab : a ≤ b)
    (hta : t ≤ a) (H : Ω → ℝ) (X : I → Ω → ℝ) (ω : Ω) :
    elementaryStepIntegral a b H X t ω = 0 := by
  simp [elementaryStepIntegral_apply, min_eq_left (hta.trans hab), min_eq_left hta]

private lemma elementaryStepIntegral_sub_eq [LinearOrder I] {a b s t : I} (hab : a ≤ b)
    (H : Ω → ℝ) (X : I → Ω → ℝ) (ω : Ω) :
    elementaryStepIntegral a b H X t ω - elementaryStepIntegral a b H X s ω =
      H ω * (X (max a (min t b)) ω - X (max a (min s b)) ω) := by
  have h1 (r : I) : X (min r b) ω - X (min r a) ω = X (max a (min r b)) ω - X a ω := by
    by_cases hra : r ≤ a
    · simp [min_eq_left (hra.trans hab), min_eq_left hra, max_eq_left hra]
    · simp [min_eq_right (le_of_not_ge hra), max_eq_right (le_min (le_of_not_ge hra) hab)]
  simp only [elementaryStepIntegral_apply, h1 t, h1 s]; ring

private lemma step_interval_bounds [LinearOrder I] {a b s t : I} (hst : s ≤ t)
    (hne : max a (min s b) ≠ max a (min t b)) :
    s ≤ max a (min s b) ∧ a ≤ max a (min s b) ∧
      max a (min s b) ≤ max a (min t b) ∧ max a (min t b) ≤ t := by
  have hsb : s ≤ b := by
    by_contra h
    exact hne (by simp [min_eq_right (le_of_not_ge h), min_eq_right ((le_of_not_ge h).trans hst)])
  have hat : a < min t b := by
    by_contra h; have hta := le_of_not_gt h
    exact hne (by simp [max_eq_left ((min_le_min_right b hst).trans hta), max_eq_left hta])
  exact ⟨le_max_of_le_right (le_min le_rfl hsb), le_max_left _ _,
    max_le_max_left a (min_le_min_right b hst),
    max_le (hat.le.trans (min_le_left t b)) (min_le_left t b)⟩

/-- An elementary predictable step integral with bounded `ℱ a`-measurable weight is a centered
square-integrable martingale at every `t₀ ≤ a`. -/
theorem isCenteredL2Martingale_elementaryStepIntegral [LinearOrder I] {ℱ : Filtration I mΩ}
    {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ a b : I} (ht₀a : t₀ ≤ a) (hab : a ≤ b)
    {H : Ω → ℝ} {X : I → Ω → ℝ} (hH_sm : StronglyMeasurable[ℱ a] H)
    {C : ℝ} (hH_bdd : ∀ ω, |H ω| ≤ C) (hX : IsL2Martingale ℱ P X) :
    IsCenteredL2Martingale ℱ P t₀ (elementaryStepIntegral a b H X) := by
  let E := elementaryStepIntegral a b H X
  have hH_mΩ := hH_sm.mono (ℱ.le a)
  have hint (u v : I) : Integrable (fun ω ↦ H ω * (X v ω - X u ω)) P :=
    ((hX.1.integrable v).sub (hX.1.integrable u)).bdd_mul hH_mΩ.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hH_bdd ω)
  have hadp : StronglyAdapted ℱ E := fun t ↦ by
    by_cases hta : t ≤ a
    · rw [show E t = 0 from funext fun ω ↦ elementaryStepIntegral_eq_zero_of_le hab hta H X ω]
      exact stronglyMeasurable_const
    · exact (hH_sm.mono (ℱ.mono (le_of_not_ge hta))).mul
        (((hX.1.stronglyMeasurable (min t b)).mono (ℱ.mono (min_le_left t b))).sub
          ((hX.1.stronglyMeasurable (min t a)).mono (ℱ.mono (min_le_left t a))))
  refine ⟨⟨?_, fun t ↦ memLp_mul_of_bdd hH_mΩ hH_bdd ((hX.2 (min t b)).sub (hX.2 (min t a)))⟩,
    .of_forall fun ω ↦ elementaryStepIntegral_eq_zero_of_le hab ht₀a H X ω⟩
  rw [hadp.martingale_iff_setIntegral_eq fun t ↦ hint (min t a) (min t b)]
  intro s t hst A hA
  have hdiff : ∫ ω in A, (E t ω - E s ω) ∂P = 0 := by
    simp_rw [E, elementaryStepIntegral_sub_eq hab]
    by_cases heq : max a (min s b) = max a (min t b)
    · simp [heq]
    · obtain ⟨hsu, hau, huv, _⟩ := step_interval_bounds hst heq
      exact setIntegral_mul_inc_zero hsu huv (hH_sm.mono (ℱ.mono hau)) hX.1 (hint _ _) hA
  have hsub := integral_sub (hint (min t a) (min t b)).integrableOn
    (hint (min s a) (min s b)).integrableOn (μ := P.restrict A)
  change ∫ ω in A, (E t ω - E s ω) ∂P = ∫ ω in A, E t ω ∂P - ∫ ω in A, E s ω ∂P at hsub
  linarith

/-- Strong orthogonality transfers from `X` to any bounded predictable `elementaryStepIntegral`. -/
theorem isStronglyOrthogonalMartingales_elementaryStepIntegral [LinearOrder I]
    {ℱ : Filtration I mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ a b : I}
    (ht₀a : t₀ ≤ a) (hab : a ≤ b) {H : Ω → ℝ} {X N : I → Ω → ℝ}
    (hH_sm : StronglyMeasurable[ℱ a] H) {C : ℝ} (hH_bdd : ∀ ω, |H ω| ≤ C)
    (hXN : IsStronglyOrthogonalMartingales ℱ P t₀ X N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (elementaryStepIntegral a b H X) N := by
  let E := elementaryStepIntegral a b H X
  have hE := isCenteredL2Martingale_elementaryStepIntegral ht₀a hab hH_sm hH_bdd hXN.1
  have hE0 := elementaryStepIntegral_eq_zero_of_le hab ht₀a H X
  have hH_mΩ := hH_sm.mono (ℱ.le a)
  refine ⟨hE.1, hXN.2.1, ?_⟩
  have hadp : StronglyAdapted ℱ (fun t ω ↦ E t ω * N t ω - E t₀ ω * N t₀ ω) := fun t ↦ by
    simp only [E, hE0, zero_mul, sub_zero]
    exact (hE.1.1.stronglyMeasurable t).mul (hXN.2.1.1.stronglyMeasurable t)
  have hint : ∀ t, Integrable (fun ω ↦ E t ω * N t ω - E t₀ ω * N t₀ ω) P := fun t ↦ by
    simp only [E, hE0, zero_mul, sub_zero]; exact (hE.1.2 t).integrable_mul (hXN.2.1.2 t)
  rw [hadp.martingale_iff_setIntegral_eq hint]; intro s t hst A hA
  simp only [E, hE0, zero_mul, sub_zero]
  suffices hdiff : ∫ ω in A, (E t ω * N t ω - E s ω * N s ω) ∂P = 0 by
    have hsub := integral_sub ((hE.1.2 t).integrable_mul (hXN.2.1.2 t)).integrableOn
      ((hE.1.2 s).integrable_mul (hXN.2.1.2 s)).integrableOn (μ := P.restrict A)
    change ∫ ω in A, (E t ω * N t ω - E s ω * N s ω) ∂P =
      ∫ ω in A, E t ω * N t ω ∂P - ∫ ω in A, E s ω * N s ω ∂P at hsub
    linarith
  have h_cross : ∫ ω in A, (E t ω - E s ω) * (N t ω - N s ω) ∂P = 0 := by
    simp_rw [E, elementaryStepIntegral_sub_eq hab]
    set u := max a (min s b); set v := max a (min t b)
    by_cases heq : u = v
    · simp [heq]
    · obtain ⟨hsu, hau, huv, hvt⟩ := step_interval_bounds hst heq
      have hHX := memLp_mul_of_bdd hH_mΩ hH_bdd ((hXN.1.2 v).sub (hXN.1.2 u))
      have h1 : Integrable (fun ω ↦ H ω * (X v ω - X u ω) * (N v ω - N u ω)) P :=
        hHX.integrable_mul ((hXN.2.1.2 v).sub (hXN.2.1.2 u))
      have h2 : Integrable (fun ω ↦ (H ω * (X v ω - X u ω)) * (N t ω - N v ω)) P :=
        hHX.integrable_mul ((hXN.2.1.2 t).sub (hXN.2.1.2 v))
      have h3 : Integrable (fun ω ↦ (H ω * (N u ω - N s ω)) * (X v ω - X u ω)) P :=
        (memLp_mul_of_bdd hH_mΩ hH_bdd ((hXN.2.1.2 u).sub (hXN.2.1.2 s))).integrable_mul
          ((hXN.1.2 v).sub (hXN.1.2 u))
      have h12 : Integrable (fun ω ↦ H ω * (X v ω - X u ω) * (N v ω - N u ω) +
          H ω * (X v ω - X u ω) * (N t ω - N v ω)) P := h1.add h2
      have h2z := setIntegral_mul_inc_zero (U := fun ω ↦ H ω * (X v ω - X u ω))
        (hsu.trans huv) hvt ((hH_sm.mono (ℱ.mono (hau.trans huv))).mul
          ((hXN.1.1.stronglyMeasurable v).sub ((hXN.1.1.stronglyMeasurable u).mono (ℱ.mono huv))))
        hXN.2.1.1 h2 hA
      have h3z := setIntegral_mul_inc_zero (U := fun ω ↦ H ω * (N u ω - N s ω))
        hsu huv ((hH_sm.mono (ℱ.mono hau)).mul ((hXN.2.1.1.stronglyMeasurable u).sub
          ((hXN.2.1.1.stronglyMeasurable s).mono (ℱ.mono hsu)))) hXN.1.1 h3 hA
      simp_rw [show ∀ ω, H ω * (X v ω - X u ω) * (N t ω - N s ω) =
          (H ω * (X v ω - X u ω) * (N v ω - N u ω) + H ω * (X v ω - X u ω) * (N t ω - N v ω)) +
          H ω * (N u ω - N s ω) * (X v ω - X u ω) from fun _ ↦ by ring]
      rw [integral_add h12.integrableOn h3.integrableOn,
        integral_add h1.integrableOn h2.integrableOn,
        setIntegral_mul_inc_mul_zero (hH_sm.mono (ℱ.mono hau)) hH_bdd hXN hsu huv hA,
        h2z, h3z, add_zero, add_zero]
  have hN_int : Integrable (fun ω ↦ E s ω * (N t ω - N s ω)) P :=
    (hE.1.2 s).integrable_mul ((hXN.2.1.2 t).sub (hXN.2.1.2 s))
  have hE_int : Integrable (fun ω ↦ N s ω * (E t ω - E s ω)) P :=
    (hXN.2.1.2 s).integrable_mul ((hE.1.2 t).sub (hE.1.2 s))
  have hC_int : Integrable (fun ω ↦ (E t ω - E s ω) * (N t ω - N s ω)) P :=
    ((hE.1.2 t).sub (hE.1.2 s)).integrable_mul ((hXN.2.1.2 t).sub (hXN.2.1.2 s))
  have hNE : Integrable (fun ω ↦ E s ω * (N t ω - N s ω) + N s ω * (E t ω - E s ω)) P :=
    hN_int.add hE_int
  simp_rw [show ∀ ω, E t ω * N t ω - E s ω * N s ω = (E t ω - E s ω) * (N t ω - N s ω) +
      (E s ω * (N t ω - N s ω) + N s ω * (E t ω - E s ω)) from fun _ ↦ by ring]
  rw [integral_add hC_int.integrableOn hNE.integrableOn,
    integral_add hN_int.integrableOn hE_int.integrableOn, h_cross,
    setIntegral_mul_inc_zero le_rfl hst (hE.1.1.stronglyMeasurable s) hXN.2.1.1 hN_int hA,
    setIntegral_mul_inc_zero le_rfl hst (hXN.2.1.1.stronglyMeasurable s) hE.1.1 hE_int hA]
  norm_num

/-- Finite predictable step-sum vector stochastic integral
`∑ m : Fin n, ∑ i : ι, elementaryStepIntegral (a m) (b m) (H m i) (S i)`. -/
def elementaryVectorStochasticIntegral {ι : Type*} [Fintype ι] [LinearOrder I]
    {n : ℕ} (a b : Fin n → I) (H : Fin n → ι → Ω → ℝ) (S : ι → I → Ω → ℝ) : I → Ω → ℝ :=
  ∑ m : Fin n, ∑ i : ι, elementaryStepIntegral (a m) (b m) (H m i) (S i)

@[simp, grind =] theorem elementaryVectorStochasticIntegral_apply {ι : Type*} [Fintype ι]
    [LinearOrder I] {n : ℕ} (a b : Fin n → I) (H : Fin n → ι → Ω → ℝ) (S : ι → I → Ω → ℝ)
    (t : I) (ω : Ω) :
    elementaryVectorStochasticIntegral a b H S t ω =
      ∑ m : Fin n, ∑ i : ι, H m i ω * (S i (min t (b m)) ω - S i (min t (a m)) ω) := by
  simp [elementaryVectorStochasticIntegral, Finset.sum_apply, elementaryStepIntegral_apply]

private lemma isCenteredL2Martingale_finset_sum {κ : Type*} [Preorder I] {ℱ : Filtration I mΩ}
    {P : Measure Ω} {t₀ : I} (s : Finset κ) (F : κ → I → Ω → ℝ)
    (hF : ∀ k ∈ s, IsCenteredL2Martingale ℱ P t₀ (F k)) :
    IsCenteredL2Martingale ℱ P t₀ (∑ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isCenteredL2Martingale_zero ℱ P t₀
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hF x (Finset.mem_insert_self x s)).add (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

/-- Every bounded predictable `elementaryVectorStochasticIntegral` is a centered `L²` martingale. -/
theorem isCenteredL2Martingale_elementaryVectorStochasticIntegral {ι : Type*} [Fintype ι]
    [LinearOrder I] {ℱ : Filtration I mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ : I}
    {n : ℕ} {a b : Fin n → I} {H : Fin n → ι → Ω → ℝ} {S : ι → I → Ω → ℝ}
    (ht₀a : ∀ m, t₀ ≤ a m) (hab : ∀ m, a m ≤ b m)
    (hH_sm : ∀ m i, StronglyMeasurable[ℱ (a m)] (H m i))
    (hH_bdd : ∀ m i, ∃ C : ℝ, ∀ ω, |H m i ω| ≤ C) (hS : ∀ i, IsL2Martingale ℱ P (S i)) :
    IsCenteredL2Martingale ℱ P t₀ (elementaryVectorStochasticIntegral a b H S) := by
  refine isCenteredL2Martingale_finset_sum Finset.univ _ fun m _ ↦
    isCenteredL2Martingale_finset_sum Finset.univ _ fun i _ ↦ ?_
  obtain ⟨C, hC⟩ := hH_bdd m i
  exact isCenteredL2Martingale_elementaryStepIntegral (ht₀a m) (hab m) (hH_sm m i) hC (hS i)

/-- **Elementary strong orthogonality theorem**: strong orthogonality to every `S i` transfers to
every bounded predictable `elementaryVectorStochasticIntegral` against `S`. -/
theorem isStronglyOrthogonalMartingales_elementaryVectorStochasticIntegral {ι : Type*} [Fintype ι]
    [LinearOrder I] {ℱ : Filtration I mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ : I}
    {n : ℕ} {a b : Fin n → I} {H : Fin n → ι → Ω → ℝ} {S : ι → I → Ω → ℝ} {N : I → Ω → ℝ}
    (ht₀a : ∀ m, t₀ ≤ a m) (hab : ∀ m, a m ≤ b m)
    (hH_sm : ∀ m i, StronglyMeasurable[ℱ (a m)] (H m i))
    (hH_bdd : ∀ m i, ∃ C : ℝ, ∀ ω, |H m i ω| ≤ C) (hN : IsL2Martingale ℱ P N)
    (hSN : ∀ i, IsStronglyOrthogonalMartingales ℱ P t₀ (S i) N) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (elementaryVectorStochasticIntegral a b H S) N := by
  refine IsStronglyOrthogonalMartingales.finset_sum_left Finset.univ hN fun m _ ↦
    IsStronglyOrthogonalMartingales.finset_sum_left Finset.univ hN fun i _ ↦ ?_
  obtain ⟨C, hC⟩ := hH_bdd m i
  exact isStronglyOrthogonalMartingales_elementaryStepIntegral (ht₀a m) (hab m) (hH_sm m i) hC
    (hSN i)

/-- Predicate stating that `M` is a bounded predictable `elementaryVectorStochasticIntegral`. -/
def IsElementaryVectorIntegral {ι : Type*} [Fintype ι] [LinearOrder I]
    (ℱ : Filtration I mΩ) (t₀ : I) (S : ι → I → Ω → ℝ) (M : I → Ω → ℝ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → I) (H : Fin n → ι → Ω → ℝ),
    (∀ m, t₀ ≤ a m) ∧ (∀ m, a m ≤ b m) ∧ (∀ m i, StronglyMeasurable[ℱ (a m)] (H m i)) ∧
    (∀ m i, ∃ C : ℝ, ∀ ω, |H m i ω| ≤ C) ∧ M = elementaryVectorStochasticIntegral a b H S

/-- Predicate stating that `M` is the time-by-time `L²(P)` limit of elementary vector integrals. -/
def IsApproximableByElementary {ι : Type*} [Fintype ι] [LinearOrder I]
    (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I) (S : ι → I → Ω → ℝ) (M : I → Ω → ℝ) : Prop :=
  ∃ MSeq : ℕ → I → Ω → ℝ, (∀ k, IsElementaryVectorIntegral ℱ t₀ S (MSeq k)) ∧
    ∀ t : I, Tendsto (fun k ↦ martingaleL2NormSq P t (MSeq k - M)) atTop (𝓝 0)

theorem IsElementaryVectorIntegral.isApproximableByElementary {ι : Type*} [Fintype ι]
    [LinearOrder I] {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I}
    {S : ι → I → Ω → ℝ} {M : I → Ω → ℝ} (hM : IsElementaryVectorIntegral ℱ t₀ S M) :
    IsApproximableByElementary ℱ P t₀ S M :=
  ⟨fun _ ↦ M, fun _ ↦ hM, fun _ ↦ by
    simpa only [sub_self, martingaleL2NormSq_zero] using tendsto_const_nhds⟩

end ElementaryAndClosure

/-! ### Intrinsic vector stochastic integrals and orthogonal stable subspaces -/

section VectorStochasticIntegralAndStableSubspace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Intrinsic predicate characterizing `J : L →ₗ[ℝ] (ℝ → Ω → ℝ)` as a vector stochastic integral
against `S` over `[t₀, T]` with clock `ν` and covariation density `C`. -/
def IsVectorStochasticIntegral {ι L : Type*} [Fintype ι] [AddCommGroup L] [Module ℝ L]
    (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (t₀ T : ℝ)
    (S : ι → ℝ → Ω → ℝ) (ν : Ω → Measure ℝ) (C : ℝ → Ω → Matrix ι ι ℝ)
    (toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)) (J : L →ₗ[ℝ] (ℝ → Ω → ℝ)) : Prop :=
  (∀ h : L, IsCenteredL2Martingale ℱ P t₀ (J h)) ∧ (∀ h : L, J h t₀ = 0) ∧
  (∀ h : L, IsApproximableByElementary ℱ P t₀ S (J h)) ∧
  ∀ h k : L, martingaleL2Inner P T (J h) (J k) = vectorL2Inner P t₀ T ν C (toProc h) (toProc k)

@[simp, grind =] theorem isVectorStochasticIntegral_iff {ι L : Type*} [Fintype ι]
    [AddCommGroup L] [Module ℝ L] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ}
    {S : ι → ℝ → Ω → ℝ} {ν : Ω → Measure ℝ} {C : ℝ → Ω → Matrix ι ι ℝ}
    {toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)} {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)} :
    IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J ↔
      (∀ h : L, IsCenteredL2Martingale ℱ P t₀ (J h)) ∧ (∀ h : L, J h t₀ = 0) ∧
      (∀ h : L, IsApproximableByElementary ℱ P t₀ S (J h)) ∧
      ∀ h k : L,
        martingaleL2Inner P T (J h) (J k) = vectorL2Inner P t₀ T ν C (toProc h) (toProc k) :=
  Iff.rfl

/-- Stable subspace generated by `J : L →ₗ[ℝ] (ℝ → Ω → ℝ)`, canonically `LinearMap.range J`. -/
def stableSubspace {L : Type*} [AddCommGroup L] [Module ℝ L]
    (J : L →ₗ[ℝ] (ℝ → Ω → ℝ)) : Submodule ℝ (ℝ → Ω → ℝ) := LinearMap.range J

@[simp, grind =] theorem mem_stableSubspace_iff {L : Type*} [AddCommGroup L] [Module ℝ L]
    {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)} {M : ℝ → Ω → ℝ} :
    M ∈ stableSubspace J ↔ ∃ h : L, J h = M := LinearMap.mem_range

section IntegralOrthogonality

variable {ι ι₁ ι₂ L L₁ L₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
  [AddCommGroup L] [Module ℝ L] [AddCommGroup L₁] [Module ℝ L₁] [AddCommGroup L₂] [Module ℝ L₂]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T : ℝ}
  {S : ι → ℝ → Ω → ℝ} {S₁ : ι₁ → ℝ → Ω → ℝ} {S₂ : ι₂ → ℝ → Ω → ℝ}
  {ν ν₁ ν₂ : Ω → Measure ℝ}
  {C : ℝ → Ω → Matrix ι ι ℝ} {C₁ : ℝ → Ω → Matrix ι₁ ι₁ ℝ} {C₂ : ℝ → Ω → Matrix ι₂ ι₂ ℝ}
  {toProc : L →ₗ[ℝ] (ℝ → Ω → ι → ℝ)} {toProc₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ι₁ → ℝ)}
  {toProc₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ι₂ → ℝ)}
  {J : L →ₗ[ℝ] (ℝ → Ω → ℝ)} {J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ)} {J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ)}

theorem IsVectorStochasticIntegral.martingaleL2NormSq_eq
    (hJ : IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J) (h : L) :
    martingaleL2NormSq P T (J h) = vectorL2NormSq P t₀ T ν C (toProc h) := by
  rw [← martingaleL2Inner_self, hJ.2.2.2 h h]; rfl

/-- **Jacod strong-orthogonality preservation theorem**: if `N` is strongly orthogonal to every
component `S i`, then `J h` is strongly orthogonal to `N` for every `h : L`. -/
theorem IsVectorStochasticIntegral.stronglyOrthogonal_of_forall_component
    [SigmaFiniteFiltration P ℱ] (hJ : IsVectorStochasticIntegral ℱ P t₀ T S ν C toProc J)
    {N : ℝ → Ω → ℝ} (hN : IsL2Martingale ℱ P N)
    (hSN : ∀ i, IsStronglyOrthogonalMartingales ℱ P t₀ (S i) N) (h : L) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (J h) N := by
  obtain ⟨MSeq, hMSeq, hlim⟩ := hJ.2.2.1 h
  refine IsStronglyOrthogonalMartingales.of_tendsto_martingaleL2NormSq_left (hJ.1 h).1 hN
    (fun _ ↦ by simp only [hJ.2.1 h, Pi.zero_apply, zero_mul]; exact stronglyMeasurable_const)
    (fun k ↦ ?_) hlim
  obtain ⟨_, _, _, _, ht₀a, hab, hH_sm, hH_bdd, hEq⟩ := hMSeq k
  rw [hEq]
  exact isStronglyOrthogonalMartingales_elementaryVectorStochasticIntegral
    ht₀a hab hH_sm hH_bdd hN hSN

/-- **Mutual strong orthogonality of vector stochastic integrals**: mutually strongly orthogonal
driving families `S₁` and `S₂` produce strongly orthogonal vector stochastic integrals. -/
theorem IsVectorStochasticIntegral.stronglyOrthogonal_integral_of_mutuallyOrthogonal
    [SigmaFiniteFiltration P ℱ]
    (hJ₁ : IsVectorStochasticIntegral ℱ P t₀ T S₁ ν₁ C₁ toProc₁ J₁)
    (hJ₂ : IsVectorStochasticIntegral ℱ P t₀ T S₂ ν₂ C₂ toProc₂ J₂)
    (hS : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₂) (h₁ : L₁) (h₂ : L₂) :
    IsStronglyOrthogonalMartingales ℱ P t₀ (J₁ h₁) (J₂ h₂) := by
  by_cases hι₂ : IsEmpty ι₂
  · obtain ⟨MSeq, hMSeq, hlim⟩ := hJ₂.2.2.1 h₂
    have hMSeq0 : ∀ k, MSeq k = 0 := fun k ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := hMSeq k
      rw [hEq]; ext t ω; simp [elementaryVectorStochasticIntegral_apply]
    refine (IsStronglyOrthogonalMartingales.of_tendsto_martingaleL2NormSq_left (hJ₂.1 h₂).1
      (hJ₁.1 h₁).1
      (fun _ ↦ by simp only [hJ₂.2.1 h₂, Pi.zero_apply, zero_mul]; exact stronglyMeasurable_const)
      (fun k ↦ by rw [hMSeq0 k]; exact isStronglyOrthogonalMartingales_zero_left t₀ (hJ₁.1 h₁).1)
      hlim).symm
  · obtain ⟨i₂⟩ := not_isEmpty_iff.mp hι₂
    exact hJ₁.stronglyOrthogonal_of_forall_component (hJ₂.1 h₂).1 (fun i₁ ↦
      (hJ₂.stronglyOrthogonal_of_forall_component (hS i₁ i₂).1
        (fun j₂ ↦ (hS i₁ j₂).symm) h₂).symm) h₁

/-- Mutual strong orthogonality of driving martingales forces `L²(P)` orthogonality at `T ≥ t₀`. -/
theorem IsVectorStochasticIntegral.martingaleL2Inner_integral_eq_zero_of_mutuallyOrth
    [SigmaFiniteFiltration P ℱ] (ht₀ : t₀ ≤ T)
    (hJ₁ : IsVectorStochasticIntegral ℱ P t₀ T S₁ ν₁ C₁ toProc₁ J₁)
    (hJ₂ : IsVectorStochasticIntegral ℱ P t₀ T S₂ ν₂ C₂ toProc₂ J₂)
    (hS : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₂) (h₁ : L₁) (h₂ : L₂) :
    martingaleL2Inner P T (J₁ h₁) (J₂ h₂) = 0 :=
  (hJ₁.stronglyOrthogonal_integral_of_mutuallyOrthogonal hJ₂ hS h₁ h₂).martingaleL2Inner_eq_zero
    ((hJ₁.1 h₁).2.mono fun _ hω ↦ by simp [hω]) ht₀

/-- Elements of `stableSubspace J₁` and `stableSubspace J₂` are strongly orthogonal whenever `S₁`
and `S₂` are mutually strongly orthogonal. -/
theorem IsVectorStochasticIntegral.stronglyOrthogonal_of_mem_stableSubspace
    [SigmaFiniteFiltration P ℱ]
    (hJ₁ : IsVectorStochasticIntegral ℱ P t₀ T S₁ ν₁ C₁ toProc₁ J₁)
    (hJ₂ : IsVectorStochasticIntegral ℱ P t₀ T S₂ ν₂ C₂ toProc₂ J₂)
    (hS : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₂)
    {M₁ M₂ : ℝ → Ω → ℝ} (hM₁ : M₁ ∈ stableSubspace J₁) (hM₂ : M₂ ∈ stableSubspace J₂) :
    IsStronglyOrthogonalMartingales ℱ P t₀ M₁ M₂ := by
  obtain ⟨h₁, rfl⟩ := mem_stableSubspace_iff.mp hM₁
  obtain ⟨h₂, rfl⟩ := mem_stableSubspace_iff.mp hM₂
  exact hJ₁.stronglyOrthogonal_integral_of_mutuallyOrthogonal hJ₂ hS h₁ h₂

end IntegralOrthogonality

/-! ### Finite-family and three-block orthogonal direct sum decompositions -/

section FamilyAndTriple

variable {κ : Type*} [Fintype κ] {L : κ → Type*} [∀ k, AddCommGroup (L k)] [∀ k, Module ℝ (L k)]

/-- Sum linear map `(∀ k : κ, L k) →ₗ[ℝ] (ℝ → Ω → ℝ)` sending `h ↦ ∑ k, J k (h k)`. -/
def familySumLinearMap (J : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ℝ)) : (∀ k, L k) →ₗ[ℝ] (ℝ → Ω → ℝ) where
  toFun h := ∑ k : κ, J k (h k)
  map_add' _ _ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [map_smul, Finset.smul_sum]

@[simp, grind =] theorem familySumLinearMap_apply (J : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ℝ))
    (h : ∀ k, L k) : familySumLinearMap J h = ∑ k : κ, J k (h k) := rfl

/-- The stable subspace generated by `familySumLinearMap J` equals `⨆ k, stableSubspace (J k)`. -/
theorem stableSubspace_familySumLinearMap_eq_iSup (J : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ℝ)) :
    stableSubspace (familySumLinearMap J) = ⨆ k : κ, stableSubspace (J k) := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
  · rintro _ ⟨h, rfl⟩
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.mem_iSup_of_mem k (mem_stableSubspace_iff.mpr ⟨h k, rfl⟩)
  · rintro _ ⟨hk, rfl⟩
    refine mem_stableSubspace_iff.mpr ⟨Pi.single k hk, ?_⟩
    rw [familySumLinearMap_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'

/-- Existence of a block decomposition `M = ∑ k, J k (h k)` for `M ∈ ⨆ k, stableSubspace (J k)`. -/
theorem exists_family_decomposition (J : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ℝ)) {M : ℝ → Ω → ℝ}
    (hM : M ∈ ⨆ k : κ, stableSubspace (J k)) : ∃ h : ∀ k, L k, familySumLinearMap J h = M := by
  rwa [← stableSubspace_familySumLinearMap_eq_iSup, mem_stableSubspace_iff] at hM

section FamilyOrthogonal

variable {ι : κ → Type*} [∀ k, Fintype (ι k)]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ T : ℝ}
  {S : ∀ k, ι k → ℝ → Ω → ℝ} {ν : κ → Ω → Measure ℝ}
  {C : ∀ k, ℝ → Ω → Matrix (ι k) (ι k) ℝ} {toProc : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ι k → ℝ)}
  {J : ∀ k, L k →ₗ[ℝ] (ℝ → Ω → ℝ)}

/-- **Finite-family Pythagorean identity** for pairwise mutually strongly orthogonal blocks. -/
theorem martingaleL2NormSq_familySum_eq (ht₀ : t₀ ≤ T)
    (hJ : ∀ k, IsVectorStochasticIntegral ℱ P t₀ T (S k) (ν k) (C k) (toProc k) (J k))
    (hS : Pairwise fun k₁ k₂ ↦ AreMutuallyStronglyOrthogonal ℱ P t₀ (S k₁) (S k₂)) (h : ∀ k, L k) :
    martingaleL2NormSq P T (familySumLinearMap J h) =
      ∑ k : κ, martingaleL2NormSq P T (J k (h k)) := by
  have hpair : IsPairwiseStronglyOrthogonal ℱ P t₀ (fun k ↦ J k (h k)) := fun k₁ k₂ hne ↦
    (hJ k₁).stronglyOrthogonal_integral_of_mutuallyOrthogonal (hJ k₂) (hS hne) (h k₁) (h k₂)
  exact hpair.martingaleL2NormSq_finset_sum_eq (fun k _ ↦ ((hJ k).1 (h k)).2) ht₀

/-- **Finite-family block uniqueness**: if pairwise mutually strongly orthogonal blocks have
`P`-a.e. equal sums at `T ≥ t₀`, then each block agrees `P`-a.e. at every `t ≤ T`. -/
theorem ae_eq_of_familySum_ae_eq (ht₀ : t₀ ≤ T)
    (hJ : ∀ k, IsVectorStochasticIntegral ℱ P t₀ T (S k) (ν k) (C k) (toProc k) (J k))
    (hS : Pairwise fun k₁ k₂ ↦ AreMutuallyStronglyOrthogonal ℱ P t₀ (S k₁) (S k₂))
    {h₁ h₂ : ∀ k, L k} (heq : familySumLinearMap J h₁ T =ᵐ[P] familySumLinearMap J h₂ T)
    (k : κ) {t : ℝ} (ht : t ≤ T) : J k (h₁ k) t =ᵐ[P] J k (h₂ k) t := by
  have hdiff0 : martingaleL2NormSq P T (familySumLinearMap J (h₁ - h₂)) = 0 := by
    rw [map_sub, martingaleL2NormSq_apply]
    refine integral_eq_zero_of_ae (heq.mono fun ω hω ↦ ?_)
    simp only [Pi.sub_apply, Pi.zero_apply, hω, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [martingaleL2NormSq_familySum_eq ht₀ hJ hS (h₁ - h₂)] at hdiff0
  have hk0 : martingaleL2NormSq P T (J k (h₁ k - h₂ k)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ martingaleL2NormSq_nonneg P T _).mp hdiff0 k
      (Finset.mem_univ k)
  rw [map_sub] at hk0
  exact ((hJ k).1 (h₁ k)).1.ae_eq_of_normSq_sub_eq_zero ((hJ k).1 (h₂ k)).1 hk0 ht

end FamilyOrthogonal

end FamilyAndTriple

section TripleBlock

variable {L₁ L₂ L₃ : Type*} [AddCommGroup L₁] [Module ℝ L₁] [AddCommGroup L₂] [Module ℝ L₂]
  [AddCommGroup L₃] [Module ℝ L₃]

/-- Three-block sum linear map `L₁ × L₂ × L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)`. -/
def tripleLinearMap (J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ)) (J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ))
    (J₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)) : L₁ × L₂ × L₃ →ₗ[ℝ] (ℝ → Ω → ℝ) where
  toFun h := J₁ h.1 + J₂ h.2.1 + J₃ h.2.2
  map_add' _ _ := by simp [map_add]; abel
  map_smul' _ _ := by simp [map_smul, smul_add]

@[simp, grind =] theorem tripleLinearMap_apply (J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ))
    (J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ)) (J₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)) (h₁ : L₁) (h₂ : L₂) (h₃ : L₃) :
    tripleLinearMap J₁ J₂ J₃ (h₁, h₂, h₃) = J₁ h₁ + J₂ h₂ + J₃ h₃ := rfl

theorem stableSubspace_tripleLinearMap_eq (J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ))
    (J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ)) (J₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)) :
    stableSubspace (tripleLinearMap J₁ J₂ J₃) =
      stableSubspace J₁ ⊔ stableSubspace J₂ ⊔ stableSubspace J₃ := by
  refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
  · rintro _ ⟨⟨h₁, h₂, h₃⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (mem_stableSubspace_iff.mpr ⟨h₁, rfl⟩)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (mem_stableSubspace_iff.mpr ⟨h₂, rfl⟩))))
      (Submodule.mem_sup_right (mem_stableSubspace_iff.mpr ⟨h₃, rfl⟩))
  · rintro _ ⟨h₁, rfl⟩; exact mem_stableSubspace_iff.mpr ⟨(h₁, 0, 0), by simp⟩
  · rintro _ ⟨h₂, rfl⟩; exact mem_stableSubspace_iff.mpr ⟨(0, h₂, 0), by simp⟩
  · rintro _ ⟨h₃, rfl⟩; exact mem_stableSubspace_iff.mpr ⟨(0, 0, h₃), by simp⟩

/-- Existence of a three-block decomposition `M = J₁ h₁ + J₂ h₂ + J₃ h₃`. -/
theorem exists_triple_decomposition (J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ)) (J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ))
    (J₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)) {M : ℝ → Ω → ℝ}
    (hM : M ∈ stableSubspace J₁ ⊔ stableSubspace J₂ ⊔ stableSubspace J₃) :
    ∃ h₁ : L₁, ∃ h₂ : L₂, ∃ h₃ : L₃, J₁ h₁ + J₂ h₂ + J₃ h₃ = M := by
  rw [← stableSubspace_tripleLinearMap_eq, mem_stableSubspace_iff] at hM
  obtain ⟨⟨h₁, h₂, h₃⟩, rfl⟩ := hM; exact ⟨h₁, h₂, h₃, rfl⟩

section TripleOrthogonal

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {t₀ T : ℝ}
  {S₁ : ι₁ → ℝ → Ω → ℝ} {S₂ : ι₂ → ℝ → Ω → ℝ} {S₃ : ι₃ → ℝ → Ω → ℝ} {ν₁ ν₂ ν₃ : Ω → Measure ℝ}
  {C₁ : ℝ → Ω → Matrix ι₁ ι₁ ℝ} {C₂ : ℝ → Ω → Matrix ι₂ ι₂ ℝ} {C₃ : ℝ → Ω → Matrix ι₃ ι₃ ℝ}
  {toProc₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ι₁ → ℝ)} {toProc₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ι₂ → ℝ)}
  {toProc₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ι₃ → ℝ)}
  {J₁ : L₁ →ₗ[ℝ] (ℝ → Ω → ℝ)} {J₂ : L₂ →ₗ[ℝ] (ℝ → Ω → ℝ)} {J₃ : L₃ →ₗ[ℝ] (ℝ → Ω → ℝ)}
  (ht₀ : t₀ ≤ T) (hJ₁ : IsVectorStochasticIntegral ℱ P t₀ T S₁ ν₁ C₁ toProc₁ J₁)
  (hJ₂ : IsVectorStochasticIntegral ℱ P t₀ T S₂ ν₂ C₂ toProc₂ J₂)
  (hJ₃ : IsVectorStochasticIntegral ℱ P t₀ T S₃ ν₃ C₃ toProc₃ J₃)
  (h12 : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₂)
  (h13 : AreMutuallyStronglyOrthogonal ℱ P t₀ S₁ S₃)
  (h23 : AreMutuallyStronglyOrthogonal ℱ P t₀ S₂ S₃)

include ht₀ hJ₁ hJ₂ hJ₃ h12 h13 h23

/-- **Three-block Pythagorean identity** under pairwise mutual strong orthogonality. -/
theorem martingaleL2NormSq_triple_add_eq (h₁ : L₁) (h₂ : L₂) (h₃ : L₃) :
    martingaleL2NormSq P T (J₁ h₁ + J₂ h₂ + J₃ h₃) =
      martingaleL2NormSq P T (J₁ h₁) + martingaleL2NormSq P T (J₂ h₂) +
        martingaleL2NormSq P T (J₃ h₃) := by
  have ho12 := hJ₁.stronglyOrthogonal_integral_of_mutuallyOrthogonal hJ₂ h12 h₁ h₂
  have ho13 := hJ₁.stronglyOrthogonal_integral_of_mutuallyOrthogonal hJ₃ h13 h₁ h₃
  have ho23 := hJ₂.stronglyOrthogonal_integral_of_mutuallyOrthogonal hJ₃ h23 h₂ h₃
  rw [(ho13.add_left ho23).martingaleL2NormSq_add_eq
        ((hJ₃.1 h₃).2.mono fun _ hω ↦ by simp [hω]) ht₀,
    ho12.martingaleL2NormSq_add_eq ((hJ₁.1 h₁).2.mono fun _ hω ↦ by simp [hω]) ht₀]

/-- **Three-block uniqueness**: pairwise mutual strong orthogonality forces all three blocks of
`J₁ h₁ + J₂ h₂ + J₃ h₃` to agree `P`-a.e. at every `t ≤ T` whenever their terminal sums do. -/
theorem ae_eq_of_triple_sum_ae_eq {h₁ h₁' : L₁} {h₂ h₂' : L₂} {h₃ h₃' : L₃}
    (heq : (J₁ h₁ + J₂ h₂ + J₃ h₃) T =ᵐ[P] (J₁ h₁' + J₂ h₂' + J₃ h₃') T) {t : ℝ} (ht : t ≤ T) :
    J₁ h₁ t =ᵐ[P] J₁ h₁' t ∧ J₂ h₂ t =ᵐ[P] J₂ h₂' t ∧ J₃ h₃ t =ᵐ[P] J₃ h₃' t := by
  have hsum0 : martingaleL2NormSq P T (J₁ (h₁ - h₁') + J₂ (h₂ - h₂') + J₃ (h₃ - h₃')) = 0 := by
    rw [martingaleL2NormSq_apply]
    refine integral_eq_zero_of_ae (heq.mono fun ω hω ↦ ?_)
    have hpt : (J₁ (h₁ - h₁') + J₂ (h₂ - h₂') + J₃ (h₃ - h₃')) T ω =
        (J₁ h₁ + J₂ h₂ + J₃ h₃) T ω - (J₁ h₁' + J₂ h₂' + J₃ h₃') T ω := by
      simp only [map_sub, Pi.add_apply, Pi.sub_apply]; ring
    simp only [Pi.zero_apply, hpt, hω, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [martingaleL2NormSq_triple_add_eq ht₀ hJ₁ hJ₂ hJ₃ h12 h13 h23, map_sub, map_sub, map_sub]
    at hsum0
  have hn1 := martingaleL2NormSq_nonneg P T (J₁ h₁ - J₁ h₁')
  have hn2 := martingaleL2NormSq_nonneg P T (J₂ h₂ - J₂ h₂')
  have hn3 := martingaleL2NormSq_nonneg P T (J₃ h₃ - J₃ h₃')
  exact ⟨((hJ₁.1 h₁).1).ae_eq_of_normSq_sub_eq_zero ((hJ₁.1 h₁').1) (by linarith) ht,
    ((hJ₂.1 h₂).1).ae_eq_of_normSq_sub_eq_zero ((hJ₂.1 h₂').1) (by linarith) ht,
    ((hJ₃.1 h₃).1).ae_eq_of_normSq_sub_eq_zero ((hJ₃.1 h₃').1) (by linarith) ht⟩

end TripleOrthogonal

end TripleBlock

end VectorStochasticIntegralAndStableSubspace

/-! ### Non-vacuity, non-tautology, and disjunctive-orthogonality counterexample witnesses -/

section Witnesses

private noncomputable abbrev coinProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable abbrev twoCoinP : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ coinProb

private def twoCoinRealFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq t := if t < 1 then ⊥ else inferInstance
  mono' _ _ hst := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | linarith
  le' _ := by split_ifs; exacts [bot_le, le_rfl]

private def twoCoinRealWalk (i : Fin 2) (t : ℝ) (ω : Fin 2 → Bool) : ℝ :=
  if t < 1 then 0 else if ω i then 1 else -1

private lemma integral_twoCoinP (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoCoinP = (1 / 4 : ℝ) *
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  have hcomp := ((measurePreserving_finTwoArrow coinProb).symm.integral_comp' f).symm
  rw [hcomp, integral_prod _ Integrable.of_finite]
  simp only [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul]
  have hpair (a b : Bool) : MeasurableEquiv.finTwoArrow.symm (a, b) = ![a, b] := by
    ext j; fin_cases j <;> rfl
  simp only [hpair]; norm_num; ring

private lemma stronglyAdapted_twoCoinRealWalk (i : Fin 2) :
    StronglyAdapted twoCoinRealFiltration (twoCoinRealWalk i) := fun t ↦ by
  by_cases ht : t < 1
  · rw [show twoCoinRealFiltration t = ⊥ from ite_eq_left ht,
      show twoCoinRealWalk i t = 0 from funext fun ω ↦ by simp [twoCoinRealWalk, ht]]
    exact stronglyMeasurable_const
  · rw [show twoCoinRealFiltration t = (inferInstance : MeasurableSpace (Fin 2 → Bool)) from
        ite_eq_right ht,
      show twoCoinRealWalk i t = fun ω ↦ if ω i then (1 : ℝ) else -1 from
        funext fun ω ↦ by simp [twoCoinRealWalk, ht]]
    exact (Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i))
      measurable_const measurable_const).stronglyMeasurable

private lemma martingale_twoCoinReal_of_jump {X : ℝ → (Fin 2 → Bool) → ℝ}
    (hadp : StronglyAdapted twoCoinRealFiltration X)
    (hpre : ∀ t < 1, X t = 0) (hpost : ∀ t ≥ 1, X t = X 1) (hint : ∫ ω, X 1 ω ∂twoCoinP = 0) :
    Martingale X twoCoinRealFiltration twoCoinP := by
  rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ Integrable.of_finite]
  intro s t hst A hA
  by_cases hs : s < 1
  · rw [show twoCoinRealFiltration s = ⊥ from ite_eq_left hs] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, hpre s hs, Pi.zero_apply, integral_zero]
      by_cases ht : t < 1
      · simp [hpre t ht]
      · rw [hpost t (le_of_not_gt ht), hint]
  · rw [hpost s (le_of_not_gt hs), hpost t ((le_of_not_gt hs).trans hst)]

private lemma isCenteredL2Martingale_twoCoinRealWalk (i : Fin 2) :
    IsCenteredL2Martingale twoCoinRealFiltration twoCoinP 0 (twoCoinRealWalk i) :=
  ⟨⟨martingale_twoCoinReal_of_jump (stronglyAdapted_twoCoinRealWalk i)
      (fun t ht ↦ funext fun ω ↦ by simp [twoCoinRealWalk, ht])
      (fun t ht ↦ funext fun ω ↦ by simp [twoCoinRealWalk, not_lt.mpr ht])
      (by rw [integral_twoCoinP]; fin_cases i <;> simp [twoCoinRealWalk]),
    fun t ↦ MemLp.of_bound
      ((stronglyAdapted_twoCoinRealWalk i t).mono (twoCoinRealFiltration.le t)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by dsimp only [twoCoinRealWalk]; split_ifs <;> norm_num)⟩,
    .of_forall fun _ ↦ by simp [twoCoinRealWalk]⟩

private lemma stronglyOrthogonal_twoCoinRealWalk :
    IsStronglyOrthogonalMartingales twoCoinRealFiltration twoCoinP 0
      (twoCoinRealWalk 0) (twoCoinRealWalk 1) := by
  have hprod_adp : StronglyAdapted twoCoinRealFiltration
      (fun t ω ↦ twoCoinRealWalk 0 t ω * twoCoinRealWalk 1 t ω -
        twoCoinRealWalk 0 0 ω * twoCoinRealWalk 1 0 ω) := fun t ↦ by
    simp only [twoCoinRealWalk, zero_lt_one, ↓reduceIte, mul_zero, sub_zero]
    exact (stronglyAdapted_twoCoinRealWalk 0 t).mul (stronglyAdapted_twoCoinRealWalk 1 t)
  refine ⟨(isCenteredL2Martingale_twoCoinRealWalk 0).1,
    (isCenteredL2Martingale_twoCoinRealWalk 1).1, martingale_twoCoinReal_of_jump hprod_adp
      (fun t ht ↦ funext fun ω ↦ by simp [twoCoinRealWalk, ht])
      (fun t ht ↦ funext fun ω ↦ by simp [twoCoinRealWalk, not_lt.mpr ht])
      (by rw [integral_twoCoinP]; simp [twoCoinRealWalk])⟩

private def scalarWalkIntegral (i : Fin 2) : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → ℝ) where
  toFun c t ω := c * twoCoinRealWalk i t ω
  map_add' _ _ := by ext t ω; simp [add_mul]
  map_smul' _ _ := by ext t ω; simp [smul_eq_mul, mul_assoc]

private def scalarToProc : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → Fin 1 → ℝ) where
  toFun c _ _ _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isVectorStochasticIntegral_scalarWalkIntegral (i : Fin 2) :
    IsVectorStochasticIntegral twoCoinRealFiltration twoCoinP 0 1
      (fun _ : Fin 1 ↦ twoCoinRealWalk i) (fun _ ↦ volume)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) scalarToProc (scalarWalkIntegral i) := by
  refine ⟨fun c ↦ (isCenteredL2Martingale_twoCoinRealWalk i).smul c,
    fun c ↦ funext fun _ ↦ by simp [scalarWalkIntegral, twoCoinRealWalk], fun c ↦ ?_,
    fun c₁ c₂ ↦ ?_⟩
  · refine IsElementaryVectorIntegral.isApproximableByElementary
      ⟨1, fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ), fun _ _ _ ↦ c, fun _ ↦ le_rfl, fun _ ↦ zero_le_one,
        fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ ⟨|c|, fun _ ↦ le_rfl⟩, ?_⟩
    ext t ω
    simp only [scalarWalkIntegral, LinearMap.coe_mk, AddHom.coe_mk,
      elementaryVectorStochasticIntegral_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [show twoCoinRealWalk i (min t 0) ω = 0 by
        simp [twoCoinRealWalk, (min_le_right t 0).trans_lt zero_lt_one],
      show twoCoinRealWalk i (min t 1) ω = twoCoinRealWalk i t ω by
        by_cases ht : t < 1
        · simp [twoCoinRealWalk, ht, (min_le_left t 1).trans_lt ht]
        · simp [twoCoinRealWalk, ht, min_eq_right (le_of_not_gt ht)], sub_zero]
  · simp only [martingaleL2Inner_apply, vectorL2Inner_apply, scalarWalkIntegral, scalarToProc,
      LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
      covMatrixBilinearForm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, one_mul, Measure.real, ENNReal.toReal_one, smul_eq_mul, integral_const,
      measure_univ]
    rw [integral_twoCoinP]; fin_cases i <;> simp [twoCoinRealWalk, Real.volume_Ioc] <;> ring

/-- Non-vacuity and non-tautology witness on `(Fin 2 → Bool)` for `IsCovariationDensityMatrix`. -/
theorem exists_isCovariationDensityMatrix_witness_finTwo :
    ∃ (q : Fin 2 → Fin 2 → ℝ → (Fin 2 → Bool) → ℝ)
      (C C' : ℝ → (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → Bool),
      Nontrivial (Fin 2 → Bool) ∧ (∀ ω', IsCovariationDensityMatrix q (fun _ ↦ volume) C 0 1 ω') ∧
      (∀ ω', predictableVariationClock q 1 ω' = 2) ∧
      ¬ IsCovariationDensityMatrix q (fun _ ↦ volume) C' 0 1 ω := by
  let q : Fin 2 → Fin 2 → ℝ → (Fin 2 → Bool) → ℝ := fun i j t _ ↦ if i = j then t else 0
  refine ⟨q, fun _ _ ↦ Matrix.diagonal fun _ ↦ (1 : ℝ),
    fun _ _ ↦ Matrix.diagonal fun _ ↦ (-1 : ℝ), ![true, true], inferInstance, fun ω' ↦ ?_,
    fun _ ↦ by simp [predictableVariationClock_apply, q], fun h ↦ ?_⟩
  · exact isCovariationDensityMatrix_diagonal (fun _ _ _ ↦ zero_le_one)
      (fun i s t _ hst _ ↦
        ⟨integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),
          by simp [q, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]⟩)
      (fun i j hij s t _ _ _ ↦ by simp [q, hij])
  · have hneg := (Matrix.posSemidef_diagonal_iff.mp (h.1 (1 : ℝ) ⟨zero_lt_one, le_rfl⟩)) 0
    norm_num at hneg

/-- Non-vacuity and non-tautology witness on `(Fin 2 → Bool)` for `IsVectorStochasticIntegral` and
`stableSubspace`. -/
theorem exists_isVectorStochasticIntegral_witness_finTwo :
    ∃ (P : Measure (Fin 2 → Bool)) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace _))
      (S : Fin 1 → ℝ → (Fin 2 → Bool) → ℝ) (C : ℝ → (Fin 2 → Bool) → Matrix (Fin 1) (Fin 1) ℝ)
      (toProc : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → Fin 1 → ℝ))
      (J J' : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → ℝ)) (M₁ M₂ : ℝ → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      IsVectorStochasticIntegral ℱ P 0 1 S (fun _ ↦ volume) C toProc J ∧
      ¬ IsVectorStochasticIntegral ℱ P 0 1 S (fun _ ↦ volume) C toProc J' ∧
      M₁ ∈ stableSubspace J ∧ 0 < martingaleL2NormSq P 1 M₁ ∧
      IsCenteredL2Martingale ℱ P 0 M₂ ∧ M₂ ∉ stableSubspace J := by
  refine ⟨twoCoinP, twoCoinRealFiltration, fun _ ↦ twoCoinRealWalk 0,
    fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ), scalarToProc, scalarWalkIntegral 0,
    (0 : ℝ →ₗ[ℝ] _), twoCoinRealWalk 0, twoCoinRealWalk 1, inferInstance, inferInstance,
    isVectorStochasticIntegral_scalarWalkIntegral 0, fun hJ ↦ ?_,
    mem_stableSubspace_iff.mpr ⟨1, by ext t ω; simp [scalarWalkIntegral]⟩,
    by rw [martingaleL2NormSq_apply, integral_twoCoinP]; simp [twoCoinRealWalk]; norm_num,
    isCenteredL2Martingale_twoCoinRealWalk 1, fun ⟨c, hc⟩ ↦ by
      have h1 := congr_fun (congr_fun hc 1) ![true, true]
      have h2 := congr_fun (congr_fun hc 1) ![true, false]
      simp [scalarWalkIntegral, twoCoinRealWalk] at h1 h2; linarith⟩
  have hiso := hJ.martingaleL2NormSq_eq (1 : ℝ)
  simp only [LinearMap.zero_apply, martingaleL2NormSq_zero, vectorL2NormSq_apply, scalarToProc,
    LinearMap.coe_mk, AddHom.coe_mk, covMatrixQuadForm_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, mul_one, Measure.real,
    ENNReal.toReal_one, smul_eq_mul, integral_const, measure_univ] at hiso
  simp [Real.volume_Ioc] at hiso

/-- **Sharpness counterexample for disjunctive three-block orthogonality**: if `S₁ ⊥ S₂` and one
only assumes `(S₃ ⊥ S₁ ∨ S₃ ⊥ S₂)` rather than `S₃ ⊥ S₁ ∧ S₃ ⊥ S₂`, then three-block
decompositions `J₁ h₁ + J₂ h₂ + J₃ h₃` fail to be unique. -/
theorem exists_nonunique_triple_of_disjunctive_orthogonality :
    ∃ (P : Measure (Fin 2 → Bool)) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace _))
      (S₁ S₂ S₃ : Fin 1 → ℝ → (Fin 2 → Bool) → ℝ)
      (C : ℝ → (Fin 2 → Bool) → Matrix (Fin 1) (Fin 1) ℝ)
      (toProc : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → Fin 1 → ℝ))
      (J₁ J₂ J₃ : ℝ →ₗ[ℝ] (ℝ → (Fin 2 → Bool) → ℝ)) (h₁ h₁' h₂ h₂' h₃ h₃' : ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      IsVectorStochasticIntegral ℱ P 0 1 S₁ (fun _ ↦ volume) C toProc J₁ ∧
      IsVectorStochasticIntegral ℱ P 0 1 S₂ (fun _ ↦ volume) C toProc J₂ ∧
      IsVectorStochasticIntegral ℱ P 0 1 S₃ (fun _ ↦ volume) C toProc J₃ ∧
      AreMutuallyStronglyOrthogonal ℱ P 0 S₁ S₂ ∧
      (AreMutuallyStronglyOrthogonal ℱ P 0 S₃ S₁ ∨ AreMutuallyStronglyOrthogonal ℱ P 0 S₃ S₂) ∧
      J₁ h₁ + J₂ h₂ + J₃ h₃ = J₁ h₁' + J₂ h₂' + J₃ h₃' ∧
      ¬ (J₁ h₁ 1 =ᵐ[P] J₁ h₁' 1) ∧ ¬ (J₃ h₃ 1 =ᵐ[P] J₃ h₃' 1) := by
  have hwalk0_ne : ¬ (twoCoinRealWalk 0 1 =ᵐ[twoCoinP] 0) := fun hae ↦ by
    have h0 : martingaleL2NormSq twoCoinP 1 (twoCoinRealWalk 0) = 0 := by
      rw [martingaleL2NormSq_apply]
      refine integral_eq_zero_of_ae (hae.mono fun _ hω ↦ ?_)
      simp only [Pi.zero_apply] at hω ⊢; simp [hω]
    rw [martingaleL2NormSq_apply, integral_twoCoinP] at h0
    simp [twoCoinRealWalk] at h0; norm_num at h0
  refine ⟨twoCoinP, twoCoinRealFiltration,
    fun _ ↦ twoCoinRealWalk 0, fun _ ↦ twoCoinRealWalk 1, fun _ ↦ twoCoinRealWalk 0,
    fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ), scalarToProc,
    scalarWalkIntegral 0, scalarWalkIntegral 1, scalarWalkIntegral 0,
    1, 0, 0, 0, 0, 1, inferInstance, inferInstance,
    isVectorStochasticIntegral_scalarWalkIntegral 0,
    isVectorStochasticIntegral_scalarWalkIntegral 1,
    isVectorStochasticIntegral_scalarWalkIntegral 0,
    fun _ _ ↦ stronglyOrthogonal_twoCoinRealWalk,
    Or.inr (fun _ _ ↦ stronglyOrthogonal_twoCoinRealWalk),
    by ext t ω; simp [scalarWalkIntegral],
    fun hae ↦ hwalk0_ne (hae.mono fun _ hω ↦ by simpa [scalarWalkIntegral] using hω),
    fun hae ↦ hwalk0_ne (hae.mono fun _ hω ↦ by simpa [scalarWalkIntegral] using hω.symm)⟩

end Witnesses

end MeasureTheory
