module

public import PaperLib.Statistics.Estimation.MinimumDistance.MultinomialDPD.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Convex.ConvexSpace.NNReal
public import TauCeti.Probability.Distributions.Multinomial.Moments

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Independence.InfinitePi

/-!
# Asymptotic Normality and Boundary Sharpness for Multinomial DPD Estimators

Empirical multinomial central limit theorem, score central limit theorem, compact-set consistency,
Huber sandwich asymptotic normality for multinomial minimum density power divergence estimators
(MDPDEs), Fisher-information specialization at $\beta = 0$, and boundary sharpness:

1. **Multinomial and score CLTs**: `empSimplex`, `measurable_empSimplex`,
   `tendstoInDistribution_sqrt_mul_emp_sub_multinomial`,
   `tendstoInDistribution_sqrt_smul_dpdScore_multinomial`.
2. **$Z$-estimator and exact-minimizer normality**:
   `tendstoInDistribution_sqrt_smul_sub_of_dpdScore`,
   `tendstoInDistribution_sqrt_smul_sub_of_dpdScore_zero`, `dpdMinimizer`,
   `measurable_dpdMinimizer`, `dpdMinimizer_mem_and_isMinOn`,
   `tendstoInDistribution_sqrt_smul_sub_of_isMinOn_dpdLoss`,
   `tendstoInDistribution_sqrt_smul_sub_dpdMinimizer`.
3. **Boundary sharpness**: `counterexample_dpdLoss_zero_not_nonneg`.

## Main declarations

* `PaperLib.ProbabilityTheory.empSimplex`,
  `PaperLib.ProbabilityTheory.empSimplex_weights_apply_of_sum_eq`,
  `PaperLib.ProbabilityTheory.measurable_empSimplex`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_mul_emp_sub_multinomial`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_dpdScore_multinomial`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_sub_of_dpdScore`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_sub_of_dpdScore_zero`.
* `PaperLib.ProbabilityTheory.dpdMinimizer`,
  `PaperLib.ProbabilityTheory.measurable_dpdMinimizer`,
  `PaperLib.ProbabilityTheory.dpdMinimizer_mem_and_isMinOn`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_sub_of_isMinOn_dpdLoss`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_sub_dpdMinimizer`.
* `PaperLib.ProbabilityTheory.counterexample_dpdLoss_zero_not_nonneg`.

## References

* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika 85 (1998), 549–559.
* P. J. Huber, *Robust Statistics*, John Wiley & Sons, 1981.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 3. Multinomial CLT, MDPDE Consistency, and Huber Sandwich Normality -/

section EmpiricalAsymptotics

private lemma measurable_from_fun_nat {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (g : (ι → ℕ) → α) : Measurable g := by
  have : Fintype ι := Fintype.ofFinite ι
  intro s _
  have hsing (k : ι → ℕ) : MeasurableSet ({k} : Set (ι → ℕ)) := by
    rw [show ({k} : Set (ι → ℕ)) = ⋂ j : ι, (fun f : ι → ℕ ↦ f j) ⁻¹' {k j} by
      ext f; simp [funext_iff]]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_singleton (k j))
  rw [show g ⁻¹' s = ⋃ k ∈ g ⁻¹' s, ({k} : Set (ι → ℕ)) by ext k; simp]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hsing k

/-- Empirical probability simplex vector associated to count vector `k : ι → ℕ` and `n : ℕ`. -/
def empSimplex {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ) (k : ι → ℕ) :
    StdSimplex ℝ≥0 ι :=
  if h : n ≠ 0 ∧ ∑ j, k j = n then
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦ (k j : ℝ≥0) / (n : ℝ≥0)
      nonneg := fun _ ↦ zero_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div, ← Nat.cast_sum, h.2,
          div_self ((Nat.cast_ne_zero (R := ℝ≥0)).mpr h.1)] }
  else StdSimplex.single (Classical.arbitrary ι)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empSimplex`. -/
theorem empSimplex_def {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ) (k : ι → ℕ) :
    empSimplex n k =
      if h : n ≠ 0 ∧ ∑ j, k j = n then
        { weights := Finsupp.equivFunOnFinite.symm fun j ↦ (k j : ℝ≥0) / (n : ℝ≥0)
          nonneg := fun _ ↦ zero_le
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div, ← Nat.cast_sum, h.2,
              div_self ((Nat.cast_ne_zero (R := ℝ≥0)).mpr h.1)] }
      else StdSimplex.single (Classical.arbitrary ι) := by rfl

/-- On counts summing to `n ≠ 0`, `empSimplex n k` has real weights `(k j : ℝ) / (n : ℝ)`. -/
@[simp]
theorem empSimplex_weights_apply_of_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : n ≠ 0) {k : ι → ℕ} (hk : ∑ j, k j = n) (j : ι) :
    ((empSimplex n k).weights j : ℝ) = (k j : ℝ) / (n : ℝ) := by
  simp [empSimplex_def, hn, hk]

/-- Measurability of `PaperLib.ProbabilityTheory.empSimplex n`. -/
@[fun_prop]
theorem measurable_empSimplex {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ) :
    Measurable (empSimplex (ι := ι) n) := measurable_from_fun_nat _

private lemma tendstoInDistribution_sqrt_mul_emp_sub_multinomial_aux
    {ι Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {p₀ : StdSimplex ℝ≥0 ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n p₀) (P n))
    (hZ : HasLaw Z (multivariateGaussian 0
      (Matrix.diagonal (fun j ↦ (p₀.weights j : ℝ)) -
        Matrix.vecMulVec (fun j ↦ (p₀.weights j : ℝ)) (fun j ↦ (p₀.weights j : ℝ)))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - (p₀.weights j : ℝ))
      atTop Z P P' := by
  let μ₀ : Measure ι := categoricalMeasure p₀
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_categoricalMeasure p₀
  let Q : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let X : ℕ → (ℕ → ι) → EuclideanSpace ℝ ι :=
    fun k ω ↦ multinomialToEuclidean (Pi.single (ω k) 1)
  have hX_meas (k : ℕ) : Measurable (X k) := measurable_multinomialToEuclidean.comp
    ((measurable_of_countable fun i : ι ↦ Pi.single i (1 : ℕ)).comp (measurable_pi_apply k))
  have hcat_indep := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)
  have hcat_law (k : ℕ) : HasLaw (fun ω : ℕ → ι ↦ ω k) μ₀ Q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) k).hasLaw
  have hX_indep : iIndepFun X Q :=
    hcat_indep.comp (fun _ i ↦ multinomialToEuclidean (Pi.single i 1))
      fun _ ↦ measurable_multinomialToEuclidean.comp (measurable_of_countable _)
  have hX_law (k : ℕ) : HasLaw (X k) ((multinomialMeasure 1 p₀).map multinomialToEuclidean) Q :=
    ⟨(hX_meas k).aemeasurable, by
      have hsingle := (hasLaw_piSingle_categoricalMeasure p₀).comp (hcat_law k)
      rw [show (X k) = multinomialToEuclidean ∘ ((fun i : ι ↦ Pi.single i (1 : ℕ)) ∘
            fun ω : ℕ → ι ↦ ω k) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable measurable_multinomialToEuclidean.aemeasurable
          hsingle.aemeasurable, hsingle.map_eq]⟩
  have hX_ident (k : ℕ) : IdentDistrib (X k) (X 0) Q Q :=
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable,
      (hX_law k).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hX_Lp : MemLp (X 0) 2 Q :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX_meas 0).aemeasurable).mp
      ((hX_law 0).map_eq ▸ memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p₀)
  have hX_mean : ∫ ω, X 0 ω ∂Q = WithLp.toLp 2 (fun j ↦ (p₀.weights j : ℝ)) := by
    have hmap : ∫ ω, X 0 ω ∂Q =
        ∫ z, z ∂((multinomialMeasure 1 p₀).map multinomialToEuclidean) := by
      rw [← (hX_law 0).map_eq]
      exact (integral_map (hX_meas 0).aemeasurable aestronglyMeasurable_id).symm
    rw [hmap, integral_id_map_multinomialToEuclidean_multinomialMeasure 1 p₀]; ext j; simp
  have hX_cov : TauCeti.covMatrix (Q.map (X 0)) =
      Matrix.diagonal (fun j ↦ (p₀.weights j : ℝ)) -
        Matrix.vecMulVec (fun j ↦ (p₀.weights j : ℝ)) (fun j ↦ (p₀.weights j : ℝ)) := by
    rw [(hX_law 0).map_eq, covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p₀,
      Nat.cast_one, one_smul]; congr!
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX_Lp (hX_cov.symm ▸ hZ)
  let C : ℕ → (ℕ → ι) → ι → ℕ := fun n ω j ↦ ((Finset.range n).filter fun k ↦ ω k = j).card
  have hC_law (n : ℕ) : HasLaw (C n) (multinomialMeasure n p₀) Q := by
    simpa only [Finset.card_range] using
      hcat_indep.hasLaw_card_filter_multinomialMeasure hcat_law (Finset.range n)
  let g : ℕ → (ι → ℕ) → EuclideanSpace ℝ ι :=
    fun n k ↦ √(n : ℝ) • WithLp.toLp 2 fun j ↦ (k j : ℝ) / (n : ℝ) - (p₀.weights j : ℝ)
  have hg_meas (n : ℕ) : Measurable (g n) := measurable_from_fun_nat (g n)
  have hlaw_eq (n : ℕ) : (P n).map (fun ω ↦ g n (N n ω)) = Q.map (fun ω ↦ g n (C n ω)) := by
    change (P n).map (g n ∘ N n) = Q.map (g n ∘ C n)
    rw [← AEMeasurable.map_map_of_aemeasurable (hg_meas n).aemeasurable (hN n).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable (hg_meas n).aemeasurable (hC_law n).aemeasurable,
      (hN n).map_eq, (hC_law n).map_eq]
  have hQ_eq (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ι) :
      g n (C n ω) = (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂Q) := by
    ext j
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsum_X : (∑ k ∈ Finset.range n, X k ω) j = (C n ω j : ℝ) := by
      have hfold (s : Finset ℕ) : (∑ k ∈ s, X k ω) j = ∑ k ∈ s, (X k ω) j := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
      rw [hfold]
      simp only [C, X, multinomialToEuclidean_apply, Pi.single_apply, Finset.card_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, eq_comm]
    simp only [g, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hX_mean, hsum_X]
    change √(n : ℝ) * ((C n ω j : ℝ) / (n : ℝ) - (p₀.weights j : ℝ)) =
      (√(n : ℝ))⁻¹ * ((C n ω j : ℝ) - (n : ℝ) * (p₀.weights j : ℝ))
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hsqrt_pos.ne', hn_pos.ne']; rw [hsq]
  refine ⟨fun n ↦ (hg_meas n).comp_aemeasurable (hN n).aemeasurable, hZ.aemeasurable, ?_⟩
  refine hclt.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply ProbabilityMeasure.toMeasure_injective; simp only [ProbabilityMeasure.coe_mk]
  rw [hlaw_eq n]; exact Measure.map_congr (.of_forall fun ω ↦ (hQ_eq n hn ω).symm)

/-- **Multinomial empirical-proportion central limit theorem**: under `N n ~ Multinomial(n, p₀)`,
`√n • (N n / n - p₀)` converges in distribution to `multivariateGaussian 0 (diag(p₀) - p₀ p₀ᵀ)`. -/
theorem tendstoInDistribution_sqrt_mul_emp_sub_multinomial
    {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {p₀ : StdSimplex ℝ≥0 ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n p₀) (P n))
    (hZ : HasLaw Z (multivariateGaussian 0
      (Matrix.diagonal (fun j ↦ (p₀.weights j : ℝ)) -
        Matrix.vecMulVec (fun j ↦ (p₀.weights j : ℝ)) (fun j ↦ (p₀.weights j : ℝ)))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - (p₀.weights j : ℝ))
      atTop Z P P' := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  exact tendstoInDistribution_sqrt_mul_emp_sub_multinomial_aux hN hZ

/-- **Asymptotic normality of the multinomial DPD score**: under `N n ~ Multinomial(n, p₀)` with
full-support `p₀`, `√n • dpdScore β W₀ p₀ (N n / n) → multivariateGaussian 0 (dpdMeatMatrix ...)`.
-/
theorem tendstoInDistribution_sqrt_smul_dpdScore_multinomial
    {ι I₀ Ω' : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {W₀ : Matrix ι I₀ ℝ} {p₀ : StdSimplex ℝ≥0 ι}
    {Z : Ω' → EuclideanSpace ℝ I₀} (β : ℝ) (hp₀ : ∀ j, 0 < (p₀.weights j : ℝ))
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n p₀) (P n))
    (hZ : HasLaw Z (multivariateGaussian 0 (dpdMeatMatrix β W₀ fun j ↦ (p₀.weights j : ℝ))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        dpdScore β W₀ (fun j ↦ (p₀.weights j : ℝ)) (fun j ↦ (N n ω j : ℝ) / (n : ℝ)))
      atTop Z P P' := by
  let S_mult : Matrix ι ι ℝ := Matrix.diagonal (fun j ↦ (p₀.weights j : ℝ)) -
    Matrix.vecMulVec (fun j ↦ (p₀.weights j : ℝ)) (fun j ↦ (p₀.weights j : ℝ))
  have hSm_eq : S_mult =
      TauCeti.covMatrix ((multinomialMeasure 1 p₀).map multinomialToEuclidean) := by
    rw [covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p₀, Nat.cast_one, one_smul]
    congr!
  have hSm_psd : S_mult.PosSemidef := by
    have := isProbabilityMeasure_multinomialMeasure 1 p₀; rw [hSm_eq]
    exact TauCeti.posSemidef_covMatrix _
      (memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p₀)
  let A : Matrix I₀ ι ℝ := W₀ᵀ * Matrix.diagonal fun j ↦ (p₀.weights j : ℝ) ^ (β - 1)
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ I₀ :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hcomp := (tendstoInDistribution_sqrt_mul_emp_sub_multinomial
    (P' := multivariateGaussian 0 S_mult) (Z := id) hN HasLaw.id).continuous_comp
    (g := L) L.continuous
  have hfunc : (fun (n : ℕ) ↦ (⇑L) ∘ fun ω ↦
        √(n : ℝ) • WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - (p₀.weights j : ℝ)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) •
        dpdScore β W₀ (fun j ↦ (p₀.weights j : ℝ)) (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) := by
    funext n ω
    simp only [Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap', map_smul,
      dpdScore_def, A]
    rfl
  rw [hfunc] at hcomp
  have hmap_L : (multivariateGaussian 0 S_mult).map (⇑L ∘ id) =
      multivariateGaussian 0 (dpdMeatMatrix β W₀ fun j ↦ (p₀.weights j : ℝ)) := by
    have hL_eq : (⇑L ∘ (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) =
        fun x ↦ A.toEuclideanLin x + 0 := by ext x i; simp [L]
    rw [hL_eq, map_affine_multivariateGaussian 0 hSm_psd A 0, map_zero, add_zero, hSm_eq,
      dpdMeatMatrix_eq_cong_multinomialCov β W₀ p₀ hp₀]
  have hpm : (⟨(multivariateGaussian 0 S_mult).map (⇑L ∘ id), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ I₀)) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap_L.trans hZ.map_eq.symm)
  exact ⟨hcomp.forall_aemeasurable, hZ.aemeasurable, hpm ▸ hcomp.tendsto⟩

private lemma hasFDerivAt_clm_apply_of_eq_zero {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {A : E → (F →L[ℝ] G)} {g : E → F} {g' : E →L[ℝ] F} {x₀ : E}
    (hA : ContinuousAt A x₀) (hg : HasFDerivAt g g' x₀) (hg0 : g x₀ = 0) :
    HasFDerivAt (fun x ↦ A x (g x)) ((A x₀).comp g') x₀ := by
  have h0_o : (fun x ↦ (A x - A x₀) (g x)) =o[𝓝 x₀] fun x ↦ x - x₀ := by
    have hA_o : (fun x ↦ ‖A x - A x₀‖) =o[𝓝 x₀] fun _ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_const_iff (by norm_num)]
      simpa [sub_self] using (hA.sub_const (A x₀)).norm
    have hg_O : (fun x ↦ ‖g x‖) =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by
      have h := hg.isBigO_sub; simp_rw [hg0, sub_zero] at h; exact h.norm_norm
    have hmul : (fun x ↦ ‖A x - A x₀‖ * ‖g x‖) =o[𝓝 x₀] fun x ↦ x - x₀ := by
      rw [← Asymptotics.isLittleO_norm_right]
      simpa only [one_mul] using hA_o.mul_isBigO hg_O
    have hbd : (fun x ↦ (A x - A x₀) (g x)) =O[𝓝 x₀] fun x ↦ ‖A x - A x₀‖ * ‖g x‖ :=
      Asymptotics.IsBigO.of_bound 1 (.of_forall fun x ↦ by
        simpa only [one_mul, Real.norm_eq_abs, abs_mul, abs_norm] using
          (A x - A x₀).le_opNorm (g x))
    exact hbd.trans_isLittleO hmul
  have h0 : HasFDerivAt (fun x ↦ (A x - A x₀) (g x)) (0 : E →L[ℝ] G) x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have ht : Tendsto (fun x : E ↦ x₀ + x) (𝓝 0) (𝓝 x₀) := by
      have ht0 : Tendsto (fun x : E ↦ x₀ + x) (𝓝 0) (𝓝 (x₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_id : Tendsto (fun x : E ↦ x) (𝓝 0) (𝓝 0))
      rwa [add_zero] at ht0
    refine (h0_o.comp_tendsto ht).congr' (.of_forall fun h ↦ ?_) (.of_forall fun h ↦ ?_)
    · simp [hg0]
    · simp
  refine ((h0.add ((A x₀).hasFDerivAt.comp x₀ hg)).congr_fderiv
    (zero_add _)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
  simp [sub_apply]

private lemma dpdScore_equicontinuous {ι I₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Ω n → ι → ℕ} {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀} (β : ℝ)
    (hA_cont : ContinuousAt (fun θ ↦ LinearMap.toContinuousLinearMap
      ((W θ)ᵀ * Matrix.diagonal fun j ↦ ((pm θ).weights j : ℝ) ^ (β - 1)).toEuclideanLin) θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖})
      atTop (𝓝 0))
    (hEmp_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • WithLp.toLp 2 fun j ↦
      (N n ω j : ℝ) / (n : ℝ) - ((pm θ₀).weights j : ℝ)) atTop id P
      (multivariateGaussian 0 (Matrix.diagonal (fun j ↦ ((pm θ₀).weights j : ℝ)) -
        Matrix.vecMulVec (fun j ↦ ((pm θ₀).weights j : ℝ))
          (fun j ↦ ((pm θ₀).weights j : ℝ))))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
            (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) -
          dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
            (fun j ↦ (pm θ₀).weights j)) -
         (dpdScore β (W θ₀) (fun j ↦ (pm θ₀).weights j) (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) -
          dpdScore β (W θ₀) (fun j ↦ (pm θ₀).weights j) (fun j ↦ (pm θ₀).weights j))‖})
      atTop (𝓝 0) := by
  let A := fun θ ↦ LinearMap.toContinuousLinearMap
    ((W θ)ᵀ * Matrix.diagonal fun j ↦ ((pm θ).weights j : ℝ) ^ (β - 1)).toEuclideanLin
  let p₀Vec : ι → ℝ := fun j ↦ ((pm θ₀).weights j : ℝ)
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨K, hK1, hK_ev⟩ := hEmp_clt.exists_eventually_measureReal_norm_ge_lt (half_pos hη)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hA_cont (ε / K) (div_pos hε hK_pos)
  filter_upwards [hK_ev, eventually_ge_atTop 1,
    (hθ_cons δ hδ_pos).eventually (gt_mem_nhds (half_pos hη))] with n hnK hn1 hnθ
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hsub : {ω | ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - θ₀‖) ≤
        ‖(dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
            (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) -
          dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j) p₀Vec) -
         (dpdScore β (W θ₀) p₀Vec (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) -
          dpdScore β (W θ₀) p₀Vec p₀Vec)‖} ⊆
      {ω | K ≤ ‖√(n : ℝ) • WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j‖} ∪
        {ω | δ ≤ ‖θ_hat n ω - θ₀‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hdiff_eq :
        (dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
            (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) -
          dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j) p₀Vec) -
         (dpdScore β (W θ₀) p₀Vec (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) -
          dpdScore β (W θ₀) p₀Vec p₀Vec) =
          (A (θ_hat n ω) - A θ₀) (WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j) := by
      ext i
      simp only [A, sub_apply, PiLp.sub_apply, dpdScore_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_diagonal, Matrix.transpose_apply, p₀Vec]
      simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hemp_lt : ‖WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j‖ <
        K * (√(n : ℝ))⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le] at h1
      exact (lt_mul_inv_iff₀ hsqrt_pos).mpr (mul_comm (√(n : ℝ)) _ ▸ h1)
    have hA_lt : ‖A (θ_hat n ω) - A θ₀‖ < ε / K :=
      dist_eq_norm (A (θ_hat n ω)) (A θ₀) ▸ hδ (dist_eq_norm (θ_hat n ω) θ₀ ▸ h2)
    have hnorm_lt : ‖(A (θ_hat n ω) - A θ₀)
        (WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j)‖ <
        ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - θ₀‖) := by
      calc ‖(A (θ_hat n ω) - A θ₀) (WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j)‖
          ≤ ‖A (θ_hat n ω) - A θ₀‖ *
            ‖WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j‖ :=
            (A (θ_hat n ω) - A θ₀).le_opNorm _
        _ < (ε / K) * (K * (√(n : ℝ))⁻¹) :=
            mul_lt_mul' hA_lt.le hemp_lt (norm_nonneg _) (by positivity)
        _ = ε * (√(n : ℝ))⁻¹ := by field_simp [hK_pos.ne']
        _ ≤ ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - θ₀‖) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le
    exact not_le_of_gt (hdiff_eq ▸ hnorm_lt) hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt
    ((measureReal_union_le _ _).trans_lt (add_halves η ▸ add_lt_add hnK hnθ))

/-- **Asymptotic normality of multinomial DPD $Z$-estimators**: any `AEMeasurable` consistent
approximate root `θ_hat n` of `dpdScore β (W θ) (pm θ) (N n / n)` converges at `√n` rate to
`multivariateGaussian 0 (dpdSandwichCov β (W θ₀) (pm θ₀))`. -/
theorem tendstoInDistribution_sqrt_smul_sub_of_dpdScore
    {ι I₀ Ω' : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀}
    (β : ℝ)
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n (pm θ₀)) (P n))
    (hpm_pos : ∀ j, 0 < ((pm θ₀).weights j : ℝ))
    (hpm_deriv : HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap (W θ₀).toEuclideanLin) θ₀)
    (hW_cont : ContinuousAt W θ₀)
    (hBread : (dpdBreadMatrix β (W θ₀) (fun j ↦ (pm θ₀).weights j)).PosDef)
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖})
      atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
        (fun j ↦ (N n ω j : ℝ) / (n : ℝ))‖}) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0
      (dpdSandwichCov β (W θ₀) (fun j ↦ (pm θ₀).weights j))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop Z P P' := by
  let p₀Vec : ι → ℝ := fun j ↦ ((pm θ₀).weights j : ℝ)
  let V : Matrix I₀ I₀ ℝ := dpdBreadMatrix β (W θ₀) p₀Vec
  let S : Matrix I₀ I₀ ℝ := dpdMeatMatrix β (W θ₀) p₀Vec
  have hV_neg_det : IsUnit (-V).det := by
    rw [Matrix.det_neg, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hBread.det_pos.ne'
  have hS_psd : S.PosSemidef :=
    posSemidef_dpdMeatMatrix β (W θ₀) hpm_pos (StdSimplex.sum_coe_weights (pm θ₀))
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let T_clm : Matrix I₀ ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ I₀) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.toEuclideanLin
      map_add' := fun M₁ M₂ ↦ by ext v i; simp [Matrix.toLpLin_apply]
      map_smul' := fun c M ↦ by ext v i; simp [Matrix.toLpLin_apply] }
  let A_mat : EuclideanSpace ℝ I₀ → Matrix I₀ ι ℝ :=
    fun θ ↦ (W θ)ᵀ * Matrix.diagonal fun j ↦ ((pm θ).weights j : ℝ) ^ (β - 1)
  have hpmj_cont (j : ι) : ContinuousAt (fun x ↦ ((pm x).weights j : ℝ)) θ₀ := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj j).continuous.continuousAt.comp hpm_deriv.continuousAt
  have hA_cont : ContinuousAt (fun θ ↦ T_clm (A_mat θ)) θ₀ := by
    refine T_clm.continuous_of_finiteDimensional.continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_)
    have hpow : ContinuousAt (fun θ ↦ ((pm θ).weights j : ℝ) ^ (β - 1)) θ₀ :=
      (hpmj_cont j).rpow_const (Or.inl (hpm_pos j).ne')
    have hmul : ContinuousAt (fun θ ↦ W θ j i * ((pm θ).weights j : ℝ) ^ (β - 1)) θ₀ :=
      (continuousAt_pi.mp (continuousAt_pi.mp hW_cont j) i).mul hpow
    simpa only [A_mat, Matrix.mul_diagonal, Matrix.transpose_apply] using hmul
  have hg_deriv : HasFDerivAt (fun θ ↦ WithLp.toLp 2 fun j ↦ p₀Vec j - ((pm θ).weights j : ℝ))
      (-LinearMap.toContinuousLinearMap (W θ₀).toEuclideanLin) θ₀ :=
    (((hasFDerivAt_const (WithLp.toLp 2 p₀Vec) θ₀).sub hpm_deriv).congr_fderiv
      (zero_sub _)).congr_of_eventuallyEq (.of_forall fun x ↦ by ext j; simp)
  let Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
    fun θ ↦ dpdScore β (W θ) (fun j ↦ (pm θ).weights j) p₀Vec
  let Ψ_est : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
    fun n ω θ ↦ dpdScore β (W θ) (fun j ↦ (pm θ).weights j) (fun j ↦ (N n ω j : ℝ) / (n : ℝ))
  have hΨ0 : Ψ θ₀ = 0 := dpdScore_self β (W θ₀) p₀Vec
  have hΨ_deriv_clm : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-V)) θ₀ := by
    have hΨ_eq : (fun θ ↦ T_clm (A_mat θ)
        (WithLp.toLp 2 fun j ↦ p₀Vec j - ((pm θ).weights j : ℝ))) = Ψ := by
      funext θ
      simp only [Ψ, dpdScore_def, T_clm, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.coe_toContinuousLinearMap', A_mat]
      rfl
    rw [← hΨ_eq]
    refine (hasFDerivAt_clm_apply_of_eq_zero hA_cont hg_deriv
      (by ext j; simp [p₀Vec])).congr_fderiv ?_
    ext x i
    simp only [ContinuousLinearMap.comp_apply, neg_apply, T_clm, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      WithLp.ofLp_neg, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
      V, dpdBreadMatrix_def, A_mat]
    rfl
  have hEmp_clt := tendstoInDistribution_sqrt_mul_emp_sub_multinomial
    (P' := multivariateGaussian 0 (Matrix.diagonal p₀Vec - Matrix.vecMulVec p₀Vec p₀Vec))
    (Z := id) hN HasLaw.id
  have hequicont := dpdScore_equicontinuous β hA_cont hθ_cons hEmp_clt
  have hcov_eq : (-V)⁻¹ * S * (-V)⁻¹ᵀ = dpdSandwichCov β (W θ₀) p₀Vec := by
    have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hBread.isUnit
    have hinv_neg : (-V)⁻¹ = -V⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv V hV_unit]
    have hVinv_symm : V⁻¹ᵀ = V⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (isSymm_dpdBreadMatrix β (W θ₀) p₀Vec).eq]
    rw [hinv_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      hVinv_symm, dpdSandwichCov_def]
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian (Ψ := Ψ) (Ψ_est := Ψ_est)
    hV_neg_det hS_psd hr hΨ0 hΨ_deriv_clm hθ_meas hθ_cons
    hZ_approx hequicont (tendstoInDistribution_sqrt_smul_dpdScore_multinomial
      (P' := multivariateGaussian 0 S) (Z := id) β hpm_pos hN HasLaw.id)
    HasLaw.id (hcov_eq.symm ▸ hZ)

/-- **Fisher-information corollary at `β = 0`**: under the same score-root hypotheses at `β = 0`,
`√n • (θ_hat n - θ₀)` converges in distribution to
`multivariateGaussian 0 (dpdBreadMatrix 0 ...)⁻¹`. -/
theorem tendstoInDistribution_sqrt_smul_sub_of_dpdScore_zero
    {ι I₀ Ω' : Type*} [Fintype ι] [DecidableEq ι] [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀}
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n (pm θ₀)) (P n))
    (hpm_pos : ∀ j, 0 < ((pm θ₀).weights j : ℝ))
    (hpm_deriv : HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap (W θ₀).toEuclideanLin) θ₀)
    (hW_cont : ContinuousAt W θ₀)
    (hBread : (dpdBreadMatrix 0 (W θ₀) (fun j ↦ (pm θ₀).weights j)).PosDef)
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖})
      atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • dpdScore 0 (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
        (fun j ↦ (N n ω j : ℝ) / (n : ℝ))‖}) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0
      (dpdBreadMatrix 0 (W θ₀) (fun j ↦ (pm θ₀).weights j))⁻¹) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop Z P P' := by
  have hcol := sum_col_eq_zero_of_hasFDerivAt_stdSimplex hpm_deriv
  rw [← dpdSandwichCov_zero_eq_inv_dpdBreadMatrix (W θ₀) hcol hBread] at hZ
  exact tendstoInDistribution_sqrt_smul_sub_of_dpdScore 0 hN hpm_pos hpm_deriv hW_cont hBread
    hθ_meas hθ_cons hZ_approx hZ

/-- Canonical measurable exact DPD minimizer over `D₀ : Set (EuclideanSpace ℝ I₀)`. -/
def dpdMinimizer {ι I₀ : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (D₀ : Set (EuclideanSpace ℝ I₀)) (pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι)
    (n : ℕ) (k : ι → ℕ) : EuclideanSpace ℝ I₀ :=
  @dite _ _ (Classical.propDecidable _)
    (fun (h : ∃ θ ∈ D₀, IsMinOn (fun x ↦ dpdLoss β (empSimplex n k) (pm x)) D₀ θ) ↦
      Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dpdMinimizer`. -/
theorem dpdMinimizer_def {ι I₀ : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (D₀ : Set (EuclideanSpace ℝ I₀)) (pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι)
    (n : ℕ) (k : ι → ℕ) :
    dpdMinimizer β D₀ pm n k = @dite _ _ (Classical.propDecidable _)
      (fun (h : ∃ θ ∈ D₀, IsMinOn (fun x ↦ dpdLoss β (empSimplex n k) (pm x)) D₀ θ) ↦
        Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Unconditional measurability of `PaperLib.ProbabilityTheory.dpdMinimizer β D₀ pm n`. -/
@[fun_prop]
theorem measurable_dpdMinimizer {ι I₀ : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (D₀ : Set (EuclideanSpace ℝ I₀)) (pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι)
    (n : ℕ) : Measurable (dpdMinimizer β D₀ pm n) := measurable_from_fun_nat _

private lemma continuousOn_dpdLoss {ι I₀ : Type*} [Fintype ι] [Finite I₀]
    {β : ℝ} (hβ : 0 ≤ β) {D₀ : Set (EuclideanSpace ℝ I₀)}
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    (hpm_cont : ContinuousOn (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ)) D₀)
    (hpm_pos : β = 0 → ∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ))
    (p : StdSimplex ℝ≥0 ι) : ContinuousOn (fun x ↦ dpdLoss β p (pm x)) D₀ := by
  have : Fintype I₀ := Fintype.ofFinite I₀
  have hj_cont (j : ι) : ContinuousOn (fun x ↦ ((pm x).weights j : ℝ)) D₀ := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj j).continuous.comp_continuousOn hpm_cont
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp_rw [dpdLoss_zero]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hpj : (p.weights j : ℝ) = 0
    · simp only [hpj, zero_mul]; exact continuousOn_const
    · exact continuousOn_const.mul ((continuousOn_const.div (hj_cont j) fun x hx ↦
        (hpm_pos rfl x hx j).ne').log fun x hx ↦ div_ne_zero hpj (hpm_pos rfl x hx j).ne')
  · simp_rw [dpdLoss_of_ne_zero hβ_pos.ne']
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((hj_cont j).rpow_const fun _ _ ↦ Or.inr (by linarith)).sub
      ((continuousOn_const.mul ((hj_cont j).rpow_const fun _ _ ↦ Or.inr hβ_pos.le)).mul
        continuousOn_const)).add continuousOn_const

/-- On any nonempty compact `D₀`, `dpdMinimizer β D₀ pm n k` belongs to `D₀` and minimizes
`dpdLoss β (empSimplex n k) (pm ·)` on `D₀`. -/
theorem dpdMinimizer_mem_and_isMinOn {ι I₀ : Type*} [Fintype ι] [Nonempty ι] [Finite I₀]
    {β : ℝ} (hβ : 0 ≤ β) {D₀ : Set (EuclideanSpace ℝ I₀)} (hD₀_comp : IsCompact D₀)
    (hD₀_ne : D₀.Nonempty) {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    (hpm_cont : ContinuousOn (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ)) D₀)
    (hpm_pos : β = 0 → ∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ)) (n : ℕ) (k : ι → ℕ) :
    dpdMinimizer β D₀ pm n k ∈ D₀ ∧
      IsMinOn (fun x ↦ dpdLoss β (empSimplex n k) (pm x)) D₀ (dpdMinimizer β D₀ pm n k) := by
  have hex : ∃ θ ∈ D₀, IsMinOn (fun x ↦ dpdLoss β (empSimplex n k) (pm x)) D₀ θ :=
    hD₀_comp.exists_isMinOn hD₀_ne (continuousOn_dpdLoss hβ hpm_cont hpm_pos _)
  rw [dpdMinimizer_def, dite_eq_left hex]
  exact Classical.choose_spec hex

private lemma dpdLoss_uniform_discrepancy {ι I₀ : Type*} [Fintype ι] [Finite I₀]
    {β : ℝ} (hβ : 0 ≤ β) {D₀ : Set (EuclideanSpace ℝ I₀)} (hD₀_comp : IsCompact D₀)
    {θ₀ : EuclideanSpace ℝ I₀} (hθ₀_mem : θ₀ ∈ D₀)
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    (hpm_pos : ∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ))
    (hpm_cont : ContinuousOn (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ)) D₀) :
    ∃ U : (ι → ℝ) → ℝ, ContinuousAt U (fun j ↦ ((pm θ₀).weights j : ℝ)) ∧
      U (fun j ↦ ((pm θ₀).weights j : ℝ)) = 0 ∧
      ∀ θ ∈ D₀, ∀ p : StdSimplex ℝ≥0 ι,
        |dpdLoss β p (pm θ) - dpdLoss β (pm θ₀) (pm θ)| ≤ U fun j ↦ (p.weights j : ℝ) := by
  have : Fintype I₀ := Fintype.ofFinite I₀
  let p₀Vec : ι → ℝ := fun j ↦ ((pm θ₀).weights j : ℝ)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hj_cont (j : ι) : ContinuousOn (fun θ ↦ |Real.log ((pm θ).weights j : ℝ)|) D₀ := by
      have h1 : ContinuousOn (fun θ ↦ ((pm θ).weights j : ℝ)) D₀ := by
        simpa only [Function.comp_def, PiLp.proj_apply] using
          (EuclideanSpace.proj j).continuous.comp_continuousOn hpm_cont
      exact (Real.continuousOn_log.comp h1 fun θ hθ ↦ (hpm_pos θ hθ j).ne').abs
    have hj_bdd (j : ι) : ∃ Cj : ℝ, 0 ≤ Cj ∧
        ∀ θ ∈ D₀, |Real.log ((pm θ).weights j : ℝ)| ≤ Cj := by
      obtain ⟨θj, _, hθj⟩ := hD₀_comp.exists_isMaxOn ⟨θ₀, hθ₀_mem⟩ (hj_cont j)
      exact ⟨|Real.log ((pm θj).weights j : ℝ)|, abs_nonneg _, fun θ hθ ↦ hθj hθ⟩
    choose Cj hCj_nn hCj using hj_bdd
    let C : ℝ := ∑ j : ι, Cj j
    refine ⟨fun u ↦ |∑ j, (u j * Real.log (u j) - p₀Vec j * Real.log (p₀Vec j))| +
        C * ∑ j, |u j - p₀Vec j|, ?_, ?_, ?_⟩
    · exact Continuous.continuousAt (((continuous_finsetSum Finset.univ fun j _ ↦
        ((Real.continuous_mul_log.comp (continuous_apply j)).sub continuous_const)).abs).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).sub continuous_const).abs)))
    · change |∑ j : ι, (p₀Vec j * Real.log (p₀Vec j) - p₀Vec j * Real.log (p₀Vec j))| +
        C * ∑ j : ι, |p₀Vec j - p₀Vec j| = 0; simp
    · intro θ hθ p
      dsimp only
      rw [dpdLoss_zero, dpdLoss_zero, ← Finset.sum_sub_distrib]
      have hterm (j : ι) :
          (p.weights j : ℝ) * Real.log ((p.weights j : ℝ) / ((pm θ).weights j : ℝ)) -
            p₀Vec j * Real.log (p₀Vec j / ((pm θ).weights j : ℝ)) =
          ((p.weights j : ℝ) * Real.log (p.weights j : ℝ) - p₀Vec j * Real.log (p₀Vec j)) -
            ((p.weights j : ℝ) - p₀Vec j) * Real.log ((pm θ).weights j : ℝ) := by
        have hqne : ((pm θ).weights j : ℝ) ≠ 0 := (hpm_pos θ hθ j).ne'
        rw [Real.log_div (hpm_pos θ₀ hθ₀_mem j).ne' hqne]
        by_cases hpj : (p.weights j : ℝ) = 0
        · simp only [hpj, zero_mul, zero_div, Real.log_zero]; ring
        · rw [Real.log_div hpj hqne]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib]
      refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      calc ∑ j : ι, |((p.weights j : ℝ) - p₀Vec j) * Real.log ((pm θ).weights j : ℝ)|
          = ∑ j : ι, |(p.weights j : ℝ) - p₀Vec j| * |Real.log ((pm θ).weights j : ℝ)| :=
            Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : ι, |(p.weights j : ℝ) - p₀Vec j| * Cj j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hCj j θ hθ) (abs_nonneg _)
        _ ≤ ∑ j : ι, |(p.weights j : ℝ) - p₀Vec j| * C :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun i _ ↦ hCj_nn i) (Finset.mem_univ j)) (abs_nonneg _)
        _ = C * ∑ j : ι, |(p.weights j : ℝ) - p₀Vec j| := by rw [← Finset.sum_mul, mul_comm]
  · refine ⟨fun u ↦ (1 / β) * ∑ j, |u j ^ (β + 1) - p₀Vec j ^ (β + 1)| +
        (1 + 1 / β) * ∑ j, |u j - p₀Vec j|, ?_, ?_, ?_⟩
    · exact Continuous.continuousAt ((continuous_const.mul
        (continuous_finsetSum Finset.univ fun j _ ↦
          (((continuous_apply j).rpow_const fun _ ↦ Or.inr (by linarith)).sub
            continuous_const).abs)).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).sub continuous_const).abs)))
    · change (1 / β) * ∑ j : ι, |p₀Vec j ^ (β + 1) - p₀Vec j ^ (β + 1)| +
        (1 + 1 / β) * ∑ j : ι, |p₀Vec j - p₀Vec j| = 0; simp
    · intro θ hθ p
      dsimp only
      rw [dpdLoss_of_ne_zero hβ_pos.ne', dpdLoss_of_ne_zero hβ_pos.ne', ← Finset.sum_sub_distrib]
      have hterm (j : ι) :
          (((pm θ).weights j : ℝ) ^ (β + 1) -
            (1 + 1 / β) * ((pm θ).weights j : ℝ) ^ β * (p.weights j : ℝ) +
            (1 / β) * (p.weights j : ℝ) ^ (β + 1)) -
          (((pm θ).weights j : ℝ) ^ (β + 1) -
            (1 + 1 / β) * ((pm θ).weights j : ℝ) ^ β * p₀Vec j +
            (1 / β) * p₀Vec j ^ (β + 1)) =
          (1 / β) * ((p.weights j : ℝ) ^ (β + 1) - p₀Vec j ^ (β + 1)) -
            (1 + 1 / β) * ((pm θ).weights j : ℝ) ^ β * ((p.weights j : ℝ) - p₀Vec j) := by ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (one_div_pos.mpr hβ_pos)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      · simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + 1 / β)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hpm_pos θ hθ j).le _)]
        have hle_one : ((pm θ).weights j : ℝ) ≤ 1 :=
          (Finset.single_le_sum (fun k _ ↦ ((pm θ).weights k).coe_nonneg)
            (Finset.mem_univ j)).trans_eq (StdSimplex.sum_coe_weights (pm θ))
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.rpow_le_one (hpm_pos θ hθ j).le hle_one hβ_pos.le)

private lemma isMinOn_dpdLoss_consistent {ι I₀ : Type*} [Fintype ι] [Nonempty ι] [Fintype I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Ω n → ι → ℕ} {D₀ : Set (EuclideanSpace ℝ I₀)}
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι} {θ₀ : EuclideanSpace ℝ I₀}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀} {β : ℝ} (hβ : 0 ≤ β)
    (hD₀_comp : IsCompact D₀) (hθ₀_mem : θ₀ ∈ D₀)
    (hpm_pos : ∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ))
    (hpm_inj : ∀ θ ∈ D₀, pm θ = pm θ₀ → θ = θ₀)
    (hpm_cont : ContinuousOn (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ)) D₀)
    (hsum_zero : ∀ n, (P n).real {ω | ∑ j, N n ω j ≠ n} = 0)
    (hEmp_cons : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ ‖WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - ((pm θ₀).weights j : ℝ)‖})
      atTop (𝓝 0))
    (hθ_min : ∀ n ω, θ_hat n ω ∈ D₀ ∧
      IsMinOn (fun θ ↦ dpdLoss β (empSimplex n (N n ω)) (pm θ)) D₀ (θ_hat n ω)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0) := by
  let p₀ := pm θ₀
  let p₀Vec : ι → ℝ := fun j ↦ (p₀.weights j : ℝ)
  obtain ⟨U, hU_cont, hU0, hU_bound⟩ :=
    dpdLoss_uniform_discrepancy hβ hD₀_comp hθ₀_mem hpm_pos hpm_cont
  have hU_prob {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun n ↦ (P n).real
      {ω | τ ≤ U fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ)}) atTop (𝓝 0) := by
    have hball : Metric.ball (U fun j ↦ ((pm θ₀).weights j : ℝ)) τ ∈
        𝓝 (U fun j ↦ ((pm θ₀).weights j : ℝ)) := by simpa only [hU0] using Metric.ball_mem_nhds 0 hτ
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hU_cont.tendsto.eventually hball)
    rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [eventually_ge_atTop 1,
      (hEmp_cons δ hδ_pos).eventually (gt_mem_nhds hη)] with n hn1 hnδ
    have hsub : {ω | τ ≤ U fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ)} ⊆
        {ω | δ ≤ ‖WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j‖} ∪
          {ω | ∑ j, N n ω j ≠ n} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
      obtain ⟨h1, h2⟩ := hnot
      have hdist : dist (fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ)) p₀Vec < δ := by
        rw [dist_pi_lt_iff hδ_pos]; intro j
        rw [empSimplex_weights_apply_of_sum_eq (Nat.pos_iff_ne_zero.mp hn1) h2 j, Real.dist_eq]
        exact (PiLp.norm_apply_le _ j).trans_lt (by simpa [WithLp.ofLp_toLp] using h1)
      have hU_lt : |U fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ)| < τ := by
        simpa only [Metric.mem_ball, Real.dist_eq, hU0, sub_zero] using hδ hdist
      exact not_le_of_gt ((le_abs_self _).trans_lt hU_lt) hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub).trans_lt
      ((measureReal_union_le _ _).trans_lt (by rw [hsum_zero n, add_zero]; exact hnδ))
  intro ε hε
  let K : Set (EuclideanSpace ℝ I₀) := D₀ ∩ {θ | ε ≤ ‖θ - θ₀‖}
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have hempty : {ω | ε ≤ ‖θ_hat n ω - θ₀‖} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
      have hmem : θ_hat n ω ∈ K := ⟨(hθ_min n ω).1, hω⟩
      rw [hK_empty] at hmem; exact Set.notMem_empty _ hmem
    rw [hempty, measureReal_empty]
  · have hK_comp : IsCompact K :=
      hD₀_comp.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := hK_comp.exists_isMinOn hK_ne
      ((continuousOn_dpdLoss hβ hpm_cont (fun _ θ hθ j ↦ hpm_pos θ hθ j) p₀).mono
        Set.inter_subset_left)
    have hθ₁_ne : pm θ₁ ≠ p₀ := fun heq ↦ by
      have hε0 : ε ≤ ‖θ₁ - θ₀‖ := hθ₁_mem.2
      rw [hpm_inj θ₁ hθ₁_mem.1 heq, sub_self, norm_zero] at hε0; exact hε.not_ge hε0
    have hδ_pos : 0 < dpdLoss β p₀ (pm θ₁) :=
      (dpdLoss_pos_iff hβ p₀ (pm θ₁) fun _ ↦ hpm_pos θ₁ hθ₁_mem.1).mpr hθ₁_ne.symm
    rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [(hU_prob (half_pos hδ_pos)).eventually (gt_mem_nhds hη)] with n hn
    have hsub : {ω | ε ≤ ‖θ_hat n ω - θ₀‖} ⊆
        {ω | dpdLoss β p₀ (pm θ₁) / 2 ≤ U fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ)} := by
      intro ω hω
      let u := U fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ)
      have h1 : dpdLoss β p₀ (pm θ₁) ≤ dpdLoss β p₀ (pm (θ_hat n ω)) :=
        hθ₁_min ⟨(hθ_min n ω).1, hω⟩
      have h2 : dpdLoss β (empSimplex n (N n ω)) (pm (θ_hat n ω)) ≤
          dpdLoss β (empSimplex n (N n ω)) p₀ := (hθ_min n ω).2 hθ₀_mem
      have h3 : dpdLoss β p₀ (pm (θ_hat n ω)) ≤
          dpdLoss β (empSimplex n (N n ω)) (pm (θ_hat n ω)) + u := by
        have hb := (abs_le.mp (hU_bound (θ_hat n ω) (hθ_min n ω).1 (empSimplex n (N n ω)))).1
        change -u ≤ dpdLoss β (empSimplex n (N n ω)) (pm (θ_hat n ω)) -
          dpdLoss β p₀ (pm (θ_hat n ω)) at hb
        linarith
      have h4 : dpdLoss β (empSimplex n (N n ω)) p₀ ≤ dpdLoss β p₀ p₀ + u := by
        have hb := (abs_le.mp (hU_bound θ₀ hθ₀_mem (empSimplex n (N n ω)))).2
        change dpdLoss β (empSimplex n (N n ω)) p₀ - dpdLoss β p₀ p₀ ≤ u at hb
        linarith
      have h5 : dpdLoss β p₀ p₀ = 0 := dpdLoss_self β p₀
      have hle : dpdLoss β p₀ (pm θ₁) ≤ 2 * u := by
        calc dpdLoss β p₀ (pm θ₁)
            ≤ dpdLoss β p₀ (pm (θ_hat n ω)) := h1
          _ ≤ dpdLoss β (empSimplex n (N n ω)) (pm (θ_hat n ω)) + u := h3
          _ ≤ dpdLoss β (empSimplex n (N n ω)) p₀ + u := add_le_add h2 le_rfl
          _ ≤ (dpdLoss β p₀ p₀ + u) + u := add_le_add h4 le_rfl
          _ = 2 * u := by rw [h5]; ring
      change dpdLoss β p₀ (pm θ₁) / 2 ≤ u; exact (div_le_iff₀ two_pos).mpr (mul_comm u 2 ▸ hle)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub).trans_lt hn

/-- **Complete existence-to-normality theorem for multinomial MDPDEs**: for `0 ≤ β`, compact `D₀`
with `θ₀ ∈ interior D₀`, full-support identifiable `pm`, continuous Jacobian `W` at `θ₀` with
positive definite bread matrix, any `AEMeasurable` exact minimizer `θ_hat n` on `D₀` satisfies
`√n • (θ_hat n - θ₀) → multivariateGaussian 0 (dpdSandwichCov β (W θ₀) (pm θ₀))`. -/
theorem tendstoInDistribution_sqrt_smul_sub_of_isMinOn_dpdLoss
    {ι I₀ Ω' : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {D₀ : Set (EuclideanSpace ℝ I₀)}
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀}
    {β : ℝ} (hβ : 0 ≤ β)
    (hD₀_comp : IsCompact D₀) (hθ₀_int : θ₀ ∈ interior D₀)
    (hpm_pos : ∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ))
    (hpm_inj : ∀ θ ∈ D₀, pm θ = pm θ₀ → θ = θ₀)
    (hpm_deriv : ∀ θ ∈ D₀, HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin) θ)
    (hW_cont : ContinuousAt W θ₀)
    (hBread : (dpdBreadMatrix β (W θ₀) (fun j ↦ (pm θ₀).weights j)).PosDef)
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n (pm θ₀)) (P n))
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hθ_min : ∀ n ω, θ_hat n ω ∈ D₀ ∧
      IsMinOn (fun θ ↦ dpdLoss β (empSimplex n (N n ω)) (pm θ)) D₀ (θ_hat n ω))
    (hZ : HasLaw Z (multivariateGaussian 0
      (dpdSandwichCov β (W θ₀) (fun j ↦ (pm θ₀).weights j))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop Z P P' := by
  let p₀ := pm θ₀
  let p₀Vec : ι → ℝ := fun j ↦ (p₀.weights j : ℝ)
  have hθ₀_mem : θ₀ ∈ D₀ := interior_subset hθ₀_int
  have hpm_cont : ContinuousOn (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ)) D₀ :=
    fun θ hθ ↦ (hpm_deriv θ hθ).continuousAt.continuousWithinAt
  let Y_emp : (n : ℕ) → Ω n → EuclideanSpace ℝ ι :=
    fun n ω ↦ WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ)
  let θ_emp : EuclideanSpace ℝ ι := WithLp.toLp 2 p₀Vec
  have hEmp_clt := tendstoInDistribution_sqrt_mul_emp_sub_multinomial
    (P' := multivariateGaussian 0 (Matrix.diagonal p₀Vec - Matrix.vecMulVec p₀Vec p₀Vec))
    (Z := id) hN HasLaw.id
  have hEmp_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) • (Y_emp n ω - θ_emp)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j := by
    ext n ω j; simp [Y_emp, θ_emp]
  have hEmp_clt' : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (Y_emp n ω - θ_emp))
      atTop id P (multivariateGaussian 0 (Matrix.diagonal p₀Vec - Matrix.vecMulVec p₀Vec p₀Vec)) :=
    hEmp_eq ▸ hEmp_clt
  have hEmp_cons (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ ‖WithLp.toLp 2 fun j ↦ (N n ω j : ℝ) / (n : ℝ) - p₀Vec j‖}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hEmp_clt' hδ
    refine h.congr fun n ↦ ?_; congr 2
  have hsum_zero (n : ℕ) : (P n).real {ω | ∑ j, N n ω j ≠ n} = 0 := by
    have hm := multinomialMeasure_sum_eq n p₀
    have hmeas_sum : MeasurableSet ({k : ι → ℕ | ∑ j, k j = n}ᶜ) :=
      (measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
        measurable_const).compl
    rw [measureReal_def, show {ω | ∑ j, N n ω j ≠ n} = N n ⁻¹' {k | ∑ j, k j = n}ᶜ by
        ext ω; simp, ← Measure.map_apply_of_aemeasurable (hN n).aemeasurable hmeas_sum,
      (hN n).map_eq]
    have hcompl : (multinomialMeasure n p₀) {k | ∑ j, k j = n}ᶜ = 0 := by
      have := isProbabilityMeasure_multinomialMeasure n p₀
      rw [measure_compl hmeas_sum.of_compl (measure_ne_top _ _), hm, measure_univ, tsub_self]
    rw [hcompl, ENNReal.toReal_zero]
  have hθ_cons := isMinOn_dpdLoss_consistent hβ hD₀_comp hθ₀_mem hpm_pos hpm_inj hpm_cont
    hsum_zero hEmp_cons hθ_min
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀_int)
  have hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • dpdScore β (W (θ_hat n ω)) (fun j ↦ (pm (θ_hat n ω)).weights j)
        (fun j ↦ (N n ω j : ℝ) / (n : ℝ))‖}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [eventually_ge_atTop 1,
      (hθ_cons r₀ hr₀_pos).eventually (gt_mem_nhds hη)] with n hn1 hnr₀
    have hsub : {ω | ε ≤ ‖√(n : ℝ) • dpdScore β (W (θ_hat n ω))
          (fun j ↦ (pm (θ_hat n ω)).weights j) (fun j ↦ (N n ω j : ℝ) / (n : ℝ))‖} ⊆
        {ω | r₀ ≤ ‖θ_hat n ω - θ₀‖} ∪ {ω | ∑ j, N n ω j ≠ n} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
      obtain ⟨h1, h2⟩ := hnot
      have hloc : IsLocalMin (fun x ↦ dpdLoss β (empSimplex n (N n ω)) (pm x)) (θ_hat n ω) :=
        (hθ_min n ω).2.isLocalMin (mem_nhds_iff.mpr ⟨Metric.ball θ₀ r₀, hr₀_sub,
          Metric.isOpen_ball, by rwa [Metric.mem_ball, dist_eq_norm]⟩)
      have hscore0 := dpdScore_eq_zero_of_isLocalMin hβ (empSimplex n (N n ω)) hloc
        (hpm_pos (θ_hat n ω) (hθ_min n ω).1) (hpm_deriv (θ_hat n ω) (hθ_min n ω).1)
      have hemp_eq : (fun j ↦ (N n ω j : ℝ) / (n : ℝ)) =
          fun j ↦ ((empSimplex n (N n ω)).weights j : ℝ) := by
        ext j; exact (empSimplex_weights_apply_of_sum_eq (Nat.pos_iff_ne_zero.mp hn1) h2 j).symm
      rw [Set.mem_ofPred_eq] at hω
      rw [hemp_eq, hscore0, smul_zero, norm_zero] at hω; exact hε.not_ge hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub).trans_lt
      ((measureReal_union_le _ _).trans_lt (by rw [hsum_zero n, add_zero]; exact hnr₀))
  exact tendstoInDistribution_sqrt_smul_sub_of_dpdScore β hN (hpm_pos θ₀ hθ₀_mem)
    (hpm_deriv θ₀ hθ₀_mem) hW_cont hBread hθ_meas hθ_cons hZ_approx hZ

/-- Specialization of
`PaperLib.ProbabilityTheory.tendstoInDistribution_sqrt_smul_sub_of_isMinOn_dpdLoss` to
`PaperLib.ProbabilityTheory.dpdMinimizer β D₀ pm n`. -/
theorem tendstoInDistribution_sqrt_smul_sub_dpdMinimizer
    {ι I₀ Ω' : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : (n : ℕ) → Ω n → ι → ℕ} {D₀ : Set (EuclideanSpace ℝ I₀)}
    {pm : EuclideanSpace ℝ I₀ → StdSimplex ℝ≥0 ι}
    {W : EuclideanSpace ℝ I₀ → Matrix ι I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {Z : Ω' → EuclideanSpace ℝ I₀} {β : ℝ} (hβ : 0 ≤ β)
    (hD₀_comp : IsCompact D₀) (hθ₀_int : θ₀ ∈ interior D₀)
    (hpm_pos : ∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ))
    (hpm_inj : ∀ θ ∈ D₀, pm θ = pm θ₀ → θ = θ₀)
    (hpm_deriv : ∀ θ ∈ D₀, HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
      (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin) θ)
    (hW_cont : ContinuousAt W θ₀)
    (hBread : (dpdBreadMatrix β (W θ₀) (fun j ↦ (pm θ₀).weights j)).PosDef)
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n (pm θ₀)) (P n))
    (hZ : HasLaw Z (multivariateGaussian 0
      (dpdSandwichCov β (W θ₀) (fun j ↦ (pm θ₀).weights j))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (dpdMinimizer β D₀ pm n (N n ω) - θ₀)) atTop Z P P' :=
  tendstoInDistribution_sqrt_smul_sub_of_isMinOn_dpdLoss hβ hD₀_comp hθ₀_int hpm_pos hpm_inj
    hpm_deriv hW_cont hBread hN
    (fun n ↦ (measurable_dpdMinimizer β D₀ pm n).comp_aemeasurable (hN n).aemeasurable)
    (fun n ω ↦ dpdMinimizer_mem_and_isMinOn hβ hD₀_comp ⟨θ₀, interior_subset hθ₀_int⟩
      (fun θ hθ ↦ (hpm_deriv θ hθ).continuousAt.continuousWithinAt)
      (fun _ θ hθ j ↦ hpm_pos θ hθ j) n (N n ω)) hZ

end EmpiricalAsymptotics

/-! ### 4. Boundary Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Sharpness counterexample at `β = 0`**: strict positivity of `q` is required for
`dpdLoss 0 p q ≥ 0`. On `Fin 2`, `p = (1/2, 1/2)` and `q = (0, 1)` give `dpdLoss 0 p q < 0`. -/
theorem counterexample_dpdLoss_zero_not_nonneg :
    ∃ p q : StdSimplex ℝ≥0 (Fin 2), dpdLoss 0 p q < 0 := by
  let p : StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2]
      nonneg := fun _ ↦ zero_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num }
  let q : StdSimplex ℝ≥0 (Fin 2) := StdSimplex.single (1 : Fin 2)
  refine ⟨p, q, ?_⟩
  rw [dpdLoss_zero, Fin.sum_univ_two]
  have hp0 : (p.weights 0 : ℝ) = 1 / 2 := by simp [p]
  have hp1 : (p.weights 1 : ℝ) = 1 / 2 := by simp [p]
  have hq0 : (q.weights 0 : ℝ) = 0 := by simp [q]
  have hq1 : (q.weights 1 : ℝ) = 1 := by simp [q]
  rw [hp0, hp1, hq0, hq1, div_zero, Real.log_zero, mul_zero, zero_add, div_one,
    one_div, Real.log_inv]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private def trinomialSoftmax (x : EuclideanSpace ℝ (Fin 2)) : StdSimplex ℝ≥0 (Fin 3) :=
  let w0 : ℝ := Real.exp (x 0 - 1)
  let w1 : ℝ := Real.exp (x 1)
  let S : ℝ := w0 + w1 + 2
  { weights := Finsupp.equivFunOnFinite.symm ![⟨w0 / S, by positivity⟩,
      ⟨w1 / S, by positivity⟩, ⟨2 / S, by positivity⟩]
    nonneg := fun _ ↦ zero_le
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
      apply NNReal.coe_injective
      have hS : 0 < S := by positivity
      push_cast
      simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val]
      change w0 / S + w1 / S + 2 / S = 1
      field_simp [hS.ne']; ring }

private lemma trinomialSoftmax_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    ((trinomialSoftmax x).weights j : ℝ) =
      (match j with
      | 0 => Real.exp (x 0 - 1)
      | 1 => Real.exp (x 1)
      | 2 => 2) / (Real.exp (x 0 - 1) + Real.exp (x 1) + 2) := by
  fin_cases j <;> rfl

private def trinomialSoftmaxJac (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun j i ↦ ((trinomialSoftmax x).weights j : ℝ) *
    ((if (j : ℕ) = (i : ℕ) then (1 : ℝ) else 0) - ((trinomialSoftmax x).weights i.castSucc : ℝ))

/-- **Active non-degenerate trinomial MDPDE witness**: on `ι = Fin 3`, `I₀ = Fin 2`, `β = 1`,
`θ₀ = toLp 2 ![1, 0] ≠ 0`, and `D₀ = Metric.closedBall θ₀ 1`, `trinomialSoftmax` satisfies every
hypothesis of `tendstoInDistribution_sqrt_smul_sub_of_isMinOn_dpdLoss`, with anisotropic Huber
sandwich covariance strictly distinct from `(dpdBreadMatrix)⁻¹` and `dpdMinimizer` asymptotically
normal. -/
private theorem exists_trinomial_dpd_witness :
    ∃ (D₀ : Set (EuclideanSpace ℝ (Fin 2)))
      (pm : EuclideanSpace ℝ (Fin 2) → StdSimplex ℝ≥0 (Fin 3))
      (W : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 2) ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 2))
      (hP : ∀ n, IsProbabilityMeasure (multinomialMeasure n (pm θ₀))),
      θ₀ ≠ 0 ∧ IsCompact D₀ ∧ θ₀ ∈ interior D₀ ∧
      (∀ θ ∈ D₀, ∀ j, 0 < ((pm θ).weights j : ℝ)) ∧
      (∀ θ ∈ D₀, pm θ = pm θ₀ → θ = θ₀) ∧
      (∀ θ ∈ D₀, HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((pm x).weights j : ℝ))
        (LinearMap.toContinuousLinearMap (W θ).toEuclideanLin) θ) ∧
      ContinuousAt W θ₀ ∧
      (dpdBreadMatrix 1 (W θ₀) (fun j ↦ (pm θ₀).weights j)).PosDef ∧
      dpdSandwichCov 1 (W θ₀) (fun j ↦ (pm θ₀).weights j) ≠
        (dpdBreadMatrix 1 (W θ₀) (fun j ↦ (pm θ₀).weights j))⁻¹ ∧
      @TendstoInDistribution ℕ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ Fin 3 → ℕ) _ _ _ _ _
        (fun (n : ℕ) (k : Fin 3 → ℕ) ↦ √(n : ℝ) • (dpdMinimizer 1 D₀ pm n k - θ₀))
        atTop id (fun n ↦ multinomialMeasure n (pm θ₀)) hP
        (multivariateGaussian 0 (dpdSandwichCov 1 (W θ₀) (fun j ↦ (pm θ₀).weights j)))
        inferInstance := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let D₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall θ₀ 1
  have hθ₀_ne : θ₀ ≠ 0 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [θ₀] at h0
  have hD₀_comp : IsCompact D₀ := isCompact_closedBall θ₀ 1
  have hθ₀_int : θ₀ ∈ interior D₀ := by
    rw [interior_closedBall θ₀ one_ne_zero]; exact Metric.mem_ball_self zero_lt_one
  have hpos : ∀ θ : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 3,
      0 < ((trinomialSoftmax θ).weights j : ℝ) := by
    intro θ j; rw [trinomialSoftmax_apply]; fin_cases j <;> positivity
  have hinj : ∀ θ : EuclideanSpace ℝ (Fin 2),
      trinomialSoftmax θ = trinomialSoftmax θ₀ → θ = θ₀ := by
    intro θ heq
    have h2 : ((trinomialSoftmax θ).weights 2 : ℝ) = ((trinomialSoftmax θ₀).weights 2 : ℝ) := by
      rw [heq]
    have h0 : ((trinomialSoftmax θ).weights 0 : ℝ) = ((trinomialSoftmax θ₀).weights 0 : ℝ) := by
      rw [heq]
    have h1 : ((trinomialSoftmax θ).weights 1 : ℝ) = ((trinomialSoftmax θ₀).weights 1 : ℝ) := by
      rw [heq]
    simp only [trinomialSoftmax_apply] at h0 h1 h2
    have hS0 : 0 < Real.exp (θ 0 - 1) + Real.exp (θ 1) + 2 := by positivity
    have hS1 : 0 < Real.exp (θ₀ 0 - 1) + Real.exp (θ₀ 1) + 2 := by positivity
    have hS_eq : Real.exp (θ 0 - 1) + Real.exp (θ 1) + 2 =
        Real.exp (θ₀ 0 - 1) + Real.exp (θ₀ 1) + 2 := by
      field_simp [hS0.ne', hS1.ne'] at h2; linarith
    rw [hS_eq] at h0 h1
    have he0 := Real.exp_injective ((div_left_inj₀ hS1.ne').mp h0)
    have he1 := Real.exp_injective ((div_left_inj₀ hS1.ne').mp h1)
    ext i; fin_cases i
    · change θ 0 = θ₀ 0; linarith
    · exact he1
  have hderiv : ∀ θ : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun x ↦ WithLp.toLp 2 fun j ↦ ((trinomialSoftmax x).weights j : ℝ))
        (LinearMap.toContinuousLinearMap (trinomialSoftmaxJac θ).toEuclideanLin) θ := by
    intro θ
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0 - 1) + Real.exp (x 1) + 2
    have hS_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < S x := by dsimp [S]; positivity
    have hw0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0 - 1))
        (Real.exp (θ 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ := by
      simpa only [Function.comp_def, PiLp.proj_apply] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const 1).exp
    have hw1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1))
        (Real.exp (θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
      simpa only [Function.comp_def, PiLp.proj_apply] using
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.exp
    have hS_d : HasFDerivAt S
        (Real.exp (θ 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Real.exp (θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ :=
      ((hw0.fun_add hw1).fun_add (hasFDerivAt_const (2 : ℝ) θ)).congr_fderiv (by simp)
    have hcoord (j : Fin 3) : HasFDerivAt (fun x ↦ ((trinomialSoftmax x).weights j : ℝ))
        (∑ i : Fin 2, trinomialSoftmaxJac θ j i • EuclideanSpace.proj (𝕜 := ℝ) i) θ := by
      rw [show (fun x ↦ ((trinomialSoftmax x).weights j : ℝ)) =
          fun x ↦ (match j with | 0 => Real.exp (x 0 - 1) | 1 => Real.exp (x 1) | 2 => 2) / S x
          from funext fun x ↦ trinomialSoftmax_apply x j]
      have hquot {num : EuclideanSpace ℝ (Fin 2) → ℝ} {num' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
          (hnum : HasFDerivAt num num' θ)
          (hmatch : ∀ v : EuclideanSpace ℝ (Fin 2),
            (num' v * S θ - num θ * (Real.exp (θ 0 - 1) * v 0 + Real.exp (θ 1) * v 1)) / S θ ^ 2 =
            ∑ i : Fin 2, trinomialSoftmaxJac θ j i * v i) :
          HasFDerivAt (fun x ↦ num x / S x)
            (∑ i : Fin 2, trinomialSoftmaxJac θ j i • EuclideanSpace.proj (𝕜 := ℝ) i) θ := by
        have hSinv := (hasFDerivAt_inv (hS_pos θ).ne').comp θ hS_d
        refine ((hnum.fun_mul hSinv).congr_of_eventuallyEq (.of_forall fun _ ↦
          (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
        ext v
        have hSne : S θ ≠ 0 := (hS_pos θ).ne'
        have hL :
            ((num θ • ((ContinuousLinearMap.toSpanSingleton ℝ (-(S θ ^ 2)⁻¹)).comp
                (Real.exp (θ 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
                  Real.exp (θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) +
              (S θ)⁻¹ • num') v) =
            (num' v * S θ -
              num θ * (Real.exp (θ 0 - 1) * v 0 + Real.exp (θ 1) * v 1)) / S θ ^ 2 := by
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul]
          field_simp [hSne]; ring
        refine hL.trans ((hmatch v).trans ?_)
        simp [PiLp.proj_apply, smul_eq_mul]
      fin_cases j
      · exact hquot hw0 fun v ↦ by
          have hS : Real.exp (θ 0 - 1) + Real.exp (θ 1) + 2 ≠ 0 := (hS_pos θ).ne'
          simp [trinomialSoftmaxJac, trinomialSoftmax_apply, Fin.sum_univ_two, S]
          field_simp [hS]; ring
      · exact hquot hw1 fun v ↦ by
          have hS : Real.exp (θ 0 - 1) + Real.exp (θ 1) + 2 ≠ 0 := (hS_pos θ).ne'
          simp [trinomialSoftmaxJac, trinomialSoftmax_apply, Fin.sum_univ_two, S]
          field_simp [hS]; ring
      · exact hquot (hasFDerivAt_const (2 : ℝ) θ) fun v ↦ by
          have hS : Real.exp (θ 0 - 1) + Real.exp (θ 1) + 2 ≠ 0 := (hS_pos θ).ne'
          simp [trinomialSoftmaxJac, trinomialSoftmax_apply, Fin.sum_univ_two, S]
          field_simp [hS]; ring
    have hvec : (fun x ↦ WithLp.toLp 2 fun j ↦ ((trinomialSoftmax x).weights j : ℝ)) =
        fun x ↦ ∑ j : Fin 3, ((trinomialSoftmax x).weights j : ℝ) •
          EuclideanSpace.single j (1 : ℝ) := by
      ext x j; fin_cases j <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
    rw [hvec]
    refine (HasFDerivAt.fun_sum fun j _ ↦ (hcoord j).smul_const _).congr_fderiv ?_
    ext v j
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [Fin.sum_univ_three]
  have hW_cont : ContinuousAt trinomialSoftmaxJac θ₀ := by
    refine Continuous.continuousAt (continuous_pi fun j ↦ continuous_pi fun i ↦ ?_)
    have hj_cont (k : Fin 3) : Continuous (fun x ↦ ((trinomialSoftmax x).weights k : ℝ)) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        simpa only [Function.comp_def, PiLp.proj_apply] using
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp (hderiv x).continuousAt
    exact (hj_cont j).mul (continuous_const.sub (hj_cont i.castSucc))
  have hp0_val (j : Fin 3) : ((trinomialSoftmax θ₀).weights j : ℝ) =
      match j with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 1 / 2 := by
    rw [trinomialSoftmax_apply]
    have h0 : θ₀ 0 = 1 := by simp [θ₀]
    have h1 : θ₀ 1 = 0 := by simp [θ₀]
    rw [h0, h1]; fin_cases j <;> norm_num
  have hW0_inj : Function.Injective (trinomialSoftmaxJac θ₀).mulVec := by
    rw [show (trinomialSoftmaxJac θ₀).mulVec = ⇑(trinomialSoftmaxJac θ₀).mulVecLin from rfl,
      ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hr0 := congrFun hv 0
    have hr2 := congrFun hv 2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      trinomialSoftmaxJac, Matrix.of_apply, hp0_val, Pi.zero_apply] at hr0 hr2
    norm_num at hr0 hr2
    ext i; fin_cases i <;> [change v 0 = 0; change v 1 = 0] <;> linarith
  have hBread : (dpdBreadMatrix 1 (trinomialSoftmaxJac θ₀)
      fun j ↦ (trinomialSoftmax θ₀).weights j).PosDef :=
    posDef_dpdBreadMatrix 1 (trinomialSoftmaxJac θ₀) (hpos θ₀) hW0_inj
  have hdiff : dpdSandwichCov 1 (trinomialSoftmaxJac θ₀)
        (fun j ↦ (trinomialSoftmax θ₀).weights j) ≠
      (dpdBreadMatrix 1 (trinomialSoftmaxJac θ₀)
        (fun j ↦ (trinomialSoftmax θ₀).weights j))⁻¹ := by
    intro heq
    let J := dpdBreadMatrix 1 (trinomialSoftmaxJac θ₀) fun j ↦ (trinomialSoftmax θ₀).weights j
    let K := dpdMeatMatrix 1 (trinomialSoftmaxJac θ₀) fun j ↦ (trinomialSoftmax θ₀).weights j
    have hJ_unit : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hBread.isUnit
    have hKJ : K = J := by
      have h1 := congrArg (fun M ↦ J * M * J) heq
      rw [dpdSandwichCov_def] at h1
      change J * (J⁻¹ * K * J⁻¹) * J = J * J⁻¹ * J at h1
      calc K = 1 * K * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (J * J⁻¹) * K * (J⁻¹ * J) := by
          rw [Matrix.mul_nonsing_inv J hJ_unit, Matrix.nonsing_inv_mul J hJ_unit]
        _ = J * (J⁻¹ * K * J⁻¹) * J := by simp only [Matrix.mul_assoc]
        _ = J * J⁻¹ * J := h1
        _ = J := by rw [Matrix.mul_nonsing_inv J hJ_unit, Matrix.one_mul]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hKJ
    simp only [K, J, dpdMeatMatrix_apply, dpdBreadMatrix_apply, Fin.sum_univ_three,
      trinomialSoftmaxJac, Matrix.of_apply, hp0_val] at h00
    norm_num at h00
  have hpm_law : ∀ n, IsProbabilityMeasure (multinomialMeasure n (trinomialSoftmax θ₀)) :=
    fun n ↦ isProbabilityMeasure_multinomialMeasure n _
  have hclt := @tendstoInDistribution_sqrt_smul_sub_dpdMinimizer
    (Fin 3) (Fin 2) (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _ (fun _ ↦ Fin 3 → ℕ) _ _ hpm_law _ _ _
    (fun (_ : ℕ) k ↦ k) D₀ trinomialSoftmax trinomialSoftmaxJac θ₀ id 1
    (by norm_num) hD₀_comp hθ₀_int (fun θ _ j ↦ hpos θ j) (fun θ _ ↦ hinj θ)
    (fun θ _ ↦ hderiv θ) hW_cont hBread (fun _ ↦ HasLaw.id) HasLaw.id
  exact ⟨D₀, trinomialSoftmax, trinomialSoftmaxJac, θ₀, hpm_law, hθ₀_ne, hD₀_comp, hθ₀_int,
    fun θ _ j ↦ hpos θ j, fun θ _ ↦ hinj θ, fun θ _ ↦ hderiv θ, hW_cont, hBread, hdiff, hclt⟩

end Witnesses

end PaperLib.ProbabilityTheory
