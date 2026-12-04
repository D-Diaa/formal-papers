module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Covariance Square-Root Representation and Guerra Interpolation

This module provides the shared Gaussian comparison engine used by finite-dimensional and
continuous-process comparison inequalities (Sudakov–Fernique, Vitale, and Alexander's oscillation
inequality), proved from standard Lean axioms:

1. **Covariance square-root representation**:
   Every centered finite-dimensional Gaussian vector `X : Ω → ι → ℝ` admits a symmetric
   positive-semidefinite matrix square root `A` with `A * A = C` such that `X` agrees in law
   with `g ↦ fun i ↦ ∑ k, A i k * g k` under the standard product Gaussian measure
   `Measure.pi (fun _ ↦ gaussianReal 0 1)`.
2. **Guerra covariance interpolation and Gaussian integration by parts**:
   For smooth `C²` functionals `F : (ι → ℝ) → ℝ` of linear growth with bounded first and second
   partial derivatives, interpolating between `AX` and `AY` along
   `H(t) = √t · AX g + √(1 - t) · AY g'` gives `𝔼[F(AX g)] ≤ 𝔼[F(AY g')]` whenever
   `∑ i j, ∂ᵢ∂ⱼ F(x) (CX i j - CY i j) ≤ 0`.
3. **Sandwich approximation and dense finite exhaustion**:
   Uniform sandwich limits as `β → ∞` together with monotone dense-sequence exhaustion on
   nonempty compact second-countable spaces `T`.

## Main declarations

- `ProbabilityTheory.hasGaussianLaw_matMul_pi`, `ProbabilityTheory.integral_matMul_pi`,
  `ProbabilityTheory.cov_matMul_pi`: Gaussianity, zero mean, and covariance of linear transforms
  of standard i.i.d. normals.
- `ProbabilityTheory.exists_cov_sqrt_pi_gaussianReal`,
  `ProbabilityTheory.hasGaussianLaw_of_isGaussianProcess_fintype`: law representation via the
  covariance matrix square root and finite-marginal Gaussianity of Gaussian processes.
- `ProbabilityTheory.integral_guerra_comp_le_of_hessian`,
  `ProbabilityTheory.cov_sub_self_eq_integral_sub_sq`,
  `ProbabilityTheory.cov_sub_matrix_neg_type`,
  `ProbabilityTheory.integral_comp_cov_sqrt_pi`,
  `ProbabilityTheory.integrable_comp_linear_bound`,
  `ProbabilityTheory.integral_le_of_sand_approx`: Guerra interpolation engine and sandwich
  comparison lemma.
- `ProbabilityTheory.continuous_exists_eq_ciSup`,
  `ProbabilityTheory.exists_dense_finset_exhaustion`,
  `ProbabilityTheory.tendsto_integral_ciSup_exhaustion`: attainment of suprema and dense finite
  exhaustion convergence on compact second-countable spaces.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### Covariance Square-Root Representation on Product Gaussian Space -/

section CovarianceRepresentation

private lemma ciSup_eq_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    (⨆ i : ι, u i) = Finset.univ.sup' Finset.univ_nonempty u := by
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' u (Finset.mem_univ i)) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  exact hi₀ ▸ le_ciSup (Finite.bddAbove_range u) i₀

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · simp only [Finset.sup'_insert hse]
      exact (hf a (mem_insert_self a s)).max (ih hse fun i hi ↦ hf i (mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse; simpa using hf a (mem_singleton_self a)

private lemma memLp_eval_gaussianPi {ι : Type*} [Fintype ι] (k : ι) :
    MemLp (fun g : ι → ℝ ↦ g k) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k)

/-- The linear image `g ↦ fun i ↦ ∑ k, A i k * g k` of the standard product Gaussian measure
`Measure.pi (fun _ ↦ gaussianReal 0 1)` has `HasGaussianLaw`. -/
theorem hasGaussianLaw_matMul_pi {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    HasGaussianLaw (fun g : ι → ℝ ↦ fun i : ι ↦ ∑ k : ι, A i k * g k)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (k : ι) : HasGaussianLaw (fun g : ι → ℝ ↦ g k) μ₀ :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      change IsGaussian (μ₀.map (Function.eval k))
      rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).map_eq]; infer_instance⟩
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun g i := ∑ k : ι, A i k * g k
      map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]
      cont := by fun_prop }
  exact ((iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).hasGaussianLaw hcoord).map_fun L

/-- Every coordinate `i` of `g ↦ fun i ↦ ∑ k, A i k * g k` has mean zero under the standard
product Gaussian measure `Measure.pi (fun _ ↦ gaussianReal 0 1)`. -/
theorem integral_matMul_pi {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    ∫ g : ι → ℝ, (∑ k : ι, A i k * g k) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  rw [integral_finsetSum Finset.univ fun k _ ↦
    ((memLp_eval_gaussianPi k).integrable one_le_two).const_mul (A i k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
  have hm : (∫ g : ι → ℝ, g k ∂μ₀) = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
    rw [← hmp.map_eq]
    exact (integral_map (μ := μ₀) (φ := Function.eval k) (f := id)
      (measurable_pi_apply k).aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [integral_const_mul, hm, integral_id_gaussianReal, mul_zero]

/-- If `A` is self-adjoint and `A * A = C`, then the linear transform
`g ↦ fun i ↦ ∑ k, A i k * g k` under `Measure.pi (fun _ ↦ gaussianReal 0 1)` has covariance
`C i j` between coordinates `i` and `j`. -/
theorem cov_matMul_pi {ι : Type*} [Fintype ι]
    {A C : Matrix ι ι ℝ} (hAsa : IsSelfAdjoint A) (hAA : A * A = C) (i j : ι) :
    cov[fun g : ι → ℝ ↦ ∑ k : ι, A i k * g k, fun g : ι → ℝ ↦ ∑ k : ι, A j k * g k;
      Measure.pi fun _ : ι ↦ gaussianReal 0 1] = C i j := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind := iIndepFun_pi (X := fun (_ : ι) ↦ (id : ℝ → ℝ))
    fun _ ↦ (aemeasurable_id : AEMeasurable id (gaussianReal 0 1))
  have hcov0 (k l : ι) :
      cov[fun g : ι → ℝ ↦ g k, fun g : ι → ℝ ↦ g l; μ₀] = if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
      have hv := variance_map (μ := μ₀) (X := id) (Y := Function.eval k)
        aemeasurable_id hmp.measurable.aemeasurable
      have hvar_eq : Var[fun g : ι → ℝ ↦ g k; μ₀] = Var[id; gaussianReal 0 1] := by
        rw [← hmp.map_eq]; exact hv.symm
      change cov[fun g : ι → ℝ ↦ g k, fun g : ι → ℝ ↦ g k; μ₀] = 1
      rw [covariance_self (memLp_eval_gaussianPi k).aemeasurable, hvar_eq,
        variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hkl, ↓reduceIte]
      exact (hind.indepFun hkl).covariance_eq_zero
        (memLp_eval_gaussianPi k) (memLp_eval_gaussianPi l)
  rw [covariance_fun_sum_left (fun k ↦ (memLp_eval_gaussianPi k).const_mul (A i k))
    (memLp_finsetSum _ fun l _ ↦ (memLp_eval_gaussianPi l).const_mul (A j l))]
  have hsum : (∑ k : ι, cov[fun g ↦ A i k * g k, fun g ↦ ∑ l : ι, A j l * g l; μ₀]) =
      ∑ k : ι, A i k * A k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_fun_sum_right (fun l ↦ (memLp_eval_gaussianPi l).const_mul (A j l))
      ((memLp_eval_gaussianPi k).const_mul (A i k))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
          rw [hcov0 k l, ite_eq_right_iff.mpr fun h ↦ (hlk h.symm).elim]; ring)
        (fun hm ↦ absurd (Finset.mem_univ k) hm),
      hcov0 k k, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    simp [(congr_fun (congr_fun hAsa.star_eq j) k).symm]
  rw [hsum, ← Matrix.mul_apply, hAA]

private lemma variance_linear_comb_of_hasGaussianLaw {Ω' ι : Type*}
    [MeasurableSpace Ω'] [Fintype ι] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ι → ℝ} (hZ : HasGaussianLaw Z P') (c : ι → ℝ) :
    Var[fun ω ↦ ∑ i : ι, c i * Z ω i; P'] =
      ∑ i : ι, ∑ j : ι, c i * c j * cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P'] := by
  have hmem : MemLp (fun ω ↦ ∑ i : ι, c i * Z ω i) 2 P' := by
    simpa only [Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun i _ ↦ (hZ.eval i).memLp_two.const_mul (c i)
  rw [← covariance_self hmem.aemeasurable,
    covariance_fun_sum_fun_sum (fun i ↦ (hZ.eval i).memLp_two.const_mul (c i))
      (fun j ↦ (hZ.eval j).memLp_two.const_mul (c j))]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- Every centered `HasGaussianLaw` vector `X : Ω → ι → ℝ` admits a self-adjoint covariance
square root `A : Matrix ι ι ℝ` (`A * A = C`) such that `P.map X` equals the pushforward of
`Measure.pi (fun _ ↦ gaussianReal 0 1)` under `g ↦ fun i ↦ ∑ k, A i k * g k`. -/
theorem exists_cov_sqrt_pi_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ ω, X ω i ∂P = 0) :
    ∃ A : Matrix ι ι ℝ, IsSelfAdjoint A ∧
      A * A = Matrix.of (fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P]) ∧
      P.map X = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun g : ι → ℝ ↦ fun i : ι ↦ ∑ k : ι, A i k * g k) := by
  classical
  let C : Matrix ι ι ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P]
  have hC : C.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext u v; simp [C, Matrix.conjTranspose_apply, covariance_comm]) fun c ↦ by
    rw [show star c ⬝ᵥ Matrix.mulVec C c = Var[fun ω ↦ ∑ i : ι, c i * X ω i; P] by
      rw [variance_linear_comb_of_hasGaussianLaw hX c]
      simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change star c i * (cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] * c j) = _
        rw [star_trivial]; ring]
    exact variance_nonneg _ P
  let A := CFC.sqrt C
  have hAsa : IsSelfAdjoint A := (CFC.sqrt_nonneg C).isSelfAdjoint
  have hAA : A * A = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  refine ⟨A, hAsa, hAA, Measure.ext_of_charFunDual (funext fun L : StrongDual ℝ (ι → ℝ) ↦ ?_)⟩
  rw [hX.charFunDual_map_eq L, (hasGaussianLaw_matMul_pi A).charFunDual_map_eq L]
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let GX : (ι → ℝ) → ι → ℝ := fun g i ↦ ∑ k : ι, A i k * g k
  let c : ι → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq (z : ι → ℝ) : L z = ∑ i : ι, c i * z i := by
    conv_lhs => rw [show z = ∑ i : ι, z i • Pi.single i (1 : ℝ) by
      ext u; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hLX : (L ∘ X) = fun ω ↦ ∑ i : ι, c i * X ω i := funext fun ω ↦ hL_eq (X ω)
  have hLG : (L ∘ GX) = fun g ↦ ∑ i : ι, c i * GX g i := funext fun g ↦ hL_eq (GX g)
  have hmX : P[L ∘ X] = 0 := by
    rw [hLX, integral_finsetSum _ fun i _ ↦ (hX.eval i).integrable.const_mul (c i)]
    simp [integral_const_mul, hEX]
  have hmG : μ₀[L ∘ GX] = 0 := by
    rw [hLG, integral_finsetSum _ fun i _ ↦
      ((hasGaussianLaw_matMul_pi A).eval i).integrable.const_mul (c i)]
    simp [integral_const_mul, integral_matMul_pi A]
  have hv : Var[L ∘ X; P] = Var[L ∘ GX; μ₀] := by
    rw [hLX, hLG, variance_linear_comb_of_hasGaussianLaw hX c,
      variance_linear_comb_of_hasGaussianLaw (hasGaussianLaw_matMul_pi A) c]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [cov_matMul_pi hAsa hAA i j]; rfl
  rw [hmX, hmG, hv]

/-- Viewing an `IsGaussianProcess` `X : ι → Ω → ℝ` on a finite index type `ι` as a random
vector `ω ↦ fun i ↦ X i ω` preserves `HasGaussianLaw`. -/
theorem hasGaussianLaw_of_isGaussianProcess_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) : HasGaussianLaw (fun ω i ↦ X i ω) P := by
  have := Fintype.ofFinite ι
  exact (hX.hasGaussianLaw Finset.univ).map_fun
    ({ toFun v i := v ⟨i, Finset.mem_univ i⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl
       cont := continuous_pi fun i ↦
         continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset ι)) } :
      (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ))

end CovarianceRepresentation

/-! ### Guerra Interpolation and Gaussian Integration by Parts -/

section GuerraInterpolation

private lemma integrable_abs_matMul_pi {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun g : ι → ℝ ↦ |∑ k : ι, A i k * g k|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun k _ ↦
    ((memLp_eval_gaussianPi k).integrable one_le_two).norm.const_mul |A i k|).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)

private lemma integral_mul_matMul_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (dφ : (ι → ℝ) → ι → ℝ)
    (hφ_cont : Continuous φ) (hdφ_cont : ∀ k, Continuous (fun g ↦ dφ g k))
    (hφ_diff : ∀ g k, HasDerivAt (fun y : ℝ ↦ φ (Function.update g k y)) (dφ g k) (g k))
    {M : ℝ} (hφ_bnd : ∀ g, |φ g| ≤ M) (hdφ_bnd : ∀ g k, |dφ g k| ≤ M) (s : ι) :
    ∫ g : ι → ℝ, φ g * (∑ k : ι, A s k * g k) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∑ k : ι, A s k * ∫ g : ι → ℝ, dφ g k ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hint_prod (k : ι) : Integrable (fun g : ι → ℝ ↦ g k * φ g) μ₀ :=
    (((memLp_eval_gaussianPi k).integrable one_le_two).norm.const_mul M).mono'
      ((continuous_apply k).mul hφ_cont).aestronglyMeasurable (.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hφ_bnd g) (abs_nonneg _))
  have hint_dφ (k : ι) : Integrable (fun g : ι → ℝ ↦ dφ g k) μ₀ :=
    Integrable.of_bound (hdφ_cont k).aestronglyMeasurable M
      (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hdφ_bnd g k)
  have h1d (k : ι) (g : ι → ℝ) : ∫ y : ℝ, y * φ (Function.update g k y) ∂gaussianReal 0 1 =
      ∫ y : ℝ, dφ (Function.update g k y) k ∂gaussianReal 0 1 := by
    have hupd_cont : Continuous (fun y : ℝ ↦ Function.update g k y) := continuous_pi fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; exact continuous_id
      · simpa [hj] using continuous_const
    have hderiv_at (y : ℝ) :
        HasDerivAt (fun z : ℝ ↦ φ (Function.update g k z)) (dφ (Function.update g k y) k) y := by
      have hd := hφ_diff (Function.update g k y) k
      have hup : Function.update (Function.update g k y) k = Function.update g k := by
        ext z j; by_cases hj : j = k <;> simp [hj]
      rwa [hup, Function.update_self] at hd
    have hdiff : Differentiable ℝ (fun y : ℝ ↦ φ (Function.update g k y)) :=
      fun y ↦ (hderiv_at y).differentiableAt
    have hderiv_eq : deriv (fun y : ℝ ↦ φ (Function.update g k y)) =
        fun y ↦ dφ (Function.update g k y) k := funext fun y ↦ (hderiv_at y).deriv
    have hyφ : Integrable (fun y : ℝ ↦ y * φ (Function.update g k y)) (gaussianReal 0 1) :=
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M).mono'
        (continuous_id.mul hdiff.continuous).aestronglyMeasurable (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hφ_bnd _) (abs_nonneg _))
    have hd_int :
        Integrable (deriv (fun y : ℝ ↦ φ (Function.update g k y))) (gaussianReal 0 1) := by
      rw [hderiv_eq]
      exact Integrable.of_bound ((hdφ_cont k).comp hupd_cont).aestronglyMeasurable M
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hdφ_bnd _ k)
    rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _ hdiff hyφ hd_int,
      hderiv_eq]
  have hcoord (k : ι) : ∫ g : ι → ℝ, g k * φ g ∂μ₀ = ∫ g : ι → ℝ, dφ g k ∂μ₀ := by
    rw [← TauCeti.integral_integral_update_pi _ k (hint_prod k),
      integral_congr_ae (.of_forall fun g ↦ by simp only [Function.update_self]; exact h1d k g),
      TauCeti.integral_integral_update_pi _ k (hint_dφ k)]
  rw [show (fun g : ι → ℝ ↦ φ g * ∑ k : ι, A s k * g k) =
      fun g ↦ ∑ k : ι, A s k * (g k * φ g) from
      funext fun g ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum Finset.univ fun k _ ↦ (hint_prod k).const_mul (A s k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hcoord k]

private lemma guerra_slice_ibp {ι : Type*} [Fintype ι]
    {A C : Matrix ι ι ℝ} (hAsa : IsSelfAdjoint A) (hAA : A * A = C)
    (gF : (ι → ℝ) → ι → ℝ) (hF : (ι → ℝ) → ι → ι → ℝ)
    (hgF_cont : ∀ i, Continuous (fun x ↦ gF x i))
    (hhF_cont : ∀ i j, Continuous (fun x ↦ hF x i j))
    (hgF_fderiv : ∀ x i, HasFDerivAt (fun z ↦ gF z i)
      (∑ j : ι, hF x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x)
    {M : ℝ} (hgF_bnd : ∀ x i, |gF x i| ≤ M) (hhF_bnd : ∀ x i j, |hF x i j| ≤ M)
    {a : ℝ} (ha : 0 < a) (v : ι → ℝ) (i : ι) :
    (2 * Real.sqrt a)⁻¹ *
        ∫ g : ι → ℝ, gF (fun j ↦ Real.sqrt a * (∑ k : ι, A j k * g k) + v j) i *
          (∑ k : ι, A i k * g k) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (1 / 2 : ℝ) * ∫ g : ι → ℝ, ∑ j : ι,
        hF (fun l ↦ Real.sqrt a * (∑ k : ι, A l k * g k) + v l) i j * C i j
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let U (g : ι → ℝ) (j : ι) : ℝ := Real.sqrt a * (∑ k : ι, A j k * g k) + v j
  have hU_cont : Continuous U := by dsimp only [U]; fun_prop
  have hdiff_upd (g : ι → ℝ) (k : ι) : HasDerivAt (fun y : ℝ ↦ gF (U (Function.update g k y)) i)
      (Real.sqrt a * ∑ j : ι, hF (U g) i j * A j k) (g k) := by
    have hu_i (j : ι) :
        HasDerivAt (fun y : ℝ ↦ U (Function.update g k y) j) (Real.sqrt a * A j k) (g k) := by
      have hs : (fun y : ℝ ↦ U (Function.update g k y) j) = fun y ↦
          (Real.sqrt a * ∑ l ∈ Finset.univ.erase k, A j l * g l + v j) +
            Real.sqrt a * A j k * y := by
        ext y; dsimp only [U]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
          Finset.sum_congr rfl fun l hl ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]; ring
      rw [hs]
      simpa using ((hasDerivAt_id (g k)).const_mul (Real.sqrt a * A j k)).const_add
        (Real.sqrt a * ∑ l ∈ Finset.univ.erase k, A j l * g l + v j)
    have hg_base : HasFDerivAt (fun z ↦ gF z i)
        (∑ j : ι, hF (U g) i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)
        (U (Function.update g k (g k))) := by
      rw [Function.update_eq_self]; exact hgF_fderiv (U g) i
    refine (hg_base.comp (g k) (hasFDerivAt_pi.mpr fun j ↦
      (hu_i j).hasFDerivAt)).hasDerivAt.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hh_cont : ∀ j, Continuous (fun g ↦ hF (U g) i j) := fun j ↦ (hhF_cont i j).comp hU_cont
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgF_bnd 0 i)
  have hsum_bnd (g : ι → ℝ) (k : ι) :
      |∑ j : ι, hF (U g) i j * A j k| ≤ ∑ j : ι, M * |A j k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hhF_bnd _ i j) (abs_nonneg _))
  have hibp := integral_mul_matMul_pi A (fun g ↦ gF (U g) i)
    (fun g k ↦ Real.sqrt a * ∑ j : ι, hF (U g) i j * A j k) ((hgF_cont i).comp hU_cont)
    (fun k ↦ by fun_prop) hdiff_upd (M := max M (∑ k : ι, Real.sqrt a * ∑ j : ι, M * |A j k|))
    (fun g ↦ (hgF_bnd _ i).trans (le_max_left _ _)) (fun g k ↦ le_trans (by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hsum_bnd g k) (Real.sqrt_nonneg _)).trans
        (Finset.single_le_sum (f := fun l ↦ Real.sqrt a * ∑ j : ι, M * |A j l|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k))) (le_max_right _ _)) i
  have hint_g (k : ι) :
      Integrable (fun g : ι → ℝ ↦ A i k * ∑ j : ι, hF (U g) i j * A j k) μ₀ :=
    Integrable.of_bound (by fun_prop : Continuous fun g ↦
        A i k * ∑ j : ι, hF (U g) i j * A j k).aestronglyMeasurable
      (|A i k| * ∑ j : ι, M * |A j k|) (.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hsum_bnd g k) (abs_nonneg _))
  change (2 * Real.sqrt a)⁻¹ * ∫ g : ι → ℝ, gF (U g) i * (∑ k : ι, A i k * g k) ∂μ₀ =
    (1 / 2 : ℝ) * ∫ g : ι → ℝ, ∑ j : ι, hF (U g) i j * C i j ∂μ₀
  rw [hibp, show (2 * Real.sqrt a)⁻¹ * ∑ k : ι, A i k *
        ∫ g : ι → ℝ, Real.sqrt a * ∑ j : ι, hF (U g) i j * A j k ∂μ₀ =
      (1 / 2 : ℝ) * ∑ k : ι, ∫ g : ι → ℝ, A i k * ∑ j : ι, hF (U g) i j * A j k ∂μ₀ by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'; field_simp [hsq],
    ← integral_finsetSum Finset.univ fun k _ ↦ hint_g k]
  congr 1; refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAsum : ∑ k : ι, A i k * A j k = C i j := by
    rw [← hAA, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(congr_fun (congr_fun hAsa.star_eq j) k).symm]; rfl
  rw [← hAsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Guerra covariance interpolation comparison**: if `AX, AY` are self-adjoint square roots of
`CX, CY`, and `F : (ι → ℝ) → ℝ` has continuous bounded first and second partial derivatives
`gF, hF`, linear growth `|F x| ≤ C₀ + C₁ * ∑ i, |x i|`, and nonpositive Hessian contraction
`∑ i j, hF x i j * (CX i j - CY i j) ≤ 0`, then
`∫ g, F (fun i ↦ ∑ k, AX i k * g k) ∂μ₀ ≤ ∫ g', F (fun i ↦ ∑ k, AY i k * g' k) ∂μ₀`. -/
theorem integral_guerra_comp_le_of_hessian {ι : Type*} [Fintype ι] [Nonempty ι]
    {AX AY CX CY : Matrix ι ι ℝ}
    (hAX_sa : IsSelfAdjoint AX) (hAX_sq : AX * AX = CX)
    (hAY_sa : IsSelfAdjoint AY) (hAY_sq : AY * AY = CY)
    (F : (ι → ℝ) → ℝ) (gF : (ι → ℝ) → ι → ℝ) (hF : (ι → ℝ) → ι → ι → ℝ)
    (hF_cont : Continuous F) (hgF_cont : ∀ i, Continuous (fun x ↦ gF x i))
    (hhF_cont : ∀ i j, Continuous (fun x ↦ hF x i j))
    (hF_fderiv : ∀ x, HasFDerivAt F
      (∑ i : ι, gF x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x)
    (hgF_fderiv : ∀ x i, HasFDerivAt (fun z ↦ gF z i)
      (∑ j : ι, hF x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x)
    {C₀ C₁ M : ℝ} (hC₁ : 0 ≤ C₁) (hF_bnd : ∀ x, |F x| ≤ C₀ + C₁ * ∑ i : ι, |x i|)
    (hgF_bnd : ∀ x i, |gF x i| ≤ M) (hhF_bnd : ∀ x i j, |hF x i j| ≤ M)
    (hhess_nonpos : ∀ x, ∑ i : ι, ∑ j : ι, hF x i j * (CX i j - CY i j) ≤ 0) :
    ∫ g : ι → ℝ, F (fun i ↦ ∑ k : ι, AX i k * g k) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
    ∫ g' : ι → ℝ, F (fun i ↦ ∑ k : ι, AY i k * g' k)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let μ : Measure ((ι → ℝ) × (ι → ℝ)) := μ₀.prod μ₀
  let GX (g : ι → ℝ) (i : ι) : ℝ := ∑ k : ι, AX i k * g k
  let GY (g' : ι → ℝ) (i : ι) : ℝ := ∑ k : ι, AY i k * g' k
  let H (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ :=
    Real.sqrt t * GX p.1 i + Real.sqrt (1 - t) * GY p.2 i
  let Φ (t : ℝ) : ℝ := ∫ p, F (H t p) ∂μ
  let Φ' (t : ℝ) : ℝ := (1 / 2 : ℝ) *
    ∫ p, (∑ i : ι, ∑ j : ι, hF (H t p) i j * (CX i j - CY i j)) ∂μ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgF_bnd 0 (Classical.arbitrary ι))
  let domF : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦ C₀ + C₁ * ∑ i : ι, (|GX p.1 i| + |GY p.2 i|)
  have hdomF_int : Integrable domF μ := (integrable_const C₀).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ ((integrable_abs_matMul_pi AX i).comp_fst μ₀).add
      ((integrable_abs_matMul_pi AY i).comp_snd μ₀)).const_mul C₁)
  have hF_dom (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : (ι → ℝ) × (ι → ℝ)) :
      |F (H t p)| ≤ domF p := by
    have hs1 : |Real.sqrt t| ≤ 1 :=
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_one.mpr ht.2)
    have hs2 : |Real.sqrt (1 - t)| ≤ 1 :=
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_one.mpr (by linarith [ht.1]))
    refine (hF_bnd (H t p)).trans ?_; dsimp only [domF]; gcongr with i _
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]; exact (add_le_add (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))).trans_eq (by ring))
  have hcont_H (t : ℝ) : Continuous (H t) := by dsimp only [H, GX, GY]; fun_prop
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    continuousOn_of_dominated (fun t _ ↦ (hF_cont.comp (hcont_H t)).aestronglyMeasurable)
      (fun t ht ↦ .of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_dom t ht p) hdomF_int
      (.of_forall fun p ↦ (hF_cont.comp (by dsimp only [H, GX, GY]; fun_prop)).continuousOn)
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t₀ ht₀; have ht₀_pos : 0 < t₀ := ht₀.1; have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    let η : ℝ := min t₀ (1 - t₀) / 2; have hη_pos : 0 < η := by positivity
    let dF (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ := ∑ i : ι, gF (H t p) i *
      ((2 * Real.sqrt t)⁻¹ * GX p.1 i - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 i)
    let B₀ : (ι → ℝ) × (ι → ℝ) → ℝ := fun p ↦ M * ((2 * Real.sqrt (t₀ / 2))⁻¹ *
      ∑ i : ι, |GX p.1 i| + (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ * ∑ i : ι, |GY p.2 i|)
    have hdF_cont (t : ℝ) : Continuous (dF t) := by
      have : ∀ i, Continuous (fun p ↦ gF (H t p) i) := fun i ↦ (hgF_cont i).comp (hcont_H t)
      dsimp only [dF, GX, GY]; fun_prop
    have hB_int : Integrable B₀ μ := (((integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_abs_matMul_pi AX i).comp_fst μ₀).const_mul _).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_abs_matMul_pi AY i).comp_snd μ₀).const_mul _)).const_mul M
    have hη_t : η ≤ t₀ / 2 := by dsimp only [η]; linarith [min_le_left t₀ (1 - t₀)]
    have hη_1t : η ≤ (1 - t₀) / 2 := by dsimp only [η]; linarith [min_le_right t₀ (1 - t₀)]
    have h_bound : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball t₀ η, ‖dF t p‖ ≤ B₀ p :=
      .of_forall fun p t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        have hsq_t : (2 * Real.sqrt t)⁻¹ ≤ (2 * Real.sqrt (t₀ / 2))⁻¹ := by gcongr; linarith
        have hsq_1t : (2 * Real.sqrt (1 - t))⁻¹ ≤ (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ := by
          gcongr; linarith
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i ↦
            M * ((2 * Real.sqrt (t₀ / 2))⁻¹ * |GX p.1 i| +
              (2 * Real.sqrt ((1 - t₀) / 2))⁻¹ * |GY p.2 i|)) fun i _ ↦ ?_).trans_eq
          (by simp only [B₀, ← Finset.mul_sum, Finset.sum_add_distrib]))
        rw [abs_mul]
        refine mul_le_mul (hgF_bnd _ i) ((abs_sub _ _).trans ?_) (abs_nonneg _) hM0
        have hn1 : 0 ≤ (2 * Real.sqrt t)⁻¹ := inv_nonneg.mpr (by positivity)
        have hn2 : 0 ≤ (2 * Real.sqrt (1 - t))⁻¹ := inv_nonneg.mpr (by positivity)
        rw [abs_mul, abs_mul, abs_of_nonneg hn1, abs_of_nonneg hn2]
        exact add_le_add (mul_le_mul_of_nonneg_right hsq_t (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hsq_1t (abs_nonneg _))
    have h_diff : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ F (H u p)) (dF t p) t := by
      refine .of_forall fun p t ht ↦ ?_; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have hHu_i (i : ι) : HasDerivAt (fun u ↦ H u p i)
          ((2 * Real.sqrt t)⁻¹ * GX p.1 i - (2 * Real.sqrt (1 - t))⁻¹ * GY p.2 i) t := by
        have h1 := ((Real.hasDerivAt_sqrt (by linarith : (0 : ℝ) < t).ne').mul_const
          (GX p.1 i)).congr_deriv (by rw [one_div, mul_inv_rev])
        have h2 := (((Real.hasDerivAt_sqrt (by linarith : (0 : ℝ) < 1 - t).ne').comp t (by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).mul_const (GY p.2 i)).congr_deriv
          (by rw [one_div, mul_inv_rev])
        exact (h1.fun_add h2).congr_deriv (by ring)
      exact (((hF_fderiv (H t p)).comp t (hasFDerivAt_pi.mpr fun i ↦
        (hHu_i i).hasFDerivAt)).hasDerivAt).congr_deriv (by simp [dF])
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
      (.of_forall fun t ↦ (hF_cont.comp (hcont_H t)).aestronglyMeasurable)
      (hdomF_int.mono' (hF_cont.comp (hcont_H t₀)).aestronglyMeasurable
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_dom t₀ ⟨ht₀.1.le, ht₀.2.le⟩ p))
      (hdF_cont t₀).aestronglyMeasurable h_bound hB_int h_diff).2.congr_deriv ?_
    have hg_int {Z : (ι → ℝ) × (ι → ℝ) → ℝ} (hZc : Continuous Z)
        (hZi : Integrable (fun p ↦ |Z p|) μ) (i : ι) :
        Integrable (fun p ↦ gF (H t₀ p) i * Z p) μ :=
      ((hZi.const_mul M).mono' (((hgF_cont i).comp (hcont_H t₀)).mul hZc).aestronglyMeasurable
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hgF_bnd _ i) (abs_nonneg _)))
    have hgGX_int (i : ι) := hg_int (by fun_prop) ((integrable_abs_matMul_pi AX i).comp_fst μ₀) i
    have hgGY_int (i : ι) := hg_int (by fun_prop) ((integrable_abs_matMul_pi AY i).comp_snd μ₀) i
    have hint_C_i (C' : Matrix ι ι ℝ) (i : ι) :
        Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ ∑ j : ι, hF (H t₀ p) i j * C' i j) μ := by
      have : ∀ j, Continuous (fun p ↦ hF (H t₀ p) i j) := fun j ↦ (hhF_cont i j).comp (hcont_H t₀)
      exact Integrable.of_bound (by fun_prop : Continuous fun p ↦
          ∑ j : ι, hF (H t₀ p) i j * C' i j).aestronglyMeasurable (∑ j : ι, M * |C' i j|)
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hhF_bnd _ i j) (abs_nonneg _)))
    have hX_ibp (i : ι) : (2 * Real.sqrt t₀)⁻¹ * ∫ p, gF (H t₀ p) i * GX p.1 i ∂μ =
          (1 / 2 : ℝ) * ∫ p, ∑ j : ι, hF (H t₀ p) i j * CX i j ∂μ := by
      rw [integral_prod_symm _ (hgGX_int i), integral_prod_symm _ (hint_C_i CX i),
        ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun g' ↦ guerra_slice_ibp hAX_sa hAX_sq gF hF hgF_cont
        hhF_cont hgF_fderiv hgF_bnd hhF_bnd ht₀_pos (fun j ↦ Real.sqrt (1 - t₀) * GY g' j) i)
    have hY_ibp (i : ι) : (2 * Real.sqrt (1 - t₀))⁻¹ * ∫ p, gF (H t₀ p) i * GY p.2 i ∂μ =
          (1 / 2 : ℝ) * ∫ p, ∑ j : ι, hF (H t₀ p) i j * CY i j ∂μ := by
      rw [integral_prod _ (hgGY_int i), integral_prod _ (hint_C_i CY i),
        ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      have hHc (g' : ι → ℝ) : H t₀ (g, g') =
          fun j ↦ Real.sqrt (1 - t₀) * (∑ k : ι, AY j k * g' k) + Real.sqrt t₀ * GX g j :=
        funext fun j ↦ add_comm _ _
      change (2 * Real.sqrt (1 - t₀))⁻¹ *
          ∫ g' : ι → ℝ, gF (H t₀ (g, g')) i * (∑ k : ι, AY i k * g' k) ∂μ₀ =
        (1 / 2 : ℝ) * ∫ g' : ι → ℝ, ∑ j : ι, hF (H t₀ (g, g')) i j * CY i j ∂μ₀
      simp_rw [hHc]
      exact guerra_slice_ibp hAY_sa hAY_sq gF hF hgF_cont hhF_cont hgF_fderiv
        hgF_bnd hhF_bnd h1t₀_pos (fun j ↦ Real.sqrt t₀ * GX g j) i
    rw [show ∫ p, dF t₀ p ∂μ = (2 * Real.sqrt t₀)⁻¹ * ∑ i : ι, ∫ p, gF (H t₀ p) i * GX p.1 i ∂μ -
          (2 * Real.sqrt (1 - t₀))⁻¹ * ∑ i : ι, ∫ p, gF (H t₀ p) i * GY p.2 i ∂μ by
        rw [show dF t₀ = fun p ↦ ∑ i : ι, ((2 * Real.sqrt t₀)⁻¹ * (gF (H t₀ p) i * GX p.1 i) -
              (2 * Real.sqrt (1 - t₀))⁻¹ * (gF (H t₀ p) i * GY p.2 i)) from
            funext fun p ↦ Finset.sum_congr rfl fun i _ ↦ by ring,
          integral_finsetSum Finset.univ (f := fun i p ↦
            (2 * Real.sqrt t₀)⁻¹ * (gF (H t₀ p) i * GX p.1 i) -
              (2 * Real.sqrt (1 - t₀))⁻¹ * (gF (H t₀ p) i * GY p.2 i))
            fun i _ ↦ ((hgGX_int i).const_mul _).sub ((hgGY_int i).const_mul _),
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_sub ((hgGX_int i).const_mul _) ((hgGY_int i).const_mul _),
              integral_const_mul, integral_const_mul],
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum],
        Finset.mul_sum, Finset.mul_sum]
    simp_rw [hX_ibp, hY_ibp, ← Finset.mul_sum, ← mul_sub]; dsimp only [Φ']; congr 1
    rw [← integral_finsetSum Finset.univ (f := fun i p ↦ ∑ j : ι, hF (H t₀ p) i j * CX i j)
          (fun i _ ↦ hint_C_i CX i),
        ← integral_finsetSum Finset.univ (f := fun i p ↦ ∑ j : ι, hF (H t₀ p) i j * CY i j)
          (fun i _ ↦ hint_C_i CY i),
        ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_C_i CX i)
          (integrable_finsetSum Finset.univ fun i _ ↦ hint_C_i CY i)]
    exact integral_congr_ae
      (.of_forall fun p ↦ by simp only [← Finset.sum_sub_distrib, ← mul_sub])
  obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hΦ_cont hΦ_deriv
  have hΦ_le : Φ 1 ≤ Φ 0 := by
    have : Φ' c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (integral_nonpos fun p ↦ hhess_nonpos (H c p))
    linarith [show Φ 1 - Φ 0 = Φ' c by rw [hc_eq, sub_zero, div_one]]
  have hint_mat (A : Matrix ι ι ℝ) :
      Integrable (fun g : ι → ℝ ↦ F (fun i ↦ ∑ k : ι, A i k * g k)) μ₀ :=
    ((integrable_const C₀).add ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_abs_matMul_pi A i).const_mul C₁)).mono'
      (hF_cont.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hF_bnd _)
  rw [← show Φ 1 = ∫ g : ι → ℝ, F (GX g) ∂μ₀ by
      rw [show Φ 1 = ∫ p : (ι → ℝ) × (ι → ℝ), F (GX p.1) ∂μ from
          integral_congr_ae (.of_forall fun p ↦ by simp [H, GX]),
        integral_prod_symm _ ((hint_mat AX).comp_fst μ₀)]
      simp [GX, integral_const, probReal_univ],
    ← show Φ 0 = ∫ g' : ι → ℝ, F (GY g') ∂μ₀ by
      rw [show Φ 0 = ∫ p : (ι → ℝ) × (ι → ℝ), F (GY p.2) ∂μ from
          integral_congr_ae (.of_forall fun p ↦ by simp [H, GY]),
        integral_prod _ ((hint_mat AY).comp_snd μ₀)]
      simp [GY, integral_const, probReal_univ]]
  exact hΦ_le

/-- Covariance polarization for centered Gaussian random variables:
`cov[X, X; P] + cov[Y, Y; P] - 2 * cov[X, Y; P] = ∫ ω, (X ω - Y ω) ^ 2 ∂P`. -/
theorem cov_sub_self_eq_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hEX : ∫ ω, X ω ∂P = 0) (hEY : ∫ ω, Y ω ∂P = 0) :
    cov[X, X; P] + cov[Y, Y; P] - 2 * cov[X, Y; P] = ∫ ω, (X ω - Y ω) ^ 2 ∂P := by
  have hXm := hX.memLp_two; have hYm := hY.memLp_two; have hsubm := hXm.sub hYm
  rw [show cov[X, X; P] + cov[Y, Y; P] - 2 * cov[X, Y; P] = cov[X - Y, X - Y; P] by
      rw [covariance_sub_left hXm hYm hsubm, covariance_sub_right hXm hXm hYm,
        covariance_sub_right hYm hXm hYm, covariance_comm Y X]; ring,
    covariance_self hsubm.aemeasurable, variance_eq_sub hsubm,
    show ∫ ω, (X - Y) ω ∂P = 0 by
      change ∫ ω, (X ω - Y ω) ∂P = 0
      rw [integral_sub (hXm.integrable one_le_two) (hYm.integrable one_le_two),
        hEX, hEY, sub_zero]]
  simp

/-- Negative-type condition for the covariance matrix difference `CX - CY` of two centered
Gaussian vectors `X` and `Y` satisfying incremental second-moment dominance
`∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂`. -/
theorem cov_sub_matrix_neg_type {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0)
    {Y : Ω₂ → ι → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hinc : ∀ i j : ι,
      ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂) (i j : ι) :
    let CX : Matrix ι ι ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ X ω u, fun ω ↦ X ω v; P₁]
    let CY : Matrix ι ι ℝ := Matrix.of fun u v ↦ cov[fun ω ↦ Y ω u, fun ω ↦ Y ω v; P₂]
    (CX i i - CY i i) + (CX j j - CY j j) - 2 * (CX i j - CY i j) ≤ 0 := by
  have h1 := cov_sub_self_eq_integral_sub_sq (hX.eval i) (hX.eval j) (hEX i) (hEX j)
  have h2 := cov_sub_self_eq_integral_sub_sq (hY.eval i) (hY.eval j) (hEY i) (hEY j)
  have hle := hinc i j; dsimp only [Matrix.of_apply]; linarith

/-- Change-of-variables identity transferring `∫ ω, F (Z ω) ∂P` to the standard product Gaussian
measure `Measure.pi (fun _ ↦ gaussianReal 0 1)` along a covariance square-root law identity. -/
theorem integral_comp_cov_sqrt_pi {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Z : Ω → ι → ℝ} (hZ : HasGaussianLaw Z P) {A : Matrix ι ι ℝ}
    (hmap : P.map Z = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun g : ι → ℝ ↦ fun i : ι ↦ ∑ k : ι, A i k * g k))
    {F : (ι → ℝ) → ℝ} (hF_cont : Continuous F) :
    ∫ ω, F (Z ω) ∂P = ∫ g : ι → ℝ, F (fun i ↦ ∑ k : ι, A i k * g k)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [← integral_map hZ.aemeasurable hF_cont.aestronglyMeasurable, hmap,
    integral_map (hasGaussianLaw_matMul_pi A).aemeasurable hF_cont.aestronglyMeasurable]

/-- Every continuous function `F : (ι → ℝ) → ℝ` satisfying a linear growth bound
`|F x| ≤ C₀ + C₁ * ∑ i, |x i|` is `P`-integrable when composed with a `HasGaussianLaw`
vector `Z : Ω → ι → ℝ`. -/
theorem integrable_comp_linear_bound {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ι → ℝ} (hZ : HasGaussianLaw Z P) {F : (ι → ℝ) → ℝ}
    (hF_cont : Continuous F) {C₀ C₁ : ℝ} (hF_bnd : ∀ x, |F x| ≤ C₀ + C₁ * ∑ i : ι, |x i|) :
    Integrable (fun ω ↦ F (Z ω)) P :=
  ((integrable_const C₀).add ((integrable_finsetSum Finset.univ fun i _ ↦
      ((hZ.eval i).memLp_two.integrable one_le_two).norm).const_mul C₁)).mono'
    (hF_cont.aestronglyMeasurable.comp_aemeasurable hZ.aemeasurable)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bnd _)

/-- **Sandwich approximation principle**: if `f₁, f₂` are integrable and for every `β > 0` there
exist integrable `F₁, F₂` satisfying `f₁ ≤ F₁`, `F₂ ≤ f₂ + β⁻¹ * C` (`C ≥ 0`), and
`∫ F₁ ∂P₁ ≤ ∫ F₂ ∂P₂`, then `∫ f₁ ∂P₁ ≤ ∫ f₂ ∂P₂`. -/
theorem integral_le_of_sand_approx {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ} (hf₁ : Integrable f₁ P₁) (hf₂ : Integrable f₂ P₂)
    {C : ℝ} (hC : 0 ≤ C)
    (happrox : ∀ β : ℝ, 0 < β → ∃ (F₁ : Ω₁ → ℝ) (F₂ : Ω₂ → ℝ),
      Integrable F₁ P₁ ∧ Integrable F₂ P₂ ∧ (∀ ω, f₁ ω ≤ F₁ ω) ∧
      (∀ ω, F₂ ω ≤ f₂ ω + β⁻¹ * C) ∧ ∫ ω, F₁ ω ∂P₁ ≤ ∫ ω, F₂ ω ∂P₂) :
    ∫ ω, f₁ ω ∂P₁ ≤ ∫ ω, f₂ ω ∂P₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let β : ℝ := (C + 1) / ε
  obtain ⟨F₁, F₂, hF₁, hF₂, hs1, hs2, hcomp⟩ := happrox β (by positivity)
  have h1 : ∫ ω, f₁ ω ∂P₁ ≤ ∫ ω, F₁ ω ∂P₁ := integral_mono hf₁ hF₁ hs1
  have h2 : ∫ ω, F₂ ω ∂P₂ ≤ (∫ ω, f₂ ω ∂P₂) + β⁻¹ * C := by
    rw [← show ∫ ω, (f₂ ω + β⁻¹ * C) ∂P₂ = (∫ ω, f₂ ω ∂P₂) + β⁻¹ * C by
      rw [integral_add hf₂ (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact integral_mono hF₂ (hf₂.add (integrable_const _)) hs2
  rw [show β⁻¹ * C = ε * (C / (C + 1)) by
      dsimp only [β]; field_simp [hε.ne', (add_pos_of_nonneg_of_pos hC zero_lt_one).ne']] at *
  have herr : ε * (C / (C + 1)) ≤ ε :=
    mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith

end GuerraInterpolation

/-! ### Compact Second-Countable Dense Exhaustion -/

section DenseExhaustion

/-- Every continuous real-valued function on a nonempty compact space `T` attains its supremum
`⨆ t : T, f t` at some point `t₀ : T`. -/
theorem continuous_exists_eq_ciSup {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] {f : T → ℝ} (hf : Continuous f) :
    ∃ t₀ : T, (⨆ t : T, f t) = f t₀ ∧ ∀ t : T, f t ≤ f t₀ := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hmax : ∀ t : T, f t ≤ f t₀ := fun t ↦ ht₀ (Set.mem_univ t)
  exact ⟨t₀, le_antisymm (ciSup_le hmax)
    (le_ciSup ((Set.image_univ (f := f)) ▸
      isCompact_univ.bddAbove_image hf.continuousOn) t₀), hmax⟩

/-- Every nonempty compact second-countable space `T` admits an increasing exhaustion
`S : ℕ → Finset T` of nonempty finite sets such that `⨆ i : S n, f i → ⨆ t : T, f t` for
every continuous `f : T → ℝ`. -/
theorem exists_dense_finset_exhaustion (T : Type*)
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T] :
    ∃ S : ℕ → Finset T, (∀ n, (S n).Nonempty) ∧ (∀ m n, m ≤ n → S m ⊆ S n) ∧
      ∀ f : T → ℝ, Continuous f →
        Tendsto (fun n : ℕ ↦ ⨆ i : S n, f i) atTop (𝓝 (⨆ t : T, f t)) := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hD_cnt; have : Nonempty D := hD_dense.nonempty.to_subtype
  obtain ⟨seq, hseq_range⟩ := exists_surjective_nat D
  let S : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ (seq k : T))
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ ⟨(seq 0 : T),
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have (n : ℕ) : Nonempty (S n) := (hS_ne n).to_subtype
  refine ⟨S, hS_ne,
    fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)), ?_⟩
  intro f hf; obtain ⟨t₀, hsup_eq, hmax_all⟩ := continuous_exists_eq_ciSup hf
  rw [hsup_eq]; let u : ℕ → ℝ := fun n ↦ ⨆ i : S n, f i
  have hu_mono : Monotone u := fun m n hmn ↦ ciSup_le fun i ↦
    le_ciSup (Finite.bddAbove_range fun j : S n ↦ f j)
      ⟨i.1, Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)) i.2⟩
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨f t₀, by rintro _ ⟨n, rfl⟩; exact ciSup_le fun i ↦ hmax_all i.1⟩
  have htend := tendsto_atTop_ciSup hu_mono hu_bdd
  suffices hsup_u : (⨆ n : ℕ, u n) = f t₀ by rwa [hsup_u] at htend
  refine le_antisymm (ciSup_le fun n ↦ ciSup_le fun i ↦ hmax_all i.1)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨x, hxU, hxD⟩ := hD_dense.inter_open_nonempty _
    (isOpen_lt (continuous_const (y := f t₀ - ε)) hf) ⟨t₀, by simp [hε]⟩
  obtain ⟨k, hk_eq⟩ := hseq_range ⟨x, hxD⟩
  have hle_uk : f (seq k : T) ≤ u k :=
    le_ciSup (Finite.bddAbove_range fun i : S k ↦ f i) ⟨(seq k : T),
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
  have huk_le : u k ≤ ⨆ n : ℕ, u n := le_ciSup hu_bdd k
  have hlt : f t₀ - ε < f (seq k : T) := (congr_arg Subtype.val hk_eq : (seq k : T) = x) ▸ hxU
  linarith

/-- Convergence of expectations of finite-subgrid suprema `∫ ω, ⨆ i : S n, (Z i ω + m i)` to
`∫ ω, ⨆ t : T, (Z t ω + m t)` for an almost-surely continuous Gaussian process `Z` with
integrable absolute supremum and bounded continuous drift `m`. -/
theorem tendsto_integral_ciSup_exhaustion {T Ω' : Type*}
    [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : ℕ → Finset T} (hS_ne : ∀ n, (S n).Nonempty)
    (hS_tend : ∀ f : T → ℝ, Continuous f →
      Tendsto (fun n : ℕ ↦ ⨆ i : S n, f i) atTop (𝓝 (⨆ t : T, f t)))
    {m : T → ℝ} (hm : Continuous m) {M_m : ℝ} (hm_bnd : ∀ t : T, |m t| ≤ M_m)
    {Z : T → Ω' → ℝ} (hZ : IsGaussianProcess Z P')
    (hZ_cont : ∀ᵐ ω ∂P', Continuous fun t ↦ Z t ω)
    (hZ_int : Integrable (fun ω ↦ ⨆ t : T, |Z t ω|) P') :
    Tendsto (fun n : ℕ ↦ ∫ ω, (⨆ i : S n, (Z i ω + m i)) ∂P') atTop
      (𝓝 (∫ ω, (⨆ t : T, (Z t ω + m t)) ∂P')) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (⨆ t : T, |Z t ω|) + M_m)
    (fun n ↦ by
      have : Nonempty (S n) := (hS_ne n).to_subtype
      have hcont : Continuous (fun v : S n → ℝ ↦ ⨆ i : S n, (v i + m i.1)) := by
        rw [show (fun v : S n → ℝ ↦ ⨆ i : S n, (v i + m i.1)) =
            fun v ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : S n ↦ v i + m i.1) from
          funext fun v ↦ ciSup_eq_sup'_univ _]
        exact continuous_finset_sup' Finset.univ_nonempty
          fun i _ ↦ (continuous_apply i).add continuous_const
      exact hcont.aestronglyMeasurable.comp_aemeasurable
        (hZ.hasGaussianLaw (S n)).aemeasurable)
    (hZ_int.add (integrable_const M_m)) (fun n ↦ ?_)
    (hZ_cont.mono fun ω hω ↦ hS_tend (fun t ↦ Z t ω + m t) (hω.add hm))
  filter_upwards [hZ_cont] with ω hω
  have : Nonempty (S n) := (hS_ne n).to_subtype
  have hbdd : BddAbove (Set.range fun t : T ↦ |Z t ω|) :=
    (Set.image_univ (f := fun t : T ↦ |Z t ω|)) ▸
      isCompact_univ.bddAbove_image hω.abs.continuousOn
  rw [Real.norm_eq_abs, ciSup_eq_sup'_univ]
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : S n ↦ Z i ω + m i)
  rw [hi₀]; exact (abs_add_le _ _).trans (add_le_add (le_ciSup hbdd i₀.1) (hm_bnd i₀.1))

end DenseExhaustion

end ProbabilityTheory
