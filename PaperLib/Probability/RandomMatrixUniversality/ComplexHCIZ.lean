module

public import PaperLib.Probability.RandomMatrixUniversality.HCIZ
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Complex-Coupling Harish-Chandra--Itzykson--Zuber (HCIZ) Orbital Integral Formula

Extension of `PaperLib.Probability.RandomMatrixUniversality.HCIZ` from real coupling to
arbitrary complex coupling `α : ℂ` via entire holomorphic continuation in `α` and density of
distinct-entry spectra.

## Main declarations

* `ProbabilityTheory.complexHCIZIntegral`, `complexHCIZIntegral_def`: complex-coupling `U(N)`
  HCIZ orbital integral `∫ U ∈ U(N), exp (α * Tr (U * diag(a) * Uᴴ * diag(b))) dU` against
  `TauCeti.haarProb`.
* `ProbabilityTheory.complexHCIZIntegral_comm`, `complexHCIZIntegral_comp_perm_left`,
  `complexHCIZIntegral_comp_perm_right`, `complexHCIZIntegral_zero_param`,
  `complexHCIZIntegral_zero_left`, `complexHCIZIntegral_zero_right`,
  `complexHCIZIntegral_fin_zero`, `complexHCIZIntegral_fin_one`,
  `complexHCIZIntegral_ofReal_eq_hcizIntegral`, `complexHCIZIntegral_one`: basic symmetries,
  degenerate cases, and agreement with `hcizIntegral` for real coupling.
* `ProbabilityTheory.differentiable_complexHCIZIntegral`,
  `ProbabilityTheory.continuous_complexHCIZIntegral_joint`,
  `ProbabilityTheory.continuous_complexHCIZIntegral`: global holomorphicity in `α : ℂ` and joint
  continuity in `(α, a, b)`.
* `ProbabilityTheory.complexHCIZIntegral_mul_vandermondeProd`,
  `ProbabilityTheory.complexHCIZIntegral_mul_det_vandermonde`: cleared-denominator HCIZ identity
  valid unconditionally for all `N : ℕ`, all `α : ℂ`, and all `a b : Fin N → ℝ`.
* `ProbabilityTheory.complexHCIZIntegral_eq_det_div_vandermonde`,
  `ProbabilityTheory.complexHCIZIntegral_eq_det_div_det_vandermonde`,
  `ProbabilityTheory.complexHCIZIntegral_eq_sum_perm`,
  `ProbabilityTheory.integral_complex_exp_smul_trace_unitaryGroup_of_isHermitian`,
  `ProbabilityTheory.complexHCIZIntegral_I`, `ProbabilityTheory.complexHCIZIntegral_neg`:
  divided `U(N)` HCIZ formulas for nonzero `α : ℂ` and distinct spectra, Hermitian-matrix lift, and
  purely imaginary (`α = I`) and negative (`α = -N`) specializations.
* `ProbabilityTheory.complexHCIZIntegral_fin_two`,
  `ProbabilityTheory.complexHCIZIntegral_fin_two_I_symm`,
  `ProbabilityTheory.complexHCIZIntegral_eq_det_div_vandermonde_ne_of_zero_param`,
  `ProbabilityTheory.complexHCIZIntegral_eq_det_div_vandermonde_ne_of_not_injective_left`:
  explicit `N = 2` evaluations and sharpness counterexamples at `α = 0` and repeated spectra.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Definition, symmetries, degenerate cases, and real-coupling bridge -/

private abbrev diagℂ {N : ℕ} (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ (a i : ℂ)

private abbrev UMat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

private abbrev UGroup (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

/-- The **complex-coupling Harish-Chandra--Itzykson--Zuber (HCIZ) orbital integral** over `U(N)`
for coupling `α : ℂ` and real diagonal spectra `a, b : Fin N → ℝ`:
`∫ U ∈ U(N), exp (α * Tr (U * diag(a) * Uᴴ * diag(b))) dU`. -/
def complexHCIZIntegral {N : ℕ} (α : ℂ) (a b : Fin N → ℝ) : ℂ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℂ, Complex.exp (α *
    ((U : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal fun i ↦ (a i : ℂ)) *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Matrix.diagonal fun i ↦ (b i : ℂ))).trace)
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)

/-- Definitional expansion of `ProbabilityTheory.complexHCIZIntegral`. -/
theorem complexHCIZIntegral_def {N : ℕ} (α : ℂ) (a b : Fin N → ℝ) :
    complexHCIZIntegral α a b =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ, Complex.exp (α *
        ((U : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Matrix.diagonal fun i ↦ (b i : ℂ))).trace)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) := (rfl)

private def permUnitary {N : ℕ} (σ : Equiv.Perm (Fin N)) : UGroup N :=
  ⟨Matrix.of fun i j ↦ if j = σ i then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm a) (fun i _ hi ↦ by
      simp [show a ≠ σ i from fun h ↦ hi (σ.symm_apply_eq.mpr h).symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [eq_comm]⟩

private lemma permUnitary_conj_diagonal {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    (permUnitary σ : UMat N) * Matrix.diagonal x * (permUnitary σ : UMat N)ᴴ =
      Matrix.diagonal (x ∘ σ) := by
  ext a b; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow (k : Fin N) : ((permUnitary σ : UMat N) * Matrix.diagonal x) a k =
      if k = σ a then x (σ a) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp only [permUnitary, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
    split_ifs with h <;> simp [h]
  simp_rw [hrow, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (σ a) (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [permUnitary, σ.injective.eq_iff]

/-- Symmetry of the complex-coupling HCIZ orbital integral:
`complexHCIZIntegral α a b = complexHCIZIntegral α b a`. -/
theorem complexHCIZIntegral_comm {N : ℕ} (α : ℂ) (a b : Fin N → ℝ) :
    complexHCIZIntegral α a b = complexHCIZIntegral α b a := by
  rw [complexHCIZIntegral_def, complexHCIZIntegral_def,
    ← integral_inv_eq_self (μ := TauCeti.haarProb (UGroup N))]
  refine integral_congr_ae (ae_of_all _ fun U ↦ congrArg (fun z : ℂ ↦ Complex.exp (α * z)) ?_)
  change (((U : UMat N)ᴴ * diagℂ a * (U : UMat N)ᴴᴴ * diagℂ b).trace) = _
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (diagℂ a)]; simp only [Matrix.mul_assoc]

/-- Left permutation invariance of `complexHCIZIntegral`. -/
theorem complexHCIZIntegral_comp_perm_left {N : ℕ} (α : ℂ) (σ : Equiv.Perm (Fin N))
    (a b : Fin N → ℝ) : complexHCIZIntegral α (a ∘ σ) b = complexHCIZIntegral α a b := by
  rw [complexHCIZIntegral_def, complexHCIZIntegral_def]
  let f : UGroup N → ℂ := fun U ↦ Complex.exp (α * ((U : UMat N) * diagℂ a * (U : UMat N)ᴴ *
    diagℂ b).trace)
  rw [show (fun U : UGroup N ↦ Complex.exp (α * ((U : UMat N) * diagℂ (a ∘ σ) * (U : UMat N)ᴴ *
        diagℂ b).trace)) = fun U ↦ f (U * permUnitary σ) from funext fun U ↦ by
      dsimp only [f, diagℂ]
      rw [show (fun i ↦ ((a ∘ σ) i : ℂ)) = (fun i ↦ (a i : ℂ)) ∘ σ from rfl,
        ← permUnitary_conj_diagonal σ fun i ↦ (a i : ℂ)]
      simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact integral_mul_right_eq_self f (permUnitary σ)

/-- Right permutation invariance of `complexHCIZIntegral`. -/
theorem complexHCIZIntegral_comp_perm_right {N : ℕ} (α : ℂ) (σ : Equiv.Perm (Fin N))
    (a b : Fin N → ℝ) : complexHCIZIntegral α a (b ∘ σ) = complexHCIZIntegral α a b := by
  rw [complexHCIZIntegral_comm, complexHCIZIntegral_comp_perm_left, complexHCIZIntegral_comm]

/-- Evaluating `complexHCIZIntegral` at coupling `α = 0` gives `1`. -/
@[simp] theorem complexHCIZIntegral_zero_param {N : ℕ} (a b : Fin N → ℝ) :
    complexHCIZIntegral 0 a b = 1 := by simp [complexHCIZIntegral_def]

/-- Evaluating `complexHCIZIntegral` at `a = 0` gives `1`. -/
@[simp] theorem complexHCIZIntegral_zero_left {N : ℕ} (α : ℂ) (b : Fin N → ℝ) :
    complexHCIZIntegral α 0 b = 1 := by simp [complexHCIZIntegral_def]

/-- Evaluating `complexHCIZIntegral` at `b = 0` gives `1`. -/
@[simp] theorem complexHCIZIntegral_zero_right {N : ℕ} (α : ℂ) (a : Fin N → ℝ) :
    complexHCIZIntegral α a 0 = 1 := by simp [complexHCIZIntegral_def]

/-- Base case `N = 0`: the `U(0)` complex-coupling HCIZ orbital integral equals `1`. -/
@[simp] theorem complexHCIZIntegral_fin_zero (α : ℂ) (a b : Fin 0 → ℝ) :
    complexHCIZIntegral α a b = 1 := by simp [complexHCIZIntegral_def, Matrix.trace]

/-- Base case `N = 1`: the `U(1)` complex-coupling HCIZ orbital integral equals
`exp (α * a 0 * b 0)`. -/
@[simp] theorem complexHCIZIntegral_fin_one (α : ℂ) (a b : Fin 1 → ℝ) :
    complexHCIZIntegral α a b = Complex.exp (α * (a 0 : ℂ) * (b 0 : ℂ)) := by
  rw [complexHCIZIntegral_def]
  simp_rw [show ∀ U : UGroup 1, Complex.exp (α * ((U : UMat 1) * diagℂ a * (U : UMat 1)ᴴ *
      diagℂ b).trace) = Complex.exp (α * (a 0 : ℂ) * (b 0 : ℂ)) from fun U ↦ by
    have hu0 : (U : UMat 1) 0 0 * star ((U : UMat 1) 0 0) = 1 := by
      have hUu : (U : UMat 1) * (U : UMat 1)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUu 0) 0
    congr 1; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply, diagℂ,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, ↓reduceIte]
    rw [show (U : UMat 1) 0 0 * (a 0 : ℂ) * star ((U : UMat 1) 0 0) * (b 0 : ℂ) =
      ((U : UMat 1) 0 0 * star ((U : UMat 1) 0 0)) * ((a 0 : ℂ) * (b 0 : ℂ)) by ring,
      hu0, one_mul, mul_assoc]]; simp

/-- For real coupling `t : ℝ`, `complexHCIZIntegral (t : ℂ) a b` equals the real HCIZ integral
`(hcizIntegral (t • a) b : ℂ)`. -/
theorem complexHCIZIntegral_ofReal_eq_hcizIntegral {N : ℕ} (t : ℝ) (a b : Fin N → ℝ) :
    complexHCIZIntegral (t : ℂ) a b = (hcizIntegral (t • a) b : ℂ) := by
  rw [complexHCIZIntegral_def, hcizIntegral_def]
  have heq : (fun U : UGroup N ↦ Complex.exp ((t : ℂ) *
      ((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace)) =
      fun U : UGroup N ↦
        (Real.exp (((U : UMat N) * diagℂ (t • a) * (U : UMat N)ᴴ * diagℂ b).trace.re) : ℂ) := by
    ext U; rw [Complex.ofReal_exp]; congr 1
    have htr := ofReal_trace_hermitian_mul_re
      (isHermitian_conj_unitary (U : UMat N) (isHermitian_diag_ofReal a))
      (isHermitian_diag_ofReal b)
    rw [show diagℂ (t • a) = (t : ℂ) • diagℂ a by
        ext i j; simp [diagℂ, Matrix.diagonal_apply],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.ofReal_mul, htr]
  have hint : Integrable (fun U : UGroup N ↦
      Real.exp (((U : UMat N) * diagℂ (t • a) * (U : UMat N)ᴴ * diagℂ b).trace.re))
      (TauCeti.haarProb (UGroup N)) :=
    (Real.continuous_exp.comp (Complex.continuous_re.comp (Continuous.matrix_trace
      (((continuous_subtype_val.mul continuous_const).mul
        continuous_subtype_val.matrix_conjTranspose).mul continuous_const))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [heq]; simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint

/-- At unit coupling `α = 1`, `complexHCIZIntegral 1 a b` reduces to `(hcizIntegral a b : ℂ)`. -/
theorem complexHCIZIntegral_one {N : ℕ} (a b : Fin N → ℝ) :
    complexHCIZIntegral 1 a b = (hcizIntegral a b : ℂ) := by
  simpa using complexHCIZIntegral_ofReal_eq_hcizIntegral 1 a b

/-! ### Section 2: Global holomorphicity in `α` and joint continuity -/

private lemma continuous_complexHCIZIntegrand_joint (N : ℕ) :
    Continuous (fun p : UGroup N × ℂ × (Fin N → ℝ) × (Fin N → ℝ) ↦
      Complex.exp (p.2.1 * ((p.1 : UMat N) * diagℂ p.2.2.1 * (p.1 : UMat N)ᴴ *
        diagℂ p.2.2.2).trace)) :=
  Complex.continuous_exp.comp ((continuous_fst.comp continuous_snd).mul (Continuous.matrix_trace
    ((((continuous_subtype_val.comp continuous_fst).mul (Continuous.matrix_diagonal
        (continuous_pi fun i ↦ Complex.continuous_ofReal.comp ((continuous_apply i).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))))).mul
      (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose).mul
      (Continuous.matrix_diagonal (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))

private lemma continuous_complexHCIZIntegrand {N : ℕ} (α : ℂ) (a b : Fin N → ℝ) :
    Continuous (fun U : UGroup N ↦
      Complex.exp (α * ((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace)) :=
  (continuous_complexHCIZIntegrand_joint N).comp
    (continuous_id.prodMk (continuous_const (y := (α, a, b))))

/-- Global holomorphicity in the coupling parameter: for all `N : ℕ` and `a, b : Fin N → ℝ`,
`α ↦ complexHCIZIntegral α a b` is complex-differentiable on all of `ℂ`. -/
theorem differentiable_complexHCIZIntegral (N : ℕ) (a b : Fin N → ℝ) :
    Differentiable ℂ (fun α : ℂ ↦ complexHCIZIntegral α a b) := by
  intro α₀
  let T : UGroup N → ℂ := fun U ↦ ((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace
  have hT_cont : Continuous T := Continuous.matrix_trace
    (((continuous_subtype_val.mul continuous_const).mul
      continuous_subtype_val.matrix_conjTranspose).mul continuous_const)
  let F : ℂ → UGroup N → ℂ := fun α U ↦ Complex.exp (α * T U)
  let F' : ℂ → UGroup N → ℂ →L[ℂ] ℂ := fun α U ↦
    ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (α * T U) * T U)
  have hderiv_cont : Continuous (fun p : UGroup N × ℂ ↦ Complex.exp (p.2 * T p.1) * T p.1) :=
    (Complex.continuous_exp.comp (continuous_snd.mul (hT_cont.comp continuous_fst))).mul
      (hT_cont.comp continuous_fst)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall α₀ 1)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  have hF'_eq : F' α₀ = fun U ↦ (Complex.exp (α₀ * T U) * T U) • (1 : ℂ →L[ℂ] ℂ) :=
    funext fun U ↦ ContinuousLinearMap.ext fun x ↦ by simp [F', mul_comm]
  have hF'_cont : Continuous (F' α₀) := by
    rw [hF'_eq]
    exact ((Complex.continuous_exp.comp (continuous_const.mul hT_cont)).mul hT_cont).smul
      continuous_const
  have hhas : HasFDerivAt (fun α ↦ ∫ U, F α U ∂TauCeti.haarProb (UGroup N))
      (∫ U, F' α₀ U ∂TauCeti.haarProb (UGroup N)) α₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds α₀ zero_lt_one)
      (Filter.Eventually.of_forall fun α ↦
        (continuous_complexHCIZIntegrand α a b).aestronglyMeasurable)
      ((continuous_complexHCIZIntegrand α₀ a b).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun U α hα ↦ by
        simp only [F', ContinuousLinearMap.norm_toSpanSingleton]
        exact hC (U, α) ⟨Set.mem_univ U, Metric.ball_subset_closedBall hα⟩)
      (integrable_const C)
      (ae_of_all _ fun U α _ ↦
        (((hasDerivAt_id α).mul_const (T U)).cexp.congr_deriv (by simp)).hasFDerivAt)
  exact hhas.differentiableAt

/-- Joint continuity of `(α, a, b) ↦ complexHCIZIntegral α a b` on
`ℂ × (Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem continuous_complexHCIZIntegral_joint (N : ℕ) :
    Continuous
      (fun p : ℂ × (Fin N → ℝ) × (Fin N → ℝ) ↦ complexHCIZIntegral p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall p₀ 1)).exists_bound_of_continuousOn
    (continuous_complexHCIZIntegrand_joint N).continuousOn
  refine continuousAt_of_dominated (bound := fun _ : UGroup N ↦ C)
    (Filter.Eventually.of_forall fun p ↦
      (continuous_complexHCIZIntegrand p.1 p.2.1 p.2.2).aestronglyMeasurable)
    ?_ (integrable_const C) (ae_of_all _ fun U ↦ ((continuous_complexHCIZIntegrand_joint N).comp
      ((continuous_const (y := U)).prodMk continuous_id)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds p₀ zero_lt_one] with p hp
  exact ae_of_all _ fun U ↦ hC (U, p) ⟨Set.mem_univ U, hp⟩

/-- Joint spectral continuity of `complexHCIZIntegral` on `(Fin N → ℝ) × (Fin N → ℝ)` for fixed
coupling `α : ℂ`. -/
theorem continuous_complexHCIZIntegral (N : ℕ) (α : ℂ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ complexHCIZIntegral α p.1 p.2) :=
  (continuous_complexHCIZIntegral_joint N).comp (continuous_const.prodMk continuous_id)

/-! ### Section 3: Cleared-denominator identity via analytic continuation and density -/

private lemma tmVdmProd_eq_vandermondeProd {N : ℕ} (x : Fin N → ℝ) :
    tmVdmProd x = vandermondeProd x := by
  rw [vandermondeProd_eq_prod_Ioi, vandermondeProd_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp]

private lemma dense_injective (N : ℕ) : Dense {x : Fin N → ℝ | Function.Injective x} := by
  rw [Metric.dense_iff]; intro x ε hε
  let bad : Set ℝ := ⋃ p ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2),
    {(x p.2 - x p.1) / ((p.1 : ℝ) - (p.2 : ℝ))}
  have hbad_fin : bad.Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ ↦ Set.finite_singleton _
  obtain ⟨r, hr_ioo, hr_nbad⟩ :=
    (Set.Infinite.sdiff (Set.Ioo_infinite (by positivity : (0 : ℝ) < ε / ((N : ℝ) + 1)))
      hbad_fin).nonempty
  refine ⟨fun i ↦ x i + r * (i : ℝ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i; simp only [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos hr_ioo.1, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ))]
    have hi : (i : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt i.2
    have h1 : r * (i : ℝ) ≤ (ε / ((N : ℝ) + 1)) * (i : ℝ) :=
      mul_le_mul_of_nonneg_right hr_ioo.2.le (Nat.cast_nonneg _)
    have h2 : (ε / ((N : ℝ) + 1)) * (i : ℝ) < (ε / ((N : ℝ) + 1)) * ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hi (by positivity)
    have h3 : (ε / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  · intro i j hij; by_contra hne
    apply hr_nbad
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩) ?_
    simp only [Set.mem_singleton_iff]
    have hdiff : ((i : ℝ) - (j : ℝ)) ≠ 0 := fun h ↦
      hne (Fin.ext (by exact_mod_cast sub_eq_zero.mp h))
    rw [eq_div_iff hdiff]; linarith

private lemma complexHCIZIntegral_mul_vandermondeProd_of_injective {N : ℕ} (α : ℂ)
    {a b : Fin N → ℝ} (ha : Function.Injective a) (hb : Function.Injective b) :
    α ^ (N * (N - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ) *
        complexHCIZIntegral α a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det := by
  let L : ℂ → ℂ := fun z ↦
    z ^ (N * (N - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ) *
      complexHCIZIntegral z a b
  let R : ℂ → ℂ := fun z ↦
    (∏ k : Fin N, (k.val.factorial : ℂ)) *
      (Matrix.of fun i j : Fin N ↦ Complex.exp (z * (a i : ℂ) * (b j : ℂ))).det
  have hL_diff : Differentiable ℂ L :=
    (((differentiable_id.pow _).mul_const _).mul_const _).mul
      (differentiable_complexHCIZIntegral N a b)
  have hR_diff : Differentiable ℂ R := by
    have hdet_eq : (fun z : ℂ ↦
        (Matrix.of fun i j : Fin N ↦ Complex.exp (z * (a i : ℂ) * (b j : ℂ))).det) =
        fun z : ℂ ↦ ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin N, Complex.exp (z * (a (σ i) : ℂ) * (b i : ℂ)) := by
      ext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Units.smul_def]
    have hdet : Differentiable ℂ (fun z : ℂ ↦
        (Matrix.of fun i j : Fin N ↦ Complex.exp (z * (a i : ℂ) * (b j : ℂ))).det) := by
      rw [hdet_eq]
      refine Differentiable.fun_sum fun σ _ ↦
        (Differentiable.fun_finsetProd fun i _ ↦ ?_).const_mul _
      exact ((differentiable_id.mul_const _).mul_const _).cexp
    exact hdet.const_mul _
  have hL_an : AnalyticOnNhd ℂ L Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hL_diff.differentiableOn
  have hR_an : AnalyticOnNhd ℂ R Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hR_diff.differentiableOn
  have hreal : ∀ t : ℝ, 0 < t → L (t : ℂ) = R (t : ℂ) := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.ne'
    have hva : vandermondeProd a ≠ 0 :=
      tmVdmProd_eq_vandermondeProd a ▸ vandermondeProd_ne_zero_iff.mpr ha
    have hvb : vandermondeProd b ≠ 0 :=
      tmVdmProd_eq_vandermondeProd b ▸ vandermondeProd_ne_zero_iff.mpr hb
    have hformula := integral_exp_smul_trace_unitaryGroup ha hb ht0
    have hlhs : hcizIntegral (t • a) b = ∫ U : UGroup N,
        Real.exp (t * (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace.re))
        ∂TauCeti.haarProb (UGroup N) := by
      rw [hcizIntegral_def]; refine integral_congr_ae (ae_of_all _ fun U ↦ ?_); dsimp only
      rw [show (Matrix.diagonal fun i ↦ ((t • a) i : ℂ)) = (t : ℂ) • diagℂ a by
          ext i j; simp [diagℂ, Matrix.diagonal_apply],
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
    rw [← hlhs] at hformula
    have hclr : t ^ (N * (N - 1) / 2) * vandermondeProd a * vandermondeProd b *
        hcizIntegral (t • a) b =
        (∏ k : Fin N, (k.val.factorial : ℝ)) *
          (Matrix.of fun i j : Fin N ↦ Real.exp (t * a i * b j)).det := by
      rw [← Nat.choose_two_right N, hformula]
      field_simp [ht0, hva, hvb]
    have hclrC := congrArg ((↑) : ℝ → ℂ) hclr
    push_cast at hclrC
    have hdetC : (((Matrix.of fun i j : Fin N ↦ Real.exp (t * a i * b j)).det : ℝ) : ℂ) =
        (Matrix.of fun i j : Fin N ↦ Complex.exp ((t : ℂ) * (a i : ℂ) * (b j : ℂ))).det := by
      rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
      congr 1; ext i j
      simp [Complex.ofReal_exp]
    dsimp only [L, R]
    rw [complexHCIZIntegral_ofReal_eq_hcizIntegral, hclrC, hdetC]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), L z = R z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨((δ / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, hreal (δ / 2) (half_pos hδ)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
      linarith
    · simpa using (half_pos hδ).ne'
  exact congr_fun (AnalyticOnNhd.eq_of_frequently_eq hL_an hR_an hfreq) α

/-- Product of two `vandermondeProd` factors coerced to `ℂ` equals the product of the two Mathlib
complex Vandermonde determinants. -/
theorem vandermondeProd_mul_vandermondeProd_ofReal_eq_det_vandermonde {N : ℕ}
    (a b : Fin N → ℝ) :
    (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ) =
      (Matrix.vandermonde fun i ↦ (a i : ℂ)).det *
        (Matrix.vandermonde fun j ↦ (b j : ℂ)).det := by
  have hR := congrArg ((↑) : ℝ → ℂ) (vandermondeProd_mul_vandermondeProd_eq_det_vandermonde a b)
  push_cast at hR
  have hdet (c : Fin N → ℝ) :
      ((Matrix.vandermonde c).det : ℂ) = (Matrix.vandermonde fun i ↦ (c i : ℂ)).det := by
    rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
    congr 1; ext i j; simp [Matrix.vandermonde_apply]
  rw [hR, hdet a, hdet b]

/-- **Unconditional cleared-denominator complex-coupling HCIZ identity**: for every `N : ℕ`,
every `α : ℂ`, and all real spectra `a, b : Fin N → ℝ`,
`α^{N(N-1)/2} Δ(a) Δ(b) I(α; a, b) = (∏_{k < N} k!) det(e^{α a_i b_j})`. -/
theorem complexHCIZIntegral_mul_vandermondeProd {N : ℕ} (α : ℂ) (a b : Fin N → ℝ) :
    α ^ (N * (N - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ) *
        complexHCIZIntegral α a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det := by
  have hcontL : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      α ^ (N * (N - 1) / 2) * (vandermondeProd p.1 : ℂ) * (vandermondeProd p.2 : ℂ) *
        complexHCIZIntegral α p.1 p.2) :=
    (((continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_vandermondeProd N).comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp ((continuous_vandermondeProd N).comp continuous_snd))).mul
      (continuous_complexHCIZIntegral N α))
  have hcontR : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α * (p.1 i : ℂ) * (p.2 j : ℂ))).det) :=
    continuous_const.mul (Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_apply i).comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)))))
  exact congr_fun (Continuous.ext_on ((dense_injective N).prod (dense_injective N)) hcontL hcontR
    fun p hp ↦ complexHCIZIntegral_mul_vandermondeProd_of_injective α hp.1 hp.2) (a, b)

/-- **Unconditional cleared-denominator complex-coupling HCIZ identity** expressed directly with
Mathlib's `Matrix.vandermonde` determinant. -/
theorem complexHCIZIntegral_mul_det_vandermonde {N : ℕ} (α : ℂ) (a b : Fin N → ℝ) :
    α ^ (N * (N - 1) / 2) * (Matrix.vandermonde fun i ↦ (a i : ℂ)).det *
        (Matrix.vandermonde fun j ↦ (b j : ℂ)).det * complexHCIZIntegral α a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det := by
  have h := complexHCIZIntegral_mul_vandermondeProd α a b
  rw [mul_assoc (α ^ _), vandermondeProd_mul_vandermondeProd_ofReal_eq_det_vandermonde,
    ← mul_assoc] at h
  exact h

/-! ### Section 4: Divided HCIZ formula, Hermitian-matrix lift, and specializations -/

/-- **Complex-coupling Harish-Chandra--Itzykson--Zuber (HCIZ) orbital integral formula** over
`U(N)`: for all `N : ℕ`, nonzero coupling `α : ℂ`, and injective real spectra `a, b : Fin N → ℝ`,
`complexHCIZIntegral α a b` equals
`(∏_{k < N} k!) · det(e^{α a_i b_j}) / (α^{N(N-1)/2} Δ(a) Δ(b))`. -/
theorem complexHCIZIntegral_eq_det_div_vandermonde {N : ℕ} {α : ℂ} {a b : Fin N → ℝ}
    (hα : α ≠ 0) (ha : Function.Injective a) (hb : Function.Injective b) :
    complexHCIZIntegral α a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det /
        (α ^ (N * (N - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ)) := by
  have hden : α ^ (N * (N - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα)
      (Complex.ofReal_ne_zero.mpr (tmVdmProd_eq_vandermondeProd a ▸
        vandermondeProd_ne_zero_iff.mpr ha)))
      (Complex.ofReal_ne_zero.mpr (tmVdmProd_eq_vandermondeProd b ▸
        vandermondeProd_ne_zero_iff.mpr hb))
  refine (eq_div_iff hden).mpr ?_
  rw [mul_comm]
  exact complexHCIZIntegral_mul_vandermondeProd α a b

/-- **Complex-coupling HCIZ integral formula** stated directly with Mathlib's Vandermonde
determinant. -/
theorem complexHCIZIntegral_eq_det_div_det_vandermonde {N : ℕ} {α : ℂ} {a b : Fin N → ℝ}
    (hα : α ≠ 0) (ha : Function.Injective a) (hb : Function.Injective b) :
    complexHCIZIntegral α a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det /
        (α ^ (N * (N - 1) / 2) * (Matrix.vandermonde fun i ↦ (a i : ℂ)).det *
          (Matrix.vandermonde fun j ↦ (b j : ℂ)).det) := by
  rw [complexHCIZIntegral_eq_det_div_vandermonde hα ha hb, mul_assoc (α ^ _),
    vandermondeProd_mul_vandermondeProd_ofReal_eq_det_vandermonde, ← mul_assoc]

/-- **Complex-coupling HCIZ integral formula** in Weyl-group signed-sum form over
`Equiv.Perm (Fin N)`. -/
theorem complexHCIZIntegral_eq_sum_perm {N : ℕ} {α : ℂ} {a b : Fin N → ℝ}
    (hα : α ≠ 0) (ha : Function.Injective a) (hb : Function.Injective b) :
    complexHCIZIntegral α a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℂ) * Complex.exp (∑ i : Fin N, α * (a (σ i) : ℂ) * (b i : ℂ))) /
        (α ^ (N * (N - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ)) := by
  rw [complexHCIZIntegral_eq_det_div_vandermonde hα ha hb]; congr 2; rw [Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, ← Complex.exp_sum]

private lemma exists_unitary_conj_diagonal_eigenvalues₀ {N : ℕ} {A : UMat N} (hA : A.IsHermitian) :
    ∃ V : UGroup N, A = (V : UMat N) * diagℂ (fun i : Fin N ↦
        hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) * (V : UMat N)ᴴ := by
  have hchar : (diagℂ fun i : Fin N ↦
      hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)).charpoly = A.charpoly := by
    rw [Matrix.charpoly_diagonal, hA.charpoly_eq, Fintype.prod_equiv (finCongr (Fintype.card_fin
      N).symm) _ (fun k ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ k : ℂ)) fun _ ↦ rfl]
    have hms : (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)) =
        Finset.univ.val.map fun i ↦ (hA.eigenvalues i : ℂ) := by
      simpa [RCLike.ofReal_eq_complex_ofReal] using
        hA.roots_charpoly_eq_eigenvalues₀.symm.trans hA.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun k ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ k : ℂ)) =
        (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)).map
          (fun z ↦ Polynomial.X - Polynomial.C z) by rw [Multiset.map_map]; rfl,
      hms, Multiset.map_map]; rfl
  exact (exists_unitary_conj_of_charpoly_eq (isHermitian_diag_ofReal _) hA hchar).imp fun _ ↦
    Eq.symm

/-- Reduction of the complex-coupling orbital integral of arbitrary Hermitian matrices `A, B` to
`complexHCIZIntegral` on their descending eigenvalue vectors. -/
theorem integral_complex_exp_smul_trace_unitaryGroup_eq_complexHCIZIntegral {N : ℕ} (α : ℂ)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Complex.exp (α * ((U : Matrix (Fin N) (Fin N) ℂ) * A *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * B).trace)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      complexHCIZIntegral α
        (fun i : Fin N ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
        (fun i : Fin N ↦ hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) := by
  obtain ⟨V, hV⟩ := exists_unitary_conj_diagonal_eigenvalues₀ hA
  obtain ⟨W, hW⟩ := exists_unitary_conj_diagonal_eigenvalues₀ hB
  let DA := diagℂ (fun i : Fin N ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
  let DB := diagℂ (fun i : Fin N ↦ hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
  let f : UGroup N → ℂ := fun U ↦ Complex.exp (α * ((U : UMat N) * DA * (U : UMat N)ᴴ * DB).trace)
  rw [complexHCIZIntegral_def]
  simp_rw [show ∀ U : UGroup N, Complex.exp (α * ((U : UMat N) * A * (U : UMat N)ᴴ * B).trace) =
      f (W⁻¹ * (U * V)) from fun U ↦ by
    congr 2; rw [hV, hW]; have hWinv : ((W⁻¹ : UGroup N) : UMat N) = (W : UMat N)ᴴ := rfl
    simp only [DA, DB, Submonoid.coe_mul, hWinv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (W : UMat N)ᴴ]; simp only [Matrix.mul_assoc]]
  change ∫ U, f (W⁻¹ * (U * V)) ∂TauCeti.haarProb _ = ∫ U, f U ∂TauCeti.haarProb _
  rw [integral_mul_right_eq_self (f := fun U ↦ f (W⁻¹ * U)) V, integral_mul_left_eq_self f W⁻¹]

/-- **General Hermitian complex-coupling HCIZ integral formula** for arbitrary Hermitian matrices
`A, B` with distinct eigenvalues and nonzero coupling `α : ℂ`. -/
theorem integral_complex_exp_smul_trace_unitaryGroup_of_isHermitian {N : ℕ}
    {α : ℂ} (hα : α ≠ 0) {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : Function.Injective fun i : Fin N ↦
      hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
    (hb : Function.Injective fun i : Fin N ↦
      hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Complex.exp (α * ((U : Matrix (Fin N) (Fin N) ℂ) * A *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * B).trace)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (α *
          (hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) : ℂ) *
          (hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm j) : ℂ))).det /
        (α ^ (N * (N - 1) / 2) *
          (vandermondeProd (fun i : Fin N ↦
            hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) : ℂ) *
          (vandermondeProd (fun i : Fin N ↦
            hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) : ℂ)) := by
  rw [integral_complex_exp_smul_trace_unitaryGroup_eq_complexHCIZIntegral α hA hB,
    complexHCIZIntegral_eq_det_div_vandermonde hα ha hb]

/-- **Fourier HCIZ integral formula**: specialization of
`complexHCIZIntegral_eq_det_div_vandermonde` to purely imaginary coupling `α = Complex.I`. -/
theorem complexHCIZIntegral_I {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    complexHCIZIntegral Complex.I a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (Complex.I * (a i : ℂ) * (b j : ℂ))).det /
        (Complex.I ^ (N * (N - 1) / 2) *
          (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ)) :=
  complexHCIZIntegral_eq_det_div_vandermonde Complex.I_ne_zero ha hb

/-- **Negative-N HCIZ integral formula**: specialization of
`complexHCIZIntegral_eq_det_div_vandermonde` to coupling `α = -(N : ℂ)` (valid unconditionally
for all `N : ℕ`, since at `N = 0` both sides equal `1`). -/
theorem complexHCIZIntegral_neg {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    complexHCIZIntegral (-(N : ℂ)) a b =
      (∏ k : Fin N, (k.val.factorial : ℂ)) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (-(N : ℂ) * (a i : ℂ) * (b j : ℂ))).det /
        ((-(N : ℂ)) ^ (N * (N - 1) / 2) *
          (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [← tmVdmProd_eq_vandermondeProd]
  · exact complexHCIZIntegral_eq_det_div_vandermonde
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)) ha hb

/-! ### Section 5: Low-dimensional evaluations and sharpness counterexamples -/

/-- Explicit `N = 2` complex-coupling HCIZ evaluation for `α ≠ 0`, `a 0 ≠ a 1`, and `b 0 ≠ b 1`. -/
theorem complexHCIZIntegral_fin_two {α : ℂ} (hα : α ≠ 0) {a b : Fin 2 → ℝ}
    (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1) :
    complexHCIZIntegral α a b =
      (Complex.exp (α * (a 0 : ℂ) * (b 0 : ℂ) + α * (a 1 : ℂ) * (b 1 : ℂ)) -
        Complex.exp (α * (a 0 : ℂ) * (b 1 : ℂ) + α * (a 1 : ℂ) * (b 0 : ℂ))) /
        (α * ((a 0 : ℂ) - (a 1 : ℂ)) * ((b 0 : ℂ) - (b 1 : ℂ))) := by
  have hv (c : Fin 2 → ℝ) : vandermondeProd c = c 0 - c 1 := by
    rw [← tmVdmProd_eq_vandermondeProd, vandermondeProd_eq_prod_Ioi, Fin.prod_univ_two]
    simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  rw [complexHCIZIntegral_eq_det_div_vandermonde hα
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [ha.symm])
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [hb.symm]),
    show (∏ k : Fin 2, (k.val.factorial : ℂ)) = 1 by simp [Fin.prod_univ_two],
    one_mul, hv a, hv b, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Complex.ofReal_sub, show 2 * (2 - 1) / 2 = 1 by decide, pow_one,
    ← Complex.exp_add]

/-- Explicit symmetric `N = 2` Fourier HCIZ evaluation: for nonzero `x, y ∈ ℝ`,
`complexHCIZIntegral Complex.I ![x, -x] ![y, -y] = (Real.sin (2 * x * y) / (2 * x * y) : ℂ)`. -/
theorem complexHCIZIntegral_fin_two_I_symm {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    complexHCIZIntegral Complex.I ![x, -x] ![y, -y] =
      ((Real.sin (2 * x * y) / (2 * x * y) : ℝ) : ℂ) := by
  rw [complexHCIZIntegral_fin_two Complex.I_ne_zero (a := ![x, -x]) (b := ![y, -y])
      (fun h ↦ hx (by simp at h; linarith)) (fun h ↦ hy (by simp at h; linarith))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
  have hexp : Complex.exp (Complex.I * (x : ℂ) * (y : ℂ) + Complex.I * -(x : ℂ) * -(y : ℂ)) -
      Complex.exp (Complex.I * (x : ℂ) * -(y : ℂ) + Complex.I * -(x : ℂ) * (y : ℂ)) =
      2 * Complex.I * ((Real.sin (2 * x * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin]
    change _ = 2 * Complex.I *
      ((Complex.exp (-((2 * x * y : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * x * y : ℝ) : ℂ) * Complex.I)) * Complex.I / 2)
    have h1 : Complex.I * (x : ℂ) * (y : ℂ) + Complex.I * -(x : ℂ) * -(y : ℂ) =
        ((2 * x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (x : ℂ) * -(y : ℂ) + Complex.I * -(x : ℂ) * (y : ℂ) =
        -((2 * x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hexp, Complex.ofReal_div]
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  push_cast
  field_simp [Complex.I_ne_zero, hx', hy']; ring

/-- Sharpness counterexample for the `α ≠ 0` hypothesis in
`complexHCIZIntegral_eq_det_div_vandermonde`: at `N = 2`, `α = 0`, `a = b = ![1, 2]`, the spectra
are injective and `complexHCIZIntegral 0 a b = 1`, whereas the divided formula has zero denominator
and evaluates to `0`. -/
theorem complexHCIZIntegral_eq_det_div_vandermonde_ne_of_zero_param :
    let a : Fin 2 → ℝ := ![1, 2]
    let b : Fin 2 → ℝ := ![1, 2]
    let α : ℂ := 0
    Function.Injective a ∧ Function.Injective b ∧
      complexHCIZIntegral α a b ≠
        (∏ k : Fin 2, (k.val.factorial : ℂ)) *
          (Matrix.of fun i j : Fin 2 ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det /
          (α ^ (2 * (2 - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ)) := by
  intro a b α
  refine ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [a],
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [b], ?_⟩
  simp [α]

/-- Sharpness counterexample for spectral injectivity in
`complexHCIZIntegral_eq_det_div_vandermonde`: at `N = 2`, `α = Complex.I`, `a = ![0, 0]`,
`b = ![0, 1]`, we have `α ≠ 0` and `Function.Injective b`, and `complexHCIZIntegral Complex.I a b`
equals `1`, whereas `vandermondeProd a = 0` makes the divided formula evaluate to `0`. -/
theorem complexHCIZIntegral_eq_det_div_vandermonde_ne_of_not_injective_left :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![0, 1]
    let α : ℂ := Complex.I
    α ≠ 0 ∧ Function.Injective b ∧ ¬ Function.Injective a ∧
      complexHCIZIntegral α a b ≠
        (∏ k : Fin 2, (k.val.factorial : ℂ)) *
          (Matrix.of fun i j : Fin 2 ↦ Complex.exp (α * (a i : ℂ) * (b j : ℂ))).det /
          (α ^ (2 * (2 - 1) / 2) * (vandermondeProd a : ℂ) * (vandermondeProd b : ℂ)) := by
  intro a b α
  have ha0 : a = 0 := by ext i; fin_cases i <;> rfl
  have hv0 : vandermondeProd a = 0 := by rw [ha0, vandermondeProd_eq_prod]; simp
  refine ⟨Complex.I_ne_zero, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [b],
    fun hinj ↦ by have : (0 : Fin 2) = 1 := hinj rfl; contradiction, ?_⟩
  rw [ha0, complexHCIZIntegral_zero_left, ← ha0, hv0]
  simp

end ProbabilityTheory
