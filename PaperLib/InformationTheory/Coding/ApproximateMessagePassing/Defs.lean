module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Matrix Approximate Message Passing, Moment Matrices, and State Evolution

Definitions and foundational properties for Matrix Approximate Message Passing (Matrix AMP) and
its deterministic state evolution (SE) covariance recursion on finite-dimensional Euclidean spaces:

- **Fréchet Jacobian matrices** (`PaperLib.InformationTheory.jacobianMatrix`): coordinate Jacobian
  matrix $[\mathrm{D}f(s)]_{j, j_1} = \partial_{j_1} f_j(s)$ for maps
  $f \colon \mathbb{R}^d \to \mathbb{R}^d$, operator-norm and Lipschitz entry bounds
  (`PaperLib.InformationTheory.norm_jacobianMatrix_apply_le`,
  `PaperLib.InformationTheory.norm_jacobianMatrix_apply_le_of_lipschitzWith`),
  and unconditional reduction to the scalar derivative when $d = 1$
  (`PaperLib.InformationTheory.jacobianMatrix_finOne`,
  `PaperLib.InformationTheory.jacobianMatrix_transpose_finOne`).
- **Population and empirical second-moment matrices**
  (`PaperLib.InformationTheory.secondMomentMatrix`,
  `PaperLib.InformationTheory.empSecondMoment`): second-moment matrix
  $\mathbb{E}[V V^\top]$ of a Euclidean-valued random vector with symmetry
  (`PaperLib.InformationTheory.isSymm_secondMomentMatrix`,
  `PaperLib.InformationTheory.isHermitian_secondMomentMatrix`) and positive semidefiniteness
  (`PaperLib.InformationTheory.posSemidef_secondMomentMatrix`), $L^2$ integrability under
  bounded-norm signal priors and Lipschitz denoisers with Gaussian noise
  (`PaperLib.InformationTheory.memLp_coord_of_ae_norm_le`,
  `PaperLib.InformationTheory.memLp_sub_of_lipschitz_gaussian`), and empirical row second-moment
  matrix $\frac{1}{n} M^\top M$ (`PaperLib.InformationTheory.empSecondMoment`,
  `PaperLib.InformationTheory.isSymm_empSecondMoment`,
  `PaperLib.InformationTheory.isHermitian_empSecondMoment`,
  `PaperLib.InformationTheory.posSemidef_empSecondMoment`).
- **Matrix AMP iteration** (`PaperLib.InformationTheory.rowToLp`,
  `PaperLib.InformationTheory.ampStep`, `PaperLib.InformationTheory.ampIter`,
  `PaperLib.InformationTheory.ampX`, `PaperLib.InformationTheory.ampZ`,
  `PaperLib.InformationTheory.ampS`): row-wise denoiser application, Jacobian Onsager memory
  correction, initialization $(X^0, Z^0, S^0) = (0, Y, A^\top Y)$, one-step expansions
  (`PaperLib.InformationTheory.ampZ_one`, `PaperLib.InformationTheory.ampS_one`), and $d = 1$
  vector AMP reduction (`PaperLib.InformationTheory.ampZ_succ_finOne`).
- **Matrix AMP state evolution** (`PaperLib.InformationTheory.seCov`): deterministic covariance
  recursion $\Sigma^0 = \sigma^2 I_d + d\mu\,\mathbb{E}[\bar{x}\bar{x}^\top]$,
  $\Sigma^{t+1} = \sigma^2 I_d + d\mu\,\mathbb{E}[(\eta_t(\bar{x}+g^t)-\bar{x})(\cdots)^\top]$
  with $g^t \sim \mathcal{N}_d(0, \Sigma^t)$, symmetry
  (`PaperLib.InformationTheory.isSymm_seCov`, `PaperLib.InformationTheory.isHermitian_seCov`),
  positive semidefiniteness (`PaperLib.InformationTheory.posSemidef_seCov`), Loewner spectral floor
  (`PaperLib.InformationTheory.smul_one_le_seCov`, `PaperLib.InformationTheory.le_diag_seCov`), and
  strict positive definiteness (`PaperLib.InformationTheory.posDef_seCov`,
  `PaperLib.InformationTheory.pos_diag_seCov`).

## Main definitions

- `PaperLib.InformationTheory.jacobianMatrix`
- `PaperLib.InformationTheory.secondMomentMatrix`, `PaperLib.InformationTheory.empSecondMoment`
- `PaperLib.InformationTheory.rowToLp`, `PaperLib.InformationTheory.ampStep`,
  `PaperLib.InformationTheory.ampIter`, `PaperLib.InformationTheory.ampX`,
  `PaperLib.InformationTheory.ampZ`, `PaperLib.InformationTheory.ampS`
- `PaperLib.InformationTheory.seCov`

## Main results

- `PaperLib.InformationTheory.norm_jacobianMatrix_apply_le`,
  `PaperLib.InformationTheory.norm_jacobianMatrix_apply_le_of_lipschitzWith`,
  `PaperLib.InformationTheory.jacobianMatrix_finOne`,
  `PaperLib.InformationTheory.jacobianMatrix_transpose_finOne`
- `PaperLib.InformationTheory.posSemidef_secondMomentMatrix`,
  `PaperLib.InformationTheory.memLp_coord_of_ae_norm_le`,
  `PaperLib.InformationTheory.memLp_sub_of_lipschitz_gaussian`,
  `PaperLib.InformationTheory.posSemidef_empSecondMoment`
- `PaperLib.InformationTheory.ampZ_one`, `PaperLib.InformationTheory.ampS_one`,
  `PaperLib.InformationTheory.ampZ_succ_finOne`
- `PaperLib.InformationTheory.isSymm_seCov`, `PaperLib.InformationTheory.posSemidef_seCov`,
  `PaperLib.InformationTheory.smul_one_le_seCov`, `PaperLib.InformationTheory.posDef_seCov`,
  `PaperLib.InformationTheory.le_diag_seCov`, `PaperLib.InformationTheory.pos_diag_seCov`

## References

- D. L. Donoho, A. Maleki, and A. Montanari, *Message-passing algorithms for compressed sensing*,
  Proc. Natl. Acad. Sci. USA 106 (2009), 18914–18919. DOI: `10.1073/pnas.0909892106`.
- M. Bayati and A. Montanari, *The Dynamics of Message Passing on Dense Graphs, with Applications
  to Compressed Sensing*, IEEE Trans. Inform. Theory 57 (2011), 764–785.
  DOI: `10.1109/tit.2010.2094817`.
- A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013), 115–144.
  DOI: `10.1093/imaiai/iat004`.
- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, *A Unifying Tutorial on Approximate
  Message Passing*, Foundations and Trends in Machine Learning 15 (2022), 335–536.
  DOI: `10.1561/2200000092`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder

namespace PaperLib.InformationTheory

/-! ### Fréchet Jacobian Matrices -/

/-- Fréchet Jacobian matrix of `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `s`,
whose `(j, j₁)` entry is the `j`-th coordinate of `fderiv ℝ f s (EuclideanSpace.single j₁ 1)`. -/
noncomputable def jacobianMatrix {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j₁ ↦ fderiv ℝ f s (EuclideanSpace.single j₁ 1) j

/-- Definitional expansion of `PaperLib.InformationTheory.jacobianMatrix`. -/
theorem jacobianMatrix_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix f s = Matrix.of fun j j₁ ↦ fderiv ℝ f s (EuclideanSpace.single j₁ 1) j := by
  rfl

/-- Coordinate entry of `PaperLib.InformationTheory.jacobianMatrix f s`. -/
@[simp, grind =]
theorem jacobianMatrix_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) (j j₁ : Fin d) :
    jacobianMatrix f s j j₁ = fderiv ℝ f s (EuclideanSpace.single j₁ 1) j := by
  rfl

/-- Entrywise bound on `jacobianMatrix f s` from an operator-norm bound on `fderiv ℝ f s`. -/
theorem norm_jacobianMatrix_apply_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : EuclideanSpace ℝ (Fin d)} {K : ℝ} (hK : ‖fderiv ℝ f s‖ ≤ K) (j j₁ : Fin d) :
    |jacobianMatrix f s j j₁| ≤ K := by
  rw [jacobianMatrix_apply, ← Real.norm_eq_abs]
  calc
    ‖fderiv ℝ f s (EuclideanSpace.single j₁ 1) j‖
      ≤ ‖fderiv ℝ f s (EuclideanSpace.single j₁ 1)‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖fderiv ℝ f s‖ * ‖EuclideanSpace.single j₁ (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f s‖ := by rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
    _ ≤ K := hK

/-- Entrywise bound on `jacobianMatrix f s` when `f` is `K`-Lipschitz. -/
theorem norm_jacobianMatrix_apply_le_of_lipschitzWith {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : ℝ≥0} (hf : LipschitzWith K f) (s : EuclideanSpace ℝ (Fin d)) (j j₁ : Fin d) :
    |jacobianMatrix f s j j₁| ≤ K :=
  norm_jacobianMatrix_apply_le (norm_fderiv_le_of_lipschitz ℝ hf) j j₁

/-- In dimension `d = 1`, `jacobianMatrix η s` reduces unconditionally to the scalar
derivative times the `1 × 1` identity matrix. -/
theorem jacobianMatrix_finOne
    (η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (s : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix η s =
      deriv (fun u : ℝ ↦ η (WithLp.toLp 2 (fun _ ↦ u)) 0) (s 0) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext j j₁
  fin_cases j
  fin_cases j₁
  simp only [jacobianMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  let gL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
  let pL : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hgLs : gL (s 0) = s := by
    ext i
    fin_cases i
    rfl
  have hgL1 : gL 1 = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i
    simp [gL]
  have hgp : ∀ x : EuclideanSpace ℝ (Fin 1), gL (pL x) = x := by
    intro x
    ext i
    fin_cases i
    rfl
  have hfun : (fun u : ℝ ↦ η (WithLp.toLp 2 (fun _ ↦ u)) 0) = pL ∘ η ∘ gL := rfl
  rw [hfun]
  by_cases hdiff : DifferentiableAt ℝ η s
  · have hcomp : HasFDerivAt (pL ∘ η ∘ gL)
        (pL.comp ((fderiv ℝ η (gL (s 0))).comp gL)) (s 0) :=
      pL.hasFDerivAt.comp (s 0) ((hgLs ▸ hdiff.hasFDerivAt).comp (s 0) gL.hasFDerivAt)
    rw [hgLs] at hcomp
    rw [hcomp.hasDerivAt.deriv]
    simp [pL, hgL1]
  · have hndiff : ¬ DifferentiableAt ℝ (pL ∘ η ∘ gL) (s 0) := by
      intro hd
      have hη_eq : η = fun x ↦ gL ((pL ∘ η ∘ gL) (pL x)) := by
        ext x i
        fin_cases i
        change η x 0 = η (gL (pL x)) 0
        rw [hgp x]
      have hd0 : DifferentiableAt ℝ (pL ∘ η ∘ gL) (pL s) := hd
      have hd' : DifferentiableAt ℝ (fun x ↦ gL ((pL ∘ η ∘ gL) (pL x))) s :=
        gL.differentiableAt.comp s (hd0.comp s pL.differentiableAt)
      rw [← hη_eq] at hd'
      exact hdiff hd'
    rw [fderiv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff]
    simp

/-- In dimension `d = 1`, the transposed Onsager Jacobian `(jacobianMatrix η s)ᵀ`
reduces unconditionally to the scalar derivative times the `1 × 1` identity matrix. -/
theorem jacobianMatrix_transpose_finOne
    (η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (s : EuclideanSpace ℝ (Fin 1)) :
    (jacobianMatrix η s)ᵀ =
      deriv (fun u : ℝ ↦ η (WithLp.toLp 2 (fun _ ↦ u)) 0) (s 0) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [jacobianMatrix_finOne η s, Matrix.transpose_smul, Matrix.transpose_one]

/-! ### Population and Empirical Second-Moment Matrices -/

/-- Population second-moment matrix `𝔼[V Vᵀ]` of a `EuclideanSpace ℝ (Fin d)`-valued map
`V` under a measure `P`. -/
noncomputable def secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (V : Ω → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, V ω i * V ω j ∂P

/-- Definitional expansion of `PaperLib.InformationTheory.secondMomentMatrix`. -/
theorem secondMomentMatrix_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (V : Ω → EuclideanSpace ℝ (Fin d)) :
    secondMomentMatrix P V = Matrix.of fun i j ↦ ∫ ω, V ω i * V ω j ∂P := by
  rfl

/-- Entry formula for `PaperLib.InformationTheory.secondMomentMatrix`. -/
@[simp, grind =]
theorem secondMomentMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (V : Ω → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    secondMomentMatrix P V i j = ∫ ω, V ω i * V ω j ∂P := by
  rfl

/-- The population second-moment matrix `secondMomentMatrix P V` is symmetric. -/
theorem isSymm_secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (V : Ω → EuclideanSpace ℝ (Fin d)) :
    (secondMomentMatrix P V).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The population second-moment matrix `secondMomentMatrix P V` is Hermitian. -/
theorem isHermitian_secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (V : Ω → EuclideanSpace ℝ (Fin d)) :
    (secondMomentMatrix P V).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_secondMomentMatrix P V)

/-- When every coordinate of `V` lies in `L²(P)`, `secondMomentMatrix P V` is positive
semidefinite. -/
theorem posSemidef_secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ i, MemLp (fun ω ↦ V ω i) 2 P) :
    (secondMomentMatrix P V).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_secondMomentMatrix P V, fun x ↦ ?_⟩
  have hint : ∀ i j : Fin d, Integrable (fun ω ↦ x i * V ω i * V ω j * x j) P :=
    fun i j ↦ (((hV i).integrable_mul (hV j)).const_mul (x i) |>.mul_const (x j)).congr
      (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
  have hsum :
      star x ⬝ᵥ (secondMomentMatrix P V *ᵥ x) =
        ∫ ω, (∑ i : Fin d, x i * V ω i) ^ 2 ∂P := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, secondMomentMatrix_apply]
    simp_rw [Finset.mul_sum, ← integral_mul_const, ← integral_const_mul, ← mul_assoc]
    simp_rw [← integral_finsetSum _ fun j _ ↦ hint _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Coordinate projections of an almost-surely norm-bounded random vector under a probability
measure belong to `L²`. -/
theorem memLp_coord_of_ae_norm_le {d : ℕ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R) (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 P_x := by
  obtain ⟨R, hR⟩ := hR
  have hid : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P_x :=
    MemLp.of_bound aestronglyMeasurable_id R hR
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hid

/-- Under an almost-surely norm-bounded prior `P_x`, a positive semidefinite matrix `S`, and a
`K`-Lipschitz map `η`, each coordinate of `(x, g) ↦ η (x + g) - x` belongs to `L²` under the
product measure `P_x.prod (multivariateGaussian 0 S)`. -/
theorem memLp_sub_of_lipschitz_gaussian {d : ℕ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {K : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hη : LipschitzWith K η) (i : Fin d) :
    MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (η (p.1 + p.2) - p.1) i)
      2 (P_x.prod (multivariateGaussian 0 S)) := by
  obtain ⟨R, hR⟩ := hR
  have hidPx : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P_x :=
    MemLp.of_bound aestronglyMeasurable_id R hR
  have hcoordG : ∀ j : Fin d,
      MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) 2 (multivariateGaussian 0 S) := fun j ↦ by
    have hmp :=
      measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
        hS (i := j)
    exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
  have hidG :
      MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        2 (multivariateGaussian 0 S) := by
    have hid_eq :
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          fun z ↦ ∑ j : Fin d, z j • EuclideanSpace.single j (1 : ℝ) := by
      ext z k
      simp [Pi.single_apply]
    rw [hid_eq]
    suffices h : ∀ s : Finset (Fin d),
        MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∑ j ∈ s, z j • EuclideanSpace.single j (1 : ℝ))
          2 (multivariateGaussian 0 S) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact (MemLp.zero :
        MemLp (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          2 (multivariateGaussian 0 S))
    | insert a s ha ih =>
      have hterm :
          MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
            z a • EuclideanSpace.single a (1 : ℝ)) 2 (multivariateGaussian 0 S) :=
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single a (1 : ℝ))).comp_memLp'
          (hcoordG a)
      have hfun_eq :
          ((fun z : EuclideanSpace ℝ (Fin d) ↦ z a • EuclideanSpace.single a (1 : ℝ)) +
            fun z ↦ ∑ j ∈ s, z j • EuclideanSpace.single j (1 : ℝ)) =
            fun z ↦ ∑ j ∈ insert a s, z j • EuclideanSpace.single j (1 : ℝ) := by
        ext z k
        simp [Finset.sum_insert ha]
      exact hfun_eq ▸ hterm.add ih
  have hp1 :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1)
        2 (P_x.prod (multivariateGaussian 0 S)) :=
    hidPx.comp_measurePreserving measurePreserving_fst
  have hp2 :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2)
        2 (P_x.prod (multivariateGaussian 0 S)) :=
    hidG.comp_measurePreserving measurePreserving_snd
  have hsum :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)
        2 (P_x.prod (multivariateGaussian 0 S)) :=
    hp1.add hp2
  have hcont : Continuous
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ η (p.1 + p.2) :=
    hη.continuous.comp (continuous_fst.add continuous_snd)
  have hbound :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (K : ℝ) * ‖p.1 + p.2‖ + ‖η 0‖) 2 (P_x.prod (multivariateGaussian 0 S)) :=
    (hsum.norm.const_mul (K : ℝ)).add (memLp_const ‖η 0‖)
  have hηsum :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ η (p.1 + p.2))
        2 (P_x.prod (multivariateGaussian 0 S)) := by
    refine hbound.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    calc
      ‖η (p.1 + p.2)‖ ≤ ‖η (p.1 + p.2) - η 0‖ + ‖η 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖p.1 + p.2 - 0‖ + ‖η 0‖ :=
          add_le_add_left (hη.norm_sub_le (p.1 + p.2) 0) _
      _ = (K : ℝ) * ‖p.1 + p.2‖ + ‖η 0‖ := by rw [sub_zero]
  have hηi :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (η (p.1 + p.2)) i)
        2 (P_x.prod (multivariateGaussian 0 S)) :=
    hηsum.norm.mono'
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hcont).aestronglyMeasurable
      (.of_forall fun p ↦ PiLp.norm_apply_le _ i)
  have hp1i :
      MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i)
        2 (P_x.prod (multivariateGaussian 0 S)) :=
    (memLp_coord_of_ae_norm_le ⟨R, hR⟩ i).comp_measurePreserving measurePreserving_fst
  exact hηi.sub hp1i

/-- Empirical second-moment matrix `n⁻¹ • (Mᵀ * M)` of the rows of `M : Matrix (Fin n) (Fin d) ℝ`.
-/
noncomputable def empSecondMoment {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • (Mᵀ * M)

/-- Definitional expansion of `PaperLib.InformationTheory.empSecondMoment`. -/
theorem empSecondMoment_def {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    empSecondMoment M = (n : ℝ)⁻¹ • (Mᵀ * M) := by
  rfl

/-- Entry formula for `PaperLib.InformationTheory.empSecondMoment`. -/
@[simp, grind =]
theorem empSecondMoment_apply {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (i j : Fin d) :
    empSecondMoment M i j = (n : ℝ)⁻¹ * ∑ k : Fin n, M k i * M k j := by
  simp [empSecondMoment, Matrix.mul_apply]

/-- The empirical second-moment matrix `empSecondMoment M` is symmetric. -/
theorem isSymm_empSecondMoment {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    (empSecondMoment M).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The empirical second-moment matrix `empSecondMoment M` is Hermitian. -/
theorem isHermitian_empSecondMoment {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    (empSecondMoment M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_empSecondMoment M)

/-- The empirical second-moment matrix `empSecondMoment M` is positive semidefinite. -/
theorem posSemidef_empSecondMoment {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    (empSecondMoment M).PosSemidef := by
  have h : (Mᵀ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  exact h.smul (by positivity)

/-! ### Matrix AMP Iteration -/

/-- View the `i`-th row of `M : Matrix (Fin m) (Fin d) ℝ` as a vector in `EuclideanSpace ℝ (Fin d)`.
-/
def rowToLp {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (M i)

/-- Definitional expansion of `PaperLib.InformationTheory.rowToLp`. -/
theorem rowToLp_def {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    rowToLp M i = WithLp.toLp 2 (M i) := by
  rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.rowToLp`. -/
@[simp, grind =]
theorem rowToLp_apply {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    rowToLp M i j = M i j := by
  rfl

/-- Single update step `(X^t, Z^t, S^t) ↦ (X^{t+1}, Z^{t+1}, S^{t+1})` of Matrix AMP with
design matrix `A`, observation matrix `Y`, and row-wise denoiser `η`. -/
noncomputable def ampStep {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : Matrix (Fin L) (Fin d) ℝ × Matrix (Fin nTilde) (Fin d) ℝ × Matrix (Fin L) (Fin d) ℝ) :
    Matrix (Fin L) (Fin d) ℝ × Matrix (Fin nTilde) (Fin d) ℝ × Matrix (Fin L) (Fin d) ℝ :=
  let X' := Matrix.of fun l j ↦ η (rowToLp st.2.2 l) j
  let B := (nTilde : ℝ)⁻¹ • ∑ l : Fin L, (jacobianMatrix η (rowToLp st.2.2 l))ᵀ
  let Z' := Y - A * X' + st.2.1 * B
  let S' := X' + Aᵀ * Z'
  (X', Z', S')

/-- Definitional expansion of `PaperLib.InformationTheory.ampStep`. -/
theorem ampStep_def {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : Matrix (Fin L) (Fin d) ℝ × Matrix (Fin nTilde) (Fin d) ℝ × Matrix (Fin L) (Fin d) ℝ) :
    ampStep A Y η st =
      let X' := Matrix.of fun l j ↦ η (rowToLp st.2.2 l) j
      let B := (nTilde : ℝ)⁻¹ • ∑ l : Fin L, (jacobianMatrix η (rowToLp st.2.2 l))ᵀ
      let Z' := Y - A * X' + st.2.1 * B
      let S' := X' + Aᵀ * Z'
      (X', Z', S') := by
  rfl

/-- Full Matrix AMP trajectory `t ↦ (X^t, Z^t, S^t)` initialized at `(0, Y, Aᵀ * Y)`. -/
noncomputable def ampIter {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → Matrix (Fin L) (Fin d) ℝ × Matrix (Fin nTilde) (Fin d) ℝ × Matrix (Fin L) (Fin d) ℝ
  | 0 => (0, Y, Aᵀ * Y)
  | t + 1 => ampStep A Y (η t) (ampIter A Y η t)

/-- Definitional expansion of `PaperLib.InformationTheory.ampIter`. -/
theorem ampIter_def {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampIter A Y η t = match t with
      | 0 => (0, Y, Aᵀ * Y)
      | k + 1 => ampStep A Y (η k) (ampIter A Y η k) := by
  cases t <;> rfl

/-- Initial state `(0, Y, Aᵀ * Y)` of `PaperLib.InformationTheory.ampIter`. -/
@[simp]
theorem ampIter_zero {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ampIter A Y η 0 = (0, Y, Aᵀ * Y) := by
  rfl

/-- Inductive step of `PaperLib.InformationTheory.ampIter`. -/
@[simp]
theorem ampIter_succ {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampIter A Y η (t + 1) = ampStep A Y (η t) (ampIter A Y η t) := by
  rfl

/-- Signal estimate `X^t` of the Matrix AMP iteration at step `t`. -/
noncomputable def ampX {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin L) (Fin d) ℝ :=
  (ampIter A Y η t).1

/-- Definitional expansion of `PaperLib.InformationTheory.ampX`. -/
theorem ampX_def {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampX A Y η t = (ampIter A Y η t).1 := by
  rfl

/-- Residual matrix `Z^t` of the Matrix AMP iteration at step `t`. -/
noncomputable def ampZ {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin nTilde) (Fin d) ℝ :=
  (ampIter A Y η t).2.1

/-- Definitional expansion of `PaperLib.InformationTheory.ampZ`. -/
theorem ampZ_def {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampZ A Y η t = (ampIter A Y η t).2.1 := by
  rfl

/-- Effective observation matrix `S^t` of the Matrix AMP iteration at step `t`. -/
noncomputable def ampS {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin L) (Fin d) ℝ :=
  (ampIter A Y η t).2.2

/-- Definitional expansion of `PaperLib.InformationTheory.ampS`. -/
theorem ampS_def {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampS A Y η t = (ampIter A Y η t).2.2 := by
  rfl

/-- Initial signal estimate `X^0 = 0`. -/
@[simp]
theorem ampX_zero {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ampX A Y η 0 = 0 := by
  rfl

/-- Initial residual `Z^0 = Y`. -/
@[simp]
theorem ampZ_zero {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ampZ A Y η 0 = Y := by
  rfl

/-- Initial effective observation `S^0 = Aᵀ * Y`. -/
@[simp]
theorem ampS_zero {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ampS A Y η 0 = Aᵀ * Y := by
  rfl

/-- Signal estimate update `X^{t+1} = η_t(S^t)` applied row-wise. -/
@[simp]
theorem ampX_succ {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampX A Y η (t + 1) = Matrix.of fun l j ↦ η t (rowToLp (ampS A Y η t) l) j := by
  rfl

/-- Residual update `Z^{t+1} = Y - A X^{t+1} + ñ⁻¹ Z^t ∑_l (Dη_t(s_l^t))ᵀ`. -/
@[simp]
theorem ampZ_succ {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampZ A Y η (t + 1) =
      Y - A * ampX A Y η (t + 1) +
        ampZ A Y η t *
          ((nTilde : ℝ)⁻¹ •
            ∑ l : Fin L, (jacobianMatrix (η t) (rowToLp (ampS A Y η t) l))ᵀ) := by
  rfl

/-- Effective observation update `S^{t+1} = X^{t+1} + Aᵀ Z^{t+1}`. -/
@[simp]
theorem ampS_succ {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ampS A Y η (t + 1) = ampX A Y η (t + 1) + Aᵀ * ampZ A Y η (t + 1) := by
  rfl

/-- First-step residual formula `Z^1`. -/
theorem ampZ_one {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ampZ A Y η 1 =
      Y - A * (Matrix.of fun l j ↦ η 0 (rowToLp (Aᵀ * Y) l) j) +
        Y * ((nTilde : ℝ)⁻¹ •
          ∑ l : Fin L, (jacobianMatrix (η 0) (rowToLp (Aᵀ * Y) l))ᵀ) := by
  simp

/-- First-step effective observation formula `S^1 = X^1 + Aᵀ Z^1`. -/
theorem ampS_one {nTilde L d : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin d) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ampS A Y η 1 = ampX A Y η 1 + Aᵀ * ampZ A Y η 1 :=
  ampS_succ A Y η 0

/-- Specialization of the Matrix AMP residual update `Z^{t+1}` to `d = 1`, showing that the
transposed Jacobian Onsager term reduces to scalar multiplication by the sum of scalar denoiser
derivatives divided by `ñ`. -/
theorem ampZ_succ_finOne {nTilde L : ℕ}
    (A : Matrix (Fin nTilde) (Fin L) ℝ) (Y : Matrix (Fin nTilde) (Fin 1) ℝ)
    (η : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ampZ A Y η (t + 1) =
      Y - A * ampX A Y η (t + 1) +
        ((nTilde : ℝ)⁻¹ *
          ∑ l : Fin L,
            deriv (fun u : ℝ ↦ η t (WithLp.toLp 2 (fun _ ↦ u)) 0)
              (ampS A Y η t l 0)) • ampZ A Y η t := by
  rw [ampZ_succ]
  congr 1
  have hsum :
      (∑ l : Fin L, (jacobianMatrix (η t) (rowToLp (ampS A Y η t) l))ᵀ) =
        (∑ l : Fin L,
          deriv (fun u : ℝ ↦ η t (WithLp.toLp 2 (fun _ ↦ u)) 0)
            (ampS A Y η t l 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp_rw [jacobianMatrix_transpose_finOne, rowToLp_apply, ← Finset.sum_smul]
  rw [hsum, smul_smul, Matrix.mul_smul, Matrix.mul_one]

/-! ### Matrix AMP State Evolution -/

/-- State evolution covariance matrix sequence `Σ^t` for Matrix AMP with noise variance `σSq`,
aspect ratio `μ`, signal row prior `P_x`, and denoiser sequence `η`. -/
noncomputable def seCov {d : ℕ} (σSq μ : ℝ) (P_x : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => σSq • (1 : Matrix (Fin d) (Fin d) ℝ) + ((d : ℝ) * μ) • secondMomentMatrix P_x id
  | t + 1 =>
      σSq • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((d : ℝ) * μ) •
          secondMomentMatrix (P_x.prod (multivariateGaussian 0 (seCov σSq μ P_x η t)))
            (fun p ↦ η t (p.1 + p.2) - p.1)

/-- Definitional expansion of `PaperLib.InformationTheory.seCov`. -/
theorem seCov_def {d : ℕ} (σSq μ : ℝ) (P_x : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seCov σSq μ P_x η t = match t with
      | 0 => σSq • (1 : Matrix (Fin d) (Fin d) ℝ) + ((d : ℝ) * μ) • secondMomentMatrix P_x id
      | k + 1 =>
          σSq • (1 : Matrix (Fin d) (Fin d) ℝ) +
            ((d : ℝ) * μ) •
              secondMomentMatrix (P_x.prod (multivariateGaussian 0 (seCov σSq μ P_x η k)))
                (fun p ↦ η k (p.1 + p.2) - p.1) := by
  cases t <;> rfl

/-- Initial state evolution covariance matrix `Σ^0 = σ² I_d + dμ 𝔼[x xᵀ]`. -/
@[simp]
theorem seCov_zero {d : ℕ} (σSq μ : ℝ) (P_x : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    seCov σSq μ P_x η 0 =
      σSq • (1 : Matrix (Fin d) (Fin d) ℝ) + ((d : ℝ) * μ) • secondMomentMatrix P_x id := by
  rfl

/-- Inductive step of the state evolution covariance sequence `Σ^{t+1}`. -/
@[simp]
theorem seCov_succ {d : ℕ} (σSq μ : ℝ) (P_x : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seCov σSq μ P_x η (t + 1) =
      σSq • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((d : ℝ) * μ) •
          secondMomentMatrix (P_x.prod (multivariateGaussian 0 (seCov σSq μ P_x η t)))
            (fun p ↦ η t (p.1 + p.2) - p.1) := by
  rfl

/-- Every state evolution covariance matrix `seCov σSq μ P_x η t` is symmetric. -/
theorem isSymm_seCov {d : ℕ} (σSq μ : ℝ) (P_x : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (seCov σSq μ P_x η t).IsSymm := by
  cases t with
  | zero =>
    rw [seCov_zero]
    exact (Matrix.isSymm_one.smul σSq).add ((isSymm_secondMomentMatrix P_x id).smul _)
  | succ k =>
    rw [seCov_succ]
    exact (Matrix.isSymm_one.smul σSq).add ((isSymm_secondMomentMatrix _ _).smul _)

/-- Every state evolution covariance matrix `seCov σSq μ P_x η t` is Hermitian. -/
theorem isHermitian_seCov {d : ℕ} (σSq μ : ℝ) (P_x : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (seCov σSq μ P_x η t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_seCov σSq μ P_x η t)

/-- Under `0 ≤ σSq`, `0 ≤ μ`, an almost-surely norm-bounded probability prior `P_x`, and
Lipschitz denoisers `η t`, every state evolution matrix `seCov σSq μ P_x η t` is positive
semidefinite. -/
theorem posSemidef_seCov {d : ℕ} {σSq μ : ℝ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : 0 ≤ σSq) (hμ : 0 ≤ μ) [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R)
    (hη : ∀ t, ∃ K : ℝ≥0, LipschitzWith K (η t)) (t : ℕ) :
    (seCov σSq μ P_x η t).PosSemidef := by
  induction t with
  | zero =>
    rw [seCov_zero]
    have h1 : (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hσ
    have h2 : (((d : ℝ) * μ) • secondMomentMatrix P_x id).PosSemidef :=
      (posSemidef_secondMomentMatrix (memLp_coord_of_ae_norm_le hR)).smul (by positivity)
    exact h1.add h2
  | succ k ih =>
    rw [seCov_succ]
    obtain ⟨K, hK⟩ := hη k
    have h1 : (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hσ
    have hmem : ∀ i : Fin d,
        MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (η k (p.1 + p.2) - p.1) i)
          2 (P_x.prod (multivariateGaussian 0 (seCov σSq μ P_x η k))) :=
      memLp_sub_of_lipschitz_gaussian hR ih hK
    have h2 :
        (((d : ℝ) * μ) •
          secondMomentMatrix (P_x.prod (multivariateGaussian 0 (seCov σSq μ P_x η k)))
            (fun p ↦ η k (p.1 + p.2) - p.1)).PosSemidef :=
      (posSemidef_secondMomentMatrix hmem).smul (by positivity)
    exact h1.add h2

/-- Loewner spectral floor `σSq • 1 ≤ seCov σSq μ P_x η t` for state evolution covariances. -/
theorem smul_one_le_seCov {d : ℕ} {σSq μ : ℝ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : 0 ≤ σSq) (hμ : 0 ≤ μ) [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R)
    (hη : ∀ t, ∃ K : ℝ≥0, LipschitzWith K (η t)) (t : ℕ) :
    σSq • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ seCov σSq μ P_x η t := by
  rw [Matrix.le_iff]
  cases t with
  | zero =>
    rw [seCov_zero, add_sub_cancel_left]
    exact (posSemidef_secondMomentMatrix (memLp_coord_of_ae_norm_le hR)).smul (by positivity)
  | succ k =>
    rw [seCov_succ, add_sub_cancel_left]
    obtain ⟨K, hK⟩ := hη k
    have hk : (seCov σSq μ P_x η k).PosSemidef := posSemidef_seCov hσ hμ hR hη k
    have hmem : ∀ i : Fin d,
        MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (η k (p.1 + p.2) - p.1) i)
          2 (P_x.prod (multivariateGaussian 0 (seCov σSq μ P_x η k))) :=
      memLp_sub_of_lipschitz_gaussian hR hk hK
    exact (posSemidef_secondMomentMatrix hmem).smul (by positivity)

/-- When `0 < σSq`, `0 ≤ μ`, `P_x` is an almost-surely norm-bounded probability measure, and each
`η t` is Lipschitz, every state evolution covariance matrix `seCov σSq μ P_x η t` is strictly
positive definite. -/
theorem posDef_seCov {d : ℕ} {σSq μ : ℝ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : 0 < σSq) (hμ : 0 ≤ μ) [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R)
    (hη : ∀ t, ∃ K : ℝ≥0, LipschitzWith K (η t)) (t : ℕ) :
    (seCov σSq μ P_x η t).PosDef := by
  have h1 : (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hle : (seCov σSq μ P_x η t - σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (Matrix.le_iff.mp (smul_one_le_seCov hσ.le hμ hR hη t))
  simpa [add_sub_cancel] using h1.add_posSemidef hle

/-- Every diagonal variance entry of `seCov σSq μ P_x η t` is bounded below by `σSq`. -/
theorem le_diag_seCov {d : ℕ} {σSq μ : ℝ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : 0 ≤ σSq) (hμ : 0 ≤ μ) [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R)
    (hη : ∀ t, ∃ K : ℝ≥0, LipschitzWith K (η t)) (t : ℕ) (j : Fin d) :
    σSq ≤ seCov σSq μ P_x η t j j := by
  have hdiff : (seCov σSq μ P_x η t - σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (smul_one_le_seCov hσ hμ hR hη t)
  have hdiag := hdiff.diag_nonneg (i := j)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    sub_nonneg] at hdiag
  exact hdiag

/-- Every diagonal variance entry of `seCov σSq μ P_x η t` is strictly positive when `0 < σSq`.
-/
theorem pos_diag_seCov {d : ℕ} {σSq μ : ℝ}
    {P_x : Measure (EuclideanSpace ℝ (Fin d))}
    {η : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : 0 < σSq) (hμ : 0 ≤ μ) [IsProbabilityMeasure P_x]
    (hR : ∃ R : ℝ, ∀ᵐ x ∂P_x, ‖x‖ ≤ R)
    (hη : ∀ t, ∃ K : ℝ≥0, LipschitzWith K (η t)) (t : ℕ) (j : Fin d) :
    0 < seCov σSq μ P_x η t j j :=
  (posDef_seCov hσ hμ hR hη t).diag_pos

end PaperLib.InformationTheory
