module

public import PaperLib.Optimization.FirstOrder.SpectralInitialization
public import PaperLib.Optimization.FirstOrder.AnalyticGradientDescent

import PaperLib.Statistics.HighDimensional.BenignPhaseLandscape
import PaperLib.Statistics.HighDimensional.WirtingerLocalRegularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Near-Optimal Phase Retrieval Recovery via Wirtinger Flow and Benign Landscape

Unconditional formalization under standard Lean axioms of the Candès–Li–Soltanolkotabi (2015)
uniform local regularity bound for Wirtinger Flow and the Sun–Qu–Wright (2018) global benign
second-order landscape theorem for complex quartic phase retrieval, together with deterministic
gradient-descent bridges, recovery corollaries, base cases (`n = 1` and `x_s = 0`), and
hypothesis-sharpness counterexamples (unscaled-stepsize blowup and undersampled spurious minima).

## Main declarations

- `Optimization.inner_complexEuclideanToReal_eq_re`,
  `Optimization.gradient_comp_complexEuclideanToReal_symm`,
  `Optimization.complexEuclideanToReal_symm_gradientDescentIter_eq_wirtingerFlowIter`,
  `Optimization.inner_hessianOperator_comp_complexEuclideanToReal_symm`: exact bridges between
  `phaseQuarticLoss`, `wirtingerFlowIter`, and real Euclidean `gradientDescentIter` /
  `TauCeti.hessianOperator`.
- `Optimization.candes_wirtinger_local_regularity`: Candès, Li & Soltanolkotabi (2015), Lemma 7.7 /
  Condition 7.6 (`IEEE Trans. Inform. Theory` 61(4):1985–2007), proved unconditionally.
- `Optimization.sun_qu_wright_benign_landscape`: Sun, Qu & Wright (2018), Theorem 2.1
  (`Found. Comput. Math.` 18(5):1131–1198), proved unconditionally.
- `Optimization.candes_wirtinger_flow_unit`, `Optimization.candes_wirtinger_flow_scaled`,
  `Optimization.candes_wirtinger_flow_tendsto`,
  `Optimization.sun_qu_wright_gradient_descent_recovery`,
  `Optimization.sun_qu_wright_gradient_descent_recovery_prob_n`: corollaries proving geometric
  linear convergence from spectral initialization (unit, scaled, and asymptotic) and global
  random-initialization convergence under small stepsize.
- `Optimization.wirtinger_local_regularity_fin_one`,
  `Optimization.wirtingerFlow_fin_one_convergence`,
  `Optimization.wirtingerFlow_zero_signal_recovery`: unconditional `n = 1` and zero-signal
  (`x_s = 0`) base cases under standard Lean axioms.
- `Optimization.wirtingerFlow_unscaled_stepsize_blowup`,
  `Optimization.wirtingerFlow_unscaled_spectralInit_blowup`,
  `Optimization.spurious_secondOrderCritical_of_undersampled`: hypothesis-sharpness counterexamples
  under standard Lean axioms showing blowup of unscaled constant-stepsize Wirtinger Flow under
  `‖x_s‖ → ∞` (even for spectral initializers) and spurious global minimizers at `m = 1, n ≥ 2`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix RealInnerProductSpace Topology

namespace Optimization

private lemma real_smul_euclidean_prr {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma single_inner_apply_prr {n : ℕ} (i : Fin n) (y : EuclideanSpace ℂ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℂ), y⟫_ℂ = y i := by
  simp [PiLp.inner_apply, PiLp.single_apply]

private lemma re_star_dotProduct_spectralInitMatrix_mulVec_prr {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ) (w : EuclideanSpace ℂ (Fin n)) :
    (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re =
      (1 / (m : ℝ)) * ∑ r : Fin m, (b r) ^ 2 * ‖⟪v r, w⟫_ℂ‖ ^ 2 := by
  rw [spectralInitMatrix_def, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  have hvec : star w.ofLp ⬝ᵥ (Matrix.vecMulVec (v r).ofLp (star (v r).ofLp) *ᵥ w.ofLp) =
      star ⟪v r, w⟫_ℂ * ⟪v r, w⟫_ℂ := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec, Complex.star_def, Complex.conj_mul']; simp [sq]

private lemma phaseDist_smul_real_nonneg_prr {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x y : EuclideanSpace ℂ (Fin n)) : phaseDist (r • x) (r • y) = r * phaseDist x y := by
  rw [phaseDist_eq_sqrt, phaseDist_eq_sqrt]
  have h1 : ‖r • x‖ ^ 2 + ‖r • y‖ ^ 2 - 2 * ‖⟪r • x, r • y⟫_ℂ‖ =
      r ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by
    rw [norm_smul, norm_smul, real_smul_euclidean_prr, real_smul_euclidean_prr, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    ring
  rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private lemma measureReal_inter_ge_add_sub_one {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {A : Set α} (hA : MeasurableSet A) (B : Set α) :
    P.real A + P.real B - 1 ≤ P.real (A ∩ B) := by
  classical
  have hsub : B ⊆ (A ∩ B) ∪ Aᶜ := fun x hx ↦
    if hxA : x ∈ A then Or.inl ⟨hxA, hx⟩ else Or.inr hxA
  have hle : P.real B ≤ P.real (A ∩ B) + P.real Aᶜ :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hA] at hle
  linarith

/-! ### 1. Real-Euclidean Gradient Descent Bridges for Quartic Phase Retrieval -/

section RealGradientBridges

/-- Real inner product on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` pulled back via
`complexEuclideanToReal n` equals `(⟪x, y⟫_ℂ).re`. -/
theorem inner_complexEuclideanToReal_eq_re {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪complexEuclideanToReal n x, complexEuclideanToReal n y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [complexEuclideanToReal_apply_inl, complexEuclideanToReal_apply_inr,
    RCLike.inner_apply, conj_trivial, Complex.re_sum, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_phaseQuarticLoss_comp_symm_prr {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    let iso := complexEuclideanToReal n
    let invCLM := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
    HasFDerivAt (phaseQuarticLoss v b ∘ iso.symm)
      ((fderiv ℝ (phaseQuarticLoss v b) (invCLM y)).comp invCLM) y :=
  ((analyticAt_phaseQuarticLoss v b _).differentiableAt.hasFDerivAt).comp y
    (complexEuclideanToReal n).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt

/-- The real Euclidean gradient of `phaseQuarticLoss v b ∘ (complexEuclideanToReal n).symm` at
`complexEuclideanToReal n x` equals
`complexEuclideanToReal n ((2 : ℝ) • phaseQuarticGrad v b x)`. -/
theorem gradient_comp_complexEuclideanToReal_symm {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    gradient (phaseQuarticLoss v b ∘ (complexEuclideanToReal n).symm)
        (complexEuclideanToReal n x) =
      complexEuclideanToReal n ((2 : ℝ) • phaseQuarticGrad v b x) := by
  let iso := complexEuclideanToReal n
  let invCLM := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hinv_x : invCLM (iso x) = x := iso.symm_apply_apply x
  have hf_chain (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
      fderiv ℝ (phaseQuarticLoss v b ∘ iso.symm) (iso x) w =
        fderiv ℝ (phaseQuarticLoss v b) x (iso.symm w) := by
    rw [(hasFDerivAt_phaseQuarticLoss_comp_symm_prr v b (iso x)).fderiv,
      ContinuousLinearMap.comp_apply, show invCLM (iso x) = x from hinv_x]; rfl
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [inner_gradient_right, conj_trivial, hf_chain w, fderiv_phaseQuarticLoss_apply,
    ← inner_complexEuclideanToReal_eq_re (phaseQuarticGrad v b x) (iso.symm w),
    iso.apply_symm_apply w, real_inner_comm]
  change 2 * ⟪w, iso (phaseQuarticGrad v b x)⟫_ℝ =
    ⟪w, iso ((2 : ℝ) • phaseQuarticGrad v b x)⟫_ℝ
  rw [iso.map_smul, real_inner_smul_right]

/-- Exact correspondence between real Euclidean `gradientDescentIter` with stepsize `μ / 2` and
complex `wirtingerFlowIter` with stepsize `μ`. -/
theorem complexEuclideanToReal_symm_gradientDescentIter_eq_wirtingerFlowIter {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℂ (Fin n)) (t : ℕ) :
    (complexEuclideanToReal n).symm
        (gradientDescentIter (phaseQuarticLoss v b ∘ (complexEuclideanToReal n).symm)
          (μ / 2) (complexEuclideanToReal n x₀) t) =
      wirtingerFlowIter v b μ x₀ t := by
  let iso := complexEuclideanToReal n
  let L_real := phaseQuarticLoss v b ∘ iso.symm
  induction t with
  | zero => simp [gradientDescentIter_zero, wirtingerFlowIter_zero]
  | succ t ih =>
    rw [gradientDescentIter_succ, wirtingerFlowIter_succ]
    have hcur : gradientDescentIter L_real (μ / 2) (iso x₀) t =
        iso (wirtingerFlowIter v b μ x₀ t) := by rw [← ih, iso.apply_symm_apply]
    rw [hcur, gradient_comp_complexEuclideanToReal_symm]
    dsimp only [iso]
    simp only [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [smul_smul, show (μ / 2) * 2 = μ by ring]

/-- Real-analyticity of `phaseQuarticLoss v b ∘ (complexEuclideanToReal n).symm` on all of
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem analyticAt_phaseQuarticLoss_comp_complexEuclideanToReal_symm {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    AnalyticAt ℝ (phaseQuarticLoss v b ∘ (complexEuclideanToReal n).symm) y :=
  (analyticAt_phaseQuarticLoss v b ((complexEuclideanToReal n).symm y)).comp
    ((complexEuclideanToReal n).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt y)

/-- Exact correspondence between `TauCeti.hessianOperator` of `phaseQuarticLoss v b ∘ iso.symm`
and `secondDeriv (phaseQuarticLoss v b)`. -/
theorem inner_hessianOperator_comp_complexEuclideanToReal_symm {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    (x h : EuclideanSpace ℂ (Fin n)) :
    ⟪TauCeti.hessianOperator (phaseQuarticLoss v b ∘ (complexEuclideanToReal n).symm)
        (complexEuclideanToReal n x) (complexEuclideanToReal n h),
      complexEuclideanToReal n h⟫_ℝ =
      secondDeriv (phaseQuarticLoss v b) x h := by
  let iso := complexEuclideanToReal n
  let invCLM := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L_real := phaseQuarticLoss v b ∘ iso.symm
  have hinv (z : EuclideanSpace ℂ (Fin n)) : invCLM (iso z) = z := iso.symm_apply_apply z
  have hfderiv_real : fderiv ℝ L_real = fun y ↦
      (fderiv ℝ (phaseQuarticLoss v b) (invCLM y)).comp invCLM :=
    funext fun y ↦ (hasFDerivAt_phaseQuarticLoss_comp_symm_prr v b y).fderiv
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (phaseQuarticLoss v b) :=
    contDiff_iff_contDiffAt.mpr fun y ↦ (analyticAt_phaseQuarticLoss v b y).contDiffAt
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (phaseQuarticLoss v b)) x :=
    ((hsmooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  let post : (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))
      (EuclideanSpace ℂ (Fin n)) ℝ).flip invCLM
  have hfderiv2 : HasFDerivAt (fderiv ℝ L_real)
      (post.comp ((fderiv ℝ (fderiv ℝ (phaseQuarticLoss v b)) x).comp invCLM)) (iso x) := by
    have h1 : HasFDerivAt (fderiv ℝ (phaseQuarticLoss v b))
        (fderiv ℝ (fderiv ℝ (phaseQuarticLoss v b)) x) (invCLM (iso x)) := by
      simpa only [hinv x] using hdiff2.hasFDerivAt
    rw [hfderiv_real]
    exact post.hasFDerivAt.comp (iso x) (h1.comp (iso x) invCLM.hasFDerivAt)
  rw [TauCeti.inner_hessianOperator_left, secondDeriv_def]
  have h2_apply := congrArg (fun g ↦ g (iso h))
    (congrFun (congrArg DFunLike.coe hfderiv2.fderiv) (iso h))
  dsimp only [post] at h2_apply
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, hinv h] at h2_apply
  exact h2_apply

end RealGradientBridges

/-! ### 2. Main Theorems: Candès–Li–Soltanolkotabi (2015) and Sun–Qu–Wright (2018) -/

section MainTheorems

/-- **Wirtinger Flow Local Regularity Condition** (Emmanuel J. Candès, Xiaodong Li, and Mahdi
Soltanolkotabi, *Phase retrieval via Wirtinger flow: theory and algorithms*, IEEE Transactions on
Information Theory, 61(4):1985–2007, 2015, Condition 7.6 and Lemma 7.7): there exist universal
constants $C, \beta_0, C_{\mathrm{prob}} > 0$ such that for all integers $n, m \ge 1$ with
$C n \log n \le m$ and every unit-norm ground-truth signal $x^s \in \mathbb{C}^n$ ($\|x^s\| = 1$),
with probability at least $1 - C_{\mathrm{prob}} / n^2$ under independent standard proper complex
Gaussian measurement vectors $v_1, \dots, v_m \sim \mathcal{CN}(0, I_n)$ and noiseless phaseless
observations $b_k = |\langle v_k, x^s\rangle|$, every vector $x$ in the phase-invariant ball
$\{x : \mathrm{dist}(x, x^s) \le 1/8\}$ and every phase-aligning angle $\varphi \in \mathbb{R}$
with $\|x - e^{i\varphi} x^s\| = \mathrm{dist}(x, x^s)$ satisfies the co-coercive local regularity
inequality
$\frac{1}{8}\mathrm{dist}(x, x^s)^2 + \frac{1}{\beta_0 n}\|\nabla f(x)\|^2 \le
\mathrm{Re}\langle x - e^{i\varphi} x^s, \nabla f(x)\rangle$. -/
theorem candes_wirtinger_local_regularity :
    ∃ C > 0, ∃ β₀ > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
                  ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
                    (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
                        (1 / (β₀ * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
                      (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s,
                        phaseQuarticGrad v b x⟫_ℂ).re} :=
  PaperLib.Optimization.wirtinger_local_regularity_theorem

/-- **Global Benign Second-Order Landscape for Quartic Phase Retrieval** (Ju Sun, Qing Qu, and
John Wright, *A geometric analysis of phase retrieval*, Foundations of Computational Mathematics,
18(5):1131–1198, 2018, Theorem 2.1): there exist universal constants $C, C_{\mathrm{prob}} > 0$
such that for all integers $n, m \ge 1$ with $C n (\log n)^3 \le m$ and every ground-truth signal
$x^s \in \mathbb{C}^n$, with probability at least $1 - C_{\mathrm{prob}} / m$ under independent
standard proper complex Gaussian measurement vectors $v_1, \dots, v_m \sim \mathcal{CN}(0, I_n)$ and
noiseless phaseless observations $b_k = |\langle v_k, x^s\rangle|$, the measurements span
$\mathbb{C}^n$ and every second-order stationary point $x \in \mathbb{C}^n$ of the empirical
quartic loss $f$ recovers $x^s$ up to global phase ($\mathrm{dist}(x, x^s) = 0$). -/
theorem sun_qu_wright_benign_landscape :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                Submodule.span ℂ (Set.range v) = ⊤ ∧
                  ∀ x : EuclideanSpace ℂ (Fin n),
                    fderiv ℝ (phaseQuarticLoss v b) x = 0 →
                    (∀ h : EuclideanSpace ℂ (Fin n),
                      0 ≤ secondDeriv (phaseQuarticLoss v b) x h) →
                    phaseDist x x_s = 0} :=
  PaperLib.Optimization.benign_landscape_theorem

end MainTheorems

/-! ### 3. Standard Corollaries of Candès–Li–Soltanolkotabi (2015) and Sun–Qu–Wright (2018) -/

section RecoveryCorollaries

private lemma phaseDist_wirtingerGrad_cocoercive_step_le {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)
    {x x_s : EuclideanSpace ℂ (Fin n)} {φ β μ : ℝ}
    (hφ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s)
    (hμ0 : 0 ≤ μ) (hμ_le_one : μ ≤ 1) (hμ_β : μ ≤ 2 / β)
    (hreg : (1 / 8 : ℝ) * phaseDist x x_s ^ 2 + (1 / β) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
      (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re) :
    phaseDist x_s (x - μ • phaseQuarticGrad v b x) ≤
      Real.sqrt (1 - μ / 4) * phaseDist x_s x := by
  set z_s := Complex.exp ((φ : ℂ) * Complex.I) • x_s
  set g := phaseQuarticGrad v b x
  have hle : phaseDist x_s (x - μ • g) ≤ ‖(x - z_s) - μ • g‖ := by
    rw [phaseDist_comm, show (x - z_s) - μ • g = (x - μ • g) - z_s by abel, phaseDist_def]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ φ
  have hnorm_sq : ‖(x - z_s) - μ • g‖ ^ 2 =
      phaseDist x_s x ^ 2 - 2 * μ * (⟪x - z_s, g⟫_ℂ).re + μ ^ 2 * ‖g‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, real_smul_euclidean_prr, inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hμ0, RCLike.re_to_complex, Complex.re_ofReal_mul, mul_pow, hφ,
      phaseDist_comm x x_s]
    ring
  have hμ_inv : μ ≤ 2 * (1 / β) := by simpa [div_eq_mul_inv] using hμ_β
  have hg_term : μ ^ 2 * ‖g‖ ^ 2 ≤ 2 * μ * ((1 / β) * ‖g‖ ^ 2) :=
    (by ring : μ ^ 2 * ‖g‖ ^ 2 = μ * μ * ‖g‖ ^ 2).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_inv hμ0) (sq_nonneg ‖g‖)).trans_eq
        (by ring))
  have hreg' : (1 / 8 : ℝ) * phaseDist x_s x ^ 2 + (1 / β) * ‖g‖ ^ 2 ≤ (⟪x - z_s, g⟫_ℂ).re := by
    rwa [phaseDist_comm x_s x]
  have hstep_sq : ‖(x - z_s) - μ • g‖ ^ 2 ≤ (1 - μ / 4) * phaseDist x_s x ^ 2 := by
    linarith [hnorm_sq, hg_term, mul_le_mul_of_nonneg_left hreg' (by positivity : 0 ≤ 2 * μ)]
  have hsq : phaseDist x_s (x - μ • g) ^ 2 ≤ (1 - μ / 4) * phaseDist x_s x ^ 2 :=
    (pow_le_pow_left₀ (phaseDist_nonneg _ _) hle 2).trans hstep_sq
  rw [← Real.sqrt_sq (phaseDist_nonneg x_s (x - μ • g)),
    ← Real.sqrt_sq (phaseDist_nonneg x_s x), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt hsq

private lemma phaseDist_wirtingerFlowIter_unit_of_regularity {m n : ℕ}
    (hn : 1 ≤ n) {v : Fin m → EuclideanSpace ℂ (Fin n)} {b : Fin m → ℝ}
    {x_s x₀ : EuclideanSpace ℂ (Fin n)} {β₀ μ₀ : ℝ}
    (hμ₀0 : 0 ≤ μ₀) (hμ₀_le : μ₀ ≤ min (2 / β₀) 1 / (n : ℝ))
    (hinit : phaseDist x₀ x_s ≤ 1 / 8)
    (hreg : ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
      ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
        (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
            (1 / (β₀ * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
          (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re)
    (t : ℕ) :
    phaseDist x_s (wirtingerFlowIter v b μ₀ x₀ t) ≤
      (1 / 8 : ℝ) * (1 - μ₀ / 4) ^ ((t : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ₀_le_one : μ₀ ≤ 1 :=
    (hμ₀_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le)).trans
      (div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le)
  have hμ_β : μ₀ ≤ 2 / (β₀ * (n : ℝ)) :=
    (hμ₀_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) hn_pos.le)).trans_eq
      (div_div 2 β₀ (n : ℝ))
  have hind : ∀ k : ℕ,
      phaseDist x_s (wirtingerFlowIter v b μ₀ x₀ k) ≤
        (1 / 8 : ℝ) * (Real.sqrt (1 - μ₀ / 4)) ^ k := by
    intro k
    induction k with
    | zero => simpa [wirtingerFlowIter_zero, phaseDist_comm] using hinit
    | succ k ih =>
      have hk_le : phaseDist (wirtingerFlowIter v b μ₀ x₀ k) x_s ≤ 1 / 8 := by
        rw [phaseDist_comm]
        exact ih.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (Real.sqrt_nonneg _)
          ((Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one)))
      obtain ⟨φ, hφ⟩ := exists_phase_norm_sub_eq_phaseDist (wirtingerFlowIter v b μ₀ x₀ k) x_s
      have hcon := phaseDist_wirtingerGrad_cocoercive_step_le v b hφ hμ₀0 hμ₀_le_one hμ_β
        (hreg (wirtingerFlowIter v b μ₀ x₀ k) hk_le φ hφ)
      rw [wirtingerFlowIter_succ]
      refine hcon.trans ?_
      rw [pow_succ', mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
  refine (hind t).trans_eq ?_
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  ring_nf

private lemma isClosed_regularity_event {m n : ℕ} (x_s : EuclideanSpace ℂ (Fin n)) (β₀ : ℝ) :
    IsClosed
      {w : Fin m → Fin n → ℂ |
        let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
        ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
          ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
            (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
                (1 / (β₀ * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
              (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s,
                phaseQuarticGrad v b x⟫_ℂ).re} := by
  have hgrad_cont (x : EuclideanSpace ℂ (Fin n)) : Continuous fun w : Fin m → Fin n → ℂ ↦
      phaseQuarticGrad (fun k ↦ WithLp.toLp 2 (w k))
        (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x := by
    simp only [phaseQuarticGrad_def]; fun_prop
  have hcl (x : EuclideanSpace ℂ (Fin n)) (φ : ℝ) : IsClosed {w : Fin m → Fin n → ℂ |
      (1 / 8 : ℝ) * phaseDist x x_s ^ 2 + (1 / (β₀ * (n : ℝ))) *
          ‖phaseQuarticGrad (fun k ↦ WithLp.toLp 2 (w k))
            (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x‖ ^ 2 ≤
        (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad
          (fun k ↦ WithLp.toLp 2 (w k)) (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x⟫_ℂ).re} :=
    isClosed_le (continuous_const.add (continuous_const.mul ((hgrad_cont x).norm.pow 2)))
      (Complex.continuous_re.comp (continuous_const.inner (hgrad_cont x)))
  convert isClosed_iInter fun x : EuclideanSpace ℂ (Fin n) ↦
    isClosed_iInter fun _ : phaseDist x x_s ≤ 1 / 8 ↦
      isClosed_iInter fun φ : ℝ ↦
        isClosed_iInter fun _ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s ↦
          hcl x φ using 1
  ext w; simp only [Set.mem_iInter, Set.mem_ofPred_eq]

/-- **Wirtinger Flow Convergence for Unit Signals** (Candès–Li–Soltanolkotabi 2015, Thm. 3.3):
with probability at least `1 - C_prob / n ^ 2` when `m ≥ C * n * log n` and `‖x_s‖ = 1`, for every
spectral initializer `x₀` and stepsize `0 ≤ μ₀ ≤ c / n`, Wirtinger Flow satisfies
`phaseDist x_s (wirtingerFlowIter v b μ₀ x₀ t) ≤ (1 / 8) * (1 - μ₀ / 4) ^ (t / 2)` for all `t`. -/
theorem candes_wirtinger_flow_unit :
    ∃ C > 0, ∃ c > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x₀ : EuclideanSpace ℂ (Fin n), IsSpectralInitializer v b x₀ →
                  ∀ μ₀ : ℝ, 0 ≤ μ₀ → μ₀ ≤ c / (n : ℝ) →
                    ∀ t : ℕ, phaseDist x_s (wirtingerFlowIter v b μ₀ x₀ t) ≤
                      (1 / 8 : ℝ) * (1 - μ₀ / 4) ^ ((t : ℝ) / 2)} := by
  obtain ⟨C₁, hC₁, β₀, hβ₀, Cp₁, hCp₁, hreg_prob⟩ := candes_wirtinger_local_regularity
  obtain ⟨C₂, hC₂, Cp₂, hCp₂, hinit_prob⟩ := spectralInit_phaseDist_le_div_eight
  let C : ℝ := max C₁ C₂
  let c : ℝ := min (2 / β₀) 1
  let C_prob : ℝ := Cp₁ + Cp₂
  refine ⟨C, lt_max_of_lt_left hC₁, c, lt_min (by positivity) one_pos, C_prob,
    add_pos hCp₁ hCp₂, fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let P := Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hCm₁ : C₁ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hn_pos.le)
      hlogn_nn).trans hCm
  have hCm₂ : C₂ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hn_pos.le)
      hlogn_nn).trans hCm
  let E₁ : Set (Fin m → Fin n → ℂ) :=
    {w | let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
      let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
      ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
        ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
          (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
              (1 / (β₀ * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
            (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re}
  let E₂ : Set (Fin m → Fin n → ℂ) :=
    {w | ∀ x₀ : EuclideanSpace ℂ (Fin n),
      IsSpectralInitializer (fun k ↦ WithLp.toLp 2 (w k))
        (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x₀ →
      phaseDist x₀ x_s ≤ ‖x_s‖ / 8}
  have hP₁ : 1 - Cp₁ / (n : ℝ) ^ 2 ≤ P.real E₁ := hreg_prob hn hm hCm₁ hxs
  have hP₂ : 1 - Cp₂ / (n : ℝ) ^ 2 ≤ P.real E₂ := hinit_prob hn hm hCm₂ x_s
  have hP_inter : 1 - C_prob / (n : ℝ) ^ 2 ≤ P.real (E₁ ∩ E₂) := by
    have h1 := measureReal_inter_ge_add_sub_one P
      (isClosed_regularity_event x_s β₀).measurableSet E₂
    dsimp only [C_prob]; rw [add_div]; linarith [h1, hP₁, hP₂]
  refine hP_inter.trans (measureReal_mono fun w ⟨hw₁, hw₂⟩ x₀ hx₀ μ₀ hμ₀0 hμ₀_le t ↦ ?_)
  exact phaseDist_wirtingerFlowIter_unit_of_regularity hn hμ₀0 hμ₀_le
    (by simpa [hxs] using hw₂ x₀ hx₀) hw₁ t

private lemma isSpectralInitializer_zero_signal_eq_zero {m n : ℕ}
    {v : Fin m → EuclideanSpace ℂ (Fin n)} {x₀ : EuclideanSpace ℂ (Fin n)}
    (hx₀ : IsSpectralInitializer v 0 x₀) : x₀ = 0 := by
  obtain ⟨u₀, _, _, rfl⟩ := hx₀; simp

private lemma wirtingerFlowIter_zero_signal_eq_zero {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (μ : ℝ) (t : ℕ) :
    wirtingerFlowIter v 0 μ 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wirtingerFlowIter_succ, ih]; simp [phaseQuarticGrad_def]

private lemma phaseDist_wirtingerFlowIter_scale_transfer {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) {x_s x₀ : EuclideanSpace ℂ (Fin n)}
    (hxs : x_s ≠ 0) (hx₀ : IsSpectralInitializer v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) x₀)
    {μ : ℝ} {t : ℕ}
    (hunit : let R := ‖x_s‖; let u_s := (R⁻¹ : ℝ) • x_s
      let b_u := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖; let x₀' := (R⁻¹ : ℝ) • x₀
      phaseDist u_s (wirtingerFlowIter v b_u (μ * R ^ 2) x₀' t) ≤
        (1 / 8 : ℝ) * (1 - (μ * R ^ 2) / 4) ^ ((t : ℝ) / 2)) :
    phaseDist x_s (wirtingerFlowIter v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) μ x₀ t) ≤
      (1 / 8 : ℝ) * (1 - μ * ‖x_s‖ ^ 2 / 4) ^ ((t : ℝ) / 2) * ‖x_s‖ := by
  let R : ℝ := ‖x_s‖
  have hR : 0 < R := norm_pos_iff.mpr hxs
  let u_s : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x_s
  have hxs_eq : x_s = R • u_s := by simp [u_s, smul_smul, mul_inv_cancel₀ hR.ne']
  let b_u : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
  let x₀' : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x₀
  have hx₀_eq : x₀ = R • x₀' := by simp [x₀', smul_smul, mul_inv_cancel₀ hR.ne']
  have hb_eq : (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) = fun k ↦ R * b_u k := by
    ext k; simp only [hxs_eq, real_smul_euclidean_prr R u_s, inner_smul_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR.le, b_u]
  have hiter_eq :
      wirtingerFlowIter v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) μ x₀ t =
        R • wirtingerFlowIter v b_u (μ * R ^ 2) x₀' t := by
    rw [hb_eq, hx₀_eq, ← wirtingerFlowIter_smul_pos v b_u (μ * R ^ 2) x₀' hR t,
      mul_div_cancel_right₀ μ (pow_ne_zero 2 hR.ne')]
  have _ := hx₀
  rw [hiter_eq]
  conv_lhs => rw [hxs_eq]
  rw [phaseDist_smul_real_nonneg_prr hR.le, mul_comm R]
  exact mul_le_mul_of_nonneg_right hunit hR.le

/-- **Scaled Wirtinger Flow Convergence for Arbitrary Signals** (Candès–Li–Soltanolkotabi 2015,
Thm. 3.3): for every ground-truth signal `x_s : EuclideanSpace ℂ (Fin n)` (including `x_s = 0`),
with probability at least `1 - C_prob / n ^ 2` when `m ≥ C * n * log n`, every spectral initializer
`x₀` and stepsize `0 ≤ μ` with `μ * ‖x_s‖ ^ 2 ≤ c / n` yield geometric linear convergence
`phaseDist x_s (wirtingerFlowIter v b μ x₀ t) ≤ (1 / 8) * (1 - μ * ‖x_s‖ ^ 2 / 4) ^ (t / 2) *
‖x_s‖`. -/
theorem candes_wirtinger_flow_scaled :
    ∃ C > 0, ∃ c > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x₀ : EuclideanSpace ℂ (Fin n), IsSpectralInitializer v b x₀ →
                  ∀ μ : ℝ, 0 ≤ μ → μ * ‖x_s‖ ^ 2 ≤ c / (n : ℝ) →
                    ∀ t : ℕ, phaseDist x_s (wirtingerFlowIter v b μ x₀ t) ≤
                      (1 / 8 : ℝ) * (1 - μ * ‖x_s‖ ^ 2 / 4) ^ ((t : ℝ) / 2) * ‖x_s‖} := by
  obtain ⟨C, hC, c, hc, Cp, hCp, hunit⟩ := candes_wirtinger_flow_unit
  refine ⟨C, hC, c, hc, Cp, hCp, fun {n m} hn hm hCm x_s ↦ ?_⟩
  by_cases hxs : x_s = 0
  · subst hxs
    have huniv :
        {w : Fin m → Fin n → ℂ |
          let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
          let b : Fin m → ℝ := fun k ↦ ‖⟪v k, (0 : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
          ∀ x₀ : EuclideanSpace ℂ (Fin n), IsSpectralInitializer v b x₀ →
            ∀ μ : ℝ, 0 ≤ μ → μ * ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2 ≤ c / (n : ℝ) →
              ∀ t : ℕ, phaseDist 0 (wirtingerFlowIter v b μ x₀ t) ≤
                (1 / 8 : ℝ) * (1 - μ * ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2 / 4) ^ ((t : ℝ) / 2) *
                  ‖(0 : EuclideanSpace ℂ (Fin n))‖} = Set.univ := by
      ext w
      simp only [mem_ofPred_eq, mem_univ, iff_true, inner_zero_right, norm_zero]
      intro x₀ hx₀ μ _ _ t
      rw [isSpectralInitializer_zero_signal_eq_zero hx₀,
        show (fun _ : Fin m ↦ (0 : ℝ)) = 0 from rfl, wirtingerFlowIter_zero_signal_eq_zero,
        phaseDist_self]
      simp
    rw [huniv, probReal_univ]; linarith [div_nonneg hCp.le (sq_nonneg (n : ℝ))]
  · let R : ℝ := ‖x_s‖; have hR : 0 < R := norm_pos_iff.mpr hxs
    let u_s : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x_s
    have hu_s : ‖u_s‖ = 1 := by
      dsimp [u_s]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
    have hxs_eq : x_s = R • u_s := by simp [u_s, smul_smul, mul_inv_cancel₀ hR.ne']
    refine (hunit hn hm hCm hu_s).trans (measureReal_mono fun w hw ↦ ?_)
    dsimp only [mem_ofPred_eq] at hw ⊢
    intro x₀ hx₀ μ hμ0 hμ_le t
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    let b_u : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
    let x₀' : EuclideanSpace ℂ (Fin n) := (R⁻¹ : ℝ) • x₀
    have hx₀_eq : x₀ = R • x₀' := by simp [x₀', smul_smul, mul_inv_cancel₀ hR.ne']
    have hb_eq : (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) = fun k ↦ R * b_u k := by
      ext k; simp only [hxs_eq, real_smul_euclidean_prr R u_s, inner_smul_right, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hR.le, b_u]
    have hx₀' : IsSpectralInitializer v b_u x₀' := by
      rw [← isSpectralInitializer_smul_iff_of_pos hR, ← hx₀_eq, ← hb_eq]; exact hx₀
    exact phaseDist_wirtingerFlowIter_scale_transfer v hxs hx₀
      (hw x₀' hx₀' (μ * R ^ 2) (mul_nonneg hμ0 (sq_nonneg R)) hμ_le t)

/-- **Asymptotic Wirtinger Flow Convergence** (Candès–Li–Soltanolkotabi 2015, Thm. 3.3):
extending `candes_wirtinger_flow_scaled` to include `phaseDist x_s (wirtingerFlowIter v b μ x₀ t)`
tending to `0` as `t → ∞` whenever `0 < μ`. -/
theorem candes_wirtinger_flow_tendsto :
    ∃ C > 0, ∃ c > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x₀ : EuclideanSpace ℂ (Fin n), IsSpectralInitializer v b x₀ →
                  ∀ μ : ℝ, 0 ≤ μ → μ * ‖x_s‖ ^ 2 ≤ c / (n : ℝ) →
                    (∀ t : ℕ, phaseDist x_s (wirtingerFlowIter v b μ x₀ t) ≤
                      (1 / 8 : ℝ) * (1 - μ * ‖x_s‖ ^ 2 / 4) ^ ((t : ℝ) / 2) * ‖x_s‖) ∧
                    (0 < μ →
                      Tendsto (fun t ↦ phaseDist x_s (wirtingerFlowIter v b μ x₀ t))
                        atTop (𝓝 0))} := by
  obtain ⟨C, hC, c₀, hc₀, Cp, hCp, hscaled⟩ := candes_wirtinger_flow_scaled
  let c : ℝ := min c₀ 1
  refine ⟨C, hC, c, lt_min hc₀ one_pos, Cp, hCp, fun {n m} hn hm hCm x_s ↦ ?_⟩
  refine (hscaled hn hm hCm x_s).trans (measureReal_mono fun w hw ↦ ?_)
  dsimp only [mem_ofPred_eq] at hw ⊢
  intro x₀ hx₀ μ hμ0 hμ_le
  have hμ_le₀ : μ * ‖x_s‖ ^ 2 ≤ c₀ / (n : ℝ) :=
    hμ_le.trans (div_le_div_of_nonneg_right (min_le_left c₀ 1) (Nat.cast_nonneg n))
  have hbd := hw x₀ hx₀ μ hμ0 hμ_le₀
  refine ⟨hbd, fun hμ_pos ↦ ?_⟩
  by_cases hxs : x_s = 0
  · subst hxs
    have ht0 : (fun t ↦ phaseDist 0 (wirtingerFlowIter (fun k ↦ WithLp.toLp 2 (w k))
        (fun k ↦ ‖⟪WithLp.toLp 2 (w k), 0⟫_ℂ‖) μ x₀ t)) = fun _ ↦ 0 := funext fun t ↦
      le_antisymm (by simpa using hbd t) (phaseDist_nonneg _ _)
    rw [ht0]; exact tendsto_const_nhds
  · have hxs_pos : 0 < ‖x_s‖ := norm_pos_iff.mpr hxs
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hμR_pos : 0 < μ * ‖x_s‖ ^ 2 := mul_pos hμ_pos (sq_pos_of_pos hxs_pos)
    have hμR_le1 : μ * ‖x_s‖ ^ 2 ≤ 1 := by
      have h1 : c / (n : ℝ) ≤ 1 / (n : ℝ) :=
        div_le_div_of_nonneg_right (min_le_right c₀ 1) (Nat.cast_nonneg n)
      have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 (by positivity)
      exact hμ_le.trans (h1.trans h2)
    let a : ℝ := 1 - μ * ‖x_s‖ ^ 2 / 4
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a < 1 := by dsimp [a]; linarith
    let q : ℝ := Real.sqrt a
    have hq1 : q < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_lt_sqrt ha0 ha1
    have hpow_eq (t : ℕ) : a ^ ((t : ℝ) / 2) = q ^ t := by
      dsimp only [q]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha0]; ring_nf
    have htend_rhs : Tendsto (fun t : ℕ ↦ (1 / 8 : ℝ) * q ^ t * ‖x_s‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg a) hq1).const_mul
        (1 / 8 : ℝ)).mul_const ‖x_s‖
    exact squeeze_zero (fun t ↦ phaseDist_nonneg _ _)
      (fun t ↦ (hbd t).trans_eq (by rw [hpow_eq t])) htend_rhs

/-- **Global Random-Initialization Gradient Descent Recovery** (Sun–Qu–Wright 2018, Thm. 2.1):
for every `x_s : EuclideanSpace ℂ (Fin n)` with `m ≥ C * n * (Real.log n) ^ 3` (`1 ≤ n, 1 ≤ m`),
with probability at least `1 - C_prob / m`, there exists `μ₀ > 0` such that for all `μ ∈ (0, μ₀)`,
every `x₀ ∈ Metric.ball 0 1` converges to a first-order stationary point of `phaseQuarticLoss v b`,
and Lebesgue-almost every `x₀ ∈ Metric.ball 0 1` satisfies
`phaseDist x_s (wirtingerFlowIter v b μ x₀ t) → 0` as `t → ∞`. -/
theorem sun_qu_wright_gradient_descent_recovery :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
                  (∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
                    ∃ x_star : EuclideanSpace ℂ (Fin n),
                      Tendsto (wirtingerFlowIter v b μ x₀) atTop (𝓝 x_star) ∧
                      fderiv ℝ (phaseQuarticLoss v b) x_star = 0) ∧
                  (volume : Measure (EuclideanSpace ℂ (Fin n)))
                    {x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 |
                      ¬ Tendsto (fun t ↦ phaseDist x_s (wirtingerFlowIter v b μ x₀ t))
                        atTop (𝓝 0)} = 0} := by
  obtain ⟨C, hC, Cp, hCp, hsqw⟩ := sun_qu_wright_benign_landscape
  refine ⟨C, hC, Cp, hCp, fun {n m} hn hm hCm x_s ↦ ?_⟩
  refine (hsqw hn hm hCm x_s).trans (measureReal_mono fun w ⟨hspan, hno_bad⟩ ↦ ?_)
  dsimp only [mem_ofPred_eq]
  let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
  let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
  let iso := complexEuclideanToReal n
  let invCLM := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L_real : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ := phaseQuarticLoss v b ∘ iso.symm
  have hcoerc : Tendsto (phaseQuarticLoss v b) (cocompact (EuclideanSpace ℂ (Fin n))) atTop :=
    tendsto_phaseQuarticLoss_cocompact_atTop hm hspan b
  obtain ⟨μ₀_r, hμ₀_r, hgd⟩ :=
    exists_stepsize_secondOrder_gradientDescentIter_euclidean_complex n
      (analyticAt_phaseQuarticLoss_comp_complexEuclideanToReal_symm v b) hcoerc
  refine ⟨2 * μ₀_r, by positivity, fun μ ⟨hμ0, hμ_lt⟩ ↦ ?_⟩
  obtain ⟨hconv, hnull⟩ := hgd (μ / 2) ⟨by positivity, by linarith⟩
  have hlim_eq_of {x₀ x_star : EuclideanSpace ℂ (Fin n)}
      (hwf : Tendsto (wirtingerFlowIter v b μ x₀) atTop (𝓝 x_star)) :
      limUnder atTop (gradientDescentIter L_real (μ / 2) (iso x₀)) = iso x_star := by
    have hiter_eq : (fun t ↦ iso.symm (gradientDescentIter L_real (μ / 2) (iso x₀) t)) =
        wirtingerFlowIter v b μ x₀ :=
      funext (complexEuclideanToReal_symm_gradientDescentIter_eq_wirtingerFlowIter v b μ x₀)
    have h1 := (iso.continuous.tendsto x_star).comp hwf
    exact (by simpa only [Function.comp_def, ← hiter_eq, iso.apply_symm_apply] using h1 :
      Tendsto (gradientDescentIter L_real (μ / 2) (iso x₀)) atTop (𝓝 (iso x_star))).limUnder_eq
  have hlim_first : ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ x_star : EuclideanSpace ℂ (Fin n),
        Tendsto (wirtingerFlowIter v b μ x₀) atTop (𝓝 x_star) ∧
        fderiv ℝ (phaseQuarticLoss v b) x_star = 0 := by
    intro x₀ hx₀
    obtain ⟨⟨x_star, hx_lim⟩, _, hgrad⟩ := hconv x₀ hx₀
    have hiter_eq : (fun t ↦ iso.symm (gradientDescentIter L_real (μ / 2) (iso x₀) t)) =
        wirtingerFlowIter v b μ x₀ :=
      funext (complexEuclideanToReal_symm_gradientDescentIter_eq_wirtingerFlowIter v b μ x₀)
    have hwf_lim : Tendsto (wirtingerFlowIter v b μ x₀) atTop (𝓝 x_star) := by
      dsimp only [L_real, iso] at hiter_eq; rwa [← hiter_eq]
    rw [hlim_eq_of hwf_lim] at hgrad
    have hfderiv_zero : fderiv ℝ (phaseQuarticLoss v b) x_star = 0 := by
      ext h
      have h1' : (starRingEnd ℝ) (fderiv ℝ L_real (iso x_star) (iso h)) =
          ⟪iso h, gradient L_real (iso x_star)⟫_ℝ := inner_gradient_right.symm
      rw [conj_trivial, hgrad, inner_zero_right] at h1'
      have hfd := (hasFDerivAt_phaseQuarticLoss_comp_symm_prr v b (iso x_star)).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply,
        show invCLM (iso x_star) = x_star from iso.symm_apply_apply x_star,
        show invCLM (iso h) = h from iso.symm_apply_apply h] at h1'
      exact h1'
    exact ⟨x_star, hwf_lim, hfderiv_zero⟩
  refine ⟨hlim_first, ?_⟩
  let Badℂ : Set (EuclideanSpace ℂ (Fin n)) :=
    {x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 |
      ¬ Tendsto (fun t ↦ phaseDist x_s (wirtingerFlowIter v b μ x₀ t)) atTop (𝓝 0)}
  let BadHess : Set (EuclideanSpace ℂ (Fin n)) :=
    {x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 |
      ¬ ∀ u : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        0 ≤ ⟪TauCeti.hessianOperator L_real
          (limUnder atTop (gradientDescentIter L_real (μ / 2) (iso x₀))) u, u⟫_ℝ}
  have hsub : Badℂ ⊆ BadHess := by
    intro x₀ ⟨hx₀_ball, hnot⟩
    refine ⟨hx₀_ball, fun hhess ↦ hnot ?_⟩
    obtain ⟨x_star, hwf_lim, hfderiv⟩ := hlim_first x₀ hx₀_ball
    have hcurv : ∀ h : EuclideanSpace ℂ (Fin n), 0 ≤ secondDeriv (phaseQuarticLoss v b) x_star h :=
      fun h ↦ by
        rw [← inner_hessianOperator_comp_complexEuclideanToReal_symm v b x_star h]
        simpa only [hlim_eq_of hwf_lim] using hhess (iso h)
    have hdist0 : phaseDist x_star x_s = 0 := hno_bad x_star hfderiv hcurv
    have hnorm_lim : Tendsto (fun t ↦ ‖x_star - wirtingerFlowIter v b μ x₀ t‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := x_star)).sub hwf_lim).norm
    refine squeeze_zero (fun t ↦ phaseDist_nonneg _ _) (fun t ↦ ?_) hnorm_lim
    calc phaseDist x_s (wirtingerFlowIter v b μ x₀ t)
        ≤ phaseDist x_s x_star + phaseDist x_star (wirtingerFlowIter v b μ x₀ t) :=
          phaseDist_triangle _ _ _
      _ = phaseDist x_star (wirtingerFlowIter v b μ x₀ t) := by
          rw [phaseDist_comm x_s x_star, hdist0, zero_add]
      _ ≤ ‖x_star - wirtingerFlowIter v b μ x₀ t‖ := phaseDist_le_norm_sub _ _
  have : (Measure.map iso.symm
      (volume : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)))).IsAddHaarMeasure :=
    iso.symm.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  exact (Measure.absolutelyContinuous_isAddHaarMeasure
    (volume : Measure (EuclideanSpace ℂ (Fin n))) _) (measure_mono_null hsub hnull)

/-- **Global Random-Initialization Recovery with `1 - O(1/n)` Probability** (Sun–Qu–Wright 2018,
Thm. 2.1): replacing the `1 - C_prob / m` tail bound in `sun_qu_wright_gradient_descent_recovery`
with `1 - C_prob' / n`. -/
theorem sun_qu_wright_gradient_descent_recovery_prob_n :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ x_s : EuclideanSpace ℂ (Fin n),
          1 - C_prob / (n : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
                  (∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
                    ∃ x_star : EuclideanSpace ℂ (Fin n),
                      Tendsto (wirtingerFlowIter v b μ x₀) atTop (𝓝 x_star) ∧
                      fderiv ℝ (phaseQuarticLoss v b) x_star = 0) ∧
                  (volume : Measure (EuclideanSpace ℂ (Fin n)))
                    {x₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 |
                      ¬ Tendsto (fun t ↦ phaseDist x_s (wirtingerFlowIter v b μ x₀ t))
                        atTop (𝓝 0)} = 0} := by
  obtain ⟨C, hC, Cp, hCp, hrec⟩ := sun_qu_wright_gradient_descent_recovery
  let C_prob' : ℝ := max 1 (Cp / (C * (Real.log 2) ^ 3))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_prob'_pos : 0 < C_prob' := lt_max_of_lt_left one_pos
  refine ⟨C, hC, C_prob', hC_prob'_pos, fun {n m} hn hm hCm x_s ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hle0 : 1 - C_prob' / ((1 : ℕ) : ℝ) ≤ 0 := by
      have h1 : 1 ≤ C_prob' := le_max_left _ _
      simp only [Nat.cast_one, div_one]
      linarith
    exact hle0.trans measureReal_nonneg
  · have hlog_le : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hm_lb : C * (Real.log 2) ^ 3 * (n : ℝ) ≤ (m : ℝ) := by
      have hpow : (Real.log 2) ^ 3 ≤ (Real.log n) ^ 3 :=
        pow_le_pow_left₀ hlog2_pos.le hlog_le 3
      calc C * (Real.log 2) ^ 3 * (n : ℝ)
          = C * (n : ℝ) * (Real.log 2) ^ 3 := by ring
        _ ≤ C * (n : ℝ) * (Real.log n) ^ 3 := by gcongr
        _ ≤ (m : ℝ) := hCm
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdenom_pos : 0 < C * (Real.log 2) ^ 3 * (n : ℝ) := by positivity
    have htail_le : Cp / (m : ℝ) ≤ C_prob' / (n : ℝ) := by
      have h1 : Cp / (m : ℝ) ≤ Cp / (C * (Real.log 2) ^ 3 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hCp.le hdenom_pos hm_lb
      have h2 : Cp / (C * (Real.log 2) ^ 3 * (n : ℝ)) =
          (Cp / (C * (Real.log 2) ^ 3)) / (n : ℝ) := by ring
      have h3 : (Cp / (C * (Real.log 2) ^ 3)) / (n : ℝ) ≤ C_prob' / (n : ℝ) :=
        div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le
      linarith
    exact (by linarith : 1 - C_prob' / (n : ℝ) ≤ 1 - Cp / (m : ℝ)).trans (hrec hn hm hCm x_s)

end RecoveryCorollaries

/-! ### 4. Unconditional Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseAndSharpness

private lemma fin_one_norm_zero_eq (z : EuclideanSpace ℂ (Fin 1)) : ‖z 0‖ = ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg z), PiLp.norm_sq_eq_of_L2, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]

private lemma fin_one_coord_moments_prr :
    let μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
    (Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) μ ∧
      ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ = 1) ∧
    (Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 4) μ ∧
      ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 4 ∂μ = 2) ∧
    (Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 8) μ ∧
      ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 8 ∂μ = 24) := by
  let μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hsingle (z : Fin 1 → ℂ) : ‖⟪e₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 = ‖z 0‖ ^ 2 := by
    simp [e₀, PiLp.inner_apply, PiLp.single_apply]
  have hpow (k : ℕ) (z : Fin 1 → ℂ) : (‖⟪e₀, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ k = ‖z 0‖ ^ (2 * k) := by
    rw [hsingle, ← pow_mul]
  have hm₁ := norm_inner_even_pow_gaussian he₀ 1
  have hm₂ := norm_inner_even_pow_gaussian he₀ 2
  have hm₄ := norm_inner_even_pow_gaussian he₀ 4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [hpow 1] using hm₁.1
  · simpa only [hpow 1] using hm₁.2.trans (by norm_num)
  · simpa only [hpow 2] using hm₂.1
  · simpa only [hpow 2] using hm₂.2.trans (by norm_num)
  · simpa only [hpow 4] using hm₄.1
  · simpa only [hpow 4] using hm₄.2.trans (by norm_num)

private lemma phaseDist_fin_one_eq_abs_norm_sub {x y : EuclideanSpace ℂ (Fin 1)} :
    phaseDist x y = |‖x‖ - ‖y‖| := by
  rw [phaseDist_eq_sqrt]
  have hinner : ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by
    simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, norm_mul, Complex.norm_conj, fin_one_norm_zero_eq]; ring
  rw [hinner, show ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖) = (‖x‖ - ‖y‖) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

private lemma fin_one_eq_norm_smul_phase_of_phaseDist {x x_s : EuclideanSpace ℂ (Fin 1)}
    (hxs : ‖x_s‖ = 1) {φ : ℝ}
    (hφ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s) :
    x = ‖x‖ • (Complex.exp ((φ : ℂ) * Complex.I) • x_s) := by
  let u : EuclideanSpace ℂ (Fin 1) := Complex.exp ((φ : ℂ) * Complex.I) • x_s
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hxs]
  have hu0_norm : ‖u 0‖ = 1 := (fin_one_norm_zero_eq u).trans hu_norm
  have hsq : ‖x - u‖ ^ 2 = phaseDist x x_s ^ 2 := by rw [hφ]
  rw [phaseDist_sq, @norm_sub_sq ℂ, hu_norm, hxs, RCLike.re_to_complex] at hsq
  have hre : (⟪x, u⟫_ℂ).re = ‖⟪x, x_s⟫_ℂ‖ := by linarith
  have hnorm_inner : ‖⟪x, u⟫_ℂ‖ = ‖⟪x, x_s⟫_ℂ‖ := by
    dsimp only [u]; rw [inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have him : (⟪x, u⟫_ℂ).im = 0 := by
    have h1 : (⟪x, u⟫_ℂ).re ^ 2 + (⟪x, u⟫_ℂ).im ^ 2 = ‖⟪x, u⟫_ℂ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre, hnorm_inner] at h1; exact sq_eq_zero_iff.mp (by linarith)
  have hinner_val : ⟪x, u⟫_ℂ = ((‖x 0‖ : ℝ) : ℂ) := by
    have hre_nn : 0 ≤ (⟪x, u⟫_ℂ).re := hre ▸ norm_nonneg _
    have hmod : ‖⟪x, u⟫_ℂ‖ = ‖x 0‖ := by
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, norm_mul, Complex.norm_conj, hu0_norm, one_mul]
    apply Complex.ext
    · rw [Complex.ofReal_re, ← hmod, ← Real.sqrt_sq hre_nn]
      have hsq_re : (⟪x, u⟫_ℂ).re ^ 2 = ‖⟪x, u⟫_ℂ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
      rw [hsq_re, Real.sqrt_sq (norm_nonneg _)]
    · rw [Complex.ofReal_im, him]
  ext i; rcases Subsingleton.elim i 0 with rfl
  have hmul : star (x 0) * u 0 = ((‖x 0‖ : ℝ) : ℂ) := by
    simpa only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, Complex.star_def, mul_comm] using hinner_val
  have hstar : x 0 * star (u 0) = ((‖x 0‖ : ℝ) : ℂ) := by
    have h1 := congrArg star hmul
    rw [star_mul, star_star, mul_comm, Complex.star_def, Complex.conj_ofReal] at h1; exact h1
  have hu_unit : star (u 0) * u 0 = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hu0_norm]; simp
  calc x 0 = x 0 * (star (u 0) * u 0) := by rw [hu_unit, mul_one]
    _ = (x 0 * star (u 0)) * u 0 := by ring
    _ = ((‖x 0‖ : ℝ) : ℂ) * u 0 := by rw [hstar]
    _ = (‖x‖ • u) 0 := by rw [← fin_one_norm_zero_eq x]; exact Complex.real_smul.symm

private lemma phaseQuarticGrad_fin_one_unit {m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin 1)) {x_s : EuclideanSpace ℂ (Fin 1)} (hxs : ‖x_s‖ = 1)
    {r : ℝ} {u : EuclideanSpace ℂ (Fin 1)} (hu : ‖u‖ = 1) :
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    let S4 : ℝ := (1 / (m : ℝ)) * ∑ k : Fin m, ‖v k 0‖ ^ 4
    phaseQuarticGrad v b (r • u) = (S4 * (r ^ 2 - 1) * r) • u := by
  intro b S4
  have hu0_norm : ‖u 0‖ = 1 := (fin_one_norm_zero_eq u).trans hu
  have hxs0_norm : ‖x_s 0‖ = 1 := (fin_one_norm_zero_eq x_s).trans hxs
  ext i; rcases Subsingleton.elim i 0 with rfl
  rw [phaseQuarticGrad_def, real_smul_euclidean_prr, real_smul_euclidean_prr]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Complex.real_smul]
  have hterm (k : Fin m) :
      ((‖⟪v k, (r : ℂ) • u⟫_ℂ‖ ^ 2 - (b k) ^ 2 : ℝ) : ℂ) * (⟪v k, (r : ℂ) • u⟫_ℂ * v k 0) =
        ((‖v k 0‖ ^ 4 : ℝ) : ℂ) * ((((r ^ 2 - 1) * r : ℝ) : ℂ) * u 0) := by
    have hv_u : ⟪v k, (r : ℂ) • u⟫_ℂ = star (v k 0) * ((r : ℂ) * u 0) := by
      simp [PiLp.inner_apply, RCLike.inner_apply]; ring
    have hnorm_vu : ‖⟪v k, (r : ℂ) • u⟫_ℂ‖ ^ 2 = ‖v k 0‖ ^ 2 * r ^ 2 := by
      rw [hv_u, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, hu0_norm,
        mul_one, mul_pow, sq_abs]
    have hbk : (b k) ^ 2 = ‖v k 0‖ ^ 2 := by
      dsimp only [b]; simp [PiLp.inner_apply, RCLike.inner_apply, hxs0_norm]
    have hvv : star (v k 0) * v k 0 = ((‖v k 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hv_prod : star (v k 0) * ((r : ℂ) * u 0) * v k 0 =
        ((‖v k 0‖ ^ 2 * r : ℝ) : ℂ) * u 0 := by
      calc star (v k 0) * ((r : ℂ) * u 0) * v k 0
          = (star (v k 0) * v k 0) * ((r : ℂ) * u 0) := by ring
        _ = ((‖v k 0‖ ^ 2 * r : ℝ) : ℂ) * u 0 := by rw [hvv]; push_cast; ring
    rw [hnorm_vu, hbk, hv_u, hv_prod]; push_cast; ring
  have hsum : (∑ k : Fin m, ((‖⟪v k, (r : ℂ) • u⟫_ℂ‖ ^ 2 - (b k) ^ 2 : ℝ) : ℂ) *
      (⟪v k, (r : ℂ) • u⟫_ℂ * v k 0)) =
      (((∑ k : Fin m, ‖v k 0‖ ^ 4) : ℝ) : ℂ) * ((((r ^ 2 - 1) * r : ℝ) : ℂ) * u 0) := by
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [hsum]; dsimp only [S4]; push_cast; ring

/-- **Unconditional `n = 1` Wirtinger Local Regularity**: for every `m ≥ 1` and every unit signal
`x_s ∈ ℂ¹`, the Candès–Li–Soltanolkotabi co-coercive local regularity condition holds with
`β₀ = 162` with probability at least `1 - 11 / m` under standard Lean axioms. -/
theorem wirtinger_local_regularity_fin_one {m : ℕ} (hm : 1 ≤ m)
    {x_s : EuclideanSpace ℂ (Fin 1)} (hxs : ‖x_s‖ = 1) :
    1 - 11 / (m : ℝ) ≤
      (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).real
        {w : Fin m → Fin 1 → ℂ |
          let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
          let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
          ∀ x : EuclideanSpace ℂ (Fin 1), phaseDist x x_s ≤ 1 / 8 →
            ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
              (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
                  (1 / 162 : ℝ) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
                (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re} := by
  let μ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  obtain ⟨_, ⟨hm4_int, hm4_mean⟩, ⟨hm8_int, hm8_mean⟩⟩ := fin_one_coord_moments_prr
  have hm8_sq : Integrable (fun z : Fin 1 → ℂ ↦ (‖z 0‖ ^ 4) ^ 2) μ := by
    simpa only [show ∀ r : ℝ, (r ^ 4) ^ 2 = r ^ 8 from fun _ ↦ by ring] using hm8_int
  have hch := chebyshev_avg_pi μ hm hm4_int.aestronglyMeasurable hm8_sq
    (by norm_num : (0 : ℝ) < 3 / 2)
  rw [hm4_mean, show ∫ z : Fin 1 → ℂ, (‖z 0‖ ^ 4) ^ 2 ∂μ = 24 by
    simpa only [show ∀ r : ℝ, (r ^ 4) ^ 2 = r ^ 8 from fun _ ↦ by ring] using hm8_mean] at hch
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbad_le : P.real {w : Fin m → Fin 1 → ℂ |
      3 / 2 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 4 - 2|} ≤ 11 / (m : ℝ) :=
    hch.trans (by
      rw [show (24 : ℝ) / ((m : ℝ) * (3 / 2) ^ 2) = (32 / 3 : ℝ) / (m : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hm_pos.le)
  have hcov : ∀ w : Fin m → Fin 1 → ℂ, w ∈ {w : Fin m → Fin 1 → ℂ |
        let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
        ∀ x : EuclideanSpace ℂ (Fin 1), phaseDist x x_s ≤ 1 / 8 →
          ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
            (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
                (1 / 162 : ℝ) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
              (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re} ∨
      w ∈ {w : Fin m → Fin 1 → ℂ |
        3 / 2 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 4 - 2|} := by
    intro w
    by_cases hw : 3 / 2 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 4 - 2|
    · exact Or.inr hw
    · refine Or.inl ?_; push Not at hw
      let S4 : ℝ := (1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 4
      have hS4_lb : 1 / 2 < S4 := by linarith [(abs_lt.mp hw).1]
      have hS4_ub : S4 < 7 / 2 := by linarith [(abs_lt.mp hw).2]
      intro x hx_dist φ hφ
      let u : EuclideanSpace ℂ (Fin 1) := Complex.exp ((φ : ℂ) * Complex.I) • x_s
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hxs]
      let r : ℝ := ‖x‖
      have hx_eq : x = r • u := fin_one_eq_norm_smul_phase_of_phaseDist hxs hφ
      have hdist_r : phaseDist x x_s = |r - 1| := by rw [phaseDist_fin_one_eq_abs_norm_sub, hxs]
      have hr_bd : |r - 1| ≤ 1 / 8 := hdist_r ▸ hx_dist
      have hr_lb : 7 / 8 ≤ r := by linarith [(abs_le.mp hr_bd).1]
      have hr_ub : r ≤ 9 / 8 := by linarith [(abs_le.mp hr_bd).2]
      have hgrad_eq : phaseQuarticGrad (fun k ↦ WithLp.toLp 2 (w k))
          (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x = (S4 * (r ^ 2 - 1) * r) • u := by
        simpa only [← hx_eq] using
          phaseQuarticGrad_fin_one_unit (fun k ↦ WithLp.toLp 2 (w k)) hxs (r := r) hu_norm
      have hdiff_eq : x - u = (r - 1) • u := by rw [hx_eq, sub_smul, one_smul]
      rw [hdiff_eq, hgrad_eq, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs,
        real_smul_euclidean_prr, real_smul_euclidean_prr, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
      have hre_id : (((r - 1 : ℝ) : ℂ) * (((S4 * (r ^ 2 - 1) * r : ℝ) : ℂ))).re =
          (S4 * (r * (r + 1))) * (r - 1) ^ 2 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [huu, mul_one, hre_id, hdist_r, sq_abs,
        show (S4 * (r ^ 2 - 1) * r) ^ 2 = (S4 * (r * (r + 1))) ^ 2 * (r - 1) ^ 2 by ring]
      have hr2_lb : 105 / 64 ≤ r * (r + 1) := by nlinarith
      have hr2_ub : r * (r + 1) ≤ 153 / 64 := by nlinarith
      have htc_lb : 105 / 128 ≤ S4 * (r * (r + 1)) := by nlinarith
      have htc_ub : S4 * (r * (r + 1)) ≤ 9 := by nlinarith
      have htc_sq : (S4 * (r * (r + 1))) ^ 2 ≤ 81 := by nlinarith
      have hcoef : (1 / 8 : ℝ) + (1 / 162 : ℝ) * (S4 * (r * (r + 1))) ^ 2 ≤
          S4 * (r * (r + 1)) := by linarith
      exact (by ring : (1 / 8 : ℝ) * (r - 1) ^ 2 +
        (1 / 162 : ℝ) * ((S4 * (r * (r + 1))) ^ 2 * (r - 1) ^ 2) =
        ((1 / 8 : ℝ) + (1 / 162 : ℝ) * (S4 * (r * (r + 1))) ^ 2) * (r - 1) ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg (r - 1)))
  have h1 : (1 : ℝ) ≤ P.real _ + P.real {w : Fin m → Fin 1 → ℂ |
      3 / 2 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 4 - 2|} :=
    (probReal_univ (μ := P)).symm.trans_le
      ((measureReal_mono fun w _ ↦ hcov w).trans (measureReal_union_le _ _))
  linarith

/-- **Unconditional `n = 1` Wirtinger Flow Convergence**: for every `m ≥ 1` and every signal
`x_s ∈ ℂ¹`, with probability at least `1 - 43 / m`, every spectral initializer `x₀` and stepsize
`μ ≥ 0` with `μ * ‖x_s‖ ^ 2 ≤ 1 / 324` yield
`phaseDist x_s (wirtingerFlowIter v b μ x₀ t) ≤ (1 / 8) * (1 - μ * ‖x_s‖ ^ 2 / 4) ^ (t / 2) * ‖x_s‖`
for all `t : ℕ`. -/
theorem wirtingerFlow_fin_one_convergence {m : ℕ} (hm : 1 ≤ m)
    (x_s : EuclideanSpace ℂ (Fin 1)) :
    1 - 43 / (m : ℝ) ≤
      (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).real
        {w : Fin m → Fin 1 → ℂ |
          let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
          let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
          ∀ x₀ : EuclideanSpace ℂ (Fin 1), IsSpectralInitializer v b x₀ →
            ∀ μ : ℝ, 0 ≤ μ → μ * ‖x_s‖ ^ 2 ≤ 1 / 324 →
              ∀ t : ℕ, phaseDist x_s (wirtingerFlowIter v b μ x₀ t) ≤
                (1 / 8 : ℝ) * (1 - μ * ‖x_s‖ ^ 2 / 4) ^ ((t : ℝ) / 2) * ‖x_s‖} := by
  let μ_g := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ_g)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hxs : x_s = 0
  · subst hxs
    have huniv : {w : Fin m → Fin 1 → ℂ |
        let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, (0 : EuclideanSpace ℂ (Fin 1))⟫_ℂ‖
        ∀ x₀ : EuclideanSpace ℂ (Fin 1), IsSpectralInitializer v b x₀ →
          ∀ μ : ℝ, 0 ≤ μ → μ * ‖(0 : EuclideanSpace ℂ (Fin 1))‖ ^ 2 ≤ 1 / 324 →
            ∀ t : ℕ, phaseDist 0 (wirtingerFlowIter v b μ x₀ t) ≤
              (1 / 8 : ℝ) * (1 - μ * ‖(0 : EuclideanSpace ℂ (Fin 1))‖ ^ 2 / 4) ^ ((t : ℝ) / 2) *
                ‖(0 : EuclideanSpace ℂ (Fin 1))‖} = Set.univ := by
      ext w; simp only [mem_ofPred_eq, mem_univ, iff_true, inner_zero_right, norm_zero]
      intro x₀ hx₀ μ _ _ t
      rw [isSpectralInitializer_zero_signal_eq_zero hx₀,
        show (fun _ : Fin m ↦ (0 : ℝ)) = 0 from rfl, wirtingerFlowIter_zero_signal_eq_zero,
        phaseDist_self]; simp
    rw [huniv, probReal_univ]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 43) hm_pos.le]
  · let R : ℝ := ‖x_s‖; have hR : 0 < R := norm_pos_iff.mpr hxs
    let u_s : EuclideanSpace ℂ (Fin 1) := (R⁻¹ : ℝ) • x_s
    have hu_s : ‖u_s‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
    have hxs_eq : x_s = R • u_s := by simp [u_s, smul_smul, mul_inv_cancel₀ hR.ne']
    let E₁ : Set (Fin m → Fin 1 → ℂ) :=
      {w | let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
        ∀ x : EuclideanSpace ℂ (Fin 1), phaseDist x u_s ≤ 1 / 8 →
          ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • u_s‖ = phaseDist x u_s →
            (1 / 8 : ℝ) * phaseDist x u_s ^ 2 +
                (1 / 162 : ℝ) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
              (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • u_s, phaseQuarticGrad v b x⟫_ℂ).re}
    have hP₁ : 1 - 11 / (m : ℝ) ≤ P.real E₁ := wirtinger_local_regularity_fin_one hm hu_s
    let E₂ : Set (Fin m → Fin 1 → ℂ) :=
      {w | |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2 - 1| < 1 / 5}
    have hP₂ : 1 - 25 / (m : ℝ) ≤ P.real E₂ := by
      obtain ⟨⟨hm1_int, hm1_mean⟩, ⟨hm2_int, hm2_mean⟩, _⟩ := fin_one_coord_moments_prr
      let f_c : (Fin 1 → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2 - 1
      have hf_int : Integrable f_c μ_g := hm1_int.sub (integrable_const 1)
      have hsq_eq : (fun z : Fin 1 → ℂ ↦ (f_c z) ^ 2) =
          fun z ↦ (‖z 0‖ ^ 4 - 2 * ‖z 0‖ ^ 2) + 1 := by ext z; dsimp only [f_c]; ring
      have h1_int : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 4 - 2 * ‖z 0‖ ^ 2) μ_g :=
        hm2_int.sub (hm1_int.const_mul 2)
      have hf_sq_int : Integrable (fun z ↦ (f_c z) ^ 2) μ_g :=
        hsq_eq ▸ h1_int.add (integrable_const 1)
      have hf_mean : ∫ z, f_c z ∂μ_g = 0 := by
        dsimp only [f_c]
        rw [integral_sub hm1_int (integrable_const 1), hm1_mean, integral_const, smul_eq_mul,
          probReal_univ, one_mul, sub_self]
      have hf_sq_mean : ∫ z, (f_c z) ^ 2 ∂μ_g = 1 := by
        rw [hsq_eq, integral_add h1_int (integrable_const 1),
          integral_sub hm2_int (hm1_int.const_mul 2), integral_const_mul, hm2_mean, hm1_mean,
          integral_const, smul_eq_mul, probReal_univ]; norm_num
      have hch := chebyshev_avg_pi μ_g hm hf_int.aestronglyMeasurable hf_sq_int
        (by norm_num : (0 : ℝ) < 1 / 5)
      rw [hf_mean, hf_sq_mean] at hch
      have havg_eq (w : Fin m → Fin 1 → ℂ) : (1 / (m : ℝ)) * ∑ k : Fin m, f_c (w k) - 0 =
            (1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2 - 1 := by
        simp only [f_c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, sub_zero]
        rw [one_div, inv_mul_cancel₀ hm_pos.ne']
      simp_rw [havg_eq] at hch
      have hbad : P.real {w : Fin m → Fin 1 → ℂ |
          1 / 5 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2 - 1|} ≤ 25 / (m : ℝ) :=
        hch.trans_eq (by ring)
      have h1 : (1 : ℝ) ≤ P.real E₂ + P.real {w : Fin m → Fin 1 → ℂ |
          1 / 5 ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2 - 1|} :=
        (probReal_univ (μ := P)).symm.trans_le ((measureReal_mono fun w _ ↦ by
          simpa only [E₂, mem_ofPred_eq, Set.mem_union] using
            lt_or_ge |(1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2 - 1| (1 / 5)).trans
          (measureReal_union_le _ _))
      linarith
    have hE₁_closed : IsClosed E₁ := by
      convert isClosed_regularity_event (m := m) u_s 162
      simp only [Nat.cast_one, mul_one]
    have hP_inter : 1 - 43 / (m : ℝ) ≤ P.real (E₁ ∩ E₂) := by
      have h1 := measureReal_inter_ge_add_sub_one P hE₁_closed.measurableSet E₂
      have hle_m : 36 / (m : ℝ) ≤ 43 / (m : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hm_pos.le
      have hsum_eq : (11 : ℝ) / m + 25 / m = 36 / m := by ring
      linarith
    refine hP_inter.trans (measureReal_mono fun w ⟨hw₁, hw₂⟩ x₀ hx₀ μ hμ0 hμ_le t ↦ ?_)
    let v : Fin m → EuclideanSpace ℂ (Fin 1) := fun k ↦ WithLp.toLp 2 (w k)
    let b_u : Fin m → ℝ := fun k ↦ ‖⟪v k, u_s⟫_ℂ‖
    let x₀' : EuclideanSpace ℂ (Fin 1) := (R⁻¹ : ℝ) • x₀
    have hx₀_eq : x₀ = R • x₀' := by simp [x₀', smul_smul, mul_inv_cancel₀ hR.ne']
    have hb_eq : (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) = fun k ↦ R * b_u k := by
      ext k; simp only [hxs_eq, real_smul_euclidean_prr R u_s, inner_smul_right, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hR.le, b_u]
    have hx₀' : IsSpectralInitializer v b_u x₀' := by
      rw [← isSpectralInitializer_smul_iff_of_pos hR, ← hx₀_eq, ← hb_eq]; exact hx₀
    have hinit : phaseDist x₀' u_s ≤ 1 / 8 := by
      obtain ⟨u₀, hu₀_or, _, hx₀'_eq⟩ := hx₀'
      have hu₀ : ‖u₀‖ = 1 := hu₀_or.resolve_right Nat.one_ne_zero
      have hu_s0 : ‖u_s 0‖ = 1 := (fin_one_norm_zero_eq u_s).trans hu_s
      have hS2_eq : (1 / (m : ℝ)) * ∑ k : Fin m, (b_u k) ^ 2 =
          (1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [b_u, v, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, RCLike.inner_apply, norm_mul, Complex.norm_conj, hu_s0]
        rw [one_mul]
      have hx₀'_norm : ‖x₀'‖ = Real.sqrt ((1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2) := by
        rw [hx₀'_eq, hS2_eq, norm_smul, hu₀, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [phaseDist_fin_one_eq_abs_norm_sub, hu_s, hx₀'_norm]
      simp only [E₂, mem_ofPred_eq] at hw₂
      have hsq_lb : (7 / 8 : ℝ) ≤ Real.sqrt ((1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [(abs_lt.mp hw₂).1]))
      have hsq_ub : Real.sqrt ((1 / (m : ℝ)) * ∑ k : Fin m, ‖w k 0‖ ^ 2) ≤ 9 / 8 :=
        (Real.sqrt_le_sqrt (by linarith [(abs_lt.mp hw₂).2])).trans_eq (Real.sqrt_sq (by norm_num))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hreg' : ∀ x : EuclideanSpace ℂ (Fin 1), phaseDist x u_s ≤ 1 / 8 →
        ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • u_s‖ = phaseDist x u_s →
          (1 / 8 : ℝ) * phaseDist x u_s ^ 2 +
              (1 / ((162 : ℝ) * ((1 : ℕ) : ℝ))) * ‖phaseQuarticGrad v b_u x‖ ^ 2 ≤
            (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • u_s, phaseQuarticGrad v b_u x⟫_ℂ).re :=
      fun x hx φ hφ ↦ by simpa only [Nat.cast_one, mul_one] using hw₁ x hx φ hφ
    have hμ_unit : μ * R ^ 2 ≤ min (2 / (162 : ℝ)) 1 / ((1 : ℕ) : ℝ) :=
      hμ_le.trans (by norm_num)
    exact phaseDist_wirtingerFlowIter_scale_transfer v hxs hx₀
      (phaseDist_wirtingerFlowIter_unit_of_regularity (m := m) (n := 1) le_rfl
        (mul_nonneg hμ0 (sq_nonneg R)) hμ_unit hinit hreg' t)

/-- **Zero-Signal Base Case**: when `x_s = 0` (`b = 0`), every spectral initializer `x₀` vanishes
and `wirtingerFlowIter v 0 μ x₀ t = 0` for all `μ : ℝ` and `t : ℕ`. -/
theorem wirtingerFlow_zero_signal_recovery {m n : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (x₀ : EuclideanSpace ℂ (Fin n))
    (hx₀ : IsSpectralInitializer v 0 x₀) :
    x₀ = 0 ∧ ∀ (μ : ℝ) (t : ℕ), wirtingerFlowIter v 0 μ x₀ t = 0 :=
  let h := isSpectralInitializer_zero_signal_eq_zero hx₀
  ⟨h, fun μ t ↦ by rw [h]; exact wirtingerFlowIter_zero_signal_eq_zero v μ t⟩

private lemma norm_sub_le_phaseDist_of_euclidean {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    |‖x‖ - ‖y‖| ≤ phaseDist x y := by
  rw [phaseDist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_inner_le_norm (𝕜 := ℂ) x y])

private lemma blowup_basis_setup_prr {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (c : ℝ) (hc : c ≠ 0) :
    let i₀ : Fin n := ⟨0, hn⟩
    let e : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ EuclideanSpace.single i 1
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦
      if k.1 = 0 then c • e i₀ else if h : (k : ℕ) < n then e ⟨k, h⟩ else 0
    (∀ i : Fin n, ‖e i‖ = 1) ∧
    (∀ i j : Fin n, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0) ∧
    (∀ {k : Fin m}, k.1 ≠ 0 → ⟪v k, e i₀⟫_ℂ = 0) ∧
    Submodule.span ℂ (Set.range v) = ⊤ := by
  intro i₀ e v
  have hm : 1 ≤ m := hn.trans hnm
  have he_norm (i : Fin n) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
  have he_inner (i j : Fin n) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
    rw [single_inner_apply_prr]; simp [e, PiLp.single_apply]
  have hv_ne0 {k : Fin m} (hk : k.1 ≠ 0) : ⟪v k, e i₀⟫_ℂ = 0 := by
    dsimp only [v]; split_ifs with h0 hlt
    · exact absurd h0 hk
    · rw [he_inner]; split_ifs with heq
      · exact absurd (congrArg Fin.val heq) hk
      · rfl
    · exact inner_zero_left _
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hy : y = ∑ i : Fin n, y i • e i := by
      ext j; simp [e, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    rw [hy]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.1 = 0
    · rw [show i = i₀ from Fin.ext hi]
      have hv0 : v ⟨0, hm⟩ = c • e i₀ := by simp [v]
      have he0 : e i₀ = ((c⁻¹ : ℝ) : ℂ) • v ⟨0, hm⟩ := by
        rw [hv0, real_smul_euclidean_prr, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc,
          Complex.ofReal_one, one_smul]
      rw [he0, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hm⟩, rfl⟩)
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, i.isLt.trans_le hnm⟩, ?_⟩)
      simp [v, hi, i.isLt]
  exact ⟨he_norm, he_inner, hv_ne0, hspan⟩

/-- **Blowup Without Signal-Norm Stepsize Scaling (Local Point)**: for any `1 ≤ n ≤ m` and any
fixed stepsize `μ > 0`, there exist spanning measurements `v` and arbitrarily large signals `x_s`
such that `x₀ = (9 / 8) • x_s` satisfies `phaseDist x₀ x_s ≤ ‖x_s‖ / 8` yet overshoots in one
step with `‖x_s‖ < phaseDist x_s (wirtingerFlowIter v b μ x₀ 1)`. -/
theorem wirtingerFlow_unscaled_stepsize_blowup {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {μ : ℝ} (hμ : 0 < μ) (R₀ : ℝ) :
    ∃ v : Fin m → EuclideanSpace ℂ (Fin n),
      Submodule.span ℂ (Set.range v) = ⊤ ∧
      ∃ x_s : EuclideanSpace ℂ (Fin n), R₀ ≤ ‖x_s‖ ∧
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
        let x₀ : EuclideanSpace ℂ (Fin n) := (9 / 8 : ℝ) • x_s
        phaseDist x₀ x_s ≤ ‖x_s‖ / 8 ∧
          ‖x_s‖ < phaseDist x_s (wirtingerFlowIter v b μ x₀ 1) := by
  have hm : 1 ≤ m := hn.trans hnm
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let v : Fin m → EuclideanSpace ℂ (Fin n) :=
    fun k ↦ if k.1 = 0 then (1 : ℝ) • e i₀ else if h : (k : ℕ) < n then e ⟨k, h⟩ else 0
  obtain ⟨he_norm, he_inner, hv_ne0, hv_span⟩ := blowup_basis_setup_prr hn hnm 1 one_ne_zero
  let R : ℝ := max (max R₀ 1) (Real.sqrt ((3200 * (m : ℝ)) / (153 * μ)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans (le_max_left _ _))
  have hR_sq : (3200 * (m : ℝ)) / (153 * μ) ≤ R ^ 2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (3200 * (m : ℝ)) / (153 * μ))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_max_right (max R₀ 1) (Real.sqrt ((3200 * (m : ℝ)) / (153 * μ)))) 2
  let x_s : EuclideanSpace ℂ (Fin n) := R • e i₀
  have hxs_norm : ‖x_s‖ = R := by
    dsimp only [x_s]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he_norm i₀, mul_one]
  refine ⟨v, hv_span, x_s, (le_max_left R₀ 1).trans ((le_max_left _ _).trans hxs_norm.ge), ?_⟩
  dsimp only
  let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
  let x₀ : EuclideanSpace ℂ (Fin n) := (9 / 8 : ℝ) • x_s
  have hinit : phaseDist x₀ x_s ≤ ‖x_s‖ / 8 := by
    refine (phaseDist_le_norm_sub x₀ x_s).trans_eq ?_
    rw [show x₀ - x_s = (1 / 8 : ℝ) • x_s by dsimp [x₀]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  refine ⟨hinit, ?_⟩
  let k₀ : Fin m := ⟨0, hm⟩
  have hx₀_eq : x₀ = ((9 / 8 : ℝ) * R) • e i₀ := by dsimp only [x₀, x_s]; rw [smul_smul]
  have hv_k₀ : v k₀ = e i₀ := by simp [v, k₀]
  have hb_val (k : Fin m) : b k = if k.1 = 0 then R else 0 := by
    by_cases hk : k.1 = 0
    · obtain rfl : k = k₀ := Fin.ext hk
      dsimp only [b]; rw [hv_k₀]; dsimp only [x_s]
      rw [real_smul_euclidean_prr, inner_smul_right, he_inner i₀ i₀]
      simp [k₀, hR_pos.le]
    · dsimp only [b, x_s]; rw [real_smul_euclidean_prr, inner_smul_right, hv_ne0 hk, mul_zero,
        norm_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hgrad_eq : phaseQuarticGrad v b x₀ = ((153 / (512 * (m : ℝ))) * R ^ 3) • e i₀ := by
    rw [phaseQuarticGrad_def]
    have hsum : ∑ k : Fin m, (‖⟪v k, x₀⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x₀⟫_ℂ • v k) =
        ((153 / 512 : ℝ) * R ^ 3) • e i₀ := by
      rw [Finset.sum_eq_single k₀]
      · have hin0 : ⟪v k₀, x₀⟫_ℂ = (((9 / 8 : ℝ) * R : ℝ) : ℂ) := by
          rw [hv_k₀, hx₀_eq, real_smul_euclidean_prr, inner_smul_right, he_inner]; simp
        rw [hin0, Complex.norm_real, Real.norm_of_nonneg (by positivity), hb_val k₀]
        simp only [k₀, ↓reduceIte, hv_k₀, ← real_smul_euclidean_prr, smul_smul]; congr 1; ring
      · intro k _ hk_ne
        have hin_k : ⟪v k, x₀⟫_ℂ = 0 := by
          rw [hx₀_eq, real_smul_euclidean_prr, inner_smul_right,
            hv_ne0 (fun h ↦ hk_ne (Fin.ext h)), mul_zero]
        simp [hin_k]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum, smul_smul]; congr 1; ring
  have hx₁_eq : wirtingerFlowIter v b μ x₀ 1 =
      ((9 / 8 : ℝ) * R - μ * (153 / (512 * (m : ℝ))) * R ^ 3) • e i₀ := by
    rw [wirtingerFlowIter_succ, wirtingerFlowIter_zero, hgrad_eq, hx₀_eq, smul_smul, ← sub_smul]
    congr 1; ring
  have hcoef_neg : 2 * R < -(9 / 8 * R - μ * (153 / (512 * (m : ℝ))) * R ^ 3) := by
    have hmul : 3200 * (m : ℝ) ≤ R ^ 2 * (153 * μ) := (div_le_iff₀ (by positivity)).mp hR_sq
    have hR3 : 25 / 4 * R ≤ μ * (153 / (512 * (m : ℝ))) * R ^ 3 := by
      rw [show (25 / 4 : ℝ) * R = (3200 * (m : ℝ) * R) / (512 * (m : ℝ)) by
          field_simp [hm_pos.ne']; ring,
        show μ * (153 / (512 * (m : ℝ))) * R ^ 3 = (R ^ 3 * (153 * μ)) / (512 * (m : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hx₁_norm : 2 * R < ‖wirtingerFlowIter v b μ x₀ 1‖ := by
    rw [hx₁_eq, norm_smul, he_norm i₀, mul_one, Real.norm_eq_abs]
    exact hcoef_neg.trans_le (neg_le_abs _)
  have hdist_ge := norm_sub_le_phaseDist_of_euclidean (wirtingerFlowIter v b μ x₀ 1) x_s
  rw [hxs_norm, phaseDist_comm] at hdist_ge; rw [hxs_norm]
  exact ((by linarith : R < ‖wirtingerFlowIter v b μ x₀ 1‖ - R).trans_le
    (le_abs_self _)).trans_le (by simpa only [b, x₀] using hdist_ge)

/-- **Blowup Without Signal-Norm Stepsize Scaling (Spectral Initializers)**: for any `1 ≤ n ≤ m`
and any fixed stepsize `μ > 0`, there exist spanning measurements `v` and arbitrarily large signals
`x_s` such that EVERY spectral initializer `x₀` diverges in one step with
`‖x_s‖ < phaseDist x_s (wirtingerFlowIter v b μ x₀ 1)`. -/
theorem wirtingerFlow_unscaled_spectralInit_blowup {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {μ : ℝ} (hμ : 0 < μ) (R₀ : ℝ) :
    ∃ v : Fin m → EuclideanSpace ℂ (Fin n),
      Submodule.span ℂ (Set.range v) = ⊤ ∧
      ∃ x_s : EuclideanSpace ℂ (Fin n), R₀ ≤ ‖x_s‖ ∧
        let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
        ∀ x₀ : EuclideanSpace ℂ (Fin n), IsSpectralInitializer v b x₀ →
          ‖x_s‖ < phaseDist x_s (wirtingerFlowIter v b μ x₀ 1) := by
  have hm : 1 ≤ m := hn.trans hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦
    if k.1 = 0 then (2 * Real.sqrt m : ℝ) • e i₀
    else if h : (k : ℕ) < n then e ⟨k, h⟩ else 0
  obtain ⟨he_norm, he_inner, hv_ne0, hv_span⟩ :=
    blowup_basis_setup_prr hn hnm (2 * Real.sqrt m) (by positivity)
  let R : ℝ := max (max R₀ 1) (Real.sqrt (1 / (12 * μ * (m : ℝ))))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans (le_max_left _ _))
  have hR_sq : 1 / (12 * μ * (m : ℝ)) ≤ R ^ 2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ 1 / (12 * μ * (m : ℝ)))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_max_right (max R₀ 1) (Real.sqrt (1 / (12 * μ * (m : ℝ))))) 2
  let x_s : EuclideanSpace ℂ (Fin n) := R • e i₀
  have hxs_norm : ‖x_s‖ = R := by
    dsimp only [x_s]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he_norm i₀, mul_one]
  refine ⟨v, hv_span, x_s, (le_max_left R₀ 1).trans ((le_max_left _ _).trans hxs_norm.ge), ?_⟩
  dsimp only
  let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
  let k₀ : Fin m := ⟨0, hm⟩
  have hv0 : v k₀ = (2 * Real.sqrt m : ℝ) • e i₀ := by simp [v, k₀]
  have hb_val (k : Fin m) : b k = if k.1 = 0 then 2 * Real.sqrt m * R else 0 := by
    by_cases hk : k.1 = 0
    · obtain rfl : k = k₀ := Fin.ext hk
      dsimp only [b]; rw [hv0]; dsimp only [x_s]
      rw [real_smul_euclidean_prr, real_smul_euclidean_prr, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, he_inner i₀ i₀]
      simp only [↓reduceIte, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, k₀]
      rw [abs_of_nonneg zero_le_two, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hR_pos.le]
    · dsimp only [b, x_s]; rw [real_smul_euclidean_prr, inner_smul_right, hv_ne0 hk, mul_zero,
        norm_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hsum_b : (1 / (m : ℝ)) * ∑ k : Fin m, (b k) ^ 2 = 4 * R ^ 2 := by
    have hsum : ∑ k : Fin m, (b k) ^ 2 = (2 * Real.sqrt m * R) ^ 2 := by
      rw [Finset.sum_eq_single k₀]
      · simp [hb_val k₀, k₀]
      · intro k _ hk_ne; simp [hb_val k, show k.1 ≠ 0 from fun h ↦ hk_ne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']; ring
  intro x₀ hx₀
  obtain ⟨u₀, hu₀_or, hmax, hx₀_eq⟩ := hx₀
  have hu₀ : ‖u₀‖ = 1 := hu₀_or.resolve_right (by omega)
  have hray (w : EuclideanSpace ℂ (Fin n)) :
      (star w.ofLp ⬝ᵥ (spectralInitMatrix v b *ᵥ w.ofLp)).re =
        16 * (m : ℝ) * R ^ 2 * ‖w i₀‖ ^ 2 := by
    rw [re_star_dotProduct_spectralInitMatrix_mulVec_prr]
    have hsum : ∑ k : Fin m, (b k) ^ 2 * ‖⟪v k, w⟫_ℂ‖ ^ 2 =
        (b k₀) ^ 2 * ‖⟪v k₀, w⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_eq_single k₀]
      · intro k _ hk_ne; simp [hb_val k, show k.1 ≠ 0 from fun h ↦ hk_ne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hinner0 : ‖⟪v k₀, w⟫_ℂ‖ ^ 2 = 4 * (m : ℝ) * ‖w i₀‖ ^ 2 := by
      rw [hv0, real_smul_euclidean_prr, inner_smul_left, Complex.conj_ofReal, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), single_inner_apply_prr,
        mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    have hbk₀ : (b k₀) ^ 2 = 4 * (m : ℝ) * R ^ 2 := by
      rw [hb_val k₀]; simp only [k₀, ↓reduceIte, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    rw [hsum, hbk₀, hinner0]; field_simp [hm_pos.ne']; ring
  have hu₀_i₀ : ‖u₀ i₀‖ = 1 := by
    have hmax_e := hmax (e i₀) (he_norm i₀)
    rw [hray, hray, show ‖(e i₀) i₀‖ ^ 2 = 1 by simp [e], mul_one] at hmax_e
    have h1_le : 1 ≤ ‖u₀ i₀‖ ^ 2 := by nlinarith [show 0 < 16 * (m : ℝ) * R ^ 2 by positivity]
    have h_le1 : ‖u₀ i₀‖ ^ 2 ≤ 1 := by
      have hsq : ∑ j : Fin n, ‖u₀ j‖ ^ 2 = 1 := by
        simpa [hu₀] using (EuclideanSpace.norm_sq_eq u₀).symm
      exact hsq ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u₀ j‖) (Finset.mem_univ i₀)
    exact (sq_eq_one_iff.mp (le_antisymm h_le1 h1_le)).resolve_right
      (by linarith [norm_nonneg (u₀ i₀)])
  have hu₀_eq : u₀ = (u₀ i₀) • e i₀ := by
    have hother : ∀ j : Fin n, j ≠ i₀ → u₀ j = 0 := by
      intro j hj
      have hsq : ∑ l : Fin n, ‖u₀ l‖ ^ 2 = 1 := by
        simpa [hu₀] using (EuclideanSpace.norm_sq_eq u₀).symm
      have hpair : ∑ l ∈ ({i₀, j} : Finset (Fin n)), ‖u₀ l‖ ^ 2 ≤ 1 :=
        hsq ▸ Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg ‖u₀ l‖
      rw [Finset.sum_pair hj.symm, hu₀_i₀, one_pow] at hpair
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u₀ j‖]))
    ext j; by_cases hj : j = i₀
    · subst hj; simp [e]
    · simp [e, hother j hj, hj]
  let c : ℂ := u₀ i₀; have hc_norm : ‖c‖ = 1 := hu₀_i₀
  have hx₀_scale : x₀ = (((2 * R : ℝ) : ℂ) * c) • e i₀ := by
    have hsqrt : Real.sqrt ((1 / (m : ℝ)) * ∑ k : Fin m, (b k) ^ 2) = 2 * R := by
      rw [hsum_b, show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hx₀_eq, hsqrt, hu₀_eq, real_smul_euclidean_prr, smul_smul]
  have hgrad_eq : phaseQuarticGrad v b x₀ = (((96 * (m : ℝ) * R ^ 3 : ℝ) : ℂ) * c) • e i₀ := by
    rw [phaseQuarticGrad_def]
    have hsum : ∑ k : Fin m, (‖⟪v k, x₀⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x₀⟫_ℂ • v k) =
        (((96 * (m : ℝ) ^ 2 * R ^ 3 : ℝ) : ℂ) * c) • e i₀ := by
      rw [Finset.sum_eq_single k₀]
      · have hin0 : ⟪v k₀, x₀⟫_ℂ = (((4 * Real.sqrt m * R : ℝ) : ℂ) * c) := by
          rw [hv0, hx₀_scale, real_smul_euclidean_prr, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, he_inner]; simp; ring
        have hin0_sq : ‖⟪v k₀, x₀⟫_ℂ‖ ^ 2 = 16 * (m : ℝ) * R ^ 2 := by
          rw [hin0, norm_mul, hc_norm, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
        have hbk₀ : (b k₀) ^ 2 = 4 * (m : ℝ) * R ^ 2 := by
          rw [hb_val k₀]; simp only [k₀, ↓reduceIte, mul_pow, Real.sq_sqrt hm_pos.le]; ring
        rw [hin0_sq, hbk₀, hin0, hv0, real_smul_euclidean_prr, real_smul_euclidean_prr,
          smul_smul, smul_smul]
        congr 1
        have hm_sq : (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le]; norm_cast
        push_cast; linear_combination (96 * (m : ℂ) * (R : ℂ) ^ 3 * c) * hm_sq
      · intro k _ hk_ne
        have hin_k : ⟪v k, x₀⟫_ℂ = 0 := by
          rw [hx₀_scale, inner_smul_right, hv_ne0 (fun h ↦ hk_ne (Fin.ext h)), mul_zero]
        simp [hin_k]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum, real_smul_euclidean_prr, smul_smul]; congr 1; push_cast; field_simp [hm_pos.ne']
  have hx₁_eq : wirtingerFlowIter v b μ x₀ 1 =
      ((((2 * R - 96 * μ * (m : ℝ) * R ^ 3 : ℝ) : ℂ) * c)) • e i₀ := by
    rw [wirtingerFlowIter_succ, wirtingerFlowIter_zero, hgrad_eq, hx₀_scale,
      real_smul_euclidean_prr, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hcoef_neg : 2 * R < -(2 * R - 96 * μ * (m : ℝ) * R ^ 3) := by
    have h1 : 1 ≤ R ^ 2 * (12 * μ * (m : ℝ)) := (div_le_iff₀ (by positivity)).mp hR_sq
    nlinarith
  have hx₁_norm : 2 * R < ‖wirtingerFlowIter v b μ x₀ 1‖ := by
    rw [hx₁_eq, norm_smul, norm_mul, hc_norm, mul_one, he_norm i₀, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact hcoef_neg.trans_le (neg_le_abs _)
  have hdist_ge := norm_sub_le_phaseDist_of_euclidean (wirtingerFlowIter v b μ x₀ 1) x_s
  rw [hxs_norm, phaseDist_comm] at hdist_ge
  rw [hxs_norm]
  exact ((by linarith : R < ‖wirtingerFlowIter v b μ x₀ 1‖ - R).trans_le
    (le_abs_self _)).trans_le (by simpa only [b] using hdist_ge)

/-- **Spurious Global Minimizer in the Undersampled Regime (`m < n`)**: for any `1 ≤ m < n`,
choosing `v_k = e_k` (`0 ≤ k < m`) and `x_s = e₀`, the vector `x = e₀ + e_m` satisfies
`phaseQuarticLoss v b x = 0`, `fderiv ℝ (phaseQuarticLoss v b) x = 0`,
`∀ h, 0 ≤ secondDeriv (phaseQuarticLoss v b) x h`, and `phaseDist x x_s = 1 ≠ 0`. -/
theorem spurious_secondOrderCritical_of_undersampled {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let v : Fin m → EuclideanSpace ℂ (Fin n) :=
      fun k ↦ EuclideanSpace.single ⟨k.1, k.isLt.trans hmn⟩ 1
    let x_s : EuclideanSpace ℂ (Fin n) :=
      EuclideanSpace.single ⟨0, Nat.zero_lt_one.trans_le (hm.trans hmn.le)⟩ 1
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    let x : EuclideanSpace ℂ (Fin n) := x_s + EuclideanSpace.single ⟨m, hmn⟩ 1
    phaseQuarticLoss v b x = 0 ∧
      fderiv ℝ (phaseQuarticLoss v b) x = 0 ∧
      (∀ h : EuclideanSpace ℂ (Fin n), 0 ≤ secondDeriv (phaseQuarticLoss v b) x h) ∧
      phaseDist x x_s = 1 := by
  intro v x_s b x
  let e_m : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨m, hmn⟩ 1
  have horth (k : Fin m) : ⟪v k, e_m⟫_ℂ = 0 := by
    have hne : (⟨k.1, k.isLt.trans hmn⟩ : Fin n) ≠ ⟨m, hmn⟩ :=
      fun h ↦ (Fin.ext_iff.mp h).not_lt k.isLt
    simp [v, e_m, PiLp.inner_apply, PiLp.single_apply, hne]
  have hinner_eq (k : Fin m) : ⟪v k, x⟫_ℂ = ⟪v k, x_s⟫_ℂ := by
    dsimp only [x]; rw [inner_add_right, horth k, add_zero]
  have hloss : phaseQuarticLoss v b x = 0 := by
    rw [phaseQuarticLoss_eq_zero_iff v b hm x]
    intro k; simp [b, hinner_eq k]
  have hgrad0 : phaseQuarticGrad v b x = 0 := by
    rw [phaseQuarticGrad_def, Finset.sum_eq_zero fun k _ ↦ by simp [b, hinner_eq k], smul_zero]
  have hfderiv : fderiv ℝ (phaseQuarticLoss v b) x = 0 := by
    ext h
    rw [fderiv_phaseQuarticLoss_apply, hgrad0, inner_zero_left, Complex.zero_re, mul_zero]; rfl
  have hhess : ∀ h : EuclideanSpace ℂ (Fin n), 0 ≤ secondDeriv (phaseQuarticLoss v b) x h := by
    intro h; rw [secondDeriv_phaseQuarticLoss]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    have hterm : ‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2 = 0 := by simp [b, hinner_eq k]
    rw [hterm]; positivity
  have hdist : phaseDist x x_s = 1 := by
    have hx_orth : ⟪x_s, e_m⟫_ℂ = 0 := by
      have hne : (⟨0, Nat.zero_lt_one.trans_le (hm.trans hmn.le)⟩ : Fin n) ≠ ⟨m, hmn⟩ := by
        intro h; have h0m : 0 = m := Fin.ext_iff.mp h; omega
      simp [x_s, e_m, PiLp.inner_apply, PiLp.single_apply, hne]
    have hxs_sq : ‖x_s‖ ^ 2 = 1 := by simp [x_s, PiLp.norm_single]
    have hem_sq : ‖e_m‖ ^ 2 = 1 := by simp [e_m, PiLp.norm_single]
    have hx_sq : ‖x‖ ^ 2 = 2 := by
      dsimp only [x]
      rw [@norm_add_sq ℂ, hx_orth, map_zero, mul_zero, add_zero, hxs_sq, hem_sq]; norm_num
    have hinner_xs : ⟪x, x_s⟫_ℂ = 1 := by
      dsimp only [x]
      rw [inner_add_left, ← inner_conj_symm e_m x_s, hx_orth, map_zero, add_zero,
        inner_self_eq_norm_sq_to_K, show ‖x_s‖ = 1 by simp [x_s, PiLp.norm_single]]; simp
    rw [phaseDist_eq_sqrt, hx_sq, hxs_sq, hinner_xs, norm_one]; norm_num
  exact ⟨hloss, hfderiv, hhess, hdist⟩

end BaseAndSharpness

end Optimization
