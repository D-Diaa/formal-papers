module

public import PaperLib.Probability.Diffusion.ReversibleDiffusion
public import PaperLib.Probability.Diffusion.DirichletInterop.BakryEmeryBridge

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.Diffusion.FellerResolventUniqueness
import PaperLib.Probability.Diffusion.FellerScaleTransform
import PaperLib.Probability.Diffusion.ScaleSpeed

/-!
# Poincaré-to-Spectral-Gap Exponential Decay for 1D Ergodic Feller Diffusions

Proves under standard Lean axioms that the self-adjoint $L^2(\pi)$ Markov transition semigroup
$P_t$ (`PaperLib.ProbabilityTheory.ergodicDiffusionL2Op`) of the canonical reversible Feller
diffusion (`ergodicDiffusionPathLaw b σ`) associated with any ergodic one-dimensional diffusion
coefficient pair `(b, σ)` satisfies exponential decay on $\mathbf{1}^\perp \subset L^2(\pi)$ at
rate $1 / C_P$, where $C_P = \mathrm{diffusionPoincareConst}\,b\,(\sigma^2)$:
$$\|P_t u\|_{L^2(\pi)} \le e^{-t / C_P} \|u\|_{L^2(\pi)}
  \qquad (t \ge 0,\ \langle u, \mathbf{1} \rangle_\pi = 0).$$

The proof avoids the unbounded spectral theorem and proceeds by elementary resolvent energy
estimates:
1. **$L^2(\pi)$ Markov semigroup**: `ergodicDiffusionL2Op h t` is a self-adjoint contraction
   fixing `ergodicConstOne h`, satisfies the semigroup law $P_{s+t} = P_s \circ P_t$ via
   Chapman–Kolmogorov, is positive ($\langle u, P_t u \rangle = \|P_{t/2} u\|^2 \ge 0$), and is
   strongly continuous on $[0, \infty)$.
2. **Resolvent identification & boundary-sign energy inequality**: for $\lambda > 0$ and
   $g \in C_c(\mathbb{R})$, the Bochner resolvent $R_\lambda g = \int_0^\infty e^{-\lambda r}
   P_r g\,\mathrm{d}r$ coincides $\pi$-a.e. with the natural-scale Wronskian Green resolvent
   $f(x) = \mathrm{fellerGreenResolvent}\,w\,\lambda\,K\,(g \circ e^{-1})(e(x))$. Since
   `HasFellerGen u v f (λ f - g)`, $f$ is $C^1$ with $f' = s' D$, $D' = m (\lambda f - g)$, and
   outside the support of $g$, $f$ is a scalar multiple of the antitone $\psi_\downarrow \circ e$
   (right) or monotone $\psi_\uparrow \circ e$ (left), giving $f(R) D(R) - f(-R) D(-R) \le 0$.
   Integration by parts on $[-R, R]$ and monotone convergence as $R \to \infty$ yield
   $\frac{1}{2} \int \sigma^2 (f')^2 \rho \le \int f (g - \lambda f)\,\mathrm{d}\pi$.
3. **Poincaré resolvent bound & Grönwall**: `variance_le_diffusionPoincareConst` gives
   $(\lambda + C_P^{-1}) \|R_\lambda w\|^2 \le \langle R_\lambda w, w \rangle$ for all
   $w \in \mathbf{1}^\perp$ (by $C_c(\mathbb{R})$ density). Differentiating
   $t \mapsto e^{2 t / C_P} \|P_t R_\lambda u\|^2$ yields
   $\|P_t (\lambda R_\lambda u)\| \le e^{-t/C_P} \|\lambda R_\lambda u\|$, and letting
   $\lambda \to \infty$ ($\lambda R_\lambda u \to u$) concludes the spectral-gap decay bound.

## Main declarations

* `PaperLib.ProbabilityTheory.ergodicDiffusionL2Op`
* `PaperLib.ProbabilityTheory.ergodicDiffusionL2Op_zero`
* `PaperLib.ProbabilityTheory.norm_ergodicDiffusionL2Op_le`
* `PaperLib.ProbabilityTheory.ergodicDiffusionL2Op_ergodicConstOne`
* `PaperLib.ProbabilityTheory.inner_ergodicDiffusionL2Op_symm`
* `PaperLib.ProbabilityTheory.ergodicDiffusionL2Op_toLp_ae`
* `PaperLib.ProbabilityTheory.inner_ergodicDiffusionL2Op_toLp`
* `PaperLib.ProbabilityTheory.ergodicDiffusionL2Op_add`
* `PaperLib.ProbabilityTheory.inner_ergodicDiffusionL2Op_self_nonneg`
* `PaperLib.ProbabilityTheory.continuousOn_ergodicDiffusionL2Op`
* `PaperLib.ProbabilityTheory.norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero`

## References

* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, Chapter 4.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., De Gruyter, 2011.
* W. Feller, *Diffusion Processes in One Dimension*, Trans. Amer. Math. Soc. 77 (1954), 1–31.

* `\label{sec:poincare-spectral-gap}`: module overview.
* `\label{def:ergodic-l2-semigroup}`: `ergodicDiffusionL2Op` and semigroup properties.
* `\label{thm:poincare-spectral-gap-decay}`:
  `norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero`.
-/

public section

noncomputable section

open Dynamics.Ergodic.KoopmanInterop Filter MeasureTheory Probability.Diffusion.DirichletInterop
  ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Reversible $L^2(\pi)$ Markov Semigroup -/

section L2Semigroup

private lemma exists_cc_approx_Lp {μ : Measure ℝ} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (g : ℝ → ℝ), Continuous g ∧ HasCompactSupport g ∧
      ∃ hg_lp : MemLp g 2 μ, ‖u - hg_lp.toLp g‖ ≤ δ := by
  obtain ⟨g, hg_cs, hdist, hg_cont, hg_lp⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨g, hg_cont, hg_cs, hg_lp, ?_⟩
  rw [Lp.norm_def]
  have heq : eLpNorm ((u - hg_lp.toLp g : Lp ℝ 2 μ) : ℝ → ℝ) 2 μ =
      eLpNorm ((u : ℝ → ℝ) - g) 2 μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u (hg_lp.toLp g), hg_lp.coeFn_toLp] with x hsub hg
    rw [hsub, Pi.sub_apply, Pi.sub_apply, hg]
  rw [heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq (ENNReal.toReal_ofReal hδ.le)

private lemma integrableOn_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(lam * r))) (Ioi (0 : ℝ)) := by
  have h1 := integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0
  exact IntegrableOn.congr_fun h1 (fun r _ ↦ by ring_nf) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) = lam⁻¹ := by
  have hd (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-(lam * x))) (Real.exp (-(lam * r))) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(lam * x)) (-lam) r := by
      simpa [neg_mul] using (hasDerivAt_id r).const_mul (-lam)
    refine (h1.exp.const_mul (-lam⁻¹)).congr_deriv ?_
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne]
  have hlim : Tendsto (fun x : ℝ ↦ -lam⁻¹ * Real.exp (-(lam * x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(lam * x)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-lam⁻¹)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_exp_neg_mul_Ioi hlam) hlim

/-- Constant-one function in `Lp ℝ 2 π` for the invariant measure of `(b, σ)`. -/
def ergodicConstOne {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
  have : IsProbabilityMeasure (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
    isProbabilityMeasure_diffusionInvariantMeasure h
  koopmanConstOne ℝ (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))

lemma coeFn_ergodicConstOne {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    (ergodicConstOne h : ℝ → ℝ) =ᵐ[diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)]
      fun _ ↦ (1 : ℝ) := by
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  exact coeFn_koopmanConstOne ℝ (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))

lemma norm_ergodicConstOne {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ‖ergodicConstOne h‖ = 1 := by
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : (fun x ↦ ⟪(ergodicConstOne h : ℝ → ℝ) x, (ergodicConstOne h : ℝ → ℝ) x⟫_ℝ) =ᵐ[
      diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [coeFn_ergodicConstOne h] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
  rw [integral_congr_ae h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Reversible $L^2(\pi)$ Markov transition operator $P_t$ associated with
`ergodicDiffusionPathLaw b σ` for `t ≥ 0` (and the identity for `t < 0`). -/
def ergodicDiffusionL2Op {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (t : ℝ) :
    Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) →L[ℝ]
      Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
  if ht : 0 ≤ t then
    have : IsProbabilityMeasure (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
      isProbabilityMeasure_diffusionInvariantMeasure h
    have : IsMarkovKernel (diffusionPathTransitionKernel (ergodicDiffusionPathLaw b σ) t) :=
      (isFellerDiffusion_ergodicDiffusionPathLaw h).isMarkovPathLawFamily
        |>.isMarkovKernel_diffusionPathTransitionKernel t
    markovKernelL2Op (diffusionPathTransitionKernel (ergodicDiffusionPathLaw b σ) t)
      (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))
      (isReversible_diffusionPathTransitionKernel_ergodic h ht).invariant
  else ContinuousLinearMap.id ℝ _

/-- `ergodicDiffusionL2Op h t` is an $L^2(\pi)$ contraction for all `t : ℝ`. -/
theorem norm_ergodicDiffusionL2Op_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (t : ℝ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ‖ergodicDiffusionL2Op h t u‖ ≤ ‖u‖ := by
  dsimp only [ergodicDiffusionL2Op]
  split_ifs with ht
  · have := isProbabilityMeasure_diffusionInvariantMeasure h
    have := (isFellerDiffusion_ergodicDiffusionPathLaw h).isMarkovPathLawFamily
      |>.isMarkovKernel_diffusionPathTransitionKernel t
    exact norm_markovKernelL2Op_le _ _
      (isReversible_diffusionPathTransitionKernel_ergodic h ht).invariant u
  · exact le_rfl

/-- `ergodicDiffusionL2Op h t` fixes the constant function `ergodicConstOne h`. -/
@[simp]
theorem ergodicDiffusionL2Op_ergodicConstOne {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (t : ℝ) :
    ergodicDiffusionL2Op h t (ergodicConstOne h) = ergodicConstOne h := by
  dsimp only [ergodicDiffusionL2Op, ergodicConstOne]
  split_ifs with ht
  · have := isProbabilityMeasure_diffusionInvariantMeasure h
    have := (isFellerDiffusion_ergodicDiffusionPathLaw h).isMarkovPathLawFamily
      |>.isMarkovKernel_diffusionPathTransitionKernel t
    exact markovKernelL2Op_koopmanConstOne _ _
      (isReversible_diffusionPathTransitionKernel_ergodic h ht).invariant
  · rfl

/-- `ergodicDiffusionL2Op h t` is self-adjoint on `Lp ℝ 2 π`. -/
theorem inner_ergodicDiffusionL2Op_symm {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (t : ℝ)
    (u v : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ⟪ergodicDiffusionL2Op h t u, v⟫_ℝ = ⟪u, ergodicDiffusionL2Op h t v⟫_ℝ := by
  dsimp only [ergodicDiffusionL2Op]
  split_ifs with ht
  · have := isProbabilityMeasure_diffusionInvariantMeasure h
    have := (isFellerDiffusion_ergodicDiffusionPathLaw h).isMarkovPathLawFamily
      |>.isMarkovKernel_diffusionPathTransitionKernel t
    exact inner_markovKernelL2Op_symm (isReversible_diffusionPathTransitionKernel_ergodic h ht) u v
  · rfl

/-- Pointwise a.e. identification of `ergodicDiffusionL2Op h t` on a bounded measurable function
`g : ℝ → ℝ` with `x ↦ ∫ ω, g (ω t.toNNReal) ∂ergodicDiffusionPathLaw b σ x`. -/
theorem ergodicDiffusionL2Op_toLp_ae {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {t : ℝ}
    (ht : 0 ≤ t) {g : ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    (ergodicDiffusionL2Op h t (hg_lp.toLp g) : ℝ → ℝ) =ᵐ[
      diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)]
      fun x ↦ ∫ ω, g (ω t.toNNReal) ∂ergodicDiffusionPathLaw b σ x := by
  let P := ergodicDiffusionPathLaw b σ
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π := diffusionInvariantMeasure b a
  let κ := diffusionPathTransitionKernel P t
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hP.isMarkovPathLawFamily.isMarkovKernel_diffusionPathTransitionKernel t
  have hrev := isReversible_diffusionPathTransitionKernel_ergodic h ht
  let F : ℝ → ℝ := fun x ↦ ∫ ω, g (ω t.toNNReal) ∂P x
  have hF_meas : Measurable F := by
    have hm := measurable_integral_pathLaw hP.isMarkovPathLawFamily
      (α := Unit) (F := fun p ↦ g (p.2.2 t.toNNReal))
      (hg_meas.comp ((continuous_eval_const t.toNNReal).measurable.comp measurable_snd.snd))
    exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
  have hF_bdd (x : ℝ) : |F x| ≤ M := by
    have := hP.isProbabilityMeasure x
    simpa [F, Real.norm_eq_abs, probReal_univ, one_mul] using
      norm_integral_le_of_norm_le_const (μ := P x) (f := fun ω : C(ℝ≥0, ℝ) ↦ g (ω t.toNNReal))
        (C := M) (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hg_bdd _))
  have hF_lp : MemLp F 2 π :=
    MemLp.of_bound hF_meas.aestronglyMeasurable M
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hF_bdd x))
  have heq : ergodicDiffusionL2Op h t (hg_lp.toLp g) = hF_lp.toLp F := by
    apply ext_inner_right ℝ
    intro v
    dsimp only [ergodicDiffusionL2Op]
    simp only [ht, ↓reduceDIte]
    rw [markovKernelL2Op_def, L2.inner_def, L2.inner_def]
    have hsnd : ⇑(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
        (measurePreserving_snd_compProd hrev.invariant) (hg_lp.toLp g)) =ᵐ[π ⊗ₘ κ]
        fun p : ℝ × ℝ ↦ g p.2 := by
      rw [Lp.compMeasurePreservingₗᵢ_apply]
      exact (Lp.coeFn_compMeasurePreserving _ _).trans
        ((measurePreserving_snd_compProd hrev.invariant).quasiMeasurePreserving.ae_eq_comp
          (MemLp.coeFn_toLp hg_lp))
    have hfst : ⇑(Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
        (measurePreserving_fst_compProd κ π) v) =ᵐ[π ⊗ₘ κ]
        fun p : ℝ × ℝ ↦ (v : ℝ → ℝ) p.1 := by
      rw [Lp.compMeasurePreservingₗᵢ_apply]
      exact Lp.coeFn_compMeasurePreserving _ _
    have hint_cp : Integrable (fun p : ℝ × ℝ ↦ (v : ℝ → ℝ) p.1 * g p.2) (π ⊗ₘ κ) :=
      ((Lp.memLp v).comp_measurePreserving (measurePreserving_fst_compProd κ π)).integrable_mul
        (hg_lp.comp_measurePreserving (measurePreserving_snd_compProd hrev.invariant))
    have hlhs : ∫ p : ℝ × ℝ,
        ⟪(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
            (measurePreserving_snd_compProd hrev.invariant) (hg_lp.toLp g) : ℝ × ℝ → ℝ) p,
          (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
            (measurePreserving_fst_compProd κ π) v : ℝ × ℝ → ℝ) p⟫_ℝ ∂(π ⊗ₘ κ) =
        ∫ p : ℝ × ℝ, (v : ℝ → ℝ) p.1 * g p.2 ∂(π ⊗ₘ κ) := by
      refine integral_congr_ae ?_
      filter_upwards [hsnd, hfst] with p hp2 hp1
      rw [hp2, hp1, RCLike.inner_apply, conj_trivial]
    rw [hlhs, Measure.integral_compProd hint_cp]
    have hκ_int (x : ℝ) : ∫ y, (v : ℝ → ℝ) x * g y ∂κ x = (v : ℝ → ℝ) x * F x := by
      rw [integral_const_mul]
      congr 1
      dsimp [κ, F]
      rw [diffusionPathTransitionKernel_apply hP.isMarkovPathLawFamily.measurable ht x,
        integral_map (continuous_eval_const t.toNNReal).measurable.aemeasurable
          hg_meas.aestronglyMeasurable]
    simp_rw [hκ_int]
    refine integral_congr_ae ?_
    filter_upwards [hF_lp.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  change (ergodicDiffusionL2Op h t (hg_lp.toLp g) : ℝ → ℝ) =ᵐ[π] F
  rw [heq]
  exact hF_lp.coeFn_toLp

/-- Inner-product evaluation formula for `ergodicDiffusionL2Op h t` on bounded measurable
functions `g₁, g₂`. -/
theorem inner_ergodicDiffusionL2Op_toLp {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {t : ℝ}
    (ht : 0 ≤ t) {g₁ g₂ : ℝ → ℝ} (_hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    {M₁ M₂ : ℝ} (_hg₁_bdd : ∀ x, |g₁ x| ≤ M₁) (hg₂_bdd : ∀ x, |g₂ x| ≤ M₂)
    (hg₁_lp : MemLp g₁ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    (hg₂_lp : MemLp g₂ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ⟪ergodicDiffusionL2Op h t (hg₂_lp.toLp g₂), hg₁_lp.toLp g₁⟫_ℝ =
      ∫ x, g₁ x * (∫ ω, g₂ (ω t.toNNReal) ∂ergodicDiffusionPathLaw b σ x)
        ∂diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ergodicDiffusionL2Op_toLp_ae h ht hg₂_meas hg₂_bdd hg₂_lp,
    hg₁_lp.coeFn_toLp] with x hx2 hx1
  rw [hx2, hx1, RCLike.inner_apply, conj_trivial]

/-- At time `t = 0`, `ergodicDiffusionL2Op h 0` is the identity operator. -/
theorem ergodicDiffusionL2Op_zero {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicDiffusionL2Op h 0 u = u := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let κ := diffusionPathTransitionKernel P 0
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := hP.isMarkovPathLawFamily.isMarkovKernel_diffusionPathTransitionKernel 0
  have hrev := isReversible_diffusionPathTransitionKernel_ergodic h (le_refl (0 : ℝ))
  have hκ (x : ℝ) : κ x = Measure.dirac x := by
    dsimp [κ]
    rw [diffusionPathTransitionKernel_apply hP.isMarkovPathLawFamily.measurable (le_refl 0) x,
      Real.toNNReal_zero]
    have h0 : (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) =ᵐ[P x] fun _ ↦ x :=
      hP.isMarkovPathLawFamily.ae_eval_zero_eq x
    have := hP.isProbabilityMeasure x
    rw [Measure.map_congr h0, Measure.map_const, measure_univ, one_smul]
  apply ext_inner_right ℝ
  intro v
  dsimp only [ergodicDiffusionL2Op]
  simp only [le_refl, ↓reduceDIte]
  rw [markovKernelL2Op_def, L2.inner_def, L2.inner_def]
  have hsnd : ⇑(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
      (measurePreserving_snd_compProd hrev.invariant) u) =ᵐ[π ⊗ₘ κ]
      fun p : ℝ × ℝ ↦ (u : ℝ → ℝ) p.2 := by
    rw [Lp.compMeasurePreservingₗᵢ_apply]; exact Lp.coeFn_compMeasurePreserving _ _
  have hfst : ⇑(Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
      (measurePreserving_fst_compProd κ π) v) =ᵐ[π ⊗ₘ κ]
      fun p : ℝ × ℝ ↦ (v : ℝ → ℝ) p.1 := by
    rw [Lp.compMeasurePreservingₗᵢ_apply]; exact Lp.coeFn_compMeasurePreserving _ _
  have hint : Integrable (fun p : ℝ × ℝ ↦ ⟪(u : ℝ → ℝ) p.2, (v : ℝ → ℝ) p.1⟫_ℝ) (π ⊗ₘ κ) :=
    (((Lp.memLp v).comp_measurePreserving (measurePreserving_fst_compProd κ π)).integrable_mul
      ((Lp.memLp u).comp_measurePreserving (measurePreserving_snd_compProd hrev.invariant))).congr
        (.of_forall fun p ↦ by
          dsimp only; rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply,
            RCLike.inner_apply, conj_trivial])
  have hlhs : ∫ p : ℝ × ℝ,
      ⟪(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
          (measurePreserving_snd_compProd hrev.invariant) u : ℝ × ℝ → ℝ) p,
        (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
          (measurePreserving_fst_compProd κ π) v : ℝ × ℝ → ℝ) p⟫_ℝ ∂(π ⊗ₘ κ) =
      ∫ p : ℝ × ℝ, ⟪(u : ℝ → ℝ) p.2, (v : ℝ → ℝ) p.1⟫_ℝ ∂(π ⊗ₘ κ) := by
    refine integral_congr_ae ?_; filter_upwards [hsnd, hfst] with p hp2 hp1; rw [hp2, hp1]
  rw [hlhs, Measure.integral_compProd hint]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hκ x, integral_dirac])

/-- Semigroup property `ergodicDiffusionL2Op h (s + t) = ergodicDiffusionL2Op h s ∘
ergodicDiffusionL2Op h t` for `0 ≤ s` and `0 ≤ t`. -/
theorem ergodicDiffusionL2Op_add {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicDiffusionL2Op h (s + t) u =
      ergodicDiffusionL2Op h s (ergodicDiffusionL2Op h t u) := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hsg := isMarkovSemigroup_diffusionPathTransitionKernel hP.isMarkovPathLawFamily
  have hdense (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
      (hg_lp : MemLp g 2 π) :
      ergodicDiffusionL2Op h (s + t) (hg_lp.toLp g) =
        ergodicDiffusionL2Op h s (ergodicDiffusionL2Op h t (hg_lp.toLp g)) := by
    obtain ⟨M, hM⟩ := hg_cs.exists_bound_of_continuous hg_cont
    have hM' (x : ℝ) : |g x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
    let F : ℝ → ℝ := fun x ↦ ∫ ω, g (ω t.toNNReal) ∂P x
    have hF_meas : Measurable F := by
      have hm := measurable_integral_pathLaw hP.isMarkovPathLawFamily
        (α := Unit) (F := fun p ↦ g (p.2.2 t.toNNReal))
        (hg_cont.measurable.comp ((continuous_eval_const t.toNNReal).measurable.comp
          measurable_snd.snd))
      exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
    have hF_bdd (x : ℝ) : |F x| ≤ M := by
      have := hP.isProbabilityMeasure x
      simpa [F, Real.norm_eq_abs, probReal_univ, one_mul] using
        norm_integral_le_of_norm_le_const (μ := P x) (f := fun ω : C(ℝ≥0, ℝ) ↦ g (ω t.toNNReal))
          (C := M) (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM' _))
    have hF_lp : MemLp F 2 π :=
      MemLp.of_bound hF_meas.aestronglyMeasurable (max M 0)
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le ((hF_bdd x).trans (le_max_left _ _)))
    have hPt_eq : ergodicDiffusionL2Op h t (hg_lp.toLp g) = hF_lp.toLp F :=
      Lp.ext ((ergodicDiffusionL2Op_toLp_ae h ht hg_cont.measurable hM' hg_lp).trans
        hF_lp.coeFn_toLp.symm)
    rw [hPt_eq]
    apply Lp.ext
    refine (ergodicDiffusionL2Op_toLp_ae h (add_nonneg hs ht) hg_cont.measurable hM' hg_lp).trans
      ((Filter.EventuallyEq.of_eq (funext fun x ↦ ?_)).trans
        (ergodicDiffusionL2Op_toLp_ae h hs hF_meas hF_bdd hF_lp).symm)
    have := hP.isMarkovPathLawFamily.isMarkovKernel_diffusionPathTransitionKernel s
    have := hP.isMarkovPathLawFamily.isMarkovKernel_diffusionPathTransitionKernel t
    have hck : diffusionPathTransitionKernel P (s + t) x =
        (diffusionPathTransitionKernel P t ∘ₖ diffusionPathTransitionKernel P s) x := by
      rw [hsg.2.2 s hs t ht]
    have hmap1 : ∫ ω, g (ω (s + t).toNNReal) ∂P x =
        ∫ z, g z ∂diffusionPathTransitionKernel P (s + t) x := by
      rw [diffusionPathTransitionKernel_apply hP.isMarkovPathLawFamily.measurable
          (add_nonneg hs ht) x,
        integral_map (continuous_eval_const _).measurable.aemeasurable
          hg_cont.aestronglyMeasurable]
    have hmap2 : ∫ ω, F (ω s.toNNReal) ∂P x =
        ∫ y, F y ∂diffusionPathTransitionKernel P s x := by
      rw [diffusionPathTransitionKernel_apply hP.isMarkovPathLawFamily.measurable hs x,
        integral_map (continuous_eval_const _).measurable.aemeasurable hF_meas.aestronglyMeasurable]
    have hFy (y : ℝ) : F y = ∫ z, g z ∂diffusionPathTransitionKernel P t y := by
      dsimp [F]
      rw [diffusionPathTransitionKernel_apply hP.isMarkovPathLawFamily.measurable ht y,
        integral_map (continuous_eval_const _).measurable.aemeasurable
          hg_cont.aestronglyMeasurable]
    rw [hmap1, hmap2, hck]
    simp_rw [hFy]
    have hg_int : Integrable g
        ((diffusionPathTransitionKernel P t ∘ₖ diffusionPathTransitionKernel P s) x) :=
      Integrable.of_bound hg_cont.aestronglyMeasurable (max M 0)
        (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le ((hM' z).trans (le_max_left _ _)))
    exact Kernel.integral_comp hg_int
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨g, hg_cont, hg_cs, hg_lp, hu_g⟩ := exists_cc_approx_Lp u (show 0 < ε / 2 by positivity)
  rw [dist_eq_norm]
  have hsplit : ergodicDiffusionL2Op h (s + t) u -
      ergodicDiffusionL2Op h s (ergodicDiffusionL2Op h t u) =
      ergodicDiffusionL2Op h (s + t) (u - hg_lp.toLp g) -
        ergodicDiffusionL2Op h s (ergodicDiffusionL2Op h t (u - hg_lp.toLp g)) := by
    rw [map_sub, map_sub, map_sub, hdense g hg_cont hg_cs hg_lp]; abel
  rw [hsplit]
  calc ‖ergodicDiffusionL2Op h (s + t) (u - hg_lp.toLp g) -
        ergodicDiffusionL2Op h s (ergodicDiffusionL2Op h t (u - hg_lp.toLp g))‖
      ≤ ‖ergodicDiffusionL2Op h (s + t) (u - hg_lp.toLp g)‖ +
          ‖ergodicDiffusionL2Op h s (ergodicDiffusionL2Op h t (u - hg_lp.toLp g))‖ :=
        norm_sub_le _ _
    _ ≤ ‖u - hg_lp.toLp g‖ + ‖u - hg_lp.toLp g‖ :=
        add_le_add (norm_ergodicDiffusionL2Op_le h _ _)
          ((norm_ergodicDiffusionL2Op_le h s _).trans (norm_ergodicDiffusionL2Op_le h t _))
    _ ≤ ε := by linarith

/-- Positivity of the reversible semigroup: `0 ≤ ⟪u, P_t u⟫` for all `0 ≤ t`. -/
theorem inner_ergodicDiffusionL2Op_self_nonneg {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    0 ≤ ⟪u, ergodicDiffusionL2Op h t u⟫_ℝ := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hhalf : t / 2 + t / 2 = t := by ring
  rw [← hhalf, ergodicDiffusionL2Op_add h ht2 ht2 u, ← inner_ergodicDiffusionL2Op_symm h (t / 2)]
  exact real_inner_self_nonneg

/-- Strong continuity of `t ↦ ergodicDiffusionL2Op h t u` on `[0, ∞)`. -/
theorem continuousOn_ergodicDiffusionL2Op {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ContinuousOn (fun t : ℝ ↦ ergodicDiffusionL2Op h t u) (Ici (0 : ℝ)) := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hright_zero_cc (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
      (hg_lp : MemLp g 2 π) :
      Tendsto (fun t : ℝ ↦ ergodicDiffusionL2Op h t (hg_lp.toLp g)) (𝓝[≥] 0)
        (𝓝 (hg_lp.toLp g)) := by
    obtain ⟨M_raw, hM_raw⟩ := hg_cs.exists_bound_of_continuous hg_cont
    set M := max M_raw 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hM (x : ℝ) : |g x| ≤ M :=
      (show |g x| ≤ M_raw by simpa [Real.norm_eq_abs] using hM_raw x).trans (le_max_left _ _)
    have hinner_lim : Tendsto (fun t : ℝ ↦
        ⟪ergodicDiffusionL2Op h t (hg_lp.toLp g), hg_lp.toLp g⟫_ℝ) (𝓝[≥] 0)
        (𝓝 (‖hg_lp.toLp g‖ ^ 2)) := by
      have hnorm_sq : ‖hg_lp.toLp g‖ ^ 2 = ∫ x, g x * g x ∂π := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
      rw [hnorm_sq]
      have hev : (fun t : ℝ ↦ ⟪ergodicDiffusionL2Op h t (hg_lp.toLp g), hg_lp.toLp g⟫_ℝ)
          =ᶠ[𝓝[≥] 0] fun t : ℝ ↦ ∫ x, g x * (∫ ω, g (ω t.toNNReal) ∂P x) ∂π := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact inner_ergodicDiffusionL2Op_toLp h ht hg_cont.measurable hg_cont.measurable hM hM
          hg_lp hg_lp
      refine Tendsto.congr' hev.symm ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M * M) ?_ ?_
        (integrable_const (M * M)) ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        have hm := measurable_integral_pathLaw hP.isMarkovPathLawFamily
          (α := Unit) (F := fun p ↦ g (p.2.2 t.toNNReal))
          (hg_cont.measurable.comp ((continuous_eval_const t.toNNReal).measurable.comp
            measurable_snd.snd))
        exact (hg_cont.measurable.mul
          (hm.comp ((measurable_const (a := ())).prodMk measurable_id))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t _
        refine .of_forall fun x ↦ ?_
        have := hP.isProbabilityMeasure x
        rw [Real.norm_eq_abs, abs_mul]
        have hinner : |∫ ω, g (ω t.toNNReal) ∂P x| ≤ M := by
          simpa [Real.norm_eq_abs, probReal_univ, one_mul] using
            norm_integral_le_of_norm_le_const (μ := P x)
              (f := fun ω : C(ℝ≥0, ℝ) ↦ g (ω t.toNNReal)) (C := M)
              (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM _))
        exact mul_le_mul (hM x) hinner (abs_nonneg _) hM0
      · refine .of_forall fun x ↦ ?_
        have := hP.isProbabilityMeasure x
        have hgx : g x = ∫ ω, g (ω 0) ∂P x := by
          have h0 : (fun ω : C(ℝ≥0, ℝ) ↦ g (ω 0)) =ᵐ[P x] fun _ ↦ g x := by
            filter_upwards [hP.isMarkovPathLawFamily.ae_eval_zero_eq x] with ω hω
            rw [hω]
          rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
        rw [hgx]
        refine tendsto_const_nhds.mul ?_
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
          (.of_forall fun t ↦
            (hg_cont.comp (continuous_eval_const t.toNNReal)).aestronglyMeasurable)
          (.of_forall fun t ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM _))
          (integrable_const M) (.of_forall fun ω ↦ ?_)
        have hcont_t : Continuous (fun t : ℝ ↦ g (ω t.toNNReal)) :=
          hg_cont.comp (ω.continuous.comp continuous_real_toNNReal)
        simpa [Real.toNNReal_zero] using
          (hcont_t.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hinner_lim (ε ^ 2 / 2) (by positivity)] with t ht
    rw [dist_eq_norm]
    have hsq : ‖ergodicDiffusionL2Op h t (hg_lp.toLp g) - hg_lp.toLp g‖ ^ 2 < ε ^ 2 := by
      have hexp := norm_sub_sq_real (ergodicDiffusionL2Op h t (hg_lp.toLp g)) (hg_lp.toLp g)
      have hcon : ‖ergodicDiffusionL2Op h t (hg_lp.toLp g)‖ ^ 2 ≤ ‖hg_lp.toLp g‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_ergodicDiffusionL2Op_le h t _) 2
      rw [Real.dist_eq, abs_lt] at ht; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hright_zero (w : Lp ℝ 2 π) :
      Tendsto (fun t : ℝ ↦ ergodicDiffusionL2Op h t w) (𝓝[≥] 0) (𝓝 w) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨g, hg_cont, hg_cs, hg_lp, hw_g⟩ := exists_cc_approx_Lp w (show 0 < ε / 3 by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hright_zero_cc g hg_cont hg_cs hg_lp) (ε / 3)
      (by positivity)] with t ht
    rw [dist_eq_norm] at ht ⊢
    have hsplit : ergodicDiffusionL2Op h t w - w =
        ergodicDiffusionL2Op h t (w - hg_lp.toLp g) +
          (ergodicDiffusionL2Op h t (hg_lp.toLp g) - hg_lp.toLp g) - (w - hg_lp.toLp g) := by
      rw [map_sub]; abel
    rw [hsplit]
    linarith [norm_sub_le (ergodicDiffusionL2Op h t (w - hg_lp.toLp g) +
        (ergodicDiffusionL2Op h t (hg_lp.toLp g) - hg_lp.toLp g)) (w - hg_lp.toLp g),
      norm_add_le (ergodicDiffusionL2Op h t (w - hg_lp.toLp g))
        (ergodicDiffusionL2Op h t (hg_lp.toLp g) - hg_lp.toLp g),
      norm_ergodicDiffusionL2Op_le h t (w - hg_lp.toLp g)]
  intro t ht; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hright_zero u) ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun s hst hs ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total t s with hts | hst_le
  · have hdiff : 0 ≤ s - t := sub_nonneg.mpr hts
    rw [show s = t + (s - t) by ring, ergodicDiffusionL2Op_add h ht hdiff u, ← map_sub]
    refine (norm_ergodicDiffusionL2Op_le h t _).trans_lt ?_
    simpa [dist_eq_norm] using hball hdiff (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff]
      simpa [Real.dist_eq, abs_of_nonneg hdiff] using hst)
  · have hdiff : 0 ≤ t - s := sub_nonneg.mpr hst_le
    rw [norm_sub_rev, show t = s + (t - s) by ring, ergodicDiffusionL2Op_add h hs hdiff u,
      ← map_sub]
    refine (norm_ergodicDiffusionL2Op_le h s _).trans_lt ?_
    simpa [dist_eq_norm] using hball hdiff (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff]
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdiff] at hst)

end L2Semigroup

/-! ### 2. Bochner Resolvent and Poincaré Resolvent Energy Bound -/

section ResolventPoincareEstimate

/-- Bochner resolvent `R_λ u = ∫_{r > 0} e^{-λ r} P_r u dr` on `Lp ℝ 2 π`. -/
private noncomputable def ergodicResolvent {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (lam : ℝ) (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u

private lemma integrableOn_exp_smul_ergodicDiffusionL2Op {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u)
      (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u)
      (Ioi (0 : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).smul
      ((continuousOn_ergodicDiffusionL2Op h u).mono Ioi_subset_Ici_self)
  refine ((integrableOn_exp_neg_mul_Ioi hlam).mul_const ‖u‖).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_ergodicDiffusionL2Op_le h r u) (Real.exp_pos _).le

private lemma norm_ergodicResolvent_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ‖ergodicResolvent h lam u‖ ≤ lam⁻¹ * ‖u‖ := by
  dsimp only [ergodicResolvent]
  calc ‖∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u‖
      ≤ ∫ r in Ioi (0 : ℝ), ‖Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * ‖u‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrableOn_exp_neg_mul_Ioi hlam).mul_const ‖u‖) (.of_forall fun r ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (norm_ergodicDiffusionL2Op_le h r u) (Real.exp_pos _).le
    _ = lam⁻¹ * ‖u‖ := by rw [integral_mul_const, integral_exp_neg_mul_Ioi hlam]

private lemma ergodicResolvent_sub {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam : ℝ} (hlam : 0 < lam)
    (u v : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicResolvent h lam (u - v) = ergodicResolvent h lam u - ergodicResolvent h lam v := by
  dsimp only [ergodicResolvent]; simp_rw [map_sub, smul_sub]
  exact integral_sub (integrableOn_exp_smul_ergodicDiffusionL2Op h hlam u)
    (integrableOn_exp_smul_ergodicDiffusionL2Op h hlam v)

private lemma ergodicResolvent_smul {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (lam c : ℝ) (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicResolvent h lam (c • u) = c • ergodicResolvent h lam u := by
  dsimp only [ergodicResolvent]; simp_rw [map_smul, smul_comm (Real.exp _)]
  exact integral_smul c _

private lemma ergodicResolvent_ergodicConstOne {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam : ℝ} (hlam : 0 < lam) :
    ergodicResolvent h lam (ergodicConstOne h) = lam⁻¹ • ergodicConstOne h := by
  dsimp only [ergodicResolvent]
  simp_rw [ergodicDiffusionL2Op_ergodicConstOne]
  rw [integral_smul_const, integral_exp_neg_mul_Ioi hlam]

private lemma ergodicDiffusionL2Op_ergodicResolvent_comm {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicDiffusionL2Op h t (ergodicResolvent h lam u) =
      ergodicResolvent h lam (ergodicDiffusionL2Op h t u) := by
  dsimp only [ergodicResolvent]
  rw [← ContinuousLinearMap.integral_comp_comm _
      (integrableOn_exp_smul_ergodicDiffusionL2Op h hlam u)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [map_smul, ← ergodicDiffusionL2Op_add h ht hr.le u, add_comm t r,
    ergodicDiffusionL2Op_add h hr.le ht u]

private lemma inner_ergodicDiffusionL2Op_constOne_eq_zero {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) (t : ℝ)
    {u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) :
    ⟪ergodicDiffusionL2Op h t u, ergodicConstOne h⟫_ℝ = 0 := by
  rw [inner_ergodicDiffusionL2Op_symm h t, ergodicDiffusionL2Op_ergodicConstOne, hu]

private lemma inner_ergodicResolvent_eq {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam : ℝ} (hlam : 0 < lam)
    (u φ : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ⟪ergodicResolvent h lam u, φ⟫_ℝ =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * ⟪ergodicDiffusionL2Op h r u, φ⟫_ℝ := by
  let Lφ : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) →L[ℝ] ℝ := innerSL ℝ φ
  rw [real_inner_comm]; change Lφ (ergodicResolvent h lam u) = _
  rw [ergodicResolvent, ← ContinuousLinearMap.integral_comp_comm Lφ
    (integrableOn_exp_smul_ergodicDiffusionL2Op h hlam u)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change Real.exp (-(lam * r)) * ⟪φ, ergodicDiffusionL2Op h r u⟫_ℝ = _
  exact congrArg _ (real_inner_comm _ _)

private lemma ergodicResolvent_eq_fellerGreenResolvent_toLp {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    let u := ergodicScaleStieltjes h
    let v := ergodicSpeedStieltjes h
    let e := scaleOrderIso u (continuous_ergodicScaleStieltjes h)
      (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
      (tendsto_ergodicScaleStieltjes_atBot h)
    let w := naturalSpeed e v
    ∃ K : ℝ, 0 ≤ K ∧ (∀ z, K < |z| → g (e.symm z) = 0) ∧
      ∃ hf_lp : MemLp (fun x ↦ fellerGreenResolvent w lam K (fun z ↦ g (e.symm z)) (e x)) 2
          (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)),
        ergodicResolvent h lam (hg_lp.toLp g) =
          hf_lp.toLp (fun x ↦ fellerGreenResolvent w lam K (fun z ↦ g (e.symm z)) (e x)) := by
  let P := ergodicDiffusionPathLaw b σ
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  let u := ergodicScaleStieltjes h
  let v := ergodicSpeedStieltjes h
  let e := scaleOrderIso u (continuous_ergodicScaleStieltjes h)
    (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
    (tendsto_ergodicScaleStieltjes_atBot h)
  let w := naturalSpeed e v
  let Q := scaleTransformLaw e P
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hw_strict : StrictMono w := strictMono_naturalSpeed e (strictMono_ergodicSpeedStieltjes h)
  have hQ : IsFellerDiffusion StieltjesFunction.id w Q :=
    (isFellerDiffusion_iff_naturalScale u v (continuous_ergodicScaleStieltjes h)
      (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
      (tendsto_ergodicScaleStieltjes_atBot h) P).mp hP
  let g_nat : ℝ → ℝ := fun z ↦ g (e.symm z)
  have hgnat_cont : Continuous g_nat := hg_cont.comp e.symm.continuous
  have hgnat_cs : HasCompactSupport g_nat := hg_cs.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨K_raw, hK_raw⟩ := hgnat_cs.isBounded.subset_closedBall (0 : ℝ)
  set K : ℝ := max K_raw 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hgnat_supp (z : ℝ) (hz : K < |z|) : g_nat z = 0 := by
    by_contra hne
    have hmem : z ∈ Metric.closedBall (0 : ℝ) K_raw := hK_raw (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left K_raw 0]
  let f : ℝ → ℝ := fun x ↦ fellerGreenResolvent w lam K g_nat (e x)
  obtain ⟨hf_nat_cont, ⟨Mf, hMf⟩, _⟩ :=
    hasFellerGen_fellerGreenResolvent hw_strict hlam hK0 hgnat_cont hgnat_supp
  have hf_cont : Continuous f := hf_nat_cont.comp e.continuous
  have hf_lp : MemLp f 2 π :=
    MemLp.of_bound hf_cont.aestronglyMeasurable (max Mf 0)
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le ((hMf (e x)).trans (le_max_left _ _)))
  refine ⟨K, hK0, hgnat_supp, hf_lp, ?_⟩
  obtain ⟨Mg_raw, hMg_raw⟩ := hg_cs.exists_bound_of_continuous hg_cont
  set Mg : ℝ := max Mg_raw 0
  have hMg (x : ℝ) : |g x| ≤ Mg :=
    (show |g x| ≤ Mg_raw by simpa [Real.norm_eq_abs] using hMg_raw x).trans (le_max_left _ _)
  apply ext_inner_right ℝ
  intro φ
  rw [inner_ergodicResolvent_eq h hlam, L2.inner_def]
  have hinner_r (r : ℝ) (hr : 0 ≤ r) :
      ⟪ergodicDiffusionL2Op h r (hg_lp.toLp g), φ⟫_ℝ =
        ∫ x, (φ : ℝ → ℝ) x * (∫ ω, g (ω r.toNNReal) ∂P x) ∂π := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ergodicDiffusionL2Op_toLp_ae h hr hg_cont.measurable hMg hg_lp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  let μr : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ ∫ ω, g (ω p.1.toNNReal) ∂P p.2) :=
    measurable_integral_pathLaw hP.isMarkovPathLawFamily
      (α := ℝ) (F := fun q ↦ g (q.2.2 q.1.toNNReal))
      (hg_cont.measurable.comp (continuous_eval.measurable.comp
        (measurable_snd.snd.prodMk (measurable_real_toNNReal.comp measurable_fst))))
  have hprod_int : Integrable (Function.uncurry fun (r x : ℝ) ↦
      Real.exp (-(lam * r)) * ((φ : ℝ → ℝ) x * ∫ ω, g (ω r.toNNReal) ∂P x)) (μr.prod π) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-(lam * p.1)) * (|(φ : ℝ → ℝ) p.2| * Mg)) (μr.prod π) :=
      (integrableOn_exp_neg_mul_Ioi hlam).mul_prod
        (((Lp.memLp φ).integrable one_le_two).abs.mul_const Mg)
    have haesm : AEStronglyMeasurable (Function.uncurry fun (r x : ℝ) ↦
        Real.exp (-(lam * r)) * ((φ : ℝ → ℝ) x * ∫ ω, g (ω r.toNNReal) ∂P x)) (μr.prod π) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable).mul
        (((Lp.aestronglyMeasurable φ).measurable_mk.comp measurable_snd).mul hF_meas)
        |>.aestronglyMeasurable).congr <| by
          filter_upwards
            [Measure.quasiMeasurePreserving_snd.ae (Lp.aestronglyMeasurable φ).ae_eq_mk] with p hp
          dsimp [Function.uncurry]; rw [hp]
    refine hdom.mono' haesm (.of_forall fun p ↦ ?_)
    have := hP.isProbabilityMeasure p.2
    have hbd : |∫ ω, g (ω p.1.toNNReal) ∂P p.2| ≤ Mg := by
      simpa [Real.norm_eq_abs, probReal_univ, one_mul] using
        norm_integral_le_of_norm_le_const (μ := P p.2)
          (f := fun ω : C(ℝ≥0, ℝ) ↦ g (ω p.1.toNNReal)) (C := Mg)
          (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMg _))
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)) (Real.exp_pos _).le
  have hlhs_eq : ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
      ⟪ergodicDiffusionL2Op h r (hg_lp.toLp g), φ⟫_ℝ =
      ∫ r, ∫ x, Real.exp (-(lam * r)) *
        ((φ : ℝ → ℝ) x * ∫ ω, g (ω r.toNNReal) ∂P x) ∂π ∂μr := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hinner_r r hr.le, ← integral_const_mul]
  rw [hlhs_eq, integral_integral_swap hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [hf_lp.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]
  have hpull : ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
      ((φ : ℝ → ℝ) x * ∫ ω, g (ω r.toNNReal) ∂P x) =
      (φ : ℝ → ℝ) x * ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
        ∫ ω, g (ω r.toNNReal) ∂P x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  dsimp only [μr]
  rw [hpull]
  congr 1
  have hscale_eq (r : ℝ) :
      ∫ ω, g (ω r.toNNReal) ∂P x = ∫ ω, g_nat (ω r.toNNReal) ∂Q (e x) := by
    dsimp only [Q, g_nat]
    rw [scaleTransformLaw_def, OrderIso.symm_apply_apply,
      integral_map (pathOrderHomeomorph e).continuous.measurable.aemeasurable
        (f := fun ω : C(ℝ≥0, ℝ) ↦ g (e.symm (ω r.toNNReal)))
        (hgnat_cont.comp (continuous_eval_const r.toNNReal)).measurable.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [pathOrderHomeomorph_def]
  simp_rw [hscale_eq]
  exact laplace_expectation_eq_fellerGreenResolvent hw_strict hQ hlam hK0 hgnat_cont hgnat_supp
    (e x)

/-- Dirichlet energy bound for `f x = fellerGreenResolvent w λ K (g ∘ e⁻¹) (e x)`
via `HasFellerGen` C¹ regularity, boundary-sign IBP on `[-R, R]`, and monotone convergence. -/
private lemma fellerGreenResolvent_energy_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam K : ℝ} (hlam : 0 < lam) (hK0 : 0 ≤ K) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_cs : HasCompactSupport g)
    (hgnat_supp : ∀ z, K < |z| →
      g ((scaleOrderIso (ergodicScaleStieltjes h) (continuous_ergodicScaleStieltjes h)
        (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
        (tendsto_ergodicScaleStieltjes_atBot h)).symm z) = 0) :
    let u := ergodicScaleStieltjes h
    let v := ergodicSpeedStieltjes h
    let e := scaleOrderIso u (continuous_ergodicScaleStieltjes h)
      (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
      (tendsto_ergodicScaleStieltjes_atBot h)
    let f : ℝ → ℝ := fun x ↦ fellerGreenResolvent (naturalSpeed e v) lam K (fun z ↦ g (e.symm z))
      (e x)
    (∀ l r : ℝ, l ≤ r → AbsolutelyContinuousOnInterval f l r) ∧
      Integrable (fun x ↦ σ x ^ 2 * deriv f x ^ 2 *
        diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x) volume ∧
      (1 / 2 : ℝ) * (∫ x, σ x ^ 2 * deriv f x ^ 2 *
          diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x) ≤
        ∫ x, f x * (g x - lam * f x) *
          diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let ρ := diffusionInvariantDensity b a
  let Z := diffusionInvariantZ b a
  let u := ergodicScaleStieltjes h
  let v := ergodicSpeedStieltjes h
  let e := scaleOrderIso u (continuous_ergodicScaleStieltjes h)
    (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
    (tendsto_ergodicScaleStieltjes_atBot h)
  let w := naturalSpeed e v
  let g_nat : ℝ → ℝ := fun z ↦ g (e.symm z)
  let f : ℝ → ℝ := fun x ↦ fellerGreenResolvent w lam K g_nat (e x)
  have hZ_pos : 0 < Z := diffusionInvariantZ_pos h
  have hw_strict : StrictMono w := strictMono_naturalSpeed e (strictMono_ergodicSpeedStieltjes h)
  have hgnat_cont : Continuous g_nat := hg_cont.comp e.symm.continuous
  obtain ⟨hf_nat_cont, ⟨Mf, hMf⟩, hfg_nat⟩ :=
    hasFellerGen_fellerGreenResolvent hw_strict hlam hK0 hgnat_cont hgnat_supp
  have hf_cont : Continuous f := hf_nat_cont.comp e.continuous
  have hfg : HasFellerGen u v f (fun x ↦ lam * f x - g x) := by
    rw [hasFellerGen_iff_naturalScale u v (continuous_ergodicScaleStieltjes h)
      (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
      (tendsto_ergodicScaleStieltjes_atBot h)]
    have h1 : f ∘ e.symm = fellerGreenResolvent w lam K g_nat := by
      ext z; dsimp [f]; rw [e.apply_symm_apply]
    have h2 : (fun x ↦ lam * f x - g x) ∘ e.symm =
        fun z ↦ lam * fellerGreenResolvent w lam K g_nat z - g_nat z := by
      ext z; dsimp [f, g_nat]; rw [e.apply_symm_apply]
    rw [h1, h2]; exact hfg_nat
  obtain ⟨D, _, hDv, hDu⟩ := hfg
  have hcont_sd : Continuous (scaleDeriv b a 0) :=
    continuous_scaleDeriv h.continuous_b h.continuous_a h.a_pos 0
  have hcont_sp : Continuous (speedDensity b a 0) :=
    continuous_speedDensity h.continuous_b h.continuous_a h.a_pos 0
  have hcont_h : Continuous (fun x ↦ lam * f x - g x) := (continuous_const.mul hf_cont).sub hg_cont
  have hD_int_eq (l r : ℝ) (hlr : l ≤ r) :
      D r - D l = ∫ z in l..r, speedDensity b a 0 z * (lam * f z - g z) := by
    rw [(hDv l r hlr).2, intervalIntegral.integral_of_le hlr]
    dsimp only [v]
    rw [ergodicSpeedStieltjes_measure_eq_withDensity, restrict_withDensity measurableSet_Ioc,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun x ↦ ENNReal.ofReal (speedDensity b (fun y ↦ σ y ^ 2) 0 x)) from
          ENNReal.measurable_ofReal.comp hcont_sp.measurable)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [ENNReal.toReal_ofReal (speedDensity_pos b (a := a) 0 (h.a_pos z)).le, smul_eq_mul]
  have hD_hasDeriv (x : ℝ) : HasDerivAt D (speedDensity b a 0 x * (lam * f x - g x)) x := by
    have heq : D = fun r ↦ D 0 + ∫ z in (0 : ℝ)..r, speedDensity b a 0 z * (lam * f z - g z) := by
      ext r
      rcases le_total 0 r with hr | hr
      · linarith [hD_int_eq 0 r hr]
      · rw [intervalIntegral.integral_symm]; linarith [hD_int_eq r 0 hr]
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hcont_sp.mul hcont_h).intervalIntegrable 0 x)
      ((hcont_sp.mul hcont_h).stronglyMeasurableAtFilter volume (𝓝 x))
      (hcont_sp.mul hcont_h).continuousAt).const_add (D 0)
  have hD_cont : Continuous D :=
    continuous_iff_continuousAt.mpr fun x ↦ (hD_hasDeriv x).continuousAt
  have hf_int_eq (l r : ℝ) (hlr : l ≤ r) : f r - f l = ∫ y in l..r, scaleDeriv b a 0 y * D y := by
    rw [(hDu l r hlr).2, intervalIntegral.integral_of_le hlr]
    dsimp only [u]
    rw [ergodicScaleStieltjes_measure_eq_withDensity, restrict_withDensity measurableSet_Ioc,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun x ↦ ENNReal.ofReal (scaleDeriv b (fun y ↦ σ y ^ 2) 0 x)) from
          ENNReal.measurable_ofReal.comp hcont_sd.measurable)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (scaleDeriv_pos b a 0 y).le, smul_eq_mul]
  have hf_hasDeriv (x : ℝ) : HasDerivAt f (scaleDeriv b a 0 x * D x) x := by
    have heq : f = fun r ↦ f 0 + ∫ y in (0 : ℝ)..r, scaleDeriv b a 0 y * D y := by
      ext r
      rcases le_total 0 r with hr | hr
      · linarith [hf_int_eq 0 r hr]
      · rw [intervalIntegral.integral_symm]; linarith [hf_int_eq r 0 hr]
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hcont_sd.mul hD_cont).intervalIntegrable 0 x)
      ((hcont_sd.mul hD_cont).stronglyMeasurableAtFilter volume (𝓝 x))
      (hcont_sd.mul hD_cont).continuousAt).const_add (f 0)
  have hf_deriv (x : ℝ) : deriv f x = scaleDeriv b a 0 x * D x := (hf_hasDeriv x).deriv
  have hdf_cont : Continuous (deriv f) := by
    rw [show deriv f = scaleDeriv b a 0 * D from funext hf_deriv]
    exact hcont_sd.mul hD_cont
  have hf_ac (l r : ℝ) (_ : l ≤ r) : AbsolutelyContinuousOnInterval f l r :=
    ((contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf_hasDeriv x).differentiableAt, hdf_cont⟩).contDiffOn
      ).absolutelyContinuousOnInterval
  have hen_cont : Continuous (fun x ↦ a x * deriv f x ^ 2 * ρ x) :=
    (h.continuous_a.mul (hdf_cont.pow 2)).mul (continuous_diffusionInvariantDensity h)
  have hprod_deriv (x : ℝ) : HasDerivAt (fun z ↦ f z * D z)
      (Z * (a x * deriv f x ^ 2 * ρ x) + 2 * Z * (f x * (lam * f x - g x) * ρ x)) x := by
    refine ((hf_hasDeriv x).mul (hD_hasDeriv x)).congr_deriv ?_
    have hsd_ne : scaleDeriv b a 0 x ≠ 0 := (scaleDeriv_pos b a 0 x).ne'
    have ha_ne : a x ≠ 0 := (h.a_pos x).ne'
    have hZ_ne : diffusionInvariantZ b a ≠ 0 := hZ_pos.ne'
    dsimp only [ρ, Z]
    rw [hf_deriv x, diffusionInvariantDensity_eq_speedDensity_div b a x, speedDensity_apply b a 0 x]
    field_simp [hsd_ne, ha_ne, hZ_ne]
  obtain ⟨hψd_cont, hψd_pos, hψd_anti, _⟩ := hasFellerGen_fellerPsiDown_and_antitone hw_strict hlam
  obtain ⟨hψu_cont, hψu_pos, hψu_mono, _⟩ := hasFellerGen_fellerPsiUp_and_monotone hw_strict hlam
  let R₀ : ℝ := max (max |e.symm (K + 1)| |e.symm (-K - 1)|) 0 + 1
  have hR0_nn : 0 ≤ R₀ := by
    dsimp [R₀]; linarith [le_max_right (max |e.symm (K + 1)| |e.symm (-K - 1)|) (0 : ℝ)]
  have hfin_en (R : ℝ) (hR : R₀ ≤ R) :
      (1 / 2 : ℝ) * (∫ x in Ioc (-R) R, a x * deriv f x ^ 2 * ρ x) ≤
        ∫ x in Ioc (-R) R, f x * (g x - lam * f x) * ρ x := by
    have hR_gt : e.symm (K + 1) < R := by
      dsimp [R₀] at hR
      linarith [le_abs_self (e.symm (K + 1)), le_max_left |e.symm (K + 1)| |e.symm (-K - 1)|,
        le_max_left (max |e.symm (K + 1)| |e.symm (-K - 1)|) 0]
    have hnegR_lt : -R < e.symm (-K - 1) := by
      dsimp [R₀] at hR
      linarith [neg_abs_le (e.symm (-K - 1)), le_max_right |e.symm (K + 1)| |e.symm (-K - 1)|,
        le_max_left (max |e.symm (K + 1)| |e.symm (-K - 1)|) 0]
    let Winv : ℝ := (∫ y, (fellerEigenPhi w lam y)⁻¹ ^ 2)⁻¹
    have hright_sign : f R * D R ≤ 0 := by
      let c_pos : ℝ := Winv * ∫ z in Ioc (-K - 1) (K + 1), fellerPsiUp w lam z * g_nat z ∂w.measure
      have hev_right : f =ᶠ[𝓝 R] fun x ↦ c_pos * fellerPsiDown w lam (e x) := by
        filter_upwards [(isOpen_Ioi (a := e.symm (K + 1))).mem_nhds hR_gt] with x hx
        have hex_gt : K + 1 < e x := by simpa using e.strictMono hx
        have hle1 : -K - 1 ≤ e x := by linarith
        have hnot2 : ¬ e x ≤ K + 1 := not_le.mpr hex_gt
        dsimp only [f, c_pos, Winv]; rw [fellerGreenResolvent_apply]
        simp only [hle1, hnot2, ↓reduceIte, mul_zero, add_zero]
        have hzero : ∫ z in Ioc (K + 1) (e x), fellerPsiUp w lam z * g_nat z ∂w.measure = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
            dsimp only [g_nat]
            rw [hgnat_supp z (lt_of_lt_of_le (by linarith [hz.1]) (le_abs_self z)), mul_zero]
        have hint : IntegrableOn (fun z ↦ fellerPsiUp w lam z * g_nat z)
            (Ioc (-K - 1) (e x)) w.measure :=
          ((hψu_cont.mul hgnat_cont).continuousOn.integrableOn_Icc (μ := w.measure)).mono_set
            Ioc_subset_Icc_self
        rw [(Ioc_union_Ioc_eq_Ioc (by linarith) hex_gt.le).symm,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint.mono_set (Ioc_subset_Ioc_right hex_gt.le))
            (hint.mono_set (Ioc_subset_Ioc_left (by linarith))), hzero, add_zero]; ring
      have hd_r := ((hf_hasDeriv R).congr_of_eventuallyEq hev_right.symm).const_mul c_pos
      have hlim : c_pos * (scaleDeriv b a 0 R * D R) ≤ 0 :=
        le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd_r).mono_left
          (nhdsWithin_mono R (s := Ioi R) fun t ht ↦ ne_of_gt ht)) (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hRlt : R < t := ht
          rw [slope_def_field, div_eq_inv_mul,
            show c_pos * (c_pos * fellerPsiDown w lam (e t)) -
              c_pos * (c_pos * fellerPsiDown w lam (e R)) =
              c_pos ^ 2 * (fellerPsiDown w lam (e t) - fellerPsiDown w lam (e R)) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr hRlt.le))
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c_pos)
              (sub_nonpos.mpr (hψd_anti (e.monotone hRlt.le)))))
      have hprod_le : f R * (scaleDeriv b a 0 R * D R) ≤ 0 := by
        rw [hev_right.self_of_nhds,
          show c_pos * fellerPsiDown w lam (e R) * (scaleDeriv b a 0 R * D R) =
            fellerPsiDown w lam (e R) * (c_pos * (scaleDeriv b a 0 R * D R)) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (hψd_pos (e R)).le hlim
      nlinarith [scaleDeriv_pos b a 0 R]
    have hleft_sign : 0 ≤ f (-R) * D (-R) := by
      let c_neg : ℝ := Winv * ∫ z in Ioc (-K - 1) (K + 1),
        fellerPsiDown w lam z * g_nat z ∂w.measure
      have hev_left : f =ᶠ[𝓝 (-R)] fun x ↦ c_neg * fellerPsiUp w lam (e x) := by
        filter_upwards [(isOpen_Iio (a := e.symm (-K - 1))).mem_nhds hnegR_lt] with x hx
        have hex_lt : e x < -K - 1 := by simpa using e.strictMono hx
        have hnot1 : ¬ -K - 1 ≤ e x := not_le.mpr hex_lt
        have hle2 : e x ≤ K + 1 := by linarith
        dsimp only [f, c_neg, Winv]; rw [fellerGreenResolvent_apply]
        simp only [hnot1, hle2, ↓reduceIte, mul_zero, zero_add]
        have hzero : ∫ z in Ioc (e x) (-K - 1), fellerPsiDown w lam z * g_nat z ∂w.measure = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
            dsimp only [g_nat]
            rw [hgnat_supp z (lt_of_lt_of_le (by linarith [hz.2]) (neg_le_abs z)), mul_zero]
        have hint : IntegrableOn (fun z ↦ fellerPsiDown w lam z * g_nat z)
            (Ioc (e x) (K + 1)) w.measure :=
          ((hψd_cont.mul hgnat_cont).continuousOn.integrableOn_Icc (μ := w.measure)).mono_set
            Ioc_subset_Icc_self
        rw [(Ioc_union_Ioc_eq_Ioc hex_lt.le (by linarith)).symm,
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint.mono_set (Ioc_subset_Ioc_right (by linarith)))
            (hint.mono_set (Ioc_subset_Ioc_left hex_lt.le)), hzero, zero_add]; ring
      have hd_l := ((hf_hasDeriv (-R)).congr_of_eventuallyEq hev_left.symm).const_mul c_neg
      have hlim : 0 ≤ c_neg * (scaleDeriv b a 0 (-R) * D (-R)) :=
        ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd_l).mono_left
          (nhdsWithin_mono (-R) (s := Ioi (-R)) fun t ht ↦ ne_of_gt ht)) (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hRlt : -R < t := ht
          rw [slope_def_field, div_eq_inv_mul,
            show c_neg * (c_neg * fellerPsiUp w lam (e t)) -
              c_neg * (c_neg * fellerPsiUp w lam (e (-R))) =
              c_neg ^ 2 * (fellerPsiUp w lam (e t) - fellerPsiUp w lam (e (-R))) by ring]
          exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hRlt.le))
            (mul_nonneg (sq_nonneg c_neg) (sub_nonneg.mpr (hψu_mono (e.monotone hRlt.le)))))
      have hprod_ge : 0 ≤ f (-R) * (scaleDeriv b a 0 (-R) * D (-R)) := by
        rw [hev_left.self_of_nhds,
          show c_neg * fellerPsiUp w lam (e (-R)) * (scaleDeriv b a 0 (-R) * D (-R)) =
            fellerPsiUp w lam (e (-R)) * (c_neg * (scaleDeriv b a 0 (-R) * D (-R))) by ring]
        exact mul_nonneg (hψu_pos (e (-R))).le hlim
      nlinarith [scaleDeriv_pos b a 0 (-R)]
    have hcont_rhs : Continuous (fun x ↦ f x * (lam * f x - g x) * ρ x) :=
      (hf_cont.mul hcont_h).mul (continuous_diffusionInvariantDensity h)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprod_deriv x)
      (((continuous_const.mul hen_cont).add (continuous_const.mul hcont_rhs)).intervalIntegrable
        (-R) R)
    have hadd := intervalIntegral.integral_add (μ := volume)
      (((continuous_const (y := Z)).mul hen_cont).intervalIntegrable (-R) R)
      (((continuous_const (y := 2 * Z)).mul hcont_rhs).intervalIntegrable (-R) R)
    dsimp only [Pi.mul_apply] at hadd
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hinner : (1 / 2 : ℝ) * (∫ x in (-R)..R, a x * deriv f x ^ 2 * ρ x) +
        ∫ x in (-R)..R, f x * (lam * f x - g x) * ρ x ≤ 0 := by nlinarith
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)] at hinner
    have hneg : ∫ x in Ioc (-R) R, f x * (lam * f x - g x) * ρ x =
        -(∫ x in Ioc (-R) R, f x * (g x - lam * f x) * ρ x) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
    linarith
  obtain ⟨Mg_raw, hMg_raw⟩ := hg_cs.exists_bound_of_continuous hg_cont
  set Mg : ℝ := max Mg_raw 0
  have hMg (x : ℝ) : |g x| ≤ Mg :=
    (show |g x| ≤ Mg_raw by simpa [Real.norm_eq_abs] using hMg_raw x).trans (le_max_left _ _)
  have hMf' (x : ℝ) : |f x| ≤ max Mf 0 := (hMf (e x)).trans (le_max_left _ _)
  have hrhs_int : Integrable (fun x ↦ f x * (g x - lam * f x) * ρ x) volume := by
    let B : ℝ := max Mf 0 * (Mg + lam * max Mf 0)
    refine ((integrable_diffusionInvariantDensity h).mul_const B).mono'
      ((hf_cont.mul (hg_cont.sub (continuous_const.mul hf_cont))).mul
        (continuous_diffusionInvariantDensity h)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (diffusionInvariantDensity_pos h x)]
    have hsub : |g x - lam * f x| ≤ Mg + lam * max Mf 0 :=
      (abs_sub _ _).trans (add_le_add (hMg x) (by
        rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hMf' x) hlam.le))
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul (hMf' x) hsub (abs_nonneg _) (le_max_right _ _))
      (diffusionInvariantDensity_pos h x).le
    rw [mul_comm (diffusionInvariantDensity b _ x) B]; exact hmul
  have hen_nn (x : ℝ) : 0 ≤ a x * deriv f x ^ 2 * ρ x :=
    mul_nonneg (mul_nonneg (h.a_pos x).le (sq_nonneg _)) (diffusionInvariantDensity_pos h x).le
  have hmem_ev (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∈ Ioc (-(R₀ + n)) (R₀ + n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨by linarith [neg_abs_le x, (Nat.cast_le (α := ℝ)).mpr hn],
      by linarith [le_abs_self x, (Nat.cast_le (α := ℝ)).mpr hn]⟩
  have hlint_lim : Tendsto (fun n : ℕ ↦
      ∫⁻ x in Ioc (-(R₀ + n)) (R₀ + n), ENNReal.ofReal (a x * deriv f x ^ 2 * ρ x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (a x * deriv f x ^ 2 * ρ x))) := by
    have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
      (fun n ↦ (ENNReal.measurable_ofReal.comp hen_cont.measurable).indicator measurableSet_Ioc
        |>.aemeasurable)
      (.of_forall fun x m n hmn ↦ by
        dsimp only
        by_cases hm : x ∈ Ioc (-(R₀ + m)) (R₀ + m)
        · have hn : x ∈ Ioc (-(R₀ + n)) (R₀ + n) :=
            ⟨by linarith [hm.1, (Nat.cast_le (α := ℝ)).mpr hmn],
              by linarith [hm.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hm]; exact bot_le)
      (.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((hmem_ev x).mono fun n hn ↦ (Set.indicator_of_mem hn _).symm))
    simpa only [lintegral_indicator measurableSet_Ioc, Function.comp_apply] using hmct
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      ∫ x in Ioc (-(R₀ + n)) (R₀ + n), f x * (g x - lam * f x) * ρ x) atTop
      (𝓝 (∫ x, f x * (g x - lam * f x) * ρ x)) := by
    have hdom_lim : Tendsto (fun n : ℕ ↦ ∫ x, (Ioc (-(R₀ + n)) (R₀ + n)).indicator
        (fun y ↦ f y * (g y - lam * f y) * ρ y) x) atTop
        (𝓝 (∫ x, f x * (g x - lam * f x) * ρ x)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ |f x * (g x - lam * f x) * ρ x|)
        (fun n ↦ hrhs_int.aestronglyMeasurable.indicator measurableSet_Ioc) hrhs_int.abs
        (fun n ↦ .of_forall fun x ↦ by
          by_cases hx : x ∈ Ioc (-(R₀ + n)) (R₀ + n)
          · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact abs_nonneg _)
        (.of_forall fun x ↦ tendsto_const_nhds.congr'
          ((hmem_ev x).mono fun n hn ↦ (Set.indicator_of_mem hn _).symm))
    simpa only [integral_indicator measurableSet_Ioc] using hdom_lim
  have hrhs_nn : 0 ≤ ∫ x, f x * (g x - lam * f x) * ρ x :=
    ge_of_tendsto hrhs_lim (.of_forall fun n ↦ by
      linarith [hfin_en (R₀ + n) (by linarith),
        integral_nonneg (μ := volume.restrict (Ioc (-(R₀ + n)) (R₀ + n)))
          (f := fun x ↦ a x * deriv f x ^ 2 * ρ x) hen_nn])
  have hlint_le : ∫⁻ x, ENNReal.ofReal (a x * deriv f x ^ 2 * ρ x) ≤
      ENNReal.ofReal (2 * ∫ x, f x * (g x - lam * f x) * ρ x) := by
    refine le_of_tendsto_of_tendsto hlint_lim
      ((ENNReal.continuous_ofReal.tendsto _).comp (hrhs_lim.const_mul 2)) (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    have hint_n : IntegrableOn (fun x ↦ a x * deriv f x ^ 2 * ρ x)
        (Ioc (-(R₀ + n)) (R₀ + n)) volume :=
      hen_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall hen_nn)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hfin_en (R₀ + n) (by linarith)])
  have hen_int : Integrable (fun x ↦ a x * deriv f x ^ 2 * ρ x) volume := by
    refine ⟨hen_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      show (fun x ↦ ‖a x * deriv f x ^ 2 * ρ x‖ₑ) =
        fun x ↦ ENNReal.ofReal (a x * deriv f x ^ 2 * ρ x) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hen_nn x)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_ac, hen_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hen_int (.of_forall hen_nn)] at hlint_le
  linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hrhs_nn)).mp hlint_le]

/-- Resolvent Poincaré inequality for centered `g ∈ C_c(ℝ)`. -/
private lemma resolvent_poincare_cc {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hg_lp : MemLp g 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
    let g₀ : Lp ℝ 2 π := hg_lp.toLp g - (∫ x, g x ∂π) • ergodicConstOne h
    (lam + (diffusionPoincareConst b (fun y ↦ σ y ^ 2))⁻¹) *
        ‖ergodicResolvent h lam g₀‖ ^ 2 ≤
      ⟪ergodicResolvent h lam g₀, g₀⟫_ℝ := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π := diffusionInvariantMeasure b a
  let ρ := diffusionInvariantDensity b a
  let C_P := diffusionPoincareConst b a
  let e := scaleOrderIso (ergodicScaleStieltjes h) (continuous_ergodicScaleStieltjes h)
    (strictMono_ergodicScaleStieltjes h) (tendsto_ergodicScaleStieltjes_atTop h)
    (tendsto_ergodicScaleStieltjes_atBot h)
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  obtain ⟨K, hK0, hgnat_supp, hf_lp, hRf_eq⟩ :=
    ergodicResolvent_eq_fellerGreenResolvent_toLp h hlam hg_cont hg_cs hg_lp
  let f : ℝ → ℝ := fun x ↦ fellerGreenResolvent (naturalSpeed e (ergodicSpeedStieltjes h)) lam K
    (fun z ↦ g (e.symm z)) (e x)
  obtain ⟨hf_ac, hen_int, hen_global⟩ :=
    fellerGreenResolvent_energy_le h hlam hK0 hg_cont hg_cs hgnat_supp
  have hpoinc := (variance_le_diffusionPoincareConst h hf_ac hen_int).2
  have hvar_le : Var[f; π] ≤ C_P * ∫ x, f x * (g x - lam * f x) * ρ x := by
    have : C_P / 2 * ∫ x, a x * deriv f x ^ 2 * ρ x =
        C_P * ((1 / 2 : ℝ) * ∫ x, a x * deriv f x ^ 2 * ρ x) := by ring
    linarith [hpoinc, mul_le_mul_of_nonneg_left hen_global hCP_pos.le]
  let m : ℝ := ∫ x, g x ∂π
  let g₀ : Lp ℝ 2 π := hg_lp.toLp g - m • ergodicConstOne h
  let f₀ : Lp ℝ 2 π := ergodicResolvent h lam g₀
  have hf₀_eq : f₀ = hf_lp.toLp f - (lam⁻¹ * m) • ergodicConstOne h := by
    dsimp only [f₀, g₀]
    rw [ergodicResolvent_sub h hlam, ergodicResolvent_smul, ergodicResolvent_ergodicConstOne h hlam,
      hRf_eq, smul_smul, mul_comm m lam⁻¹]
  have hf_mean : ∫ x, f x ∂π = lam⁻¹ * m := by
    have h1 : ⟪ergodicResolvent h lam (hg_lp.toLp g), ergodicConstOne h⟫_ℝ = lam⁻¹ * m := by
      rw [inner_ergodicResolvent_eq h hlam]
      have hconst (r : ℝ) :
          ⟪ergodicDiffusionL2Op h r (hg_lp.toLp g), ergodicConstOne h⟫_ℝ = m := by
        rw [inner_ergodicDiffusionL2Op_symm h r, ergodicDiffusionL2Op_ergodicConstOne, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
        rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      simp_rw [hconst, integral_mul_const, integral_exp_neg_mul_Ioi hlam]
    have h2 : ⟪hf_lp.toLp f, ergodicConstOne h⟫_ℝ = ∫ x, f x ∂π := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxf hx1
      rw [hxf, hx1, RCLike.inner_apply, conj_trivial, one_mul]
    rw [← h2, ← hRf_eq, h1]
  have hf₀_ae : (f₀ : ℝ → ℝ) =ᵐ[π] fun x ↦ f x - lam⁻¹ * m := by
    rw [hf₀_eq]
    filter_upwards [Lp.coeFn_sub (hf_lp.toLp f) ((lam⁻¹ * m) • ergodicConstOne h),
      hf_lp.coeFn_toLp, Lp.coeFn_smul (lam⁻¹ * m) (ergodicConstOne h),
      coeFn_ergodicConstOne h] with x hsub hxf hsm hx1
    rw [hsub, Pi.sub_apply, hxf, hsm, Pi.smul_apply, smul_eq_mul, hx1, mul_one]
  have hg₀_ae : (g₀ : ℝ → ℝ) =ᵐ[π] fun x ↦ g x - m := by
    filter_upwards [Lp.coeFn_sub (hg_lp.toLp g) (m • ergodicConstOne h), hg_lp.coeFn_toLp,
      Lp.coeFn_smul m (ergodicConstOne h), coeFn_ergodicConstOne h] with x hsub hxg hsm hx1
    rw [hsub, Pi.sub_apply, hxg, hsm, Pi.smul_apply, smul_eq_mul, hx1, mul_one]
  have hf₀_norm_sq : ‖f₀‖ ^ 2 = Var[f; π] := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      variance_eq_integral hf_lp.aemeasurable, hf_mean]
    refine integral_congr_ae ?_; filter_upwards [hf₀_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hinner_eq : ∫ x, f x * (g x - lam * f x) * ρ x = ⟪f₀, g₀⟫_ℝ - lam * ‖f₀‖ ^ 2 := by
    rw [← integral_diffusionInvariantMeasure_eq h (fun x ↦ f x * (g x - lam * f x))]
    have hsub_eq : ⟪f₀, g₀⟫_ℝ - lam * ‖f₀‖ ^ 2 =
        ∫ x, (f x - lam⁻¹ * m) * ((g x - m) - lam * (f x - lam⁻¹ * m)) ∂π := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      have h1 : Integrable (fun x ↦ (f x - lam⁻¹ * m) * (g x - m)) π :=
        (hf_lp.sub (memLp_const _)).integrable_mul (hg_lp.sub (memLp_const _))
      have h2 : Integrable (fun x ↦ (f x - lam⁻¹ * m) * (f x - lam⁻¹ * m)) π :=
        (hf_lp.sub (memLp_const _)).integrable_mul (hf_lp.sub (memLp_const _))
      have heq1 : ∫ x, ⟪(f₀ : ℝ → ℝ) x, (g₀ : ℝ → ℝ) x⟫_ℝ ∂π =
          ∫ x, (f x - lam⁻¹ * m) * (g x - m) ∂π := by
        refine integral_congr_ae ?_; filter_upwards [hf₀_ae, hg₀_ae] with x hxf hxg
        rw [hxf, hxg, RCLike.inner_apply, conj_trivial, mul_comm]
      have heq2 : ∫ x, ⟪(f₀ : ℝ → ℝ) x, (f₀ : ℝ → ℝ) x⟫_ℝ ∂π =
          ∫ x, (f x - lam⁻¹ * m) * (f x - lam⁻¹ * m) ∂π := by
        refine integral_congr_ae ?_; filter_upwards [hf₀_ae] with x hxf
        rw [hxf, RCLike.inner_apply, conj_trivial]
      rw [heq1, heq2, ← integral_const_mul lam, ← integral_sub h1 (h2.const_mul lam)]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [hsub_eq]
    have hsimp (x : ℝ) : (f x - lam⁻¹ * m) * ((g x - m) - lam * (f x - lam⁻¹ * m)) =
        f x * (g x - lam * f x) - (lam⁻¹ * m) * (g x - lam * f x) := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp [hlam_ne]; ring
    simp_rw [hsimp]
    have hint1 : Integrable (fun x ↦ f x * (g x - lam * f x)) π :=
      hf_lp.integrable_mul (hg_lp.sub (hf_lp.const_mul lam))
    have hint2 : Integrable (fun x ↦ lam⁻¹ * m * (g x - lam * f x)) π :=
      ((hg_lp.integrable one_le_two).sub
        ((hf_lp.integrable one_le_two).const_mul lam)).const_mul (lam⁻¹ * m)
    rw [integral_sub hint1 hint2, integral_const_mul (lam⁻¹ * m),
      integral_sub (hg_lp.integrable one_le_two) ((hf_lp.integrable one_le_two).const_mul lam),
      integral_const_mul lam, hf_mean, show lam * (lam⁻¹ * m) = m by field_simp [hlam.ne'],
      sub_self, mul_zero, sub_zero]
  rw [← hf₀_norm_sq, hinner_eq] at hvar_le
  have hdiv := (div_le_iff₀ hCP_pos).mpr
    (by linarith : ‖f₀‖ ^ 2 ≤ (⟪f₀, g₀⟫_ℝ - lam * ‖f₀‖ ^ 2) * C_P)
  have : (lam + C_P⁻¹) * ‖f₀‖ ^ 2 = lam * ‖f₀‖ ^ 2 + ‖f₀‖ ^ 2 / C_P := by ring
  dsimp only [f₀, g₀, C_P] at this hdiv ⊢
  linarith

/-- Extension of the Poincaré resolvent quadratic inequality to all `w ∈ 1^⊥ ⊂ Lp ℝ 2 π`. -/
private lemma resolvent_poincare_orth {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {lam : ℝ} (hlam : 0 < lam)
    {w : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hw : ⟪w, ergodicConstOne h⟫_ℝ = 0) :
    (lam + (diffusionPoincareConst b (fun y ↦ σ y ^ 2))⁻¹) *
        ‖ergodicResolvent h lam w‖ ^ 2 ≤
      ⟪ergodicResolvent h lam w, w⟫_ℝ := by
  let π := diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hC_nn : 0 ≤ lam + (diffusionPoincareConst b (fun y ↦ σ y ^ 2))⁻¹ :=
    add_nonneg hlam.le (inv_nonneg.mpr (diffusionPoincareConst_nonneg b _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K : ℝ := (lam + (diffusionPoincareConst b (fun y ↦ σ y ^ 2))⁻¹) *
      (2 * lam⁻¹ * (2 * ‖w‖ + 1)) * (2 * lam⁻¹) +
    lam⁻¹ * (2 * ‖w‖ + 1) + 2 * lam⁻¹ * (2 * ‖w‖ + 1) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set δ : ℝ := min (ε / (2 * K)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨g, hg_cont, hg_cs, hg_lp, hw_g⟩ := exists_cc_approx_Lp w hδ_pos
  let m : ℝ := ∫ x, g x ∂π
  let g₀ : Lp ℝ 2 π := hg_lp.toLp g - m • ergodicConstOne h
  have hm_eq : m = ⟪hg_lp.toLp g - w, ergodicConstOne h⟫_ℝ := by
    rw [inner_sub_left, hw, sub_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_lp.coeFn_toLp, coeFn_ergodicConstOne h] with x hxg hx1
    rw [hxg, hx1, RCLike.inner_apply, conj_trivial, one_mul]
  have h1_norm : ‖ergodicConstOne h‖ = 1 := norm_ergodicConstOne h
  have hm_le : |m| ≤ δ := by
    rw [hm_eq, ← Real.norm_eq_abs]
    calc ‖⟪hg_lp.toLp g - w, ergodicConstOne h⟫_ℝ‖
        ≤ ‖hg_lp.toLp g - w‖ * ‖ergodicConstOne h‖ := norm_inner_le_norm _ _
      _ = ‖w - hg_lp.toLp g‖ := by rw [h1_norm, mul_one, norm_sub_rev]
      _ ≤ δ := hw_g
  have hwg₀ : ‖w - g₀‖ ≤ 2 * δ := by
    rw [show w - g₀ = (w - hg_lp.toLp g) + m • ergodicConstOne h by dsimp [g₀]; abel]
    calc ‖(w - hg_lp.toLp g) + m • ergodicConstOne h‖
        ≤ ‖w - hg_lp.toLp g‖ + ‖m • ergodicConstOne h‖ := norm_add_le _ _
      _ = ‖w - hg_lp.toLp g‖ + |m| := by rw [norm_smul, Real.norm_eq_abs, h1_norm, mul_one]
      _ ≤ 2 * δ := by linarith
  have hδ1 : 2 * δ ≤ 1 := by linarith [min_le_right (ε / (2 * K)) (1 / 2)]
  have hg₀_norm : ‖g₀‖ ≤ ‖w‖ + 1 := by
    rw [show ‖g₀‖ = ‖w - (w - g₀)‖ by congr 1; abel]; linarith [norm_sub_le w (w - g₀)]
  have hR_diff : ‖ergodicResolvent h lam w - ergodicResolvent h lam g₀‖ ≤ 2 * lam⁻¹ * δ := by
    rw [← ergodicResolvent_sub h hlam]
    exact (norm_ergodicResolvent_le h hlam _).trans
      (by linarith [mul_le_mul_of_nonneg_left hwg₀ (inv_nonneg.mpr hlam.le)])
  have hRw_le : ‖ergodicResolvent h lam w‖ ≤ lam⁻¹ * ‖w‖ := norm_ergodicResolvent_le h hlam w
  have hRg₀_le : ‖ergodicResolvent h lam g₀‖ ≤ lam⁻¹ * (‖w‖ + 1) :=
    (norm_ergodicResolvent_le h hlam g₀).trans
      (mul_le_mul_of_nonneg_left hg₀_norm (inv_nonneg.mpr hlam.le))
  have hsq_diff : |‖ergodicResolvent h lam w‖ ^ 2 - ‖ergodicResolvent h lam g₀‖ ^ 2| ≤
      lam⁻¹ * (2 * ‖w‖ + 1) * (2 * lam⁻¹ * δ) := by
    rw [show ‖ergodicResolvent h lam w‖ ^ 2 - ‖ergodicResolvent h lam g₀‖ ^ 2 =
        (‖ergodicResolvent h lam w‖ + ‖ergodicResolvent h lam g₀‖) *
          (‖ergodicResolvent h lam w‖ - ‖ergodicResolvent h lam g₀‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans hR_diff)
      (abs_nonneg _) (by positivity)
  have hinner_diff : |⟪ergodicResolvent h lam w, w⟫_ℝ - ⟪ergodicResolvent h lam g₀, g₀⟫_ℝ| ≤
      (2 * lam⁻¹ * (2 * ‖w‖ + 1) + lam⁻¹ * (2 * ‖w‖ + 1)) * δ := by
    have hsplit_in : ∀ (a b c d : Lp ℝ 2 π), ⟪a, b⟫_ℝ - ⟪c, d⟫_ℝ = ⟪a - c, b⟫_ℝ + ⟪c, b - d⟫_ℝ :=
      fun a b c d ↦ by rw [inner_sub_left, inner_sub_right]; ring
    rw [hsplit_in]
    have h1 : |⟪ergodicResolvent h lam w - ergodicResolvent h lam g₀, w⟫_ℝ| ≤
        2 * lam⁻¹ * δ * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hR_diff (norm_nonneg w))
    have h2 : |⟪ergodicResolvent h lam g₀, w - g₀⟫_ℝ| ≤ lam⁻¹ * (‖w‖ + 1) * (2 * δ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hRg₀_le hwg₀ (norm_nonneg _) (by positivity))
    have htri := abs_add_le ⟪ergodicResolvent h lam w - ergodicResolvent h lam g₀, w⟫_ℝ
      ⟪ergodicResolvent h lam g₀, w - g₀⟫_ℝ
    have hbd : 2 * lam⁻¹ * δ * ‖w‖ + lam⁻¹ * (‖w‖ + 1) * (2 * δ) ≤
        (2 * lam⁻¹ * (2 * ‖w‖ + 1) + lam⁻¹ * (2 * ‖w‖ + 1)) * δ := by
      have hnn : 0 ≤ lam⁻¹ * δ * (2 * ‖w‖ + 1) := by have := norm_nonneg w; positivity
      linarith [show (2 * lam⁻¹ * (2 * ‖w‖ + 1) + lam⁻¹ * (2 * ‖w‖ + 1)) * δ -
        (2 * lam⁻¹ * δ * ‖w‖ + lam⁻¹ * (‖w‖ + 1) * (2 * δ)) = lam⁻¹ * δ * (2 * ‖w‖ + 1) by ring]
    linarith
  have hbase := resolvent_poincare_cc h hlam hg_cont hg_cs hg_lp
  have hK_δ : K * δ ≤ ε / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (ε / (2 * K)) (1 / 2)) hK_pos.le
    linarith [show K * (ε / (2 * K)) = ε / 2 by field_simp [hK_pos.ne']]
  have hsq1 : (lam + (diffusionPoincareConst b (fun y ↦ σ y ^ 2))⁻¹) *
      (‖ergodicResolvent h lam w‖ ^ 2 - ‖ergodicResolvent h lam g₀‖ ^ 2) ≤
      (lam + (diffusionPoincareConst b (fun y ↦ σ y ^ 2))⁻¹) *
        (2 * lam⁻¹ * (2 * ‖w‖ + 1)) * (2 * lam⁻¹) * δ := by
    have hle1 : ‖ergodicResolvent h lam w‖ ^ 2 - ‖ergodicResolvent h lam g₀‖ ^ 2 ≤
        (2 * lam⁻¹ * (2 * ‖w‖ + 1)) * (2 * lam⁻¹) * δ := by
      have : 0 ≤ lam⁻¹ * (2 * ‖w‖ + 1) * (2 * lam⁻¹ * δ) := by positivity
      linarith [(abs_le.mp hsq_diff).2]
    linarith [mul_le_mul_of_nonneg_left hle1 hC_nn]
  have hin1 : ⟪ergodicResolvent h lam g₀, g₀⟫_ℝ - ⟪ergodicResolvent h lam w, w⟫_ℝ ≤
      (2 * lam⁻¹ * (2 * ‖w‖ + 1) + lam⁻¹ * (2 * ‖w‖ + 1)) * δ := by
    linarith [(abs_le.mp hinner_diff).1]
  dsimp [K] at hK_δ
  linarith [hbase, hsq1, hin1, hK_δ, hδ_pos, hε]

end ResolventPoincareEstimate

/-! ### 3. Grönwall Decay and Spectral Gap Theorem -/

section SpectralGap

private lemma ergodicDiffusionL2Op_resolvent_formula {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    ergodicDiffusionL2Op h t (ergodicResolvent h lam u) =
      Real.exp (lam * t) • (ergodicResolvent h lam u -
        ∫ r in (0 : ℝ)..t, Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u) := by
  have hint := integrableOn_exp_smul_ergodicDiffusionL2Op h hlam u
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
  have hsum : ergodicResolvent h lam u =
      (∫ r in (0 : ℝ)..t, Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u) +
        ∫ r in Ioi t, Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u := by
    dsimp only [ergodicResolvent]
    rw [intervalIntegral.integral_of_le ht, ← Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht))]
  have htail : ∫ r in Ioi t, Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u =
      Real.exp (-(lam * t)) • ergodicDiffusionL2Op h t (ergodicResolvent h lam u) := by
    have hshift : ∫ r in Ioi t, Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * (s + t))) • ergodicDiffusionL2Op h (s + t) u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (μ := volume) _ t]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : 0 < s
      · simp [hs, (by linarith : t < s + t)]
      · simp [hs, (by linarith : ¬ t < s + t)]
    rw [hshift, ergodicDiffusionL2Op_ergodicResolvent_comm h hlam ht u, ergodicResolvent,
      ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [ergodicDiffusionL2Op_add h hs.le ht u, smul_smul, ← Real.exp_add]; congr 2; ring
  have hdiff : ergodicResolvent h lam u -
      ∫ r in (0 : ℝ)..t, Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u =
      Real.exp (-(lam * t)) • ergodicDiffusionL2Op h t (ergodicResolvent h lam u) := by
    conv_lhs => rw [hsum]
    rw [add_sub_cancel_left]; exact htail
  rw [hdiff, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

private lemma hasDerivAt_ergodicDiffusionL2Op_resolvent {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    HasDerivAt (fun s : ℝ ↦ ergodicDiffusionL2Op h s (ergodicResolvent h lam u))
      (lam • ergodicDiffusionL2Op h t (ergodicResolvent h lam u) -
        ergodicDiffusionL2Op h t u) t := by
  let g : ℝ → Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
    fun r ↦ Real.exp (-(lam * r)) • ergodicDiffusionL2Op h r u
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).smul
      (continuousOn_ergodicDiffusionL2Op h u)
  have hg_Icc : ContinuousOn g (Icc (0 : ℝ) t) := hg_cont.mono fun _ hx ↦ hx.1
  have hI_deriv : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_Icc.intervalIntegrable_of_Icc ht.le)
      ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hg_cont.continuousAt (Ici_mem_nhds ht))
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
  have hsmul_deriv := hexp_deriv.smul (hI_deriv.const_sub (ergodicResolvent h lam u))
  have hev : (fun s : ℝ ↦ ergodicDiffusionL2Op h s (ergodicResolvent h lam u)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.exp (lam * s) •
        (ergodicResolvent h lam u - ∫ r in (0 : ℝ)..s, g r) := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact ergodicDiffusionL2Op_resolvent_formula h hlam hs u
  refine (hsmul_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ergodicDiffusionL2Op_resolvent_formula h hlam ht.le u]
  dsimp only [g]
  rw [smul_neg, smul_smul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    mul_comm lam (Real.exp (lam * t)), ← smul_smul, add_comm]; abel

private lemma tendsto_smul_ergodicResolvent {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) :
    Tendsto (fun lam : ℝ ↦ lam • ergodicResolvent h lam u) atTop (𝓝 u) := by
  have hev : (fun lam : ℝ ↦ lam • ergodicResolvent h lam u) =ᶠ[atTop]
      fun lam : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-s) • ergodicDiffusionL2Op h (s / lam) u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [ergodicResolvent]
    have hch := integral_comp_mul_left_Ioi'
      (g := fun s : ℝ ↦ Real.exp (-s) • ergodicDiffusionL2Op h (s / lam) u) 0 hlam
    rw [mul_zero] at hch; rw [← hch]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [mul_div_cancel_left₀ r hlam.ne']
  refine Tendsto.congr' hev.symm ?_
  have hu_eq : u = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • u := by
    rw [integral_smul_const, show ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 by
      simpa [one_mul] using integral_exp_neg_mul_Ioi (lam := 1) one_pos, one_smul]
  conv_rhs => rw [hu_eq]
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * ‖u‖) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ioi one_pos).mul_const ‖u‖)
      (fun s _ ↦ by simp) measurableSet_Ioi
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ Real.exp (-s) * ‖u‖) ?_ ?_
    hexp_int ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact ((Real.continuous_exp.comp continuous_neg).continuousOn.smul
      ((continuousOn_ergodicDiffusionL2Op h u).comp (continuous_id.div_const lam).continuousOn
        fun s hs ↦ div_nonneg (le_of_lt hs) hlam.le)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (norm_ergodicDiffusionL2Op_le h _ u) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hdiv : Tendsto (fun lam : ℝ ↦ s / lam) atTop (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_id)
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦ div_nonneg (le_of_lt hs) hlam.le)
    have hP0 : Tendsto (fun r : ℝ ↦ ergodicDiffusionL2Op h r u) (𝓝[≥] 0) (𝓝 u) := by
      have hc := continuousOn_ergodicDiffusionL2Op h u 0 (le_refl 0)
      rw [ContinuousWithinAt, ergodicDiffusionL2Op_zero] at hc; exact hc
    exact tendsto_const_nhds.smul (hP0.comp hdiv)

/-- **Spectral-gap exponential decay theorem (standard Lean axioms)**: for every ergodic
one-dimensional diffusion coefficient pair `(b, σ)`, every `u ∈ Lp ℝ 2 π` orthogonal to constants
(`⟪u, ergodicConstOne h⟫_ℝ = 0`), and every `t ≥ 0`,
`‖ergodicDiffusionL2Op h t u‖ ≤ Real.exp (-t / diffusionPoincareConst b (fun y ↦ σ y ^ 2)) * ‖u‖`.
-/
theorem norm_ergodicDiffusionL2Op_le_exp_of_inner_constOne_eq_zero {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {t : ℝ} (ht : 0 ≤ t)
    {u : Lp ℝ 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))}
    (hu : ⟪u, ergodicConstOne h⟫_ℝ = 0) :
    ‖ergodicDiffusionL2Op h t u‖ ≤
      Real.exp (-t / diffusionPoincareConst b (fun y ↦ σ y ^ 2)) * ‖u‖ := by
  let C_P : ℝ := diffusionPoincareConst b (fun y ↦ σ y ^ 2)
  have hCP_pos : 0 < C_P := diffusionPoincareConst_pos h
  have hdec_res (lam : ℝ) (hlam : 0 < lam) :
      ‖ergodicDiffusionL2Op h t (lam • ergodicResolvent h lam u)‖ ≤
        Real.exp (-t / C_P) * ‖lam • ergodicResolvent h lam u‖ := by
    let v := ergodicResolvent h lam u
    let ϕ : ℝ → ℝ := fun s ↦ Real.exp (2 * s / C_P) * ‖ergodicDiffusionL2Op h s v‖ ^ 2
    have hϕ_cont : ContinuousOn ϕ (Ici (0 : ℝ)) :=
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const C_P)).continuousOn)
        |>.mul (((continuousOn_ergodicDiffusionL2Op h v).norm).pow 2)
    have hϕ_deriv (s : ℝ) (hs : 0 < s) :
        HasDerivAt ϕ (Real.exp (2 * s / C_P) *
          (2 * C_P⁻¹ * ‖ergodicDiffusionL2Op h s v‖ ^ 2 +
            2 * (lam * ‖ergodicDiffusionL2Op h s v‖ ^ 2 -
              ⟪ergodicDiffusionL2Op h s v, ergodicDiffusionL2Op h s u⟫_ℝ))) s := by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r / C_P))
          (Real.exp (2 * s / C_P) * (2 * C_P⁻¹)) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r / C_P) (2 * C_P⁻¹) s := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id s).const_mul 2).div_const C_P
        simpa [mul_comm] using hlin.exp
      have hdv := hasDerivAt_ergodicDiffusionL2Op_resolvent h hlam hs u
      have hnsq : HasDerivAt (fun r ↦ ‖ergodicDiffusionL2Op h r v‖ ^ 2)
          (2 * ⟪ergodicDiffusionL2Op h s v,
            lam • ergodicDiffusionL2Op h s v - ergodicDiffusionL2Op h s u⟫_ℝ) s := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hlim := ((hasDerivAt_iff_tendsto_slope.mp hdv).inner (𝕜 := ℝ)
          ((hdv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
            (tendsto_const_nhds (x := ergodicDiffusionL2Op h s v))))
        rw [show ⟪lam • ergodicDiffusionL2Op h s v - ergodicDiffusionL2Op h s u,
            ergodicDiffusionL2Op h s v + ergodicDiffusionL2Op h s v⟫_ℝ =
            2 * ⟪ergodicDiffusionL2Op h s v, lam • ergodicDiffusionL2Op h s v -
              ergodicDiffusionL2Op h s u⟫_ℝ by rw [inner_add_right, real_inner_comm]; ring] at hlim
        refine hlim.congr' (Eventually.of_forall fun r ↦ ?_)
        simp only [slope_def_module, smul_eq_mul]
        rw [real_inner_smul_left, inner_sub_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm (ergodicDiffusionL2Op h s v)]; ring
      refine (hexp.mul hnsq).congr_deriv ?_
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hϕ_anti : AntitoneOn ϕ (Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hϕ_cont (fun s hs ↦
        (hϕ_deriv s (by simpa [interior_Ici] using hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      have hs_pos : 0 < s := by simpa [interior_Ici] using hs
      rw [(hϕ_deriv s hs_pos).deriv]
      have hpoinc := resolvent_poincare_orth h hlam
        (inner_ergodicDiffusionL2Op_constOne_eq_zero h s hu)
      rw [← ergodicDiffusionL2Op_ergodicResolvent_comm h hlam hs_pos.le u] at hpoinc
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by dsimp only [C_P]; linarith)
    have hle := hϕ_anti (le_refl 0) ht ht
    simp only [ϕ, mul_zero, zero_div, Real.exp_zero, one_mul, ergodicDiffusionL2Op_zero] at hle
    have hsq : ‖ergodicDiffusionL2Op h t v‖ ^ 2 ≤ (Real.exp (-t / C_P) * ‖v‖) ^ 2 := by
      have hexp_inv : Real.exp (2 * t / C_P) * (Real.exp (-t / C_P)) ^ 2 = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add,
          show 2 * t / C_P + (2 : ℕ) * (-t / C_P) = 0 by push_cast; ring, Real.exp_zero]
      rw [mul_pow]; nlinarith [hle, hexp_inv, Real.exp_pos (2 * t / C_P)]
    have hbase := le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    linarith [mul_le_mul_of_nonneg_left hbase hlam.le]
  exact le_of_tendsto_of_tendsto
    (((ergodicDiffusionL2Op h t).continuous.tendsto u).comp
      (tendsto_smul_ergodicResolvent h u)).norm
    (((tendsto_smul_ergodicResolvent h u).norm).const_mul _)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; exact hdec_res lam hlam)
end SpectralGap
end PaperLib.ProbabilityTheory
