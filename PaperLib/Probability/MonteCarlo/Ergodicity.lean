module

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Spectral $L^2$ Ergodicity of Everywhere-Positive Metropolis–Hastings Kernels

Topology-free, (under standard Lean axioms) $L^2$-spectral and total-variation ergodicity for
Metropolis–Hastings
kernels with everywhere-positive proposal densities on arbitrary $\sigma$-finite measurable spaces,
with specialization to isotropic Gaussian random-walk MH on `EuclideanSpace ℝ ι`.

## Main declarations

- **Abstract Hilbert-space spectral convergence**: `tendsto_pow_apply_one_sub_sq_zero`,
  `tendsto_pow_apply_zero_of_isSymmetric_of_norm_le_one`.
- **Reversible Markov $L^2$ operator**: `markovOpFun`, `markovOp`, `norm_markovOp_le`,
  `inner_markovOp_eq`, `integral_sq_sub_compProd_eq`, `integral_sq_add_compProd_eq`.
- **General MH $L^2$ and TV ergodicity**: `isProbabilityMeasure_normalizedDensityMeasure_ofReal`,
  `prod_absolutelyContinuous_compProd_mhKernel`, `tendsto_pow_markovOp_mhKernel_zero`,
  `tendsto_tvDist_pow_mhKernel_comp_zero_of_ac`, `acceptRejectRejectionProb_mhKernel_lt_one`,
  `abs_integral_sub_integral_le_mul_tvDist`, `tendsto_tvDist_pow_mhKernel_comp_zero`,
  `tendsto_tvDist_pow_mhKernel_apply_zero`, `tendsto_integral_pow_mhKernel_comp`.
- **Gaussian RWMH ergodicity & sharpness witnesses**: `gaussianRWStepPDF`, `gaussianRWMHKernel`,
  `isMarkovKernel_gaussianRWMHKernel`, `isReversible_gaussianRWMHKernel`,
  `invariant_gaussianRWMHKernel`, `tendsto_tvDist_pow_gaussianRWMHKernel_comp_zero`,
  `tendsto_tvDist_pow_gaussianRWMHKernel_apply_zero`,
  `tendsto_integral_pow_gaussianRWMHKernel_comp`,
  `tendsto_tvDist_pow_gaussianRWMHKernel_stdGaussian_fin1`,
  `not_tendsto_tvDist_pow_mhKernel_diagonal_bool`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Elementary Spectral-Theorem-Free $L^2$ Convergence -/

section HilbertContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_pow_apply_le {P : H →L[ℝ] H} (hcontr : ∀ x, ‖P x‖ ≤ ‖x‖) (n : ℕ) (x : H) :
    ‖(P ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' P, mul_apply_eq_comp]; exact (hcontr _).trans ih

/-- **Telescoping $L^2$ convergence on $\mathrm{ran}(I - P^2)$**: for a symmetric contraction
$P$ on a real inner product space $H$, $P^n(I - P^2)h \to 0$ for all $h \in H$. -/
theorem tendsto_pow_apply_one_sub_sq_zero {P : H →L[ℝ] H}
    (hsa : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (hcontr : ∀ x, ‖P x‖ ≤ ‖x‖) (h : H) :
    Tendsto (fun n : ℕ ↦ (P ^ n) (((1 : H →L[ℝ] H) - P ^ 2) h)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ ‖(P ^ n) h‖ ^ 2
  have ha : Tendsto a atTop (𝓝 (⨅ n, a n)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ by
      dsimp [a]; rw [pow_succ' P, mul_apply_eq_comp]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcontr _) 2)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have hsq : ∀ n : ℕ, ‖(P ^ n) (((1 : H →L[ℝ] H) - P ^ 2) h)‖ ^ 2 =
      a n - 2 * a (n + 1) + a (n + 2) := fun n ↦ by
    rw [sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp, ← pow_add, norm_sub_sq_real,
      show ⟪(P ^ n) h, (P ^ (n + 2)) h⟫ = a (n + 1) by
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ' P (n + 1), mul_apply_eq_comp, ← hsa,
          ← mul_apply_eq_comp, ← pow_succ' P n, real_inner_self_eq_norm_sq]]
  have hlim := (ha.sub ((ha.comp (tendsto_add_atTop_nat 1)).const_mul 2)).add
    (ha.comp (tendsto_add_atTop_nat 2))
  rw [show (⨅ n, a n) - 2 * (⨅ n, a n) + ⨅ n, a n = 0 by ring] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hlim.congr fun n ↦ (hsq n).symm)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Spectral-theorem-free $L^2$ convergence**: if $P : H \to_L H$ is a symmetric contraction
with $\ker(I - P) \subseteq K$ and $\ker(I + P) = \{0\}$, then $P^n v \to 0$ on $K^\perp$. -/
theorem tendsto_pow_apply_zero_of_isSymmetric_of_norm_le_one [CompleteSpace H] {P : H →L[ℝ] H}
    (hsa : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (hcontr : ∀ x, ‖P x‖ ≤ ‖x‖)
    {K : Submodule ℝ H} (hfix : ∀ x, P x = x → x ∈ K) (hneg : ∀ x, P x = -x → x = 0)
    {v : H} (hv : v ∈ Kᗮ) : Tendsto (fun n : ℕ ↦ (P ^ n) v) atTop (𝓝 0) := by
  let T : H →L[ℝ] H := 1 - P ^ 2
  have hker : LinearMap.ker (T : H →ₗ[ℝ] H) ≤ K := fun x hx ↦ by
    have hP2 : P (P x) = x :=
      (sub_eq_zero.mp (by simpa [T, sq, mul_apply_eq_comp] using hx)).symm
    exact hfix x (sub_eq_zero.mp (hneg _ (by rw [map_sub, hP2, neg_sub]))).symm
  have horth_le : (LinearMap.range (T : H →ₗ[ℝ] H))ᗮ ≤ LinearMap.ker (T : H →ₗ[ℝ] H) :=
    fun y hy ↦ LinearMap.mem_ker.mpr <| ext_inner_left ℝ fun x ↦ by
      rw [inner_zero_right]; change ⟪x, T y⟫ = 0
      rw [show ⟪x, T y⟫ = ⟪T x, y⟫ by
        simp only [T, sub_apply, one_apply_eq_self, sq, mul_apply_eq_comp, inner_sub_left,
          inner_sub_right]; rw [hsa, hsa]]
      exact (Submodule.mem_orthogonal _ _).mp hy (T x) ⟨x, rfl⟩
  have hv_cl : v ∈ closure (LinearMap.range (T : H →ₗ[ℝ] H) : Set H) := by
    have hv2 := Submodule.orthogonal_le horth_le (Submodule.orthogonal_le hker hv)
    rwa [Submodule.orthogonal_orthogonal_eq_closure] at hv2
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨h, rfl⟩, hvw⟩ := Metric.mem_closure_iff.mp hv_cl (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pow_apply_one_sub_sq_zero hsa hcontr h))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : ‖(P ^ n) v‖ ≤ ‖(P ^ n) (v - T h)‖ + ‖(P ^ n) (T h)‖ := by
    simpa [← map_add, sub_add_cancel] using norm_add_le ((P ^ n) (v - T h)) ((P ^ n) (T h))
  have h2 := (norm_pow_apply_le hcontr n (v - T h)).trans_lt (by simpa [dist_eq_norm] using hvw)
  have h3 := hN n hn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h3 ⊢; linarith

end HilbertContraction

/-! ### Reversible Markov Operator on $L^2(\pi)$ and Dirichlet Form -/

section MarkovOperator

variable {E : Type*} [MeasurableSpace E]

/-- Pointwise kernel expectation operator $P_\kappa f(x) = \int_E f(y)\,\kappa(x, \mathrm{d}y)$. -/
@[expose] def markovOpFun (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f y ∂(κ x)

/-- Definitional unfolding of `ProbabilityTheory.markovOpFun`. -/
theorem markovOpFun_def (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovOpFun κ f x = ∫ y, f y ∂(κ x) := rfl

/-- `ProbabilityTheory.markovOpFun` maps the zero function to zero. -/
@[simp]
theorem markovOpFun_zero (κ : Kernel E E) (x : E) : markovOpFun κ 0 x = 0 := by
  simp [markovOpFun]

/-- `ProbabilityTheory.markovOpFun` preserves constant functions for a Markov kernel. -/
@[simp]
theorem markovOpFun_const (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) (x : E) :
    markovOpFun κ (fun _ ↦ c) x = c := by
  simp [markovOpFun]

private lemma sq_integral_le_integral_sq {ν : Measure E} [IsProbabilityMeasure ν]
    {f : E → ℝ} (hf2 : Integrable (fun y ↦ (f y) ^ 2) ν) (hf : Integrable f ν) :
    (∫ y, f y ∂ν) ^ 2 ≤ ∫ y, (f y) ^ 2 ∂ν := by
  set m := ∫ y, f y ∂ν
  have h0 : 0 ≤ ∫ y, (f y - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun y ↦ (f y) ^ 2 - 2 * m * f y) ν := hf2.sub (hf.const_mul (2 * m))
  rw [show (fun y ↦ (f y - m) ^ 2) = fun y ↦ ((f y) ^ 2 - 2 * m * f y) + m ^ 2 by ext; ring,
    integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0; linarith

private lemma norm_sq_Lp_eq_integral_sq {π : Measure E} (f : Lp ℝ 2 π) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; congr 1; ext x; simp [sq]

private lemma markovOpFun_congr_ae {κ : Kernel E E} {π : Measure E} (hinv : κ.Invariant π)
    {f g : E → ℝ} (hfg : f =ᵐ[π] g) : markovOpFun κ f =ᵐ[π] markovOpFun κ g :=
  (Measure.ae_ae_of_ae_comp (by rwa [hinv.def])).mono fun _ hx ↦ integral_congr_ae hx

private lemma map_snd_compProd_eq {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) : (π ⊗ₘ κ).map Prod.snd = π :=
  (Measure.snd_compProd π κ).trans hinv.def

private lemma memLp_and_integral_sq_markovOpFun_le {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    {f : E → ℝ} (hf : MemLp f 2 π) :
    MemLp (markovOpFun κ f) 2 π ∧ ∫ x, (markovOpFun κ f x) ^ 2 ∂π ≤ ∫ y, (f y) ^ 2 ∂π := by
  have hsm : AEStronglyMeasurable (markovOpFun κ f) π :=
    ((hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      measurable_snd).integral_kernel_prod_right').aestronglyMeasurable.congr
      (markovOpFun_congr_ae hinv hf.aestronglyMeasurable.ae_eq_mk.symm)
  have hf2 : Integrable (fun y ↦ (f y) ^ 2) (κ ∘ₘ π) := by rw [hinv.def]; exact hf.integrable_sq
  have hdom : Integrable (fun x ↦ ∫ y, (f y) ^ 2 ∂(κ x)) π :=
    (Measure.integrable_integral_norm_of_integrable_comp hf2).congr (ae_of_all _ fun _ ↦
      integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]))
  have hpt : ∀ᵐ x ∂π, (markovOpFun κ f x) ^ 2 ≤ ∫ y, (f y) ^ 2 ∂(κ x) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hf2,
      Measure.ae_integrable_of_integrable_comp (by rw [hinv.def]; exact hf.integrable one_le_two)]
      with _ hx2 hx1; exact sq_integral_le_integral_sq hx2 hx1
  have hsq : Integrable (fun x ↦ (markovOpFun κ f x) ^ 2) π := hdom.mono' (hsm.pow 2)
    (hpt.mono fun _ hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hsq, (integral_mono_ae hsq hdom hpt).trans_eq ?_⟩
  rw [← Measure.integral_compProd ((Measure.integrable_compProd_snd_iff hf2.1).mpr hf2),
    ← integral_map (f := fun y ↦ (f y) ^ 2) measurable_snd.aemeasurable
      (by rw [map_snd_compProd_eq hinv]; exact hf.integrable_sq.1), map_snd_compProd_eq hinv]

/-- The **$L^2(\pi)$ Markov transition operator** for a $\pi$-invariant Markov kernel $\kappa$. -/
def markovOp (κ : Kernel E E) [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  let hmem (f : Lp ℝ 2 π) := (memLp_and_integral_sq_markovOpFun_le hinv (Lp.memLp f)).1
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (markovOpFun κ f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (hmem (f + g)),
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), MemLp.coeFn_toLp (hmem f),
          MemLp.coeFn_toLp (hmem g), markovOpFun_congr_ae hinv (Lp.coeFn_add f g),
          Measure.ae_integrable_of_integrable_comp (by
            rw [hinv.def]; exact (Lp.memLp f).integrable one_le_two),
          Measure.ae_integrable_of_integrable_comp (by
            rw [hinv.def]; exact (Lp.memLp g).integrable one_le_two)]
          with x hx hsum hfx hgx hadd hif hig
        simpa only [hx, hsum, Pi.add_apply, hfx, hgx, hadd, markovOpFun_def] using
          integral_add hif hig
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (hmem (c • f)), Lp.coeFn_smul c ((hmem f).toLp _),
          MemLp.coeFn_toLp (hmem f), markovOpFun_congr_ae hinv (Lp.coeFn_smul c f)]
          with x hx hsm hfx hcongr
        simpa only [RingHom.id_apply, Pi.smul_apply, hx, hsm, hfx, hcongr, markovOpFun_def,
          smul_eq_mul] using integral_const_mul c _ }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(hmem f).toLp (markovOpFun κ f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_Lp_eq_integral_sq, norm_sq_Lp_eq_integral_sq,
          show ∫ x, ((hmem f).toLp _ x) ^ 2 ∂π = ∫ x, (markovOpFun κ f x) ^ 2 ∂π from
            integral_congr_ae ((MemLp.coeFn_toLp (hmem f)).mono fun _ hx ↦ by dsimp only; rw [hx])]
        exact (memLp_and_integral_sq_markovOpFun_le hinv (Lp.memLp f)).2
      nlinarith [norm_nonneg f, norm_nonneg ((hmem f).toLp (markovOpFun κ f))]

section WithKernel

variable {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]

/-- Almost-everywhere evaluation of `ProbabilityTheory.markovOp`. -/
theorem markovOp_coeFn (hinv : κ.Invariant π) (f : Lp ℝ 2 π) :
    (markovOp κ hinv f : E → ℝ) =ᵐ[π] markovOpFun κ f := by
  rw [markovOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Contraction bound $\|P_\kappa f\|_{L^2(\pi)} \le \|f\|_{L^2(\pi)}$. -/
theorem norm_markovOp_le (hinv : κ.Invariant π) (f : Lp ℝ 2 π) : ‖markovOp κ hinv f‖ ≤ ‖f‖ :=
  ((markovOp κ hinv).le_opNorm f).trans <| by
    have h : ‖markovOp κ hinv‖ ≤ 1 := by
      rw [markovOp]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa using mul_le_mul_of_nonneg_right h (norm_nonneg f)

/-- `ProbabilityTheory.markovOp` preserves constant functions in $L^2(\pi)$. -/
theorem markovOp_const (hinv : κ.Invariant π) (c : ℝ) :
    markovOp κ hinv ((memLp_const c).toLp (fun _ : E ↦ c)) =
      (memLp_const c).toLp (fun _ : E ↦ c) := Lp.ext <| by
  filter_upwards [markovOp_coeFn hinv _,
    markovOpFun_congr_ae hinv (MemLp.coeFn_toLp (memLp_const c)),
    MemLp.coeFn_toLp (memLp_const c)] with x hx hc h1
  rw [hx, hc, h1, markovOpFun_def, integral_const, probReal_univ, one_smul]

/-- Compatibility of powers of `ProbabilityTheory.markovOp` with kernel powers $\kappa^n$. -/
theorem markovOp_pow_coeFn (hinv : κ.Invariant π) (n : ℕ) (f : Lp ℝ 2 π) :
    (((markovOp κ hinv) ^ n) f : E → ℝ) =ᵐ[π] fun x ↦ ∫ y, f y ∂((κ ^ n) x) := by
  induction n with
  | zero =>
    have hdir := (Measure.ae_ae_of_ae_comp (κ := Kernel.id) (μ := π)
      (by rw [Measure.id_comp]; exact (Lp.memLp f).aestronglyMeasurable.ae_eq_mk)).mono
      fun _ hx ↦ by rwa [Kernel.id_apply] at hx
    filter_upwards [(Lp.memLp f).aestronglyMeasurable.ae_eq_mk, hdir] with x hx hd
    rw [pow_zero, one_apply_eq_self, pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_congr_ae hd,
      integral_dirac' _ x (Lp.memLp f).aestronglyMeasurable.stronglyMeasurable_mk, hx]
  | succ n ih =>
    have hpow : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := by rw [Kernel.pow_add κ n 1, pow_one]
    filter_upwards [markovOp_coeFn hinv (((markovOp κ hinv) ^ n) f), markovOpFun_congr_ae hinv ih,
      Measure.ae_integrable_of_integrable_comp (κ := κ ^ (n + 1)) (μ := π)
        (by rw [(hinv.pow (n + 1)).def]; exact (Lp.memLp f).integrable one_le_two)]
      with x hx1 hx2 hix
    rw [pow_succ' (markovOp κ hinv), mul_apply_eq_comp, hx1, hx2, markovOpFun_def, hpow]
    rw [hpow] at hix; exact (Kernel.integral_comp hix).symm

private lemma memLp_compProd_fst {f : E → ℝ} (hf : MemLp f 2 π) :
    MemLp (fun p : E × E ↦ f p.1) 2 (π ⊗ₘ κ) :=
  hf.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd π κ⟩

private lemma memLp_compProd_snd (hinv : κ.Invariant π) {f : E → ℝ} (hf : MemLp f 2 π) :
    MemLp (fun p : E × E ↦ f p.2) 2 (π ⊗ₘ κ) :=
  hf.comp_measurePreserving ⟨measurable_snd, map_snd_compProd_eq hinv⟩

private lemma integral_compProd_mul_eq_inner (hinv : κ.Invariant π) (f g : Lp ℝ 2 π) :
    ∫ p, f p.2 * g p.1 ∂(π ⊗ₘ κ) = ⟪markovOp κ hinv f, g⟫ := by
  have hint : Integrable (fun p : E × E ↦ f p.2 * g p.1) (π ⊗ₘ κ) :=
    (memLp_compProd_snd hinv (Lp.memLp f)).integrable_mul (memLp_compProd_fst (Lp.memLp g))
  rw [Measure.integral_compProd hint, L2.inner_def]
  refine integral_congr_ae ((markovOp_coeFn hinv f).mono fun x hx ↦ ?_)
  dsimp only; rw [integral_mul_const, hx, markovOpFun_def]; simp [mul_comm]

/-- **Self-adjointness of `ProbabilityTheory.markovOp`** for a $\pi$-reversible Markov kernel. -/
theorem inner_markovOp_eq (hrev : κ.IsReversible π) (f g : Lp ℝ 2 π) :
    ⟪markovOp κ hrev.invariant f, g⟫ = ⟪f, markovOp κ hrev.invariant g⟫ := by
  have hswap : (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ := isReversible_iff_map_swap_compProd.mp hrev
  rw [← integral_compProd_mul_eq_inner hrev.invariant, ← hswap,
    integral_map measurable_swap.aemeasurable (by
      rw [hswap]; exact ((memLp_compProd_snd hrev.invariant (Lp.memLp f)).integrable_mul
        (memLp_compProd_fst (Lp.memLp g))).1),
    show (fun p : E × E ↦ f p.swap.2 * g p.swap.1) = fun p ↦ g p.2 * f p.1 by
      ext; simp [mul_comm],
    integral_compProd_mul_eq_inner hrev.invariant, real_inner_comm]

private lemma inner_pow_markovOp_eq (hrev : κ.IsReversible π) (n : ℕ) (u v : Lp ℝ 2 π) :
    ⟪((markovOp κ hrev.invariant) ^ n) u, v⟫ = ⟪u, ((markovOp κ hrev.invariant) ^ n) v⟫ := by
  induction n generalizing u v with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    rw [inner_markovOp_eq hrev, ih, ← mul_apply_eq_comp, ← pow_succ]

private lemma integral_sq_add_smul_compProd_eq (hrev : κ.IsReversible π) (f : Lp ℝ 2 π) (s : ℝ) :
    ∫ p, (f p.2 + s * f p.1) ^ 2 ∂(π ⊗ₘ κ) =
      (1 + s ^ 2) * ‖f‖ ^ 2 + 2 * s * ⟪markovOp κ hrev.invariant f, f⟫ := by
  have hf1 := memLp_compProd_fst (κ := κ) (Lp.memLp f)
  have hf2 := memLp_compProd_snd hrev.invariant (Lp.memLp f)
  have hsq : ∀ {φ : E × E → E}, Measurable φ → (π ⊗ₘ κ).map φ = π →
      ∫ p, (f (φ p)) ^ 2 ∂(π ⊗ₘ κ) = ‖f‖ ^ 2 := fun hφ hmap ↦ by
    have h := integral_map hφ.aemeasurable (f := fun x ↦ (f x) ^ 2)
      (by rw [hmap]; exact (Lp.memLp f).integrable_sq.1)
    rw [hmap, ← norm_sq_Lp_eq_integral_sq] at h; exact h.symm
  have hmul : Integrable (fun p : E × E ↦ 2 * s * (f p.2 * f p.1)) (π ⊗ₘ κ) :=
    (hf2.integrable_mul hf1).const_mul (2 * s)
  have h12 : Integrable (fun p : E × E ↦ (f p.2) ^ 2 + 2 * s * (f p.2 * f p.1)) (π ⊗ₘ κ) :=
    hf2.integrable_sq.add hmul
  rw [show (fun p : E × E ↦ (f p.2 + s * f p.1) ^ 2) =
      fun p ↦ ((f p.2) ^ 2 + 2 * s * (f p.2 * f p.1)) + s ^ 2 * (f p.1) ^ 2 by ext; ring,
    integral_add h12 (hf1.integrable_sq.const_mul (s ^ 2)), integral_add hf2.integrable_sq hmul,
    integral_const_mul, integral_const_mul, hsq measurable_fst (Measure.fst_compProd π κ),
    hsq measurable_snd (map_snd_compProd_eq hrev.invariant),
    integral_compProd_mul_eq_inner hrev.invariant f f]; ring

/-- **Dirichlet form identity**: $\int (f(y) - f(x))^2\,\mathrm{d}(\pi \otimes_m \kappa) =
2(\|f\|^2 - \langle P_\kappa f, f \rangle)$. -/
theorem integral_sq_sub_compProd_eq (hrev : κ.IsReversible π) (f : Lp ℝ 2 π) :
    ∫ p, (f p.2 - f p.1) ^ 2 ∂(π ⊗ₘ κ) = 2 * (‖f‖ ^ 2 - ⟪markovOp κ hrev.invariant f, f⟫) := by
  rw [show (fun p : E × E ↦ (f p.2 - f p.1) ^ 2) = fun p ↦ (f p.2 + (-1) * f p.1) ^ 2 by
    ext; ring, integral_sq_add_smul_compProd_eq hrev f (-1)]; ring

/-- **Anti-Dirichlet identity**: $\int (f(y) + f(x))^2\,\mathrm{d}(\pi \otimes_m \kappa) =
2(\|f\|^2 + \langle P_\kappa f, f \rangle)$. -/
theorem integral_sq_add_compProd_eq (hrev : κ.IsReversible π) (f : Lp ℝ 2 π) :
    ∫ p, (f p.2 + f p.1) ^ 2 ∂(π ⊗ₘ κ) = 2 * (‖f‖ ^ 2 + ⟪markovOp κ hrev.invariant f, f⟫) := by
  rw [show (fun p : E × E ↦ (f p.2 + f p.1) ^ 2) = fun p ↦ (f p.2 + 1 * f p.1) ^ 2 by ext; ring,
    integral_sq_add_smul_compProd_eq hrev f 1]; ring

end WithKernel

end MarkovOperator

/-! ### Metropolis–Hastings Spectral $L^2$ and Total-Variation Ergodicity -/

section MHErgodicity

variable {E : Type*} [MeasurableSpace E]

private lemma lintegral_ofReal_ne_top_of_integrable {μ : Measure E} {πHat : E → ℝ}
    (hπ_pos : ∀ x, 0 < πHat x) (hπ_int : Integrable πHat μ) :
    ∫⁻ x, ENNReal.ofReal (πHat x) ∂μ ≠ ⊤ :=
  ne_top_of_le_ne_top hπ_int.hasFiniteIntegral.ne
    (lintegral_mono fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hπ_pos x)])

/-- A measurable strictly positive integrable density over $\mu \neq 0$ normalizes to a
probability measure. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_ofReal {μ : Measure E} (hμ : μ ≠ 0)
    {πHat : E → ℝ} (hπ_meas : Measurable πHat) (hπ_pos : ∀ x, 0 < πHat x)
    (hπ_int : Integrable πHat μ) :
    IsProbabilityMeasure (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))) := by
  refine isProbabilityMeasure_normalizedDensityMeasure (pos_iff_ne_zero.mpr fun h0 ↦ hμ ?_)
    (lintegral_ofReal_ne_top_of_integrable hπ_pos hπ_int)
  exact Measure.measure_univ_eq_zero.mp (by
    simpa [ae_iff] using ((lintegral_eq_zero_iff hπ_meas.ennreal_ofReal).mp h0).mono
      fun x hx ↦ (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne' hx)

private lemma absolutelyContinuous_normalizedDensityMeasure {μ : Measure E} {πHat : E → ℝ}
    (hπ_meas : Measurable πHat) (hπ_pos : ∀ x, 0 < πHat x)
    (htop : ∫⁻ x, ENNReal.ofReal (πHat x) ∂μ ≠ ⊤) :
    μ ≪ normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)) :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [normalizedDensityMeasure_apply _ _ hs] at h0
    simpa [ae_iff] using ((setLIntegral_eq_zero_iff hs hπ_meas.ennreal_ofReal).mp
      ((mul_eq_zero.mp h0).resolve_left (ENNReal.inv_ne_zero.mpr htop))).mono
        fun x hx hxs ↦ (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne' (hx hxs)

private lemma tvDist_pow_comp_le_trunc_add_norm {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : ν ≪ π) (m n : ℕ)
    (hgm_lp : MemLp (fun x ↦ min ((ν.rnDeriv π x).toReal) (m : ℝ)) 2 π) :
    let g : E → ℝ := fun x ↦ (ν.rnDeriv π x).toReal
    let gm : E → ℝ := fun x ↦ min (g x) (m : ℝ)
    let c : ℝ := ∫ x, gm x ∂π
    tvDist ((κ ^ n : Kernel E E) ∘ₘ ν) π ≤ 2 * ((∫ x, (g x - gm x) ∂π) +
      ‖((markovOp κ hrev.invariant) ^ n) (hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c))‖) := by
  intro g gm c
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν π).ennreal_toReal
  have hg_int : Integrable g π := Measure.integrable_toReal_rnDeriv
  have hc_le : c ≤ 1 := by
    rw [show (1 : ℝ) = ∫ x, g x ∂π by
      simpa [Measure.real] using (Measure.setIntegral_toReal_rnDeriv hν (s := univ)).symm]
    exact integral_mono (hgm_lp.integrable one_le_two) hg_int fun _ ↦ min_le_left _ _
  let f₀ : Lp ℝ 2 π := hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c)
  have hnn : 0 ≤ (∫ x, (g x - gm x) ∂π) + ‖((markovOp κ hrev.invariant) ^ n) f₀‖ :=
    add_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (min_le_left _ _)) (norm_nonneg _)
  have hetv : etvDist ((κ ^ n : Kernel E E) ∘ₘ ν) π ≤ 2 * ENNReal.ofReal
      ((∫ x, (g x - gm x) ∂π) + ‖((markovOp κ hrev.invariant) ^ n) f₀‖) := by
    rw [etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]; intro A hA
    let hA_fn : E → ℝ := fun x ↦ ((κ ^ n) x A).toReal
    have hhA1 : ∀ x, hA_fn x ≤ 1 := fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hmul : ∀ {w : E → ℝ}, Measurable w → Integrable w π →
        Integrable (fun x ↦ w x * hA_fn x) π := fun hw hi ↦
      hi.norm.mono' (hw.mul ((κ ^ n).measurable_coe hA).ennreal_toReal).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right (abs_nonneg _) (hhA1 x))
    have hint_hA : Integrable hA_fn π :=
      (hmul measurable_const (integrable_const 1)).congr (ae_of_all _ fun _ ↦ one_mul _)
    have hL : (((κ ^ n : Kernel E E) ∘ₘ ν) A).toReal = ∫ x, g x * hA_fn x ∂π := by
      conv_lhs => rw [← ν.withDensity_rnDeriv_eq π hν]
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        lintegral_withDensity_eq_lintegral_mul π (Measure.measurable_rnDeriv ν π)
          ((κ ^ n).measurable_coe hA),
        ← integral_toReal
          ((Measure.measurable_rnDeriv ν π).mul ((κ ^ n).measurable_coe hA)).aemeasurable
          ((Measure.rnDeriv_lt_top ν π).mono fun _ hx ↦ ENNReal.mul_lt_top hx (measure_lt_top _ _))]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_mul)
    have hR : (π A).toReal = ∫ x, hA_fn x ∂π := by
      conv_lhs => rw [← (hrev.invariant.pow n).def]
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        ← integral_toReal ((κ ^ n).measurable_coe hA).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    let indA : E → ℝ := A.indicator (fun _ ↦ 1)
    have hindA_bd : ∀ᵐ x ∂π, ‖indA x‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [indA, hx]
    have hindA_lp : MemLp indA 2 π :=
      MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1 hindA_bd
    have hnorm_ind : ‖hindA_lp.toLp indA‖ ≤ 1 := by
      rw [Lp.norm_toLp]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (by
        simpa using eLpNorm_le_of_ae_bound (p := 2) hindA_lp.aestronglyMeasurable hindA_bd)
    have hinner : ∫ x, (gm x - c) * hA_fn x ∂π =
        ⟪((markovOp κ hrev.invariant) ^ n) f₀, hindA_lp.toLp indA⟫ := by
      rw [inner_pow_markovOp_eq hrev, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hgm_lp.toLp gm) _, MemLp.coeFn_toLp hgm_lp,
        MemLp.coeFn_toLp (memLp_const c), markovOp_pow_coeFn hrev.invariant n (hindA_lp.toLp indA),
        Measure.ae_ae_of_ae_comp (by
          rw [(hrev.invariant.pow n).def]; exact MemLp.coeFn_toLp hindA_lp)]
        with x hsub h1 h2 hpow hcongr
      rw [hsub, Pi.sub_apply, h1, h2, hpow, integral_congr_ae hcongr, integral_indicator hA,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hint_sub : Integrable (fun x ↦ g x - gm x) π := hg_int.sub (hgm_lp.integrable one_le_two)
    have hint_gm : Integrable (fun x ↦ (gm x - c) * hA_fn x) π :=
      hmul ((hg_meas.min measurable_const).sub measurable_const)
        ((hgm_lp.integrable one_le_two).sub (integrable_const c))
    have h1 : (∫ x, g x * hA_fn x ∂π) - ∫ x, hA_fn x ∂π ≤
        (∫ x, (g x - gm x) ∂π) + ∫ x, (gm x - c) * hA_fn x ∂π := by
      rw [← integral_sub (hmul hg_meas hg_int) hint_hA, ← integral_add hint_sub hint_gm]
      exact integral_mono ((hmul hg_meas hg_int).sub hint_hA) (hint_sub.add hint_gm) fun x ↦ by
        dsimp only
        have := mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left (g x) m)) (hhA1 x)
        have := mul_nonpos_of_nonpos_of_nonneg (show c - 1 ≤ 0 by linarith)
          (ENNReal.toReal_nonneg (a := (κ ^ n) x A)); linarith
    have hcs := (real_inner_le_norm (((markovOp κ hrev.invariant) ^ n) f₀)
      (hindA_lp.toLp indA)).trans
      ((mul_le_mul_of_nonneg_left hnorm_ind (norm_nonneg _)).trans_eq (mul_one _))
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ A), ← ENNReal.ofReal_toReal (measure_ne_top π A),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal (by rw [hL, hR]; linarith [hinner ▸ h1])
  rw [tvDist]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv

/-- **Strict rejection bound**: at every state $x \in E$, the Metropolis–Hastings rejection
probability for $\hat{\pi} > 0$ and $q > 0$ is strictly less than $1$. -/
theorem acceptRejectRejectionProb_mhKernel_lt_one {μ : Measure E} [SFinite μ] (hμ : μ ≠ 0)
    {πHat : E → ℝ} (hπ_meas : Measurable πHat) (hπ_pos : ∀ x, 0 < πHat x)
    {q : E → E → ℝ} (hq_meas : Measurable (Function.uncurry q)) (hq_pos : ∀ x y, 0 < q x y)
    (hq_prob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1) (x : E) :
    acceptRejectRejectionProb (proposalDensityKernel μ (fun z w ↦ ENNReal.ofReal (q z w)))
      (mhAcceptProb (fun z ↦ ENNReal.ofReal (πHat z))
        (fun z w ↦ ENNReal.ofReal (q z w))) x < 1 := by
  let p : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (πHat z)
  let Q : E → E → ℝ≥0∞ := fun z w ↦ ENNReal.ofReal (q z w)
  have hQ_meas : Measurable (Function.uncurry Q) := hq_meas.ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hπ_meas.ennreal_ofReal hQ_meas
  have : IsMarkovKernel (proposalDensityKernel μ Q) :=
    isMarkovKernel_proposalDensityKernel μ hQ_meas hq_prob
  rw [acceptRejectRejectionProb_eq_one_sub _ hα_meas x (mhAcceptProb_le_one p Q x),
    proposalDensityKernel_apply μ hQ_meas x,
    lintegral_withDensity_eq_lintegral_mul μ hQ_meas.of_uncurry_left hα_meas.of_uncurry_left]
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero fun h0 ↦ hμ ?_
  have hfalse : ∀ᵐ y ∂μ, False :=
    ((lintegral_eq_zero_iff (hQ_meas.of_uncurry_left.mul hα_meas.of_uncurry_left)).mp h0).mono
      fun y hy ↦ by
        have hmin : 0 < min (p x * Q x y) (p y * Q y x) :=
          lt_min (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne'
            (ENNReal.ofReal_pos.mpr (hq_pos x y)).ne')
            (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hπ_pos y)).ne'
              (ENNReal.ofReal_pos.mpr (hq_pos y x)).ne')
        rw [← mul_mhAcceptProb_eq_min (π := p) (q := Q) (θ := x) (θ' := y)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_assoc] at hmin
        dsimp only [Pi.mul_apply, Pi.zero_apply] at hy
        rw [hy, mul_zero] at hmin; exact lt_irrefl 0 hmin
  exact Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hfalse)

/-- **$m$-step rejection decomposition**: $(\kappa^m) \circ_m \mu_0 =
\mu_0.\mathrm{withDensity}(r^m) + \nu_m$ with $\nu_m \ll \pi$. -/
theorem exists_pow_mhKernel_comp_eq_rejection_add_ac {μ : Measure E} [SigmaFinite μ]
    {πHat : E → ℝ} (hπ_meas : Measurable πHat) (hπ_pos : ∀ x, 0 < πHat x)
    (hπ_int : Integrable πHat μ) {q : E → E → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_prob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1) (μ₀ : Measure E) (m : ℕ) :
    let p : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (πHat z)
    let Q : E → E → ℝ≥0∞ := fun z w ↦ ENNReal.ofReal (q z w)
    let r : E → ℝ≥0∞ := acceptRejectRejectionProb (proposalDensityKernel μ Q) (mhAcceptProb p Q)
    ∃ ν : Measure E,
      (mhKernel μ p Q ^ m : Kernel E E) ∘ₘ μ₀ = μ₀.withDensity (fun x ↦ r x ^ m) + ν ∧
        ν ≪ normalizedDensityMeasure μ p := by
  intro p Q r
  have hQ_meas : Measurable (Function.uncurry Q) := hq_meas.ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hπ_meas.ennreal_ofReal hQ_meas
  have : IsMarkovKernel (proposalDensityKernel μ Q) :=
    isMarkovKernel_proposalDensityKernel μ hQ_meas hq_prob
  have : IsMarkovKernel (mhKernel μ p Q) :=
    isMarkovKernel_mhKernel μ hπ_meas.ennreal_ofReal hQ_meas hq_prob
  have hr_meas : Measurable r := measurable_acceptRejectRejectionProb _ hα_meas
  have hμ_ac_π := absolutelyContinuous_normalizedDensityMeasure hπ_meas hπ_pos
    (lintegral_ofReal_ne_top_of_integrable hπ_pos hπ_int)
  let κ_acc : Kernel E E := Kernel.withDensity (proposalDensityKernel μ Q) (mhAcceptProb p Q)
  let κ_rej : Kernel E E := Kernel.withDensity Kernel.id (fun x _ ↦ r x)
  have hrej_comp : ∀ α : Measure E, κ_rej ∘ₘ α = α.withDensity r := fun α ↦ by
    ext s hs
    rw [Measure.bind_apply hs κ_rej.aemeasurable, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.withDensity_apply _ (show Measurable (Function.uncurry fun x (_ : E) ↦ r x) from
        hr_meas.comp measurable_fst) x, Kernel.id_apply, withDensity_apply _ hs, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.dirac_apply' x hs]
    by_cases hx : x ∈ s <;> simp [hx]
  have hacc_ac : ∀ α : Measure E, κ_acc ∘ₘ α ≪ μ := fun α ↦
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.bind_apply hs κ_acc.aemeasurable]
      exact (lintegral_eq_zero_iff (κ_acc.measurable_coe hs)).mpr (ae_of_all _ fun x ↦ by
        dsimp only [κ_acc, Pi.zero_apply]
        rw [Kernel.withDensity_apply _ hα_meas x, proposalDensityKernel_apply μ hQ_meas x,
          withDensity_apply _ hs, setLIntegral_withDensity_eq_setLIntegral_mul μ
            hQ_meas.of_uncurry_left hα_meas.of_uncurry_left hs]
        simp [Measure.restrict_eq_zero.mpr h0])
  have hinv_π := invariant_mhKernel_normalizedDensityMeasure μ hπ_meas.ennreal_ofReal hQ_meas
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top) hq_prob
  induction m with
  | zero => exact ⟨0, by simp [Kernel.one_def], Measure.AbsolutelyContinuous.zero _⟩
  | succ m ih =>
    obtain ⟨ν, hdecomp, hν_ac⟩ := ih
    refine ⟨κ_acc ∘ₘ (μ₀.withDensity (fun x ↦ r x ^ m)) + mhKernel μ p Q ∘ₘ ν, ?_,
      ((hacc_ac _).trans hμ_ac_π).add_left (hinv_π.def ▸ hν_ac.comp_right (mhKernel μ p Q))⟩
    have h1 : mhKernel μ p Q ∘ₘ (μ₀.withDensity (fun x ↦ r x ^ m)) =
        κ_acc ∘ₘ (μ₀.withDensity (fun x ↦ r x ^ m)) + μ₀.withDensity (fun x ↦ r x ^ (m + 1)) := by
      rw [mhKernel_def, acceptRejectKernel_eq _ hα_meas, Measure.add_comp, hrej_comp,
        ← withDensity_mul _ (hr_meas.pow_const m) hr_meas]
      congr 2; ext x; rw [Pi.mul_apply, pow_succ]
    rw [show mhKernel μ p Q ^ (m + 1) = mhKernel μ p Q ∘ₖ (mhKernel μ p Q ^ m) by
      rw [Nat.add_comm m 1, Kernel.pow_add (mhKernel μ p Q) 1 m, pow_one],
      ← Measure.comp_assoc, hdecomp, Measure.comp_add, h1]; abel

/-- **Total-variation expectation bound**: for finite measures $\alpha, \beta$ and measurable $f$
with $|f| \le C$, $|\int f\,\mathrm{d}\alpha - \int f\,\mathrm{d}\beta| \le
C\,\mathrm{tvDist}(\alpha, \beta)$. -/
theorem abs_integral_sub_integral_le_mul_tvDist {α β : Measure E} [IsFiniteMeasure α]
    [IsFiniteMeasure β] {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂α) - ∫ x, f x ∂β| ≤ C * tvDist α β := by
  have : IsFiniteMeasure (α ⊓ β) := isFiniteMeasure_of_le α inf_le_left
  have hint : ∀ (m : Measure E) [IsFiniteMeasure m], Integrable f m := fun _ _ ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have hbd : ∀ (m : Measure E) [IsFiniteMeasure m], |∫ x, f x ∂m| ≤ C * m.real univ := fun m _ ↦ by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := C)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hdec : ∀ {a b : Measure E} [IsFiniteMeasure a] [IsFiniteMeasure b], b ≤ a →
      ∫ x, f x ∂a = (∫ x, f x ∂(a - b)) + ∫ x, f x ∂b := fun {a b} _ _ hle ↦ by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    exact integral_add_measure (hint _) (hint _)
  rw [hdec (inf_le_left (a := α) (b := β)), hdec (inf_le_right (a := α) (b := β)),
    add_sub_add_right_eq_sub, tvDist_eq_sub_inf_real_univ_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add (hbd _) (hbd _))

section WithMH

variable {μ : Measure E} [SigmaFinite μ] (hμ : μ ≠ 0)
  {πHat : E → ℝ} (hπ_meas : Measurable πHat) (hπ_pos : ∀ x, 0 < πHat x)
  (hπ_int : Integrable πHat μ) {q : E → E → ℝ} (hq_meas : Measurable (Function.uncurry q))
  (hq_pos : ∀ x y, 0 < q x y) (hq_prob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
include hμ hπ_meas hπ_pos hπ_int hq_meas hq_pos hq_prob

omit hq_pos in
private lemma mhSetup :
    IsProbabilityMeasure (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))) ∧
    IsMarkovKernel (mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y))) ∧
    (mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y))).IsReversible
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))) :=
  ⟨isProbabilityMeasure_normalizedDensityMeasure_ofReal hμ hπ_meas hπ_pos hπ_int,
    isMarkovKernel_mhKernel μ hπ_meas.ennreal_ofReal hq_meas.ennreal_ofReal hq_prob,
    isReversible_mhKernel_normalizedDensityMeasure μ hπ_meas.ennreal_ofReal hq_meas.ennreal_ofReal
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)⟩

/-- **Product domination by the Metropolis–Hastings transition law**: when $\hat{\pi} > 0$ and
$q > 0$ everywhere on $(E, \mu)$, $\mu \otimes \mu \ll \pi \otimes_m \kappa$. -/
theorem prod_absolutelyContinuous_compProd_mhKernel :
    μ.prod μ ≪ normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)) ⊗ₘ
      mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x)) (fun x y ↦ ENNReal.ofReal (q x y)) := by
  obtain ⟨_, _, _⟩ := mhSetup hμ hπ_meas hπ_pos hπ_int hq_meas hq_prob
  let p : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (πHat x)
  let Q : E → E → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (q x y)
  have hp_meas : Measurable p := hπ_meas.ennreal_ofReal
  have hQ_meas : Measurable (Function.uncurry Q) := hq_meas.ennreal_ofReal
  have hα_meas := measurable_uncurry_mhAcceptProb hp_meas hQ_meas
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [Measure.compProd_apply hS,
    lintegral_normalizedDensityMeasure μ hp_meas (Kernel.measurable_kernel_prodMk_left hS)] at h0
  have hlint0 := (mul_eq_zero.mp h0).resolve_left
    (ENNReal.inv_ne_zero.mpr (lintegral_ofReal_ne_top_of_integrable hπ_pos hπ_int))
  let g : E × E → ℝ≥0∞ := fun z ↦ min (p z.1 * Q z.1 z.2) (p z.2 * Q z.2 z.1)
  have hg_meas : Measurable g := ((hp_meas.comp measurable_fst).mul hQ_meas).min
    ((hp_meas.comp measurable_snd).mul (hQ_meas.comp measurable_swap))
  have hle : ∫⁻ z in S, g z ∂(μ.prod μ) ≤ ∫⁻ x, p x * mhKernel μ p Q x (Prod.mk x ⁻¹' S) ∂μ := by
    rw [← lintegral_indicator hS, lintegral_prod _ (hg_meas.indicator hS).aemeasurable]
    refine lintegral_mono fun x ↦ ?_
    have hSx : MeasurableSet (Prod.mk x ⁻¹' S) := hS.preimage measurable_prodMk_left
    have h1 : ∫⁻ y, S.indicator g (x, y) ∂μ =
        p x * ∫⁻ y in Prod.mk x ⁻¹' S, Q x y * mhAcceptProb p Q x y ∂μ := by
      rw [← lintegral_const_mul (p x) (show Measurable fun y ↦ Q x y * mhAcceptProb p Q x y from
            hQ_meas.of_uncurry_left.mul hα_meas.of_uncurry_left), ← lintegral_indicator hSx]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (x, y) ∈ S
      · rw [indicator_of_mem hy, indicator_of_mem (mem_preimage.mpr hy), ← mul_assoc]
        exact (mul_mhAcceptProb_eq_min (ENNReal.mul_ne_top (a := p x) (b := Q x y)
          ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm
      · simp [hy]
    rw [h1]; refine mul_le_mul_right ?_ (p x)
    rw [mhKernel_apply μ hp_meas hQ_meas (fun _ _ ↦ ENNReal.ofReal_ne_top) x, add_apply,
      withDensity_apply _ hSx, setLIntegral_withDensity_eq_setLIntegral_mul μ
        hQ_meas.of_uncurry_left hα_meas.of_uncurry_left hSx]; exact le_self_add
  simpa [ae_iff] using ((setLIntegral_eq_zero_iff hS hg_meas).mp
    (le_antisymm (hle.trans_eq hlint0) bot_le)).mono fun z hz hzS ↦
      (lt_min (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hπ_pos z.1)).ne'
        (ENNReal.ofReal_pos.mpr (hq_pos z.1 z.2)).ne')
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hπ_pos z.2)).ne'
          (ENNReal.ofReal_pos.mpr (hq_pos z.2 z.1)).ne')).ne' (hz hzS)

/-- **$L^2(\pi)$ ergodicity on mean-zero observables**: $(P_\kappa)^n f \to 0$ in $L^2(\pi)$
whenever $\int f\,\mathrm{d}\pi = 0$. -/
theorem tendsto_pow_markovOp_mhKernel_zero
    [IsProbabilityMeasure (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)))]
    [IsMarkovKernel (mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y)))]
    {f : Lp ℝ 2 (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)))}
    (hf0 : ∫ x, f x ∂(normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))) = 0) :
    Tendsto (fun n : ℕ ↦ ((markovOp (mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
        (fun x y ↦ ENNReal.ofReal (q x y)))
      (invariant_mhKernel_normalizedDensityMeasure μ hπ_meas.ennreal_ofReal hq_meas.ennreal_ofReal
        (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top) hq_prob)) ^ n) f)
      atTop (𝓝 0) := by
  let p : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (πHat x)
  let Q : E → E → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (q x y)
  have hrev := (mhSetup hμ hπ_meas hπ_pos hπ_int hq_meas hq_prob).2.2
  have hdom := prod_absolutelyContinuous_compProd_mhKernel hμ hπ_meas hπ_pos hπ_int hq_meas
    hq_pos hq_prob
  have hπ_ac : normalizedDensityMeasure μ p ≪ μ :=
    (withDensity_absolutelyContinuous μ p).smul_left _
  have hex : ∀ {P : E → Prop}, (∀ᵐ x ∂μ, P x) → ∃ x, P x := fun hP ↦ by
    by_contra h; push Not at h
    exact Measure.measure_univ_ne_zero.mpr hμ (by simpa [ae_iff, h] using hP)
  have hdir_ae : ∀ (g : Lp ℝ 2 (normalizedDensityMeasure μ p)) (s : ℝ),
      ∫ z, (g z.2 + s * g z.1) ^ 2 ∂(normalizedDensityMeasure μ p ⊗ₘ mhKernel μ p Q) = 0 →
        ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g y + s * g x = 0 := fun g s h0 ↦
    Measure.ae_ae_of_ae_prod (hdom.ae_eq (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_compProd_snd hrev.invariant (Lp.memLp g)).add
        ((memLp_compProd_fst (Lp.memLp g)).const_mul s)).integrable_sq).mp h0).mono
          fun _ hz ↦ sq_eq_zero_iff.mp hz))
  let oneLp : Lp ℝ 2 (normalizedDensityMeasure μ p) :=
    (memLp_const (1 : ℝ)).toLp (fun _ : E ↦ (1 : ℝ))
  refine tendsto_pow_apply_zero_of_isSymmetric_of_norm_le_one
    (inner_markovOp_eq hrev) (norm_markovOp_le hrev.invariant) (K := Submodule.span ℝ {oneLp})
    (fun g hg ↦ ?_) (fun g hg ↦ ?_) ?_
  · have h0 := integral_sq_add_smul_compProd_eq hrev g (-1)
    rw [hg, real_inner_self_eq_norm_sq] at h0
    obtain ⟨x₀, hx₀⟩ := hex (hdir_ae g (-1) (by linarith))
    rw [Submodule.mem_span_singleton]; refine ⟨g x₀, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul (g x₀) oneLp, MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
      hπ_ac.ae_eq hx₀] with y hsm h1 hy
    simp only [Pi.smul_apply, smul_eq_mul] at hsm; rw [hsm, show oneLp y = 1 from h1]; linarith
  · have h0 := integral_sq_add_smul_compProd_eq hrev g 1
    rw [hg, inner_neg_left, real_inner_self_eq_norm_sq] at h0
    have hae := hdir_ae g 1 (by linarith)
    obtain ⟨x₀, hx₀⟩ := hex hae; obtain ⟨x₁, hx₁_ae, hx₁_eq⟩ := hex (hae.and hx₀)
    obtain ⟨y₀, hy₀_1, hy₀_0⟩ := hex (hx₁_ae.and hx₀)
    refine Lp.ext ?_
    filter_upwards [hπ_ac.ae_eq (hx₀.mono fun y hy ↦ show g y = 0 by linarith),
      Lp.coeFn_zero ℝ 2 (normalizedDensityMeasure μ p)] with y hy hz; rw [hy, hz, Pi.zero_apply]
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, L2.inner_def, ← hf0]
    exact integral_congr_ae ((MemLp.coeFn_toLp (memLp_const (1 : ℝ))).mono fun x hx ↦ by
      dsimp only; rw [show oneLp x = 1 from hx, RCLike.inner_apply, conj_trivial, one_mul])

/-- **Total-variation ergodicity from absolutely continuous initial laws**: for $\nu \ll \pi$,
$\mathrm{tvDist}((\kappa^n) \circ_m \nu, \pi) \to 0$. -/
theorem tendsto_tvDist_pow_mhKernel_comp_zero_of_ac {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : ν ≪ normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))) :
    Tendsto (fun n : ℕ ↦ tvDist ((mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y)) ^ n : Kernel E E) ∘ₘ ν)
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)))) atTop (𝓝 0) := by
  obtain ⟨_, _, hrev⟩ := mhSetup hμ hπ_meas hπ_pos hπ_int hq_meas hq_prob
  set π := normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))
  let g : E → ℝ := fun x ↦ (ν.rnDeriv π x).toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν π).ennreal_toReal
  rw [Metric.tendsto_atTop]; intro ε hε
  have htrunc : Tendsto (fun m : ℕ ↦ ∫ x, (g x - min (g x) (m : ℝ)) ∂π) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence g
      (fun m ↦ show AEStronglyMeasurable (fun x ↦ g x - min (g x) (m : ℝ)) π from
        (hg_meas.sub (hg_meas.min measurable_const)).aestronglyMeasurable)
      Measure.integrable_toReal_rnDeriv (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        linarith [le_min (ENNReal.toReal_nonneg (a := ν.rnDeriv π x)) (Nat.cast_nonneg m)])
      (ae_of_all _ fun x ↦ by
        obtain ⟨M, hM⟩ := exists_nat_ge (g x)
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ by
          dsimp only; rw [min_eq_left (hM.trans (Nat.cast_le.mpr hm)), sub_self]⟩))
    rwa [integral_zero] at h
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htrunc (ε / 4) (by linarith)
  have hm' := hm m le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (min_le_left _ _))] at hm'
  let gm : E → ℝ := fun x ↦ min (g x) (m : ℝ)
  have hgm_lp : MemLp gm 2 π := MemLp.of_bound (hg_meas.min measurable_const).aestronglyMeasurable
    m (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min ENNReal.toReal_nonneg (Nat.cast_nonneg m))]
      exact min_le_right _ _)
  set c : ℝ := ∫ x, gm x ∂π
  let f₀ : Lp ℝ 2 π := hgm_lp.toLp gm - (memLp_const c).toLp (fun _ ↦ c)
  have hf₀_mean : ∫ x, f₀ x ∂π = 0 := by
    rw [integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub (hgm_lp.toLp gm) _, MemLp.coeFn_toLp hgm_lp,
          MemLp.coeFn_toLp (memLp_const c)] with x hsub h1 h2; rw [hsub, Pi.sub_apply, h1, h2]),
      integral_sub (hgm_lp.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul, sub_self]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_pow_markovOp_mhKernel_zero hμ hπ_meas hπ_pos hπ_int hq_meas hq_pos hq_prob hf₀_mean))
    (ε / 4) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN_n := hN n hn
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg,
    abs_of_nonneg (norm_nonneg _)] at hN_n ⊢
  have := tvDist_pow_comp_le_trunc_add_norm hrev hν m n hgm_lp; linarith

/-- **Total-variation ergodicity (Main Theorem 1)**: for every initial probability measure $\mu_0$,
$\mathrm{tvDist}((\kappa^n) \circ_m \mu_0, \pi) \to 0$. -/
theorem tendsto_tvDist_pow_mhKernel_comp_zero (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ tvDist ((mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y)) ^ n : Kernel E E) ∘ₘ μ₀)
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)))) atTop (𝓝 0) := by
  obtain ⟨_, _, _⟩ := mhSetup hμ hπ_meas hπ_pos hπ_int hq_meas hq_prob
  let p : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (πHat x)
  let Q : E → E → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (q x y)
  set π := normalizedDensityMeasure μ p; set κ : Kernel E E := mhKernel μ p Q
  let r : E → ℝ≥0∞ := acceptRejectRejectionProb (proposalDensityKernel μ Q) (mhAcceptProb p Q)
  have : IsMarkovKernel (proposalDensityKernel μ Q) :=
    isMarkovKernel_proposalDensityKernel μ hq_meas.ennreal_ofReal hq_prob
  have hr_meas : Measurable r := measurable_acceptRejectRejectionProb _
    (measurable_uncurry_mhAcceptProb hπ_meas.ennreal_ofReal hq_meas.ennreal_ofReal)
  have hr_lt := acceptRejectRejectionProb_mhKernel_lt_one hμ hπ_meas hπ_pos hq_meas hq_pos hq_prob
  have hrej_tend : Tendsto (fun m : ℕ ↦ ∫⁻ x, r x ^ m ∂μ₀) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (μ := μ₀) (fun _ ↦ (1 : ℝ≥0∞))
      (fun m ↦ hr_meas.pow_const m) (fun _ ↦ ae_of_all _ fun x ↦ pow_le_one₀ bot_le (hr_lt x).le)
      (by simp) (ae_of_all _ fun x ↦ ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hr_lt x))
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ≥0∞ := ENNReal.ofReal (min (ε / 4) (1 / 2))
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp hrej_tend).2 δ
    (ENNReal.ofReal_pos.mpr (lt_min (by linarith) (by norm_num))))
  obtain ⟨νm, hdecomp, hνm_ac⟩ :=
    exists_pow_mhKernel_comp_eq_rejection_add_ac hπ_meas hπ_pos hπ_int hq_meas hq_prob μ₀ m
  set ρm : Measure E := μ₀.withDensity (fun x ↦ r x ^ m)
  have hρm_univ : ρm univ < δ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hm m le_rfl
  have hsum : ρm univ + νm univ = 1 := by
    simpa [measure_univ] using (congrArg (fun M : Measure E ↦ M univ) hdecomp).symm
  have hνm_le : νm univ ≤ 1 := le_add_self.trans_eq hsum
  have hνm_ne : νm univ ≠ 0 := fun h0 ↦ by
    have h1 : ρm univ = 1 := by simpa [h0] using hsum
    exact (hρm_univ.trans_le ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      (by norm_num))).ne h1
  let νtilde : Measure E := (νm univ)⁻¹ • νm
  have : IsProbabilityMeasure νtilde := ⟨by
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hνm_ne (ne_top_of_le_ne_top ENNReal.one_ne_top hνm_le)]⟩
  have htv_m : tvDist ((κ ^ m : Kernel E E) ∘ₘ μ₀) νtilde < ε / 2 := by
    have hetv : etvDist ((κ ^ m : Kernel E E) ∘ₘ μ₀) νtilde ≤ 2 * ρm univ := by
      rw [etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]; intro A _
      rw [hdecomp, add_apply]
      refine (add_le_add (measure_mono (subset_univ A)) ?_).trans_eq (add_comm _ _)
      rw [smul_apply, smul_eq_mul]
      exact (one_mul _).symm.trans_le (mul_le_mul_left (ENNReal.one_le_inv.mpr hνm_le) _)
    have hlt : 2 * ρm univ < ENNReal.ofReal (ε / 2) :=
      (ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hρm_univ).trans_le
        ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) 2).trans_eq (by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring))
    simpa [ENNReal.toReal_ofReal (half_pos hε).le, tvDist] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hetv.trans_lt hlt)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_tvDist_pow_mhKernel_comp_zero_of_ac hμ hπ_meas hπ_pos hπ_int hq_meas hq_pos hq_prob
      (ν := νtilde) (hνm_ac.smul_left (νm univ)⁻¹)) (ε / 2) (half_pos hε)
  refine ⟨m + K, fun n hn ↦ ?_⟩
  have hK_n := hK (n - m) (Nat.le_sub_of_add_le' hn)
  have htri : tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤
      tvDist ((κ ^ m : Kernel E E) ∘ₘ μ₀) νtilde +
        tvDist ((κ ^ (n - m) : Kernel E E) ∘ₘ νtilde) π := by
    rw [show (κ ^ n : Kernel E E) ∘ₘ μ₀ = (κ ^ (n - m) : Kernel E E) ∘ₘ ((κ ^ m : Kernel E E) ∘ₘ μ₀)
      by rw [Measure.comp_assoc, ← Kernel.pow_add, Nat.sub_add_cancel (by omega)]]
    exact (tvDist_triangle ..).trans (add_le_add_left
      (tvDist_comp_le (κ ^ (n - m) : Kernel E E) (measure_univ.trans measure_univ.symm)) _)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hK_n ⊢; linarith

/-- **Deterministic-start ergodicity (Main Theorem 2)**: from every $x_0 \in E$,
$\mathrm{tvDist}((\kappa^n)(x_0), \pi) \to 0$. -/
theorem tendsto_tvDist_pow_mhKernel_apply_zero (x₀ : E) :
    Tendsto (fun n : ℕ ↦ tvDist ((mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y)) ^ n : Kernel E E) x₀)
      (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x)))) atTop (𝓝 0) :=
  (tendsto_tvDist_pow_mhKernel_comp_zero hμ hπ_meas hπ_pos hπ_int hq_meas hq_pos hq_prob
    (Measure.dirac x₀)).congr fun _ ↦
      congrArg (tvDist · _) (Measure.dirac_bind (Kernel.measurable _) x₀)

/-- **Bounded observable convergence (Main Theorem 3)**: for bounded measurable $f$,
$\int f\,\mathrm{d}((\kappa^n) \circ_m \mu_0) \to \int f\,\mathrm{d}\pi$. -/
theorem tendsto_integral_pow_mhKernel_comp (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂((mhKernel μ (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (q x y)) ^ n : Kernel E E) ∘ₘ μ₀)) atTop
      (𝓝 (∫ x, f x ∂(normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (πHat x))))) := by
  obtain ⟨_, _, _⟩ := mhSetup hμ hπ_meas hπ_pos hπ_int hq_meas hq_prob
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_tvDist_pow_mhKernel_comp_zero hμ hπ_meas hπ_pos hπ_int hq_meas hq_pos
      hq_prob μ₀).const_mul C)
  rw [Real.norm_eq_abs]; exact abs_integral_sub_integral_le_mul_tvDist hf hC

end WithMH

end MHErgodicity

/-! ### Isotropic Gaussian Random-Walk Metropolis–Hastings on `EuclideanSpace ℝ ι` -/

section GaussianRWMH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic Gaussian random-walk proposal density on `EuclideanSpace ℝ ι` ($\sigma^2 I$). -/
@[expose] def gaussianRWStepPDF (σ : ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y

/-- Definitional unfolding of `ProbabilityTheory.gaussianRWStepPDF`. -/
theorem gaussianRWStepPDF_def (σ : ℝ) (x y : EuclideanSpace ℝ ι) :
    gaussianRWStepPDF σ x y =
      TauCeti.Probability.multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix ι ι ℝ)) y := rfl

/-- Symmetry of `ProbabilityTheory.gaussianRWStepPDF`: $q_\sigma(x, y) = q_\sigma(y, x)$. -/
theorem gaussianRWStepPDF_symm (σ : ℝ) (x y : EuclideanSpace ℝ ι) :
    gaussianRWStepPDF σ x y = gaussianRWStepPDF σ y x := by
  simp only [gaussianRWStepPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [show x - y = -(y - x) from (neg_sub y x).symm, map_neg, inner_neg_left, inner_neg_right,
    neg_neg]

/-- Strict positivity of `ProbabilityTheory.gaussianRWStepPDF` for $\sigma > 0$. -/
theorem gaussianRWStepPDF_pos {σ : ℝ} (hσ : 0 < σ) (x y : EuclideanSpace ℝ ι) :
    0 < gaussianRWStepPDF σ x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)).det_pos x y

/-- Joint measurability of `ProbabilityTheory.gaussianRWStepPDF`. -/
theorem measurable_uncurry_gaussianRWStepPDF (σ : ℝ) :
    Measurable (Function.uncurry (gaussianRWStepPDF (ι := ι) σ)) := by
  rw [show Function.uncurry (gaussianRWStepPDF (ι := ι) σ) = fun p ↦
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * ((σ ^ 2) • (1 : Matrix ι ι ℝ)).det ^ (-(1:ℝ)/2) *
      Real.exp (-⟪p.2 - p.1, (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin (p.2 - p.1)⟫ / 2) by
    ext ⟨x, y⟩; simp [gaussianRWStepPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]]
  have hsub : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - p.1) :=
    continuous_snd.sub continuous_fst
  exact (continuous_const.mul (Real.continuous_exp.comp
    (((hsub.inner ((LinearMap.continuous_of_finiteDimensional _).comp hsub)).neg).div_const
      2))).measurable

/-- Normalization of `ProbabilityTheory.gaussianRWStepPDF` against Lebesgue measure. -/
theorem lintegral_gaussianRWStepPDF_eq_one {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ ι) :
    ∫⁻ y, ENNReal.ofReal (gaussianRWStepPDF σ x y) ∂volume = 1 := by
  simpa [withDensity_apply _ MeasurableSet.univ, TauCeti.Probability.multivariateGaussianPDF_def,
    gaussianRWStepPDF] using (congrArg (fun M : Measure (EuclideanSpace ℝ ι) ↦ M univ)
      (TauCeti.Probability.multivariateGaussian_eq_withDensity
        (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) x)).symm

/-- The **isotropic Gaussian random-walk Metropolis–Hastings kernel** on `EuclideanSpace ℝ ι`. -/
@[expose] def gaussianRWMHKernel (πHat : EuclideanSpace ℝ ι → ℝ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  mhKernel volume (fun x ↦ ENNReal.ofReal (πHat x))
    (fun x y ↦ ENNReal.ofReal (gaussianRWStepPDF σ x y))

/-- Definitional unfolding of `ProbabilityTheory.gaussianRWMHKernel`. -/
theorem gaussianRWMHKernel_def (πHat : EuclideanSpace ℝ ι → ℝ) (σ : ℝ) :
    gaussianRWMHKernel πHat σ = mhKernel volume (fun x ↦ ENNReal.ofReal (πHat x))
      (fun x y ↦ ENNReal.ofReal (gaussianRWStepPDF σ x y)) := rfl

/-- `ProbabilityTheory.gaussianRWMHKernel` is Markov for measurable $\hat{\pi}$ and $\sigma > 0$. -/
theorem isMarkovKernel_gaussianRWMHKernel {πHat : EuclideanSpace ℝ ι → ℝ} (hπ : Measurable πHat)
    {σ : ℝ} (hσ : 0 < σ) : IsMarkovKernel (gaussianRWMHKernel πHat σ) :=
  isMarkovKernel_mhKernel volume hπ.ennreal_ofReal
    (measurable_uncurry_gaussianRWStepPDF σ).ennreal_ofReal (lintegral_gaussianRWStepPDF_eq_one hσ)

/-- Reversibility of `ProbabilityTheory.gaussianRWMHKernel` against the normalized target. -/
theorem isReversible_gaussianRWMHKernel {πHat : EuclideanSpace ℝ ι → ℝ} (hπ : Measurable πHat)
    (σ : ℝ) :
    (gaussianRWMHKernel πHat σ).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) :=
  isReversible_mhKernel_normalizedDensityMeasure volume hπ.ennreal_ofReal
    (measurable_uncurry_gaussianRWStepPDF σ).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity of the normalized target under `ProbabilityTheory.gaussianRWMHKernel`. -/
theorem invariant_gaussianRWMHKernel {πHat : EuclideanSpace ℝ ι → ℝ} (hπ : Measurable πHat)
    {σ : ℝ} (hσ : 0 < σ) :
    (gaussianRWMHKernel πHat σ).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) :=
  invariant_mhKernel_normalizedDensityMeasure volume hπ.ennreal_ofReal
    (measurable_uncurry_gaussianRWStepPDF σ).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_gaussianRWStepPDF_eq_one hσ)

section WithGaussianData

variable {πHat : EuclideanSpace ℝ ι → ℝ} (hπ_meas : Measurable πHat) (hπ_pos : ∀ x, 0 < πHat x)
  (hπ_int : Integrable πHat volume) {σ : ℝ} (hσ : 0 < σ)
include hπ_meas hπ_pos hπ_int hσ

/-- **Ergodicity of isotropic Gaussian RWMH (arbitrary initial law)**. -/
theorem tendsto_tvDist_pow_gaussianRWMHKernel_comp_zero (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ tvDist ((gaussianRWMHKernel πHat σ ^ n : Kernel _ _) ∘ₘ μ₀)
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x)))) atTop (𝓝 0) :=
  tendsto_tvDist_pow_mhKernel_comp_zero (NeZero.ne volume) hπ_meas hπ_pos hπ_int
    (measurable_uncurry_gaussianRWStepPDF σ) (gaussianRWStepPDF_pos hσ)
    (lintegral_gaussianRWStepPDF_eq_one hσ) μ₀

/-- **Ergodicity of isotropic Gaussian RWMH (deterministic start)**. -/
theorem tendsto_tvDist_pow_gaussianRWMHKernel_apply_zero (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ ↦ tvDist ((gaussianRWMHKernel πHat σ ^ n : Kernel _ _) x₀)
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x)))) atTop (𝓝 0) :=
  tendsto_tvDist_pow_mhKernel_apply_zero (NeZero.ne volume) hπ_meas hπ_pos hπ_int
    (measurable_uncurry_gaussianRWStepPDF σ) (gaussianRWStepPDF_pos hσ)
    (lintegral_gaussianRWStepPDF_eq_one hσ) x₀

/-- **Bounded observable expectation convergence for isotropic Gaussian RWMH**. -/
theorem tendsto_integral_pow_gaussianRWMHKernel_comp (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ₀] {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂((gaussianRWMHKernel πHat σ ^ n : Kernel _ _) ∘ₘ μ₀)) atTop
      (𝓝 (∫ x, f x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))))) :=
  tendsto_integral_pow_mhKernel_comp (NeZero.ne volume) hπ_meas hπ_pos hπ_int
    (measurable_uncurry_gaussianRWStepPDF σ) (gaussianRWStepPDF_pos hσ)
    (lintegral_gaussianRWStepPDF_eq_one hσ) μ₀ hf hC

end WithGaussianData

end GaussianRWMH

/-! ### Nontriviality and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: isotropic Gaussian RWMH ($\sigma = 1$) targeting the standard Gaussian on
`EuclideanSpace ℝ (Fin 1)` converges from $0$ to `ProbabilityTheory.multivariateGaussian 0 1`. -/
theorem tendsto_tvDist_pow_gaussianRWMHKernel_stdGaussian_fin1 :
    Tendsto (fun n : ℕ ↦ tvDist
      ((gaussianRWMHKernel (TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 ^ n : Kernel _ _) 0)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      atTop (𝓝 0) := by
  let πHat := TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hπ_pos := TauCeti.Probability.multivariateGaussianPDFReal_pos
    (ι := Fin 1) Matrix.PosDef.one.det_pos 0
  have hwd : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (πHat x)) := by
    simpa [TauCeti.Probability.multivariateGaussianPDF_def, πHat] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity
        (Matrix.PosDef.one (n := Fin 1) (R := ℝ)) 0
  have hZ : ∫⁻ x, ENNReal.ofReal (πHat x) ∂volume = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      (congrArg (fun M : Measure (EuclideanSpace ℝ (Fin 1)) ↦ M univ) hwd).symm
  have hπ_int : Integrable πHat volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm,
        lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hπ_pos x)], hZ]
      exact ENNReal.one_lt_top⟩
  have hnorm : normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x)) =
      multivariateGaussian 0 1 := by
    rw [normalizedDensityMeasure_def, hZ, inv_one, one_smul, hwd]
  rw [← hnorm]
  exact tendsto_tvDist_pow_gaussianRWMHKernel_apply_zero
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1) hπ_pos hπ_int zero_lt_one 0

/-- **Negative sharpness witness (reducible diagonal proposal on `Bool`)**: when
$q(x, y) = \mathbf{1}_{x = y}$, $\kappa = \mathrm{id}$, $\mathrm{tvDist}((\kappa^n)(\mathrm{false}),
\pi) = 1$, and ergodicity fails. -/
theorem not_tendsto_tvDist_pow_mhKernel_diagonal_bool :
    let q : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else 0
    let κ : Kernel Bool Bool := mhKernel Measure.count (fun _ : Bool ↦ ENNReal.ofReal (1 : ℝ))
      (fun x y ↦ ENNReal.ofReal (q x y))
    let π := normalizedDensityMeasure Measure.count (fun _ : Bool ↦ ENNReal.ofReal (1 : ℝ))
    (∀ x y, q x y = q y x) ∧ (∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂Measure.count = 1) ∧
    (∀ n : ℕ, tvDist ((κ ^ n) false) π = 1) ∧
    ¬ Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) false) π) atTop (𝓝 0) := by
  intro q κ π
  have hprob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂Measure.count = 1 := fun x ↦ by
    rw [lintegral_count]; cases x <;> simp [q]
  have hκ_id : κ = Kernel.id := by
    ext x s hs
    let Q : Bool → Bool → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (q a b)
    let α := mhAcceptProb (fun _ : Bool ↦ ENNReal.ofReal 1) Q
    have hq_meas : Measurable (Function.uncurry Q) := measurable_of_countable _
    have hα_meas : Measurable (Function.uncurry α) :=
      measurable_uncurry_mhAcceptProb measurable_const hq_meas
    have : IsMarkovKernel (proposalDensityKernel Measure.count Q) :=
      isMarkovKernel_proposalDensityKernel Measure.count hq_meas hprob
    have hself : α x x = 1 :=
      mhAcceptProb_self (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hP_dirac : proposalDensityKernel Measure.count Q x = Measure.dirac x := by
      ext t ht
      rw [proposalDensityKernel_apply' Measure.count hq_meas x t, ← lintegral_indicator ht,
        lintegral_count, tsum_bool, Measure.dirac_apply' x ht]
      cases x <;> by_cases hf : false ∈ t <;> by_cases ht' : true ∈ t <;> simp [Q, q, hf, ht']
    dsimp only [κ]
    rw [mhKernel_def, acceptRejectKernel_apply' _ hα_meas x hs, hP_dirac,
      lintegral_dirac' x (show Measurable fun θ' ↦ (1 : ℝ≥0∞) - α x θ' from
        measurable_const.sub hα_meas.of_uncurry_left), hself, tsub_self, mul_zero, add_zero,
      ← lintegral_indicator hs, lintegral_dirac' x (hα_meas.of_uncurry_left.indicator hs),
      Kernel.id_apply, Measure.dirac_apply' x hs]
    by_cases hxs : x ∈ s <;> simp [hxs, hself]
  have hπ_Z : ∫⁻ _ : Bool, ENNReal.ofReal (1 : ℝ) ∂Measure.count = 2 := by
    rw [lintegral_count]; norm_num
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_normalizedDensityMeasure (by rw [hπ_Z]; norm_num) (by rw [hπ_Z]; norm_num)
  have htv_eq : ∀ n : ℕ, tvDist ((κ ^ n) false) π = 1 := fun n ↦ by
    rw [show κ ^ n = Kernel.id by rw [hκ_id]; exact one_pow n, Kernel.id_apply, tvDist_dirac_left,
      normalizedDensityMeasure_real_apply Measure.count _ (measurableSet_singleton false),
      hπ_Z, ENNReal.toReal_ofNat,
      show ∫⁻ _ in ({false} : Set Bool), ENNReal.ofReal (1 : ℝ) ∂Measure.count = 1 by simp,
      ENNReal.toReal_one]; norm_num
  refine ⟨fun x y ↦ by dsimp [q]; by_cases h : x = y <;> simp [h, eq_comm], hprob, htv_eq,
    fun h ↦ by simp_rw [htv_eq] at h; linarith [tendsto_nhds_unique h tendsto_const_nhds]⟩

end Witnesses

end ProbabilityTheory

end
