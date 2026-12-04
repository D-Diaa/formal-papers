module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpFormIdent
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpSemigroup
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus

/-!
# Reverse Dirichlet Domain Inclusion and Heat-Equation Time Derivatives

Under standard Lean axioms, reverse domain inclusion and semigroup/kernel time-differentiation
identities for
whole-space pure-jump Hunt heat kernels on $\mathbb{R}^d$:

* Section 1: Reverse Dirichlet domain inclusion — every continuous function
  $w \in L^2(\mathbb{R}^d) \cap \mathcal{D}(\mathcal{E}_P)$ lies in the nonlocal Euclidean
  Dirichlet domain $\mathcal{F}(\mathbb{R}^d)$, proved via a $\mathbb{Z}^d$ product-tent
  partition of unity, disjoint-support Lipschitz generator convergence, and monotone convergence.
* Section 2: Spatial continuity and $\mathcal{F}(\mathbb{R}^d)$ membership for semigroup slices
  $P_t f$ and heat-kernel slices $p_t(x_0, \cdot)$, together with exact time-differentiation
  formulas $\frac{d}{dr} \int g\,P_r f = -\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(g, P_r f)$,
  $\frac{d}{dr} \int (P_r f)^2 = -\mathcal{E}_{\mathbb{R}^d}(P_r f, P_r f)$, and
  $\frac{d}{dr} \int g(y)\,p(r, x_0, y)\,dy =
    -\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(g, p_r(x_0, \cdot))$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Reverse Dirichlet Domain Inclusion via Product-Tent Partitions of Unity -/

section ReverseDomainInclusion

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Product-measure integrability of $(x, y) \mapsto f(x) g(y) p(t, x, y)$ for $f, g \in L^2$. -/
lemma integrable_mul_kernel_of_memLp (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {t : ℝ} (ht : 0 < t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * g q.2 * p t q.1 q.2) (volume.prod volume) := by
  have hprod_g : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (g q.2) ^ 2) (volume.prod volume) := by
    have h := integrableOn_prod_kernel_mul_nonneg hp ht
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg).integrableOn
      (fun _ ↦ sq_nonneg _)
    simpa only [Measure.restrict_univ] using h
  have hprod_f_sw : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (f q.2) ^ 2) (volume.prod volume) := by
    have h := integrableOn_prod_kernel_mul_nonneg hp ht
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).integrableOn
      (fun _ ↦ sq_nonneg _)
    simpa only [Measure.restrict_univ] using h
  have hprod_f : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (f q.1) ^ 2) (volume.prod volume) :=
    hprod_f_sw.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
  have hp_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2) := hp.measurable.comp (measurable_const.prodMk measurable_id)
  have hf_fst : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.1)
      (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hg_snd : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g q.2)
      (volume.prod volume) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (hprod_f.add hprod_g).mono' ((hf_fst.mul hg_snd).mul hp_m.aestronglyMeasurable)
    (ae_of_all _ fun q ↦ ?_)
  have hp0 := hp.nonneg ht q.1 q.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp0]
  have hab : |f q.1| * |g q.2| ≤ (f q.1) ^ 2 + (g q.2) ^ 2 := by
    have hsq : (|f q.1| - |g q.2|) ^ 2 = (f q.1) ^ 2 - 2 * |f q.1| * |g q.2| + (g q.2) ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs]
    nlinarith [sq_nonneg (|f q.1| - |g q.2|), hsq]
  calc |f q.1| * |g q.2| * p t q.1 q.2
      ≤ ((f q.1) ^ 2 + (g q.2) ^ 2) * p t q.1 q.2 := mul_le_mul_of_nonneg_right hab hp0
    _ = p t q.1 q.2 * (f q.1) ^ 2 + p t q.1 q.2 * (g q.2) ^ 2 := by ring
/-- Product-measure integrability of $(x, y) \mapsto (f(x) - f(y))^2 p(t, x, y)$ for $f \in L^2$. -/
lemma integrable_sq_sub_mul_kernel (hp : IsSymmetricSubMarkovDensity Set.univ p volume)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (f q.1 - f q.2) ^ 2 * p t q.1 q.2) (volume.prod volume) := by
  have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (f q.2) ^ 2) (volume.prod volume) := by
    have h := integrableOn_prod_kernel_mul_nonneg hp ht
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).integrableOn
      (fun _ ↦ sq_nonneg _)
    simpa only [Measure.restrict_univ] using h
  have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (f q.1) ^ 2) (volume.prod volume) :=
    h2.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
  have h12 := integrable_mul_kernel_of_memLp hp ht hf hf
  have hcomb : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (p t q.1 q.2 * (f q.1) ^ 2 + p t q.1 q.2 * (f q.2) ^ 2) -
        2 * (f q.1 * f q.2 * p t q.1 q.2)) (volume.prod volume) :=
    (h1.add h2).sub (h12.const_mul 2)
  exact hcomb.congr (ae_of_all _ fun q ↦ by dsimp only; ring)
/-- Exact symmetrized expression for the semigroup Dirichlet form quotient under conservativeness:
$\mathcal{E}_P^{(t)}(f) = \frac{1}{2 t} \iint (f(x) - f(y))^2 p(t, x, y)\,dx\,dy$. -/
theorem formQuotient_eq_half_integral_sq_mul_kernel
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    (jumpContractionSemigroup hsys).formQuotient t (hf.toLp f) =
      (1 / 2 : ℝ) * t⁻¹ *
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (f q.1 - f q.2) ^ 2 * p t q.1 q.2 ∂(volume.prod volume) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  rw [jumpContractionSemigroup_formQuotient_eq hsys ht hf]
  have hf_sq : Integrable (fun x ↦ (f x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (f q.2) ^ 2) (volume.prod volume) := by
    have h := integrableOn_prod_kernel_mul_nonneg hp ht hf_sq.integrableOn (fun _ ↦ sq_nonneg _)
    simpa only [Measure.restrict_univ] using h
  have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2 * (f q.1) ^ 2) (volume.prod volume) :=
    h2.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht q.2 q.1])
  have h12 := integrable_mul_kernel_of_memLp hp ht hf hf
  have hcons : ∀ x : EuclideanSpace ℝ (Fin d), ∫ y, p t x y = 1 := fun x ↦ by
    simpa only [survivalProb_apply, setIntegral_univ] using hsys.killedFamily.conservative ht x
  have hI1 : (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      p t q.1 q.2 * (f q.1) ^ 2 ∂(volume.prod volume)) = ∫ x, (f x) ^ 2 := by
    rw [integral_prod _ h1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_mul_const, hcons x, one_mul]
  have hI2 : (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      p t q.1 q.2 * (f q.2) ^ 2 ∂(volume.prod volume)) = ∫ x, (f x) ^ 2 := by
    rw [integral_prod_symm _ h2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hsym : (fun x ↦ p t x y * (f y) ^ 2) = fun x ↦ p t y x * (f y) ^ 2 := by
      ext x; rw [hp.symm ht x y]
    rw [hsym, integral_mul_const, hcons y, one_mul]
  have hI12 : (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      f q.1 * f q.2 * p t q.1 q.2 ∂(volume.prod volume)) =
      ∫ x, f x * ∫ y, p t x y * f y := by
    rw [integral_prod _ h12]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hrew : (fun y ↦ f x * f y * p t x y) = fun y ↦ f x * (p t x y * f y) := by
      ext y; ring
    rw [hrew, integral_const_mul]
  have hcross_int : Integrable (fun x ↦ f x * ∫ y, p t x y * f y) volume := by
    refine h12.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hrew : (fun y ↦ f x * f y * p t x y) = fun y ↦ f x * (p t x y * f y) := by
      ext y; ring
    rw [hrew, integral_const_mul]
  have hdiff_eq : (∫ x, f x * (f x - ∫ y, p t x y * f y)) =
      (∫ x, (f x) ^ 2) - (∫ x, f x * ∫ y, p t x y * f y) := by
    have hpt : (fun x ↦ f x * (f x - ∫ y, p t x y * f y)) =
        fun x ↦ (f x) ^ 2 - f x * ∫ y, p t x y * f y := by ext x; ring
    rw [hpt, integral_sub hf_sq hcross_int]
  have hexp : (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (f q.1 - f q.2) ^ 2 * p t q.1 q.2 ∂(volume.prod volume)) =
      (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        p t q.1 q.2 * (f q.1) ^ 2 ∂(volume.prod volume)) +
      (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        p t q.1 q.2 * (f q.2) ^ 2 ∂(volume.prod volume)) -
      2 * (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f q.1 * f q.2 * p t q.1 q.2 ∂(volume.prod volume)) := by
    have h12_sum : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p t q.1 q.2 * (f q.1) ^ 2 + p t q.1 q.2 * (f q.2) ^ 2) (volume.prod volume) := h1.add h2
    have h12_two : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (f q.1 * f q.2 * p t q.1 q.2)) (volume.prod volume) := h12.const_mul 2
    have hpt : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (f q.1 - f q.2) ^ 2 * p t q.1 q.2) =
        fun q ↦ (p t q.1 q.2 * (f q.1) ^ 2 + p t q.1 q.2 * (f q.2) ^ 2) -
          2 * (f q.1 * f q.2 * p t q.1 q.2) := by ext q; ring
    rw [hpt, integral_sub h12_sum h12_two, integral_add h1 h2, integral_const_mul]
  rw [hexp, hI1, hI2, hI12, hdiff_eq]
  ring
/-- Off-diagonal small-time jump convergence on disjointly supported nonnegative compactly
supported Lipschitz test functions:
$t^{-1} \iint \varphi(x) \psi_0(y) p(t, x, y)\,dx\,dy \to
\iint \varphi(x) \psi_0(y) J(x, y)\,dx\,dy$. -/
theorem tendsto_inv_mul_integral_disjoint_lipschitz
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {K₁ K₂ : ℝ≥0}
    {φ ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_supp : HasCompactSupport φ) (hψ₀_supp : HasCompactSupport ψ₀)
    (hφ_lip : LipschitzWith K₁ φ) (hψ₀_lip : LipschitzWith K₂ ψ₀)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x)
    (hdisj : ∀ x, φ x * ψ₀ x = 0) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ *
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φ q.1 * ψ₀ q.2 * p t q.1 q.2 ∂(volume.prod volume))
        (nhdsWithin 0 (Ioi 0))
        (nhds (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2
            ∂(volume.prod volume))) := by
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨_, _, _, hκ⟩ := hκ_has
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hφ_L2 : MemLp φ 2 volume := hφ_lip.continuous.memLp_of_hasCompactSupport hφ_supp
  have hψ₀_L2 : MemLp ψ₀ 2 volume :=
    hψ₀_lip.continuous.memLp_of_hasCompactSupport hψ₀_supp
  have hφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith
    hsys.admissible Set.univ hφ_supp hφ_lip
  have hψ₀_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith
    hsys.admissible Set.univ hψ₀_supp hψ₀_lip
  have hmul_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 - φ q.2) * (ψ₀ q.1 - ψ₀ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
    simpa only [univ_prod_univ, integrableOn_univ] using
      integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ
        hsys.admissible.hasEllipticHolderJumpCoeff hφ_dom hψ₀_dom
  have hmeas_J : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    ((hφ_lip.continuous.measurable.comp measurable_fst).mul
      (hψ₀_lip.continuous.measurable.comp measurable_snd)).mul
      (measurable_uncurry_stableLikeJumpKernel hψ hsys.admissible.hasEllipticHolderJumpCoeff)
  have hJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    refine hmul_int.neg.mono' hmeas_J.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hJ0 := stableLikeJumpKernel_nonneg hψ hsys.admissible.hasEllipticHolderJumpCoeff q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn q.1) (hψ₀_nn q.2)) hJ0)]
    have hexp :
        -((φ q.1 - φ q.2) * (ψ₀ q.1 - ψ₀ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
        φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
      have h1 := hdisj q.1
      have h2 := hdisj q.2
      calc -((φ q.1 - φ q.2) * (ψ₀ q.1 - ψ₀ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
          = (-(φ q.1 * ψ₀ q.1 + φ q.2 * ψ₀ q.2) +
              (φ q.1 * ψ₀ q.2 + φ q.2 * ψ₀ q.1)) *
                stableLikeJumpKernel β α ψ κ q.1 q.2 := by ring
        _ = φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
              φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
            rw [h1, h2]; ring
    simp only [Pi.neg_apply, hexp]
    linarith [mul_nonneg (mul_nonneg (hφ_nn q.2) (hψ₀_nn q.1)) hJ0]
  have hJ_swap_int : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) :=
    hJ_int.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]
      rw [stableLikeJumpKernel_symm hκ.symm q.2 q.1])
  have hJ_swap_eq : (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    have h1 := integral_prod_symm
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) hJ_swap_int
    have h2 := integral_prod
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) hJ_int
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    dsimp only
    rw [stableLikeJumpKernel_symm hκ.symm y x]
  have hform_eq : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ ψ₀ =
      -(∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ
      hsys.admissible.hasEllipticHolderJumpCoeff hφ_dom hψ₀_dom,
      univ_prod_univ, setIntegral_univ]
    have hpt : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ q.1 - φ q.2) * (ψ₀ q.1 - ψ₀ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
        fun q ↦ -(φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
      ext q
      have h1 := hdisj q.1
      have h2 := hdisj q.2
      calc (φ q.1 - φ q.2) * (ψ₀ q.1 - ψ₀ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
          = ((φ q.1 * ψ₀ q.1 + φ q.2 * ψ₀ q.2) -
              (φ q.1 * ψ₀ q.2 + φ q.2 * ψ₀ q.1)) *
                stableLikeJumpKernel β α ψ κ q.1 q.2 := by ring
        _ = -(φ q.1 * ψ₀ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
              φ q.2 * ψ₀ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
            rw [h1, h2]; ring
    rw [hpt, integral_neg, integral_add hJ_int hJ_swap_int, hJ_swap_eq]
    ring
  refine ⟨hJ_int, ?_⟩
  have hlim := (hsys.tendsto_dirichletForm_ambient hφ_supp hψ₀_supp hφ_lip hψ₀_lip).neg
  rw [hform_eq, neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hprod_p := integrable_mul_kernel_of_memLp hp ht0 hφ_L2 hψ₀_L2
  have hI : (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      φ q.1 * ψ₀ q.2 * p t q.1 q.2 ∂(volume.prod volume)) =
      ∫ x, φ x * ∫ y, p t x y * ψ₀ y := by
    rw [integral_prod _ hprod_p]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hrew : (fun y ↦ φ x * ψ₀ y * p t x y) = fun y ↦ φ x * (p t x y * ψ₀ y) := by
      ext y; ring
    rw [hrew, integral_const_mul]
  have hsub : (∫ x, φ x * (ψ₀ x - ∫ y, p t x y * ψ₀ y)) =
      -(∫ x, φ x * ∫ y, p t x y * ψ₀ y) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have h0 := hdisj x
    nlinarith
  rw [hsub, ← hI]; ring
/-- One-dimensional piecewise-linear tent function $\max(1 - |s|, 0)$ supported in $(-1, 1)$. -/
def tent1D (s : ℝ) : ℝ := max (1 - |s|) 0
/-- Evaluation of `tent1D` at $0$. -/
@[simp] lemma tent1D_zero : tent1D 0 = 1 := by simp [tent1D]

lemma tent1D_nonneg (s : ℝ) : 0 ≤ tent1D s := le_max_right _ _

lemma tent1D_le_one (s : ℝ) : tent1D s ≤ 1 := max_le (by linarith [abs_nonneg s]) zero_le_one

lemma tent1D_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ |s|) : tent1D s = 0 := max_eq_right (by linarith)

lemma lipschitzWith_tent1D : LipschitzWith 1 tent1D := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, tent1D]
  have h1 : |max (1 - |s|) 0 - max (1 - |t|) 0| ≤ |(1 - |s|) - (1 - |t|)| :=
    abs_max_sub_max_le_abs _ _ 0
  refine h1.trans ?_
  rw [show (1 - |s|) - (1 - |t|) = -(|s| - |t|) by ring, abs_neg]
  exact abs_abs_sub_abs_le_abs_sub s t

lemma sum_tent1D_le_one (S : Finset ℤ) (x : ℝ) :
    ∑ k ∈ S, tent1D (x - (k : ℝ)) ≤ 1 := by
  let n : ℤ := ⌊x⌋
  have hle : (n : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  have hpair : tent1D (x - (n : ℝ)) + tent1D (x - ((n + 1 : ℤ) : ℝ)) = 1 := by
    have h1 : |x - (n : ℝ)| = x - (n : ℝ) := abs_of_nonneg (by linarith)
    have h2 : |x - ((n + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 - x := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    simp only [tent1D, h1, h2]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have hzero : ∀ k : ℤ, k ≠ n → k ≠ n + 1 → tent1D (x - (k : ℝ)) = 0 := by
    intro k hkn hkn1
    refine tent1D_eq_zero_of_one_le ?_
    rcases lt_or_gt_of_ne hkn with hlt_k | hgt_k
    · have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have : k ≤ n - 1 := Int.le_sub_one_of_lt hlt_k
        exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk_ge : (n : ℝ) + 2 ≤ (k : ℝ) := by
        have hgt1 : n + 1 < k := lt_of_le_of_ne (Int.add_one_le_of_lt hgt_k) hkn1.symm
        have : n + 2 ≤ k := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith
  have hsub : ∑ k ∈ S, tent1D (x - (k : ℝ)) ≤
      ∑ k ∈ S ∪ ({n, n + 1} : Finset ℤ), tent1D (x - (k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun k _ _ ↦ tent1D_nonneg _)
  have heq : ∑ k ∈ S ∪ ({n, n + 1} : Finset ℤ), tent1D (x - (k : ℝ)) =
      ∑ k ∈ ({n, n + 1} : Finset ℤ), tent1D (x - (k : ℝ)) := by
    refine (Finset.sum_subset Finset.subset_union_right ?_).symm
    intro k _ hk_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    exact hzero k hk_not.1 hk_not.2
  rw [heq, Finset.sum_pair (by omega : n ≠ n + 1), hpair] at hsub
  exact hsub

lemma sum_tent1D_Icc_eq_one {M : ℕ} {x : ℝ} (hx : |x| ≤ (M : ℝ)) :
    ∑ k ∈ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1), tent1D (x - (k : ℝ)) = 1 := by
  let n : ℤ := ⌊x⌋
  have hle : (n : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  have hn_lo : -(M : ℤ) ≤ n := by
    have h1 : ((-(M : ℤ) : ℤ) : ℝ) ≤ x := by push_cast; linarith [neg_abs_le x]
    exact Int.le_floor.mpr h1
  have hn_hi : n ≤ (M : ℤ) := by
    have h1 : (n : ℝ) ≤ (M : ℝ) := hle.trans ((le_abs_self x).trans hx)
    exact_mod_cast h1
  have hmem_n : n ∈ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1) := by
    simp only [Finset.mem_Icc]; omega
  have hmem_n1 : n + 1 ∈ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1) := by
    simp only [Finset.mem_Icc]; omega
  have hsub : ({n, n + 1} : Finset ℤ) ⊆ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hzero : ∀ k ∈ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1),
      k ∉ ({n, n + 1} : Finset ℤ) → tent1D (x - (k : ℝ)) = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine tent1D_eq_zero_of_one_le ?_
    rcases lt_or_gt_of_ne hk.1 with hlt_k | hgt_k
    · have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have : k ≤ n - 1 := Int.le_sub_one_of_lt hlt_k
        exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk_ge : (n : ℝ) + 2 ≤ (k : ℝ) := by
        have hgt1 : n + 1 < k := lt_of_le_of_ne (Int.add_one_le_of_lt hgt_k) (Ne.symm hk.2)
        have : n + 2 ≤ k := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega : n ≠ n + 1)]
  have h1 : |x - (n : ℝ)| = x - (n : ℝ) := abs_of_nonneg (by linarith)
  have h2 : |x - ((n + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 - x := by
    push_cast; rw [abs_of_nonpos (by linarith)]; ring
  simp only [tent1D, h1, h2]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring
/-- Grid center $h \cdot m \in \mathbb{R}^d$ for mesh size $h$ and lattice point
$m \in \mathbb{Z}^d$. -/
noncomputable def gridCenter (h : ℝ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ h * (m j : ℝ)
/-- Coordinatewise product-tent function $\prod_{j = 1}^d \mathrm{tent1D}(x_j / h - m_j)$ on
$\mathbb{R}^d$. -/
noncomputable def gridTent (h : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, tent1D (x j / h - (m j : ℝ))

lemma norm_le_dim_add_one_mul_of_coord_le {v : EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ j : Fin d, |v j| ≤ C) :
    ‖v‖ ≤ ((d : ℝ) + 1) * C := by
  have hsq : ‖v‖ ^ 2 ≤ (((d : ℝ) + 1) * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin d, ‖v j‖ ^ 2 ≤ C ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin d, C ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (d : ℝ) * C ^ 2 := by simp
      _ ≤ ((d : ℝ) + 1) ^ 2 * C ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg C)
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
      _ = (((d : ℝ) + 1) * C) ^ 2 := by ring
  nlinarith [norm_nonneg v, mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) hC]

lemma gridTent_nonneg (h : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gridTent h m x :=
  Finset.prod_nonneg fun _ _ ↦ tent1D_nonneg _

lemma gridTent_le_one (h : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    gridTent h m x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ tent1D_nonneg _) (fun _ _ ↦ tent1D_le_one _)

lemma coord_lt_of_gridTent_ne_zero {h : ℝ} {m : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : gridTent h m x ≠ 0) (j : Fin d) :
    |x j / h - (m j : ℝ)| < 1 := by
  by_contra hge; push Not at hge
  refine hx (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  exact tent1D_eq_zero_of_one_le hge

lemma norm_sub_gridCenter_le_of_gridTent_ne_zero {h : ℝ} (hh : 0 < h) {m : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : gridTent h m x ≠ 0) :
    ‖x - gridCenter h m‖ ≤ ((d : ℝ) + 1) * h := by
  refine norm_le_dim_add_one_mul_of_coord_le hh.le fun j ↦ ?_
  have h1 := coord_lt_of_gridTent_ne_zero hx j
  have hrew : (x - gridCenter h m) j = (x j / h - (m j : ℝ)) * h := by
    simp only [PiLp.sub_apply, gridCenter]
    field_simp [hh.ne']
  rw [hrew, abs_mul, abs_of_pos hh]
  nlinarith

lemma hasCompactSupport_gridTent {h : ℝ} (hh : 0 < h) (m : Fin d → ℤ) :
    HasCompactSupport (gridTent h m) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (gridCenter h m) (((d : ℝ) + 1) * h)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_gridCenter_le_of_gridTent_ne_zero hh hx

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hsplit : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [hsplit]
    have ha_prod_nn : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha_prod_le1 : ∏ j ∈ s, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hbi_nn : 0 ≤ b i := hb0 i (Finset.mem_insert_self i s)
    have hbi_le1 : b i ≤ 1 := hb1 i (Finset.mem_insert_self i s)
    have hih := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb1 j (Finset.mem_insert_of_mem hj))
    calc |(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
        ≤ |(a i - b i) * ∏ j ∈ s, a j| + |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| :=
          abs_add_le _ _
      _ = |a i - b i| * (∏ j ∈ s, a j) + b i * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha_prod_nn, abs_of_nonneg hbi_nn]
      _ ≤ |a i - b i| * 1 + 1 * ∑ j ∈ s, |a j - b j| := by
          gcongr
      _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

lemma lipschitzWith_gridTent {h : ℝ} (hh : 0 < h) (m : Fin d → ℤ) :
    LipschitzWith (Real.toNNReal ((d : ℝ) / h)) (gridTent h m) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [dist_eq_norm, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (d : ℝ) / h)]
  have hprod := abs_prod_sub_prod_le Finset.univ
    (fun j : Fin d ↦ tent1D (x j / h - (m j : ℝ)))
    (fun j : Fin d ↦ tent1D (y j / h - (m j : ℝ)))
    (fun _ _ ↦ tent1D_nonneg _) (fun _ _ ↦ tent1D_le_one _)
    (fun _ _ ↦ tent1D_nonneg _) (fun _ _ ↦ tent1D_le_one _)
  refine hprod.trans ?_
  have hterm : ∀ j : Fin d,
      |tent1D (x j / h - (m j : ℝ)) - tent1D (y j / h - (m j : ℝ))| ≤ ‖x - y‖ / h := by
    intro j
    have hlip := lipschitzWith_iff_dist_le_mul.mp lipschitzWith_tent1D
      (x j / h - (m j : ℝ)) (y j / h - (m j : ℝ))
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
    refine hlip.trans ?_
    rw [show x j / h - (m j : ℝ) - (y j / h - (m j : ℝ)) = (x - y) j / h by
      simp only [PiLp.sub_apply]; ring, abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
  calc ∑ j : Fin d, |tent1D (x j / h - (m j : ℝ)) - tent1D (y j / h - (m j : ℝ))|
      ≤ ∑ _j : Fin d, ‖x - y‖ / h := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (d : ℝ) * (‖x - y‖ / h) := by simp
    _ = (d : ℝ) / h * ‖x - y‖ := by ring

lemma sum_gridTent_le_one (h : ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)),
      gridTent h m x ≤ 1 := by
  dsimp only [gridTent]
  rw [Finset.sum_prod_piFinset (Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1))
    (fun j k ↦ tent1D (x j / h - (k : ℝ)))]
  exact Finset.prod_le_one₀
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tent1D_nonneg _)
    (fun _ _ ↦ sum_tent1D_le_one _ _)

lemma sum_gridTent_eq_one {h : ℝ} (hh : 0 < h) {M : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ h * (M : ℝ)) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)),
      gridTent h m x = 1 := by
  dsimp only [gridTent]
  rw [Finset.sum_prod_piFinset (Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1))
    (fun j k ↦ tent1D (x j / h - (k : ℝ)))]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  refine sum_tent1D_Icc_eq_one ?_
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  linarith

lemma gridTent_mul_eq_zero_of_far {h : ℝ} {m n : Fin d → ℤ}
    (hfar : ∃ j : Fin d, (2 : ℤ) ≤ |m j - n j|) (z : EuclideanSpace ℝ (Fin d)) :
    gridTent h m z * gridTent h n z = 0 := by
  by_contra hne
  have hm : gridTent h m z ≠ 0 := left_ne_zero_of_mul hne
  have hn : gridTent h n z ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨j, hj⟩ := hfar
  have h1 := coord_lt_of_gridTent_ne_zero hm j
  have h2 := coord_lt_of_gridTent_ne_zero hn j
  have htri : |(m j : ℝ) - (n j : ℝ)| < 2 := by
    have hsplit : (m j : ℝ) - (n j : ℝ) =
        -(z j / h - (m j : ℝ)) + (z j / h - (n j : ℝ)) := by ring
    rw [hsplit]
    calc |-(z j / h - (m j : ℝ)) + (z j / h - (n j : ℝ))|
        ≤ |-(z j / h - (m j : ℝ))| + |z j / h - (n j : ℝ)| := abs_add_le _ _
      _ = |z j / h - (m j : ℝ)| + |z j / h - (n j : ℝ)| := by rw [abs_neg]
      _ < 1 + 1 := add_lt_add h1 h2
      _ = 2 := by norm_num
  have hge : (2 : ℝ) ≤ |(m j : ℝ) - (n j : ℝ)| := by exact_mod_cast hj
  linarith

lemma exists_far_of_norm_sub_ge {h δ : ℝ} (hh : 0 < h)
    (hsep : 3 * ((d : ℝ) + 1) * h < δ) {m n : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : gridTent h m x ≠ 0) (hy : gridTent h n y ≠ 0)
    (hxy : δ ≤ ‖x - y‖) :
    ∃ j : Fin d, (2 : ℤ) ≤ |m j - n j| := by
  by_contra hnot
  push Not at hnot
  have hle_coord : ∀ j : Fin d, |(x - y) j| ≤ 3 * h := by
    intro j
    have h1 := coord_lt_of_gridTent_ne_zero hx j
    have h2 := coord_lt_of_gridTent_ne_zero hy j
    have hmn : |(m j : ℝ) - (n j : ℝ)| ≤ 1 := by
      have hlt2 := abs_lt.mp (hnot j)
      have : |m j - n j| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have hsplit : (x - y) j =
        ((x j / h - (m j : ℝ)) + ((m j : ℝ) - (n j : ℝ)) - (y j / h - (n j : ℝ))) * h := by
      simp only [PiLp.sub_apply]; field_simp [hh.ne']; ring
    rw [hsplit, abs_mul, abs_of_pos hh]
    have hsum : |(x j / h - (m j : ℝ)) + ((m j : ℝ) - (n j : ℝ)) -
        (y j / h - (n j : ℝ))| ≤ 3 := by
      calc |(x j / h - (m j : ℝ)) + ((m j : ℝ) - (n j : ℝ)) - (y j / h - (n j : ℝ))|
          ≤ |(x j / h - (m j : ℝ)) + ((m j : ℝ) - (n j : ℝ))| + |y j / h - (n j : ℝ)| :=
            abs_sub _ _
        _ ≤ |x j / h - (m j : ℝ)| + |(m j : ℝ) - (n j : ℝ)| + |y j / h - (n j : ℝ)| := by
            linarith [abs_add_le (x j / h - (m j : ℝ)) ((m j : ℝ) - (n j : ℝ))]
        _ ≤ 3 := by linarith
    nlinarith
  have hnorm := norm_le_dim_add_one_mul_of_coord_le (by positivity : 0 ≤ 3 * h) hle_coord
  linarith
end ReverseDomainInclusion
end ProbabilityTheory
open ProbabilityTheory
namespace PaperLib.ProbabilityTheory
section ReverseDomainInclusion
variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Reverse Dirichlet domain inclusion: every continuous function
$w \in L^2(\mathbb{R}^d) \cap \mathcal{D}(\mathcal{E}_P)$ lies in the nonlocal Euclidean Dirichlet
domain $\mathcal{F}(\mathbb{R}^d)$. -/
theorem IsJumpHuntHeatKernel.mem_dirichletDomain_of_continuous_mem_formDomain
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : Continuous w) (hw_L2 : MemLp w 2 volume)
    (hw_dom : hw_L2.toLp w ∈ (jumpContractionSemigroup hsys).formDomain) :
    w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let P := jumpContractionSemigroup hsys
  let Dd : ℝ := (d : ℝ) + 1
  have hDd_pos : 0 < Dd := by positivity
  let J : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ stableLikeJumpKernel β α ψ κ q.1 q.2
  have hJ_meas : Measurable J := measurable_uncurry_stableLikeJumpKernel hψ hκ_has
  have hJ_nn : ∀ q, 0 ≤ J q := fun q ↦ stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
  -- Step 1: Compact off-diagonal lintegral bound for fixed R > 0, δ > 0, and ε_w > 0.
  have hstep_eps : ∀ (R δ εw : ℝ), 0 < R → 0 < δ → 0 < εw →
      let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        {q | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R ∧ δ ≤ ‖q.1 - q.2‖}
      ∫⁻ q, A.indicator (fun q ↦
          ENNReal.ofReal ((max 0 (|w q.1 - w q.2| - 4 * εw)) ^ 2 * J q)) q
          ∂(volume.prod volume) ≤ ENNReal.ofReal (2 * P.form (hw_L2.toLp w)) := by
    intro R δ εw hR hδ hεw A
    let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (Dd * (R + 3))
    have huc : UniformContinuousOn w K :=
      (isCompact_closedBall 0 (Dd * (R + 3))).uniformContinuousOn_of_continuous hw_cont.continuousOn
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp huc εw hεw
    let h : ℝ := min 1 (min (r₀ / (2 * Dd)) (δ / (4 * Dd)))
    have hh_pos : 0 < h := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hh_le1 : h ≤ 1 := min_le_left _ _
    have hh_r0 : Dd * h < r₀ := by
      have h1 : h ≤ r₀ / (2 * Dd) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : Dd * h ≤ r₀ / 2 := by
        have := mul_le_mul_of_nonneg_left h1 hDd_pos.le
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hDd_pos.ne'] using this
      linarith
    have hh_sep : 3 * Dd * h < δ := by
      have h1 : h ≤ δ / (4 * Dd) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : 4 * Dd * h ≤ δ := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * Dd)
        rwa [mul_div_cancel₀ _ (by positivity : 4 * Dd ≠ 0)] at this
      linarith [mul_pos hDd_pos hh_pos]
    let M : ℕ := Nat.ceil (R / h)
    have hRM : R ≤ h * (M : ℝ) := by
      have hceil : R / h ≤ (M : ℝ) := Nat.le_ceil (R / h)
      rwa [div_le_iff₀ hh_pos, mul_comm] at hceil
    have hM_ub : h * (M : ℝ) ≤ R + h := by
      have hlt : (M : ℝ) < R / h + 1 := Nat.ceil_lt_add_one (by positivity)
      have := mul_lt_mul_of_pos_left hlt hh_pos
      rw [mul_add, mul_div_cancel₀ _ hh_pos.ne', mul_one] at this
      exact this.le
    let F : Finset (Fin d → ℤ) :=
      Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1))
    let S : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
      (F ×ˢ F).filter (fun p ↦ ∃ j : Fin d, (2 : ℤ) ≤ |p.1 j - p.2 j|)
    let a : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦
      (max 0 (|w (gridCenter h p.1) - w (gridCenter h p.2)| - 2 * εw)) ^ 2
    have ha_nn : ∀ p, 0 ≤ a p := fun _ ↦ sq_nonneg _
    have hcenter_mem : ∀ m ∈ F, gridCenter h m ∈ K := by
      intro m hm
      rw [Metric.mem_closedBall, dist_zero_right]
      have hm_coord : ∀ j : Fin d, |(gridCenter h m) j| ≤ R + 2 := by
        intro j
        have hj := (Fintype.mem_piFinset.mp hm) j
        simp only [Finset.mem_Icc] at hj
        have hmj_abs : |(m j : ℝ)| ≤ (M : ℝ) + 1 := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
        simp only [gridCenter, WithLp.ofLp_toLp, abs_mul, abs_of_pos hh_pos]
        have h1 : h * |(m j : ℝ)| ≤ h * ((M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hmj_abs hh_pos.le
        linarith
      exact (norm_le_dim_add_one_mul_of_coord_le (by linarith) hm_coord).trans
        (mul_le_mul_of_nonneg_left (by linarith) hDd_pos.le)
    have hosc : ∀ m ∈ F, ∀ x : EuclideanSpace ℝ (Fin d),
        gridTent h m x ≠ 0 → |w x - w (gridCenter h m)| < εw := by
      intro m hm x hx
      have hdist : dist x (gridCenter h m) < r₀ := by
        rw [dist_eq_norm]
        exact (norm_sub_gridCenter_le_of_gridTent_ne_zero hh_pos hx).trans_lt hh_r0
      have hx_mem : x ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hcm := Metric.mem_closedBall.mp (hcenter_mem m hm)
        rw [dist_zero_right] at hcm
        have htri := norm_sub_gridCenter_le_of_gridTent_ne_zero hh_pos hx
        have hadd := norm_add_le (x - gridCenter h m) (gridCenter h m)
        rw [sub_add_cancel] at hadd
        have hcm2 : ‖gridCenter h m‖ ≤ Dd * (R + 2) := by
          refine norm_le_dim_add_one_mul_of_coord_le (by linarith) fun j ↦ ?_
          have hj := (Fintype.mem_piFinset.mp hm) j
          simp only [Finset.mem_Icc] at hj
          have hmj_abs : |(m j : ℝ)| ≤ (M : ℝ) + 1 := by
            rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
          simp only [gridCenter, WithLp.ofLp_toLp, abs_mul, abs_of_pos hh_pos]
          have h1 := mul_le_mul_of_nonneg_left hmj_abs hh_pos.le
          linarith
        nlinarith
      simpa only [Real.dist_eq] using hr₀ x hx_mem (gridCenter h m) (hcenter_mem m hm) hdist
    have ha_le : ∀ p ∈ S, ∀ x y : EuclideanSpace ℝ (Fin d),
        gridTent h p.1 x ≠ 0 → gridTent h p.2 y ≠ 0 → a p ≤ (w x - w y) ^ 2 := by
      intro p hpS x y hx hy
      have hpF := (Finset.mem_filter.mp hpS).1
      rw [Finset.mem_product] at hpF
      have hox := hosc p.1 hpF.1 x hx
      have hoy := hosc p.2 hpF.2 y hy
      have htri : |w (gridCenter h p.1) - w (gridCenter h p.2)| - 2 * εw ≤ |w x - w y| := by
        have h1 : w (gridCenter h p.1) - w (gridCenter h p.2) =
            (w (gridCenter h p.1) - w x) + (w x - w y) + (w y - w (gridCenter h p.2)) := by ring
        rw [h1]
        have h2 := abs_add_le ((w (gridCenter h p.1) - w x) + (w x - w y))
          (w y - w (gridCenter h p.2))
        have h3 := abs_add_le (w (gridCenter h p.1) - w x) (w x - w y)
        rw [abs_sub_comm (w (gridCenter h p.1)) (w x)] at h3
        linarith
      have hmax : max 0 (|w (gridCenter h p.1) - w (gridCenter h p.2)| - 2 * εw) ≤ |w x - w y| :=
        max_le (abs_nonneg _) htri
      have hsq := pow_le_pow_left₀ (le_max_left _ _) hmax 2
      rwa [sq_abs] at hsq
    have ha_ge : ∀ p ∈ S, ∀ x y : EuclideanSpace ℝ (Fin d),
        gridTent h p.1 x ≠ 0 → gridTent h p.2 y ≠ 0 →
        (max 0 (|w x - w y| - 4 * εw)) ^ 2 ≤ a p := by
      intro p hpS x y hx hy
      have hpF := (Finset.mem_filter.mp hpS).1
      rw [Finset.mem_product] at hpF
      have hox := hosc p.1 hpF.1 x hx
      have hoy := hosc p.2 hpF.2 y hy
      have htri : |w x - w y| - 4 * εw ≤
          |w (gridCenter h p.1) - w (gridCenter h p.2)| - 2 * εw := by
        have h1 : w x - w y =
            (w x - w (gridCenter h p.1)) + (w (gridCenter h p.1) - w (gridCenter h p.2)) +
              (w (gridCenter h p.2) - w y) := by ring
        rw [h1]
        have h2 := abs_add_le ((w x - w (gridCenter h p.1)) +
          (w (gridCenter h p.1) - w (gridCenter h p.2))) (w (gridCenter h p.2) - w y)
        have h3 := abs_add_le (w x - w (gridCenter h p.1))
          (w (gridCenter h p.1) - w (gridCenter h p.2))
        rw [abs_sub_comm (w (gridCenter h p.2)) (w y)] at h2
        linarith
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 htri) 2
    have hsum_J_int : ∀ mn ∈ S,
        Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q) (volume.prod volume) ∧
        Tendsto (fun t : ℝ ↦ t⁻¹ *
            ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2 ∂(volume.prod volume))
          (nhdsWithin 0 (Ioi 0))
          (nhds (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q ∂(volume.prod volume))) := by
      intro mn hmnS
      exact tendsto_inv_mul_integral_disjoint_lipschitz hsys
        (hasCompactSupport_gridTent hh_pos mn.1) (hasCompactSupport_gridTent hh_pos mn.2)
        (lipschitzWith_gridTent hh_pos mn.1) (lipschitzWith_gridTent hh_pos mn.2)
        (gridTent_nonneg h mn.1) (gridTent_nonneg h mn.2)
        (gridTent_mul_eq_zero_of_far (Finset.mem_filter.mp hmnS).2)
    have hfin_lim : Tendsto (fun t : ℝ ↦ ∑ mn ∈ S, a mn * (t⁻¹ *
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2 ∂(volume.prod volume)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (∑ mn ∈ S, a mn *
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q ∂(volume.prod volume))) :=
      tendsto_finsetSum S fun mn hmnS ↦ ((hsum_J_int mn hmnS).2).const_mul (a mn)
    have hfin_ub : ∀ t > 0, ∑ mn ∈ S, a mn * (t⁻¹ *
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2 ∂(volume.prod volume)) ≤
        2 * P.form (hw_L2.toLp w) := by
      intro t ht
      have hterm_int : ∀ mn ∈ S,
          Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            a mn * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2))
            (volume.prod volume) := fun mn _ ↦
        (integrable_mul_kernel_of_memLp hp ht
          ((lipschitzWith_gridTent hh_pos mn.1).continuous.memLp_of_hasCompactSupport
            (hasCompactSupport_gridTent hh_pos mn.1))
          ((lipschitzWith_gridTent hh_pos mn.2).continuous.memLp_of_hasCompactSupport
            (hasCompactSupport_gridTent hh_pos mn.2))).const_mul (a mn)
      have hrew : ∑ mn ∈ S, a mn * (t⁻¹ *
            ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2 ∂(volume.prod volume)) =
          t⁻¹ * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (∑ mn ∈ S, a mn * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2))
              ∂(volume.prod volume) := by
        rw [integral_finsetSum S hterm_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mn _ ↦ ?_
        rw [integral_const_mul]; ring
      rw [hrew]
      have hw_sq_int := integrable_sq_sub_mul_kernel hp ht hw_L2
      have hpt_le : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∑ mn ∈ S, a mn * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2) ≤
            (w q.1 - w q.2) ^ 2 * p t q.1 q.2 := by
        intro q
        have hstep1 :
            ∑ mn ∈ S, a mn * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2) ≤
            ∑ mn ∈ S, (w q.1 - w q.2) ^ 2 *
              (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2) := by
          refine Finset.sum_le_sum fun mn hmnS ↦ ?_
          by_cases h1 : gridTent h mn.1 q.1 = 0
          · simp [h1]
          · by_cases h2 : gridTent h mn.2 q.2 = 0
            · simp [h2]
            · exact mul_le_mul_of_nonneg_right (ha_le mn hmnS q.1 q.2 h1 h2)
                (mul_nonneg (mul_nonneg (gridTent_nonneg h mn.1 q.1) (gridTent_nonneg h mn.2 q.2))
                  (hp.nonneg ht q.1 q.2))
        refine hstep1.trans ?_
        have hsub : ∑ mn ∈ S, (w q.1 - w q.2) ^ 2 *
              (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2) ≤
            ∑ mn ∈ F ×ˢ F, (w q.1 - w q.2) ^ 2 *
              (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun mn _ _ ↦
            mul_nonneg (sq_nonneg _)
              (mul_nonneg (mul_nonneg (gridTent_nonneg h mn.1 q.1) (gridTent_nonneg h mn.2 q.2))
                (hp.nonneg ht q.1 q.2))
        refine hsub.trans ?_
        have hfact : ∑ mn ∈ F ×ˢ F, (w q.1 - w q.2) ^ 2 *
              (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * p t q.1 q.2) =
            (w q.1 - w q.2) ^ 2 * p t q.1 q.2 *
              ((∑ m ∈ F, gridTent h m q.1) * (∑ n ∈ F, gridTent h n q.2)) := by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hfact]
        have hprod1 : (∑ m ∈ F, gridTent h m q.1) * (∑ n ∈ F, gridTent h n q.2) ≤ 1 := by
          have h1 := sum_gridTent_le_one h M q.1
          have h2 := sum_gridTent_le_one h M q.2
          have h1_nn : 0 ≤ ∑ m ∈ F, gridTent h m q.1 :=
            Finset.sum_nonneg fun _ _ ↦ gridTent_nonneg h _ _
          have h2_nn : 0 ≤ ∑ n ∈ F, gridTent h n q.2 :=
            Finset.sum_nonneg fun _ _ ↦ gridTent_nonneg h _ _
          nlinarith
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hp.nonneg ht q.1 q.2)) hprod1
      have hmono := integral_mono (integrable_finsetSum S hterm_int) hw_sq_int hpt_le
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr ht.le)
      have hfq := formQuotient_eq_half_integral_sq_mul_kernel hsys ht hw_L2
      have hfq_le : P.formQuotient t (hw_L2.toLp w) ≤ P.form (hw_L2.toLp w) :=
        P.formQuotient_le_form hw_dom ht
      linarith
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hlim_le : ∑ mn ∈ S, a mn *
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q ∂(volume.prod volume) ≤
        2 * P.form (hw_L2.toLp w) :=
      le_of_tendsto hfin_lim (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hfin_ub t ht)
    let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      ∑ mn ∈ S, a mn * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q)
    have hG_int : Integrable G (volume.prod volume) :=
      integrable_finsetSum S fun mn hmnS ↦ ((hsum_J_int mn hmnS).1).const_mul (a mn)
    have hG_nn : ∀ q, 0 ≤ G q := fun q ↦
      Finset.sum_nonneg fun mn _ ↦
        mul_nonneg (ha_nn mn)
          (mul_nonneg (mul_nonneg (gridTent_nonneg h mn.1 q.1) (gridTent_nonneg h mn.2 q.2))
            (hJ_nn q))
    have hG_eq : ∫ q, G q ∂(volume.prod volume) =
        ∑ mn ∈ S, a mn *
          ∫ q, gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q ∂(volume.prod volume) := by
      rw [integral_finsetSum S (fun mn hmnS ↦ ((hsum_J_int mn hmnS).1).const_mul (a mn))]
      exact Finset.sum_congr rfl fun mn _ ↦ integral_const_mul _ _
    have hpt_G : ∀ q, A.indicator (fun q ↦
        ENNReal.ofReal ((max 0 (|w q.1 - w q.2| - 4 * εw)) ^ 2 * J q)) q ≤
        ENNReal.ofReal (G q) := by
      intro q
      by_cases hqA : q ∈ A
      · simp only [Set.indicator_of_mem hqA]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum1 : ∑ m ∈ F, gridTent h m q.1 = 1 :=
          sum_gridTent_eq_one hh_pos (hqA.1.trans hRM)
        have hsum2 : ∑ n ∈ F, gridTent h n q.2 = 1 :=
          sum_gridTent_eq_one hh_pos (hqA.2.1.trans hRM)
        let c : ℝ := (max 0 (|w q.1 - w q.2| - 4 * εw)) ^ 2
        have hdecomp : c * J q =
            ∑ mn ∈ F ×ˢ F, c * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q) := by
          have hfact : ∑ mn ∈ F ×ˢ F, c * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q) =
              c * J q * ((∑ m ∈ F, gridTent h m q.1) * (∑ n ∈ F, gridTent h n q.2)) := by
            rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
          rw [hfact, hsum1, hsum2, mul_one, mul_one]
        have hS_eq : ∑ mn ∈ F ×ˢ F, c * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q) =
            ∑ mn ∈ S, c * (gridTent h mn.1 q.1 * gridTent h mn.2 q.2 * J q) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          intro mn hmnF hmnnotS
          by_cases h1 : gridTent h mn.1 q.1 = 0
          · simp [h1]
          · by_cases h2 : gridTent h mn.2 q.2 = 0
            · simp [h2]
            · exfalso
              exact hmnnotS (Finset.mem_filter.mpr
                ⟨hmnF, exists_far_of_norm_sub_ge hh_pos hh_sep h1 h2 hqA.2.2⟩)
        rw [hdecomp, hS_eq]
        refine Finset.sum_le_sum fun mn hmnS ↦ ?_
        by_cases h1 : gridTent h mn.1 q.1 = 0
        · simp [h1]
        · by_cases h2 : gridTent h mn.2 q.2 = 0
          · simp [h2]
          · exact mul_le_mul_of_nonneg_right (ha_ge mn hmnS q.1 q.2 h1 h2)
              (mul_nonneg (mul_nonneg (gridTent_nonneg h mn.1 q.1) (gridTent_nonneg h mn.2 q.2))
                (hJ_nn q))
      · simp only [Set.indicator_of_notMem hqA, zero_le]
    calc ∫⁻ q, A.indicator (fun q ↦
            ENNReal.ofReal ((max 0 (|w q.1 - w q.2| - 4 * εw)) ^ 2 * J q)) q
            ∂(volume.prod volume)
        ≤ ∫⁻ q, ENNReal.ofReal (G q) ∂(volume.prod volume) := lintegral_mono hpt_G
      _ = ENNReal.ofReal (∫ q, G q ∂(volume.prod volume)) :=
          (ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nn)).symm
      _ ≤ ENNReal.ofReal (2 * P.form (hw_L2.toLp w)) :=
          ENNReal.ofReal_le_ofReal (hG_eq ▸ hlim_le)
  -- Step 2: Send ε_w = (k + 1)⁻¹ ↓ 0 by monotone convergence.
  have hstep_Rδ : ∀ (R δ : ℝ), 0 < R → 0 < δ →
      let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        {q | ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R ∧ δ ≤ ‖q.1 - q.2‖}
      ∫⁻ q, A.indicator (fun q ↦ ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q)) q
          ∂(volume.prod volume) ≤ ENNReal.ofReal (2 * P.form (hw_L2.toLp w)) := by
    intro R δ hR hδ A
    have hA_meas : MeasurableSet A :=
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
          (isClosed_le continuous_const
            (continuous_norm.comp (continuous_fst.sub continuous_snd))))).measurableSet
    let f : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun k ↦ A.indicator fun q ↦
        ENNReal.ofReal ((max 0 (|w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹)) ^ 2 * J q)
    have hf_meas : ∀ k, Measurable (f k) := fun k ↦
      (ENNReal.measurable_ofReal.comp
        ((((measurable_const.max
          ((((hw_cont.comp continuous_fst).sub (hw_cont.comp continuous_snd)).abs.sub
            continuous_const).measurable)).pow_const 2).mul hJ_meas))).indicator hA_meas
    have hf_mono : Monotone f := by
      intro k₁ k₂ hk q
      by_cases hq : q ∈ A
      · simp only [f, Set.indicator_of_mem hq]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hJ_nn q))
        have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (by linarith)) 2
      · simp only [f, Set.indicator_of_notMem hq, le_rfl]
    have hsup_eq : (fun q ↦ ⨆ k, f k q) =
        A.indicator (fun q ↦ ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q)) := by
      ext q
      by_cases hq : q ∈ A
      · simp only [f, Set.indicator_of_mem hq]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun k ↦
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hJ_nn q))
          have hinv_nn : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
          have h1 : max 0 (|w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹) ≤ |w q.1 - w q.2| :=
            max_le (abs_nonneg _) (by linarith)
          have h2 := pow_le_pow_left₀ (le_max_left _ _) h1 2
          rwa [sq_abs] at h2
        · have hlim : Tendsto (fun k : ℕ ↦
              ENNReal.ofReal ((max 0 (|w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹)) ^ 2 * J q))
              atTop (nhds (ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q))) := by
            have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have hinner : Tendsto (fun k : ℕ ↦ |w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹)
                atTop (nhds |w q.1 - w q.2|) := by
              simpa using tendsto_const_nhds.sub (hinv0.const_mul 4)
            have hmax : Tendsto (fun k : ℕ ↦ max 0 (|w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹))
                atTop (nhds |w q.1 - w q.2|) := by
              have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
              simpa only [max_eq_right (abs_nonneg (w q.1 - w q.2))] using h0.max hinner
            have hsq : Tendsto (fun k : ℕ ↦
                (max 0 (|w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹)) ^ 2 * J q)
                atTop (nhds ((w q.1 - w q.2) ^ 2 * J q)) := by
              simpa [sq_abs] using (hmax.pow 2).mul_const (J q)
            exact (ENNReal.continuous_ofReal.tendsto _).comp hsq
          exact le_of_tendsto' hlim fun k ↦ le_iSup (fun k : ℕ ↦
            ENNReal.ofReal ((max 0 (|w q.1 - w q.2| - 4 * ((k : ℝ) + 1)⁻¹)) ^ 2 * J q)) k
      · simp only [f, Set.indicator_of_notMem hq, iSup_const]
    rw [← hsup_eq, lintegral_iSup hf_meas hf_mono]
    exact iSup_le fun k ↦ hstep_eps R δ ((k : ℝ) + 1)⁻¹ hR hδ (by positivity)
  -- Step 3: Exhaust ℝ^d × ℝ^d \ Δ as R = n + 1 ↑ ∞ and δ = (n + 1)⁻¹ ↓ 0.
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun n ↦
    {q | ‖q.1‖ ≤ (n : ℝ) + 1 ∧ ‖q.2‖ ≤ (n : ℝ) + 1 ∧
      ((n : ℝ) + 1)⁻¹ ≤ ‖q.1 - q.2‖}
  let g : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun n ↦ (B n).indicator fun q ↦ ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
    have hB_meas : MeasurableSet (B n) :=
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
          (isClosed_le continuous_const
            (continuous_norm.comp (continuous_fst.sub continuous_snd))))).measurableSet
    exact (ENNReal.measurable_ofReal.comp
      ((((hw_cont.comp continuous_fst).sub (hw_cont.comp continuous_snd)).pow 2).measurable.mul
        hJ_meas)).indicator hB_meas
  have hg_mono : Monotone g := by
    intro n₁ n₂ hn q
    by_cases hq1 : q ∈ B n₁
    · have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hn 1
      have hinv : ((n₂ : ℝ) + 1)⁻¹ ≤ ((n₁ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hle
      have hq2 : q ∈ B n₂ :=
        ⟨hq1.1.trans hle, hq1.2.1.trans hle, hinv.trans hq1.2.2⟩
      simp only [g, Set.indicator_of_mem hq1, Set.indicator_of_mem hq2, le_rfl]
    · simp only [g, Set.indicator_of_notMem hq1, zero_le]
  have hsup_all : (fun q ↦ ⨆ n, g n q) =
      fun q ↦ ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q) := by
    ext q
    by_cases hdiag : q.1 = q.2
    · refine le_antisymm (iSup_le fun n ↦ ?_)
        (by simp only [hdiag, sub_self, sq, mul_zero, zero_mul, ENNReal.ofReal_zero, zero_le])
      by_cases hq : q ∈ B n
      · simp only [g, Set.indicator_of_mem hq, hdiag, sub_self, sq, mul_zero, zero_mul,
          ENNReal.ofReal_zero, le_rfl]
      · simp only [g, Set.indicator_of_notMem hq, zero_le]
    · have hpos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdiag)
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · by_cases hq : q ∈ B n
        · simp only [g, Set.indicator_of_mem hq, le_rfl]
        · simp only [g, Set.indicator_of_notMem hq, zero_le]
      · let N : ℕ := Nat.ceil (max (max ‖q.1‖ ‖q.2‖) ‖q.1 - q.2‖⁻¹)
        have hN1 : ‖q.1‖ ≤ (N : ℝ) + 1 :=
          (le_max_left _ _).trans ((le_max_left _ _).trans
            ((Nat.le_ceil _).trans (by linarith)))
        have hN2 : ‖q.2‖ ≤ (N : ℝ) + 1 :=
          (le_max_right _ _).trans ((le_max_left _ _).trans
            ((Nat.le_ceil _).trans (by linarith)))
        have hN3 : ((N : ℝ) + 1)⁻¹ ≤ ‖q.1 - q.2‖ := by
          have h1 : ‖q.1 - q.2‖⁻¹ ≤ (N : ℝ) + 1 :=
            (le_max_right _ _).trans ((Nat.le_ceil _).trans (by linarith))
          simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hpos) h1
        have hmemN : q ∈ B N := ⟨hN1, hN2, hN3⟩
        calc ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q)
            = g N q := by simp only [g, Set.indicator_of_mem hmemN]
          _ ≤ ⨆ n, g n q := le_iSup (fun n ↦ g n q) N
  have hlint_lt_top : ∫⁻ q, ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q)
      ∂(volume.prod volume) < ⊤ := by
    rw [← hsup_all, lintegral_iSup hg_meas hg_mono]
    refine lt_of_le_of_lt
      (iSup_le (a := ENNReal.ofReal (2 * P.form (hw_L2.toLp w))) fun n ↦ ?_)
      ENNReal.ofReal_lt_top
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact hstep_Rδ ((n : ℝ) + 1) ((n : ℝ) + 1)⁻¹ hn_pos (inv_pos.mpr hn_pos)
  refine ⟨hw_cont.measurable, ?_⟩
  rw [univ_prod_univ, integrableOn_univ]
  have hmeas_int : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (w q.1 - w q.2) ^ 2 * J q) :=
    (((hw_cont.comp continuous_fst).sub (hw_cont.comp continuous_snd)).pow 2).measurable.mul hJ_meas
  refine ⟨hmeas_int.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q))]
  exact hlint_lt_top

end ReverseDomainInclusion

/-! ### 2. Semigroup & Kernel Slice Regularity and Time Differentiation -/

section HeatEquationDerivatives

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Spatial continuity of $x \mapsto (P_t f)(x)$ on $\mathbb{R}^d$ for $t > 0$ and
$f \in L^2(\mathbb{R}^d)$. -/
theorem IsJumpHuntHeatKernel.continuous_jumpSemigroup
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    Continuous (jumpSemigroup p t f) := by
  refine continuousOn_univ.mp ?_
  rw [jumpSemigroup_eq_jumpSemigroupOn_univ]
  exact continuousOn_jumpSemigroupOn hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
    (by simpa only [hsys.killedFamily.pD_univ] using hsys.killedFamily.continuousOn isOpen_univ)
    ht hf

/-- Every positive-time semigroup slice $P_t f$ ($t > 0$, $f \in L^2(\mathbb{R}^d)$) belongs to
the nonlocal Euclidean Dirichlet domain $\mathcal{F}(\mathbb{R}^d)$. -/
theorem IsJumpHuntHeatKernel.mem_dirichletDomain_jumpSemigroup
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    jumpSemigroup p t f ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hcont := hsys.continuous_jumpSemigroup ht hf
  have hL2 := (memLp_two_jumpSemigroup_and_integral_sq_le hp ht.le hf).1
  have htoLp_eq : hL2.toLp (jumpSemigroup p t f) =
      (jumpContractionSemigroup hsys).op t (hf.toLp f) := by
    refine Lp.ext ?_
    exact (MemLp.coeFn_toLp hL2).trans (coeFn_jumpSemigroupLp_toLp hp ht.le hf).symm
  have hdom : hL2.toLp (jumpSemigroup p t f) ∈ (jumpContractionSemigroup hsys).formDomain := by
    rw [htoLp_eq]
    exact ((jumpContractionSemigroup hsys).hasDerivAt_inner_self (hf.toLp f) ht).1
  exact hsys.mem_dirichletDomain_of_continuous_mem_formDomain hcont hL2 hdom

/-- Every element $u \in \mathcal{D}(\mathcal{E}_P)$ of the semigroup form domain admits a
measurable representative $w \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ with
$w = u$ a.e. and $\mathcal{E}_P(u) = \frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(w, w)$. -/
theorem IsJumpHuntHeatKernel.exists_mem_dirichletDomain_of_mem_formDomain
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (jumpContractionSemigroup hsys).formDomain) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp w 2 volume ∧
      w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (w =ᵐ[volume] u) ∧
      (jumpContractionSemigroup hsys).form u =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  let P := jumpContractionSemigroup hsys
  let w : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hw_meas : Measurable w :=
    (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hw_ae : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] w :=
    (Lp.aestronglyMeasurable u).ae_eq_mk
  have hw_L2 : MemLp w 2 volume := (Lp.memLp u).ae_eq hw_ae
  have hw_toLp : hw_L2.toLp w = u :=
    Lp.ext ((MemLp.coeFn_toLp hw_L2).trans hw_ae.symm)
  -- Step 1: P.op s decreases the semigroup form for every s ≥ 0.
  have hform_op_le : ∀ {s : ℝ}, 0 ≤ s →
      P.op s u ∈ P.formDomain ∧ P.form (P.op s u) ≤ P.form u := by
    intro s hs
    have hq_le : ∀ {t : ℝ}, 0 < t → P.formQuotient t (P.op s u) ≤ P.form u := by
      intro t ht
      have hconv := P.convexOn_inner_self u
      have hx_nn : (0 : ℝ) ≤ 2 * s := by linarith
      have hxt_pos : (0 : ℝ) < 2 * s + t := by linarith
      let a : ℝ := t / (2 * s + t)
      let b : ℝ := (2 * s) / (2 * s + t)
      have ha : 0 ≤ a := div_nonneg ht.le hxt_pos.le
      have hb : 0 ≤ b := div_nonneg hx_nn hxt_pos.le
      have hab : a + b = 1 := by
        dsimp only [a, b]; rw [← add_div, add_comm t (2 * s), div_self hxt_pos.ne']
      have hba : b + a = 1 := by linarith
      have h1 := hconv.2 (mem_Ici.mpr hxt_pos.le) (mem_Ici.mpr le_rfl) ha hb hab
      have h2 := hconv.2 (mem_Ici.mpr hxt_pos.le) (mem_Ici.mpr le_rfl) hb ha hba
      simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2
      have hat : a * (2 * s + t) = t := div_mul_cancel₀ t hxt_pos.ne'
      have hbx : b * (2 * s + t) = 2 * s := div_mul_cancel₀ (2 * s) hxt_pos.ne'
      rw [hat] at h1
      rw [hbx] at h2
      have hdiff : ⟪u, P.op (2 * s) u⟫ - ⟪u, P.op (2 * s + t) u⟫ ≤
          ⟪u, u⟫ - ⟪u, P.op t u⟫ := by
        have hzero : P.op 0 u = u := P.op_zero_apply u
        rw [hzero] at h1 h2
        have hsum1 : a * ⟪u, P.op (2 * s + t) u⟫ + b * ⟪u, P.op (2 * s + t) u⟫ =
            ⟪u, P.op (2 * s + t) u⟫ := by rw [← add_mul, hab, one_mul]
        have hsum2 : b * ⟪u, u⟫ + a * ⟪u, u⟫ = ⟪u, u⟫ := by
          rw [← add_mul, hba, one_mul]
        linarith
      have hq_eq : P.formQuotient t (P.op s u) =
          t⁻¹ * (⟪u, P.op (2 * s) u⟫ - ⟪u, P.op (2 * s + t) u⟫) := by
        rw [SymmetricContractionSemigroup.formQuotient_def]
        have h1 : ⟪P.op s u, P.op s u⟫ = ⟪u, P.op (2 * s) u⟫ := by
          rw [P.symm hs, ← P.op_add_apply hs hs, ← two_mul]
        have h2 : ⟪P.op s u, P.op t (P.op s u)⟫ = ⟪u, P.op (2 * s + t) u⟫ := by
          rw [P.symm hs, ← P.op_add_apply ht.le hs,
            ← P.op_add_apply hs (add_nonneg ht.le hs),
            show s + (t + s) = 2 * s + t by ring]
        rw [inner_sub_right, h1, h2]
      rw [hq_eq]
      calc t⁻¹ * (⟪u, P.op (2 * s) u⟫ - ⟪u, P.op (2 * s + t) u⟫)
          ≤ t⁻¹ * (⟪u, u⟫ - ⟪u, P.op t u⟫) :=
            mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.le)
        _ = P.formQuotient t u := by
            rw [SymmetricContractionSemigroup.formQuotient_def, inner_sub_right]
        _ ≤ P.form u := P.formQuotient_le_form hu ht
    exact ⟨⟨P.form u, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hq_le ht⟩,
      csSup_le ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hq_le ht⟩
  -- Step 2: Select a sequence of small times with exponentially decaying L² error.
  have hlim_op : Tendsto (fun n : ℕ ↦ P.op ((n : ℝ) + 1)⁻¹ u) atTop (nhds u) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Ici 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ mem_Ici.mpr (by positivity))
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (P.tendsto_zero u).comp hinv
  have hex : ∀ k : ℕ,
      ∃ n : ℕ, ‖P.op ((n : ℝ) + 1)⁻¹ u - u‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_op ((1 / 2 : ℝ) ^ k) hpos
    exact ⟨N, by simpa only [dist_eq_norm] using hN N le_rfl⟩
  let φ : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  have hφ_err : ∀ k : ℕ, ‖P.op ((φ k : ℝ) + 1)⁻¹ u - u‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun k ↦ (Classical.choose_spec (hex k)).le
  let h : ℕ → ℝ := fun k ↦ ((φ k : ℝ) + 1)⁻¹
  have hh_pos : ∀ k, 0 < h k := fun k ↦ by positivity
  let v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ jumpSemigroup p (h k) w
  have hv_cont : ∀ k, Continuous (v k) := fun k ↦ hsys.continuous_jumpSemigroup (hh_pos k) hw_L2
  have hv_L2 : ∀ k, MemLp (v k) 2 volume :=
    fun k ↦ (memLp_two_jumpSemigroup_and_integral_sq_le hp (hh_pos k).le hw_L2).1
  have hv_dom : ∀ k, v k ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    fun k ↦ hsys.mem_dirichletDomain_jumpSemigroup (hh_pos k) hw_L2
  have hv_toLp : ∀ k, (hv_L2 k).toLp (v k) = P.op (h k) u := fun k ↦ by
    refine Lp.ext ?_
    rw [← hw_toLp]
    simp only [P, jumpContractionSemigroup_op, v]
    exact (MemLp.coeFn_toLp (hv_L2 k)).trans
      (coeFn_jumpSemigroupLp_toLp hp (hh_pos k).le hw_L2).symm
  -- Step 3: Borel–Cantelli gives a.e. pointwise convergence v k → w.
  have hv_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ v k x) atTop (nhds (w x)) := by
    have hint_k : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal ((v k x - w x) ^ 2) ∂volume ≤
          (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
      intro k
      have hdiff_L2 : MemLp (fun x ↦ v k x - w x) 2 volume := (hv_L2 k).sub hw_L2
      have hdiff_int : Integrable (fun x ↦ (v k x - w x) ^ 2) volume :=
        hdiff_L2.integrable_sq
      have htoLp_sub : hdiff_L2.toLp (fun x ↦ v k x - w x) = P.op (h k) u - u := by
        rw [← hv_toLp k, ← hw_toLp]
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp hdiff_L2,
          Lp.coeFn_sub ((hv_L2 k).toLp (v k)) (hw_L2.toLp w),
          MemLp.coeFn_toLp (hv_L2 k), MemLp.coeFn_toLp hw_L2] with x h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
      have hnorm_eq : ∫ x, (v k x - w x) ^ 2 = ‖P.op (h k) u - u‖ ^ 2 := by
        rw [← htoLp_sub, L2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hdiff_L2] with x hx
        rw [hx]
      rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _),
        hnorm_eq, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖P.op (h k) u - u‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hφ_err k) 2
      calc ‖P.op (h k) u - u‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := hsq
        _ = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have htsum_lt : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((v k x - w x) ^ 2) ∂volume < ⊤ := by
      have htsum_eq : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((v k x - w x) ^ 2) ∂volume =
          ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((v k x - w x) ^ 2) ∂volume :=
        lintegral_tsum (f := fun k x ↦ ENNReal.ofReal ((v k x - w x) ^ 2)) fun k ↦
          (ENNReal.measurable_ofReal.comp
            (((hv_cont k).measurable.sub hw_meas).pow_const 2)).aemeasurable
      rw [htsum_eq]
      calc ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((v k x - w x) ^ 2) ∂volume
          ≤ ∑' k : ℕ, (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := tsum_le_tsum hint_k
        _ = (1 - ENNReal.ofReal (1 / 4 : ℝ))⁻¹ := ENNReal.tsum_geometric _
        _ < ⊤ := by
            rw [ENNReal.inv_lt_top]
            exact tsub_pos_iff_lt.mpr (by
              rw [← ENNReal.ofReal_one]
              exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    have htsum_meas : Measurable (fun x ↦ ∑' k : ℕ, ENNReal.ofReal ((v k x - w x) ^ 2)) := by
      have hrepr : (fun x ↦ ∑' k : ℕ, ENNReal.ofReal ((v k x - w x) ^ 2)) =
          fun x ↦ ⨆ s : Finset ℕ, ∑ k ∈ s, ENNReal.ofReal ((v k x - w x) ^ 2) :=
        funext fun x ↦ tsum_eq_iSup_sum
      rw [hrepr]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦
        ENNReal.measurable_ofReal.comp (((hv_cont k).measurable.sub hw_meas).pow_const 2)
    have hae_fin := ae_lt_top htsum_meas htsum_lt.ne
    filter_upwards [hae_fin] with x hx
    have hsum_real : Summable (fun k ↦ (v k x - w x) ^ 2) :=
      (ENNReal.summable_toReal hx.ne).congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    have hsq0 : Tendsto (fun k ↦ (v k x - w x) ^ 2) atTop (nhds 0) :=
      hsum_real.tendsto_atTop_zero
    have habs0 : Tendsto (fun k ↦ |v k x - w x|) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Metric.tendsto_atTop] at habs0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := habs0 ε hε
    exact ⟨N, fun k hk ↦ by simpa only [Real.dist_eq, sub_zero, abs_abs] using hN k hk⟩
  -- Step 4: Fatou on ℝ^d × ℝ^d gives w ∈ nonlocalEuclideanDirichletDomain.
  let J : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ stableLikeJumpKernel β α ψ κ q.1 q.2
  have hJ_meas : Measurable J := measurable_uncurry_stableLikeJumpKernel hψ hκ_has
  have hJ_nn : ∀ q, 0 ≤ J q := fun q ↦ stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2
  have hprod_ae : ∀ᵐ q ∂(volume.prod volume),
      Tendsto (fun k ↦ ENNReal.ofReal ((v k q.1 - v k q.2) ^ 2 * J q)) atTop
        (nhds (ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv_ae,
      Measure.quasiMeasurePreserving_snd.ae hv_ae] with q hq1 hq2
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((((hq1.sub hq2).pow 2).mul_const (J q)))
  have hlint_k : ∀ k : ℕ,
      ∫⁻ q, ENNReal.ofReal ((v k q.1 - v k q.2) ^ 2 * J q) ∂(volume.prod volume) ≤
        ENNReal.ofReal (2 * P.form u) := by
    intro k
    have hint_k : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v k q.1 - v k q.2) ^ 2 * J q) (volume.prod volume) := by
      have h1 := (hv_dom k).2
      rwa [univ_prod_univ, integrableOn_univ] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hE_eq : ∫ q, (v k q.1 - v k q.2) ^ 2 * J q ∂(volume.prod volume) =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k) := by
      have h1 := nonlocalEuclideanDirichletForm_self_eq_integral_prod (hv_dom k)
      rw [univ_prod_univ, setIntegral_univ] at h1
      exact h1.symm
    rw [hE_eq]
    have hform_k := (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain (hv_L2 k) (hv_dom k)).2
    rw [hv_toLp k] at hform_k
    linarith [(hform_op_le (hh_pos k).le).2]
  have hfatou : ∫⁻ q, ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q) ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * P.form u) := by
    have hcongr : ∫⁻ q, ENNReal.ofReal ((w q.1 - w q.2) ^ 2 * J q) ∂(volume.prod volume) =
        ∫⁻ q, liminf (fun k ↦ ENNReal.ofReal ((v k q.1 - v k q.2) ^ 2 * J q)) atTop
          ∂(volume.prod volume) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hprod_ae] with q hq
      exact hq.liminf_eq.symm
    have hmeas_k : ∀ k, Measurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal ((v k q.1 - v k q.2) ^ 2 * J q)) := fun k ↦
      ENNReal.measurable_ofReal.comp
        ((((hv_cont k).measurable.comp measurable_fst).sub
          ((hv_cont k).measurable.comp measurable_snd)).pow_const 2 |>.mul hJ_meas)
    rw [hcongr]
    calc ∫⁻ q, liminf (fun k ↦ ENNReal.ofReal ((v k q.1 - v k q.2) ^ 2 * J q)) atTop
            ∂(volume.prod volume)
        ≤ liminf (fun k ↦ ∫⁻ q, ENNReal.ofReal ((v k q.1 - v k q.2) ^ 2 * J q)
            ∂(volume.prod volume)) atTop :=
          lintegral_liminf_le' fun k ↦ (hmeas_k k).aemeasurable
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (2 * P.form u)) atTop :=
          liminf_le_liminf (Eventually.of_forall hlint_k)
      _ = ENNReal.ofReal (2 * P.form u) := liminf_const _
  have hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    refine ⟨hw_meas, ?_⟩
    rw [univ_prod_univ, integrableOn_univ]
    have hmeas_int : Measurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (w q.1 - w q.2) ^ 2 * J q) :=
      (((hw_meas.comp measurable_fst).sub (hw_meas.comp measurable_snd)).pow_const 2).mul hJ_meas
    refine ⟨hmeas_int.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q))]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨w, hw_L2, hw_dom, hw_ae.symm, ?_⟩
  rw [← hw_toLp]
  exact (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hw_L2 hw_dom).2

/-- Time derivative of the pairing $r \mapsto \int g(x) (P_r f)(x)\,dx$ at $s > 0$ for
$f \in L^2(\mathbb{R}^d)$ and $g \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$:
$\frac{d}{dr}\big|_{r = s} \int g(x) (P_r f)(x)\,dx =
-\frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(g, P_s f)$. -/
theorem IsJumpHuntHeatKernel.hasDerivAt_integral_mul_jumpSemigroup
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hg_dom : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ ∫ x, g x * jumpSemigroup p r f x)
      (-(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g (jumpSemigroup p s f))
      s := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let P := jumpContractionSemigroup hsys
  have hg_form : hg.toLp g ∈ P.formDomain :=
    (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hg hg_dom).1
  have hderiv := P.hasDerivAt_inner (hf.toLp f) hg_form hs
  have heq : (fun r : ℝ ↦ ∫ x, g x * jumpSemigroup p r f x) =ᶠ[nhds s]
      fun r : ℝ ↦ ⟪hg.toLp g, P.op r (hf.toLp f)⟫ := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    rw [L2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg, coeFn_jumpSemigroupLp_toLp hp hr.le hf] with x h1 h2
    simp only [P, jumpContractionSemigroup_op]
    rw [h1, h2]
  have hPs_L2 := (memLp_two_jumpSemigroup_and_integral_sq_le hp hs.le hf).1
  have hPs_dom := hsys.mem_dirichletDomain_jumpSemigroup hs hf
  have htoLp_eq : P.op s (hf.toLp f) = hPs_L2.toLp (jumpSemigroup p s f) := by
    refine Lp.ext ?_
    simp only [P, jumpContractionSemigroup_op]
    exact (coeFn_jumpSemigroupLp_toLp hp hs.le hf).trans (MemLp.coeFn_toLp hPs_L2).symm
  have hval : -P.bilinearForm (hg.toLp g) (P.op s (hf.toLp f)) =
      -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g
        (jumpSemigroup p s f) := by
    rw [htoLp_eq, hsys.bilinearForm_eq_of_mem_dirichletDomain hg hPs_L2 hg_dom hPs_dom]
    ring
  rw [← hval]
  exact hderiv.congr_of_eventuallyEq heq

/-- Energy dissipation identity for the whole-space semigroup at every $s > 0$ and
$f \in L^2(\mathbb{R}^d)$:
$\frac{d}{dr}\big|_{r = s} \int (P_r f(x))^2\,dx = -\mathcal{E}_{\mathbb{R}^d}(P_s f, P_s f)$. -/
theorem IsJumpHuntHeatKernel.hasDerivAt_integral_sq_jumpSemigroup
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ ∫ x, (jumpSemigroup p r f x) ^ 2)
      (-nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (jumpSemigroup p s f) (jumpSemigroup p s f)) s := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  let P := jumpContractionSemigroup hsys
  have hderiv_self := (P.hasDerivAt_inner_self (hf.toLp f) hs).2
  have hcomp : HasDerivAt (fun r : ℝ ↦ ⟪hf.toLp f, P.op (2 * r) (hf.toLp f)⟫)
      (-P.form (P.op s (hf.toLp f)) * 2) s := by
    simpa only [Function.comp_def, mul_one] using
      hderiv_self.comp s ((hasDerivAt_id s).const_mul (2 : ℝ))
  have heq : (fun r : ℝ ↦ ∫ x, (jumpSemigroup p r f x) ^ 2) =ᶠ[nhds s]
      fun r : ℝ ↦ ⟪hf.toLp f, P.op (2 * r) (hf.toLp f)⟫ := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have h1 : ⟪hf.toLp f, P.op (2 * r) (hf.toLp f)⟫ = ‖P.op r (hf.toLp f)‖ ^ 2 := by
      rw [two_mul, P.op_add_apply hr.le hr.le, ← P.symm hr.le, real_inner_self_eq_norm_sq]
    rw [h1, L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jumpSemigroupLp_toLp hp hr.le hf] with x hx
    simp only [P, jumpContractionSemigroup_op]
    rw [hx]
  have hPs_L2 := (memLp_two_jumpSemigroup_and_integral_sq_le hp hs.le hf).1
  have hPs_dom := hsys.mem_dirichletDomain_jumpSemigroup hs hf
  have htoLp_eq : P.op s (hf.toLp f) = hPs_L2.toLp (jumpSemigroup p s f) := by
    refine Lp.ext ?_
    simp only [P, jumpContractionSemigroup_op]
    exact (coeFn_jumpSemigroupLp_toLp hp hs.le hf).trans (MemLp.coeFn_toLp hPs_L2).symm
  have hval : -P.form (P.op s (hf.toLp f)) * 2 =
      -nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (jumpSemigroup p s f) (jumpSemigroup p s f) := by
    rw [htoLp_eq, (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hPs_L2 hPs_dom).2]
    ring
  rw [← hval]
  exact hcomp.congr_of_eventuallyEq heq

/-- Every heat-kernel spatial slice $y \mapsto p(t, x_0, y)$ ($t > 0$) belongs to
$L^2(\mathbb{R}^d)$ and to the nonlocal Euclidean Dirichlet domain $\mathcal{F}(\mathbb{R}^d)$. -/
theorem IsJumpHuntHeatKernel.mem_dirichletDomain_kernel_slice
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {t : ℝ} (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    MemLp (p t x₀) 2 volume ∧
      p t x₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hmem_t : MemLp (p t x₀) 2 volume := by
    simpa only [Measure.restrict_univ] using
      (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x₀).1
  have hmem_half : MemLp (p (t / 2) x₀) 2 volume := by
    simpa only [Measure.restrict_univ] using
      (memLp_two_slice_of_isSymmetricSubMarkovDensity hp (half_pos ht) x₀).1
  have hck : p t x₀ = jumpSemigroup p (t / 2) (p (t / 2) x₀) := by
    ext y
    rw [jumpSemigroup_of_pos (half_pos ht)]
    have h1 := hp.chapmanKolmogorov (half_pos ht) (half_pos ht) x₀ y
    rw [add_halves t, setIntegral_univ] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [hp.symm (half_pos ht) y z, hp.symm (half_pos ht) x₀ z, mul_comm]
  refine ⟨hmem_t, ?_⟩
  rw [hck]
  exact hsys.mem_dirichletDomain_jumpSemigroup (half_pos ht) hmem_half

/-- Time derivative of the kernel pairing $r \mapsto \int g(y) p(r, x_0, y)\,dy$ at $s > 0$ for
$g \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$:
$\frac{d}{dr}\big|_{r = s} \int g(y) p(r, x_0, y)\,dy =
-\frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(g, p_s(x_0, \cdot))$. -/
theorem IsJumpHuntHeatKernel.hasDerivAt_integral_mul_kernel_slice
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 volume)
    (hg_dom : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ ∫ y, g y * p r x₀ y)
      (-(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g (p s x₀)) s := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hs2 : 0 < s / 2 := half_pos hs
  have hf_L2 : MemLp (p (s / 2) x₀) 2 volume := by
    simpa only [Measure.restrict_univ] using
      (memLp_two_slice_of_isSymmetricSubMarkovDensity hp hs2 x₀).1
  have hck_r : ∀ {r : ℝ}, s / 2 < r →
      p r x₀ = jumpSemigroup p (r - s / 2) (p (s / 2) x₀) := by
    intro r hr
    have hr' : 0 < r - s / 2 := sub_pos.mpr hr
    ext y
    rw [jumpSemigroup_of_pos hr']
    have h1 := hp.chapmanKolmogorov hs2 hr' x₀ y
    rw [add_sub_cancel, setIntegral_univ] at h1
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [hp.symm hr' y z, mul_comm]
  have hbase := hsys.hasDerivAt_integral_mul_jumpSemigroup hf_L2 hg hg_dom hs2
  have hcomp : HasDerivAt
      (fun r : ℝ ↦ ∫ y, g y * jumpSemigroup p (r - s / 2) (p (s / 2) x₀) y)
      ((-(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g
        (jumpSemigroup p (s - s / 2) (p (s / 2) x₀))) * 1) s := by
    have hshift : HasDerivAt (fun r : ℝ ↦ r - s / 2) 1 s :=
      (hasDerivAt_id s).sub_const (s / 2)
    have hs_sub : s - s / 2 = s / 2 := by ring
    have hbase' : HasDerivAt
        (fun r : ℝ ↦ ∫ x, g x * jumpSemigroup p r (p (s / 2) x₀) x)
        (-(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ g
          (jumpSemigroup p (s - s / 2) (p (s / 2) x₀))) (s - s / 2) := by
      rwa [hs_sub]
    simpa only [Function.comp_def] using hbase'.comp s hshift
  have heq : (fun r : ℝ ↦ ∫ y, g y * p r x₀ y) =ᶠ[nhds s]
      fun r : ℝ ↦ ∫ y, g y * jumpSemigroup p (r - s / 2) (p (s / 2) x₀) y := by
    filter_upwards [Ioi_mem_nhds (show s / 2 < s by linarith)] with r hr
    rw [hck_r hr]
  have hck_s : jumpSemigroup p (s - s / 2) (p (s / 2) x₀) = p s x₀ :=
    (hck_r (by linarith)).symm
  rw [hck_s, mul_one] at hcomp
  exact hcomp.congr_of_eventuallyEq heq
end HeatEquationDerivatives
end PaperLib.ProbabilityTheory
