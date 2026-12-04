module

public import PaperLib.Analysis.FockSpace.ProductFock
public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral
public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multivariate Weyl Translations and Bargmann–Fock Representations of `CRHeisenberg n`

This module constructs the multivariate Weyl translation operators $T_{\alpha, w}$ on
`Complex.MultiBargmannFockSpace α n`, the Bargmann–Fock Hilbert spaces $\mathcal{H}_{|\lambda|}$
and orthonormal monomial bases $F_{\beta, |\lambda|}$, the irreducible strongly continuous unitary
Bargmann–Fock representations $\Pi_\lambda : \mathbb{H}^n \to \mathcal{U}(\mathcal{H}_{|\lambda|})$
for $\lambda \in \mathbb{R} \setminus \{0\}$, the reproducing kernel coherent states
$K_w(\zeta) = \exp(\alpha \langle w, \zeta \rangle_{\mathbb{C}})$, and the unitary dilation
operators $D_r : \mathcal{H}_{r^2|\lambda|} \xrightarrow{\sim} \mathcal{H}_{|\lambda|}$
intertwining $\Pi_{r^2\lambda}$ with $\Pi_\lambda$.

## Main declarations

- `PaperLib.CRHeisenberg.weylTranslation`, `PaperLib.CRHeisenberg.weylTranslation_apply`,
  `PaperLib.CRHeisenberg.weylTranslation_zero`, `PaperLib.CRHeisenberg.weylTranslation_comp`,
  `PaperLib.CRHeisenberg.norm_weylTranslation`, `PaperLib.CRHeisenberg.adjoint_weylTranslation`:
  unitary multivariate Weyl translation operators $T_{\alpha, w}$ and the Weyl cocycle law.
- `PaperLib.CRHeisenberg.bargmannSpace`, `PaperLib.CRHeisenberg.bargmannBasis`,
  `PaperLib.CRHeisenberg.bargmannKernel`,
  `PaperLib.CRHeisenberg.inner_bargmannKernel`:
  Bargmann–Fock space $\mathcal{H}_{|\lambda|}$, orthonormal monomial basis $F_{\beta, |\lambda|}$,
  and reproducing kernel $K_w(\zeta) = \exp(\alpha \langle w, \zeta \rangle_{\mathbb{C}})$.
- `PaperLib.CRHeisenberg.bargmannRep`, `PaperLib.CRHeisenberg.bargmannRep_apply`,
  `PaperLib.CRHeisenberg.bargmannRep_isStronglyContinuousUnitary`,
  `PaperLib.CRHeisenberg.bargmannRep_irreducible`:
  the Bargmann–Fock representation $\Pi_\lambda$ of `CRHeisenberg n`, its strong continuity and
  unitarity, and Schur's lemma irreducibility.
- `PaperLib.CRHeisenberg.bargmannDilate`, `PaperLib.CRHeisenberg.bargmannDilate_apply`,
  `PaperLib.CRHeisenberg.bargmannDilate_basis`, `PaperLib.CRHeisenberg.bargmannDilate_intertwine`:
  unitary dilation equivalence
  $D_r : \mathcal{H}_{r^2|\lambda|} \xrightarrow{\sim} \mathcal{H}_{|\lambda|}$
  mapping $F_{\beta, r^2|\lambda|}$ to $F_{\beta, |\lambda|}$ and intertwining $\Pi_{r^2\lambda}$
  with $\Pi_\lambda$.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.CRHeisenberg

/-! ### 1. Gaussian Translation Invariance and Multivariate Weyl Translations -/

section WeylTranslation

private lemma lintegral_gaussianPlanarMeasure_sub_mul_exp {α : ℝ} (hα : 0 < α) (w : ℂ)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ζ : ℂ, g (ζ - w) *
        ENNReal.ofReal (Real.exp (2 * α * (conj w * ζ).re - α * ‖w‖ ^ 2))
        ∂gaussianPlanarMeasure α) =
      ∫⁻ η : ℂ, g η ∂gaussianPlanarMeasure α := by
  rw [← setLIntegral_univ,
    ← setLIntegral_univ (μ := gaussianPlanarMeasure α) g,
    setLIntegral_gaussianPlanarMeasure α _ MeasurableSet.univ,
    setLIntegral_gaussianPlanarMeasure α g MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hfn : (fun ζ : ℂ ↦ gaussianPlanarDensity α ζ *
      (g (ζ - w) * ENNReal.ofReal (Real.exp (2 * α * (conj w * ζ).re - α * ‖w‖ ^ 2)))) =
      fun ζ : ℂ ↦ gaussianPlanarDensity α (ζ - w) * g (ζ - w) := by
    ext ζ
    rw [gaussianPlanarDensity_apply, gaussianPlanarDensity_apply]
    have hnorm : ‖ζ - w‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * (conj w * ζ).re + ‖w‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hexp_eq :
        ((α / Real.pi) * Real.exp (-α * ‖ζ‖ ^ 2)) *
          Real.exp (2 * α * (conj w * ζ).re - α * ‖w‖ ^ 2) =
        (α / Real.pi) * Real.exp (-α * ‖ζ - w‖ ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, hnorm]; congr 2; ring
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hexp_eq, mul_comm]
  rw [hfn]
  have he : MeasurePreserving (fun ζ : ℂ ↦ ζ - w) volume volume :=
    measurePreserving_sub_right volume w
  exact he.lintegral_comp (f := fun η : ℂ ↦ gaussianPlanarDensity α η * g η)
    ((measurable_gaussianPlanarDensity α).mul hg)

private lemma lintegral_gaussianPiMeasure_sub_mul_exp {α : ℝ} (hα : 0 < α) :
    ∀ {n : ℕ} (w : Fin n → ℂ) {g : (Fin n → ℂ) → ℝ≥0∞}, Measurable g →
      (∫⁻ ζ : Fin n → ℂ, g (ζ - w) *
          ENNReal.ofReal (Real.exp (2 * α * (∑ j : Fin n, (conj (w j) * ζ j).re) -
            α * ∑ j : Fin n, ‖w j‖ ^ 2))
          ∂gaussianPiMeasure α n) =
        ∫⁻ η : Fin n → ℂ, g η ∂gaussianPiMeasure α n
  | 0, w, g, _ => by
      have hw : w = 0 := Subsingleton.elim w 0
      subst hw
      rw [gaussianPiMeasure_def, Measure.pi_of_empty _ 0, lintegral_dirac, lintegral_dirac]
      simp
  | n + 1, w, g, hg => by
      have : Fact (0 < α) := ⟨hα⟩
      let e : ℂ × (Fin n → ℂ) ≃ᵐ (Fin (n + 1) → ℂ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm
      have hem : MeasurePreserving e
          ((gaussianPlanarMeasure α).prod (gaussianPiMeasure α n))
          (gaussianPiMeasure α (n + 1)) := by
        simpa only [gaussianPiMeasure_def] using
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianPlanarMeasure α) 0).symm
      let w₀ : ℂ := w 0
      let w' : Fin n → ℂ := fun j ↦ w j.succ
      let F : (Fin (n + 1) → ℂ) → ℝ≥0∞ := fun ζ ↦
        g (ζ - w) * ENNReal.ofReal (Real.exp (2 * α * (∑ j : Fin (n + 1), (conj (w j) * ζ j).re) -
          α * ∑ j : Fin (n + 1), ‖w j‖ ^ 2))
      have hF_meas : Measurable F := by
        refine (hg.comp (measurable_id.sub_const w)).mul (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp ?_))
        fun_prop
      rw [← hem.lintegral_comp hF_meas, ← hem.lintegral_comp hg]
      have hprod1 : (∫⁻ p : ℂ × (Fin n → ℂ), F (e p)
            ∂(gaussianPlanarMeasure α).prod (gaussianPiMeasure α n)) =
          ∫⁻ ζ' : Fin n → ℂ, ∫⁻ ζ₀ : ℂ, F (e (ζ₀, ζ'))
            ∂gaussianPlanarMeasure α ∂gaussianPiMeasure α n :=
        lintegral_prod_symm _ (hF_meas.comp e.measurable).aemeasurable
      have hprod2 : (∫⁻ p : ℂ × (Fin n → ℂ), g (e p)
            ∂(gaussianPlanarMeasure α).prod (gaussianPiMeasure α n)) =
          ∫⁻ ζ' : Fin n → ℂ, ∫⁻ ζ₀ : ℂ, g (e (ζ₀, ζ'))
            ∂gaussianPlanarMeasure α ∂gaussianPiMeasure α n :=
        lintegral_prod_symm _ (hg.comp e.measurable).aemeasurable
      rw [hprod1, hprod2]
      have hswap : ∀ ζ' : Fin n → ℂ,
          (∫⁻ ζ₀ : ℂ, F (e (ζ₀, ζ')) ∂gaussianPlanarMeasure α) =
            (∫⁻ η₀ : ℂ, g (e (η₀, ζ' - w')) ∂gaussianPlanarMeasure α) *
              ENNReal.ofReal (Real.exp (2 * α * (∑ j : Fin n, (conj (w' j) * ζ' j).re) -
                α * ∑ j : Fin n, ‖w' j‖ ^ 2)) := fun ζ' ↦ by
        let C' : ℝ≥0∞ :=
          ENNReal.ofReal (Real.exp (2 * α * (∑ j : Fin n, (conj (w' j) * ζ' j).re) -
            α * ∑ j : Fin n, ‖w' j‖ ^ 2))
        have hF_eq : ∀ ζ₀ : ℂ, F (e (ζ₀, ζ')) =
            (g (e (ζ₀ - w₀, ζ' - w')) *
              ENNReal.ofReal (Real.exp (2 * α * (conj w₀ * ζ₀).re - α * ‖w₀‖ ^ 2))) * C' :=
          fun ζ₀ ↦ by
            have he_sub : e (ζ₀, ζ') - w = e (ζ₀ - w₀, ζ' - w') := by
              ext j
              refine Fin.cases ?_ (fun i ↦ ?_) j <;>
                simp [e, w₀, w', MeasurableEquiv.piFinSuccAbove_symm_apply]
            have hsum_re : (∑ j : Fin (n + 1), (conj (w j) * e (ζ₀, ζ') j).re) =
                (conj w₀ * ζ₀).re + ∑ j : Fin n, (conj (w' j) * ζ' j).re := by
              rw [Fin.sum_univ_succ]; simp [e, w₀, w', MeasurableEquiv.piFinSuccAbove_symm_apply]
            have hsum_sq : (∑ j : Fin (n + 1), ‖w j‖ ^ 2) = ‖w₀‖ ^ 2 + ∑ j : Fin n, ‖w' j‖ ^ 2 :=
              Fin.sum_univ_succ _
            have hexp :
                Real.exp (2 * α * (∑ j : Fin (n + 1), (conj (w j) * e (ζ₀, ζ') j).re) -
                  α * ∑ j : Fin (n + 1), ‖w j‖ ^ 2) =
                Real.exp (2 * α * (conj w₀ * ζ₀).re - α * ‖w₀‖ ^ 2) *
                  Real.exp (2 * α * (∑ j : Fin n, (conj (w' j) * ζ' j).re) -
                    α * ∑ j : Fin n, ‖w' j‖ ^ 2) := by
              rw [← Real.exp_add, hsum_re, hsum_sq]; congr 1; ring
            dsimp only [F, C']
            rw [he_sub, hexp, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        simp_rw [hF_eq]
        have hg_cons : Measurable (fun η₀ : ℂ ↦ g (e (η₀, ζ' - w'))) :=
          (hg.comp e.measurable).comp (measurable_id.prodMk measurable_const)
        have hterm_meas : Measurable (fun ζ₀ : ℂ ↦ g (e (ζ₀ - w₀, ζ' - w')) *
            ENNReal.ofReal (Real.exp (2 * α * (conj w₀ * ζ₀).re - α * ‖w₀‖ ^ 2))) := by
          refine (hg_cons.comp (measurable_id.sub_const w₀)).mul
            (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_))
          fun_prop
        rw [lintegral_mul_const C' hterm_meas,
          lintegral_gaussianPlanarMeasure_sub_mul_exp hα w₀ hg_cons]
      simp_rw [hswap]
      let G : (Fin n → ℂ) → ℝ≥0∞ := fun η' ↦
        ∫⁻ η₀ : ℂ, g (e (η₀, η')) ∂gaussianPlanarMeasure α
      have hG_meas : Measurable G :=
        Measurable.lintegral_prod_left' (hg.comp e.measurable)
      exact lintegral_gaussianPiMeasure_sub_mul_exp hα w' hG_meas

private noncomputable def weylPhase {n : ℕ} (α : ℝ) (w ζ : Fin n → ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (w j) * ζ j) -
    ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ))

private lemma norm_weylPhase_sq {n : ℕ} (α : ℝ) (w ζ : Fin n → ℂ) :
    ‖weylPhase α w ζ‖ ^ 2 =
      Real.exp (2 * α * (∑ j : Fin n, (conj (w j) * ζ j).re) - α * ∑ j : Fin n, ‖w j‖ ^ 2) := by
  rw [weylPhase, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, Nat.cast_ofNat]
  ring

private lemma differentiable_weylPhase {n : ℕ} (α : ℝ) (w : Fin n → ℂ) :
    Differentiable ℂ (weylPhase α w) := by
  unfold weylPhase
  refine Differentiable.cexp ?_
  refine (Differentiable.const_mul ?_ _).sub (differentiable_const _)
  exact Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul _

private lemma weylTranslationFun_lintegral {α : ℝ} (hα : 0 < α) {n : ℕ} (w : Fin n → ℂ)
    (F : MultiBargmannFockSpace α n) :
    (∫⁻ ζ : Fin n → ℂ, ENNReal.ofReal (‖F (ζ - w) * weylPhase α w ζ‖ ^ 2)
        ∂gaussianPiMeasure α n) =
      ∫⁻ η : Fin n → ℂ, ENNReal.ofReal (‖F η‖ ^ 2) ∂gaussianPiMeasure α n := by
  have hfn : (fun ζ : Fin n → ℂ ↦ ENNReal.ofReal (‖F (ζ - w) * weylPhase α w ζ‖ ^ 2)) =
      fun ζ : Fin n → ℂ ↦ ENNReal.ofReal (‖F (ζ - w)‖ ^ 2) *
        ENNReal.ofReal (Real.exp (2 * α * (∑ j : Fin n, (conj (w j) * ζ j).re) -
          α * ∑ j : Fin n, ‖w j‖ ^ 2)) := by
    ext ζ
    rw [norm_mul, mul_pow, norm_weylPhase_sq, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hfn]
  have hg_meas : Measurable (fun η : Fin n → ℂ ↦ ENNReal.ofReal (‖F η‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((F.continuous.norm.pow 2).measurable)
  exact lintegral_gaussianPiMeasure_sub_mul_exp hα w hg_meas

private lemma weylTranslationFun_differentiable (α : ℝ) {n : ℕ} (w : Fin n → ℂ)
    (F : MultiBargmannFockSpace α n) :
    Differentiable ℂ (fun ζ : Fin n → ℂ ↦ F (ζ - w) * weylPhase α w ζ) :=
  (F.differentiable.comp (differentiable_id.sub_const w)).mul (differentiable_weylPhase α w)

private lemma weylTranslationFun_memLp {α : ℝ} (hα : 0 < α) {n : ℕ} (w : Fin n → ℂ)
    (F : MultiBargmannFockSpace α n) :
    MemLp (fun ζ : Fin n → ℂ ↦ F (ζ - w) * weylPhase α w ζ) 2 (gaussianPiMeasure α n) := by
  have hcont : Continuous (fun ζ : Fin n → ℂ ↦ F (ζ - w) * weylPhase α w ζ) :=
    (weylTranslationFun_differentiable α w F).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [weylTranslationFun_lintegral hα w F]
  have hF := F.integrable_norm_sq.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hF
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hF

/-- The multivariate Weyl translation operator `T_{α, w}` on `MultiBargmannFockSpace α n`
for `α > 0`. -/
def weylTranslation {α : ℝ} [hα : Fact (0 < α)] (n : ℕ) (w : Fin n → ℂ) :
    MultiBargmannFockSpace α n →L[ℂ] MultiBargmannFockSpace α n :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ MultiBargmannFockSpace.ofEntire
        (weylTranslationFun_differentiable α w F) (weylTranslationFun_memLp hα.out w F)
      map_add' := fun F G ↦ by
        ext ζ
        simp only [MultiBargmannFockSpace.ofEntire_apply, MultiBargmannFockSpace.add_apply]
        ring
      map_smul' := fun c F ↦ by
        ext ζ
        simp only [MultiBargmannFockSpace.ofEntire_apply, MultiBargmannFockSpace.smul_apply,
          RingHom.id_apply]
        ring }
    1
    fun F ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral]
      have hL := weylTranslationFun_lintegral hα.out w F
      have h1 : Integrable (fun ζ ↦ ‖F (ζ - w) * weylPhase α w ζ‖ ^ 2) (gaussianPiMeasure α n) :=
        (memLp_two_iff_integrable_sq_norm
          (weylTranslationFun_differentiable α w F).continuous.aestronglyMeasurable).mp
          (weylTranslationFun_memLp hα.out w F)
      change (∫ z : Fin n → ℂ, ‖(MultiBargmannFockSpace.ofEntire
          (weylTranslationFun_differentiable α w F) (weylTranslationFun_memLp hα.out w F)) z‖ ^ 2
          ∂gaussianPiMeasure α n) ≤ _
      simp_rw [MultiBargmannFockSpace.ofEntire_apply]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          h1.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          F.integrable_norm_sq.aestronglyMeasurable, hL]

@[simp, grind =]
theorem weylTranslation_apply {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} (w : Fin n → ℂ)
    (F : MultiBargmannFockSpace α n) (ζ : Fin n → ℂ) :
    weylTranslation n w F ζ =
      F (ζ - w) * Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (w j) * ζ j) -
        ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ)) := by
  unfold weylTranslation
  change (MultiBargmannFockSpace.ofEntire
    (weylTranslationFun_differentiable α w F) (weylTranslationFun_memLp hα.out w F)) ζ = _
  rw [MultiBargmannFockSpace.ofEntire_apply]
  rfl

@[simp]
theorem weylTranslation_zero {α : ℝ} [Fact (0 < α)] (n : ℕ) :
    weylTranslation (α := α) n 0 = ContinuousLinearMap.id ℂ (MultiBargmannFockSpace α n) := by
  ext F ζ
  simp

theorem weylTranslation_comp {α : ℝ} [Fact (0 < α)] {n : ℕ} (u v : Fin n → ℂ) :
    (weylTranslation (α := α) n u).comp (weylTranslation n v) =
      Complex.exp (I * (α : ℂ) * ((∑ j : Fin n, (conj (u j) * v j).im : ℝ) : ℂ)) •
        weylTranslation n (u + v) := by
  ext F ζ
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    MultiBargmannFockSpace.smul_apply, weylTranslation_apply]
  have hsub : ζ - u - v = ζ - (u + v) := sub_sub ζ u v
  rw [hsub]
  have harr :
      (F (ζ - (u + v)) * Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (v j) * (ζ - u) j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ)) =
      F (ζ - (u + v)) *
        (Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (v j) * (ζ - u) j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ))) := mul_assoc _ _ _
  have harr2 :
      Complex.exp (I * (α : ℂ) * ((∑ j : Fin n, (conj (u j) * v j).im : ℝ) : ℂ)) *
        (F (ζ - (u + v)) * Complex.exp ((α : ℂ) * (∑ j : Fin n, conj ((u + v) j) * ζ j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖(u + v) j‖ ^ 2 : ℝ) : ℂ))) =
      F (ζ - (u + v)) *
        (Complex.exp (I * (α : ℂ) * ((∑ j : Fin n, (conj (u j) * v j).im : ℝ) : ℂ)) *
        Complex.exp ((α : ℂ) * (∑ j : Fin n, conj ((u + v) j) * ζ j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖(u + v) j‖ ^ 2 : ℝ) : ℂ))) :=
    mul_left_comm _ _ _
  rw [harr, harr2, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have him_sum : ((∑ j : Fin n, (conj (u j) * v j).im : ℝ) : ℂ) =
      (1 / (2 * I)) * ∑ j : Fin n, (conj (u j) * v j - conj (v j) * u j) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : conj (v j) * u j = conj (conj (u j) * v j) := by simp [mul_comm]
    rw [hconj, Complex.sub_conj]
    push_cast
    field_simp [Complex.I_ne_zero]
  have hnorm_sum : ((∑ j : Fin n, ‖(u + v) j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) + ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ) +
        ∑ j : Fin n, (conj (u j) * v j + conj (v j) * u j) := by
    have hpt : ∀ z w : ℂ, ((‖z + w‖ ^ 2 : ℝ) : ℂ) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) + (conj z * w + conj w * z) := fun z w ↦ by
      have hr : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z.re * w.re + z.im * w.im) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im]
        ring
      rw [hr]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
        ring
    simp only [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpt (u j) (v j)
  have hlin : (∑ j : Fin n, conj (v j) * (ζ - u) j) + (∑ j : Fin n, conj (u j) * ζ j) =
      (∑ j : Fin n, conj ((u + v) j) * ζ j) - ∑ j : Fin n, conj (v j) * u j := by
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mul_sub, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  have hrearr :
      ((α : ℂ) * (∑ j : Fin n, conj (v j) * (ζ - u) j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ)) +
        ((α : ℂ) * (∑ j : Fin n, conj (u j) * ζ j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ)) =
      (α : ℂ) * ((∑ j : Fin n, conj (v j) * (ζ - u) j) + (∑ j : Fin n, conj (u j) * ζ j)) -
        ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖v j‖ ^ 2 : ℝ) : ℂ) -
        ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖u j‖ ^ 2 : ℝ) : ℂ) := by ring
  rw [hrearr, hlin, hnorm_sum, him_sum]
  have hI : I * (α : ℂ) * ((1 / (2 * I)) *
      ∑ j : Fin n, (conj (u j) * v j - conj (v j) * u j)) =
      ((α / 2 : ℝ) : ℂ) * ∑ j : Fin n, (conj (u j) * v j - conj (v j) * u j) := by
    push_cast
    field_simp [Complex.I_ne_zero]
  rw [hI, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  push_cast
  ring

/-- Unitary isometry of `PaperLib.CRHeisenberg.weylTranslation`. -/
theorem norm_weylTranslation {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} (w : Fin n → ℂ)
    (F : MultiBargmannFockSpace α n) :
    ‖weylTranslation n w F‖ = ‖F‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral]
  have h1 : Integrable (fun ζ ↦ ‖weylTranslation n w F ζ‖ ^ 2) (gaussianPiMeasure α n) :=
    (weylTranslation n w F).integrable_norm_sq
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) h1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      F.integrable_norm_sq.aestronglyMeasurable]
  congr 1
  have hcongr : (∫⁻ ζ, ENNReal.ofReal (‖weylTranslation n w F ζ‖ ^ 2) ∂gaussianPiMeasure α n) =
      ∫⁻ ζ, ENNReal.ofReal (‖F (ζ - w) * weylPhase α w ζ‖ ^ 2) ∂gaussianPiMeasure α n :=
    lintegral_congr fun ζ ↦ by rw [weylTranslation_apply]; rfl
  rw [hcongr, weylTranslationFun_lintegral hα.out w F]

/-- Inner product invariance of `PaperLib.CRHeisenberg.weylTranslation`. -/
theorem inner_weylTranslation {α : ℝ} [Fact (0 < α)] {n : ℕ} (w : Fin n → ℂ)
    (F G : MultiBargmannFockSpace α n) :
    ⟪weylTranslation n w F, weylTranslation n w G⟫_ℂ = ⟪F, G⟫_ℂ := by
  let U : MultiBargmannFockSpace α n →ₗᵢ[ℂ] MultiBargmannFockSpace α n :=
    { toLinearMap := (weylTranslation n w).toLinearMap
      norm_map' := norm_weylTranslation w }
  exact U.inner_map_map F G

/-- Adjoint of `PaperLib.CRHeisenberg.weylTranslation`: `T_{α, w}^* = T_{α, -w}`. -/
theorem adjoint_weylTranslation {α : ℝ} [Fact (0 < α)] {n : ℕ} (w : Fin n → ℂ) :
    ContinuousLinearMap.adjoint (weylTranslation (α := α) n w) = weylTranslation n (-w) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  have hinv : weylTranslation (α := α) n (-w) (weylTranslation n w G) = G := by
    have hcomp := congrArg (fun T ↦ T G) (weylTranslation_comp (α := α) (-w) w)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_add_cancel,
      weylTranslation_zero, ContinuousLinearMap.id_apply, Pi.neg_apply, map_neg] at hcomp
    have hsum : (∑ j : Fin n, (-conj (w j) * w j).im) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Complex.conj_re, Complex.conj_im]; ring
    rw [hsum] at hcomp
    simpa using hcomp
  calc
    ⟪weylTranslation n (-w) F, G⟫_ℂ
      = ⟪weylTranslation n (-w) F, weylTranslation n (-w) (weylTranslation n w G)⟫_ℂ := by
          rw [hinv]
    _ = ⟪F, weylTranslation n w G⟫_ℂ := inner_weylTranslation (-w) F (weylTranslation n w G)

end WeylTranslation

/-! ### 2. Bargmann–Fock Spaces, Monomial Bases, and Irreducible Representations -/

section BargmannRep

/-- The Bargmann–Fock Hilbert space
$\mathcal{H}_{|\lambda|} = \mathcal{F}_{2|\lambda|}^2(\mathbb{C}^n)$. -/
abbrev bargmannSpace (lam : ℝ) (n : ℕ) : Type :=
  MultiBargmannFockSpace (2 * |lam|) n

private lemma gaussianPlanarMeasure_zero : gaussianPlanarMeasure 0 = 0 := by
  rw [gaussianPlanarMeasure_def]
  have hd : gaussianPlanarDensity 0 = 0 := by ext z; simp
  rw [hd, withDensity_zero]

private lemma gaussianPiMeasure_zero_succ (m : ℕ) : gaussianPiMeasure 0 (m + 1) = 0 := by
  have : SigmaFinite (gaussianPlanarMeasure 0) := by
    rw [gaussianPlanarMeasure_zero]; infer_instance
  rw [← Measure.measure_univ_eq_zero, gaussianPiMeasure_def, Measure.pi_univ]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1)))
    (by simp [gaussianPlanarMeasure_zero])

private lemma isClosed_multiBargmannFockSubmodule_zero (n : ℕ) :
    IsClosed (multiBargmannFockSubmodule 0 n : Set (Lp ℂ 2 (gaussianPiMeasure 0 n))) := by
  have htop : multiBargmannFockSubmodule 0 n = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rw [mem_multiBargmannFockSubmodule_iff]
    cases n with
    | zero =>
        refine ⟨fun _ ↦ (u : (Fin 0 → ℂ) → ℂ) 0, differentiable_const _, ?_⟩
        filter_upwards with z
        rw [Subsingleton.elim z 0]
    | succ m =>
        refine ⟨0, differentiable_const 0, ?_⟩
        have h0 : gaussianPiMeasure 0 (m + 1) = 0 := gaussianPiMeasure_zero_succ m
        have hae : ∀ᵐ z ∂gaussianPiMeasure 0 (m + 1), False := by rw [h0]; simp
        filter_upwards [hae] with z hz
        exact hz.elim
  rw [htop]
  exact isClosed_univ

/-- Unconditional `CompleteSpace` instance for `PaperLib.CRHeisenberg.bargmannSpace lam n`. -/
instance instCompleteSpaceBargmannSpace (lam : ℝ) (n : ℕ) :
    CompleteSpace (bargmannSpace lam n) := by
  by_cases hlam : lam = 0
  · subst hlam
    have h0 : 2 * |(0 : ℝ)| = 0 := by simp
    change CompleteSpace ↥(multiBargmannFockSubmodule (2 * |(0 : ℝ)|) n)
    rw [h0]
    exact (isClosed_multiBargmannFockSubmodule_zero n).completeSpace_coe
  · have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
    infer_instance

/-- The orthonormal monomial Hilbert basis $F_{\beta, |\lambda|} = e_\beta^{(2|\lambda|)}$ of
$\mathcal{H}_{|\lambda|}$ for $\lambda \neq 0$. -/
def bargmannBasis (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℂ (bargmannSpace lam n) :=
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  multiFockMonomialBasis (2 * |lam|) n

@[simp, grind =]
theorem bargmannBasis_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (β : Fin n → ℕ) (ζ : Fin n → ℂ) :
    bargmannBasis lam hlam n β ζ =
      ((Real.sqrt ((2 * |lam|) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) *
        ∏ j, ζ j ^ β j := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  simp [bargmannBasis]

private noncomputable def horizSignVec {n : ℕ} (lam : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    Fin n → ℂ :=
  if 0 < lam then fun j ↦ -conj (z j) else fun j ↦ z j

private lemma horizSignVec_add {n : ℕ} (lam : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    horizSignVec lam (u + v) = horizSignVec lam u + horizSignVec lam v := by
  ext j
  by_cases h : 0 < lam
  · simp only [horizSignVec, h, ↓reduceIte, PiLp.add_apply, Pi.add_apply, map_add]; ring
  · simp [horizSignVec, h]

private lemma horizSignVec_neg {n : ℕ} (lam : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    horizSignVec lam (-u) = -horizSignVec lam u := by
  ext j
  by_cases h : 0 < lam <;> simp [horizSignVec, h]

private lemma horizSignVec_im_inner {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (u v : EuclideanSpace ℂ (Fin n)) :
    2 * |lam| * (∑ j : Fin n, (conj (horizSignVec lam u j) * horizSignVec lam v j).im) =
      2 * lam * (inner ℂ v u).im := by
  rw [inner_im_eq_sum]
  by_cases hpos : 0 < lam
  · rw [abs_of_pos hpos]
    simp only [horizSignVec, hpos, ↓reduceIte, map_neg, Complex.conj_conj, neg_mul, mul_neg,
      neg_neg, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
    rw [abs_of_neg hneg]
    simp only [horizSignVec, hpos, ↓reduceIte, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have hsum : (∑ j : Fin n, ((u j).re * (v j).im + -(u j).im * (v j).re)) =
        -∑ j : Fin n, ((u j).im * (v j).re - (u j).re * (v j).im) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum]; ring

/-- The Bargmann–Fock representation
$\Pi_\lambda : \mathbb{H}^n \to \mathcal{B}(\mathcal{H}_{|\lambda|})$
(trivial for $\lambda = 0$). -/
def bargmannRep (lam : ℝ) (n : ℕ) :
    CRHeisenberg n →* (bargmannSpace lam n →L[ℂ] bargmannSpace lam n) :=
  if hlam : lam = 0 then 1
  else
    have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
    { toFun := fun p ↦ Complex.exp (I * (lam : ℂ) * (p.vert : ℂ)) •
        weylTranslation n (horizSignVec lam p.horiz)
      map_one' := by
        have hz : horizSignVec lam (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
          ext j; by_cases h : 0 < lam <;> simp [horizSignVec, h]
        simp only [one_vert, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, one_horiz,
          hz, weylTranslation_zero]
        rfl
      map_mul' := fun p q ↦ by
        change Complex.exp (I * (lam : ℂ) * ((p * q).vert : ℂ)) •
            weylTranslation n (horizSignVec lam (p * q).horiz) =
          (Complex.exp (I * (lam : ℂ) * (p.vert : ℂ)) •
              weylTranslation n (horizSignVec lam p.horiz)).comp
            (Complex.exp (I * (lam : ℂ) * (q.vert : ℂ)) •
              weylTranslation n (horizSignVec lam q.horiz))
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          weylTranslation_comp, smul_smul, mul_horiz, horizSignVec_add, mul_vert]
        congr 1
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have him :=
          congrArg (fun x : ℝ ↦ I * (x : ℂ)) (horizSignVec_im_inner hlam p.horiz q.horiz)
        set a : ℝ := |lam|
        push_cast at him ⊢
        linear_combination -him }

@[simp, grind =]
theorem bargmannRep_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (p : CRHeisenberg n)
    (F : bargmannSpace lam n) (ζ : Fin n → ℂ) :
    bargmannRep lam n p F ζ =
      Complex.exp (I * (lam : ℂ) * (p.vert : ℂ)) *
        (F (ζ - fun j ↦ if 0 < lam then -conj (p.horiz j) else p.horiz j) *
          Complex.exp (((2 * |lam| : ℝ) : ℂ) *
            (∑ j : Fin n, conj (if 0 < lam then -conj (p.horiz j) else p.horiz j) * ζ j) -
            ((|lam| : ℝ) : ℂ) * ((∑ j : Fin n, ‖p.horiz j‖ ^ 2 : ℝ) : ℂ))) := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  unfold bargmannRep
  simp only [hlam, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, smul_apply,
    MultiBargmannFockSpace.smul_apply, weylTranslation_apply]
  have hnorm : (∑ j : Fin n, ‖horizSignVec lam p.horiz j‖ ^ 2) = ∑ j : Fin n, ‖p.horiz j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 0 < lam <;> simp [horizSignVec, h]
  have heq_vec : horizSignVec lam p.horiz =
      fun j ↦ if 0 < lam then -conj (p.horiz j) else p.horiz j := by
    ext j; by_cases h : 0 < lam <;> simp [horizSignVec, h]
  rw [heq_vec] at hnorm ⊢
  rw [hnorm]
  set a : ℝ := |lam|
  have hdiv : ((2 * a / 2 : ℝ) : ℂ) = (a : ℂ) := by push_cast; ring
  rw [hdiv]

theorem bargmannRep_zero (n : ℕ) : bargmannRep 0 n = 1 := by
  unfold bargmannRep; simp

theorem bargmannRep_adjoint {lam : ℝ} (n : ℕ) (p : CRHeisenberg n) :
    ContinuousLinearMap.adjoint (bargmannRep lam n p) = bargmannRep lam n p⁻¹ := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [bargmannRep_zero, MonoidHom.one_apply]
    exact ContinuousLinearMap.adjoint_id
  · have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
    unfold bargmannRep
    simp only [hlam, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, inv_vert, inv_horiz,
      horizSignVec_neg, Complex.ofReal_neg, mul_neg]
    rw [map_smulₛₗ, adjoint_weylTranslation]
    congr 1
    simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf

theorem norm_bargmannRep_apply (lam : ℝ) (n : ℕ) (p : CRHeisenberg n)
    (F : bargmannSpace lam n) :
    ‖bargmannRep lam n p F‖ = ‖F‖ := by
  by_cases hlam : lam = 0
  · subst hlam; simp [bargmannRep_zero]
  · have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
    unfold bargmannRep
    simp only [hlam, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, smul_apply,
      norm_smul, norm_weylTranslation]
    have hnorm : ‖Complex.exp (I * (lam : ℂ) * (p.vert : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hnorm, one_mul]

private lemma integrable_pow_mul_exp_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) (k : ℕ)
    (c : ℝ) :
    Integrable (fun w : ℂ ↦ (‖w‖ + 1) ^ k * Real.exp (c * ‖w‖)) (gaussianPlanarMeasure α) := by
  have hbase : Integrable (fun w : ℂ ↦ ((k.factorial : ℝ) * Real.exp 1) * Real.exp ((1 + c) * ‖w‖))
      (gaussianPlanarMeasure α) := by
    have hhalf : (0 : ℝ) < α / 2 := half_pos hα
    have hg : Integrable
        (fun w : ℂ ↦ ((α / 2) / Real.pi) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) volume := by
      simpa using (integrable_gaussianPlanarMeasure_iff hhalf.le).mp
        (integrable_norm_pow_gaussianPlanarMeasure hhalf 0)
    rw [integrable_gaussianPlanarMeasure_iff hα.le]
    refine (hg.const_mul (((k.factorial : ℝ) * Real.exp 1) *
        (2 * Real.exp ((1 + c) ^ 2 / (2 * α))))).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hsq : (1 + c) * ‖w‖ ≤ (α / 2) * ‖w‖ ^ 2 + (1 + c) ^ 2 / (2 * α) := by
      have hnn : 0 ≤ (α * ‖w‖ - (1 + c)) ^ 2 := sq_nonneg _
      have hmul : 2 * α * ((1 + c) * ‖w‖) ≤
          2 * α * ((α / 2) * ‖w‖ ^ 2 + (1 + c) ^ 2 / (2 * α)) := by
        have h2α : 2 * α ≠ 0 := by positivity
        calc 2 * α * ((1 + c) * ‖w‖)
            ≤ 2 * α * ((1 + c) * ‖w‖) + (α * ‖w‖ - (1 + c)) ^ 2 := by linarith
          _ = α ^ 2 * ‖w‖ ^ 2 + (1 + c) ^ 2 := by ring
          _ = 2 * α * ((α / 2) * ‖w‖ ^ 2 + (1 + c) ^ 2 / (2 * α)) := by field_simp [h2α]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hexp_le : Real.exp (-α * ‖w‖ ^ 2) * Real.exp ((1 + c) * ‖w‖) ≤
        Real.exp ((1 + c) ^ 2 / (2 * α)) * Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (α / Real.pi) * Real.exp (-α * ‖w‖ ^ 2) *
          (((k.factorial : ℝ) * Real.exp 1) * Real.exp ((1 + c) * ‖w‖))
        = ((k.factorial : ℝ) * Real.exp 1) *
            ((α / Real.pi) * (Real.exp (-α * ‖w‖ ^ 2) * Real.exp ((1 + c) * ‖w‖))) := by ring
      _ ≤ ((k.factorial : ℝ) * Real.exp 1) *
            ((α / Real.pi) *
              (Real.exp ((1 + c) ^ 2 / (2 * α)) * Real.exp (-(α / 2) * ‖w‖ ^ 2))) := by
          gcongr
      _ = ((k.factorial : ℝ) * Real.exp 1) * (2 * Real.exp ((1 + c) ^ 2 / (2 * α))) *
            ((α / 2 / Real.pi) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) := by ring
  refine hbase.mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (‖w‖ + 1) ^ k / (k.factorial : ℝ) ≤ Real.exp (‖w‖ + 1) :=
    Real.pow_div_factorial_le_exp (‖w‖ + 1) (by positivity) k
  have hpow' : (‖w‖ + 1) ^ k ≤ (k.factorial : ℝ) * Real.exp 1 * Real.exp ‖w‖ := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc (‖w‖ + 1) ^ k ≤ Real.exp (‖w‖ + 1) * k.factorial := (div_le_iff₀ hfac).mp hpow
      _ = (k.factorial : ℝ) * Real.exp 1 * Real.exp ‖w‖ := by rw [Real.exp_add]; ring
  calc (‖w‖ + 1) ^ k * Real.exp (c * ‖w‖)
      ≤ ((k.factorial : ℝ) * Real.exp 1 * Real.exp ‖w‖) * Real.exp (c * ‖w‖) :=
        mul_le_mul_of_nonneg_right hpow' (by positivity)
    _ = ((k.factorial : ℝ) * Real.exp 1) * Real.exp ((1 + c) * ‖w‖) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma tendsto_weylTranslation_zero_monomial {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (β : Fin n → ℕ) :
    Tendsto (fun u : Fin n → ℂ ↦ weylTranslation n u (multiFockMonomial α n β))
      (𝓝 0) (𝓝 (multiFockMonomial α n β)) := by
  have hpos : 0 < α := hα.out
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun u : Fin n → ℂ ↦
      ‖weylTranslation n u (multiFockMonomial α n β) - multiFockMonomial α n β‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    let Cβ : ℝ := Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ))
    let bound : (Fin n → ℂ) → ℝ := fun ζ ↦
      2 * (Cβ ^ 2 * ∏ j : Fin n, (‖ζ j‖ + 1) ^ (2 * β j) * Real.exp (2 * ‖ζ j‖)) +
        2 * ‖multiFockMonomial α n β ζ‖ ^ 2
    have hbound_int : Integrable bound (gaussianPiMeasure α n) := by
      have hprod : Integrable (fun ζ : Fin n → ℂ ↦
          ∏ j : Fin n, (‖ζ j‖ + 1) ^ (2 * β j) * Real.exp (2 * ‖ζ j‖))
          (gaussianPiMeasure α n) := by
        rw [gaussianPiMeasure_def]
        exact Integrable.fintype_prod
          (f := fun j (w : ℂ) ↦ (‖w‖ + 1) ^ (2 * β j) * Real.exp (2 * ‖w‖))
          (fun j ↦ integrable_pow_mul_exp_gaussianPlanarMeasure hpos (2 * β j) 2)
      exact ((hprod.const_mul (Cβ ^ 2)).const_mul 2).add
        ((multiFockMonomial α n β).integrable_norm_sq.const_mul 2)
    have h_meas : ∀ u : Fin n → ℂ, AEStronglyMeasurable (fun ζ : Fin n → ℂ ↦
        ‖(weylTranslation n u (multiFockMonomial α n β) - multiFockMonomial α n β) ζ‖ ^ 2)
        (gaussianPiMeasure α n) := fun u ↦
      ((weylTranslation n u (multiFockMonomial α n β) -
        multiFockMonomial α n β).continuous.norm.pow 2).aestronglyMeasurable
    have h_le : ∀ᶠ u in 𝓝 (0 : Fin n → ℂ), ∀ᵐ ζ ∂gaussianPiMeasure α n,
        ‖‖(weylTranslation n u (multiFockMonomial α n β) - multiFockMonomial α n β) ζ‖ ^ 2‖ ≤
          bound ζ := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : Fin n → ℂ)
        (by positivity : 0 < min 1 (1 / α))] with u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hu1 : ‖u‖ ≤ 1 := hu.trans (min_le_left _ _)
      have hua : α * ‖u‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hu.trans (min_le_right _ _)) hpos.le).trans_eq
          (mul_one_div_cancel hpos.ne')
      refine ae_of_all _ fun ζ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), MultiBargmannFockSpace.sub_apply,
        weylTranslation_apply]
      have htri : ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ -
            multiFockMonomial α n β ζ‖ ^ 2 ≤
          2 * ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ‖ ^ 2 +
            2 * ‖multiFockMonomial α n β ζ‖ ^ 2 := by
        set x : ℝ := ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ‖
        set y : ℝ := ‖multiFockMonomial α n β ζ‖
        have h1 : ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ -
            multiFockMonomial α n β ζ‖ ≤ x + y := norm_sub_le _ _
        have h2 : ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ -
            multiFockMonomial α n β ζ‖ ^ 2 ≤ (x + y) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (x - y)]
      have hterm : ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ‖ ^ 2 ≤
          Cβ ^ 2 * ∏ j : Fin n, (‖ζ j‖ + 1) ^ (2 * β j) * Real.exp (2 * ‖ζ j‖) := by
        rw [norm_mul, mul_pow, norm_weylPhase_sq]
        have hm : ‖multiFockMonomial α n β (ζ - u)‖ ^ 2 ≤
            Cβ ^ 2 * ∏ j : Fin n, (‖ζ j‖ + 1) ^ (2 * β j) := by
          rw [multiFockMonomial_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Finset.prod_pow]
          gcongr with j _
          rw [norm_pow, ← pow_mul, mul_comm (β j) 2]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * β j)
          calc ‖(ζ - u) j‖ = ‖ζ j - u j‖ := rfl
            _ ≤ ‖ζ j‖ + ‖u j‖ := norm_sub_le _ _
            _ ≤ ‖ζ j‖ + 1 := by gcongr; exact (norm_le_pi_norm u j).trans hu1
        have hexp : Real.exp (2 * α * (∑ j : Fin n, (conj (u j) * ζ j).re) -
              α * ∑ j : Fin n, ‖u j‖ ^ 2) ≤
            ∏ j : Fin n, Real.exp (2 * ‖ζ j‖) := by
          rw [← Real.exp_sum, Real.exp_le_exp]
          have hsum_nn : 0 ≤ α * ∑ j : Fin n, ‖u j‖ ^ 2 :=
            mul_nonneg hpos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hsum_re : 2 * α * (∑ j : Fin n, (conj (u j) * ζ j).re) ≤
              ∑ j : Fin n, 2 * ‖ζ j‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hre : (conj (u j) * ζ j).re ≤ ‖u j‖ * ‖ζ j‖ :=
              (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
            calc 2 * α * (conj (u j) * ζ j).re
                ≤ 2 * α * (‖u j‖ * ‖ζ j‖) := mul_le_mul_of_nonneg_left hre (by positivity)
              _ = 2 * (α * ‖u j‖) * ‖ζ j‖ := by ring
              _ ≤ 2 * (α * ‖u‖) * ‖ζ j‖ := by
                  gcongr; exact norm_le_pi_norm u j
              _ ≤ 2 * 1 * ‖ζ j‖ := by gcongr
              _ = 2 * ‖ζ j‖ := by ring
          linarith
        calc ‖multiFockMonomial α n β (ζ - u)‖ ^ 2 *
              Real.exp (2 * α * (∑ j : Fin n, (conj (u j) * ζ j).re) - α * ∑ j : Fin n, ‖u j‖ ^ 2)
            ≤ (Cβ ^ 2 * ∏ j : Fin n, (‖ζ j‖ + 1) ^ (2 * β j)) *
                (∏ j : Fin n, Real.exp (2 * ‖ζ j‖)) :=
              mul_le_mul hm hexp (Real.exp_pos _).le (by positivity)
          _ = Cβ ^ 2 * ∏ j : Fin n, (‖ζ j‖ + 1) ^ (2 * β j) * Real.exp (2 * ‖ζ j‖) := by
              rw [mul_assoc, Finset.prod_mul_distrib]
      change ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ -
            multiFockMonomial α n β ζ‖ ^ 2 ≤ bound ζ
      dsimp only [bound]
      linarith [htri, hterm]
    have h_lim : ∀ᵐ ζ ∂gaussianPiMeasure α n, Tendsto (fun u : Fin n → ℂ ↦
        ‖(weylTranslation n u (multiFockMonomial α n β) - multiFockMonomial α n β) ζ‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
      refine ae_of_all _ fun ζ ↦ ?_
      have hcont : Continuous (fun u : Fin n → ℂ ↦
          ‖(weylTranslation n u (multiFockMonomial α n β) - multiFockMonomial α n β) ζ‖ ^ 2) := by
        have hfun : (fun u : Fin n → ℂ ↦
            ‖(weylTranslation n u (multiFockMonomial α n β) - multiFockMonomial α n β) ζ‖ ^ 2) =
            fun u ↦ ‖multiFockMonomial α n β (ζ - u) * weylPhase α u ζ -
              multiFockMonomial α n β ζ‖ ^ 2 := by
          ext u
          rw [MultiBargmannFockSpace.sub_apply, weylTranslation_apply]
          rfl
        rw [hfun]
        refine Continuous.pow (Continuous.norm ?_) 2
        refine ((multiFockMonomial α n β).continuous.comp (continuous_const.sub continuous_id)).mul
          ?_ |>.sub continuous_const
        unfold weylPhase
        fun_prop
      have h0 : ‖(weylTranslation n (0 : Fin n → ℂ) (multiFockMonomial α n β) -
          multiFockMonomial α n β) ζ‖ ^ 2 = 0 := by simp
      rw [← h0]
      exact hcont.tendsto 0
    have hlim := tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall h_meas) h_le hbound_int h_lim
    simpa [MultiBargmannFockSpace.norm_sq_eq_integral] using hlim
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma continuous_weylTranslation_apply {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (F : MultiBargmannFockSpace α n) :
    Continuous (fun w : Fin n → ℂ ↦ weylTranslation n w F) := by
  have hspan_cont : ∀ {H : MultiBargmannFockSpace α n},
      H ∈ Submodule.span ℂ (Set.range (multiFockMonomial α n)) →
      Tendsto (fun u : Fin n → ℂ ↦ weylTranslation n u H) (𝓝 0) (𝓝 H) := by
    intro H hH_mem
    induction hH_mem using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨β, rfl⟩
        exact tendsto_weylTranslation_zero_monomial β
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul] using hx.const_smul c
  have hzero : ∀ G : MultiBargmannFockSpace α n,
      Tendsto (fun u : Fin n → ℂ ↦ weylTranslation n u G) (𝓝 0) (𝓝 G) := by
    intro G
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmem : G ∈ closure (Submodule.span ℂ (Set.range (multiFockMonomial α n)) :
        Set (MultiBargmannFockSpace α n)) := by
      rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_multiFockMonomial]
      trivial
    obtain ⟨H, hH_mem, hGH⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
    have hH_cont := hspan_cont hH_mem
    filter_upwards [Metric.tendsto_nhds.mp hH_cont (ε / 3) (by positivity)] with u hu
    rw [dist_eq_norm] at hu hGH ⊢
    calc ‖weylTranslation n u G - G‖
        = ‖weylTranslation n u (G - H) + (weylTranslation n u H - H) + (H - G)‖ := by
            rw [map_sub]; abel_nf
      _ ≤ ‖weylTranslation n u (G - H) + (weylTranslation n u H - H)‖ + ‖H - G‖ :=
            norm_add_le _ _
      _ ≤ ‖weylTranslation n u (G - H)‖ + ‖weylTranslation n u H - H‖ + ‖H - G‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ = ‖G - H‖ + ‖weylTranslation n u H - H‖ + ‖H - G‖ := by rw [norm_weylTranslation]
      _ < ε / 3 + ε / 3 + ε / 3 := by
            rw [norm_sub_rev G H] at hGH ⊢
            linarith [hGH, hu]
      _ = ε := by ring
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let c : (Fin n → ℂ) → ℂ := fun w ↦
    Complex.exp (I * (α : ℂ) * ((∑ j : Fin n, (conj (-w₀ j) * w j).im : ℝ) : ℂ))
  have hc_cont : Continuous c := by
    dsimp [c]; fun_prop
  have hc_w0 : c w₀ = 1 := by
    dsimp [c]
    have hsum : (∑ j : Fin n, (conj (-w₀ j) * w₀ j).im) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Complex.conj_re, Complex.conj_im]; ring
    rw [hsum, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 : Tendsto (fun w : Fin n → ℂ ↦ ‖weylTranslation n (w - w₀) F - F‖) (𝓝 w₀) (𝓝 0) := by
    have hcont_sub : Continuous (fun w : Fin n → ℂ ↦ w - w₀) := continuous_id.sub continuous_const
    have ht : Tendsto (fun w : Fin n → ℂ ↦ w - w₀) (𝓝 w₀) (𝓝 0) := by
      simpa only [sub_self] using hcont_sub.tendsto w₀
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hzero F)).comp ht
  have h2 : Tendsto (fun w : Fin n → ℂ ↦ ‖c w - 1‖ * ‖F‖) (𝓝 w₀) (𝓝 0) := by
    have hsub : Tendsto (fun w : Fin n → ℂ ↦ ‖c w - 1‖ * ‖F‖) (𝓝 w₀) (𝓝 (‖c w₀ - 1‖ * ‖F‖)) :=
      ((hc_cont.sub continuous_const).norm.mul continuous_const).tendsto w₀
    simpa [hc_w0] using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun _ ↦ norm_nonneg _) fun w ↦ ?_
  have hcomp := congrArg (fun T ↦ T F) (weylTranslation_comp (α := α) (-w₀) w)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at hcomp
  have hneg_add : -w₀ + w = w - w₀ := neg_add_eq_sub w₀ w
  rw [hneg_add] at hcomp
  have hc_norm : ‖c w‖ = 1 := by
    dsimp [c]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have heq : weylTranslation n w F - weylTranslation n w₀ F =
      weylTranslation n w₀ (weylTranslation n (-w₀) (weylTranslation n w F) - F) := by
    have hinv : weylTranslation n w₀ (weylTranslation n (-w₀) (weylTranslation n w F)) =
        weylTranslation n w F := by
      have h1' := congrArg (fun T ↦ T (weylTranslation n w F))
        (weylTranslation_comp (α := α) w₀ (-w₀))
      simp only [ContinuousLinearMap.comp_apply, smul_apply, add_neg_cancel,
        weylTranslation_zero, ContinuousLinearMap.id_apply, Pi.neg_apply] at h1'
      have hsum : (∑ j : Fin n, (conj (w₀ j) * -w₀ j).im) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Complex.conj_re, Complex.conj_im]; ring
      rw [hsum] at h1'
      simpa using h1'
    rw [map_sub, hinv]
  have hdiff : weylTranslation n (-w₀) (weylTranslation n w F) - F =
      c w • (weylTranslation n (w - w₀) F - F) + (c w - 1) • F := by
    rw [hcomp]
    have hc_def : Complex.exp (I * (α : ℂ) * ((∑ j : Fin n, (conj ((-w₀) j) * w j).im : ℝ) : ℂ)) =
        c w := rfl
    rw [hc_def, smul_sub, sub_smul, one_smul]
    abel
  rw [heq, norm_weylTranslation, hdiff]
  calc ‖c w • (weylTranslation n (w - w₀) F - F) + (c w - 1) • F‖
      ≤ ‖c w • (weylTranslation n (w - w₀) F - F)‖ + ‖(c w - 1) • F‖ := norm_add_le _ _
    _ = ‖weylTranslation n (w - w₀) F - F‖ + ‖c w - 1‖ * ‖F‖ := by
        rw [norm_smul, norm_smul, hc_norm, one_mul]

theorem bargmannRep_isStronglyContinuousUnitary (lam : ℝ) (n : ℕ) :
    HomogeneousGroup.IsStronglyContinuousUnitary (bargmannRep lam n) := by
  refine ⟨bargmannRep_adjoint n, fun F ↦ ?_⟩
  by_cases hlam : lam = 0
  · subst hlam; simp [bargmannRep_zero, continuous_const]
  · have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
    have hfun : (fun p : CRHeisenberg n ↦ bargmannRep lam n p F) =
        fun p ↦ Complex.exp (I * (lam : ℂ) * (p.vert : ℂ)) •
          weylTranslation n (horizSignVec lam p.horiz) F := by
      ext p; unfold bargmannRep; simp [hlam]
    rw [hfun]
    refine Continuous.smul (f := fun p : CRHeisenberg n ↦
        Complex.exp (I * (lam : ℂ) * (p.vert : ℂ)))
      (g := fun p : CRHeisenberg n ↦ weylTranslation n (horizSignVec lam p.horiz) F) ?_ ?_
    · exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_vert (n := n))))
    · refine (continuous_weylTranslation_apply F).comp ?_
      refine continuous_pi fun j ↦ ?_
      by_cases h : 0 < lam <;> simp only [horizSignVec, h, ↓reduceIte]
      · exact (Complex.continuous_conj.comp ((continuous_apply j).comp
          (PiLp.continuous_ofLp 2 _ |>.comp (continuous_horiz (n := n))))).neg
      · exact (continuous_apply j).comp
          (PiLp.continuous_ofLp 2 _ |>.comp (continuous_horiz (n := n)))

end BargmannRep

/-! ### 3. Reproducing Kernel Coherent States and Irreducibility -/

section KernelAndIrreducibility

/-- Reproducing kernel coherent state
$K_w(\zeta) = \exp(\alpha \langle w, \zeta \rangle_{\mathbb{C}})$
in `MultiBargmannFockSpace α n` for `α > 0`. -/
def bargmannKernel (α : ℝ) [hα : Fact (0 < α)] {n : ℕ} (w : Fin n → ℂ) :
    MultiBargmannFockSpace α n :=
  ((Real.exp ((α / 2) * ∑ j : Fin n, ‖w j‖ ^ 2) : ℝ) : ℂ) •
    weylTranslation n w (multiFockMonomial α n 0)

@[simp, grind =]
theorem bargmannKernel_apply (α : ℝ) [Fact (0 < α)] {n : ℕ} (w ζ : Fin n → ℂ) :
    bargmannKernel α w ζ = Complex.exp ((α : ℂ) * ∑ j : Fin n, conj (w j) * ζ j) := by
  unfold bargmannKernel
  rw [MultiBargmannFockSpace.smul_apply, weylTranslation_apply, multiFockMonomial_apply]
  simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Reproducing kernel property `⟪bargmannKernel α w, F⟫_ℂ = F w`. -/
theorem inner_bargmannKernel {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} (w : Fin n → ℂ)
    (F : MultiBargmannFockSpace α n) :
    ⟪bargmannKernel α w, F⟫_ℂ = F w := by
  unfold bargmannKernel
  rw [inner_smul_left, Complex.conj_ofReal]
  have hadj : ContinuousLinearMap.adjoint (weylTranslation (α := α) n w) =
      weylTranslation n (-w) := adjoint_weylTranslation w
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have h0 := (weylTranslation n (-w) F).inner_multiFockMonomial_left (0 : Fin n → ℕ)
  simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_mul,
    Finset.sum_const_zero, pow_zero, mul_one, Real.sqrt_one, Complex.ofReal_one, div_one,
    holomorphicTaylorCoeff_zero] at h0
  rw [h0, weylTranslation_apply]
  simp only [Pi.zero_apply, sub_neg_eq_add, zero_add, mul_zero, Finset.sum_const_zero,
    zero_sub, Pi.neg_apply, norm_neg]
  rw [Complex.ofReal_exp, mul_left_comm _ (F w), ← Complex.exp_add]
  have hsum : (((α / 2) * ∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ) +
      -(((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    push_cast; ring
  rw [hsum, Complex.exp_zero, mul_one]

private lemma real_entire_const {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hre : ∀ z : ℂ, (φ z).im = 0) (z : ℂ) : φ z = φ 0 := by
  let ψ : ℂ → ℂ := fun w ↦ (φ w + I)⁻¹
  have hne : ∀ w : ℂ, φ w + I ≠ 0 := fun w h ↦ by
    have him := congrArg Complex.im h
    simp [hre w] at him
  have hψ_diff : Differentiable ℂ ψ := (hφ.add (differentiable_const I)).inv hne
  have hψ_bdd : ∀ w : ℂ, ‖ψ w‖ ≤ 1 := fun w ↦ by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have hsq : 1 ≤ ‖φ w + I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im, hre w,
        zero_add, mul_one]
      nlinarith [sq_nonneg (φ w).re]
    exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg _)
  have hconst := hψ_diff.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
    ⟨1, fun _ ⟨w, hw⟩ ↦ hw ▸ hψ_bdd w⟩) z 0
  have hinv := congrArg Inv.inv hconst
  simp only [ψ, inv_inv] at hinv
  exact add_right_cancel hinv

/-- Schur's lemma irreducibility of `PaperLib.CRHeisenberg.bargmannRep lam n` for `lam ≠ 0`. -/
theorem bargmannRep_irreducible {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ)
    (A : bargmannSpace lam n →L[ℂ] bargmannSpace lam n)
    (hcomm : ∀ p : CRHeisenberg n, A.comp (bargmannRep lam n p) = (bargmannRep lam n p).comp A) :
    ∃ c : ℂ, A = c • ContinuousLinearMap.id ℂ (bargmannSpace lam n) := by
  set α : ℝ := 2 * |lam|
  have : Fact (0 < α) := ⟨by dsimp [α]; positivity⟩
  let F₀ : bargmannSpace lam n := multiFockMonomial α n 0
  let c : ℂ := A F₀ 0
  let B : bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
    A - c • ContinuousLinearMap.id ℂ (bargmannSpace lam n)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  change B = 0
  have hB0 : B F₀ 0 = 0 := by
    simp [B, c, F₀, multiFockMonomial_apply]
  have hB_comm_T : ∀ w : Fin n → ℂ,
      B.comp (weylTranslation n w) = (weylTranslation n w).comp B := fun w ↦ by
    let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦
      if 0 < lam then -conj (w j) else w j
    have hz : horizSignVec lam z = w := by
      ext j
      by_cases h : 0 < lam <;> simp [horizSignVec, h, z]
    have hp := hcomm ⟨z, 0⟩
    have hrep : bargmannRep lam n ⟨z, 0⟩ = weylTranslation n w := by
      unfold bargmannRep
      simp [hlam, hz]
    rw [hrep] at hp
    ext F
    simp [B, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hp]
  have hBadj_comm_T : ∀ w : Fin n → ℂ,
      (ContinuousLinearMap.adjoint B).comp (weylTranslation n w) =
        (weylTranslation n w).comp (ContinuousLinearMap.adjoint B) := fun w ↦ by
    have h1 := congrArg ContinuousLinearMap.adjoint (hB_comm_T (-w))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_weylTranslation, neg_neg] at h1
    exact h1.symm
  have hB_K : ∀ w ζ : Fin n → ℂ,
      B (bargmannKernel α w) ζ = (B F₀) (ζ - w) * bargmannKernel α w ζ := by
    intro w ζ
    have hK_def : bargmannKernel α w =
        ((Real.exp ((α / 2) * ∑ j : Fin n, ‖w j‖ ^ 2) : ℝ) : ℂ) •
          weylTranslation n w F₀ := rfl
    have hcomm_apply : B (weylTranslation n w F₀) = weylTranslation n w (B F₀) :=
      congrArg (fun T ↦ T F₀) (hB_comm_T w)
    conv_lhs => rw [hK_def]
    rw [map_smul, hcomm_apply, MultiBargmannFockSpace.smul_apply, weylTranslation_apply]
    have hnorm : ((Real.exp ((α / 2) * ∑ j : Fin n, ‖w j‖ ^ 2) : ℝ) : ℂ) *
        ((B F₀) (ζ - w) * Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (w j) * ζ j) -
          ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ))) =
        (B F₀) (ζ - w) * Complex.exp ((α : ℂ) * ∑ j : Fin n, conj (w j) * ζ j) := by
      rw [mul_left_comm, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hnorm, bargmannKernel_apply]
  have hBadj_K : ∀ w ζ : Fin n → ℂ,
      ContinuousLinearMap.adjoint B (bargmannKernel α w) ζ =
        (ContinuousLinearMap.adjoint B F₀) (ζ - w) * bargmannKernel α w ζ := by
    intro w ζ
    have hK_def : bargmannKernel α w =
        ((Real.exp ((α / 2) * ∑ j : Fin n, ‖w j‖ ^ 2) : ℝ) : ℂ) •
          weylTranslation n w F₀ := rfl
    have hcomm_apply : ContinuousLinearMap.adjoint B (weylTranslation n w F₀) =
        weylTranslation n w (ContinuousLinearMap.adjoint B F₀) :=
      congrArg (fun T ↦ T F₀) (hBadj_comm_T w)
    conv_lhs => rw [hK_def]
    rw [map_smul, hcomm_apply, MultiBargmannFockSpace.smul_apply, weylTranslation_apply]
    have hnorm : ((Real.exp ((α / 2) * ∑ j : Fin n, ‖w j‖ ^ 2) : ℝ) : ℂ) *
        ((ContinuousLinearMap.adjoint B F₀) (ζ - w) *
          Complex.exp ((α : ℂ) * (∑ j : Fin n, conj (w j) * ζ j) -
            ((α / 2 : ℝ) : ℂ) * ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ))) =
        (ContinuousLinearMap.adjoint B F₀) (ζ - w) *
          Complex.exp ((α : ℂ) * ∑ j : Fin n, conj (w j) * ζ j) := by
      rw [mul_left_comm, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hnorm, bargmannKernel_apply]
  have hconj_eq : ∀ ζ : Fin n → ℂ,
      (B F₀) ζ = conj ((ContinuousLinearMap.adjoint B F₀) (-ζ)) := fun ζ ↦ by
    have h1 : ⟪bargmannKernel α ζ, B (bargmannKernel α 0)⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint B (bargmannKernel α ζ),
          bargmannKernel α 0⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left B _ _).symm
    have hlhs : ⟪bargmannKernel α ζ, B (bargmannKernel α 0)⟫_ℂ = B (bargmannKernel α 0) ζ :=
      inner_bargmannKernel ζ _
    have hrhs : ⟪ContinuousLinearMap.adjoint B (bargmannKernel α ζ), bargmannKernel α 0⟫_ℂ =
        conj ((ContinuousLinearMap.adjoint B (bargmannKernel α ζ)) 0) := by
      rw [← inner_conj_symm, inner_bargmannKernel]
    rw [hlhs, hrhs, hB_K 0 ζ, hBadj_K ζ 0] at h1
    simpa [bargmannKernel_apply] using h1
  have hBF0_zero : B F₀ = 0 := by
    ext ζ
    rw [MultiBargmannFockSpace.zero_apply]
    let h : ℂ → ℂ := fun t ↦ (B F₀) (fun j ↦ t * ζ j)
    let k : ℂ → ℂ := fun t ↦ (ContinuousLinearMap.adjoint B F₀) (fun j ↦ (-t) * ζ j)
    have hh_diff : Differentiable ℂ h :=
      (B F₀).differentiable.comp (differentiable_pi.mpr fun j ↦ differentiable_id.mul_const (ζ j))
    have hk_diff : Differentiable ℂ k :=
      (ContinuousLinearMap.adjoint B F₀).differentiable.comp
        (differentiable_pi.mpr fun j ↦ differentiable_id.neg.mul_const (ζ j))
    have hhk : ∀ t : ℂ, h t = conj (k t) := fun t ↦ by
      have ht : -(fun j : Fin n ↦ t * ζ j) = fun j ↦ (-t) * ζ j := by ext j; simp
      simpa [h, k, ht] using hconj_eq (fun j ↦ t * ζ j)
    let φ₁ : ℂ → ℂ := fun t ↦ h t + k t
    let φ₂ : ℂ → ℂ := fun t ↦ I * (h t - k t)
    have h1_const := real_entire_const (show Differentiable ℂ φ₁ from hh_diff.add hk_diff)
      (fun t ↦ by simp [φ₁, hhk t]) 1
    have h2_const := real_entire_const
      (show Differentiable ℂ φ₂ from (hh_diff.sub hk_diff).const_mul I)
      (fun t ↦ by simp [φ₂, hhk t, Complex.sub_re, Complex.conj_re]) 1
    have hh1 : h 1 = h 0 := by
      have hsub : h 1 - k 1 = h 0 - k 0 := by
        have hmul := congrArg (fun x ↦ (-I) * x) h2_const
        simpa [φ₂, mul_assoc] using hmul
      have hadd : h 1 + k 1 = h 0 + k 0 := h1_const
      linear_combination (hadd + hsub) / 2
    have h1_eq : h 1 = (B F₀) ζ := by
      dsimp [h]; congr 1; ext j; simp
    have h0_eq : h 0 = (B F₀) 0 := by
      dsimp [h]; congr 1; ext j; simp
    rw [h1_eq, h0_eq, hB0] at hh1
    exact hh1
  have hBK_zero : ∀ w : Fin n → ℂ, B (bargmannKernel α w) = 0 := fun w ↦ by
    ext ζ
    rw [hB_K w ζ, hBF0_zero, MultiBargmannFockSpace.zero_apply, zero_mul,
      MultiBargmannFockSpace.zero_apply]
  have hBadj_zero : ContinuousLinearMap.adjoint B = 0 := by
    ext F w
    rw [zero_apply, MultiBargmannFockSpace.zero_apply,
      ← inner_bargmannKernel (α := α) w (ContinuousLinearMap.adjoint B F),
      ContinuousLinearMap.adjoint_inner_right, hBK_zero w, inner_zero_left]
  have hB_eq : B = ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint B) := by simp
  rw [hB_eq, hBadj_zero, map_zero]

end KernelAndIrreducibility

/-! ### 4. Unitary Dilation Intertwining $\Pi_{r^2 \lambda}$ and $\Pi_\lambda$ -/

section DilationIntertwine

private lemma measurePreserving_invSmul_gaussianPlanarMeasure {α r : ℝ} (hα : 0 < α)
    (hr : 0 < r) :
    MeasurePreserving (fun ζ : ℂ ↦ (r⁻¹ : ℝ) • ζ)
      (gaussianPlanarMeasure α) (gaussianPlanarMeasure (r ^ 2 * α)) := by
  let T : ℂ → ℂ := fun ζ ↦ (r⁻¹ : ℝ) • ζ
  have hT_meas : Measurable T := (continuous_const_smul r⁻¹).measurable
  refine ⟨hT_meas, ?_⟩
  ext s hs
  have hmap_vol : Measure.map T (volume : Measure ℂ) =
      ENNReal.ofReal (r ^ 2) • (volume : Measure ℂ) := by
    ext t ht
    have hpre_t : T ⁻¹' t = (r : ℝ) • t := by
      ext ζ; simp [T, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Complex.real_smul]
    rw [Measure.map_apply hT_meas ht, hpre_t, Measure.addHaar_smul volume r t,
      Complex.finrank_real_complex, abs_of_pos (sq_pos_of_pos hr), smul_apply, smul_eq_mul]
  rw [Measure.map_apply hT_meas hs,
    ← setLIntegral_one (μ := gaussianPlanarMeasure α) (T ⁻¹' s),
    ← setLIntegral_one (μ := gaussianPlanarMeasure (r ^ 2 * α)) s,
    setLIntegral_gaussianPlanarMeasure α _ (hT_meas hs),
    setLIntegral_gaussianPlanarMeasure (r ^ 2 * α) _ hs]
  have hdens : ∀ ζ : ℂ, gaussianPlanarDensity α ζ =
      ENNReal.ofReal (r⁻¹ ^ 2) * gaussianPlanarDensity (r ^ 2 * α) (T ζ) := fun ζ ↦ by
    rw [gaussianPlanarDensity_apply, gaussianPlanarDensity_apply,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hnorm : ‖T ζ‖ ^ 2 = r⁻¹ ^ 2 * ‖ζ‖ ^ 2 := by
      rw [show T ζ = (r⁻¹ : ℝ) • ζ from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), mul_pow]
    rw [hnorm]
    have harg : -(r ^ 2 * α) * (r⁻¹ ^ 2 * ‖ζ‖ ^ 2) = -α * ‖ζ‖ ^ 2 := by
      field_simp [hr.ne']
    rw [harg]
    field_simp [hr.ne']
  rw [← lintegral_indicator (hT_meas hs)]
  have hind : ∀ ζ : ℂ,
      (T ⁻¹' s).indicator (fun ζ ↦ gaussianPlanarDensity α ζ * 1) ζ =
      ENNReal.ofReal (r⁻¹ ^ 2) *
        s.indicator (fun η ↦ gaussianPlanarDensity (r ^ 2 * α) η * 1) (T ζ) := by
    intro ζ
    by_cases hζ : ζ ∈ T ⁻¹' s
    · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem (Set.mem_preimage.mp hζ), mul_one, mul_one,
        hdens ζ]
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem (Set.mem_preimage.not.mp hζ),
        mul_zero]
  simp_rw [hind]
  have hf_meas : Measurable (fun a : ℂ ↦
      s.indicator (fun η ↦ gaussianPlanarDensity (r ^ 2 * α) η * 1) (T a)) :=
    (((measurable_gaussianPlanarDensity _).mul measurable_const).indicator hs).comp hT_meas
  rw [lintegral_const_mul _ hf_meas]
  have hmap_int := lintegral_map (μ := (volume : Measure ℂ))
    (f := fun η ↦ s.indicator (fun η ↦ gaussianPlanarDensity (r ^ 2 * α) η * 1) η)
    (((measurable_gaussianPlanarDensity _).mul measurable_const).indicator hs) hT_meas
  rw [← hmap_int, hmap_vol, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    show r⁻¹ ^ 2 * r ^ 2 = 1 by field_simp [hr.ne'], ENNReal.ofReal_one, one_mul,
    lintegral_indicator hs]

private lemma measurePreserving_invSmul_gaussianPiMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (n : ℕ) :
    MeasurePreserving (fun ζ : Fin n → ℂ ↦ fun j ↦ (r⁻¹ : ℝ) • ζ j)
      (gaussianPiMeasure α n) (gaussianPiMeasure (r ^ 2 * α) n) := by
  have : Fact (0 < r ^ 2 * α) := ⟨by positivity⟩
  rw [gaussianPiMeasure_def, gaussianPiMeasure_def]
  exact measurePreserving_pi _ _ (fun _ ↦ measurePreserving_invSmul_gaussianPlanarMeasure hα hr)

private lemma measurePreserving_smul_gaussianPiMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (n : ℕ) :
    MeasurePreserving (fun η : Fin n → ℂ ↦ fun j ↦ (r : ℝ) • η j)
      (gaussianPiMeasure (r ^ 2 * α) n) (gaussianPiMeasure α n) := by
  have h := measurePreserving_invSmul_gaussianPiMeasure (α := r ^ 2 * α) (r := r⁻¹)
    (by positivity) (inv_pos.mpr hr) n
  have hr2 : r⁻¹ ^ 2 * (r ^ 2 * α) = α := by field_simp [hr.ne']
  have hfun : (fun ζ : Fin n → ℂ ↦ fun j ↦ (r⁻¹⁻¹ : ℝ) • ζ j) =
      fun η : Fin n → ℂ ↦ fun j ↦ (r : ℝ) • η j := by
    ext η j; rw [inv_inv]
  rwa [hr2, hfun] at h

private lemma dilateFun_memLp {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {n : ℕ}
    (F : MultiBargmannFockSpace (r ^ 2 * α) n) :
    MemLp (fun ζ : Fin n → ℂ ↦ F (fun j ↦ (r⁻¹ : ℝ) • ζ j)) 2 (gaussianPiMeasure α n) := by
  have hmp := measurePreserving_invSmul_gaussianPiMeasure hα hr n
  exact (hmp.map_eq.symm ▸ F.memLp).comp_of_map hmp.aemeasurable

private lemma invDilateFun_memLp {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {n : ℕ}
    (G : MultiBargmannFockSpace α n) :
    MemLp (fun η : Fin n → ℂ ↦ G (fun j ↦ (r : ℝ) • η j)) 2 (gaussianPiMeasure (r ^ 2 * α) n) := by
  have hmp := measurePreserving_smul_gaussianPiMeasure hα hr n
  exact (hmp.map_eq.symm ▸ G.memLp).comp_of_map hmp.aemeasurable

private lemma dilateAux_diff {lam : ℝ} (r : ℝ) {n : ℕ}
    (F : bargmannSpace (r ^ 2 * lam) n) :
    Differentiable ℂ (fun ζ : Fin n → ℂ ↦ F (fun j ↦ (r⁻¹ : ℝ) • ζ j)) := by
  have hfn : (fun ζ : Fin n → ℂ ↦ F (fun j ↦ (r⁻¹ : ℝ) • ζ j)) =
      fun ζ ↦ F (fun j ↦ ((r⁻¹ : ℝ) : ℂ) * ζ j) := by
    ext ζ; simp [Complex.real_smul]
  rw [hfn]
  exact F.differentiable.comp (differentiable_pi.mpr fun j ↦
    (differentiable_apply j).const_mul ((r⁻¹ : ℝ) : ℂ))

private lemma dilateAux_memLp {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) {n : ℕ}
    (F : bargmannSpace (r ^ 2 * lam) n) :
    MemLp (fun ζ : Fin n → ℂ ↦ F (fun j ↦ (r⁻¹ : ℝ) • ζ j)) 2
      (gaussianPiMeasure (2 * |lam|) n) := by
  have h2lam : 0 < 2 * |lam| := by positivity
  have h2r2lam : 2 * |r ^ 2 * lam| = r ^ 2 * (2 * |lam|) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hr)]; ring
  have hF : MemLp (fun η : Fin n → ℂ ↦ F η) 2 (gaussianPiMeasure (r ^ 2 * (2 * |lam|)) n) := by
    simpa only [h2r2lam] using F.memLp
  have hmp := measurePreserving_invSmul_gaussianPiMeasure h2lam hr n
  exact (hmp.map_eq.symm ▸ hF).comp_of_map hmp.aemeasurable

private lemma invDilateAux_diff {lam : ℝ} (r : ℝ) {n : ℕ}
    (G : bargmannSpace lam n) :
    Differentiable ℂ (fun η : Fin n → ℂ ↦ G (fun j ↦ (r : ℝ) • η j)) := by
  have hfn : (fun η : Fin n → ℂ ↦ G (fun j ↦ (r : ℝ) • η j)) =
      fun η ↦ G (fun j ↦ (r : ℂ) * η j) := by
    ext η; simp [Complex.real_smul]
  rw [hfn]
  exact G.differentiable.comp (differentiable_pi.mpr fun j ↦
    (differentiable_apply j).const_mul (r : ℂ))

private lemma invDilateAux_memLp {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) {n : ℕ}
    (G : bargmannSpace lam n) :
    MemLp (fun η : Fin n → ℂ ↦ G (fun j ↦ (r : ℝ) • η j)) 2
      (gaussianPiMeasure (2 * |r ^ 2 * lam|) n) := by
  have h2lam : 0 < 2 * |lam| := by positivity
  have h2r2lam : 2 * |r ^ 2 * lam| = r ^ 2 * (2 * |lam|) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hr)]; ring
  simpa only [h2r2lam] using invDilateFun_memLp h2lam hr G

/-- The unitary dilation equivalence
$D_r : \mathcal{H}_{r^2|\lambda|} \xrightarrow{\sim} \mathcal{H}_{|\lambda|}$,
$(D_r F)(\zeta) = F(\zeta / r)$. -/
def bargmannDilate (lam r : ℝ) (hlam : lam ≠ 0) (hr : 0 < r) (n : ℕ) :
    bargmannSpace (r ^ 2 * lam) n ≃ₗᵢ[ℂ] bargmannSpace lam n :=
  have h2lam : 0 < 2 * |lam| := by positivity
  have h2r2lam : 2 * |r ^ 2 * lam| = r ^ 2 * (2 * |lam|) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hr)]; ring
  have : Fact (0 < 2 * |lam|) := ⟨h2lam⟩
  have : Fact (0 < 2 * |r ^ 2 * lam|) := ⟨by positivity⟩
  { toFun := fun F ↦
      MultiBargmannFockSpace.ofEntire (dilateAux_diff r F) (dilateAux_memLp hlam hr F)
    invFun := fun G ↦
      MultiBargmannFockSpace.ofEntire (invDilateAux_diff r G) (invDilateAux_memLp hlam hr G)
    map_add' := fun F₁ F₂ ↦ by
      ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    map_smul' := fun c F ↦ by
      ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    left_inv := fun F ↦ by
      ext ζ
      simp [MultiBargmannFockSpace.ofEntire_apply, Complex.real_smul, hr.ne']
    right_inv := fun G ↦ by
      ext ζ
      simp [MultiBargmannFockSpace.ofEntire_apply, Complex.real_smul, hr.ne']
    norm_map' := fun F ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral]
      change (∫ z : Fin n → ℂ,
          ‖(MultiBargmannFockSpace.ofEntire (dilateAux_diff r F) (dilateAux_memLp hlam hr F)) z‖ ^ 2
          ∂gaussianPiMeasure (2 * |lam|) n) = _
      simp_rw [MultiBargmannFockSpace.ofEntire_apply]
      let e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
        { toFun := fun ζ j ↦ (r⁻¹ : ℝ) • ζ j
          invFun := fun η j ↦ (r : ℝ) • η j
          left_inv := fun ζ ↦ by ext j; simp [hr.ne']
          right_inv := fun η ↦ by ext j; simp [hr.ne']
          measurable_toFun := measurable_pi_iff.mpr fun j ↦
            (continuous_const_smul r⁻¹).measurable.comp (measurable_pi_apply j)
          measurable_invFun := measurable_pi_iff.mpr fun j ↦
            (continuous_const_smul r).measurable.comp (measurable_pi_apply j) }
      have hmp : MeasurePreserving e (gaussianPiMeasure (2 * |lam|) n)
          (gaussianPiMeasure (r ^ 2 * (2 * |lam|)) n) :=
        measurePreserving_invSmul_gaussianPiMeasure h2lam hr n
      have hint := hmp.integral_comp' (g := fun η : Fin n → ℂ ↦ ‖F η‖ ^ 2)
      simpa only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, h2r2lam] using hint }

@[simp, grind =]
theorem bargmannDilate_apply {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) {n : ℕ}
    (F : bargmannSpace (r ^ 2 * lam) n) (ζ : Fin n → ℂ) :
    bargmannDilate lam r hlam hr n F ζ = F (fun j ↦ (r⁻¹ : ℝ) • ζ j) := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  unfold bargmannDilate
  change (MultiBargmannFockSpace.ofEntire (dilateAux_diff r F) (dilateAux_memLp hlam hr F)) ζ = _
  rw [MultiBargmannFockSpace.ofEntire_apply]

@[simp, grind =]
theorem bargmannDilate_symm_apply {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) {n : ℕ}
    (G : bargmannSpace lam n) (η : Fin n → ℂ) :
    (bargmannDilate lam r hlam hr n).symm G η = G (fun j ↦ (r : ℝ) • η j) := by
  have : Fact (0 < 2 * |r ^ 2 * lam|) := ⟨by positivity⟩
  unfold bargmannDilate
  change (MultiBargmannFockSpace.ofEntire
    (invDilateAux_diff r G) (invDilateAux_memLp hlam hr G)) η = _
  rw [MultiBargmannFockSpace.ofEntire_apply]

theorem bargmannDilate_basis {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) {n : ℕ} (β : Fin n → ℕ) :
    bargmannDilate lam r hlam hr n
        (bargmannBasis (r ^ 2 * lam) (mul_ne_zero (pow_ne_zero 2 hr.ne') hlam) n β) =
      bargmannBasis lam hlam n β := by
  ext ζ
  rw [bargmannDilate_apply, bargmannBasis_apply, bargmannBasis_apply]
  have hprod : (∏ j : Fin n, ((r⁻¹ : ℝ) • ζ j) ^ β j) =
      ((r⁻¹ ^ (∑ j : Fin n, β j) : ℝ) : ℂ) * ∏ j : Fin n, ζ j ^ β j := by
    simp only [Complex.real_smul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Complex.ofReal_pow]
  rw [hprod, ← mul_assoc]
  congr 1
  norm_cast
  rw [abs_mul, abs_of_pos (sq_pos_of_pos hr), ← Real.sqrt_sq (by positivity : 0 ≤ r⁻¹ ^ (∑ j, β j)),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have hpow : (2 * (r ^ 2 * |lam|)) ^ (∑ j, β j) =
      r ^ (2 * ∑ j, β j) * (2 * |lam|) ^ (∑ j, β j) := by
    rw [show 2 * (r ^ 2 * |lam|) = r ^ 2 * (2 * |lam|) by ring, mul_pow, ← pow_mul]
  have hinv_pow : (r⁻¹ ^ (∑ j, β j)) ^ 2 = (r ^ (2 * ∑ j, β j))⁻¹ := by
    rw [← pow_mul, mul_comm (∑ j, β j) 2, inv_pow]
  rw [hpow, hinv_pow]
  have hrpow : r ^ (2 * ∑ j, β j) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp [hrpow]

theorem bargmannDilate_intertwine {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) {n : ℕ}
    (p : CRHeisenberg n) :
    (bargmannDilate lam r hlam hr n).toLinearIsometry.toContinuousLinearMap ∘L
        bargmannRep (r ^ 2 * lam) n p ∘L
        (bargmannDilate lam r hlam hr n).symm.toLinearIsometry.toContinuousLinearMap =
      bargmannRep lam n (dilation r p) := by
  have hr2lam : r ^ 2 * lam ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr.ne') hlam
  ext G ζ
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, bargmannDilate_apply, bargmannRep_apply hr2lam,
    bargmannRep_apply hlam, bargmannDilate_symm_apply, dilation_horiz, dilation_vert]
  have hG_arg : (fun j : Fin n ↦ (r : ℝ) •
      ((fun k ↦ (r⁻¹ : ℝ) • ζ k) -
        fun k ↦ if 0 < r ^ 2 * lam then -conj (p.horiz k) else p.horiz k) j) =
      ζ - fun j ↦ if 0 < lam then -conj ((r • p.horiz) j) else (r • p.horiz) j := by
    ext j
    have hpos_iff : 0 < r ^ 2 * lam ↔ 0 < lam := mul_pos_iff_of_pos_left (sq_pos_of_pos hr)
    simp only [Pi.sub_apply, hpos_iff, PiLp.smul_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    by_cases h : 0 < lam <;> simp [h] <;> field_simp [hr.ne']
  have hexp1 : Complex.exp (I * ((r ^ 2 * lam : ℝ) : ℂ) * (p.vert : ℂ)) =
      Complex.exp (I * (lam : ℂ) * ((r ^ 2 * p.vert : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have hexp2 : Complex.exp (((2 * |r ^ 2 * lam| : ℝ) : ℂ) *
        (∑ j : Fin n, conj (if 0 < r ^ 2 * lam then -conj (p.horiz j) else p.horiz j) *
          ((r⁻¹ : ℝ) • ζ j)) -
        ((|r ^ 2 * lam| : ℝ) : ℂ) * ((∑ j : Fin n, ‖p.horiz j‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp (((2 * |lam| : ℝ) : ℂ) *
        (∑ j : Fin n, conj (if 0 < lam then -conj ((r • p.horiz) j) else (r • p.horiz) j) * ζ j) -
        ((|lam| : ℝ) : ℂ) * ((∑ j : Fin n, ‖(r • p.horiz) j‖ ^ 2 : ℝ) : ℂ)) := by
    congr 1
    have hpos_iff : 0 < r ^ 2 * lam ↔ 0 < lam := mul_pos_iff_of_pos_left (sq_pos_of_pos hr)
    have habs : |r ^ 2 * lam| = r ^ 2 * |lam| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hr)]
    have hsum1 : (∑ j : Fin n, conj (if 0 < r ^ 2 * lam then -conj (p.horiz j) else p.horiz j) *
          ((r⁻¹ : ℝ) • ζ j)) =
        (r⁻¹ ^ 2 : ℂ) * ∑ j : Fin n,
          conj (if 0 < lam then -conj ((r • p.horiz) j) else (r • p.horiz) j) * ζ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hpos_iff, PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
      by_cases h : 0 < lam <;> simp [h] <;> field_simp [hr.ne']
    have hsum2 : (∑ j : Fin n, ‖(r • p.horiz) j‖ ^ 2) = r ^ 2 * ∑ j : Fin n, ‖p.horiz j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    rw [habs, hsum1, hsum2]
    set a : ℝ := |lam|
    push_cast
    field_simp [hr.ne']
  rw [hG_arg, hexp1, hexp2]

end DilationIntertwine

end PaperLib.CRHeisenberg

