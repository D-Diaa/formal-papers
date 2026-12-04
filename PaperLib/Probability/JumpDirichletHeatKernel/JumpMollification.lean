module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDirichletFatou
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelScale

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Friedrichs Mollification and Compact-Support Dirichlet Form Limits

Radial Lipschitz mollification for pure-jump Hunt Dirichlet forms on $\mathbb{R}^d$, upgrading the
Lipschitz approximating-form limit `IsJumpHuntHeatKernel.tendsto_dirichletForm` to arbitrary
compactly supported functions in the nonlocal Dirichlet domain $\mathcal{F}(\mathbb{R}^d) \cap
L^2(\mathbb{R}^d)$ with support inside an open set $D \subseteq \mathbb{R}^d$.

## Main declarations

* `ProbabilityTheory.approxDirichletForm_cauchySchwarz`: Cauchy–Schwarz inequality for the
  approximating Dirichlet form $\mathcal{E}^D_t$.
* `ProbabilityTheory.approxDirichletForm_le_half_dirichletForm_of_compactSupport`: uniform bound
  $\mathcal{E}^D_h(f, f) \le \frac{1}{2} \mathcal{E}_{\mathbb{R}^d}(f, f)$ for compactly supported
  $f \in \mathcal{F}(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with $\mathrm{supp}(f) \subseteq D$.
* `ProbabilityTheory.tendsto_approxDirichletForm_of_compactSupport`: exact limit
  $\lim_{h \downarrow 0} \mathcal{E}^D_h(w, \varphi) = \frac{1}{2} \mathcal{E}_{\mathbb{R}^d}(w,
  \varphi)$ for compactly supported $w, \varphi$ in $\mathcal{F}(\mathbb{R}^d) \cap
  L^2(\mathbb{R}^d)$ with supports inside $D$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Bilinear Structure and Cauchy–Schwarz for Approximating & Limiting Forms -/

section BilinearStructure

private lemma integrable_add_sq {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ (f x + g x) ^ 2) μ := by
  refine ((hf2.add hg2).const_mul 2).mono' ((hf.add hg).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x - g x)]

private lemma integrable_sub_sq {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ (f x - g x) ^ 2) μ := by
  refine ((hf2.add hg2).const_mul 2).mono' ((hf.sub hg).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x + g x)]

private lemma abs_le_sqrt_mul_sqrt_of_quadratic {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hquad : ∀ c : ℝ, 0 ≤ A + 2 * c * B + c ^ 2 * C) :
    |B| ≤ Real.sqrt A * Real.sqrt C := by
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have h := hquad (-(A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at h
        have hcancel : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hne]
        linarith
      rw [hB0, hC0]; simp
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have h := hquad (-B / C)
      have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
        field_simp [hCpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hsq : |B| ^ 2 ≤ (Real.sqrt A * Real.sqrt C) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]; exact hB2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma approxDirichletForm_add_right {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg₁2 : IntegrableOn (fun x ↦ g₁ x ^ 2) D volume)
    (hg₂2 : IntegrableOn (fun x ↦ g₂ x ^ 2) D volume) :
    approxDirichletForm pD D t f (fun x ↦ g₁ x + g₂ x) =
      approxDirichletForm pD D t f g₁ + approxDirichletForm pD D t f g₂ := by
  have hsum_m : Measurable (fun x ↦ g₁ x + g₂ x) := hg₁.add hg₂
  have hsum2 : IntegrableOn (fun x ↦ (g₁ x + g₂ x) ^ 2) D volume :=
    integrable_add_sq hg₁ hg₂ hg₁2 hg₂2
  rw [approxDirichletForm_eq_sub hp ht hf hsum_m hf2 hsum2,
    approxDirichletForm_eq_sub hp ht hf hg₁ hf2 hg₁2,
    approxDirichletForm_eq_sub hp ht hf hg₂ hf2 hg₂2]
  have hfg₁ := integrableOn_mul_of_sq hf hg₁ hf2 hg₁2
  have hfg₂ := integrableOn_mul_of_sq hf hg₂ hf2 hg₂2
  have hfP₁ := integrableOn_mul_killedSemigroup hp ht.le hf hg₁ hf2 hg₁2
  have hfP₂ := integrableOn_mul_killedSemigroup hp ht.le hf hg₂ hf2 hg₂2
  have h1 : ∫ x in D, f x * (g₁ x + g₂ x) =
      (∫ x in D, f x * g₁ x) + ∫ x in D, f x * g₂ x := by
    rw [← integral_add hfg₁ hfg₂]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have h2 : ∫ x in D, f x * killedSemigroupOp pD D t (fun x ↦ g₁ x + g₂ x) x =
      (∫ x in D, f x * killedSemigroupOp pD D t g₁ x) +
        ∫ x in D, f x * killedSemigroupOp pD D t g₂ x := by
    rw [← integral_add hfP₁ hfP₂]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hadd : killedSemigroupOp pD D t (fun y ↦ g₁ y + g₂ y) x =
        killedSemigroupOp pD D t g₁ x + killedSemigroupOp pD D t g₂ x := by
      rw [killedSemigroup_of_pos ht, killedSemigroup_of_pos ht, killedSemigroup_of_pos ht,
        ← integral_add (integrableOn_pD_mul_of_sq_integrableOn hp ht hg₁ hg₁2 x)
          (integrableOn_pD_mul_of_sq_integrableOn hp ht hg₂ hg₂2 x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    dsimp only
    rw [hadd]; ring
  rw [h1, h2]; ring

lemma approxDirichletForm_smul_right {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) (c : ℝ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    approxDirichletForm pD D t f (fun x ↦ c * g x) =
      c * approxDirichletForm pD D t f g := by
  have hcg_m : Measurable (fun x ↦ c * g x) := measurable_const.mul hg
  have hcg2 : IntegrableOn (fun x ↦ (c * g x) ^ 2) D volume :=
    (hg2.const_mul (c ^ 2)).congr (ae_of_all _ fun x ↦ by ring)
  rw [approxDirichletForm_eq_sub hp ht hf hcg_m hf2 hcg2,
    approxDirichletForm_eq_sub hp ht hf hg hf2 hg2]
  have h1 : ∫ x in D, f x * (c * g x) = c * ∫ x in D, f x * g x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have h2 : ∫ x in D, f x * killedSemigroupOp pD D t (fun x ↦ c * g x) x =
      c * ∫ x in D, f x * killedSemigroupOp pD D t g x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [killedSemigroup_of_pos ht, killedSemigroup_of_pos ht]
    have hinner : ∫ y in D, pD D t x y * (c * g y) = c * ∫ y in D, pD D t x y * g y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [hinner]; ring
  rw [h1, h2]; ring

lemma approxDirichletForm_add_left {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hg : Measurable g)
    (hf₁2 : IntegrableOn (fun x ↦ f₁ x ^ 2) D volume)
    (hf₂2 : IntegrableOn (fun x ↦ f₂ x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    approxDirichletForm pD D t (fun x ↦ f₁ x + f₂ x) g =
      approxDirichletForm pD D t f₁ g + approxDirichletForm pD D t f₂ g := by
  have hsum_m : Measurable (fun x ↦ f₁ x + f₂ x) := hf₁.add hf₂
  have hsum2 := integrable_add_sq hf₁ hf₂ hf₁2 hf₂2
  rw [approxDirichletForm_symm hp ht hsum_m hg hsum2 hg2,
    approxDirichletForm_add_right hp ht hg hf₁ hf₂ hg2 hf₁2 hf₂2,
    approxDirichletForm_symm hp ht hg hf₁ hg2 hf₁2,
    approxDirichletForm_symm hp ht hg hf₂ hg2 hf₂2]

lemma approxDirichletForm_smul_left {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) (c : ℝ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    approxDirichletForm pD D t (fun x ↦ c * f x) g =
      c * approxDirichletForm pD D t f g := by
  have hcf_m : Measurable (fun x ↦ c * f x) := measurable_const.mul hf
  have hcf2 : IntegrableOn (fun x ↦ (c * f x) ^ 2) D volume :=
    (hf2.const_mul (c ^ 2)).congr (ae_of_all _ fun x ↦ by ring)
  rw [approxDirichletForm_symm hp ht hcf_m hg hcf2 hg2,
    approxDirichletForm_smul_right hp ht c hg hf hg2 hf2,
    approxDirichletForm_symm hp ht hg hf hg2 hf2]

lemma approxDirichletForm_sub_right {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg₁2 : IntegrableOn (fun x ↦ g₁ x ^ 2) D volume)
    (hg₂2 : IntegrableOn (fun x ↦ g₂ x ^ 2) D volume) :
    approxDirichletForm pD D t f (fun x ↦ g₁ x - g₂ x) =
      approxDirichletForm pD D t f g₁ - approxDirichletForm pD D t f g₂ := by
  have hneg_m : Measurable (fun x ↦ (-1 : ℝ) * g₂ x) := measurable_const.mul hg₂
  have hneg2 : IntegrableOn (fun x ↦ ((-1 : ℝ) * g₂ x) ^ 2) D volume :=
    hg₂2.congr (ae_of_all _ fun x ↦ by ring)
  have hEq : (fun x ↦ g₁ x - g₂ x) = fun x ↦ g₁ x + (-1 : ℝ) * g₂ x := by ext x; ring
  rw [hEq, approxDirichletForm_add_right hp ht hf hg₁ hneg_m hf2 hg₁2 hneg2,
    approxDirichletForm_smul_right hp ht (-1) hf hg₂ hf2 hg₂2]
  ring

lemma approxDirichletForm_sub_left {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hg : Measurable g)
    (hf₁2 : IntegrableOn (fun x ↦ f₁ x ^ 2) D volume)
    (hf₂2 : IntegrableOn (fun x ↦ f₂ x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    approxDirichletForm pD D t (fun x ↦ f₁ x - f₂ x) g =
      approxDirichletForm pD D t f₁ g - approxDirichletForm pD D t f₂ g := by
  have hsub_m : Measurable (fun x ↦ f₁ x - f₂ x) := hf₁.sub hf₂
  have hsub2 := integrable_sub_sq hf₁ hf₂ hf₁2 hf₂2
  rw [approxDirichletForm_symm hp ht hsub_m hg hsub2 hg2,
    approxDirichletForm_sub_right hp ht hg hf₁ hf₂ hg2 hf₁2 hf₂2,
    approxDirichletForm_symm hp ht hg hf₁ hg2 hf₁2,
    approxDirichletForm_symm hp ht hg hf₂ hg2 hf₂2]

/-- Cauchy–Schwarz inequality for the symmetric positive semidefinite approximating Dirichlet form
$\mathcal{E}^D_t$. -/
theorem approxDirichletForm_cauchySchwarz {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    |approxDirichletForm pD D t f g| ≤
      Real.sqrt (approxDirichletForm pD D t f f) *
        Real.sqrt (approxDirichletForm pD D t g g) := by
  refine abs_le_sqrt_mul_sqrt_of_quadratic (approxDirichletForm_self_nonneg hp ht hf hf2)
    (approxDirichletForm_self_nonneg hp ht hg hg2) fun c ↦ ?_
  have hcg_m : Measurable (fun x ↦ c * g x) := measurable_const.mul hg
  have hcg2 : IntegrableOn (fun x ↦ (c * g x) ^ 2) D volume :=
    (hg2.const_mul (c ^ 2)).congr (ae_of_all _ fun x ↦ by ring)
  have hsum_m : Measurable (fun x ↦ f x + c * g x) := hf.add hcg_m
  have hsum2 := integrable_add_sq hf hcg_m hf2 hcg2
  have hnn := approxDirichletForm_self_nonneg hp ht hsum_m hsum2
  rw [approxDirichletForm_add_left hp ht hf hcg_m hsum_m hf2 hcg2 hsum2,
    approxDirichletForm_add_right hp ht hf hf hcg_m hf2 hf2 hcg2,
    approxDirichletForm_add_right hp ht hcg_m hf hcg_m hcg2 hf2 hcg2,
    approxDirichletForm_smul_right hp ht c hf hg hf2 hg2,
    approxDirichletForm_smul_left hp ht c hg hf hg2 hf2,
    approxDirichletForm_symm hp ht hg hf hg2 hf2,
    approxDirichletForm_smul_left hp ht c hg hcg_m hg2 hcg2,
    approxDirichletForm_smul_right hp ht c hg hg hg2 hg2] at hnn
  linarith

lemma approxDirichletForm_self_le_two_div_mul_l2 {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume) :
    approxDirichletForm pD D t f f ≤ 2 * t⁻¹ * ∫ x in D, f x ^ 2 := by
  rw [approxDirichletForm_eq_sub hp ht hf hf hf2 hf2]
  have hP2 := killedSemigroup_l2_contraction hp ht.le hf hf2
  have hfP := integrableOn_mul_killedSemigroup hp ht.le hf hf hf2 hf2
  have hneg_le : -(∫ x in D, f x * killedSemigroupOp pD D t f x) ≤
      (1 / 2 : ℝ) * ((∫ x in D, f x ^ 2) + ∫ x in D, killedSemigroupOp pD D t f x ^ 2) := by
    rw [← integral_neg, ← integral_add hf2 hP2.1, ← integral_const_mul]
    refine integral_mono hfP.neg ((hf2.add hP2.1).const_mul (1 / 2)) fun x ↦ ?_
    dsimp only [Pi.neg_apply, Pi.add_apply]
    linarith [sq_nonneg (f x + killedSemigroupOp pD D t f x)]
  have hle : (∫ x in D, f x * f x) - ∫ x in D, f x * killedSemigroupOp pD D t f x ≤
      2 * ∫ x in D, f x ^ 2 := by
    have hsq : ∫ x in D, f x * f x = ∫ x in D, f x ^ 2 := by simp_rw [sq]
    rw [hsq]; linarith [hP2.2]
  have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)
  linarith

private lemma abs_sqrt_approxDirichletForm_sub_le {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {t : ℝ} (ht : 0 < t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    |Real.sqrt (approxDirichletForm pD D t f f) -
        Real.sqrt (approxDirichletForm pD D t g g)| ≤
      Real.sqrt (approxDirichletForm pD D t (fun x ↦ f x - g x) (fun x ↦ f x - g x)) := by
  have hsub2 := integrable_sub_sq hf hg hf2 hg2
  have hstep : ∀ {u v : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u → Measurable v →
      IntegrableOn (fun x ↦ u x ^ 2) D volume → IntegrableOn (fun x ↦ v x ^ 2) D volume →
      IntegrableOn (fun x ↦ (u x - v x) ^ 2) D volume →
      Real.sqrt (approxDirichletForm pD D t u u) ≤
        Real.sqrt (approxDirichletForm pD D t (fun x ↦ u x - v x) (fun x ↦ u x - v x)) +
          Real.sqrt (approxDirichletForm pD D t v v) := by
    intro u v hu hv hu2 hv2 huv2
    have huv_m : Measurable (fun x ↦ u x - v x) := hu.sub hv
    have hsum_m : Measurable (fun x ↦ (u x - v x) + v x) := huv_m.add hv
    have hsum_2 : IntegrableOn (fun x ↦ ((u x - v x) + v x) ^ 2) D volume :=
      hu2.congr (ae_of_all _ fun x ↦ by ring)
    have hdecomp : u = fun x ↦ (u x - v x) + v x := by ext x; ring
    have hexp : approxDirichletForm pD D t u u =
        approxDirichletForm pD D t (fun x ↦ u x - v x) (fun x ↦ u x - v x) +
          2 * approxDirichletForm pD D t (fun x ↦ u x - v x) v +
          approxDirichletForm pD D t v v := by
      conv_lhs => rw [hdecomp]
      rw [approxDirichletForm_add_left hp ht huv_m hv hsum_m huv2 hv2 hsum_2,
        approxDirichletForm_add_right hp ht huv_m huv_m hv huv2 huv2 hv2,
        approxDirichletForm_add_right hp ht hv huv_m hv hv2 huv2 hv2,
        approxDirichletForm_symm hp ht hv huv_m hv2 huv2]
      ring
    have hcs := (le_abs_self _).trans (approxDirichletForm_cauchySchwarz hp ht huv_m hv huv2 hv2)
    have hnn1 := approxDirichletForm_self_nonneg hp ht huv_m huv2
    have hnn2 := approxDirichletForm_self_nonneg hp ht hv hv2
    have hsq : approxDirichletForm pD D t u u ≤
        (Real.sqrt (approxDirichletForm pD D t (fun x ↦ u x - v x) (fun x ↦ u x - v x)) +
          Real.sqrt (approxDirichletForm pD D t v v)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hsub2' : IntegrableOn (fun x ↦ (g x - f x) ^ 2) D volume :=
    hsub2.congr (ae_of_all _ fun x ↦ by ring)
  have hsymm_eq : approxDirichletForm pD D t (fun x ↦ g x - f x) (fun x ↦ g x - f x) =
      approxDirichletForm pD D t (fun x ↦ f x - g x) (fun x ↦ f x - g x) := by
    have hfg_m : Measurable (fun x ↦ f x - g x) := hf.sub hg
    have hneg_m : Measurable (fun x ↦ (-1 : ℝ) * (f x - g x)) := measurable_const.mul hfg_m
    have hneg_2 : IntegrableOn (fun x ↦ ((-1 : ℝ) * (f x - g x)) ^ 2) D volume :=
      hsub2.congr (ae_of_all _ fun x ↦ by ring)
    have hEq : (fun x ↦ g x - f x) = fun x ↦ (-1 : ℝ) * (f x - g x) := by ext x; ring
    rw [hEq, approxDirichletForm_smul_left hp ht (-1) hfg_m hneg_m hsub2 hneg_2,
      approxDirichletForm_smul_right hp ht (-1) hfg_m hfg_m hsub2 hsub2]
    ring
  rw [abs_sub_le_iff]
  have h2 := hstep hg hf hg2 hf2 hsub2'
  rw [hsymm_eq] at h2
  exact ⟨by linarith [hstep hf hg hf2 hg2 hsub2], by linarith⟩

private lemma nonlocalDirichletForm_cauchySchwarz {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hg : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    |nonlocalEuclideanDirichletForm β α ψ κ D f g| ≤
      Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D f f) *
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D g g) := by
  have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ
  refine abs_le_sqrt_mul_sqrt_of_quadratic (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ D f)
    (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ D g) fun c ↦ ?_
  have hint_ff := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hf hf
  have hint_gg := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hg hg
  have hint_fg := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hf hg
  have h12 : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (f q.1 - f q.2) * (f q.1 - f q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2 +
      2 * c * ((f q.1 - f q.2) * (g q.1 - g q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2))
      (D ×ˢ D) (volume.prod volume) := hint_ff.add (hint_fg.const_mul (2 * c))
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf hf,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf hg,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hg hg,
    ← integral_const_mul (2 * c), ← integral_const_mul (c ^ 2),
    ← integral_add hint_ff (hint_fg.const_mul (2 * c)),
    ← integral_add h12 (hint_gg.const_mul (c ^ 2))]
  refine integral_nonneg fun q ↦ ?_
  have : (f q.1 - f q.2) * (f q.1 - f q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2 +
      2 * c * ((f q.1 - f q.2) * (g q.1 - g q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) +
      c ^ 2 * ((g q.1 - g q.2) * (g q.1 - g q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
      ((f q.1 - f q.2) + c * (g q.1 - g q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
    ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)

private lemma mem_dirichletDomain_sub {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hg : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ f x - g x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hψ hκ
  have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ
  refine ((hf.2.add hg.2).const_mul 2).mono'
    (((((hf.1.sub hg.1).comp measurable_fst).sub
      ((hf.1.sub hg.1).comp measurable_snd)).pow_const 2).mul hJ_meas).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))]
  have : ((f q.1 - g q.1) - (f q.2 - g q.2)) ^ 2 ≤
      2 * ((f q.1 - f q.2) ^ 2 + (g q.1 - g q.2) ^ 2) := by
    nlinarith [sq_nonneg ((f q.1 - f q.2) + (g q.1 - g q.2))]
  have h := mul_le_mul_of_nonneg_right this (hJ_nn q.1 q.2)
  dsimp only [Pi.add_apply]
  linarith

private lemma nonlocalDirichletForm_sub_left {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : f₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hf₂ : f₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hg : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ f₁ x - f₂ x) g =
      nonlocalEuclideanDirichletForm β α ψ κ D f₁ g -
        nonlocalEuclideanDirichletForm β α ψ κ D f₂ g := by
  have hsub := mem_dirichletDomain_sub hψ hκ hf₁ hf₂
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hsub hg,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf₁ hg,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf₂ hg,
    ← integral_sub
      (integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hf₁ hg)
      (integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hf₂ hg)]
  exact integral_congr_ae (ae_of_all _ fun q ↦ by ring)

private lemma nonlocalDirichletForm_sub_right {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hg₁ : g₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hg₂ : g₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D f (fun x ↦ g₁ x - g₂ x) =
      nonlocalEuclideanDirichletForm β α ψ κ D f g₁ -
        nonlocalEuclideanDirichletForm β α ψ κ D f g₂ := by
  have hsub := mem_dirichletDomain_sub hψ hκ hg₁ hg₂
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf hsub,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf hg₁,
    nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hf hg₂,
    ← integral_sub
      (integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hf hg₁)
      (integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hf hg₂)]
  exact integral_congr_ae (ae_of_all _ fun q ↦ by ring)

private lemma abs_sqrt_nonlocalDirichletForm_sub_le {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hg : g ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    |Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D f f) -
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D g g)| ≤
      Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D
        (fun x ↦ f x - g x) (fun x ↦ f x - g x)) := by
  have hstep : ∀ {u v : EuclideanSpace ℝ (Fin d) → ℝ},
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D →
      v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D →
      Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D u u) ≤
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D
          (fun x ↦ u x - v x) (fun x ↦ u x - v x)) +
          Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v) := by
    intro u v hu hv
    have huv := mem_dirichletDomain_sub hψ hκ hu hv
    have hcs := (le_abs_self _).trans (nonlocalDirichletForm_cauchySchwarz hψ hκ huv hv)
    have hnn1 := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ D (fun x ↦ u x - v x)
    have hnn2 := nonlocalEuclideanDirichletForm_self_nonneg hψ hκ D v
    have hexp : nonlocalEuclideanDirichletForm β α ψ κ D u u =
        nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ u x - v x) (fun x ↦ u x - v x) +
          2 * nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ u x - v x) v +
          nonlocalEuclideanDirichletForm β α ψ κ D v v := by
      have h1 := nonlocalDirichletForm_sub_left hψ hκ hu hv hv
      have h2 := nonlocalDirichletForm_sub_right hψ hκ huv hu hv
      have h3 := nonlocalDirichletForm_sub_left hψ hκ hu hv hu
      have hsym : nonlocalEuclideanDirichletForm β α ψ κ D u v =
          nonlocalEuclideanDirichletForm β α ψ κ D v u := by
        rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hv,
          nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hv hu]
        exact integral_congr_ae (ae_of_all _ fun q ↦ by ring)
      linarith
    have hsq : nonlocalEuclideanDirichletForm β α ψ κ D u u ≤
        (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D
          (fun x ↦ u x - v x) (fun x ↦ u x - v x)) +
          Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ D v v)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hsymm_sub :
      nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ g x - f x) (fun x ↦ g x - f x) =
      nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ f x - g x) (fun x ↦ f x - g x) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ (mem_dirichletDomain_sub hψ hκ hg hf)
        (mem_dirichletDomain_sub hψ hκ hg hf),
      nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ (mem_dirichletDomain_sub hψ hκ hf hg)
        (mem_dirichletDomain_sub hψ hκ hf hg)]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by ring)
  rw [abs_sub_le_iff]
  have h2 := hstep hg hf
  rw [hsymm_sub] at h2
  exact ⟨by linarith [hstep hf hg], by linarith⟩

end BilinearStructure

/-! ### 2. Radial Lipschitz Mollifier and $L^2$ Translation Continuity -/

section RadialMollification

private noncomputable def radialTent {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (1 - ‖z‖ / ε)

private noncomputable def radialTentNorm (d : ℕ) (ε : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), radialTent ε z

private noncomputable def radialMollifier {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (radialTentNorm d ε)⁻¹ * radialTent ε z

private noncomputable def mollify {d : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), f (x - z) * radialMollifier ε z

private lemma radialTent_nonneg {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialTent ε z := le_max_left _ _

private lemma radialTent_le_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d)) :
    radialTent ε z ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ ‖z‖ / ε := div_nonneg (norm_nonneg z) hε.le
  linarith

private lemma radialTent_eq_zero_of_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ε ≤ ‖z‖) : radialTent ε z = 0 := by
  dsimp only [radialTent]
  have h1 : 1 ≤ ‖z‖ / ε := (one_le_div hε).mpr hz
  exact max_eq_left (by linarith)

private lemma lipschitzWith_radialTent {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ (radialTent (d := d) ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  dsimp only [radialTent, NNReal.coe_mk]
  rw [Real.dist_eq]
  have h1 : |max (0 : ℝ) (1 - ‖x‖ / ε) - max (0 : ℝ) (1 - ‖y‖ / ε)| ≤
      |(1 - ‖x‖ / ε) - (1 - ‖y‖ / ε)| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  have h2 : |(1 - ‖x‖ / ε) - (1 - ‖y‖ / ε)| = ε⁻¹ * |‖x‖ - ‖y‖| := by
    rw [show (1 - ‖x‖ / ε) - (1 - ‖y‖ / ε) = -(ε⁻¹ * (‖x‖ - ‖y‖)) by field_simp [hε.ne']; ring,
      abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y)
    (inv_nonneg.mpr hε.le)))

private lemma hasCompactSupport_radialTent {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialTent (d := d) ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun z hz ↦ ?_
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact hz (radialTent_eq_zero_of_le hε hnot.le)

private lemma radialTentNorm_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < radialTentNorm d ε := by
  have hint : Integrable (radialTent (d := d) ε) volume :=
    (lipschitzWith_radialTent hε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialTent hε)
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2)) :=
    Metric.measure_ball_pos volume 0 (half_pos hε)
  have hball_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2)) < ⊤ :=
    measure_ball_lt_top
  have hreal_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2)) :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt.ne
  have hle : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2)) ≤
      radialTentNorm d ε := by
    have h1 : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2)) =
        ∫ _z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2), (1 / 2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    have h2 : ∫ _z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2), (1 / 2 : ℝ) ≤
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ε / 2), radialTent ε z := by
      refine setIntegral_mono_on (integrableOn_const hball_lt.ne) hint.integrableOn
        Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      have : ‖z‖ / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
      exact (le_max_right _ _).trans' (by linarith)
    exact h2.trans (setIntegral_le_integral hint (ae_of_all _ fun z ↦ radialTent_nonneg ε z))
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hreal_pos]

private lemma radialMollifier_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ radialMollifier ε z :=
  mul_nonneg (inv_nonneg.mpr (radialTentNorm_pos hε).le) (radialTent_nonneg ε z)

private lemma radialMollifier_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) : radialMollifier ε z ≤ (radialTentNorm d ε)⁻¹ :=
  mul_le_of_le_one_right (inv_nonneg.mpr (radialTentNorm_pos hε).le) (radialTent_le_one hε z)

private lemma radialMollifier_eq_zero_of_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ε ≤ ‖z‖) : radialMollifier ε z = 0 := by
  dsimp only [radialMollifier]
  rw [radialTent_eq_zero_of_le hε hz, mul_zero]

private lemma integral_radialMollifier {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z : EuclideanSpace ℝ (Fin d), radialMollifier ε z = 1 := by
  dsimp only [radialMollifier]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (radialTentNorm_pos hε).ne'

private lemma continuous_radialMollifier {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (radialMollifier (d := d) ε) :=
  continuous_const.mul (lipschitzWith_radialTent hε).continuous

private lemma integrable_radialMollifier {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (radialMollifier (d := d) ε) volume :=
  ((lipschitzWith_radialTent hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_radialTent hε)).const_mul _

private lemma lipschitzWith_radialMollifier {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ≥0, LipschitzWith L (radialMollifier (d := d) ε) := by
  let L : ℝ≥0 := ⟨(radialTentNorm d ε)⁻¹ * ε⁻¹,
    mul_nonneg (inv_nonneg.mpr (radialTentNorm_pos hε).le) (inv_nonneg.mpr hε.le)⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (radialMollifier ε x) (radialMollifier ε y) ≤
    ((radialTentNorm d ε)⁻¹ * ε⁻¹) * dist x y
  dsimp only [radialMollifier]
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (radialTentNorm_pos hε)), mul_assoc]
  have h := (lipschitzWith_radialTent hε).dist_le_mul x y
  rw [Real.dist_eq] at h
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (radialTentNorm_pos hε).le)

private lemma sq_integral_mul_le_of_prob {d : ℕ} {ρ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume) (hρ_one : ∫ z, ρ z = 1)
    (hh_int : Integrable (fun z ↦ h z * ρ z) volume)
    (hh2_int : Integrable (fun z ↦ h z ^ 2 * ρ z) volume) :
    (∫ z, h z * ρ z) ^ 2 ≤ ∫ z, h z ^ 2 * ρ z := by
  let c : ℝ := ∫ z, h z * ρ z
  have hexp : 0 ≤ ∫ z, (h z - c) ^ 2 * ρ z :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hρ_nn z)
  have hsub : Integrable (fun z ↦ h z ^ 2 * ρ z - 2 * c * (h z * ρ z)) volume :=
    hh2_int.sub (hh_int.const_mul (2 * c))
  have h1 : ∫ z, (h z - c) ^ 2 * ρ z =
      (∫ z, h z ^ 2 * ρ z) - 2 * c * (∫ z, h z * ρ z) + c ^ 2 * (∫ z, ρ z) := by
    rw [← integral_const_mul (2 * c), ← integral_const_mul (c ^ 2),
      ← integral_sub hh2_int (hh_int.const_mul (2 * c)),
      ← integral_add hsub (hρ_int.const_mul (c ^ 2))]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  rw [h1, hρ_one] at hexp
  dsimp only [c] at hexp
  linarith

private lemma integrable_of_sq_integrable_hasCompactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume) (hf_supp : HasCompactSupport f) :
    Integrable f volume := by
  have hK_lt : volume (tsupport f) < ⊤ := hf_supp.measure_lt_top
  have hind : Integrable ((tsupport f).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr (integrableOn_const hK_lt.ne)
  refine (hind.add hf2).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  by_cases hx : x ∈ tsupport f
  · rw [Set.indicator_of_mem hx]
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, abs_zero, Set.indicator_of_notMem hx, sq]
    norm_num

private lemma mollify_eq_conv {d : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mollify ε f x = ∫ y, f y * radialMollifier ε (x - y) := by
  dsimp only [mollify]
  have h := integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin d) ↦ f y * radialMollifier ε (x - y)) volume x
  simpa only [sub_sub_cancel] using h

private lemma lipschitzWith_mollify {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : Integrable f volume) :
    ∃ L : ℝ≥0, LipschitzWith L (mollify ε f) := by
  obtain ⟨Lρ, hLρ⟩ := lipschitzWith_radialMollifier (d := d) hε
  let M : ℝ := ∫ y, |f y|
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let L : ℝ≥0 := ⟨(Lρ : ℝ) * M, mul_nonneg Lρ.coe_nonneg hM⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  change dist (mollify ε f x₁) (mollify ε f x₂) ≤ ((Lρ : ℝ) * M) * dist x₁ x₂
  rw [Real.dist_eq, mollify_eq_conv, mollify_eq_conv]
  have hint_x : ∀ x, Integrable (fun y ↦ f y * radialMollifier ε (x - y)) volume := fun x ↦ by
    refine (hf_int.norm.const_mul (radialTentNorm d ε)⁻¹).mono'
      (hf_int.aestronglyMeasurable.mul
        ((hLρ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (radialMollifier_nonneg hε (x - y)), mul_comm]
    exact mul_le_mul_of_nonneg_right (radialMollifier_le hε (x - y)) (abs_nonneg _)
  rw [← integral_sub (hint_x x₁) (hint_x x₂)]
  calc |∫ y, (f y * radialMollifier ε (x₁ - y) - f y * radialMollifier ε (x₂ - y))|
      ≤ ∫ y, ‖f y * radialMollifier ε (x₁ - y) - f y * radialMollifier ε (x₂ - y)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, (Lρ : ℝ) * dist x₁ x₂ * |f y| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hf_int.abs.const_mul _) (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hlip := hLρ.dist_le_mul (x₁ - y) (x₂ - y)
        rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm] at hlip
        have := mul_le_mul_of_nonneg_left hlip (abs_nonneg (f y))
        linarith
    _ = (Lρ : ℝ) * M * dist x₁ x₂ := by
        rw [integral_const_mul]; dsimp only [M]; ring

private lemma tsupport_mollify_subset {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (mollify ε f) ∧
      tsupport (mollify ε f) ⊆ Metric.cthickening ε (tsupport f) := by
  have hcomp : IsCompact (Metric.cthickening ε (tsupport f)) :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hf_supp.isBounded.cthickening)
  have hsub : Function.support (mollify ε f) ⊆ Metric.cthickening ε (tsupport f) := fun x hx ↦ by
    by_contra hnot
    refine hx ?_
    dsimp only [mollify]
    have hzero : ∀ z, f (x - z) * radialMollifier ε z = 0 := fun z ↦ by
      by_cases hz : ε ≤ ‖z‖
      · rw [radialMollifier_eq_zero_of_le hε hz, mul_zero]
      · push Not at hz
        have hnotmem : x - z ∉ tsupport f := fun hmem ↦ by
          refine hnot (Metric.mem_cthickening_iff.mpr ?_)
          have hdist : dist x (x - z) = ‖z‖ := by rw [dist_eq_norm, sub_sub_cancel]
          exact (Metric.infEDist_le_edist_of_mem hmem).trans
            (by rw [edist_dist, hdist]; exact ENNReal.ofReal_le_ofReal hz.le)
        rw [image_eq_zero_of_notMem_tsupport hnotmem, zero_mul]
    simp [hzero]
  exact ⟨HasCompactSupport.of_support_subset_isCompact hcomp hsub,
    closure_minimal hsub Metric.isClosed_cthickening⟩

/-- Universal $L^2$-continuity of translation on any proper normed space with a regular
right-translation-invariant measure (used for both $\mathbb{R}^d$ and $\mathbb{R}^d \times
\mathbb{R}^d$). -/
private lemma l2_translation_tendsto {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.Regular] [μ.IsAddRightInvariant]
    {g : E → ℝ} (hg_meas : Measurable g) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    ∀ η > 0, ∃ δ > 0, ∀ z : E, ‖z‖ < δ →
      ∫ x, (g (x - z) - g x) ^ 2 ∂μ ≤ η := by
  intro η hη
  have hmem : MemLp g (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg2
  obtain ⟨φ, hφ_supp, hφ_approx, hφ_cont, hφ_mem⟩ :=
    hmem.exists_hasCompactSupport_integral_rpow_sub_le zero_lt_two (ε := η / 9) (by positivity)
  have hφ_sub_sq : ∫ x, (g x - φ x) ^ 2 ∂μ ≤ η / 9 := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hφ_approx
  have hφ_unif : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  let K : Set E := Metric.cthickening 1 (tsupport φ)
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hφ_supp.isBounded.cthickening)
  have hK_lt : μ K < ⊤ := hK_comp.measure_lt_top
  let γ : ℝ := Real.sqrt (η / (9 * (μ.real K + 1)))
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hφ_unif γ hγ_pos
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := hz.trans_le (min_le_right _ _)
  have hz0 : ‖z‖ < δ₀ := hz.trans_le (min_le_left _ _)
  have hφ_sq : Integrable (fun x ↦ φ x ^ 2) μ := by
    rw [ENNReal.ofReal_ofNat] at hφ_mem
    exact (memLp_two_iff_integrable_sq hφ_cont.measurable.aestronglyMeasurable).mp hφ_mem
  have hdiff_int := integrable_sub_sq hg_meas hφ_cont.measurable hg2 hφ_sq
  have hshift_int : Integrable (fun x ↦ (g (x - z) - φ (x - z)) ^ 2) μ :=
    hdiff_int.comp_sub_right z
  have hshift_eq : ∫ x, (g (x - z) - φ (x - z)) ^ 2 ∂μ = ∫ x, (g x - φ x) ^ 2 ∂μ :=
    integral_sub_right_eq_self (fun x ↦ (g x - φ x) ^ 2) z
  have hφ_shift_m : Measurable (fun x ↦ φ (x - z)) :=
    (hφ_cont.comp (continuous_id.sub continuous_const)).measurable
  have hφ_shift_int := integrable_sub_sq hφ_shift_m hφ_cont.measurable
    (hφ_sq.comp_sub_right z) hφ_sq
  have hφ_shift_le : ∫ x, (φ (x - z) - φ x) ^ 2 ∂μ ≤ η / 9 := by
    have hsupp_K : ∀ x ∉ K, (φ (x - z) - φ x) ^ 2 = 0 := fun x hx ↦ by
      have hx1 : x ∉ tsupport φ := fun hmem ↦ hx (Metric.self_subset_cthickening (tsupport φ) hmem)
      have hx2 : x - z ∉ tsupport φ := fun hmem ↦ by
        refine hx (Metric.mem_cthickening_iff.mpr ?_)
        have hdist : dist x (x - z) = ‖z‖ := by rw [dist_eq_norm, sub_sub_cancel]
        exact (Metric.infEDist_le_edist_of_mem hmem).trans
          (by rw [edist_dist, hdist]; exact ENNReal.ofReal_le_ofReal hz1.le)
      rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2, sub_self,
        zero_pow two_ne_zero]
    have hind_int : Integrable (K.indicator (fun _ ↦ γ ^ 2)) μ :=
      (integrable_indicator_iff Metric.isClosed_cthickening.measurableSet).mpr
        (integrableOn_const hK_lt.ne)
    calc ∫ x, (φ (x - z) - φ x) ^ 2 ∂μ
        ≤ ∫ x, K.indicator (fun _ ↦ γ ^ 2) x ∂μ := by
          refine integral_mono hφ_shift_int hind_int fun x ↦ ?_
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]
            have hdist : dist (x - z) x < δ₀ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz0
            have hlt := hδ₀ hdist
            rw [Real.dist_eq] at hlt
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
          · rw [Set.indicator_of_notMem hx, hsupp_K x hx]
      _ = μ.real K * γ ^ 2 := by
          rw [integral_indicator Metric.isClosed_cthickening.measurableSet,
            setIntegral_const, smul_eq_mul]
      _ = μ.real K * (η / (9 * (μ.real K + 1))) := by
          dsimp only [γ]; rw [Real.sq_sqrt (by positivity)]
      _ ≤ η / 9 := by
          have hpos : 0 < μ.real K + 1 := by positivity
          have hdiv : μ.real K / (μ.real K + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
          have : μ.real K * (η / (9 * (μ.real K + 1))) =
              (μ.real K / (μ.real K + 1)) * (η / 9) := by field_simp [hpos.ne']
          rw [this]
          exact mul_le_of_le_one_left (by positivity) hdiv
  have hg_shift_m : Measurable (fun x ↦ g (x - z)) :=
    hg_meas.comp (measurable_id.sub measurable_const)
  have hg_shift_int := integrable_sub_sq hg_shift_m hg_meas (hg2.comp_sub_right z) hg2
  have hφg_int : Integrable (fun x ↦ (φ x - g x) ^ 2) μ :=
    hdiff_int.congr (ae_of_all _ fun x ↦ by ring)
  have h12_int : Integrable (fun x ↦ (g (x - z) - φ (x - z)) ^ 2 + (φ (x - z) - φ x) ^ 2) μ :=
    hshift_int.add hφ_shift_int
  have h123_int : Integrable (fun x ↦
      (g (x - z) - φ (x - z)) ^ 2 + (φ (x - z) - φ x) ^ 2 + (φ x - g x) ^ 2) μ :=
    h12_int.add hφg_int
  calc ∫ x, (g (x - z) - g x) ^ 2 ∂μ
      ≤ ∫ x, 3 * ((g (x - z) - φ (x - z)) ^ 2 + (φ (x - z) - φ x) ^ 2 + (φ x - g x) ^ 2) ∂μ := by
        refine integral_mono hg_shift_int (h123_int.const_mul 3) fun x ↦ ?_
        have hdecomp : g (x - z) - g x =
            (g (x - z) - φ (x - z)) + (φ (x - z) - φ x) + (φ x - g x) := by ring
        rw [hdecomp]
        nlinarith [sq_nonneg ((g (x - z) - φ (x - z)) - (φ (x - z) - φ x)),
          sq_nonneg ((g (x - z) - φ (x - z)) - (φ x - g x)),
          sq_nonneg ((φ (x - z) - φ x) - (φ x - g x))]
    _ = 3 * ((∫ x, (g (x - z) - φ (x - z)) ^ 2 ∂μ) +
          (∫ x, (φ (x - z) - φ x) ^ 2 ∂μ) + ∫ x, (g x - φ x) ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add h12_int hφg_int, integral_add hshift_int hφ_shift_int]
        have heq : ∫ x, (φ x - g x) ^ 2 ∂μ = ∫ x, (g x - φ x) ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        rw [heq]
    _ ≤ η := by linarith [hshift_eq, hφ_sub_sq, hφ_shift_le]

private lemma tendsto_l2_mollify {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf2 : Integrable (fun x ↦ f x ^ 2) volume)
    (hf_supp : HasCompactSupport f) :
    ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      ∫ x, (mollify ε f x - f x) ^ 2 ≤ η := by
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := l2_translation_tendsto (μ := volume) hf_meas hf2 η hη
  refine ⟨δ, hδ_pos, fun ε hε ↦ ?_⟩
  have hρ_int := integrable_radialMollifier (d := d) hε.1
  have hρ_one := integral_radialMollifier (d := d) hε.1
  have hρ_nn := radialMollifier_nonneg (d := d) hε.1
  have hρ_meas : Measurable (radialMollifier (d := d) ε) :=
    (continuous_radialMollifier hε.1).measurable
  have hf_int := integrable_of_sq_integrable_hasCompactSupport hf_meas hf2 hf_supp
  obtain ⟨Lm, hLm⟩ := lipschitzWith_mollify hε.1 hf_int
  have hm_supp := (tsupport_mollify_subset hε.1 hf_supp).1
  have hm2 : Integrable (fun x ↦ mollify ε f x ^ 2) volume :=
    (hLm.continuous.pow 2).integrable_of_hasCompactSupport
      (hm_supp.comp_left (zero_pow two_ne_zero))
  have hsub2 := integrable_sub_sq hLm.continuous.measurable hf_meas hm2 hf2
  have hint_z2 : ∀ x, Integrable (fun z ↦ (f (x - z) - f x) ^ 2 * radialMollifier ε z) volume :=
    fun x ↦ by
      have hf2_rev : Integrable (fun z ↦ f (x - z) ^ 2) volume := hf2.comp_sub_left x
      refine (((hf2_rev.const_mul (radialTentNorm d ε)⁻¹).add
          (hρ_int.const_mul (f x ^ 2))).const_mul 2).mono'
        ((((hf_meas.comp (measurable_const.sub measurable_id)).sub measurable_const).pow_const 2
          |>.mul hρ_meas).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn z))]
      have hsq : (f (x - z) - f x) ^ 2 ≤ 2 * (f (x - z) ^ 2 + f x ^ 2) := by
        nlinarith [sq_nonneg (f (x - z) + f x)]
      have h1 := mul_le_mul_of_nonneg_right hsq (hρ_nn z)
      have h2 := mul_le_mul_of_nonneg_left (radialMollifier_le hε.1 z) (sq_nonneg (f (x - z)))
      dsimp only [Pi.add_apply]
      linarith
  have hpt : ∀ x, (mollify ε f x - f x) ^ 2 ≤
      ∫ z, (f (x - z) - f x) ^ 2 * radialMollifier ε z := fun x ↦ by
    have hf_shift : Integrable (fun z ↦ f (x - z) * radialMollifier ε z) volume := by
      refine ((hf_int.comp_sub_left x).norm.const_mul (radialTentNorm d ε)⁻¹).mono'
        ((hf_meas.comp (measurable_const.sub measurable_id)).mul hρ_meas).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z), Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (radialMollifier_le hε.1 z) (abs_nonneg _)
    have hconst_int : Integrable (fun z ↦ f x * radialMollifier ε z) volume :=
      hρ_int.const_mul (f x)
    have hrew : mollify ε f x - f x = ∫ z, (f (x - z) - f x) * radialMollifier ε z := by
      dsimp only [mollify]
      have hfx : f x = ∫ z : EuclideanSpace ℝ (Fin d), f x * radialMollifier ε z := by
        rw [integral_const_mul, hρ_one, mul_one]
      conv_lhs => rw [hfx]
      rw [← integral_sub hf_shift hconst_int]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [hrew]
    have hh_int : Integrable (fun z ↦ (f (x - z) - f x) * radialMollifier ε z) volume :=
      (hf_shift.sub hconst_int).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    exact sq_integral_mul_le_of_prob hρ_nn hρ_int hρ_one hh_int (hint_z2 x)
  have hof : ENNReal.ofReal (∫ x, (mollify ε f x - f x) ^ 2) ≤ ENNReal.ofReal η := by
    rw [ofReal_integral_eq_lintegral_ofReal hsub2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hmeas_xz : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((f (q.1 - q.2) - f q.1) ^ 2 * radialMollifier ε q.2)) :=
      ENNReal.measurable_ofReal.comp
        ((((hf_meas.comp (measurable_fst.sub measurable_snd)).sub
          (hf_meas.comp measurable_fst)).pow_const 2).mul (hρ_meas.comp measurable_snd))
    calc ∫⁻ x, ENNReal.ofReal ((mollify ε f x - f x) ^ 2)
        ≤ ∫⁻ x, ENNReal.ofReal (∫ z, (f (x - z) - f x) ^ 2 * radialMollifier ε z) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x)
      _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((f (x - z) - f x) ^ 2 * radialMollifier ε z) :=
          lintegral_congr fun x ↦ ofReal_integral_eq_lintegral_ofReal (hint_z2 x)
            (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (hρ_nn z))
      _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal ((f (x - z) - f x) ^ 2 * radialMollifier ε z) :=
          lintegral_lintegral_swap hmeas_xz.aemeasurable
      _ ≤ ∫⁻ z, ENNReal.ofReal (radialMollifier ε z) * ENNReal.ofReal η := by
          refine lintegral_mono fun z ↦ ?_
          have hmul : ∀ x, ENNReal.ofReal ((f (x - z) - f x) ^ 2 * radialMollifier ε z) =
              ENNReal.ofReal (radialMollifier ε z) * ENNReal.ofReal ((f (x - z) - f x) ^ 2) :=
            fun x ↦ by rw [mul_comm, ENNReal.ofReal_mul (hρ_nn z)]
          simp_rw [hmul]
          have hmx : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal ((f (x - z) - f x) ^ 2)) :=
            ENNReal.measurable_ofReal.comp
              (((hf_meas.comp (measurable_id.sub measurable_const)).sub hf_meas).pow_const 2)
          rw [lintegral_const_mul _ hmx]
          by_cases hz : ε ≤ ‖z‖
          · rw [radialMollifier_eq_zero_of_le hε.1 hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · push Not at hz
            have hf_shift_m : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x - z)) :=
              hf_meas.comp (measurable_id.sub measurable_const)
            have hshift_int := integrable_sub_sq hf_shift_m hf_meas (hf2.comp_sub_right z) hf2
            rw [← ofReal_integral_eq_lintegral_ofReal hshift_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
            gcongr
            exact hδ z (hz.trans hε.2)
      _ = ENNReal.ofReal η := by
          have hρ_ofReal_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (radialMollifier ε z)) := ENNReal.measurable_ofReal.comp hρ_meas
          rw [lintegral_mul_const _ hρ_ofReal_m,
            ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn), hρ_one,
            ENNReal.ofReal_one, one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp hof

private lemma tendsto_dirichletForm_mollify {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_dom : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume)
    (hf_supp : HasCompactSupport f) :
    ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ mollify ε f x - f x) (fun x ↦ mollify ε f x - f x) ≤ η := by
  intro η hη
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃_pos : 0 < L₃ := hκ.L₃_pos
  have hψ := hadm.hasTemperingProfile
  have hj_nn : ∀ r, 0 ≤ stableLikeRadialProfile β d α ψ r :=
    stableLikeRadialProfile_nonneg d α hψ
  let μ₂ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := volume.prod volume
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (f q.1 - f q.2) * Real.sqrt (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
  have hg_meas : Measurable g :=
    ((hf_dom.1.comp measurable_fst).sub (hf_dom.1.comp measurable_snd)).mul
      (Real.continuous_sqrt.measurable.comp
        ((measurable_stableLikeRadialProfile d α hψ).comp
          (continuous_fst.sub continuous_snd).norm.measurable))
  have hg2 : Integrable (fun q ↦ g q ^ 2) μ₂ := by
    have hf_univ := hf_dom.2
    rw [Set.univ_prod_univ, integrableOn_univ] at hf_univ
    refine (hf_univ.const_mul L₃).mono' (hg_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [g]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hj_nn _)]
    have hbd := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).1
    have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg (f q.1 - f q.2))
    have hmul2 := mul_le_mul_of_nonneg_left hmul hL₃_pos.le
    have hcancel : L₃ * ((f q.1 - f q.2) ^ 2 * (L₃⁻¹ *
        stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)) =
        (f q.1 - f q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ := by
      field_simp [hL₃_pos.ne']
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    l2_translation_tendsto (μ := volume.prod volume) hg_meas hg2 (η / L₃) (by positivity)
  refine ⟨δ, hδ_pos, fun ε hε ↦ ?_⟩
  have hρ_int := integrable_radialMollifier (d := d) hε.1
  have hρ_one := integral_radialMollifier (d := d) hε.1
  have hρ_nn := radialMollifier_nonneg (d := d) hε.1
  have hρ_meas : Measurable (radialMollifier (d := d) ε) :=
    (continuous_radialMollifier hε.1).measurable
  have hf_int := integrable_of_sq_integrable_hasCompactSupport hf_dom.1 hf2 hf_supp
  obtain ⟨Lm, hLm⟩ := lipschitzWith_mollify hε.1 hf_int
  have hm_supp := (tsupport_mollify_subset hε.1 hf_supp).1
  have hm_dom : mollify ε f ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hm_supp hLm
  have hsub_dom := mem_dirichletDomain_sub hψ hadm.hasEllipticHolderJumpCoeff hm_dom hf_dom
  have hJ_nn := stableLikeJumpKernel_nonneg hψ hadm.hasEllipticHolderJumpCoeff
  have hint_z : ∀ x, Integrable (fun z ↦ f (x - z) * radialMollifier ε z) volume := fun x ↦ by
    refine ((hf_int.comp_sub_left x).norm.const_mul (radialTentNorm d ε)⁻¹).mono'
      ((hf_dom.1.comp (measurable_const.sub measurable_id)).mul hρ_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z), Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (radialMollifier_le hε.1 z) (abs_nonneg _)
  have hint_z2_pair : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Integrable (fun z ↦ ((f (q.1 - z) - f (q.2 - z)) - (f q.1 - f q.2)) ^ 2 *
        radialMollifier ε z) volume := fun q ↦ by
    have h1 := (hf2.comp_sub_left q.1).const_mul (radialTentNorm d ε)⁻¹
    have h2 := (hf2.comp_sub_left q.2).const_mul (radialTentNorm d ε)⁻¹
    have h3 := hρ_int.const_mul ((f q.1 - f q.2) ^ 2)
    refine (((h1.add h2).const_mul 4).add (h3.const_mul 2)).mono'
      ((((((hf_dom.1.comp (measurable_const.sub measurable_id)).sub
        (hf_dom.1.comp (measurable_const.sub measurable_id))).sub measurable_const).pow_const 2).mul
          hρ_meas).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn z))]
    have hsq : ((f (q.1 - z) - f (q.2 - z)) - (f q.1 - f q.2)) ^ 2 ≤
        4 * (f (q.1 - z) ^ 2 + f (q.2 - z) ^ 2) + 2 * (f q.1 - f q.2) ^ 2 := by
      have ha : (f (q.1 - z) - f (q.2 - z)) ^ 2 ≤ 2 * (f (q.1 - z) ^ 2 + f (q.2 - z) ^ 2) := by
        nlinarith [sq_nonneg (f (q.1 - z) + f (q.2 - z))]
      nlinarith [sq_nonneg ((f (q.1 - z) - f (q.2 - z)) + (f q.1 - f q.2))]
    have hm := mul_le_mul_of_nonneg_right hsq (hρ_nn z)
    have hr := radialMollifier_le hε.1 z
    have h1' := mul_le_mul_of_nonneg_left hr (sq_nonneg (f (q.1 - z)))
    have h2' := mul_le_mul_of_nonneg_left hr (sq_nonneg (f (q.2 - z)))
    dsimp only [Pi.add_apply]
    linarith
  have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
      L₃ * ∫ z, (g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z := fun q ↦ by
    have hsub12 : Integrable (fun z ↦
        f (q.1 - z) * radialMollifier ε z - f (q.2 - z) * radialMollifier ε z) volume :=
      (hint_z q.1).sub (hint_z q.2)
    have hrew : (mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2) =
        ∫ z, ((f (q.1 - z) - f (q.2 - z)) - (f q.1 - f q.2)) * radialMollifier ε z := by
      dsimp only [mollify]
      have hconst : f q.1 - f q.2 =
          ∫ z : EuclideanSpace ℝ (Fin d), (f q.1 - f q.2) * radialMollifier ε z := by
        rw [integral_const_mul, hρ_one, mul_one]
      have hlhs : (∫ z, f (q.1 - z) * radialMollifier ε z) - f q.1 -
          ((∫ z, f (q.2 - z) * radialMollifier ε z) - f q.2) =
          ((∫ z, f (q.1 - z) * radialMollifier ε z) - ∫ z, f (q.2 - z) * radialMollifier ε z) -
            (f q.1 - f q.2) := by ring
      conv_lhs => rw [hlhs, hconst]
      rw [← integral_sub (hint_z q.1) (hint_z q.2),
        ← integral_sub hsub12 (hρ_int.const_mul (f q.1 - f q.2))]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    have hh_int : Integrable (fun z ↦ ((f (q.1 - z) - f (q.2 - z)) - (f q.1 - f q.2)) *
        radialMollifier ε z) volume :=
      (hsub12.sub (hρ_int.const_mul (f q.1 - f q.2))).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    have hjensen := sq_integral_mul_le_of_prob hρ_nn hρ_int hρ_one hh_int (hint_z2_pair q)
    rw [← hrew] at hjensen
    have hJ_le := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2
    have hmul_j : ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        L₃ * (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ *
          ∫ z, ((f (q.1 - z) - f (q.2 - z)) - (f q.1 - f q.2)) ^ 2 * radialMollifier ε z) := by
      calc ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2
          ≤ ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
            (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
            mul_le_mul_of_nonneg_left hJ_le (sq_nonneg _)
        _ = L₃ * (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ *
              ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2) := by ring
        _ ≤ L₃ * (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ *
              ∫ z, ((f (q.1 - z) - f (q.2 - z)) - (f q.1 - f q.2)) ^ 2 * radialMollifier ε z) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hjensen (hj_nn _)) hL₃_pos.le
    refine hmul_j.trans_eq ?_
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [g, Prod.fst_sub, Prod.snd_sub]
    have hnorm : ‖q.1 - z - (q.2 - z)‖ = ‖q.1 - q.2‖ := by rw [sub_sub_sub_cancel_right]
    rw [hnorm, ← mul_sub_right_distrib, mul_pow, Real.sq_sqrt (hj_nn _)]
    ring
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hadm.hasEllipticHolderJumpCoeff
      hsub_dom hsub_dom,
    Set.univ_prod_univ, setIntegral_univ]
  have hsq_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) *
        ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂μ₂ =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂μ₂ := by
    simp_rw [sq]
  rw [hsq_eq]
  have hint_sub : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2) μ₂ := by
    have h := hsub_dom.2
    rw [Set.univ_prod_univ, integrableOn_univ] at h
    exact h
  have hof : ENNReal.ofReal (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂μ₂) ≤ ENNReal.ofReal η := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sub
      (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))]
    have hint_gz : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Integrable (fun z ↦ (g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z) volume := fun q ↦ by
      refine ((hint_z2_pair q).const_mul (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)).congr
        (ae_of_all _ fun z ↦ ?_)
      dsimp only [g, Prod.fst_sub, Prod.snd_sub]
      have hnorm : ‖q.1 - z - (q.2 - z)‖ = ‖q.1 - q.2‖ := by rw [sub_sub_sub_cancel_right]
      rw [hnorm, ← mul_sub_right_distrib, mul_pow, Real.sq_sqrt (hj_nn _)]
      ring
    have hmeas_qz : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((g (p.1 - (p.2, p.2)) - g p.1) ^ 2 * radialMollifier ε p.2)) :=
      ENNReal.measurable_ofReal.comp
        ((((hg_meas.comp (measurable_fst.sub (measurable_snd.prodMk measurable_snd))).sub
          (hg_meas.comp measurable_fst)).pow_const 2).mul (hρ_meas.comp measurable_snd))
    calc ∫⁻ q, ENNReal.ofReal (((mollify ε f q.1 - f q.1) - (mollify ε f q.2 - f q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2) ∂μ₂
        ≤ ∫⁻ q, ENNReal.ofReal (L₃ * ∫ z, (g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z) ∂μ₂ :=
          lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hpt q)
      _ = ENNReal.ofReal L₃ * ∫⁻ q, ∫⁻ z,
            ENNReal.ofReal ((g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z) ∂volume ∂μ₂ := by
          have hrew : ∀ q, ENNReal.ofReal (L₃ * ∫ z, (g (q - (z, z)) - g q) ^ 2 *
              radialMollifier ε z) = ENNReal.ofReal L₃ *
                ∫⁻ z, ENNReal.ofReal ((g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z) :=
            fun q ↦ by
              rw [ENNReal.ofReal_mul hL₃_pos.le, ofReal_integral_eq_lintegral_ofReal (hint_gz q)
                (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (hρ_nn z))]
          simp_rw [hrew]
          exact lintegral_const_mul _ hmeas_qz.lintegral_prod_right'
      _ = ENNReal.ofReal L₃ * ∫⁻ z, ∫⁻ q,
            ENNReal.ofReal ((g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z) ∂μ₂ ∂volume := by
          congr 1
          exact lintegral_lintegral_swap hmeas_qz.aemeasurable
      _ ≤ ENNReal.ofReal L₃ * ∫⁻ z, ENNReal.ofReal (radialMollifier ε z) *
            ENNReal.ofReal (η / L₃) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦ ?_) (by simp)
          have hmul : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal ((g (q - (z, z)) - g q) ^ 2 * radialMollifier ε z) =
              ENNReal.ofReal (radialMollifier ε z) *
                ENNReal.ofReal ((g (q - (z, z)) - g q) ^ 2) :=
            fun q ↦ by rw [mul_comm, ENNReal.ofReal_mul (hρ_nn z)]
          simp_rw [hmul]
          have hmq : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal ((g (q - (z, z)) - g q) ^ 2)) :=
            ENNReal.measurable_ofReal.comp
              (((hg_meas.comp (measurable_id.sub measurable_const)).sub hg_meas).pow_const 2)
          rw [lintegral_const_mul _ hmq]
          by_cases hz : ε ≤ ‖z‖
          · rw [radialMollifier_eq_zero_of_le hε.1 hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · push Not at hz
            have hg_shift_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
                EuclideanSpace ℝ (Fin d) ↦ g (q - (z, z))) :=
              hg_meas.comp (measurable_id.sub measurable_const)
            have hshift_int := integrable_sub_sq hg_shift_m hg_meas
              (hg2.comp_sub_right (z, z)) hg2
            rw [← ofReal_integral_eq_lintegral_ofReal hshift_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
            gcongr
            have hnorm_zz : ‖(z, z)‖ < δ := by
              rw [Prod.norm_def, max_self]; exact hz.trans hε.2
            exact hδ (z, z) hnorm_zz
      _ = ENNReal.ofReal η := by
          have hρ_ofReal_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (radialMollifier ε z)) := ENNReal.measurable_ofReal.comp hρ_meas
          rw [lintegral_mul_const _ hρ_ofReal_m,
            ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn), hρ_one,
            ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hL₃_pos.le,
            mul_div_cancel₀ η hL₃_pos.ne']
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp hof

end RadialMollification

/-! ### 3. Compact-Support Approximating-Form Limit -/

section CompactSupportLimit

/-- Uniform upper bound $\mathcal{E}^D_h(f, f) \le \frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(f, f)$
for any compactly supported $f \in \mathcal{F}(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with
$\mathrm{supp}(f) \subseteq D$. -/
theorem approxDirichletForm_le_half_dirichletForm_of_compactSupport {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_dom : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hf_supp : HasCompactSupport f) (hf_sub : tsupport f ⊆ D)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume)
    {h : ℝ} (hh : 0 < h) :
    approxDirichletForm pD D h f f ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hf_supp.exists_cthickening_subset_open hD hf_sub
  have hf_int := integrable_of_sq_integrable_hasCompactSupport hf_dom.1 hf2 hf_supp
  suffices hsqrt : Real.sqrt (approxDirichletForm pD D h f f) ≤
      Real.sqrt ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f) by
    have h1 := approxDirichletForm_self_nonneg hp hh hf_dom.1 hf2.integrableOn
    have h2 : 0 ≤ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f :=
      mul_nonneg (by positivity) (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ f)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  have hη1 : 0 < h * τ ^ 2 / 8 := by positivity
  have hη2 : 0 < τ ^ 2 / 2 := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := tendsto_l2_mollify hf_dom.1 hf2 hf_supp (h * τ ^ 2 / 8) hη1
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    tendsto_dirichletForm_mollify hsys.admissible hf_dom hf2 hf_supp (τ ^ 2 / 2) hη2
  let ε : ℝ := min (min δ₁ δ₂) ε₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < δ₁ := by
    have : min (min δ₁ δ₂) ε₀ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε]; linarith
  have hε_lt2 : ε < δ₂ := by
    have : min (min δ₁ δ₂) ε₀ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε]; linarith
  have hε_le0 : ε ≤ ε₀ := by
    have : min (min δ₁ δ₂) ε₀ ≤ ε₀ := min_le_right _ _
    dsimp only [ε]; linarith
  obtain ⟨Lm, hLm⟩ := lipschitzWith_mollify hε_pos hf_int
  have hm_info := tsupport_mollify_subset hε_pos hf_supp
  have hm_sub : tsupport (mollify ε f) ⊆ D :=
    hm_info.2.trans ((Metric.cthickening_mono hε_le0 _).trans hε₀_sub)
  have hm_dom : mollify ε f ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ hm_info.1 hLm
  have hm2 : Integrable (fun x ↦ mollify ε f x ^ 2) volume :=
    (hLm.continuous.pow 2).integrable_of_hasCompactSupport
      (hm_info.1.comp_left (zero_pow two_ne_zero))
  have hlip_le := (approxDirichletForm_le_half_dirichletForm_of_lipschitz hsys hD hm_info.1 hLm
    hm_sub).1 h hh
  have hsub2 := integrable_sub_sq hLm.continuous.measurable hf_dom.1 hm2 hf2
  have hdiff_l2 : ∫ x in D, (mollify ε f x - f x) ^ 2 ≤ h * τ ^ 2 / 8 :=
    (setIntegral_le_integral hsub2 (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
      (hδ₁ ε ⟨hε_pos, hε_lt1⟩)
  have hdiff_Eh : Real.sqrt (approxDirichletForm pD D h (fun x ↦ mollify ε f x - f x)
      (fun x ↦ mollify ε f x - f x)) ≤ τ / 2 := by
    have hsub_m : Measurable (fun x ↦ mollify ε f x - f x) :=
      hLm.continuous.measurable.sub hf_dom.1
    have hle := approxDirichletForm_self_le_two_div_mul_l2 hp hh hsub_m hsub2.integrableOn
    have hle2 : approxDirichletForm pD D h (fun x ↦ mollify ε f x - f x)
        (fun x ↦ mollify ε f x - f x) ≤ (τ / 2) ^ 2 := by
      calc approxDirichletForm pD D h (fun x ↦ mollify ε f x - f x)
            (fun x ↦ mollify ε f x - f x)
          ≤ 2 * h⁻¹ * (h * τ ^ 2 / 8) :=
            hle.trans (mul_le_mul_of_nonneg_left hdiff_l2 (by positivity))
        _ = (τ / 2) ^ 2 := by field_simp [hh.ne']; ring
    exact (Real.sqrt_le_sqrt hle2).trans_eq (Real.sqrt_sq (by positivity))
  have hdiff_E : Real.sqrt ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ mollify ε f x - f x) (fun x ↦ mollify ε f x - f x)) ≤ τ / 2 := by
    have hle := hδ₂ ε ⟨hε_pos, hε_lt2⟩
    have hle2 : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ mollify ε f x - f x) (fun x ↦ mollify ε f x - f x) ≤ (τ / 2) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hle2).trans_eq (Real.sqrt_sq (by positivity))
  have htri_h := (abs_sub_le_iff.mp (abs_sqrt_approxDirichletForm_sub_le hp hh
    hLm.continuous.measurable hf_dom.1 hm2.integrableOn hf2.integrableOn)).2
  have htri_E := (abs_sub_le_iff.mp (abs_sqrt_nonlocalDirichletForm_sub_le hψ hκ hm_dom hf_dom)).1
  have hsqrt_half : Real.sqrt ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (mollify ε f) (mollify ε f)) -
      Real.sqrt ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f) ≤ τ / 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_sub]
    have hmul := mul_le_mul_of_nonneg_left htri_E (Real.sqrt_nonneg (1 / 2 : ℝ))
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmul
    exact hmul.trans hdiff_E
  have hlip_sqrt := Real.sqrt_le_sqrt hlip_le
  linarith

/-- Exact approximating-form limit $\lim_{h \downarrow 0} \mathcal{E}^D_h(w, \varphi) =
\frac{1}{2} \mathcal{E}_{\mathbb{R}^d}(w, \varphi)$ for compactly supported $w, \varphi \in
\mathcal{F}(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with supports inside an open set $D$. -/
theorem tendsto_approxDirichletForm_of_compactSupport {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {w φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hφ_dom : φ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw_supp : HasCompactSupport w) (hφ_supp : HasCompactSupport φ)
    (hw_sub : tsupport w ⊆ D) (hφ_sub : tsupport φ ⊆ D)
    (hw2 : Integrable (fun x ↦ w x ^ 2) volume)
    (hφ2 : Integrable (fun x ↦ φ x ^ 2) volume) :
    Tendsto (fun h ↦ approxDirichletForm pD D h w φ) (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hw_int := integrable_of_sq_integrable_hasCompactSupport hw_dom.1 hw2 hw_supp
  have hφ_int := integrable_of_sq_integrable_hasCompactSupport hφ_dom.1 hφ2 hφ_supp
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := hw_supp.exists_cthickening_subset_open hD hw_sub
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hφ_supp.exists_cthickening_subset_open hD hφ_sub
  rw [Metric.tendsto_nhds]
  intro τ hτ
  let Ew := Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ w w)
  let Eφ := Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ φ)
  let M := Ew + Eφ + 2
  have hM_pos : 0 < M := by positivity
  let η : ℝ := (τ / (6 * M)) ^ 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := tendsto_dirichletForm_mollify hsys.admissible hw_dom hw2 hw_supp
    (min η 1) (lt_min hη_pos zero_lt_one)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := tendsto_dirichletForm_mollify hsys.admissible hφ_dom hφ2 hφ_supp
    (min η 1) (lt_min hη_pos zero_lt_one)
  let ε : ℝ := min (min δ₁ δ₂) (min ε₁ ε₂) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < δ₁ := by
    have : min (min δ₁ δ₂) (min ε₁ ε₂) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε]; linarith
  have hε_lt2 : ε < δ₂ := by
    have : min (min δ₁ δ₂) (min ε₁ ε₂) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε]; linarith
  have hε_le1 : ε ≤ ε₁ := by
    have : min (min δ₁ δ₂) (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ε]; linarith
  have hε_le2 : ε ≤ ε₂ := by
    have : min (min δ₁ δ₂) (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [ε]; linarith
  obtain ⟨Lw, hLw⟩ := lipschitzWith_mollify hε_pos hw_int
  obtain ⟨Lφ, hLφ⟩ := lipschitzWith_mollify hε_pos hφ_int
  have hmw_info := tsupport_mollify_subset hε_pos hw_supp
  have hmφ_info := tsupport_mollify_subset hε_pos hφ_supp
  have hmw_sub : tsupport (mollify ε w) ⊆ D :=
    hmw_info.2.trans ((Metric.cthickening_mono hε_le1 _).trans hε₁_sub)
  have hmφ_sub : tsupport (mollify ε φ) ⊆ D :=
    hmφ_info.2.trans ((Metric.cthickening_mono hε_le2 _).trans hε₂_sub)
  have hmw_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
    Set.univ hmw_info.1 hLw
  have hmφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
    Set.univ hmφ_info.1 hLφ
  have hmw2 : Integrable (fun x ↦ mollify ε w x ^ 2) volume :=
    (hLw.continuous.pow 2).integrable_of_hasCompactSupport
      (hmw_info.1.comp_left (zero_pow two_ne_zero))
  have hmφ2 : Integrable (fun x ↦ mollify ε φ x ^ 2) volume :=
    (hLφ.continuous.pow 2).integrable_of_hasCompactSupport
      (hmφ_info.1.comp_left (zero_pow two_ne_zero))
  have hdw_le := hδ₁ ε ⟨hε_pos, hε_lt1⟩
  have hdφ_le := hδ₂ ε ⟨hε_pos, hε_lt2⟩
  have hdw_sqrt : Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ mollify ε w x - w x) (fun x ↦ mollify ε w x - w x)) ≤ τ / (6 * M) :=
    (Real.sqrt_le_sqrt (hdw_le.trans (min_le_left _ _))).trans_eq (Real.sqrt_sq (by positivity))
  have hdφ_sqrt : Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (fun x ↦ mollify ε φ x - φ x) (fun x ↦ mollify ε φ x - φ x)) ≤ τ / (6 * M) :=
    (Real.sqrt_le_sqrt (hdφ_le.trans (min_le_left _ _))).trans_eq (Real.sqrt_sq (by positivity))
  have hmw_sqrt_le : Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
      (mollify ε w) (mollify ε w)) ≤ Ew + 1 := by
    have htri := (abs_sub_le_iff.mp (abs_sqrt_nonlocalDirichletForm_sub_le hψ hκ hmw_dom hw_dom)).1
    have hle1 : Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ mollify ε w x - w x) (fun x ↦ mollify ε w x - w x)) ≤ 1 :=
      (Real.sqrt_le_sqrt (hdw_le.trans (min_le_right _ _))).trans_eq Real.sqrt_one
    linarith
  have hlim_moll := hsys.tendsto_dirichletForm hD hmw_info.1 hmφ_info.1 hLw hLφ hmw_sub hmφ_sub
  have hev_moll : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
      |approxDirichletForm pD D h (mollify ε w) (mollify ε φ) -
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (mollify ε w) (mollify ε φ)| < τ / 3 := by
    have hmet := (Metric.tendsto_nhds.mp hlim_moll) (τ / 3) (by positivity)
    filter_upwards [hmet, self_mem_nhdsWithin] with h hm hh
    have heq : approxDirichletForm pD D h (mollify ε w) (mollify ε φ) =
        h⁻¹ * ∫ x in D, mollify ε w x *
          (mollify ε φ x - ∫ y in D, pD D h x y * mollify ε φ y) := by
      rw [approxDirichletForm_eq_sub hp hh hLw.continuous.measurable hLφ.continuous.measurable
        hmw2.integrableOn hmφ2.integrableOn,
        ← integral_sub
          (integrableOn_mul_of_sq hLw.continuous.measurable hLφ.continuous.measurable
            hmw2.integrableOn hmφ2.integrableOn)
          (integrableOn_mul_killedSemigroup hp hh.le hLw.continuous.measurable
            hLφ.continuous.measurable hmw2.integrableOn hmφ2.integrableOn)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [killedSemigroup_of_pos hh]; ring
    rw [heq]
    simpa only [Real.dist_eq] using hm
  have hlim_diff_E : |(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ -
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (mollify ε w) (mollify ε φ)| ≤ τ / 3 := by
    have hdecomp : nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ -
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w) (mollify ε φ) =
        -(nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ mollify ε w x - w x) φ) -
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w)
          (fun x ↦ mollify ε φ x - φ x) := by
      rw [nonlocalDirichletForm_sub_left hψ hκ hmw_dom hw_dom hφ_dom,
        nonlocalDirichletForm_sub_right hψ hκ hmw_dom hmφ_dom hφ_dom]
      ring
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), hdecomp]
    have hcs1 := nonlocalDirichletForm_cauchySchwarz hψ hκ
      (mem_dirichletDomain_sub hψ hκ hmw_dom hw_dom) hφ_dom
    have hcs2 := nonlocalDirichletForm_cauchySchwarz hψ hκ hmw_dom
      (mem_dirichletDomain_sub hψ hκ hmφ_dom hφ_dom)
    have h1 : |-(nonlocalEuclideanDirichletForm β α ψ κ Set.univ
        (fun x ↦ mollify ε w x - w x) φ) -
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w)
          (fun x ↦ mollify ε φ x - φ x)| ≤
        τ / (6 * M) * Eφ + (Ew + 1) * (τ / (6 * M)) := by
      calc |-(nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (fun x ↦ mollify ε w x - w x) φ) -
              nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w)
                (fun x ↦ mollify ε φ x - φ x)|
          ≤ |nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (fun x ↦ mollify ε w x - w x) φ| +
            |nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w)
              (fun x ↦ mollify ε φ x - φ x)| := by
              simpa only [abs_neg] using abs_sub
                (-(nonlocalEuclideanDirichletForm β α ψ κ Set.univ
                  (fun x ↦ mollify ε w x - w x) φ))
                (nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w)
                  (fun x ↦ mollify ε φ x - φ x))
        _ ≤ τ / (6 * M) * Eφ + (Ew + 1) * (τ / (6 * M)) :=
            add_le_add (hcs1.trans (mul_le_mul_of_nonneg_right hdw_sqrt (Real.sqrt_nonneg _)))
              (hcs2.trans (mul_le_mul hmw_sqrt_le hdφ_sqrt (Real.sqrt_nonneg _) (by positivity)))
    have h2 : τ / (6 * M) * Eφ + (Ew + 1) * (τ / (6 * M)) ≤ τ / 6 := by
      have : τ / (6 * M) * Eφ + (Ew + 1) * (τ / (6 * M)) = (Ew + Eφ + 1) / M * (τ / 6) := by
        field_simp [hM_pos.ne']; ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one hM_pos).mpr (by dsimp only [M]; linarith))
    linarith
  filter_upwards [hev_moll, self_mem_nhdsWithin] with h hm hh
  rw [Real.dist_eq]
  have hdw_supp : HasCompactSupport (fun x ↦ mollify ε w x - w x) := hmw_info.1.sub hw_supp
  have hdφ_supp : HasCompactSupport (fun x ↦ mollify ε φ x - φ x) := hmφ_info.1.sub hφ_supp
  have hdw_sub : tsupport (fun x ↦ mollify ε w x - w x) ⊆ D :=
    (tsupport_sub _ _).trans (Set.union_subset hmw_sub hw_sub)
  have hdφ_sub : tsupport (fun x ↦ mollify ε φ x - φ x) ⊆ D :=
    (tsupport_sub _ _).trans (Set.union_subset hmφ_sub hφ_sub)
  have hdw2 := integrable_sub_sq hLw.continuous.measurable hw_dom.1 hmw2 hw2
  have hdφ2 := integrable_sub_sq hLφ.continuous.measurable hφ_dom.1 hmφ2 hφ2
  have hdw_m : Measurable (fun x ↦ mollify ε w x - w x) :=
    hLw.continuous.measurable.sub hw_dom.1
  have hdφ_m : Measurable (fun x ↦ mollify ε φ x - φ x) :=
    hLφ.continuous.measurable.sub hφ_dom.1
  have hEh_diff : |approxDirichletForm pD D h w φ -
      approxDirichletForm pD D h (mollify ε w) (mollify ε φ)| ≤ τ / 3 := by
    have hdecomp : approxDirichletForm pD D h w φ -
        approxDirichletForm pD D h (mollify ε w) (mollify ε φ) =
        -(approxDirichletForm pD D h (fun x ↦ mollify ε w x - w x) φ) -
        approxDirichletForm pD D h (mollify ε w) (fun x ↦ mollify ε φ x - φ x) := by
      rw [approxDirichletForm_sub_left hp hh hLw.continuous.measurable hw_dom.1 hφ_dom.1
          hmw2.integrableOn hw2.integrableOn hφ2.integrableOn,
        approxDirichletForm_sub_right hp hh hLw.continuous.measurable hLφ.continuous.measurable
          hφ_dom.1 hmw2.integrableOn hmφ2.integrableOn hφ2.integrableOn]
      ring
    rw [hdecomp]
    have hcs1 := approxDirichletForm_cauchySchwarz hp hh hdw_m hφ_dom.1
      hdw2.integrableOn hφ2.integrableOn
    have hcs2 := approxDirichletForm_cauchySchwarz hp hh hLw.continuous.measurable hdφ_m
      hmw2.integrableOn hdφ2.integrableOn
    have hb_dw := approxDirichletForm_le_half_dirichletForm_of_compactSupport hsys hD
      (mem_dirichletDomain_sub hψ hκ hmw_dom hw_dom) hdw_supp hdw_sub hdw2 hh
    have hb_dφ := approxDirichletForm_le_half_dirichletForm_of_compactSupport hsys hD
      (mem_dirichletDomain_sub hψ hκ hmφ_dom hφ_dom) hdφ_supp hdφ_sub hdφ2 hh
    have hb_φ := approxDirichletForm_le_half_dirichletForm_of_compactSupport hsys hD
      hφ_dom hφ_supp hφ_sub hφ2 hh
    have hb_mw := (approxDirichletForm_le_half_dirichletForm_of_lipschitz hsys hD
      hmw_info.1 hLw hmw_sub).1 h hh
    have h1 : Real.sqrt (approxDirichletForm pD D h (fun x ↦ mollify ε w x - w x)
        (fun x ↦ mollify ε w x - w x)) ≤ τ / (6 * M) :=
      (Real.sqrt_le_sqrt (hb_dw.trans (by
        linarith [nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ
          (fun x ↦ mollify ε w x - w x)]))).trans hdw_sqrt
    have h2 : Real.sqrt (approxDirichletForm pD D h (fun x ↦ mollify ε φ x - φ x)
        (fun x ↦ mollify ε φ x - φ x)) ≤ τ / (6 * M) :=
      (Real.sqrt_le_sqrt (hb_dφ.trans (by
        linarith [nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ
          (fun x ↦ mollify ε φ x - φ x)]))).trans hdφ_sqrt
    have h3 : Real.sqrt (approxDirichletForm pD D h φ φ) ≤ Eφ :=
      Real.sqrt_le_sqrt (hb_φ.trans (by
        linarith [nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ φ]))
    have h4 : Real.sqrt (approxDirichletForm pD D h (mollify ε w) (mollify ε w)) ≤ Ew + 1 :=
      (Real.sqrt_le_sqrt (hb_mw.trans (by
        linarith [nonlocalEuclideanDirichletForm_self_nonneg hψ hκ Set.univ
          (mollify ε w)]))).trans hmw_sqrt_le
    calc |-(approxDirichletForm pD D h (fun x ↦ mollify ε w x - w x) φ) -
            approxDirichletForm pD D h (mollify ε w) (fun x ↦ mollify ε φ x - φ x)|
        ≤ |approxDirichletForm pD D h (fun x ↦ mollify ε w x - w x) φ| +
          |approxDirichletForm pD D h (mollify ε w) (fun x ↦ mollify ε φ x - φ x)| := by
            simpa only [abs_neg] using abs_sub
              (-(approxDirichletForm pD D h (fun x ↦ mollify ε w x - w x) φ))
              (approxDirichletForm pD D h (mollify ε w) (fun x ↦ mollify ε φ x - φ x))
      _ ≤ τ / (6 * M) * Eφ + (Ew + 1) * (τ / (6 * M)) :=
          add_le_add (hcs1.trans (mul_le_mul h1 h3 (Real.sqrt_nonneg _) (by positivity)))
            (hcs2.trans (mul_le_mul h4 h2 (Real.sqrt_nonneg _) (by positivity)))
      _ ≤ τ / 3 := by
          have : τ / (6 * M) * Eφ + (Ew + 1) * (τ / (6 * M)) = (Ew + Eφ + 1) / M * (τ / 6) := by
            field_simp [hM_pos.ne']; ring
          rw [this]
          have hle6 : (Ew + Eφ + 1) / M * (τ / 6) ≤ τ / 6 :=
            mul_le_of_le_one_left (by positivity)
              ((div_le_one hM_pos).mpr (by dsimp only [M]; linarith))
          linarith
  have htri := abs_sub_le (approxDirichletForm pD D h w φ)
    (approxDirichletForm pD D h (mollify ε w) (mollify ε φ))
    ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)
  have htri2 := abs_sub_le (approxDirichletForm pD D h (mollify ε w) (mollify ε φ))
    ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ (mollify ε w) (mollify ε φ))
    ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ)
  rw [abs_sub_comm] at hlim_diff_E
  linarith

end CompactSupportLimit

end ProbabilityTheory
